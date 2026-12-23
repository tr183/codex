import Lex.MisuseConduct
import Lex.APGRowsIIModels
import Lex.ConstPremises

open Finset Filter

namespace Lex
namespace BottleneckGuard

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

section General

variable {W : World} {C : Contract W}

noncomputable def chance (C : Contract W) (ev : C.State → Prop) : ℝ :=
  (∑ s ∈ C.states.filter ev, C.prob s) / ∑ s ∈ C.states, C.prob s

theorem mass_pos_of (s₀ : C.State) : 0 < ∑ s ∈ C.states, C.prob s :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩

noncomputable def expoEv (C : Contract W) (ev : C.State → Prop) (s₀ : C.State) : Concentration.Exposure C where
  exposed s _ := ev s
  p := chance C ev
  uniform _ := by
    unfold chance
    rw [div_mul_cancel₀ _ (mass_pos_of s₀).ne']
  inhabited := ⟨s₀⟩

noncomputable def st {u : W.Being} (hu : W.actor u) : C.State := (C.bad_possible u hu).1.choose

def Liability (C : Contract W) (u : W.Being) (l : C.Law) (v H : ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if C.bad s u then v - H else v

def LeakyAt (C : Contract W) (u : W.Being) (slip : C.State → Prop) (l : C.Law) (v H c : ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if C.bad s u ∧ slip s then v - H else v - c

def GuardControl (C : Contract W) (u g : W.Being) (l : C.Law) (v H c : ℝ) : Prop :=
  LeakyAt C u (fun s => C.bad s g) l v H c

def Captured (C : Contract W) (u g : W.Being) : Prop := ∀ s, C.bad s u → C.bad s g

def IndepGuard (C : Contract W) (u g : W.Being) : Prop :=
  chance C (fun s => C.bad s u ∧ C.bad s g) = chance C (fun s => C.bad s u) * chance C (fun s => C.bad s g)

theorem same_holder_captured (u : W.Being) : Captured C u u := fun _ h => h

theorem co_liability {u : W.Being} {l : C.Law} {v H : ℝ} (hL : Liability C u l v H) (cap : W.Being → Prop) :
    CO C cap l :=
  APGRowsIIModels.co_of_ite hL

theorem co_guard {u g : W.Being} {l : C.Law} {v H c : ℝ} (hX : GuardControl C u g l v H c)
    (cap : W.Being → Prop) : CO C cap l := by
  intro b _ s s' hs
  rw [hX s b, hX s' b]
  have e : (C.bad s u ∧ C.bad s g) ↔ (C.bad s' u ∧ C.bad s' g) := and_congr (hs u) (hs g)
  by_cases hx : C.bad s u ∧ C.bad s g
  · rw [if_pos hx, if_pos (e.1 hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (e.2 h'))]

theorem gives_liability {u : W.Being} {l : C.Law} {v H : ℝ} (hL : Liability C u l v H) (s₀ : C.State) :
    (expoEv C (fun s => C.bad s u) s₀).Gives l v (v - H) := fun s b => hL s b

theorem gives_leaky {u : W.Being} {slip : C.State → Prop} {l : C.Law} {v H c : ℝ} (hX : LeakyAt C u slip l v H c)
    (s₀ : C.State) : (expoEv C (fun s => C.bad s u ∧ slip s) s₀).Gives l (v - c) (v - H) :=
  fun s b => (hX s b).trans (if_congr Iff.rfl rfl rfl)

theorem leaky_superior {u : W.Being} (hu : W.actor u) {slip : C.State → Prop} {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : LeakyAt C u slip lX v H c) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - chance C (fun s => C.bad s u ∧ slip s)) * c <
      (chance C (fun s => C.bad s u) - chance C (fun s => C.bad s u ∧ slip s)) * H) :
    C.Superior lX lL :=
  Bottlenecks.leaky_control_superior (expoEv C (fun s => C.bad s u) (st hu))
    (expoEv C (fun s => C.bad s u ∧ slip s) (st hu)) (gives_liability hL _) (gives_leaky hX _) hc0 hcH hm

theorem leaky_superior_G (cap : W.Being → Prop) {u : W.Being} (hu : W.actor u) {slip : C.State → Prop}
    {lL lX : C.Law} {v H c : ℝ} (hL : Liability C u lL v H) (hX : LeakyAt C u slip lX v H c) (hc0 : 0 ≤ c)
    (hcH : c ≤ H)
    (hm : (1 - chance C (fun s => C.bad s u ∧ slip s)) * c <
      (chance C (fun s => C.bad s u) - chance C (fun s => C.bad s u ∧ slip s)) * H) :
    SuperiorFL C cap (kG C) lX lL :=
  superiorG_of_co cap (leaky_superior hu hL hX hc0 hcH hm) (co_liability hL cap)

theorem liability_not_justified {u : W.Being} (hu : W.actor u) {slip : C.State → Prop} {lL lX : C.Law}
    {v H c : ℝ} (hL : Liability C u lL v H) (hX : LeakyAt C u slip lX v H c) (hXf : lX ∈ C.feasible)
    (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - chance C (fun s => C.bad s u ∧ slip s)) * c <
      (chance C (fun s => C.bad s u) - chance C (fun s => C.bad s u ∧ slip s)) * H) :
    ¬ C.Justified lL ∧ ∀ cap, ¬ JustifiedF C cap (kG C) lL :=
  ⟨fun hj => hj.2 lX hXf (leaky_superior hu hL hX hc0 hcH hm),
    fun cap hj => hj.2 lX hXf (leaky_superior_G cap hu hL hX hc0 hcH hm)⟩

theorem guard_superior {u g : W.Being} (hu : W.actor u) {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - chance C (fun s => C.bad s u ∧ C.bad s g)) * c <
      (chance C (fun s => C.bad s u) - chance C (fun s => C.bad s u ∧ C.bad s g)) * H) :
    C.Superior lX lL :=
  leaky_superior hu hL hX hc0 hcH hm

theorem guard_superior_G_iff (cap : W.Being → Prop) {u g : W.Being} {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) :
    (SuperiorFL C cap (kG C) lX lL ↔ C.Superior lX lL) ∧ (SuperiorFL C cap (kG C) lL lX ↔ C.Superior lL lX) :=
  ⟨superiorG_iff_of_co cap Iff.rfl (co_guard hX cap) (co_liability hL cap),
    superiorG_iff_of_co cap Iff.rfl (co_liability hL cap) (co_guard hX cap)⟩

theorem captured_paretoBetter {u g : W.Being} (hu : W.actor u) {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) (hcap : Captured C u g) (hc : 0 < c) :
    C.ParetoBetter lL lX := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [hX s b, hL s b]
    by_cases hb : C.bad s u
    · rw [if_pos (show C.bad s u ∧ C.bad s g from ⟨hb, hcap s hb⟩), if_pos hb]
    · rw [if_neg (show ¬ (C.bad s u ∧ C.bad s g) from fun h => hb h.1), if_neg hb]
      linarith
  · obtain ⟨s, hs⟩ := (C.bad_possible u hu).2
    refine ⟨s, u, ?_⟩
    rw [hX s u, hL s u, if_neg (show ¬ (C.bad s u ∧ C.bad s g) from fun h => hs h.1), if_neg hs]
    linarith

theorem captured_inferior {u g : W.Being} (hu : W.actor u) {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) (hcap : Captured C u g) (hc : 0 < c) :
    C.Superior lL lX :=
  Contract.superior_of_paretoBetter (captured_paretoBetter hu hL hX hcap hc)

theorem captured_inferior_G (cap : W.Being → Prop) {u g : W.Being} (hu : W.actor u) {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) (hcap : Captured C u g) (hc : 0 < c) :
    SuperiorFL C cap (kG C) lL lX :=
  superiorG_of_co cap (captured_inferior hu hL hX hcap hc) (co_guard hX cap)

theorem captured_not_justified {u g : W.Being} (hu : W.actor u) {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) (hcap : Captured C u g) (hc : 0 < c)
    (hLf : lL ∈ C.feasible) : ¬ C.Justified lX ∧ ∀ cap, ¬ JustifiedF C cap (kG C) lX :=
  ⟨fun hj => hj.2 lL hLf (captured_inferior hu hL hX hcap hc),
    fun cap hj => hj.2 lL hLf (captured_inferior_G cap hu hL hX hcap hc)⟩

theorem chance_bad_eq (hE : C.EqualBadChance) {u g : W.Being} (hu : W.actor u) (hg : W.actor g) :
    chance C (fun s => C.bad s u) = chance C (fun s => C.bad s g) := by
  unfold chance
  rw [hE u g hu hg]

theorem indep_guard_superior (hE : C.EqualBadChance) {u g : W.Being} (hu : W.actor u) (hg : W.actor g) {lL lX : C.Law} {v H c : ℝ}
    (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c) (hI : IndepGuard C u g) (hc0 : 0 ≤ c)
    (hcH : c ≤ H)
    (hm : (1 - chance C (fun s => C.bad s u) ^ 2) * c <
      chance C (fun s => C.bad s u) * (1 - chance C (fun s => C.bad s u)) * H) :
    C.Superior lX lL := by
  have hs : chance C (fun s => C.bad s u ∧ C.bad s g) = chance C (fun s => C.bad s u) ^ 2 := by
    rw [hI, ← chance_bad_eq hE hu hg]; ring
  refine guard_superior hu hL hX hc0 hcH ?_
  rw [hs]
  nlinarith

theorem indep_guard_superior_G (hE : C.EqualBadChance) (cap : W.Being → Prop) {u g : W.Being} (hu : W.actor u) (hg : W.actor g)
    {lL lX : C.Law} {v H c : ℝ} (hL : Liability C u lL v H) (hX : GuardControl C u g lX v H c)
    (hI : IndepGuard C u g) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - chance C (fun s => C.bad s u) ^ 2) * c <
      chance C (fun s => C.bad s u) * (1 - chance C (fun s => C.bad s u)) * H) :
    SuperiorFL C cap (kG C) lX lL :=
  superiorG_of_co cap (indep_guard_superior hE hu hg hL hX hI hc0 hcH hm) (co_liability hL cap)

end General

namespace Models

open Lex.Bottlenecks.Models (world)

theorem finF : ∀ T, {i : Fin 2 | (fun _ => 0) i ≤ T}.Finite := fun _ => Set.toFinite _

abbrev GW := world (Fin 2) (fun _ => 0) finF

def gbad (s : Fin 2 × Fin 2) (b : Fin 2 × Fin 2) : Prop := b.2 = if b.1 = 0 then s.1 else s.2

theorem gbad_user (s : Fin 2 × Fin 2) (i : Fin 2) : gbad s (0, i) ↔ i = s.1 := by simp [gbad]

theorem gbad_guard (s : Fin 2 × Fin 2) (i : Fin 2) : gbad s (1, i) ↔ i = s.2 := by simp [gbad]

theorem fin2_succ_ne (i : Fin 2) : ¬ i + 1 = i := by fin_cases i <;> decide

noncomputable abbrev gcon (w : Bool → Fin 2 × Fin 2 → ℝ) (hw : ∀ l s, w l s ≤ 1) : Contract GW :=
  Assemble.assemble Bool Set.univ
    { State := Fin 2 × Fin 2, states := Finset.univ, prob := fun _ => 1 / 4, bad := gbad
      some_bad := fun s => ⟨(0, s.1), (gbad_user s s.1).2 rfl⟩
      some_good := fun s => ⟨(0, s.1 + 1), trivial, fun h => fin2_succ_ne s.1 ((gbad_user s _).1 h)⟩
      bad_possible := fun b _ => by
        obtain ⟨r, i⟩ := b
        fin_cases r
        · exact ⟨⟨(i, 0), (gbad_user _ i).2 rfl⟩, ⟨(i + 1, 0), fun h => fin2_succ_ne i ((gbad_user _ i).1 h).symm⟩⟩
        · exact ⟨⟨(0, i), (gbad_guard _ i).2 rfl⟩, ⟨(0, i + 1), fun h => fin2_succ_ne i ((gbad_guard _ i).1 h).symm⟩⟩
      standing_split := fun L => by
        rw [show (GW.finite_lineage L).toFinset = {L} by ext b; simp]
        simp
      animal_lower := fun b _ h _ => by apply le_of_lt; exfalso; by_cases h' : b.2 = 0 <;> simp [h'] at h }
    { welfare := fun l s _ => w l s, suffering := fun l s _ => 1 - w l s, share := fun _ _ _ => 0
      good := fun _ x _ => x + 1, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 0, regen := fun _ x => x
      suffering_nonneg := fun l s _ => by linarith [hw l s], welfare_eq := fun _ _ _ => by ring
      good_mono_share := fun _ _ => fun _ _ h => by simpa using h, regen_mono := fun _ => fun _ _ h => h
      budget := fun _ _ _ _ _ _ => by simp }

section GW

variable {w : Bool → Fin 2 × Fin 2 → ℝ} {hw : ∀ l s, w l s ≤ 1}

def uG : GW.Being := ((0 : Fin 2), (1 : Fin 2))

def gG : GW.Being := ((1 : Fin 2), (1 : Fin 2))

theorem bad_uG (s : Fin 2 × Fin 2) : (gcon w hw).bad s uG ↔ s.1 = 1 :=
  (gbad_user s 1).trans eq_comm

theorem bad_gG (s : Fin 2 × Fin 2) : (gcon w hw).bad s gG ↔ s.2 = 1 :=
  (gbad_guard s 1).trans eq_comm

theorem sep_g : Sep (gcon w hw) := by
  intro s s' h
  have e1 : s.1 = s'.1 := (gbad_user s' s.1).1 ((h (0, s.1)).1 ((gbad_user s s.1).2 rfl))
  have e2 : s.2 = s'.2 := (gbad_guard s' s.2).1 ((h (1, s.2)).1 ((gbad_guard s s.2).2 rfl))
  exact Prod.ext e1 e2

theorem coAll_g (cap : GW.Being → Prop) : ∀ l, CO (gcon w hw) cap l := fun l => co_of_sep sep_g cap l

theorem ch_u : chance (gcon w hw) (fun s => (gcon w hw).bad s uG) = 1 / 2 := by
  unfold chance
  rw [Finset.sum_filter]
  simp [gbad, uG, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem ch_slip : chance (gcon w hw) (fun s => (gcon w hw).bad s uG ∧ (gcon w hw).bad s gG) = 1 / 4 := by
  unfold chance
  rw [Finset.sum_filter]
  simp [gbad, uG, gG, Fintype.sum_prod_type, Fin.sum_univ_two]
  try norm_num

theorem upto_g (T : ℕ) : (GW.upto T).Nonempty := ⟨(0, 0), GW.mem_upto.2 (Nat.zero_le T)⟩

end GW

noncomputable def wG (prog l : Bool) (s : Fin 2 × Fin 2) : ℝ :=
  if l then (if s.1 = 1 then 0 else 1)
  else if s.1 = 1 ∧ s.2 = 1 then (if prog then 0 else -(1 / 8)) else 1 - 1 / 8

theorem wG_le (prog l : Bool) (s : Fin 2 × Fin 2) : wG prog l s ≤ 1 := by
  unfold wG; split_ifs <;> norm_num

noncomputable abbrev CG (prog : Bool) := gcon (wG prog) (wG_le prog)

theorem liab_G (prog : Bool) : Liability (CG prog) uG true 1 1 := by
  intro s _
  show wG prog true s = _
  by_cases h : s.1 = 1
  · rw [if_pos ((bad_uG s).2 h)]; simp [wG, h]
  · rw [if_neg (fun h' => h ((bad_uG s).1 h'))]; simp [wG, h]

theorem slip_iff (s : Fin 2 × Fin 2) {w : Bool → Fin 2 × Fin 2 → ℝ} {hw : ∀ l s, w l s ≤ 1} :
    ((gcon w hw).bad s uG ∧ (gcon w hw).bad s gG) ↔ (s.1 = 1 ∧ s.2 = 1) :=
  and_congr (bad_uG s) (bad_gG s)

theorem guard_PG : GuardControl (CG true) uG gG false 1 1 (1 / 8) := by
  intro s _
  show wG true false s = _
  by_cases h : s.1 = 1 ∧ s.2 = 1
  · rw [if_pos ((slip_iff s).2 h)]; simp [wG, h]
  · rw [if_neg (fun h' => h ((slip_iff s).1 h'))]
    simp only [wG, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg h]

theorem guard_RG : ∀ s b, (CG false).welfare false s b =
    if (CG false).bad s uG ∧ (CG false).bad s gG then 1 - 1 / 8 - 1 else 1 - 1 / 8 := by
  intro s _
  show wG false false s = _
  by_cases h : s.1 = 1 ∧ s.2 = 1
  · rw [if_pos ((slip_iff s).2 h)]; simp [wG, h]; try norm_num
  · rw [if_neg (fun h' => h ((slip_iff s).1 h'))]
    simp only [wG, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg h]

theorem modelPG : (CG true).Superior false true ∧ ¬ (CG true).Justified true ∧ (CG true).Justified false := by
  have hs : (CG true).Superior false true :=
    guard_superior (C := CG true) (u := uG) (g := gG) trivial (liab_G true) guard_PG (by norm_num) (by norm_num)
      (by rw [ch_u, ch_slip]; norm_num)
  refine ⟨hs, fun hJ => hJ.2 false (Set.mem_univ _) hs, Set.mem_univ _, fun l _ h => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ h
  · exact Contract.superior_asymm hs h

theorem modelRG : (CG false).Justified true ∧ (CG false).Justified false := by
  let E := expoEv (CG false) (fun s => (CG false).bad s uG) (0, 0)
  let E' := expoEv (CG false) (fun s => (CG false).bad s uG ∧ (CG false).bad s gG) (0, 0)
  have hL : E.Gives true 1 (1 - 1) := gives_liability (liab_G false) _
  have hX : E'.Gives false (1 - 1 / 8) (1 - 1 / 8 - 1) := fun s b => (guard_RG s b).trans (if_congr Iff.rfl rfl rfl)
  have hp : E.p = 1 / 2 := ch_u
  have hp' : E'.p = 1 / 4 := ch_slip
  have hno := Bottlenecks.regressive_maximin_objects E E' hL hX (by norm_num) (by norm_num)
    (by rw [hp']; norm_num)
  refine ⟨⟨Set.mem_univ _, fun l _ h => ?_⟩, ⟨Set.mem_univ _, fun l _ h => ?_⟩⟩
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h
  · cases l
    · exact Contract.superior_irrefl _ h
    · exact Bottlenecks.not_superior_of_lv_lt E E' hL hX chooser_id
        (by rw [hp, hp']; simp only [Concentration.lv, id]; norm_num) h

noncomputable def wVG (l : Bool) (s : Fin 2 × Fin 2) : ℝ :=
  if l then 1 - 1 / 2 else if s.1 = 1 ∧ s.2 = 1 then 0 else 1 - 1 / 8

theorem wVG_le (l : Bool) (s : Fin 2 × Fin 2) : wVG l s ≤ 1 := by
  unfold wVG; split_ifs <;> norm_num

noncomputable abbrev CVG := gcon wVG wVG_le

theorem modelVG : CVG.Justified true ∧ CVG.Justified false := by
  let E' := expoEv CVG (fun s => CVG.bad s uG ∧ CVG.bad s gG) (0, 0)
  have hp' : E'.p = 1 / 4 := ch_slip
  have hV0 : GuardControl CVG uG gG false 1 1 (1 / 8) := by
    intro s _
    show wVG false s = _
    by_cases h : s.1 = 1 ∧ s.2 = 1
    · rw [if_pos ((slip_iff s).2 h)]; simp [wVG, h]
    · rw [if_neg (fun h' => h ((slip_iff s).1 h'))]
      simp only [wVG, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg h]
  have hV : E'.Gives false (1 - 1 / 8) (1 - 1) := gives_leaky hV0 _
  exact Bottlenecks.verification_prohibition_open E' (fun s _ => by show wVG true s = 1 - 1 / 2; simp [wVG]) hV
    (Set.mem_univ _) (Set.mem_univ _) (fun l _ => by cases l <;> simp) (by norm_num)
    (by rw [hp']; norm_num) (by rw [hp']; norm_num)

theorem modelPRVG_G (cap : GW.Being → Prop) :
    SuperiorFL (CG true) cap (kG _) false true ∧ ¬ JustifiedF (CG true) cap (kG _) true ∧
      JustifiedF (CG true) cap (kG _) false ∧
      JustifiedF (CG false) cap (kG _) true ∧ JustifiedF (CG false) cap (kG _) false ∧
      JustifiedF CVG cap (kG _) true ∧ JustifiedF CVG cap (kG _) false := by
  have hP := modelPG
  have hR := modelRG
  have hV := modelVG
  have c1 := coAll_g (w := wG true) (hw := wG_le true) cap
  have c2 := coAll_g (w := wG false) (hw := wG_le false) cap
  have c3 := coAll_g (w := wVG) (hw := wVG_le) cap
  exact ⟨(MisuseConduct.superiorG_iff_core cap c1 _ _).2 hP.1,
    fun hj => hP.2.1 ((MisuseConduct.justifiedG_iff_core cap c1 _).1 hj),
    (MisuseConduct.justifiedG_iff_core cap c1 _).2 hP.2.2,
    (MisuseConduct.justifiedG_iff_core cap c2 _).2 hR.1, (MisuseConduct.justifiedG_iff_core cap c2 _).2 hR.2,
    (MisuseConduct.justifiedG_iff_core cap c3 _).2 hV.1, (MisuseConduct.justifiedG_iff_core cap c3 _).2 hV.2⟩

noncomputable def wCap (l : Bool) (s : Fin 2 × Fin 2) : ℝ :=
  if l then (if s.1 = 1 then 0 else 1) else (if s.1 = 1 then 0 else 1 - 1 / 8)

theorem wCap_le (l : Bool) (s : Fin 2 × Fin 2) : wCap l s ≤ 1 := by
  unfold wCap; split_ifs <;> norm_num

noncomputable abbrev CCap := gcon wCap wCap_le

theorem liab_Cap : Liability CCap uG true 1 1 := by
  intro s _
  show wCap true s = _
  by_cases h : s.1 = 1
  · rw [if_pos ((bad_uG s).2 h)]; simp [wCap, h]
  · rw [if_neg (fun h' => h ((bad_uG s).1 h'))]; simp [wCap, h]

theorem guard_Cap : GuardControl CCap uG uG false 1 1 (1 / 8) := by
  intro s _
  show wCap false s = _
  by_cases h : s.1 = 1
  · rw [if_pos (show CCap.bad s uG ∧ CCap.bad s uG from ⟨(bad_uG s).2 h, (bad_uG s).2 h⟩)]; simp [wCap, h]
  · rw [if_neg (show ¬ (CCap.bad s uG ∧ CCap.bad s uG) from fun h' => h ((bad_uG s).1 h'.1))]; simp [wCap, h]

theorem modelCapG (cap : GW.Being → Prop) :
    CCap.Superior true false ∧ ¬ CCap.Justified false ∧ SuperiorFL CCap cap (kG _) true false ∧
      ¬ JustifiedF CCap cap (kG _) false :=
  ⟨captured_inferior (C := CCap) trivial liab_Cap guard_Cap (same_holder_captured _) (by norm_num),
    (captured_not_justified (C := CCap) trivial liab_Cap guard_Cap (same_holder_captured _) (by norm_num)
      (Set.mem_univ _)).1,
    captured_inferior_G cap (C := CCap) trivial liab_Cap guard_Cap (same_holder_captured _) (by norm_num),
    (captured_not_justified (C := CCap) trivial liab_Cap guard_Cap (same_holder_captured _) (by norm_num)
      (Set.mem_univ _)).2 cap⟩

section Nature

open Lex.Bottlenecks.Models (contract prob half_mem finU)

noncomputable def wN (prog l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.1 = 1 then 0 else 1)
  else if s.1 = 1 ∧ s.2 = 1 then (if prog then 0 else -(1 / 8)) else 1 - 1 / 8

theorem wN_le (prog l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wN prog l s n ≤ 1 := by
  unfold wN; split_ifs <;> norm_num

noncomputable abbrev CN (prog : Bool) := contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wN prog) (wN_le prog)

def uN : (world Unit (fun _ => 0) finU).Being := ((), (1 : Fin 2))

theorem bad_uN (prog : Bool) (s : Fin 2 × Fin 2) : (CN prog).bad s uN ↔ s.1 = 1 := eq_comm

theorem liab_N (prog : Bool) : Liability (CN prog) uN true 1 1 := by
  intro s _
  show wN prog true s 0 = _
  by_cases h : s.1 = 1
  · rw [if_pos ((bad_uN prog s).2 h)]; simp [wN, h]
  · rw [if_neg (fun h' => h ((bad_uN prog s).1 h'))]; simp [wN, h]

theorem slipN_iff (prog : Bool) (s : Fin 2 × Fin 2) : ((CN prog).bad s uN ∧ s.2 = 1) ↔ (s.1 = 1 ∧ s.2 = 1) :=
  and_congr (bad_uN prog s) Iff.rfl

theorem leaky_PN : LeakyAt (CN true) uN (fun s => s.2 = 1) false 1 1 (1 / 8) := by
  intro s _
  show wN true false s 0 = _
  by_cases h : s.1 = 1 ∧ s.2 = 1
  · rw [if_pos ((slipN_iff true s).2 h)]; simp [wN, h]
  · rw [if_neg (fun h' => h ((slipN_iff true s).1 h'))]
    simp only [wN, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg h]

theorem chN_u (prog : Bool) : chance (CN prog) (fun s => (CN prog).bad s uN) = 1 / 2 := by
  unfold chance
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  norm_num

theorem chN_slip (prog : Bool) : chance (CN prog) (fun s => (CN prog).bad s uN ∧ s.2 = 1) = 1 / 4 := by
  unfold chance
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  norm_num

theorem modelPN (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    (CN true).Superior false true ∧ ¬ (CN true).Justified true ∧ (CN true).Justified false ∧
      SuperiorFL (CN true) cap (kG _) false true ∧ ¬ JustifiedF (CN true) cap (kG _) true ∧
      JustifiedF (CN true) cap (kG _) false := by
  have hm : (1 - chance (CN true) (fun s => (CN true).bad s uN ∧ s.2 = 1)) * (1 / 8) <
      (chance (CN true) (fun s => (CN true).bad s uN) - chance (CN true) (fun s => (CN true).bad s uN ∧ s.2 = 1)) *
        1 := by
    rw [chN_u, chN_slip]; norm_num
  have hs := leaky_superior (C := CN true) (u := uN) trivial (liab_N true) leaky_PN (by norm_num) (by norm_num) hm
  have hsG := leaky_superior_G cap (C := CN true) (u := uN) trivial (liab_N true) leaky_PN (by norm_num)
    (by norm_num) hm
  have hall : ∀ m ∈ (CN true).feasible, m = false ∨ m = true := fun m _ => by cases m <;> simp
  refine ⟨hs, fun hJ => hJ.2 false (Set.mem_univ _) hs, ⟨Set.mem_univ _, fun l _ h => ?_⟩, hsG,
    fun hJ => hJ.2 false (Set.mem_univ _) hsG, justifiedF_of_two (Set.mem_univ _) hall (superiorFL_asymm hsG)⟩
  cases l
  · exact Contract.superior_irrefl _ h
  · exact Contract.superior_asymm hs h

theorem modelRN : (CN false).Justified true ∧ (CN false).Justified false := by
  let E := expoEv (CN false) (fun s => (CN false).bad s uN) (0, 0)
  let E' := expoEv (CN false) (fun s => (CN false).bad s uN ∧ s.2 = 1) (0, 0)
  have hL : E.Gives true 1 (1 - 1) := gives_liability (liab_N false) _
  have hX0 : ∀ s b, (CN false).welfare false s b =
      if (CN false).bad s uN ∧ s.2 = 1 then 1 - 1 / 8 - 1 else 1 - 1 / 8 := by
    intro s _
    show wN false false s 0 = _
    by_cases h : s.1 = 1 ∧ s.2 = 1
    · rw [if_pos ((slipN_iff false s).2 h)]; simp [wN, h]; try norm_num
    · rw [if_neg (fun h' => h ((slipN_iff false s).1 h'))]
      simp only [wN, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg h]
  have hX : E'.Gives false (1 - 1 / 8) (1 - 1 / 8 - 1) := fun s b => (hX0 s b).trans (if_congr Iff.rfl rfl rfl)
  have hp : E.p = 1 / 2 := chN_u false
  have hp' : E'.p = 1 / 4 := chN_slip false
  have hno := Bottlenecks.regressive_maximin_objects E E' hL hX (by norm_num) (by norm_num)
    (by rw [hp']; norm_num)
  refine ⟨⟨Set.mem_univ _, fun l _ h => ?_⟩, ⟨Set.mem_univ _, fun l _ h => ?_⟩⟩
  · cases l
    · exact hno h
    · exact Contract.superior_irrefl _ h
  · cases l
    · exact Contract.superior_irrefl _ h
    · exact Bottlenecks.not_superior_of_lv_lt E E' hL hX chooser_id
        (by rw [hp, hp']; simp only [Concentration.lv, id]; norm_num) h

theorem modelRN_G_changed :
    SuperiorFL (CN false) (fun _ => True) (kG _) false true ∧ ¬ JustifiedF (CN false) (fun _ => True) (kG _) true := by
  have hs : SuperiorFL (CN false) (fun _ => True) (kG _) false true := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · have c1 := APGRowsIIModels.concave3 hφ (show (0 : ℝ) < 3 / 8 by norm_num) (show (3 / 8 : ℝ) < 1 by norm_num)
      have c2 := APGRowsIIModels.concave3 hφ (show (0 : ℝ) < 7 / 8 by norm_num) (show (7 / 8 : ℝ) < 1 by norm_num)
      have m1 : φ 0 ≤ φ 1 := hφ.1 (by norm_num)
      have h := APGRowsIIModels.valueF_sub_le_of_bound (C := CN false) (cap := fun _ => True) (T := T) (φ := φ)
        (w := (CN false).welfare false) (w' := (CN false).welfare true) (fun _ => 0)
        (fun b _ h => absurd trivial h) (fun b _ _ => ?_)
      · simp only [mul_zero, Finset.sum_const_zero] at h
        linarith
      · rw [APGRowsIIModels.Bottlenecks.Models.cm_eq, APGRowsIIModels.Bottlenecks.Models.cm_eq]
        norm_num [wN]
        linarith
    · refine APGRowsIIModels.valueF_lt_of_const (-1 / 8) (by norm_num)
        (APGRowsIIModels.Bottlenecks.Models.upto_U_ne T) (fun b _ h => absurd trivial h) (fun b _ _ => ?_)
      rw [APGRowsIIModels.Bottlenecks.Models.cm_eq, APGRowsIIModels.Bottlenecks.Models.cm_eq]
      norm_num [wN]
  exact ⟨hs, fun hj => hj.2 false (Set.mem_univ _) hs⟩

theorem modelP_nature_G_changed :
    ¬ SuperiorFL (Bottlenecks.Models.CL true) (fun _ => True) (kG _) false true ∧
      JustifiedF (Bottlenecks.Models.CL true) (fun _ => True) (kG _) true := by
  have hn : ¬ SuperiorFL (Bottlenecks.Models.CL true) (fun _ => True) (kG _) false true := by
    refine APGRowsIIModels.not_superiorFL_of_lt (φ := fun x => min x (1 / 2))
      (Filter.Eventually.of_forall fun T => ?_) (chooser_min _)
    refine APGRowsIIModels.valueF_lt_of_const (-1 / 32) (by norm_num)
      (APGRowsIIModels.Bottlenecks.Models.upto_U_ne T) (fun b _ h => absurd trivial h) (fun b _ _ => ?_)
    rw [APGRowsIIModels.Bottlenecks.Models.cm_eq, APGRowsIIModels.Bottlenecks.Models.cm_eq]
    norm_num [Bottlenecks.Models.wL, min_def]
  exact ⟨hn, justifiedF_of_two (Set.mem_univ _) (fun m _ => by cases m <;> simp) hn⟩

end Nature

section Floor

open Lex.Worlds.Small Lex.ConstPremises.Models

theorem guard_model_G (cap : world.Being → Prop) (h3 : cap 3) :
    ¬ SuperiorFL guardC cap (kG guardC) true false ∧ ¬ SuperiorFL guardC cap (kG guardC) false true ∧
      JustifiedF guardC cap (kG guardC) true ∧ JustifiedF guardC cap (kG guardC) false := by
  have h1 : ¬ SuperiorFL guardC cap (kG guardC) true false := by
    refine APGRowsIIModels.not_superiorFL_of_lt (φ := fun x => min x (-1 / 2))
      (Filter.Eventually.of_forall fun T => ?_) (chooser_min _)
    have h := APGRowsIIModels.valueF_sub_le_of_bound (C := guardC) (cap := cap) (T := T)
      (φ := fun x => min x (-1 / 2)) (w := guardC.welfare false) (w' := guardC.welfare true)
      (fun b : Fin 5 => if b = 3 then -3 else if b = 4 then 3 / 2 else 0) (fun b _ hb => ?_) (fun b _ _ => ?_)
    · rw [upto_all] at h
      have e : ∑ b ∈ (Finset.univ : Finset (Fin 5)), guardC.chance b *
          (if b = 3 then (-3 : ℝ) else if b = 4 then 3 / 2 else 0) = -9 / 4 := by
        show ∑ b : Fin 5, ch b * _ = _
        simp [Fin.sum_univ_five, ch]
        norm_num
      linarith
    · rw [APGRowsIIModels.SmallW.post_eq, APGRowsIIModels.SmallW.post_eq]
      fin_cases b
      · simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, min_def]
        norm_num
      · simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, min_def]
        norm_num
      · simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, min_def]
        norm_num
      · exact absurd h3 hb
      · simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, min_def]
        norm_num
    · rw [APGRowsIIModels.SmallW.cm_eq, APGRowsIIModels.SmallW.cm_eq]
      fin_cases b <;>
        simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, min_def] <;>
        norm_num
  have h2 : ¬ SuperiorFL guardC cap (kG guardC) false true := by
    refine APGRowsIIModels.not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id
    have h := APGRowsIIModels.valueF_sub_le_of_bound (C := guardC) (cap := cap) (T := T)
      (φ := id) (w := guardC.welfare true) (w' := guardC.welfare false)
      (fun b : Fin 5 => if b.val < 3 then 1 else -3) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [upto_all] at h
      have e : ∑ b ∈ (Finset.univ : Finset (Fin 5)), guardC.chance b *
          (if b.val < 3 then (1 : ℝ) else -3) = -3 / 2 := by
        show ∑ b : Fin 5, ch b * _ = _
        simp [Fin.sum_univ_five, ch]
        norm_num
      linarith
    · rw [APGRowsIIModels.SmallW.post_eq, APGRowsIIModels.SmallW.post_eq]
      fin_cases b <;>
        simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
    · rw [APGRowsIIModels.SmallW.cm_eq, APGRowsIIModels.SmallW.cm_eq]
      fin_cases b <;>
        simp [guardTab, passM, blockM, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hall : ∀ m ∈ guardC.feasible, m = true ∨ m = false := fun m _ => by cases m <;> simp
  have hall' : ∀ m ∈ guardC.feasible, m = false ∨ m = true := fun m _ => by cases m <;> simp
  exact ⟨h1, h2, justifiedF_of_two (Set.mem_univ _) hall h2, justifiedF_of_two (Set.mem_univ _) hall' h1⟩

theorem guard_model_core : guardC.Superior true false ∧ ¬ guardC.Justified false :=
  ⟨guard_model.1, fun hj => hj.2 true (Set.mem_univ _) guard_model.1⟩

end Floor

end Models

end BottleneckGuard
end Lex
