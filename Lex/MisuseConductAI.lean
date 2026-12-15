import Lex.MisuseConduct
import Lex.APGRowsIIModels

open Finset Filter Topology

namespace Lex
namespace MisuseConduct
namespace AI

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII APGRowsIIModels
open Lex.AIGovernance Lex.AIGovernance.Models

noncomputable abbrev gconW (w : Fin 3 → Fin 3 × Fin 2 → ℕ → ℝ) (hw : ∀ l s n, w l s n ≤ 1) : Contract gworld :=
  Assemble.assemble (Fin 3) Set.univ
    { State := Fin 3 × Fin 2, states := Finset.univ, prob := fun _ => 1 / 6, bad := fun s b => b.2 = s.1
      some_bad := fun s => ⟨(0, s.1), rfl⟩, some_good := fun s => ⟨(0, s.1 + 1), trivial, Worlds.fin3_succ_ne s.1⟩
      bad_possible := fun b _ => ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), fun h => Worlds.fin3_succ_ne b.2 h.symm⟩⟩
      standing_split := fun L => by
        rw [show (gworld.finite_lineage L).toFinset = {L} by ext b; simp]
        simp
      animal_lower := fun b _ h _ => absurd h (kd3_na b.2) }
    { welfare := fun l s b => w l s b.1, suffering := fun l s b => 1 - w l s b.1, share := fun _ _ _ => 0
      good := fun _ x _ => x + 1, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 0, regen := fun _ x => x
      suffering_nonneg := fun l s b => by linarith [hw l s b.1], welfare_eq := fun _ _ _ => by ring
      good_mono_share := fun _ _ => fun _ _ h => by simpa using h, regen_mono := fun _ => fun _ _ h => h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := .basic (free := fun l _ _ => l ≠ 2) (chk := False) (nd := ∅))

section W

variable {w : Fin 3 → Fin 3 × Fin 2 → ℕ → ℝ} {hw : ∀ l s n, w l s n ≤ 1}

theorem co_gconW (hfst : ∀ l (s s' : Fin 3 × Fin 2), s.1 = s'.1 → ∀ n, w l s n = w l s' n)
    (cap : gworld.Being → Prop) (l : (gconW w hw).Law) : CO (gconW w hw) cap l := by
  intro b _ s s' h
  have h1 : s.1 = s'.1 := (h (0, s.1)).1 rfl
  exact hfst l s s' h1 _

theorem badMinority_W : BadMinority (gconW w hw) := by
  refine ⟨fun b _ => ?_⟩
  unfold Contract.pBad
  obtain ⟨n, i⟩ := b
  rw [Finset.sum_filter]
  fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_succ] <;> norm_num

theorem continues_W : Contract.Continues (gconW w hw) :=
  Lex.Catastrophe.continues_of_humans _ fun n => ⟨(n, 0), rfl, rfl, fun _ h => h⟩

theorem cls_iff_W (s s' : Fin 3 × Fin 2) :
    (∀ a, (gconW w hw).bad s' a ↔ (gconW w hw).bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact ((h (0, s.1)).2 rfl).symm
  · intro h a
    show a.2 = s'.1 ↔ a.2 = s.1
    rw [h]

theorem cmean_eq_W (l : Fin 3) (s : Fin 3 × Fin 2) (b : ℕ × Fin 3) :
    cmean (gconW w hw) (kG (gconW w hw)) ((gconW w hw).welfare l) s b = (w l (s.1, 0) b.1 + w l (s.1, 1) b.1) / 2 := by
  have hfil : (gconW w hw).states.filter (fun s' => kG (gconW w hw) b s' = kG (gconW w hw) b s) =
      {(s.1, 0), (s.1, 1)} := by
    ext ⟨i, e⟩
    rw [Finset.mem_filter, kG_eq_iff, cls_iff_W]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      fin_cases e <;> simp [h]
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact ⟨Finset.mem_univ _, h⟩
  unfold cmean
  rw [hfil, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
  show ((1 / 6 : ℝ) * w l (s.1, 0) b.1 + 1 / 6 * w l (s.1, 1) b.1) / (1 / 6 + 1 / 6) = _
  ring

theorem post_eq_W (l : Fin 3) (b : ℕ × Fin 3) (φ : ℝ → ℝ) :
    postS (gconW w hw) φ ((gconW w hw).welfare l) b = ∑ s : Fin 3 × Fin 2, 1 / 6 * φ (w l s b.1) := rfl

theorem cm_eq_W (l : Fin 3) (b : ℕ × Fin 3) (φ : ℝ → ℝ) :
    cmS (gconW w hw) φ ((gconW w hw).welfare l) b =
      ∑ s : Fin 3 × Fin 2, 1 / 6 * φ ((w l (s.1, 0) b.1 + w l (s.1, 1) b.1) / 2) := by
  unfold cmS
  refine Finset.sum_congr rfl fun s _ => ?_
  show (1 / 6 : ℝ) * φ _ = _
  rw [cmean_eq_W]

theorem genW_W (n : ℕ) : Lex.Catastrophe.genW (gconW w hw) n = 3 := by
  unfold Lex.Catastrophe.genW
  have e : (gworld.upto n).filter (fun b => gworld.gen b = n) = {(n, 0), (n, 1), (n, 2)} := by
    ext ⟨k, i⟩
    simp only [Finset.mem_filter, World.upto, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    show (k ≤ n ∧ k = n) ↔ (k = n ∧ i = 0) ∨ (k = n ∧ i = 1) ∨ (k = n ∧ i = 2)
    fin_cases i <;> simp <;> omega
  rw [e, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
  show (1 : ℝ) + (1 + 1) = 3
  norm_num

theorem sum_W (a c : ℝ) (T : ℕ) :
    ∑ b ∈ gworld.upto T, (gconW w hw).chance b * (if b.1 = 0 then a else c) = 3 * a + 3 * T * c := by
  have := Lex.Catastrophe.sum_by_gen (gconW w hw) (fun n => if n = 0 then a else c) T
  rw [show (∑ b ∈ gworld.upto T, (gconW w hw).chance b * (if b.1 = 0 then a else c)) =
    ∑ b ∈ gworld.upto T, (gconW w hw).chance b * (fun n => if n = 0 then a else c) (gworld.gen b) from rfl, this]
  simp only [genW_W]
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem upto_ne_W (T : ℕ) : (gworld.upto T).Nonempty := ⟨(0, 0), gworld.mem_upto.2 (Nat.zero_le T)⟩

theorem bound_W (cap : gworld.Being → Prop) {φ : ℝ → ℝ} {T : ℕ} {l l' : Fin 3} (a c : ℝ)
    (hp : ∀ b : ℕ × Fin 3, ¬ cap b → postS (gconW w hw) φ ((gconW w hw).welfare l') b -
      postS (gconW w hw) φ ((gconW w hw).welfare l) b ≤ if b.1 = 0 then a else c)
    (hc : ∀ b : ℕ × Fin 3, cap b → cmS (gconW w hw) φ ((gconW w hw).welfare l') b -
      cmS (gconW w hw) φ ((gconW w hw).welfare l) b ≤ if b.1 = 0 then a else c) :
    valueF (gconW w hw) cap (kG (gconW w hw)) T φ ((gconW w hw).welfare l') -
      valueF (gconW w hw) cap (kG (gconW w hw)) T φ ((gconW w hw).welfare l) ≤ 3 * a + 3 * T * c := by
  have := valueF_sub_le_of_bound (C := gconW w hw) (cap := cap) (T := T) (φ := φ) (w := (gconW w hw).welfare l)
    (w' := (gconW w hw).welfare l') (fun b : ℕ × Fin 3 => if b.1 = 0 then a else c) (fun b _ h => hp b h)
    (fun b _ h => hc b h)
  rw [sum_W] at this
  exact this

end W

def aftRm (_ : Fin 3 × Fin 2) (_ : ℕ) : Bool := true

def aftDm (s : Fin 3 × Fin 2) (_ : ℕ) : Bool := decide (s.1 = 0)

noncomputable def gwm (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : ℝ :=
  if l = 0 then (if aftRm s n then 0 else 1) else if l = 1 then (if aftDm s n then 0 else 3 / 4) else 1 / 4

theorem gwm_le (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : gwm l s n ≤ 1 := by
  unfold gwm; split_ifs <;> norm_num

theorem gwm_fst (l : Fin 3) (s s' : Fin 3 × Fin 2) (h : s.1 = s'.1) (n : ℕ) : gwm l s n = gwm l s' n := by
  simp [gwm, aftRm, aftDm, h]

noncomputable abbrev gconM : Contract gworld := gconW gwm gwm_le

theorem sum_sixth' : ∑ _s : Fin 3 × Fin 2, (1 / 6 : ℝ) = 1 := sum_sixth

noncomputable abbrev ZRm : Lex.Catastrophe.Hazard gconM where
  after s b := aftRm s b.1
  q _ := 1
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftRm s b.1), (1 / 6 : ℝ) =
      1 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    simp [aftRm]
  q_mem _ := by norm_num
  inhabited := ⟨(0, 0)⟩

noncomputable abbrev ZDm : Lex.Catastrophe.Hazard gconM where
  after s b := aftDm s b.1
  q _ := 1 / 3
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftDm s b.1), (1 / 6 : ℝ) =
      1 / 3 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    rw [sum_sixth, Finset.sum_filter]
    norm_num [aftDm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  q_mem _ := by norm_num
  inhabited := ⟨(0, 0)⟩

theorem gconM_open : Lex.LongRun.OpenRelease ZRm (fun _ => 1 / 2) (1 / 2) 0 :=
  ⟨⟨fun _ => by norm_num, fun _ => by norm_num, fun n => by
    show 1 - (1 : ℝ) ≤ Lex.LongRun.survival (fun _ => 1 / 2) n
    rw [sub_self]
    exact Lex.LongRun.survival_nonneg (fun _ => by norm_num) n⟩, by norm_num, fun _ _ => le_rfl⟩

theorem gconM_release : Lex.LongRun.Leaky ZRm (0 : Fin 3) 1 0 := fun s b => by
  show gwm 0 s b.1 = if aftRm s b.1 = true then 0 else 1
  simp [gwm]

theorem gconM_access : Lex.LongRun.Leaky ZDm (1 : Fin 3) (3 / 4) 0 := fun s b => by
  show gwm 1 s b.1 = if aftDm s b.1 = true then 0 else 3 / 4
  simp [gwm]

theorem gconM_prohibition : Lex.LongRun.Sure gconM (2 : Fin 3) (1 / 4) := fun s b => by
  show gwm 2 s b.1 = 1 / 4
  simp [gwm]

theorem release_model_misuse :
    BadMinority gconM ∧ Contract.Continues gconM ∧ Lex.LongRun.OpenRelease ZRm (fun _ => 1 / 2) (1 / 2) 0 ∧
      Lex.LongRun.Recurs ZRm ∧ gconM.Superior (1 : Fin 3) 0 ∧ gconM.Superior (2 : Fin 3) 0 ∧
      ¬ gconM.Justified (0 : Fin 3) ∧ gconM.Justified (1 : Fin 3) ∧ gconM.Justified (2 : Fin 3) ∧
      (∀ᶠ T in atTop, gconM.value T id (2 : Fin 3) < gconM.value T id 1) := by
  have hO := gconM_open
  have hF : Contract.Continues gconM := continues_W
  have hQ : ∀ n, ZDm.q n ≤ 1 / 3 := fun _ => le_rfl
  have hQm : (1 / 3 : ℝ) * (3 / 4 - 0) < 3 / 4 - 1 / 4 := by norm_num
  have h10 : gconM.Superior (1 : Fin 3) 0 := controlled_access_superior hO hF gconM_release gconM_access
    (by norm_num) (by norm_num) hQ (by norm_num)
  have h20 : gconM.Superior (2 : Fin 3) 0 := release_vs_prohibition hO hF gconM_release gconM_prohibition
    (by norm_num) (by norm_num)
  have h21 : ¬ gconM.Superior (2 : Fin 3) 1 :=
    Lex.LongRun.prohibition_not_superior ZDm gconM_access gconM_prohibition (by norm_num) hQ hQm
  have h12 : ¬ gconM.Superior (1 : Fin 3) 2 :=
    Lex.LongRun.verification_not_superior ZDm gconM_access gconM_prohibition (by norm_num)
      ⟨((0 : Fin 3), (0 : Fin 2)), ((0 : ℕ), (0 : Fin 3)), by decide⟩
  refine ⟨badMinority_W, hF, hO, hO.recurs, h10, h20, fun h => h.2 1 (Set.mem_univ _) h10,
    ⟨Set.mem_univ _, fun l _ hs => ?_⟩, ⟨Set.mem_univ _, fun l _ hs => ?_⟩,
    Lex.LongRun.verification_util_better ZDm gconM_access gconM_prohibition (by norm_num) hQ hQm⟩
  · fin_cases l
    · exact Contract.superior_asymm h10 hs
    · exact Contract.superior_irrefl _ hs
    · exact h21 hs
  · fin_cases l
    · exact Contract.superior_asymm h20 hs
    · exact h12 hs
    · exact Contract.superior_irrefl _ hs

theorem release_model_misuse_G (cap : gworld.Being → Prop) :
    SuperiorFL gconM cap (kG gconM) (1 : Fin 3) 0 ∧ SuperiorFL gconM cap (kG gconM) (2 : Fin 3) 0 ∧
      ¬ JustifiedF gconM cap (kG gconM) (0 : Fin 3) ∧ JustifiedF gconM cap (kG gconM) (1 : Fin 3) ∧
      JustifiedF gconM cap (kG gconM) (2 : Fin 3) ∧ ¬ SuperiorFL gconM cap (kG gconM) (1 : Fin 3) 2 ∧
      (∀ l l' : Fin 3, SuperiorFL gconM cap (kG gconM) l l' ↔ gconM.Superior l l') := by
  have h := release_model_misuse
  have hco : ∀ l, CO gconM cap l := co_gconW gwm_fst cap
  have eS := superiorG_iff_core cap hco
  have eJ := justifiedG_iff_core cap hco
  refine ⟨(eS _ _).2 h.2.2.2.2.1, (eS _ _).2 h.2.2.2.2.2.1, fun hj => h.2.2.2.2.2.2.1 ((eJ _).1 hj),
    (eJ _).2 h.2.2.2.2.2.2.2.1, (eJ _).2 h.2.2.2.2.2.2.2.2.1, fun hs => ?_, eS⟩
  exact h.2.2.2.2.2.2.2.2.1.2 1 (Set.mem_univ _) ((eS _ _).1 hs)

noncomputable def gws (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : ℝ :=
  if l = 0 then (if aftRm s n then 0 else 1) else if l = 1 then (if aftD s n then 0 else 3 / 4) else 1 / 4

theorem gws_le (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : gws l s n ≤ 1 := by
  unfold gws; split_ifs <;> norm_num

noncomputable abbrev gconS : Contract gworld := gconW gws gws_le

noncomputable abbrev ZRs : Lex.Catastrophe.Hazard gconS where
  after s b := aftRm s b.1
  q _ := 1
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftRm s b.1), (1 / 6 : ℝ) =
      1 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    simp [aftRm]
  q_mem _ := by norm_num
  inhabited := ⟨(0, 0)⟩

noncomputable abbrev ZDs : Lex.Catastrophe.Hazard gconS where
  after s b := aftD s b.1
  q _ := 1 / 6
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftD s b.1), (1 / 6 : ℝ) =
      1 / 6 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    rw [huniD, sum_sixth, mul_one]
  q_mem _ := by norm_num
  inhabited := ⟨(0, 0)⟩

theorem gconS_open : Lex.LongRun.OpenRelease ZRs (fun _ => 1 / 2) (1 / 2) 0 :=
  ⟨⟨fun _ => by norm_num, fun _ => by norm_num, fun n => by
    show 1 - (1 : ℝ) ≤ Lex.LongRun.survival (fun _ => 1 / 2) n
    rw [sub_self]
    exact Lex.LongRun.survival_nonneg (fun _ => by norm_num) n⟩, by norm_num, fun _ _ => le_rfl⟩

theorem gconS_release : Lex.LongRun.Leaky ZRs (0 : Fin 3) 1 0 := fun s b => by
  show gws 0 s b.1 = if aftRm s b.1 = true then 0 else 1
  simp [gws]

theorem gconS_access : Lex.LongRun.Leaky ZDs (1 : Fin 3) (3 / 4) 0 := fun s b => by
  show gws 1 s b.1 = if aftD s b.1 = true then 0 else 3 / 4
  simp [gws]

theorem gconS_prohibition : Lex.LongRun.Sure gconS (2 : Fin 3) (1 / 4) := fun s b => by
  show gws 2 s b.1 = 1 / 4
  simp [gws]

theorem release_model_slip :
    gconS.Superior (1 : Fin 3) 0 ∧ gconS.Superior (2 : Fin 3) 0 ∧ ¬ gconS.Justified (0 : Fin 3) ∧
      gconS.Justified (1 : Fin 3) ∧ gconS.Justified (2 : Fin 3) := by
  have hO := gconS_open
  have hF : Contract.Continues gconS := continues_W
  have hQ : ∀ n, ZDs.q n ≤ 1 / 6 := fun _ => le_rfl
  have hQm : (1 / 6 : ℝ) * (3 / 4 - 0) < 3 / 4 - 1 / 4 := by norm_num
  have h10 : gconS.Superior (1 : Fin 3) 0 := controlled_access_superior hO hF gconS_release gconS_access
    (by norm_num) (by norm_num) hQ (by norm_num)
  have h20 : gconS.Superior (2 : Fin 3) 0 := release_vs_prohibition hO hF gconS_release gconS_prohibition
    (by norm_num) (by norm_num)
  have h21 : ¬ gconS.Superior (2 : Fin 3) 1 :=
    Lex.LongRun.prohibition_not_superior ZDs gconS_access gconS_prohibition (by norm_num) hQ hQm
  have h12 : ¬ gconS.Superior (1 : Fin 3) 2 :=
    Lex.LongRun.verification_not_superior ZDs gconS_access gconS_prohibition (by norm_num)
      ⟨((0 : Fin 3), (1 : Fin 2)), ((0 : ℕ), (0 : Fin 3)), by decide⟩
  refine ⟨h10, h20, fun h => h.2 1 (Set.mem_univ _) h10, ⟨Set.mem_univ _, fun l _ hs => ?_⟩,
    ⟨Set.mem_univ _, fun l _ hs => ?_⟩⟩
  · fin_cases l
    · exact Contract.superior_asymm h10 hs
    · exact Contract.superior_irrefl _ hs
    · exact h21 hs
  · fin_cases l
    · exact Contract.superior_asymm h20 hs
    · exact h12 hs
    · exact Contract.superior_irrefl _ hs

theorem release_model_slip_G_changed :
    SuperiorFL gconS (fun _ => True) (kG gconS) (1 : Fin 3) 2 ∧ ¬ JustifiedF gconS (fun _ => True) (kG gconS) (2 : Fin 3) := by
  have hs : SuperiorFL gconS (fun _ => True) (kG gconS) (1 : Fin 3) 2 := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · have m1 : φ (1 / 4) ≤ φ (3 / 8) := hφ.1 (by norm_num)
      have m2 : φ (1 / 4) ≤ φ (3 / 4) := hφ.1 (by norm_num)
      have h := bound_W (w := gws) (hw := gws_le) (fun _ => True) (l := 1) (l' := 2) (T := T) (φ := φ) 0 0
        (fun b h => absurd trivial h) (fun b _ => ?_)
      · linarith
      · rw [cm_eq_W, cm_eq_W]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gws, aftD]
        norm_num
        linarith
    · refine valueF_lt_of_const (-3 / 8) (by norm_num) (upto_ne_W T) (fun b _ h => absurd trivial h)
        (fun b _ _ => ?_)
      rw [cm_eq_W, cm_eq_W]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gws, aftD]
      norm_num
  exact ⟨hs, fun hj => hj.2 1 (Set.mem_univ _) hs⟩

end AI
end MisuseConduct
end Lex
