import Lex.DueProcess
import Lex.Worlds
import Lex.GeneralTheorems
import Lex.General.Shared

open Finset

namespace Lex.Criminal

open Contract (superior_irrefl)
open Worlds (home home_lives pers upto_pers mkPers)

section Deterrence

variable {W : World}

open Classical in

structure DeterCase (C : Contract W) (R : Type) where
  offender : W.Being
  victim : W.Being
  offender_actor : W.actor offender
  offender_ne_victim : offender ≠ victim
  law : R → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible

  never : R
  wA : ℝ
  wV : ℝ
  pen : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  commits : R → C.State → Prop
  convicted : R → C.State → Prop
  never_convicts : ∀ s, ¬ convicted never s
  welfare_offender : ∀ r s, C.welfare (law r) s offender = wA - if convicted r s then pen else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim = wV - if commits r s then harm else 0
  welfare_other : ∀ r s b, b ≠ offender → b ≠ victim → C.welfare (law r) s b = C.welfare (law never) s b

namespace DeterCase

variable {C : Contract W} {R : Type} (D : DeterCase C R)

open Classical in

noncomputable def pConv (r : R) : ℝ := ∑ s ∈ C.states, if D.convicted r s then C.prob s else 0

open Classical in

noncomputable def pPrev (r : R) : ℝ :=
  ∑ s ∈ C.states, if D.commits D.never s ∧ ¬ D.commits r s then C.prob s else 0

def Deters (r : R) : Prop := ∀ s, D.commits r s → D.commits D.never s

structure HarmSevere : Prop where
  start : D.wV ≤ D.wA
  finish : D.wV - D.harm ≤ D.wA - D.pen

def Pays (r : R) : Prop :=
  C.chance D.offender * D.pen * D.pConv r < C.chance D.victim * D.harm * D.pPrev r

theorem pConv_nonneg (r : R) : 0 ≤ D.pConv r :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem pPrev_nonneg (r : R) : 0 ≤ D.pPrev r :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem value_sub (φ : ℝ → ℝ) {T : ℕ} (hA : W.gen D.offender ≤ T) (hV : W.gen D.victim ≤ T) (r : R) :
    C.value T φ (D.law r) - C.value T φ (D.law D.never) =
      ∑ s ∈ C.states, C.prob s * (C.chance D.offender * (φ (C.welfare (D.law r) s D.offender) -
        φ (C.welfare (D.law D.never) s D.offender)) + C.chance D.victim *
        (φ (C.welfare (D.law r) s D.victim) - φ (C.welfare (D.law D.never) s D.victim))) := by
  unfold Contract.value
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib, sum_eq_add_of_mem D.offender D.victim (W.mem_upto.2 hA) (W.mem_upto.2 hV)
    D.offender_ne_victim]
  · ring
  · intro b _ hb
    rw [D.welfare_other r s b hb.1 hb.2, sub_self]

theorem value_sub_eq (φ : ℝ → ℝ) {T : ℕ} (hA : W.gen D.offender ≤ T) (hV : W.gen D.victim ≤ T) {r : R}
    (hd : D.Deters r) :
    C.value T φ (D.law r) - C.value T φ (D.law D.never) =
      C.chance D.victim * (φ D.wV - φ (D.wV - D.harm)) * D.pPrev r -
        C.chance D.offender * (φ D.wA - φ (D.wA - D.pen)) * D.pConv r := by
  classical
  rw [D.value_sub φ hA hV r, pPrev, pConv, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [D.welfare_offender, D.welfare_offender, D.welfare_victim, D.welfare_victim]
  have hn := D.never_convicts s
  by_cases hc : D.convicted r s <;> by_cases h1 : D.commits r s <;> by_cases h0 : D.commits D.never s
  all_goals first
    | exact absurd (hd s h1) h0
    | (simp [hc, h1, h0, hn]; ring)
    | simp [hc, h1, h0, hn]

theorem superior {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r) :
    C.Superior (D.law r) (D.law D.never) := by
  have hev : ∀ᶠ T in Filter.atTop, W.gen D.offender ≤ T ∧ W.gen D.victim ≤ T :=
    (Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)
  have hC0 := D.pConv_nonneg r
  have hP0 := D.pPrev_nonneg r
  have hχA := C.chance_pos D.offender
  have hχV := C.chance_pos D.victim
  have hh := D.harm_pos
  unfold Pays at hp
  refine ⟨hev.mono fun T hT φ hφ => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
  · have e := D.value_sub_eq φ hT.1 hT.2 hd
    have hch := DueProcess.chord_le hφ D.harm_pos D.pen_pos hs.finish hs.start
    have hLV : 0 ≤ φ D.wV - φ (D.wV - D.harm) := sub_nonneg.2 (hφ.1 (by linarith))
    have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg hχA.le hC0)
    have h2 := mul_nonneg hLV (sub_nonneg.2 hp.le)
    have h3 : 0 ≤ D.harm * (C.value T φ (D.law r) - C.value T φ (D.law D.never)) := by
      rw [e]
      nlinarith
    have h4 := (mul_nonneg_iff_of_pos_left hh).1 h3
    linarith
  · have e := D.value_sub_eq id hT.1 hT.2 hd
    simp only [id, sub_sub_cancel] at e
    linarith

theorem never_not_justified {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r) :
    ¬ C.Justified (D.law D.never) :=
  fun h => h.2 _ (D.law_feasible r) (D.superior hd hs hp)

end DeterCase

section Dilution

variable {C : Contract W} {R : Type}

theorem DeterCase.copy_pays_iff (D : DeterCase C R) (r : R) (hv : W.kind D.victim ≠ .animal)
    (ho : W.kind D.offender = .human) (hso : W.Single D.offender) :
    D.Pays r ↔ (copies D.victim : ℝ) * D.pen * D.pConv r < D.harm * D.pPrev r := by
  unfold DeterCase.Pays
  rw [Contract.copy_chance (C := C) hv ho hso]
  have hk : (0 : ℝ) < copies D.victim := by exact_mod_cast copies_pos D.victim
  have hc := C.chance_pos D.offender
  rw [show C.chance D.offender * D.pen * D.pConv r = C.chance D.offender * (D.pen * D.pConv r) by ring,
    show C.chance D.offender / (copies D.victim : ℝ) * D.harm * D.pPrev r =
      C.chance D.offender * (D.harm * D.pPrev r) / copies D.victim by ring,
    lt_div_iff₀ hk,
    show C.chance D.offender * (D.pen * D.pConv r) * (copies D.victim : ℝ) =
      C.chance D.offender * ((copies D.victim : ℝ) * D.pen * D.pConv r) by ring]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hc.le, fun h => mul_lt_mul_of_pos_left h hc⟩

theorem DeterCase.last_pays_iff (D : DeterCase C R) (r : R) (hv : W.kind D.victim ≠ .animal)
    (ho : W.kind D.offender = .human) (hso : W.Single D.offender) (h1 : copies D.victim = 1) :
    D.Pays r ↔ D.pen * D.pConv r < D.harm * D.pPrev r := by
  rw [DeterCase.copy_pays_iff D r hv ho hso, h1, Nat.cast_one, one_mul]

end Dilution

end Deterrence

section Threshold

noncomputable def tD (c₁ c₂ δ PG PI : ℝ) : ℝ := (c₁ + δ / PI) / (c₁ + δ / PI + (c₂ + δ / PG))

theorem tD_zero (c₁ c₂ PG PI : ℝ) : tD c₁ c₂ 0 PG PI = c₁ / (c₁ + c₂) := by
  simp [tD]

theorem tD_lt {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₂ * PG < c₁ * PI) : tD c₁ c₂ δ PG PI < c₁ / (c₁ + c₂) := by
  have hgI := div_pos hδ hI
  have hgG := div_pos hδ hG
  unfold Lex.Criminal.tD
  rw [Chooser.ratio_lt_ratio_iff (by linarith) (by linarith)]
  have : δ * c₂ / PI < δ * c₁ / PG := by
    rw [div_lt_div_iff₀ hI hG]; nlinarith [mul_lt_mul_of_pos_left hp hδ]
  have e1 : (c₁ + δ / PI) * c₂ = c₁ * c₂ + δ * c₂ / PI := by ring
  have e2 : c₁ * (c₂ + δ / PG) = c₁ * c₂ + δ * c₁ / PG := by ring
  rw [e1, e2]; linarith

theorem lt_tD {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 ≤ δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₂ * PG < c₁ * PI) : PG / (PG + PI) < tD c₁ c₂ δ PG PI := by
  have hu : 0 ≤ δ / PI := div_nonneg hδ hI.le
  have hv : 0 ≤ δ / PG := div_nonneg hδ hG.le
  unfold tD
  rw [Chooser.ratio_lt_ratio_iff (by linarith) (by linarith)]
  have e1 : PG * (c₂ + δ / PG) = c₂ * PG + δ := by rw [mul_add, mul_div_cancel₀ δ hG.ne']; ring
  have e2 : (c₁ + δ / PI) * PI = c₁ * PI + δ := by rw [add_mul, div_mul_cancel₀ δ hI.ne']
  rw [e1, e2]; linarith

theorem tD_gt {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₁ * PI < c₂ * PG) : c₁ / (c₁ + c₂) < tD c₁ c₂ δ PG PI := by
  have hgI := div_pos hδ hI
  have hgG := div_pos hδ hG
  unfold Lex.Criminal.tD
  rw [Chooser.ratio_lt_ratio_iff (by linarith) (by linarith)]
  have : δ * c₁ / PG < δ * c₂ / PI := by
    rw [div_lt_div_iff₀ hG hI]; nlinarith [mul_lt_mul_of_pos_left hp hδ]
  have e1 : c₁ * (c₂ + δ / PG) = c₁ * c₂ + δ * c₁ / PG := by ring
  have e2 : (c₁ + δ / PI) * c₂ = c₁ * c₂ + δ * c₂ / PI := by ring
  rw [e1, e2]; linarith

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

noncomputable def PG : ℝ := ∑ e, T.pG e

noncomputable def PI : ℝ := ∑ e, T.pI e

noncomputable def margin (r : Finset E) : ℝ := ∑ e ∈ r, (T.pG e / PG T - T.pI e / PI T)

noncomputable def netD (φ : ℝ → ℝ) (δ : ℝ) (e : E) : ℝ := T.net φ e + δ * (T.pG e / PG T - T.pI e / PI T)

theorem gain_add_margin (φ : ℝ → ℝ) (δ : ℝ) (r : Finset E) :
    T.gain φ r + δ * margin T r = ∑ e ∈ r, netD T φ δ e := by
  simp only [DueProcess.Trial.gain, margin, netD, mul_sum, sum_add_distrib]

noncomputable def thrD (φ : ℝ → ℝ) (δ : ℝ) : Finset E := univ.filter fun e => 0 < netD T φ δ e

theorem thrD_best (φ : ℝ → ℝ) (δ : ℝ) (r : Finset E) :
    T.gain φ r + δ * margin T r ≤ T.gain φ (thrD T φ δ) + δ * margin T (thrD T φ δ) := by
  rw [gain_add_margin, gain_add_margin]
  exact DueProcess.sum_le_sum_pos _ r

theorem netD_eq (φ : ℝ → ℝ) (δ : ℝ) (e : E) :
    netD T φ δ e = (T.cost₂ φ + δ / PG T) * T.pG e - (T.cost₁ φ + δ / PI T) * T.pI e := by
  simp only [netD, DueProcess.Trial.net]
  ring

theorem netD_pos_iff {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 ≤ δ)
    (hG : 0 < PG T) (hI : 0 < PI T) {e : E} (hp : 0 < T.pG e + T.pI e) :
    0 < netD T φ δ e ↔ tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) < T.post e := by
  rw [netD_eq]
  exact DueProcess.post_iff (by positivity) (by positivity) hp

theorem tD_between {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 < δ)
    (hG : 0 < PG T) (hI : 0 < PI T) (hp : T.cost₂ φ * PG T < T.cost₁ φ * PI T) :
    PG T / (PG T + PI T) < tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) ∧
      tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) < T.tOf φ :=
  ⟨lt_tD h₁ h₂ hδ.le hG hI hp, tD_lt h₁ h₂ hδ hG hI hp⟩

theorem thr_subset_thrD {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 ≤ δ)
    (hG : 0 < PG T) (hI : 0 < PI T) (hp : T.cost₂ φ * PG T < T.cost₁ φ * PI T) :
    T.thr φ ⊆ thrD T φ δ := by
  intro e he
  have hn : 0 < T.net φ e := (mem_filter.1 he).2
  have hpos := T.possible_of_pos h₁ h₂ hn
  rw [thrD, mem_filter, netD_pos_iff T h₁ h₂ hδ hG hI hpos]
  refine ⟨mem_univ e, ?_⟩
  have h0 := (DueProcess.post_iff h₁ h₂ hpos).1 hn
  rcases hδ.eq_or_lt with h | h
  · rw [← h, tD_zero]
    exact h0
  · exact (tD_lt h₁ h₂ h hG hI hp).trans h0

theorem thrD_incriminating {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 ≤ δ)
    (hG : 0 < PG T) (hI : 0 < PI T) (hp : T.cost₂ φ * PG T < T.cost₁ φ * PI T) {e : E}
    (he : e ∈ thrD T φ δ) : T.pI e * PG T < T.pG e * PI T := by
  have hn : 0 < netD T φ δ e := (mem_filter.1 he).2
  rw [netD_eq] at hn
  set a := T.cost₁ φ + δ / PI T
  set c := T.cost₂ φ + δ / PG T
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  have e1 : PG T * (δ / PG T) = δ := mul_div_cancel₀ δ hG.ne'
  have e2 : δ / PI T * PI T = δ := div_mul_cancel₀ δ hI.ne'
  have hcmp : c * PG T < a * PI T := by
    simp only [a, c]
    nlinarith
  have hgi := T.pI_nonneg e
  have hgg := T.pG_nonneg e
  rcases hgi.eq_or_lt with h0 | h0
  · rw [← h0] at hn ⊢
    have : 0 < T.pG e := by nlinarith
    nlinarith
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hc.le, mul_lt_mul_of_pos_left hcmp h0,
      mul_lt_mul_of_pos_right hn hI]

theorem mem_thrD_of_large {φ : ℝ → ℝ} (hG : 0 < PG T) (hI : 0 < PI T) {e : E}
    (he : T.pI e * PG T < T.pG e * PI T) : ∃ δ₀, ∀ δ, δ₀ < δ → e ∈ thrD T φ δ := by
  have hk : 0 < T.pG e / PG T - T.pI e / PI T := by
    rw [sub_pos, div_lt_div_iff₀ hI hG]
    linarith
  refine ⟨-T.net φ e / (T.pG e / PG T - T.pI e / PI T), fun δ hδ => ?_⟩
  rw [thrD, mem_filter, netD]
  refine ⟨mem_univ e, ?_⟩
  rw [div_lt_iff₀ hk] at hδ
  linarith

end Threshold

section Builder

open Classical in

noncomputable abbrev mk2 {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X A : Type) [Fintype X]
    [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 2 × X → Fin 2 → ℝ)
    (act : L → Fin 2 × X → Fin 2 → A) (pay : L → Fin 2 × X → Fin 2 → A → ℝ)
    (mal : L → Fin 2 × X → Fin 2 → ℝ) (sel : Fin 2 × X → Fin 2 → Prop)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b))
    (mostly : ∀ b, ∑ s : Fin 2 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2)
    (fr : L → Fin 2 → Prop) : Contract (pers 2 kd hna) :=
  mkPers L (Fin 2 × X) A (fun s => q s.2) (fun s => hq s.2) (fun s b => b = s.1) (fun s => ⟨s.1, rfl⟩)
    (fun s => ⟨s.1 + 1, Worlds.fin2_succ_ne s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary X), rfl⟩, (b + 1, Classical.arbitrary X), Worlds.fin2_ne_succ b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp)
    w act pay mal sel mal_nonneg mal_good pay_act self_int mostly fr

open Classical in

theorem mk2_chance_eq {X : Type} [Fintype X] (q : X → ℝ) (b b' : Fin 2) :
    ∑ s ∈ univ.filter (fun s : Fin 2 × X => b = s.1), q s.2 =
      ∑ s ∈ univ.filter (fun s : Fin 2 × X => b' = s.1), q s.2 := by
  simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases b <;> fin_cases b' <;> simp

noncomputable abbrev mk2T {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X : Type) [Fintype X] [Nonempty X]
    (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 2 × X → Fin 2 → ℝ) (fr : L → Fin 2 → Prop) :
    Contract (pers 2 kd hna) :=
  mk2 L X Unit q hq w (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ => True)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun _ => by
      have h : 0 < ∑ s : Fin 2 × X, q s.2 := sum_pos (fun s _ => hq s.2) univ_nonempty
      simp only [filter_true]
      linarith)
    fr

open Classical in

theorem mk2_value {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 2 × X → Fin 2 → ℝ}
    {act : L → Fin 2 × X → Fin 2 → A} {pay : L → Fin 2 × X → Fin 2 → A → ℝ}
    {mal : L → Fin 2 × X → Fin 2 → ℝ} {sel : Fin 2 × X → Fin 2 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 2 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 2 → Prop} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk2 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act self_int mostly
      fr).value T φ l = ∑ s : Fin 2 × X, q s.2 * (φ (w l s 0) + φ (w l s 1)) := by
  simp only [Contract.value, upto_pers, Fin.sum_univ_two]
  exact sum_congr rfl fun s _ => by ring

open Classical in

theorem mk2_valueP {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 2 × X → Fin 2 → ℝ}
    {act : L → Fin 2 × X → Fin 2 → A} {pay : L → Fin 2 × X → Fin 2 → A → ℝ}
    {mal : L → Fin 2 × X → Fin 2 → ℝ} {sel : Fin 2 × X → Fin 2 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 2 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 2 → Prop} (T : ℕ) (φ : ℝ → ℝ) (v : Fin 2 × X → Fin 2 → ℝ) :
    Contract.valueP (mk2 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act
      self_int mostly fr) T φ v = ∑ s : Fin 2 × X, q s.2 * (φ (v s 0) + φ (v s 1)) := by
  simp only [Contract.valueP, upto_pers, Fin.sum_univ_two]
  exact sum_congr rfl fun s _ => by ring

end Builder

structure DM where
  pen : ℝ
  harm : ℝ
  gain : ℝ
  σ : ℝ
  ρ : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  gain_pos : 0 < gain
  σ_pos : 0 < σ
  ρ_pos : 0 < ρ

namespace DM

variable (P : DM)

open Classical in

noncomputable def sanc (r : Finset Bool) (e : Bool) : ℝ := if e ∈ r then P.pen else 0

def deters (r : Finset Bool) : Prop := P.gain + P.sanc r false ≤ P.sanc r true

def cm (r : Finset Bool) (s : Fin 2 × Bool) : Prop := s.1 = 0 ∧ (s.2 = false ∨ ¬ P.deters r)

open Classical in

noncomputable def wel (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = 0 then -P.sanc r (decide (P.cm r s)) else if P.cm r s then -P.harm else 0

noncomputable def q (x : Bool) : ℝ := if x then P.σ else P.ρ

theorem q_pos (x : Bool) : 0 < P.q x := by
  unfold q; split_ifs; exacts [P.σ_pos, P.ρ_pos]

open Classical in

noncomputable def act (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : Bool := decide (b = 0 ∧ P.cm r s)

open Classical in

noncomputable def pay (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) (a : Bool) : ℝ :=
  if b = 0 then
    (if s.1 = 0 then (if a then P.gain - P.sanc r true else -P.sanc r false)
      else (if a then -P.sanc r false - 1 else -P.sanc r false))
  else P.wel r s b

open Classical in

noncomputable def mal (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = 0 ∧ P.cm r s then P.gain else 0

def sel (s : Fin 2 × Bool) (b : Fin 2) : Prop := b ≠ s.1 ∨ s.2 = true

theorem mal_nonneg (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : 0 ≤ P.mal r s b := by
  unfold mal; split_ifs; exacts [P.gain_pos.le, le_rfl]

theorem mal_good (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) (h : ¬ b = s.1) : P.mal r s b = 0 := by
  unfold mal cm
  split_ifs with h'
  · exact absurd (h'.1.trans h'.2.1.symm) h
  · rfl

theorem pay_act (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) :
    P.pay r s b (P.act r s b) = P.wel r s b + P.mal r s b := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      by_cases hc : P.cm r (0, x)
      · simp [pay, act, wel, mal, hc]; ring
      · simp [pay, act, wel, mal, hc]
    · have hc : ¬ P.cm r (j, x) := fun h => hj h.1
      simp [pay, act, wel, mal, hc, hj]
  · simp [pay, mal, hb]

theorem self_int (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) (hs : sel s b) (a : Bool) :
    P.pay r s b a ≤ P.pay r s b (P.act r s b) := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      have hx : x = true := hs.resolve_left (by simp)
      subst hx
      by_cases hd : P.deters r
      · have hc : ¬ P.cm r (0, true) := fun h => h.2.elim (by simp) (fun h' => h' hd)
        unfold deters at hd
        cases a <;> simp [pay, act, hc]
        linarith
      · have hc : P.cm r (0, true) := ⟨rfl, Or.inr hd⟩
        unfold deters at hd
        push Not at hd
        cases a <;> simp [pay, act, hc]
        linarith
    · have hc : ¬ P.cm r (j, x) := fun h => hj h.1
      cases a <;> simp [pay, act, hc, hj]
  · simp [pay, hb]

open Classical in

theorem mostly (b : Fin 2) :
    ∑ s : Fin 2 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, q, Fintype.sum_prod_type, Fin.sum_univ_two] <;> linarith

noncomputable abbrev contract (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 2 kd hna) :=
  mk2 (Finset Bool) Bool Bool P.q P.q_pos P.wel P.act P.pay P.mal sel P.mal_nonneg P.mal_good P.pay_act
    P.self_int P.mostly (fun _ _ => True)

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

open Classical in

noncomputable def case : DeterCase (P.contract kd hna) (Finset Bool) where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 2) ≠ 1 from by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  never := ∅
  wA := 0
  wV := 0
  pen := P.pen
  harm := P.harm
  pen_pos := P.pen_pos
  harm_pos := P.harm_pos
  commits := P.cm
  convicted r s := decide (P.cm r s) ∈ r
  never_convicts _ := Finset.notMem_empty _
  welfare_offender r s := by
    show P.wel r s 0 = _
    simp [wel, sanc]
  welfare_victim r s := by
    show P.wel r s 1 = _
    unfold wel
    split_ifs <;> simp_all
  welfare_other r s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

open Classical in

theorem value_id (T : ℕ) (r : Finset Bool) :
    (P.contract kd hna).value T id r =
      P.σ * (if P.deters r then -P.sanc r false else -P.sanc r true - P.harm) +
        P.ρ * (-P.sanc r true - P.harm) + (P.σ + P.ρ) * (-P.sanc r false) := by
  rw [mk2_value]
  by_cases hd : P.deters r <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, wel, cm, q, hd] <;> ring

theorem not_deters_empty : ¬ P.deters ∅ := by
  simp only [deters, sanc, Finset.notMem_empty, ite_false]
  linarith [P.gain_pos]

theorem deters_true_iff : P.deters {true} ↔ P.gain ≤ P.pen := by
  simp [deters, sanc]

theorem not_deters_univ : ¬ P.deters univ := by
  simp only [deters, sanc, mem_univ, ite_true]
  linarith [P.gain_pos]

theorem not_deters_false : ¬ P.deters {false} := by
  unfold deters sanc
  simp
  linarith [P.gain_pos, P.pen_pos]

theorem sanc_of_mem {r : Finset Bool} {e : Bool} (h : e ∈ r) : P.sanc r e = P.pen := by simp [sanc, h]

theorem sanc_of_not_mem {r : Finset Bool} {e : Bool} (h : e ∉ r) : P.sanc r e = 0 := by simp [sanc, h]

theorem rule_eq_true {r : Finset Bool} (ht : true ∈ r) (hf : false ∉ r) : r = {true} :=
  Finset.ext fun e => by cases e <;> simp [ht, hf]

theorem rule_eq_empty {r : Finset Bool} (ht : true ∉ r) (hf : false ∉ r) : r = ∅ :=
  Finset.ext fun e => by cases e <;> simp [ht, hf]

theorem value_lt_of_false_mem (T : ℕ) {r : Finset Bool} (hf : false ∈ r) :
    (P.contract kd hna).value T id r < (P.contract kd hna).value T id (r.erase false) := by
  have hnd : ¬ P.deters r := by
    unfold deters
    rw [P.sanc_of_mem hf]
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht]; linarith [P.gain_pos]
    · rw [P.sanc_of_not_mem ht]; linarith [P.gain_pos, P.pen_pos]
  have hf' : false ∉ r.erase false := Finset.notMem_erase false r
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ht' : P.sanc (r.erase false) true = P.sanc r true := by
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht, P.sanc_of_mem (Finset.mem_erase.2 ⟨by decide, ht⟩)]
    · rw [P.sanc_of_not_mem ht, P.sanc_of_not_mem (fun h => ht (Finset.mem_of_mem_erase h))]
  rw [P.value_id, P.value_id, ite_eq_right hnd, P.sanc_of_mem hf, P.sanc_of_not_mem hf', ht']
  have hst : 0 ≤ P.sanc r true := by unfold sanc; split_ifs <;> linarith
  split_ifs with hd
  · unfold deters at hd
    rw [P.sanc_of_not_mem hf', ht'] at hd
    nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]
  · nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]

theorem pConv_true (hgp : P.gain ≤ P.pen) : (P.case kd hna).pConv {true} = P.ρ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  simp [DeterCase.pConv, case, Fintype.sum_prod_type, cm, hd, q]

theorem pPrev_true (hgp : P.gain ≤ P.pen) : (P.case kd hna).pPrev {true} = P.σ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hn := P.not_deters_empty
  simp [DeterCase.pPrev, case, Fintype.sum_prod_type, cm, hd, hn, q]

theorem deters_case_true : (P.case kd hna).Deters {true} := fun _ h =>
  ⟨h.1, Or.inr P.not_deters_empty⟩

theorem superior_true (hgp : P.gain ≤ P.pen) (hph : P.pen ≤ P.harm) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (P.contract kd hna).Superior ({true} : Finset Bool) ∅ ∧
      ¬ (P.contract kd hna).Justified (∅ : Finset Bool) := by
  have hs : (P.case kd hna).HarmSevere := ⟨le_rfl, by show (0 : ℝ) - P.harm ≤ 0 - P.pen; linarith⟩
  have hp : (P.case kd hna).Pays {true} := by
    unfold DeterCase.Pays
    rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp]
    show 1 * P.pen * P.ρ < 1 * P.harm * P.σ
    linarith
  exact ⟨(P.case kd hna).superior (P.deters_case_true kd hna) hs hp,
    (P.case kd hna).never_not_justified (P.deters_case_true kd hna) hs hp⟩

theorem value_lt_true (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) (T : ℕ) {r : Finset Bool}
    (hr : r ≠ {true}) : (P.contract kd hna).value T id r < (P.contract kd hna).value T id {true} := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have vt : (P.contract kd hna).value T id {true} = -(P.ρ * (P.pen + P.harm)) := by
    rw [P.value_id, ite_eq_left hd, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    ring
  have ve : (P.contract kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := by
    rw [P.value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  by_cases hf : false ∈ r
  · have h1 := P.value_lt_of_false_mem kd hna T hf
    have hf' : false ∉ r.erase false := Finset.notMem_erase false r
    by_cases ht : true ∈ r
    · rw [rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
      linarith
    · rw [rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf', ve] at h1
      rw [vt]
      nlinarith
  · by_cases ht : true ∈ r
    · exact absurd (rule_eq_true ht hf) hr
    · rw [rule_eq_empty ht hf, ve, vt]
      nlinarith

theorem true_justified (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (P.contract kd hna).Justified ({true} : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact superior_irrefl _ hsup
  · exact Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => P.value_lt_true kd hna hgp hpays T hr) hsup

open Classical in

theorem never_justified_of_harm_lt_pen (h : P.harm < P.pen) :
    (P.contract kd hna).Justified (∅ : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_floor (t := -P.harm) (fun s b => ?_) ?_ hsup
    · show -P.harm ≤ P.wel ∅ s b
      have := P.harm_pos
      unfold wel
      rw [P.sanc_of_not_mem (Finset.notMem_empty _)]
      split_ifs <;> linarith
    · by_cases ht : true ∈ r
      · refine ⟨((0 : Fin 2), false), (0 : Fin 2), ?_⟩
        show P.wel r (0, false) 0 < -P.harm
        have hc : P.cm r (0, false) := ⟨rfl, Or.inl rfl⟩
        have e : P.wel r (0, false) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem ht]
        rw [e]
        linarith
      · have hf : false ∈ r := by
          by_contra hf
          exact hr (rule_eq_empty ht hf)
        refine ⟨((1 : Fin 2), true), (0 : Fin 2), ?_⟩
        show P.wel r (1, true) 0 < -P.harm
        have hc : ¬ P.cm r (1, true) := fun h => absurd h.1 (by decide)
        have e : P.wel r (1, true) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem hf]
        rw [e]
        linarith

theorem never_justified_of_not_pays (h : P.harm * P.σ < P.pen * P.ρ) :
    (P.contract kd hna).Justified (∅ : Finset Bool) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ve : ∀ T, (P.contract kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := fun T => by
    rw [P.value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  have vt : ∀ T, (P.contract kd hna).value T id {true} < (P.contract kd hna).value T id ∅ := fun T => by
    rw [ve, P.value_id, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    split_ifs <;> nlinarith
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    by_cases hf : false ∈ r
    · have h1 := P.value_lt_of_false_mem kd hna T hf
      have hf' : false ∉ r.erase false := Finset.notMem_erase false r
      by_cases ht : true ∈ r
      · rw [rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
        linarith [vt T]
      · rwa [rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf'] at h1
    · by_cases ht : true ∈ r
      · rw [rule_eq_true ht hf]
        exact vt T
      · exact absurd (rule_eq_empty ht hf) hr

end DM

theorem deterrence_consistent (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : DM, (P.case kd hna).Deters {true} ∧ (P.case kd hna).HarmSevere ∧ (P.case kd hna).Pays {true} ∧
      ¬ (P.contract kd hna).Justified (∅ : Finset Bool) ∧ (P.contract kd hna).Justified ({true} : Finset Bool) := by
  let P : DM := ⟨1, 2, 1 / 2, 2, 1, one_pos, two_pos, by norm_num, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  have hpays : P.pen * P.ρ < P.harm * P.σ := by norm_num [P]
  refine ⟨P, P.deters_case_true kd hna, ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_,
    (P.superior_true kd hna hgp (by norm_num [P]) hpays).2, P.true_justified kd hna hgp hpays⟩
  unfold DeterCase.Pays
  rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp]
  show (1 : ℝ) * 1 * 1 < 1 * 2 * 2
  norm_num

theorem harmSevere_needed (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : DM, (P.case kd hna).Deters {true} ∧ (P.case kd hna).Pays {true} ∧ ¬ (P.case kd hna).HarmSevere ∧
      (P.contract kd hna).Justified (∅ : Finset Bool) := by
  let P : DM := ⟨3, 2, 1, 2, 1, by norm_num, two_pos, one_pos, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, P.deters_case_true kd hna, ?_, fun h => ?_, P.never_justified_of_harm_lt_pen kd hna (by norm_num [P])⟩
  · unfold DeterCase.Pays
    rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp]
    show (1 : ℝ) * 3 * 1 < 1 * 2 * 2
    norm_num
  · have := h.finish
    change (0 : ℝ) - 2 ≤ 0 - 3 at this
    norm_num at this

theorem pays_needed (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : DM, (P.case kd hna).Deters {true} ∧ (P.case kd hna).HarmSevere ∧ ¬ (P.case kd hna).Pays {true} ∧
      (P.contract kd hna).Justified (∅ : Finset Bool) := by
  let P : DM := ⟨1, 2, 1 / 2, 1, 3, one_pos, two_pos, by norm_num, one_pos, by norm_num⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, P.deters_case_true kd hna, ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, fun h => ?_,
    P.never_justified_of_not_pays kd hna (by norm_num [P])⟩
  unfold DeterCase.Pays at h
  rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp] at h
  change (1 : ℝ) * 1 * 3 < 1 * 2 * 1 at h
  norm_num at h

namespace DN

def cmN (l : Bool) (s : Fin 2 × Bool) : Prop := s.1 = 0 ∧ s.2 = !l

open Classical in

noncomputable def welN (l : Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ := if b = 1 ∧ cmN l s then -2 else 0

noncomputable abbrev cN (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 2 kd hna) :=
  mk2T Bool Bool (fun _ => 1) (fun _ => one_pos) welN (fun _ _ => True)

open Classical in

noncomputable def caseN (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : DeterCase (cN kd hna) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 2) ≠ 1 from by decide
  law l := l
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 1
  harm := 2
  pen_pos := one_pos
  harm_pos := two_pos
  commits := cmN
  convicted _ _ := False
  never_convicts _ h := h
  welfare_offender l s := by
    show welN l s 0 = _
    simp [welN]
  welfare_victim l s := by
    show welN l s 1 = _
    unfold welN
    by_cases h : cmN l s <;> simp [h]
  welfare_other l s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

theorem deters_needed (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ¬ (caseN kd hna).Deters true ∧ (caseN kd hna).HarmSevere ∧ (caseN kd hna).Pays true ∧
      (cN kd hna).Justified false := by
  have hv : ∀ T φ (l : Bool), (cN kd hna).value T φ l = φ (-2) + 7 * φ 0 := by
    intro T φ l
    unfold cN mk2T
    rw [mk2_value]
    cases l <;> simp [welN, cmN, Fintype.sum_prod_type] <;> ring
  refine ⟨fun h => ?_, ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩⟩
  · have := h ((0 : Fin 2), false) ⟨rfl, rfl⟩
    simp [caseN, cmN] at this
  · unfold DeterCase.Pays DeterCase.pConv DeterCase.pPrev
    show (1 : ℝ) * 1 * _ < 1 * 2 * _
    simp [caseN, cmN]
    exact ⟨((0 : Fin 2), true), by simp⟩
  · obtain ⟨-, φ, -, hlt⟩ := hsup
    obtain ⟨T, hT⟩ := hlt.exists
    rw [hv, hv] at hT
    exact lt_irrefl _ hT

end DN

section HarmPrinciple

variable {W : World} {C : Contract W}

def SelfRegarding (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty) : Prop :=
  ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c

def OfUse (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty) : Prop :=
  ∃ s, C.welfare l s b < C.welfare (lift l b x) s b

theorem valueP_id_lt {w w' : C.State → W.Being → ℝ} (hle : ∀ s b, w' s b ≤ w s b)
    (hlt : ∃ s b, w' s b < w s b) : ∀ᶠ T in Filter.atTop, Contract.valueP C T id w' < Contract.valueP C T id w := by
  obtain ⟨s, b, hb⟩ := hlt
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  unfold Contract.valueP
  refine sum_lt_sum (fun s' _ => sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le) ?_
  exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (Contract.weight_pos s b)⟩

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

theorem selfRegarding_of_disapproval {l : C.Law} {b : W.Being} {x : W.Liberty} (D : Disapproval C)
    (h : D.Only l (lift l b x) b) : SelfRegarding C lift l b x :=
  D.welfare_le_of_only h

theorem le_judged_of_selfRegarding {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hsr : SelfRegarding C lift l b x) (s : C.State) (c : W.Being) :
    C.welfare l s c ≤ Contract.judged C compt l (lift l b x) b s c := by
  unfold Contract.judged
  split_ifs with h
  · exact le_max_right _ _
  · by_cases hc : c = b
    · exact absurd ⟨hc, hb s⟩ h
    · exact hsr s c hc

theorem le_judged_lift {l l' : C.Law} {b : W.Being} (s : C.State) (c : W.Being) :
    C.welfare l' s c ≤ Contract.judged C compt l l' b s c := by
  unfold Contract.judged
  split_ifs
  exacts [le_max_left _ _, le_rfl]

theorem criminalizing_not_exAnteFreedom {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x)
    (hu : OfUse C lift l b x) : ¬ C.ExAnteFreedom compt lift l := by
  intro h
  obtain ⟨s, hs⟩ := hu
  exact h b x hx hf
    (Contract.superiorP_of_le (le_judged_of_selfRegarding hb hsr) ⟨s, b, hs.trans_le (le_judged_lift s b)⟩)

theorem criminalizing_not_weighed {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x)
    (hu : OfUse C lift l b x) : ¬ C.WeighedFreedom compt lift l := by
  intro h
  obtain ⟨s, hs⟩ := hu
  have h1 := valueP_id_lt (le_judged_of_selfRegarding hb hsr) ⟨s, b, hs.trans_le (le_judged_lift s b)⟩
  obtain ⟨T, h2, h3⟩ := ((h b x hx hf).and h1).exists
  exact absurd h2 (not_le.2 h3)

theorem criminalizing_not_weighedStrict {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x)
    (hu : OfUse C lift l b x) : ¬ C.WeighedFreedomStrict compt lift l :=
  fun h => criminalizing_not_weighed hb hx hf hsr hu h.weighed

theorem criminalizing_not_kept {S : Set C.Law} (hS : ∃ l' ∈ S, C.WeighedFreedom compt lift l') {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) :
    l ∉ C.filterOr S (C.WeighedFreedom compt lift) :=
  fun hl => criminalizing_not_weighed hb hx hf hsr hu (Contract.filterOr_of_exists hS hl)

theorem criminalizing_not_kept_strict {S : Set C.Law} (hS : ∃ l' ∈ S, C.WeighedFreedomStrict compt lift l')
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) :
    l ∉ C.filterOr S (C.WeighedFreedomStrict compt lift) :=
  fun hl => criminalizing_not_weighedStrict hb hx hf hsr hu (Contract.filterOr_of_exists hS hl)

theorem criminalizing_not_in_cascade (I : Institutions C) (t : ℝ)
    (hS : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hb : ∀ s, I.competent s b) (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) (hsr : SelfRegarding C I.lift l b x) (hu : OfUse C I.lift l b x) :
    l ∉ C.Cascade I t := fun h =>
  criminalizing_not_kept_strict hS hb hx hf hsr hu (Contract.cascade_subset_freedom I t h)

theorem criminalizing_not_in_cascade_of_justified (I : Institutions C) (t : ℝ) {l' : C.Law} (hj : C.Justified l')
    (h0 : C.VeiledProtects l' ∨ ∀ l'', C.Justified l'' → ¬ C.VeiledProtects l'')
    (h1 : C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hb : ∀ s, I.competent s b) (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hsr : SelfRegarding C I.lift l b x) (hu : OfUse C I.lift l b x) : l ∉ C.Cascade I t :=
  criminalizing_not_in_cascade I t ⟨l', Contract.mem_cascadeSuffering hj h0, h1⟩ hb hx hf hsr hu

theorem criminalizing_not_justified {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) (hf : lift l b x ∈ C.feasible)
    (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) :
    C.Superior (lift l b x) l ∧ ¬ C.Justified l := by
  have hpb : C.ParetoBetter (lift l b x) l := Contract.paretoBetter_of_one hsr hsov hu
  exact ⟨Contract.superior_of_paretoBetter hpb, fun h => h.efficient ⟨_, hf, hpb⟩⟩

end HarmPrinciple

namespace HP

noncomputable abbrev hpC (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) (w : Fin 2 × Unit → Fin 2 → ℝ) :
    Contract (pers 2 kd hna) :=
  mk2T Bool Unit (fun _ => 1) (fun _ => one_pos) (fun l s b => if l then w s b else 0)
    (fun l b => l = true ∨ b ≠ 0)

def liftB (_ : Bool) (_ : Fin 2) (_ : Unit) : Bool := true

def capAll (_ : Fin 2 × Unit) (_ : Fin 2) : Prop := True

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

theorem welfare_hpC (w : Fin 2 × Unit → Fin 2 → ℝ) (l : Bool) (s : Fin 2 × Unit) (b : Fin 2) :
    (hpC kd hna w).welfare l s b = if l then w s b else 0 := rfl

theorem liftB_eq (l : Bool) (b : Fin 2) (x : Unit) : liftB l b x = true := rfl

theorem not_free (w : Fin 2 × Unit → Fin 2 → ℝ) : ¬ (hpC kd hna w).free false (0 : Fin 2) () := by
  simp

theorem value_id (w : Fin 2 × Unit → Fin 2 → ℝ) (T : ℕ) (l : Bool) :
    (hpC kd hna w).value T id l = if l then ∑ s : Fin 2 × Unit, (w s 0 + w s 1) else 0 := by
  unfold hpC mk2T
  rw [mk2_value]
  cases l <;> simp

theorem valueP_id (w : Fin 2 × Unit → Fin 2 → ℝ) (T : ℕ) (v : Fin 2 × Unit → Fin 2 → ℝ) :
    Contract.valueP (hpC kd hna w) T id v = ∑ s : Fin 2 × Unit, (v s 0 + v s 1) := by
  unfold hpC mk2T
  rw [mk2_valueP]
  simp

theorem consistent :
    SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    (∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0) ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).ExAnteFreedom capAll liftB false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).WeighedFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified true := by
  have hsr : SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () :=
    ⟨((0 : Fin 2), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  have hsov : ∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0 := fun s => by
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  have hb : ∀ s, capAll s (0 : Fin 2) := fun _ => trivial
  refine ⟨hsr, hu, hsov, (criminalizing_not_justified hsov (Set.mem_univ _) hsr hu).2,
    criminalizing_not_exAnteFreedom hb (not_free kd hna _) (Set.mem_univ _) hsr hu,
    criminalizing_not_weighed hb (not_free kd hna _) (Set.mem_univ _) hsr hu, Set.mem_univ _, fun l _ => ?_⟩
  refine Contract.not_superior_of_le fun s c => ?_
  rw [welfare_hpC, welfare_hpC]
  cases l <;> by_cases hc : c = 0 <;> simp [hc]

theorem sovereignty_needed :
    SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).Justified false ∧
    ¬ (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).ExAnteFreedom capAll liftB
      false := by
  have hsr : SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0)
      liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () :=
    ⟨((0 : Fin 2), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  refine ⟨hsr, hu, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩,
    criminalizing_not_exAnteFreedom (fun _ => trivial) (not_free kd hna _) (Set.mem_univ _) hsr hu⟩
  cases l
  · exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [value_id, value_id]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]

theorem selfRegarding_needed :
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else -3) liftB false 0 () ∧
    ¬ SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else -3) liftB false 0 () ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).Justified false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).ExAnteFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).WeighedFreedom capAll liftB false := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false
      (liftB false 0 ()) 0 s c = if c = 0 then 1 else -3 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  have hv : ∀ T, Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else -3) T id
      (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false (liftB false 0 ()) 0) =
      -4 := by
    intro T
    rw [valueP_id]
    simp only [hj]
    simp
    norm_num
  have hv0 : ∀ T, (hpC kd hna fun _ b => if b = 0 then 1 else -3).value T id false = 0 := fun T => by
    rw [value_id]; simp
  have hfree : ∀ b x, ¬ (hpC kd hna fun _ b => if b = 0 then 1 else -3).free false b x → b = 0 := by
    intro b x h
    by_contra hb
    exact h (Or.inr hb)
  refine ⟨⟨((0 : Fin 2), ()), ?_⟩, fun h => ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩, fun b x hx _ hsup => ?_,
    fun b x hx _ => ?_⟩
  · rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  · have := h ((0 : Fin 2), ()) 1 (show (1 : Fin 2) ≠ 0 by decide)
    rw [welfare_hpC, welfare_hpC, liftB_eq] at this
    norm_num at this
  · cases l
    · exact superior_irrefl _ hsup
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
      rw [value_id, value_id]
      simp
  · obtain rfl := hfree b x hx
    obtain ⟨T, h1⟩ := (Contract.PrefersP.apply hsup.1 id chooser_id).exists
    have e : Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else -3) T id
        ((hpC kd hna fun _ b => if b = 0 then 1 else -3).welfare false) =
        (hpC kd hna fun _ b => if b = 0 then 1 else -3).value T id false := rfl
    rw [e, hv0, hv] at h1
    norm_num at h1
  · obtain rfl := hfree b x hx
    exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

theorem selfRegarding_needed_strict :
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).WeighedFreedomStrict capAll liftB false := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false
      (liftB false 0 ()) 0 s c = if c = 0 then 1 else -3 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  have hv : ∀ T, Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else -3) T id
      (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false (liftB false 0 ()) 0) =
      -4 := by
    intro T
    rw [valueP_id]
    simp only [hj]
    simp
    norm_num
  have hv0 : ∀ T, (hpC kd hna fun _ b => if b = 0 then 1 else -3).value T id false = 0 := fun T => by
    rw [value_id]; simp
  intro b x hx _
  have hb : b = 0 := by
    by_contra hb
    exact hx (Or.inr hb)
  subst hb
  exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

end HP

structure Becker where
  harm : ℝ
  gain : ℝ
  wealth : ℝ
  σ : ℝ
  ρ : ℝ
  rep : ℝ
  pbar : ℝ
  harm_pos : 0 < harm
  gain_nonneg : 0 ≤ gain
  wealth_nonneg : 0 ≤ wealth
  σ_pos : 0 < σ
  ρ_pos : 0 < ρ
  rep_nonneg : 0 ≤ rep

namespace Becker

variable (P : Becker)

abbrev San : Type := {x : ℝ × ℝ // 0 ≤ x.1 ∧ x.1 ≤ P.wealth ∧ 0 ≤ x.2}

def deters (L : P.San) : Prop := P.gain ≤ L.1.1 + L.1.2

def commits (L : P.San) (s : Fin 2 × Bool) : Prop := s.2 = false ∨ ¬ P.deters L

open Classical in

noncomputable def wel (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if P.commits L s then
    (if b = s.1 then -L.1.1 - L.1.2 else -P.harm + L.1.1 - if L.1.2 < P.pbar then P.rep else 0)
  else 0

noncomputable def q (x : Bool) : ℝ := if x then P.σ else P.ρ

theorem q_pos (x : Bool) : 0 < P.q x := by
  unfold q; split_ifs; exacts [P.σ_pos, P.ρ_pos]

open Classical in

noncomputable def act (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : Bool := decide (b = s.1 ∧ P.commits L s)

open Classical in

noncomputable def pay (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (a : Bool) : ℝ :=
  if b = s.1 then (if a then P.gain - L.1.1 - L.1.2 else 0) else P.wel L s b

open Classical in

noncomputable def mal (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = s.1 ∧ P.commits L s then P.gain else 0

def sel (s : Fin 2 × Bool) (b : Fin 2) : Prop := b ≠ s.1 ∨ s.2 = true

theorem mal_nonneg (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : 0 ≤ P.mal L s b := by
  unfold mal; split_ifs; exacts [P.gain_nonneg, le_rfl]

theorem mal_good (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (h : ¬ b = s.1) : P.mal L s b = 0 := by
  unfold mal
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

theorem pay_act (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) :
    P.pay L s b (P.act L s b) = P.wel L s b + P.mal L s b := by
  by_cases hb : b = s.1
  · by_cases hc : P.commits L s
    · simp [pay, act, wel, mal, hb, hc]; ring
    · simp [pay, act, wel, mal, hb, hc]
  · simp [pay, mal, hb]

theorem self_int (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (hs : sel s b) (a : Bool) :
    P.pay L s b a ≤ P.pay L s b (P.act L s b) := by
  by_cases hb : b = s.1
  · have hx : s.2 = true := hs.resolve_left (fun h => h hb)
    by_cases hd : P.deters L
    · have hc : ¬ P.commits L s := fun h => h.elim (by simp [hx]) (fun h' => h' hd)
      unfold deters at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
    · have hc : P.commits L s := Or.inr hd
      unfold deters at hd
      push Not at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
  · simp [pay, hb]

open Classical in

theorem mostly (b : Fin 2) :
    ∑ s : Fin 2 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, q, Fintype.sum_prod_type, Fin.sum_univ_two] <;> linarith

noncomputable abbrev contract (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 2 kd hna) :=
  mk2 P.San Bool Bool P.q P.q_pos P.wel P.act P.pay P.mal sel P.mal_nonneg P.mal_good P.pay_act P.self_int
    P.mostly (fun _ _ => True)

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

theorem wel_10 (L : P.San) (x : Bool) : P.wel L (1, x) 0 = P.wel L (0, x) 1 := by
  by_cases hc : P.commits L (0, x)
  · have hc' : P.commits L (1, x) := hc
    simp [wel, hc, hc']
  · have hc' : ¬ P.commits L (1, x) := hc
    simp [wel, hc, hc']

theorem wel_11 (L : P.San) (x : Bool) : P.wel L (1, x) 1 = P.wel L (0, x) 0 := by
  by_cases hc : P.commits L (0, x)
  · have hc' : P.commits L (1, x) := hc
    simp [wel, hc, hc']
  · have hc' : ¬ P.commits L (1, x) := hc
    simp [wel, hc, hc']

theorem wel_off (L : P.San) (j : Fin 2) (x : Bool) (hc : P.commits L (j, x)) :
    P.wel L (j, x) j = -L.1.1 - L.1.2 := by
  simp [wel, hc]

open Classical in

theorem wel_vic (L : P.San) (j : Fin 2) (x : Bool) (b : Fin 2) (hc : P.commits L (j, x)) (hb : b ≠ j) :
    P.wel L (j, x) b = -P.harm + L.1.1 - if L.1.2 < P.pbar then P.rep else 0 := by
  simp [wel, hc, hb]

theorem wel_none (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (hc : ¬ P.commits L s) : P.wel L s b = 0 := by
  simp [wel, hc]

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (P.contract kd hna).value T φ L = 2 * (P.σ * (φ (P.wel L (0, true) 0) + φ (P.wel L (0, true) 1)) +
      P.ρ * (φ (P.wel L (0, false) 0) + φ (P.wel L (0, false) 1))) := by
  rw [mk2_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, P.wel_10 L, P.wel_11 L]
  unfold q
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

open Classical in

theorem value_id (T : ℕ) (L : P.San) :
    (P.contract kd hna).value T id L =
      2 * (P.σ * (if P.deters L then 0 else -P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0) +
        P.ρ * (-P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0)) := by
  rw [P.value_eq]
  have h0 : P.commits L (0, false) := Or.inl rfl
  rw [P.wel_off L 0 false h0, P.wel_vic L 0 false 1 h0 (by decide)]
  by_cases hd : P.deters L
  · have h1 : ¬ P.commits L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
    rw [P.wel_none L (0, true) 0 h1, P.wel_none L (0, true) 1 h1, ite_eq_left hd]
    simp only [id]
    ring
  · have h1 : P.commits L (0, true) := Or.inr hd
    rw [P.wel_off L 0 true h1, P.wel_vic L 0 true 1 h1 (by decide), ite_eq_right hd]
    simp only [id]
    ring

open Classical in

theorem wel_of_rep (hrep : P.rep = 0) (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) :
    P.wel L s b = if P.commits L s then (if b = s.1 then -L.1.1 - L.1.2 else -P.harm + L.1.1) else 0 := by
  simp [wel, hrep]

theorem paretoBetter_of (hrep : P.rep = 0) {L L' : P.San} (hc : P.deters L' ↔ P.deters L)
    (h1 : L'.1.1 + L'.1.2 ≤ L.1.1 + L.1.2) (h2 : L.1.1 ≤ L'.1.1)
    (hs : L'.1.1 + L'.1.2 < L.1.1 + L.1.2 ∨ L.1.1 < L'.1.1) : (P.contract kd hna).ParetoBetter L' L := by
  have hcm : ∀ s, P.commits L' s ↔ P.commits L s := fun s => by unfold commits; rw [hc]
  refine ⟨fun s b => ?_, ?_⟩
  · show P.wel L s b ≤ P.wel L' s b
    rw [P.wel_of_rep hrep, P.wel_of_rep hrep, hcm s]
    split_ifs <;> linarith
  · have h0 : ∀ L₀ : P.San, P.commits L₀ (0, false) := fun _ => Or.inl rfl
    rcases hs with hs | hs
    · refine ⟨((0 : Fin 2), false), (0 : Fin 2), ?_⟩
      show P.wel L (0, false) 0 < P.wel L' (0, false) 0
      rw [P.wel_off L 0 false (h0 L), P.wel_off L' 0 false (h0 L')]
      linarith
    · refine ⟨((0 : Fin 2), false), (1 : Fin 2), ?_⟩
      show P.wel L (0, false) 1 < P.wel L' (0, false) 1
      rw [P.wel_vic L 0 false 1 (h0 L) (by decide), P.wel_vic L' 0 false 1 (h0 L') (by decide), hrep]
      simp only [ite_self, sub_zero]
      linarith

theorem not_justified_of_fine_room (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hf : L.1.1 < P.wealth) :
    ¬ (P.contract kd hna).Justified L := by
  set d := min L.1.2 (P.wealth - L.1.1) with hd
  have hd0 : 0 < d := lt_min hp (sub_pos.2 hf)
  have hd1 : d ≤ L.1.2 := min_le_left _ _
  have hd2 : d ≤ P.wealth - L.1.1 := min_le_right _ _
  let L' : P.San := ⟨(L.1.1 + d, L.1.2 - d), by dsimp only; linarith [L.2.1], by dsimp only; linarith,
    by dsimp only; linarith⟩
  have hpb : (P.contract kd hna).ParetoBetter L' L :=
    P.paretoBetter_of kd hna hrep (by unfold deters; dsimp only [L']; constructor <;> intro h <;> linarith)
      (by dsimp only [L']; linarith) (by dsimp only [L']; linarith) (Or.inr (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

theorem not_justified_of_excess (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2)
    (hx : P.gain < L.1.1 + L.1.2) : ¬ (P.contract kd hna).Justified L := by
  set d := min L.1.2 (L.1.1 + L.1.2 - P.gain) with hd
  have hd0 : 0 < d := lt_min hp (sub_pos.2 hx)
  have hd1 : d ≤ L.1.2 := min_le_left _ _
  have hd2 : d ≤ L.1.1 + L.1.2 - P.gain := min_le_right _ _
  let L' : P.San := ⟨(L.1.1, L.1.2 - d), L.2.1, L.2.2.1, by dsimp only; linarith⟩
  have hpb : (P.contract kd hna).ParetoBetter L' L :=
    P.paretoBetter_of kd hna hrep
      (by unfold deters; dsimp only [L']; constructor <;> intro _ <;> linarith)
      (by dsimp only [L']; linarith) (by dsimp only [L']; linarith) (Or.inl (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

theorem not_justified_of_useless (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hn : ¬ P.deters L) :
    ¬ (P.contract kd hna).Justified L := by
  let L' : P.San := ⟨(L.1.1, 0), L.2.1, L.2.2.1, le_rfl⟩
  have hn' : ¬ P.deters L' := by
    unfold deters at hn ⊢
    dsimp only [L']
    linarith
  have hpb : (P.contract kd hna).ParetoBetter L' L :=
    P.paretoBetter_of kd hna hrep (iff_of_false hn' hn) (by dsimp only [L']; linarith)
      (by dsimp only [L']; linarith) (Or.inl (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

theorem prison_only_judgmentProof (hrep : P.rep = 0) {L : P.San} (hj : (P.contract kd hna).Justified L)
    (hp : 0 < L.1.2) : L.1.1 = P.wealth ∧ L.1.1 + L.1.2 = P.gain ∧ P.wealth < P.gain := by
  have hf : L.1.1 = P.wealth := by
    by_contra h
    exact P.not_justified_of_fine_room kd hna hrep hp (lt_of_le_of_ne L.2.2.1 h) hj
  have hd : P.deters L := by
    by_contra h
    exact P.not_justified_of_useless kd hna hrep hp h hj
  have he : L.1.1 + L.1.2 = P.gain := by
    by_contra h
    exact P.not_justified_of_excess kd hna hrep hp (lt_of_le_of_ne hd (Ne.symm h)) hj
  exact ⟨hf, he, by linarith⟩

theorem no_prison_of_solvent (hrep : P.rep = 0) (hw : P.gain ≤ P.wealth) {L : P.San}
    (hj : (P.contract kd hna).Justified L) : L.1.2 = 0 := by
  by_contra h
  have := P.prison_only_judgmentProof kd hna hrep hj (lt_of_le_of_ne L.2.2.2 (Ne.symm h))
  linarith [this.2.2]

def least (hw : P.wealth ≤ P.gain) : P.San :=
  ⟨(P.wealth, P.gain - P.wealth), P.wealth_nonneg, le_rfl, sub_nonneg.2 hw⟩

def DeterrencePays : Prop := P.ρ * (P.gain - P.wealth) < P.σ * P.harm

theorem veil_chooses (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (P.contract kd hna).Justified (P.least hw) ∧
      (∀ L : P.San, (P.contract kd hna).Justified L → P.deters L → L = P.least hw) ∧
      ∀ L : P.San, L ≠ P.least hw → ∀ T, (P.contract kd hna).value T id L <
        (P.contract kd hna).value T id (P.least hw) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hh := P.harm_pos
  have hdl : P.deters (P.least hw) := by unfold deters least; dsimp only; linarith
  have hlt : ∀ L : P.San, L ≠ P.least hw → ∀ T, (P.contract kd hna).value T id L <
      (P.contract kd hna).value T id (P.least hw) := by
    intro L hL T
    rw [P.value_id, P.value_id, ite_eq_left hdl, hrep]
    simp only [ite_self, sub_zero]
    have hll : (P.least hw).1.2 = P.gain - P.wealth := rfl
    rw [hll]
    by_cases hd : P.deters L
    · rw [ite_eq_left hd]
      have hgt : P.gain - P.wealth < L.1.2 := by
        unfold deters at hd
        have h1 := L.2.2.1
        rcases (show P.gain - P.wealth ≤ L.1.2 by linarith).eq_or_lt with h | h
        · exfalso
          apply hL
          have hf : L.1.1 = P.wealth := by linarith
          exact Subtype.ext (Prod.ext hf h.symm)
        · exact h
      nlinarith
    · rw [ite_eq_right hd]
      unfold DeterrencePays at hD
      nlinarith [L.2.2.2]
  refine ⟨⟨Set.mem_univ _, fun L _ hsup => ?_⟩, fun L hj hd => ?_, hlt⟩
  · by_cases hL : L = P.least hw
    · subst hL
      exact superior_irrefl _ hsup
    · exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => hlt L hL T) hsup
  · rcases L.2.2.2.eq_or_lt with h0 | h0
    · unfold deters at hd
      have hf : L.1.1 = P.wealth := le_antisymm L.2.2.1 (by linarith)
      exact Subtype.ext (Prod.ext hf (by show L.1.2 = P.gain - P.wealth; linarith))
    · obtain ⟨hf, he, -⟩ := P.prison_only_judgmentProof kd hna hrep hj h0
      exact Subtype.ext (Prod.ext hf (by show L.1.2 = P.gain - P.wealth; linarith))

theorem prefers_larger_fine (hrep : P.rep = 0) {L L' : P.San} (hp : L.1.2 = 0) (hp' : L'.1.2 = 0)
    (hd : P.deters L) (hle : L.1.1 ≤ L'.1.1) (hh : 2 * L'.1.1 ≤ P.harm) : (P.contract kd hna).Prefers L' L := by
  have hd' : P.deters L' := by unfold deters at hd ⊢; linarith
  have h0 : ∀ L₀ : P.San, P.commits L₀ (0, false) := fun _ => Or.inl rfl
  have h1 : ¬ P.commits L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
  have h1' : ¬ P.commits L' (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd')
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [P.value_eq, P.value_eq, P.wel_none L _ 0 h1, P.wel_none L _ 1 h1, P.wel_none L' _ 0 h1',
    P.wel_none L' _ 1 h1', P.wel_off L 0 false (h0 L), P.wel_vic L 0 false 1 (h0 L) (by decide),
    P.wel_off L' 0 false (h0 L'), P.wel_vic L' 0 false 1 (h0 L') (by decide), hrep, hp, hp']
  simp only [ite_self, sub_zero]
  have hsp : φ (-L.1.1) + φ (-P.harm + L.1.1) ≤ φ (-L'.1.1) + φ (-P.harm + L'.1.1) := by
    have := Contract.spread_le hφ (a := -P.harm + L'.1.1) (b := -L'.1.1) (a' := -P.harm + L.1.1) (b' := -L.1.1)
      (by linarith) (by linarith) (by linarith)
    linarith
  have hs := mul_le_mul_of_nonneg_left hsp P.ρ_pos.le
  linarith

theorem least_fine_not_justified (hrep : P.rep = 0) (hgw : P.gain < P.wealth) (hgh : 2 * P.gain < P.harm) :
    ¬ (P.contract kd hna).Justified ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ := by
  set f' := min P.wealth (P.harm / 2) with hf'
  have hf1 : f' ≤ P.wealth := min_le_left _ _
  have hf2 : f' ≤ P.harm / 2 := min_le_right _ _
  have hgf : P.gain < f' := lt_min hgw (by linarith)
  set L : P.San := ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ with hL
  let L' : P.San := ⟨(f', 0), by dsimp only; linarith [P.gain_nonneg], hf1, le_rfl⟩
  have hd : P.deters L := by unfold deters; rw [hL]; dsimp only; linarith
  have hd' : P.deters L' := by unfold deters; dsimp only [L']; linarith
  have hpref := P.prefers_larger_fine kd hna hrep (L := L) (L' := L') rfl rfl hd (by dsimp only [L']; linarith)
    (by dsimp only [L']; linarith)
  have h0 : ∀ L₀ : P.San, P.commits L₀ (0, false) := fun _ => Or.inl rfl
  have h1 : ¬ P.commits L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
  have h1' : ¬ P.commits L' (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd')
  refine fun hj => hj.2 L' (Set.mem_univ _) ⟨hpref, fun x => min x (-P.harm + f'), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  rw [P.value_eq, P.value_eq, P.wel_none L _ 0 h1, P.wel_none L _ 1 h1, P.wel_none L' _ 0 h1',
    P.wel_none L' _ 1 h1', P.wel_off L 0 false (h0 L), P.wel_vic L 0 false 1 (h0 L) (by decide),
    P.wel_off L' 0 false (h0 L'), P.wel_vic L' 0 false 1 (h0 L') (by decide), hrep]
  simp only [ite_self, sub_zero, hL, L']
  have hρ := P.ρ_pos
  have e1 : min (-P.gain) (-P.harm + f') = -P.harm + f' := min_eq_right (by linarith)
  have e2 : min (-P.harm + P.gain) (-P.harm + f') = -P.harm + P.gain := min_eq_left (by linarith)
  have e3 : min (-f') (-P.harm + f') = -P.harm + f' := min_eq_right (by linarith)
  rw [e1, e2, e3, min_self]
  nlinarith

theorem incapacitation_needed :
    ∃ P : Becker, P.gain ≤ P.wealth ∧ ∃ L : P.San, (P.contract kd hna).Justified L ∧ 0 < L.1.2 := by
  let P : Becker := ⟨1, 0, 0, 1, 1, 2, 1, one_pos, le_rfl, le_rfl, one_pos, one_pos, two_pos.le⟩
  let L : P.San := ⟨(0, 1), le_rfl, le_rfl, zero_le_one⟩
  have hdet : ∀ L' : P.San, P.deters L' := fun L' => by
    show (0 : ℝ) ≤ L'.1.1 + L'.1.2
    linarith [L'.2.1, L'.2.2.2]
  have hv : ∀ (L' : P.San) T, (P.contract kd hna).value T id L' =
      2 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0) := fun L' T => by
    rw [P.value_id, ite_eq_left (hdet L')]
    show 2 * (1 * 0 + 1 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0)) = _
    ring
  refine ⟨P, le_rfl, L, ⟨Set.mem_univ _, fun L' _ hsup => ?_⟩, zero_lt_one⟩
  by_cases hL : L' = L
  · subst hL
    exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [hv, hv]
    have hf : L'.1.1 = 0 := le_antisymm L'.2.2.1 L'.2.1
    have hp1 : L'.1.2 ≠ 1 := fun h => hL (Subtype.ext (Prod.ext hf h))
    show 2 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0) < 2 * (-1 - 1 - if (1 : ℝ) < 1 then 2 else 0)
    rw [ite_eq_right (lt_irrefl _)]
    split_ifs with h
    · linarith [L'.2.2.2]
    · have : 1 < L'.1.2 := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp1)
      linarith

theorem sanctions_consistent :
    (∃ P : Becker, P.rep = 0 ∧ P.wealth < P.gain ∧ P.DeterrencePays ∧
      ∃ L : P.San, (P.contract kd hna).Justified L ∧ L.1 = (1, 1)) ∧
    (∃ P : Becker, P.rep = 0 ∧ P.gain ≤ P.wealth ∧ P.DeterrencePays ∧
      ∃ L : P.San, (P.contract kd hna).Justified L ∧ L.1 = (1, 0)) := by
  constructor
  · let P : Becker := ⟨4, 2, 1, 2, 1, 0, 1, by norm_num, by norm_num, zero_le_one, two_pos, one_pos, le_rfl⟩
    have hw : P.wealth ≤ P.gain := by norm_num [P]
    have hD : P.DeterrencePays := by unfold DeterrencePays; norm_num [P]
    exact ⟨P, rfl, by norm_num [P], hD, P.least hw, (P.veil_chooses kd hna rfl hw hD).1,
      by simp [least, P]; norm_num⟩
  · let P : Becker := ⟨4, 1, 1, 2, 1, 0, 1, by norm_num, zero_le_one, zero_le_one, two_pos, one_pos, le_rfl⟩
    have hw : P.wealth ≤ P.gain := le_rfl
    have hD : P.DeterrencePays := by unfold DeterrencePays; norm_num [P]
    exact ⟨P, rfl, le_rfl, hD, P.least hw, (P.veil_chooses kd hna rfl hw hD).1, by simp [least, P]⟩

theorem value_kind_free (kd' : Fin 2 → Kind) (hna' : ∀ b, kd' b ≠ .animal) (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (P.contract kd hna).value T φ L = (P.contract kd' hna').value T φ L := by
  rw [mk2_value, mk2_value]

theorem justified_kind_free (kd' : Fin 2 → Kind) (hna' : ∀ b, kd' b ≠ .animal) (L : P.San) :
    (P.contract kd hna).Justified L ↔ (P.contract kd' hna').Justified L :=
  (General.Lift.ofValueEq (C := P.contract kd' hna') (C' := P.contract kd hna) id Function.surjective_id
    (fun _ => Iff.rfl) fun T φ L => P.value_kind_free kd hna kd' hna' T φ L).justified_iff L

theorem ai_human_not_animal : ∀ b, (![.ai, .human] : Fin 2 → Kind) b ≠ .animal := by
  intro b; fin_cases b <;> simp

theorem ai_least (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (P.contract ![.ai, .human] ai_human_not_animal).Justified (P.least hw) ∧
      (∀ L : P.San, (P.contract ![.ai, .human] ai_human_not_animal).Justified L → P.deters L → L = P.least hw) ∧
      (P.gain ≤ P.wealth → ∀ L : P.San, (P.contract ![.ai, .human] ai_human_not_animal).Justified L →
        L.1.2 = 0) :=
  ⟨(P.veil_chooses _ _ hrep hw hD).1, (P.veil_chooses _ _ hrep hw hD).2.1,
    fun hs _ hj => P.no_prison_of_solvent _ _ hrep hs hj⟩

end Becker

section Lineages

variable {W : World} {C : Contract W}

theorem chance_eq_standing_div (b : W.Being) : C.chance b = C.standing (W.lineage b) / copies b := by
  have h := Contract.copies_mul_chance (C := C) b
  have hk : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hk.ne', mul_comm]
  exact h

theorem copy_share (b : W.Being) (u : ℝ) :
    C.chance b * u = (1 / (copies b : ℝ)) * ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.chance c * u := by
  rw [← Finset.sum_mul]
  have hs : ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.chance c = C.standing (W.lineage b) :=
    C.standing_split _
  rw [hs, chance_eq_standing_div]
  ring

theorem copy_weight_le (b : W.Being) : C.chance b ≤ C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  have hk : (1 : ℝ) ≤ copies b := by exact_mod_cast copies_pos b
  nlinarith [C.chance_pos b]

theorem copy_weight_lt (b : W.Being) (h : 1 < copies b) : C.chance b < C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  have hk : (1 : ℝ) < copies b := by exact_mod_cast h
  nlinarith [C.chance_pos b]

end Lineages

section Decider

def Deterred (g α F s : ℝ) : Prop := g ≤ α * F + s

theorem deterred_ai_alone_iff (g F s : ℝ) : Deterred g 0 F s ↔ g ≤ s := by
  simp [Deterred]

theorem not_deterred_ai_alone {g : ℝ} (hg : 0 < g) (F : ℝ) : ¬ Deterred g 0 F 0 := by
  simp [Deterred]; linarith

theorem entity_fine_deters_iff (g α F : ℝ) : Deterred g α F 0 ↔ g ≤ α * F := by
  simp [Deterred]

theorem aligned_deterred_iff {α G F : ℝ} (hα : 0 < α) : Deterred (α * G) α F 0 ↔ G ≤ F := by
  rw [entity_fine_deters_iff]
  exact mul_le_mul_iff_right₀ hα

theorem unaligned_not_deterred {α G g₀ : ℝ} (hg₀ : 0 < g₀) : ¬ Deterred (α * G + g₀) α G 0 := by
  simp [Deterred]; linarith

theorem entity_fine_cannot_deter {g α A : ℝ} (hα : 0 ≤ α) (h : α * A < g) {F : ℝ} (hF : F ≤ A) :
    ¬ Deterred g α F 0 := by
  unfold Deterred
  nlinarith [mul_le_mul_of_nonneg_left hF hα]

theorem individual_needed {g α A : ℝ} (hα : 0 ≤ α) (h : α * A < g) :
    (∀ F, F ≤ A → ∀ s, Deterred g α F s → g - α * A ≤ s) ∧ 0 < g - α * A ∧ Deterred g α A (g - α * A) := by
  refine ⟨fun F hF s hd => ?_, by linarith, by unfold Deterred; linarith⟩
  unfold Deterred at hd
  nlinarith [mul_le_mul_of_nonneg_left hF hα]

theorem no_share_individual {g : ℝ} (F s : ℝ) : Deterred g 0 F s ↔ g ≤ s :=
  deterred_ai_alone_iff g F s

theorem entity_fine_borne {ι : Type*} [DecidableEq ι] (M : Finset ι) (θ : ι → ℝ) (hθ : ∑ b ∈ M, θ b = 1) (F : ℝ)
    {k : ι} (hk : k ∈ M) : ∑ b ∈ M, θ b * F = F ∧ ∑ b ∈ M.erase k, θ b * F = (1 - θ k) * F := by
  have h1 : ∑ b ∈ M, θ b * F = F := by rw [← Finset.sum_mul, hθ, one_mul]
  refine ⟨h1, ?_⟩
  have h2 := Finset.add_sum_erase M (fun b => θ b * F) hk
  linarith

theorem disgorgement (θ G : ℝ) : θ * G - θ * G = 0 := sub_self _

theorem excess_burden {θ G F : ℝ} (hθ : 0 < θ) (hF : G < F) : θ * G - θ * F < 0 := by
  nlinarith

theorem unaligned_fine_exceeds_gain {α G g₀ F : ℝ} (hα : 0 < α) (hg₀ : 0 < g₀) (hd : Deterred (α * G + g₀) α F 0) :
    G < F := by
  unfold Deterred at hd
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_left h hα.le]

end Decider

theorem entity_sanction_through_beings {W : World} {C : Contract W} {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) (e : W.Entity) :
    (∀ T φ, C.value T φ l' = C.value T φ l) ∧ (W.members e).Nonempty :=
  ⟨fun T φ => Contract.value_congr h T φ, W.entity_backed e⟩

section Controller

variable {X : Type*}

def socialCost (c π : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + π x * h

theorem controller_insured_iff {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {s : ℝ} {x : X} :
    (∀ s', 0 ≤ s' → ∀ x', u s' - s' * c x' - s' * (π x' * h) ≤ u s - s * c x - s * (π x * h)) ↔
      ∀ s', 0 ≤ s' → ∀ x', u s' - s' * socialCost c π h x' ≤ u s - s * socialCost c π h x :=
  General.Shared.controller_insured_iff

end Controller

@[deprecated (since := "2026-12-11")] alias home := Worlds.home
@[deprecated (since := "2026-12-11")] alias home_lives := Worlds.home_lives
@[deprecated (since := "2026-12-11")] alias pers := Worlds.pers
@[deprecated (since := "2026-12-11")] alias upto_pers := Worlds.upto_pers
@[deprecated (since := "2026-12-11")] alias mk := Worlds.mkPers

end Lex.Criminal
