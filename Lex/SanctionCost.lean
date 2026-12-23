import Lex.HigherMinimum
import Lex.TRulesCut

namespace Lex.SanctionCost

open Finset Contract FiniteLots Filter

section Tables

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {m : ℝ}

noncomputable def cost (P : Finset ι) (w x y : ι → ℝ) : ℝ := ∑ i ∈ P, w i * max (y i - x i) 0

noncomputable def spared (P : Finset ι) (w x y : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i ∈ P, if x i ≤ m then w i * max (x i - y i) 0 else 0

theorem weak_of_repaid (hw : ∀ i ∈ P, 0 ≤ w i) (hpay : ∀ i ∈ P, x i < y i → m ≤ x i)
    (hs : cost P w x y ≤ spared P w x y m) : Weak P w x y := by
  refine weak_iff_caps.2 fun k => ?_
  rcases le_or_gt k m with hk | hk
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rcases lt_or_ge (x i) (y i) with h | h
    · rw [min_eq_right (hk.trans (hpay i hi h))]; exact min_le_right _ _
    · exact min_le_min_right k h
  · have key : ∑ i ∈ P, ((if x i ≤ m then w i * max (x i - y i) 0 else 0) - w i * max (y i - x i) 0) ≤
        ∑ i ∈ P, (w i * min (x i) k - w i * min (y i) k) := by
      refine sum_le_sum fun i hi => ?_
      have h0 := hw i hi
      rw [← mul_sub]
      split_ifs with hm
      · rw [← mul_sub, min_eq_left (hm.trans hk.le)]
        refine mul_le_mul_of_nonneg_left ?_ h0
        rcases le_total (x i) (y i) with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith [min_le_left (y i) k]
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith [min_le_left (y i) k]
      · rw [zero_sub, ← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ h0
        rcases le_total (x i) (y i) with h | h
        · rw [max_eq_left (by linarith)]
          rcases min_cases (x i) k with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
          · linarith [min_le_left (y i) k]
          · linarith [min_le_right (y i) k]
        · rw [max_eq_right (by linarith)]; linarith [min_le_min_right k h]
    rw [sum_sub_distrib, sum_sub_distrib] at key
    unfold cost spared at hs
    linarith

theorem strict_at (hw : ∀ i ∈ P, 0 ≤ w i) (hpay : ∀ i ∈ P, x i < y i → m ≤ x i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j)
    (hlt : y j < x j) (hjm : y j < m) : ∑ i ∈ P, w i * min (y i) m < ∑ i ∈ P, w i * min (x i) m := by
  refine sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)) ⟨j, hj, mul_lt_mul_of_pos_left ?_ hwj⟩
  · rcases lt_or_ge (x i) (y i) with h | h
    · rw [min_eq_right (hpay i hi h)]; exact min_le_right _ _
    · exact min_le_min_right m h
  · rw [min_eq_left hjm.le]; exact lt_min hlt hjm

theorem no_payer (hw : ∀ i ∈ P, 0 ≤ w i) (hs : cost P w x y ≤ spared P w x y m)
    (hno : ∀ i ∈ P, 0 < w i → y i < x i → m ≤ y i) : ∀ i ∈ P, 0 < w i → y i ≤ x i := by
  have h0 : spared P w x y m ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    split_ifs with h
    · rcases eq_or_lt_of_le (hw i hi) with e | e
      · rw [← e, zero_mul]
      · refine mul_nonpos_of_nonneg_of_nonpos e.le (max_le ?_ le_rfl)
        by_contra hc
        linarith [hno i hi e (by linarith)]
    · exact le_rfl
  have hz : ∀ i ∈ P, 0 ≤ w i * max (y i - x i) 0 := fun i hi => mul_nonneg (hw i hi) (le_max_right _ _)
  intro i hi hwi
  have h1 := (sum_eq_zero_iff_of_nonneg hz).1 (le_antisymm (hs.trans h0) (sum_nonneg hz)) i hi
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h hwi.ne'
  · linarith [le_max_left (y i - x i) 0]

theorem sup_of_repaid (hw : ∀ i ∈ P, 0 ≤ w i) (hpay : ∀ i ∈ P, x i < y i → m ≤ x i)
    (hs : cost P w x y ≤ spared P w x y m) (hg : ∃ i ∈ P, 0 < w i ∧ y i < x i) : Sup P w x y := by
  by_cases h : ∃ j ∈ P, 0 < w j ∧ y j < x j ∧ y j < m
  · obtain ⟨j, hj, hwj, h1, h2⟩ := h
    exact sup_iff_caps.2 ⟨weak_iff_caps.1 (weak_of_repaid hw hpay hs), m, strict_at hw hpay hj hwj h1 h2⟩
  · push Not at h
    have hn := no_payer hw hs h
    obtain ⟨j, hj, hwj, h1⟩ := hg
    refine ⟨weak_of_repaid hw hpay hs, id, chooser_id, sum_lt_sum (fun i hi => ?_) ⟨j, hj, mul_lt_mul_of_pos_left h1 hwj⟩⟩
    rcases eq_or_lt_of_le (hw i hi) with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hn i hi e) e.le

theorem not_weak_of_mean (h : ∑ i ∈ P, w i * x i < ∑ i ∈ P, w i * y i) : ¬ Weak P w x y :=
  fun hW => absurd hW.mean (not_le.2 h)

end Tables

section Convicted

theorem convicted_weak {φ : ℝ → ℝ} (hφ : Chooser φ) {p q r a b z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (hba : b ≤ a)
    (he : q * b ≤ p * a) : p * φ (z - a) + (r - p) * φ z ≤ q * φ (z - b) + (r - q) * φ z := by
  linarith [(Chooser.drops_iff (w := z) hq hp hb (hb.trans hba)).2 (Or.inr (Or.inr ⟨hba, he⟩)) φ hφ]

end Convicted

section InContract

variable {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ} {off : C.State → W.Being → Prop} {m : ℝ}

open Classical in

noncomputable def costT (C : Contract W) (u v : C.State → W.Being → ℝ) (off : C.State → W.Being → Prop) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, if off s b then 0 else C.prob s * C.chance b * max (v s b - u s b) 0

open Classical in

noncomputable def sparedT (C : Contract W) (u v : C.State → W.Being → ℝ) (off : C.State → W.Being → Prop) (m : ℝ)
    (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T,
    if ¬ off s b ∧ u s b ≤ m then C.prob s * C.chance b * max (u s b - v s b) 0 else 0

open Classical in

noncomputable def offValue (C : Contract W) (v : C.State → W.Being → ℝ) (off : C.State → W.Being → Prop) (T : ℕ)
    (φ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, if off s b then C.prob s * C.chance b * φ (v s b) else 0

structure Repaid (C : Contract W) (u v : C.State → W.Being → ℝ) (off : C.State → W.Being → Prop) (m : ℝ) : Prop where

  offenders : ∀ᶠ T in atTop, ∀ φ, Chooser φ → offValue C v off T φ ≤ offValue C u off T φ

  payers : ∀ s b, ¬ off s b → u s b < v s b → m ≤ u s b

  repaid : ∀ᶠ T in atTop, costT C u v off T ≤ sparedT C u v off m T

  someone : ∃ s b, ¬ off s b ∧ v s b < u s b

open Classical in
theorem valueP_split (z : C.State → W.Being → ℝ) (T : ℕ) (φ : ℝ → ℝ) :
    valueP C T φ z = offValue C z off T φ +
      ∑ q ∈ (C.states ×ˢ W.upto T).filter fun q => ¬ off q.1 q.2, C.prob q.1 * C.chance q.2 * φ (z q.1 q.2) := by
  unfold valueP offValue
  rw [sum_filter, sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ => by by_cases h : off s b <;> simp [h]

theorem Repaid.superior (R : Repaid C u v off m) : SuperiorP C u v := by
  classical
  let P : ℕ → Finset (C.State × W.Being) := fun T => (C.states ×ˢ W.upto T).filter fun q => ¬ off q.1 q.2
  let w : C.State × W.Being → ℝ := fun q => C.prob q.1 * C.chance q.2
  let x : C.State × W.Being → ℝ := fun q => u q.1 q.2
  let y : C.State × W.Being → ℝ := fun q => v q.1 q.2
  have hw : ∀ q, 0 < w q := fun q => C.weight_pos q.1 q.2
  have hpay : ∀ T, ∀ q ∈ P T, x q < y q → m ≤ x q := fun T q hq h => R.payers _ _ (mem_filter.1 hq).2 h
  have hc : ∀ T, costT C u v off T = cost (P T) w x y := fun T => by
    unfold costT cost
    rw [sum_filter, sum_product]
    exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by by_cases h : off s b <;> simp [h, w, x, y]
  have hsp : ∀ T, sparedT C u v off m T = spared (P T) w x y m := fun T => by
    unfold sparedT spared
    rw [sum_filter, sum_product]
    exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by by_cases h : off s b <;> simp [h, w, x, y]
  have hrep : ∀ᶠ T in atTop, cost (P T) w x y ≤ spared (P T) w x y m := R.repaid.mono fun T h => by
    rwa [hc, hsp] at h
  have hmem : ∀ s b, ¬ off s b → ∀ T, W.gen b ≤ T → (s, b) ∈ P T := fun s b h T hT =>
    mem_filter.2 ⟨mem_product.2 ⟨C.mem_states s, W.mem_upto.2 hT⟩, h⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [R.offenders, hrep] with T h1 h2 φ hφ
    rw [valueP_split (off := off) v, valueP_split (off := off) u]
    exact add_le_add (h1 φ hφ) (weak_of_repaid (fun q _ => (hw q).le) (hpay T) h2 φ hφ)
  · by_cases h : ∃ s b, ¬ off s b ∧ v s b < u s b ∧ v s b < m
    · obtain ⟨s, b, h0, h1, h2⟩ := h
      refine ⟨_, chooser_min m, ?_⟩
      filter_upwards [R.offenders, eventually_ge_atTop (W.gen b)] with T h3 hT
      rw [valueP_split (off := off) v, valueP_split (off := off) u]
      exact add_lt_add_of_le_of_lt (h3 _ (chooser_min m))
        (strict_at (fun q _ => (hw q).le) (hpay T) (hmem s b h0 T hT) (hw _) h1 h2)
    · push Not at h
      obtain ⟨s, b, h0, h1⟩ := R.someone
      refine ⟨id, chooser_id, ?_⟩
      filter_upwards [R.offenders, hrep, eventually_ge_atTop (W.gen b)] with T h3 h4 hT
      rw [valueP_split (off := off) v, valueP_split (off := off) u]
      have hn := no_payer (fun q _ => (hw q).le) h4 fun q hq _ hlt => h q.1 q.2 (mem_filter.1 hq).2 hlt
      exact add_lt_add_of_le_of_lt (h3 _ chooser_id) (sum_lt_sum
        (fun q hq => mul_le_mul_of_nonneg_left (hn q hq (hw q)) (hw q).le)
        ⟨(s, b), hmem s b h0 T hT, mul_lt_mul_of_pos_left h1 (hw (s, b))⟩)

theorem Repaid.superior_expost {lR lT : C.Law} (R : Repaid C (C.welfare lR) (C.welfare lT) off m) : C.Superior lR lT :=
  R.superior

theorem Repaid.superior_averaged {cap : W.Being → Prop} {lR lT : C.Law}
    (R : Repaid C (C.apgProfile cap (C.welfare lR)) (C.apgProfile cap (C.welfare lT)) off m) : C.SuperiorAPG cap lR lT :=
  R.superior

open Classical in

theorem offenders_weak {D S S' : W.Being → Finset C.State} {z a r : W.Being → ℝ}
    (hoff : ∀ s b, off s b ↔ s ∈ D b) (hS : ∀ b, S b ⊆ D b) (hS' : ∀ b, S' b ⊆ D b)
    (hv : ∀ b, ∀ s ∈ D b, v s b = if s ∈ S b then z b - a b else z b)
    (hu : ∀ b, ∀ s ∈ D b, u s b = if s ∈ S' b then z b - r b else z b)
    (hr : ∀ b, 0 ≤ r b) (hra : ∀ b, r b ≤ a b)
    (he : ∀ b, (∑ s ∈ S' b, C.prob s) * r b ≤ (∑ s ∈ S b, C.prob s) * a b) (T : ℕ) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    offValue C v off T φ ≤ offValue C u off T φ := by
  have key : ∀ (g : C.State → W.Being → ℝ) (Q : W.Being → Finset C.State) (c : W.Being → ℝ), (∀ b, Q b ⊆ D b) →
      (∀ b, ∀ s ∈ D b, g s b = if s ∈ Q b then z b - c b else z b) → offValue C g off T φ = ∑ b ∈ W.upto T, C.chance b *
        ((∑ s ∈ Q b, C.prob s) * φ (z b - c b) + ((∑ s ∈ D b, C.prob s) - ∑ s ∈ Q b, C.prob s) * φ (z b)) := by
    intro g Q c hQ hg
    unfold offValue
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have e1 : ∑ s ∈ C.states, (if off s b then C.prob s * C.chance b * φ (g s b) else 0) =
        ∑ s ∈ D b, C.prob s * C.chance b * φ (g s b) := by
      rw [← sum_filter]
      exact sum_congr (by ext s; simp [hoff, C.mem_states]) fun _ _ => rfl
    rw [e1, ← sum_sdiff (hQ b), ← sum_sdiff (hQ b) (f := fun s => C.prob s)]
    have e2 : ∑ s ∈ D b \ Q b, C.prob s * C.chance b * φ (g s b) = (∑ s ∈ D b \ Q b, C.prob s) * (C.chance b * φ (z b)) := by
      rw [sum_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [hg b s (mem_sdiff.1 hs).1, ite_eq_right (mem_sdiff.1 hs).2]; ring
    have e3 : ∑ s ∈ Q b, C.prob s * C.chance b * φ (g s b) = (∑ s ∈ Q b, C.prob s) * (C.chance b * φ (z b - c b)) := by
      rw [sum_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [hg b s (hQ b hs), ite_eq_left hs]; ring
    rw [e2, e3]; ring
  rw [key v S a hS hv, key u S' r hS' hu]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (convicted_weak hφ (sum_nonneg fun s _ => (C.prob_pos s).le) (sum_nonneg fun s _ => (C.prob_pos s).le) (hr b) (hra b) (he b)) (C.chance_pos b).le

def Premise (C : Contract W) (read : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (permits : C.Law → Prop) : Prop :=
  ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, ¬ permits lR ∧
    ∃ off m, Repaid C (read (C.welfare lR)) (read (C.welfare lT)) off m

variable {permits : C.Law → Prop} {cap : W.Being → Prop}

theorem Premise.not_justified (h : Premise C id permits) {l : C.Law} (hl : C.Justified l) : ¬ permits l := fun hp => by
  obtain ⟨lR, hR, -, off, m, R⟩ := h l hl.1 hp
  exact hl.2 lR hR R.superior_expost

theorem Premise.not_justified_averaged (h : Premise C (C.apgProfile cap) permits) {l : C.Law} (hl : C.JustifiedAPG cap l) :
    ¬ permits l := fun hp => by
  obtain ⟨lR, hR, -, off, m, R⟩ := h l hl.1 hp
  exact hl.2 lR hR R.superior_averaged

theorem Premise.not_kept (h : Premise C id permits) {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ} (hS : ∀ l ∈ S, C.Justified l) {l : C.Law}
    (hl : l ∈ OrderOfDecision C A S compt t) : ¬ permits l := h.not_justified (hS l hl.1)

theorem Repaid.of_le (h : ∀ s b, v s b ≤ u s b) (hs : ∃ s b, v s b < u s b) : Repaid C u v (fun _ _ => False) 0 := by
  classical
  refine ⟨Eventually.of_forall fun T φ _ => ?_, fun s b _ h' => absurd h' (not_lt.2 (h s b)),
    Eventually.of_forall fun T => ?_, ?_⟩
  · simp [offValue]
  · refine (sum_nonpos fun s _ => sum_nonpos fun b _ => ?_).trans (sum_nonneg fun s _ => sum_nonneg fun b _ => ?_)
    · rw [ite_eq_right not_false, max_eq_right (sub_nonpos.2 (h s b)), mul_zero]
    · split_ifs
      exacts [mul_nonneg (C.weight_pos s b).le (le_max_right _ _), le_rfl]
  · obtain ⟨s, b, h'⟩ := hs; exact ⟨s, b, not_false, h'⟩

theorem Premise.of_dt (h : TRulesCut.DT C permits) : Premise C id permits := fun lT hT hp => by
  obtain ⟨lR, hR, hn, R, h0, s, b, hb⟩ := h.reversible lT hT hp
  have e : ∀ s b, C.welfare lR s b = C.welfare lT s b + R.gain s b := fun s b => by
    rw [R.welfare_eq, (h0 s b).1, (h0 s b).2]; unfold TortureSanction.Regime.gain; ring
  refine ⟨lR, hR, hn, _, _, Repaid.of_le (fun s b => ?_) ⟨s, b, ?_⟩⟩
  · show C.welfare lT s b ≤ C.welfare lR s b
    rw [e]; linarith [R.gain_nonneg s b]
  · show C.welfare lT s b < C.welfare lR s b
    rw [e]; linarith

end InContract

namespace Example

open Checks.TwoOffices (world)
open HigherMinimum.Example (tab)

noncomputable abbrev cX (X : Bool → Fin 5 → ℝ) : Contract world := SmallTable.mk (tab X)

variable {X : Bool → Fin 5 → ℝ}

theorem lots (l l' : Bool) :
    OnLots (cX X) ((cX X).welfare l) ((cX X).welfare l') univ (fun _ => 3) (X l) (X l') :=
  HigherMinimum.Example.lots univ (fun _ _ => rfl) (fun _ _ => rfl) fun c hc => absurd (mem_univ c) hc

theorem sup_iff (l l' : Bool) : (cX X).Superior l l' ↔ Sup univ (fun _ => 3) (X l) (X l') := superior_iff (lots l l')

theorem only {l : Bool} (h : (cX X).Superior l (!l)) (l' : Bool) : (cX X).Justified l' ↔ l' = l := by
  constructor
  · intro hj
    by_contra hne
    have : l' = !l := by cases l <;> cases l' <;> simp_all
    exact hj.2 l (Set.mem_univ _) (this ▸ h)
  · rintro rfl
    refine ⟨Set.mem_univ _, fun l'' _ hs => ?_⟩
    by_cases e : l'' = l'
    · subst e; exact superior_irrefl _ hs
    · have : l'' = !l' := by cases l' <;> cases l'' <;> simp_all
      subst this
      exact ((sup_iff _ _).1 hs).not_symm ((sup_iff _ _).1 h)

noncomputable def Xa : Bool → Fin 5 → ℝ
  | true => ![-1, 0, 0, 0, 0]
  | false => ![0, -2, 0, 0, 0]

theorem cost_unbounded (l : Bool) : (cX Xa).Justified l ↔ l = true := by
  refine only ((sup_iff _ _).2 (sup_iff_caps.2 ⟨fun k => ?_, 0, ?_⟩)) l
  · simp only [Xa, Fin.sum_univ_five, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num only [min_def]
    split_ifs <;> linarith
  · norm_num [Xa, Fin.sum_univ_five, min_def]

noncomputable def Xb : Bool → Fin 5 → ℝ
  | true => ![1, 1, 0, 0, 0]
  | false => ![0, 0, 2, 0, 0]

theorem level_before : (cost univ (fun _ => 3) (Xb false) (Xb true) = 6 ∧
      ∑ i, (3 : ℝ) * max (Xb false i - Xb true i) 0 = 6 ∧ (∀ i, Xb false i < Xb true i → Xb true 2 ≤ Xb false i)) ∧
    ∀ l, (cX Xb).Justified l ↔ l = true := by
  refine ⟨⟨by norm_num [cost, Xb, Fin.sum_univ_five], by norm_num [Xb, Fin.sum_univ_five], fun i _ => ?_⟩, fun l => ?_⟩
  · fin_cases i <;> norm_num [Xb]
  · refine only ((sup_iff _ _).2 (sup_iff_caps.2 ⟨fun k => ?_, 1, ?_⟩)) l
    · simp only [Xb, Fin.sum_univ_five, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num only [min_def]
      split_ifs <;> linarith
    · norm_num [Xb, Fin.sum_univ_five, min_def]

noncomputable def Xc : Bool → Fin 5 → ℝ
  | true => ![0, 3, 3, 3, 9]
  | false => ![6, 1, 1, 1, 9]

theorem payer_below : cost univ (fun _ => 3) (Xc false) (Xc true) = 18 ∧
    ∑ i, (3 : ℝ) * max (Xc false i - Xc true i) 0 = 18 ∧ ∀ l, (cX Xc).Justified l := by
  have h1 : ¬ (cX Xc).Superior true false := fun h => by
    have := weak_iff_caps.1 ((sup_iff _ _).1 h).1 1
    norm_num [Xc, Fin.sum_univ_five, min_def] at this
  have h2 : ¬ (cX Xc).Superior false true := fun h => by
    have := weak_iff_caps.1 ((sup_iff _ _).1 h).1 3
    norm_num [Xc, Fin.sum_univ_five, min_def] at this
  refine ⟨by norm_num [cost, Xc, Fin.sum_univ_five], by norm_num [Xc, Fin.sum_univ_five], fun l => ⟨Set.mem_univ _,
    fun l' _ h => ?_⟩⟩
  cases l <;> cases l'
  exacts [superior_irrefl _ h, h1 h, h2 h, superior_irrefl _ h]

noncomputable def wA (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then (if l then (if s = 0 then 5 - 4 else 5) else if s ∈ ({0, 1} : Finset (Fin 3)) then 5 - 2 else 5)
  else if l then (![0, 3, 10, 7, 0] : Fin 5 → ℝ) b else (![1, 2, 11, 7, 0] : Fin 5 → ℝ) b

noncomputable abbrev cA : Contract world := SmallTable.mk wA

theorem wA_other (l : Bool) (s : Fin 3) {b : Fin 5} (hb : b ≠ 4) :
    wA l s b = if l then (![0, 3, 10, 7, 0] : Fin 5 → ℝ) b else (![1, 2, 11, 7, 0] : Fin 5 → ℝ) b := by
  unfold wA; rw [ite_eq_right hb]

theorem payersA (s : Fin 3) (b : Fin 5) (hb : b ≠ 4) (h : wA false s b < wA true s b) : 1 ≤ wA false s b := by
  rw [wA_other _ _ hb, wA_other _ _ hb] at h
  rw [wA_other _ _ hb]
  fin_cases b <;> first | (exfalso; norm_num at h; done) | norm_num

theorem costA : ∑ s : Fin 3, ∑ b : Fin 5, (if b = 4 then 0 else 1 * max (wA true s b - wA false s b) 0) = 3 := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]
  norm_num [wA]

theorem sparedA : 3 ≤ ∑ s : Fin 3, ∑ b : Fin 5,
    (if ¬ b = 4 ∧ wA false s b ≤ 1 then 1 * max (wA false s b - wA true s b) 0 else 0) := by
  have h : ∀ s : Fin 3, 1 ≤ ∑ b : Fin 5,
      (if ¬ b = 4 ∧ wA false s b ≤ 1 then 1 * max (wA false s b - wA true s b) 0 else 0) := fun s => by
    refine le_trans ?_ (single_le_sum (f := fun b : Fin 5 =>
      if ¬ b = 4 ∧ wA false s b ≤ 1 then 1 * max (wA false s b - wA true s b) 0 else 0) (fun b _ => ?_) (mem_univ 0))
    · norm_num [wA]
    · split_ifs
      exacts [mul_nonneg zero_le_one (le_max_right _ _), le_rfl]
  rw [Fin.sum_univ_three]; linarith [h 0, h 1, h 2]

theorem repaidA : Repaid cA (cA.welfare false) (cA.welfare true) (fun _ b => b = (4 : Fin 5)) 1 := by
  classical
  have hp : ∀ s b, cA.prob s * cA.chance b = 1 := fun _ _ => mul_one 1
  have hw : ∀ l s b, cA.welfare l s b = wA l s b := fun _ _ _ => rfl
  have hu : ∀ T, world.upto T = univ := fun T => Checks.TwoOffices.upto_eq T
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, fun s b hb h => ?_, Eventually.of_forall fun T => ?_, ⟨(0 : Fin 3),
    (0 : Fin 5), by decide, ?_⟩⟩
  · refine offenders_weak (D := fun b => if b = (4 : Fin 5) then univ else ∅)
      (S := fun b => if b = (4 : Fin 5) then ({0} : Finset (Fin 3)) else ∅)
      (S' := fun b => if b = (4 : Fin 5) then ({0, 1} : Finset (Fin 3)) else ∅)
      (z := fun _ => 5) (a := fun _ => 4) (r := fun _ => 2) (fun s b => ?_) (fun b => ?_) (fun b => ?_) (fun b s hs => ?_)
      (fun b s hs => ?_) (fun _ => by norm_num) (fun _ => by norm_num) (fun b => ?_) T hφ
    · by_cases h : b = (4 : Fin 5) <;> simp [h]
    · by_cases h : b = (4 : Fin 5) <;> simp [h]
    · by_cases h : b = (4 : Fin 5) <;> simp [h]
    · by_cases h : b = (4 : Fin 5)
      · rw [hw]; simp [h, wA]
      · simp [h] at hs
    · by_cases h : b = (4 : Fin 5)
      · rw [hw]; simp [h, wA]
      · simp [h] at hs
    · by_cases h : b = (4 : Fin 5)
      · simp only [h, ite_true]
        rw [sum_singleton, sum_pair (by decide)]
        show ((1 : ℝ) + 1) * 2 ≤ 1 * 4
        norm_num
      · simp [h]
  · exact payersA s b hb h
  · have e1 : costT cA (cA.welfare false) (cA.welfare true) (fun _ b => b = (4 : Fin 5)) T = 3 := by
      refine Eq.trans ?_ costA
      unfold costT
      rw [hu]
      exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by rw [hp]; congr
    have e2 : 3 ≤ sparedT cA (cA.welfare false) (cA.welfare true) (fun _ b => b = (4 : Fin 5)) 1 T := by
      refine sparedA.trans (le_of_eq ?_)
      unfold sparedT
      rw [hu]
      exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by rw [hp]; congr
    rw [e1]; exact e2
  · rw [hw, hw]; norm_num [wA]

theorem rich_spared : Premise cA id (fun l => l = true) ∧ (∀ l, cA.Justified l ↔ l = false) := by
  have hP : Premise cA id (fun l => l = true) := by
    rintro l - rfl
    exact ⟨false, Set.mem_univ _, Bool.false_ne_true, _, _, repaidA⟩
  refine ⟨hP, fun l => ⟨fun h => Bool.eq_false_iff.2 (hP.not_justified h), ?_⟩⟩
  rintro rfl
  refine ⟨Set.mem_univ _, fun l' _ h => ?_⟩
  cases l'
  · exact superior_irrefl _ h
  · exact superior_asymm h repaidA.superior_expost

theorem weaker_than_dt : ¬ TRulesCut.DT cA (fun l => l = true) := by
  intro h
  obtain ⟨l, -, hl, R, h0, -⟩ := h.reversible true (Set.mem_univ _) rfl
  have e : l = false := Bool.eq_false_iff.2 hl
  subst e
  have h1 := R.welfare_eq (0 : Fin 3) (1 : Fin 5)
  rw [(h0 _ _).1, (h0 _ _).2] at h1
  have h2 := R.gain_nonneg (0 : Fin 3) (1 : Fin 5)
  unfold TortureSanction.Regime.gain at h2
  have e1 : cA.welfare false (0 : Fin 3) (1 : Fin 5) = 2 :=
    (rfl : _ = wA false 0 1).trans (by norm_num [wA])
  have e2 : cA.welfare true (0 : Fin 3) (1 : Fin 5) = 3 :=
    (rfl : _ = wA true 0 1).trans (by norm_num [wA])
  rw [e1, e2] at h1
  linarith

end Example

end Lex.SanctionCost
