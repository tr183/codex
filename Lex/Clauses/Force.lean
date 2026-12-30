import Lex.CountedForce
import Lex.TwoMeans
import Lex.LivesAgainstLives
import Lex.Clauses.Criminal_3
import Lex.Clauses.Criminal_4

namespace Lex.Clauses.Force

open Finset FiniteLots

def C20_3 (A f h u q r b : ℝ) : Prop := (1 - q) * h + q * u * f + r * b < q * A

theorem C20_3_iff {ι : Type*} [DecidableEq ι] {D : ForceOnTheEvidence.Account ι} {I S : Finset ι} {i : ι} {y : ℝ} (hi : i ∈ I) (hS : i ∉ S) (hw : 0 < D.w i) :
    C20_3 (D.A i) (D.f i) (D.h i) (D.u i) (D.q i) (D.r i) (D.b i) ↔ D.total I y S < D.total I y (insert i S) := by
  have e : D.gain I (insert i S) = D.gain I S + D.w i * D.net i := by
    unfold ForceOnTheEvidence.Account.gain
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun j => if j ∈ S then D.w j * D.net j else 0) hi]
    simp only [mem_insert_self, ↓reduceIte, hS]
    rw [zero_add, add_comm]
    refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
    simp only [mem_insert, ne_of_mem_erase hj, false_or]
  rw [D.total_eq (S := S), D.total_eq (S := insert i S), e, add_lt_add_iff_left, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hw]
  unfold C20_3 ForceOnTheEvidence.Account.net ForceOnTheEvidence.worth
  constructor <;> intro h <;> linarith

def C109_1 {ι : Type*} (P : Finset ι) (v u c : ι → ℝ) (q h : ℝ) : Prop := ∑ i ∈ P, v i * u i * c i < q * h

theorem C109_1_iff {ι : Type*} {P : Finset ι} {v u c : ι → ℝ} {q h a b : ℝ} :
    C109_1 P v u c q h ↔ ∑ o ∈ insertNone P, CountedForce.counted v u q o * CountedForce.unforced a b h o <
      ∑ o ∈ insertNone P, CountedForce.counted v u q o * CountedForce.forced a b c o := by
  rw [sum_insertNone, sum_insertNone]
  simp only [CountedForce.counted, CountedForce.forced, CountedForce.unforced, Option.elim, mul_sub, sum_sub_distrib, C109_1]
  constructor <;> intro h <;> linarith

theorem C109_1_all {ι : Type*} {P : Finset ι} {v u c : ι → ℝ} {q h a : ℝ} (hv : ∀ i ∈ P, 0 ≤ v i) (hu : ∀ i ∈ P, 0 ≤ u i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (some_loss : ∃ i ∈ P, 0 < v i * u i ∧ 0 < c i) (h1 : C109_1 P v u c q h) :
    Weak (insertNone P) (CountedForce.counted v u q) (CountedForce.forced a a c) (CountedForce.unforced a a h) ↔ ∀ i ∈ P, 0 < v i * u i → 0 < c i → c i ≤ h := by
  rw [CountedForce.from_level hv hu hc hq hh some_loss]
  exact and_iff_left h1.le

section Criminal

variable {A f h m q r u y c n g k : ℝ}

def R25_2a (A f h u q : ℝ) : Prop := (1 - q) * h + q * u * f < q * A

theorem R25_2a_iff (hh : 0 ≤ h) (hu : u * f < A) : R25_2a A f h u q ↔ h / (h + (A - u * f)) < q := by
  rw [show h / (h + (A - u * f)) = Defences.handBelief h (A - u * f) from rfl, ← ForceOnTheEvidence.more_iff hh hu]
  unfold R25_2a ForceOnTheEvidence.worth
  exact sub_pos.symm

def R25_2b (A f m q r u : ℝ) : Prop := (f - m) * (1 - q + q * u) < q * (1 - r) * A

theorem R25_2b_light {m' : ℝ} (hm : m' ≤ m) (hw : 0 ≤ 1 - q + q * u) (h : R25_2b A f m' q r u) : R25_2b A f m q r u := by
  unfold R25_2b at h ⊢
  linarith [mul_le_mul_of_nonneg_right hm hw]

theorem R25_2b_iff (h0 : 0 ≤ q) (hr : r ≤ 1) (hA : 0 ≤ A) (hAf : A ≤ f) (hm0 : 0 ≤ m) (hm : m ≤ f) (hu : 0 ≤ 1 - q + q * u) :
    R25_2b A f m q r u ↔ ¬ Weak univ (TwoMeans.cases q r u) (TwoMeans.milder y A m) (TwoMeans.graver y f) := by
  rw [TwoMeans.milder_iff h0 hr hA hAf hm0 hm hu, not_le, R25_2b]

def R25_4n (c : ℝ) : Prop :=
  0 < c → ∀ s b x z : ℝ, Sup (insertNone (univ : Finset Unit)) (CountedForce.counted (fun _ => s) (fun _ => 0) 1) (fun o => o.elim b fun _ => x) (fun o => o.elim (b - c) fun _ => z)

theorem R25_4n_iff : R25_4n c ↔ True := iff_true_intro fun h _ _ _ _ => CountedForce.stand_needed h _ _

section Retreat

open RetreatRegion

variable {W : World} {C : Contract W} {lS lR : C.Law} {att vic : C.State → W.Being} {s t w wA wD δ : ℝ}

def R25_4_duty (c f s t : ℝ) : Prop := ¬ (t = 0 ∨ s = 0 ∧ 0 < c) ∧ c < f ∧ c ≤ s * f

def R25_4_stand (c f s t : ℝ) : Prop := (t = 0 ∨ s = 0 ∧ 0 < c) ∨ f ≤ c

def R25_4_free (c f s t : ℝ) : Prop := s = 0 ∧ 0 < t ∧ c = 0 ∧ 0 < f

theorem R25_4_duty_iff (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : s * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) (hst : s ≤ t) :
    R25_4_duty c f s t ↔ C.Superior lR lS ∨ R25_4_free c f s t := by
  have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left (hs ▸ foughtMass_nonneg) hM
  rw [← Criminal.R25_4a_iff h hc hf hM hs, Criminal.R25_4a, ← hs, mul_pos_iff_of_pos_right hM]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases hs0.eq_or_lt with e | e
    · have hc0 : c = 0 := le_antisymm (not_lt.1 fun k => h1 (Or.inr ⟨e.symm, k⟩)) hc
      exact Or.inr ⟨e.symm, lt_of_le_of_ne (e.le.trans hst) fun k => h1 (Or.inl k.symm), hc0, hc0 ▸ h2⟩
    · exact Or.inl ⟨h2, h3, e⟩
  · rintro (⟨h2, h3, e⟩ | ⟨e, ht, hc0, hf0⟩)
    · exact ⟨fun k => k.elim (fun k => by linarith) fun k => e.ne' k.1, h2, h3⟩
    · exact ⟨fun k => k.elim ht.ne' fun k => k.2.ne' hc0, hc0.symm ▸ hf0, by rw [hc0, e, zero_mul]⟩

theorem R25_4_stand_iff (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : s * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) (hst : s ≤ t) :
    R25_4_stand c f s t ∨ R25_4_free c f s t ↔ C.Prefers lS lR := by
  have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left (hs ▸ foughtMass_nonneg) hM
  rw [← Criminal.R25_4a_stand_iff h hc hf, Criminal.R25_4a_stand, ← hs, mul_eq_zero, or_iff_left hM.ne']
  constructor
  · rintro (((h1 | h1) | h1) | h1)
    · exact Or.inr (le_antisymm (h1 ▸ hst) hs0)
    · exact Or.inr h1.1
    · exact Or.inl h1
    · exact Or.inr h1.1
  · rintro (h1 | h1)
    · exact Or.inl (Or.inr h1)
    · rcases hc.eq_or_lt with e | e
      · rcases hf.eq_or_lt with e' | e'
        · exact Or.inl (Or.inr (e'.symm.le.trans hc))
        · rcases (hs0.trans hst).eq_or_lt with e2 | e2
          · exact Or.inl (Or.inl (Or.inl e2.symm))
          · exact Or.inr ⟨h1, e2, e.symm, e'⟩
      · exact Or.inl (Or.inl (Or.inr ⟨h1, e⟩))

theorem R25_4_free_tie (h : RetreatAt C lS lR att vic c f w w) (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : s * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) (h1 : R25_4_free c f s t) :
    C.Prefers lR lS ∧ C.Prefers lS lR := by
  obtain ⟨e, -, hc0, hf0⟩ := h1
  refine ⟨(Criminal.R25_4c_iff h hc0.ge hf0.le le_rfl hM hs).1 ?_, (Criminal.R25_4a_stand_iff h hc0.ge hf0.le).1 (Or.inr ?_)⟩
  · rw [Criminal.R25_4c, hc0, e, zero_mul]
  · rw [← hs, e, zero_mul]

def R25_4c_between (c f s δ : ℝ) : Prop := 0 < s ∧ s * f < c ∧ c < f + δ

theorem R25_4c_between_iff (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 < f) (hw : wA ≤ wD)
    (hM : 0 < attackMass C lS lR att vic c f wA wD)
    (hs : s * attackMass C lS lR att vic c f wA wD = foughtMass C lS lR att vic c f wA wD) :
    R25_4c_between c f s (wD - wA) ↔ ¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR := by
  have hs0 : 0 ≤ s := nonneg_of_mul_nonneg_left (hs ▸ foughtMass_nonneg) hM
  rcases hs0.eq_or_lt with e | e
  · refine iff_of_false (fun k => e.not_lt k.1) fun k => k.2 ((retreat_exact h hc hf.le).2.1.2 (Or.inl ?_))
    rw [← hs, ← e, zero_mul, zero_mul]
  · rw [← Criminal.R25_4c_iff h hc hf.le hw hM hs, ← Criminal.R25_4c_stand_iff h hc hf hw (hs ▸ mul_pos e hM), R25_4c_between, and_iff_right e,
      Criminal.R25_4c, Criminal.R25_4c_stand, not_le, not_le]

def R31_2 (c f t : ℝ) : Prop := R25_4_duty c f t t

theorem R31_2_iff (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : t * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) : R31_2 c f t ↔ C.Superior lR lS := by
  rw [R31_2, R25_4_duty_iff h hc hf hM hs le_rfl]
  exact or_iff_left fun k => k.2.1.ne' k.1

theorem R31_2_more (hc : 0 ≤ c) (hst : s ≤ t) (h : R25_4_duty c f s t) : R31_2 c f t := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht : t ≠ 0 := fun k => h1 (Or.inl k)
  exact ⟨fun k => k.elim ht fun k => ht k.1, h2, h3.trans (mul_le_mul_of_nonneg_right hst (hc.trans h2.le))⟩

end Retreat

def R25_7 (home safe grave : Prop) : Prop := ¬ home ∧ safe ∧ grave

def R25_7_count {ι : Type*} (P : Finset ι) (p k : ι → ℝ) (c : ℝ) : Prop := c ≤ ∑ i ∈ P, p i * k i

theorem R25_7_iff {ι : Type*} {P : Finset ι} {p k : ι → ℝ} (hp : ∀ i ∈ P, 0 ≤ p i) (h1 : ∑ i ∈ P, p i ≤ 1) :
    R25_7_count P p k c ↔ Weak (insertNone P) (fun o => o.elim 1 p) (fun o => o.elim (y - c) fun _ => y) (fun o => o.elim y fun i => y - k i) := by
  constructor
  · intro h φ hφ
    have j := hφ.2.le_map_sum (t := insertNone P) (w := fun o => o.elim (1 - ∑ i ∈ P, p i) p) (p := fun o => o.elim y fun i => y - k i)
      (fun o ho => by
        cases o with
        | none => exact sub_nonneg.2 h1
        | some i => exact hp i (some_mem_insertNone.1 ho))
      (by rw [sum_insertNone]; exact sub_add_cancel _ _) (fun _ _ => Set.mem_univ _)
    rw [sum_insertNone, sum_insertNone] at j ⊢
    simp only [Option.elim, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul] at j ⊢
    have m := hφ.1 (show (1 - ∑ i ∈ P, p i) * y + ((∑ i ∈ P, p i) * y - ∑ i ∈ P, p i * k i) ≤ y - c by
      unfold R25_7_count at h
      linarith)
    linarith
  · intro h
    have j := h.mean
    rw [sum_insertNone, sum_insertNone] at j
    simp only [Option.elim, mul_sub, sum_sub_distrib] at j
    unfold R25_7_count
    linarith

theorem R25_7_total {ι : Type*} {P : Finset ι} {p k : ι → ℝ} :
    ¬ R25_7_count P p k c ↔ ∑ o ∈ insertNone P, o.elim 1 p * o.elim (y - c) (fun _ => y) < ∑ o ∈ insertNone P, o.elim 1 p * o.elim y fun i => y - k i := by
  rw [sum_insertNone, sum_insertNone, R25_7_count, not_le]
  simp only [Option.elim, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem R25_7_line {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hk : 0 < k) : c / k ≤ p ↔
    Weak (insertNone (univ : Finset Unit)) (fun o => o.elim 1 fun _ => p) (fun o => o.elim (y - c) fun _ => y) (fun o => o.elim y fun _ => y - k) :=
  (div_le_iff₀ hk).trans ((by simp [R25_7_count] : c ≤ p * k ↔ R25_7_count (univ : Finset Unit) (fun _ => p) (fun _ => k) c).trans
    (R25_7_iff (P := (univ : Finset Unit)) (p := fun _ => p) (k := fun _ => k) (fun _ _ => hp) (by simpa using h1)))

theorem R25_7_stand {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c) (h : p = 0 ∨ k ≤ c) :
    Weak (insertNone (univ : Finset Unit)) (fun o => o.elim 1 fun _ => p) (fun o => o.elim y fun _ => y - k) (fun o => o.elim (y - c) fun _ => y) := by
  intro φ hφ
  rw [sum_insertNone, sum_insertNone, Fintype.sum_unique, Fintype.sum_unique]
  change 1 * φ (y - c) + p * φ y ≤ 1 * φ y + p * φ (y - k)
  have a := hφ.1 (show y - c ≤ y by linarith)
  rcases h with rfl | h
  · linarith
  · have b := hφ.1 (show y - c ≤ y - k by linarith)
    linarith [mul_le_mul_of_nonneg_left b hp, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a)]

theorem R25_7_twenty : (Weak (insertNone (univ : Finset Unit)) (fun o => o.elim 1 fun _ => (1 / 20 : ℝ)) (fun o => o.elim (y - c) fun _ => y) (fun o => o.elim y fun _ => y - 10) ↔ c ≤ 1 / 2) ∧
    (10 ≤ c → Weak (insertNone (univ : Finset Unit)) (fun o => o.elim 1 fun _ => (1 / 20 : ℝ)) (fun o => o.elim y fun _ => y - 10) (fun o => o.elim (y - c) fun _ => y)) := by
  refine ⟨?_, fun h => R25_7_stand (by norm_num) (by norm_num) (by linarith) (Or.inr h)⟩
  rw [← R25_7_line (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem R25_7_split {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hk : c < k) (hl : p * k < c) :
    ¬ Weak (insertNone (univ : Finset Unit)) (fun o => o.elim 1 fun _ => p) (fun o => o.elim (y - c) fun _ => y) (fun o => o.elim y fun _ => y - k) ∧
    ¬ Weak (insertNone (univ : Finset Unit)) (fun o => o.elim 1 fun _ => p) (fun o => o.elim y fun _ => y - k) (fun o => o.elim (y - c) fun _ => y) := by
  have hk0 : 0 < k := by
    by_contra hn
    linarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 (not_lt.1 hn))]
  refine ⟨fun w => ?_, fun w => ?_⟩
  · linarith [(div_le_iff₀ hk0).1 ((R25_7_line hp.le h1 hk0).2 w)]
  · have j := weak_iff_caps.1 w (y - c)
    rw [sum_insertNone, sum_insertNone, Fintype.sum_unique, Fintype.sum_unique] at j
    change 1 * min (y - c) (y - c) + p * min y (y - c) ≤ 1 * min y (y - c) + p * min (y - k) (y - c) at j
    have hc : 0 < c := (mul_pos hp hk0).trans hl
    rw [min_self, min_eq_right (by linarith : y - c ≤ y), min_eq_left (by linarith : y - k ≤ y - c)] at j
    linarith [mul_pos hp (sub_pos.2 hk)]

def R26_2 (J : Prop) (A h q : ℝ) : Prop := ¬ J ∧ q < h / (h + A)

theorem R26_1_not_below (hh : 0 < h) (hu : 0 ≤ u * f) (hq : q < h / (h + A)) :
    ¬ Criminal.R26_1 h A f u q ∧ ¬ Criminal.R26_1_within h A q := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, not_le.2 hq⟩
  have h3 : h / (h + A) ≤ h / (h + (A - u * f)) :=
    div_le_div_of_nonneg_left hh.le (by linarith) (by linarith)
  linarith

theorem R26_2_iff (hh : 0 < h) (hu : 0 ≤ u * f) :
    R26_2 (Criminal.R26_1 h A f u q ∨ Criminal.R26_1_within h A q) A h q ↔ Defences.reasonableLiab h A q = h := by
  have e : R26_2 (Criminal.R26_1 h A f u q ∨ Criminal.R26_1_within h A q) A h q ↔ q < h / (h + A) :=
    ⟨fun k => k.2, fun k => ⟨fun j => j.elim (R26_1_not_below hh hu k).1 (R26_1_not_below hh hu k).2, k⟩⟩
  rw [e]
  unfold Defences.reasonableLiab Defences.handBelief
  split_ifs with h1
  · exact ⟨fun _ => rfl, fun _ => h1⟩
  · exact ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2.symm hh.ne'⟩

theorem R26_between : (¬ Criminal.R26_1 h A f u q ∧ ¬ R26_2 (Criminal.R26_1 h A f u q) A h q) ↔
    h / (h + A) ≤ q ∧ (A ≤ u * f ∨ q ≤ h / (h + (A - u * f))) := by
  unfold R26_2 Criminal.R26_1
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨not_lt.1 fun h3 => h2 ⟨h1, h3⟩, ?_⟩
    by_contra h3
    push Not at h3
    exact h1 h3
  · rintro ⟨h1, h2⟩
    exact ⟨fun h3 => h2.elim (fun h4 => absurd h3.1 (not_lt.2 h4)) fun h4 => absurd h3.2 (not_lt.2 h4), fun h3 => absurd h3.2 (not_lt.2 h1)⟩

def R26_2_full (another J : Prop) (A h f u q : ℝ) : Prop := ¬ J ∧ (q < h / (h + A) ∨ another ∧ u * f < A)

theorem R26_2_full_self {J : Prop} : R26_2_full False J A h f u q ↔ R26_2 J A h q := by simp [R26_2_full, R26_2]

theorem R26_2_not_used (h0 : 0 ≤ q) (h1 : q ≤ 1) (hu0 : 0 ≤ u) (hA : 0 < A) (hAh : A ≤ h) (hAf : A ≤ f) :
    Weak univ (![q, 1 - q, q * u] : Fin 3 → ℝ) ![y - A, y, y] ![y, y - h, y - f] ↔ q * A ≤ (1 - q) * h + q * u * f := by
  constructor
  · intro w
    have m := w.mean
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at m
    linarith
  · intro k φ hφ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have a := mul_le_mul_of_nonneg_left (ForceOnTheEvidence.Account.deeper (y := y) hφ hA hAh) (sub_nonneg.2 h1)
    have b := mul_le_mul_of_nonneg_left (ForceOnTheEvidence.Account.deeper (y := y) hφ hA hAf) (mul_nonneg h0 hu0)
    have c := mul_le_mul_of_nonneg_right k (sub_nonneg.2 (hφ.1 (show y - A ≤ y by linarith)))
    have key : A * (q * (φ y - φ (y - A))) ≤ A * ((1 - q) * (φ y - φ (y - h)) + q * u * (φ y - φ (y - f))) := by linarith
    linarith [le_of_mul_le_mul_left key hA]

theorem R26_2_another_iff (h0 : 0 ≤ q) (h1 : q ≤ 1) (hu0 : 0 ≤ u) (hA : 0 < A) (hAh : A ≤ h) (hAf : A ≤ f) (hu : u * f < A) :
    R26_2_full True (Criminal.R26_1 h A f u q) A h f u q ↔ Weak univ (![q, 1 - q, q * u] : Fin 3 → ℝ) ![y - A, y, y] ![y, y - h, y - f] := by
  rw [R26_2_not_used h0 h1 hu0 hA hAh hAf]
  have e2 : Criminal.R26_1 h A f u q ↔ R25_2a A f h u q := by
    rw [R25_2a_iff (hA.le.trans hAh) hu]; unfold Criminal.R26_1; exact and_iff_right hu
  unfold R26_2_full
  rw [e2, and_iff_left (Or.inr ⟨trivial, hu⟩)]
  unfold R25_2a
  exact not_lt

theorem R26_2_example : (10 : ℝ) / (10 + 6) = 5 / 8 ∧ (10 : ℝ) / (10 + (6 - 1 / 20 * 10)) = 20 / 31 ∧ (5 / 8 : ℝ) ≤ 63 / 100 ∧ (63 / 100 : ℝ) < 20 / 31 ∧
    (1 - 63 / 100) * 10 + 63 / 100 * (1 / 20) * 10 = (4015 : ℝ) / 1000 ∧ (63 / 100 : ℝ) * 6 = 378 / 100 := by norm_num

def R28_6b_most {β : Type*} (N F : Finset β) (x y : β → ℝ) (M : ℝ) : Prop :=
  (∀ i ∈ N, y i ≤ M) ∧ (∀ i ∈ F, M ≤ x i) ∧ ∑ i ∈ N, y i < ∑ i ∈ F, x i

theorem R28_6b_most_enough {β : Type*} [DecidableEq β] {N F : Finset β} {x y : β → ℝ} {M : ℝ} (hd : Disjoint N F) (hy : ∀ i ∈ N, 0 ≤ y i)
    (hx : ∀ i ∈ F, 0 ≤ x i) (h : R28_6b_most N F x y M) (a : ℝ) :
    FiniteLots.Weak (N ∪ F) (fun _ => 1) (fun i => a - if i ∈ N then y i else 0) (fun i => a - if i ∈ N then 0 else x i) ∧
      ∑ i ∈ N ∪ F, (a - if i ∈ N then 0 else x i) < ∑ i ∈ N ∪ F, (a - if i ∈ N then y i else 0) := by
  refine ⟨Criminal.R28_4b_strong_enough hd hy h.1 hx ?_ a, ?_⟩
  · unfold Criminal.R28_4b_strong
    rw [Finset.filter_true_of_mem h.2.1]
    exact h.2.2.le
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_union hd, Finset.sum_union hd, Finset.sum_union hd]
    have e1 : ∑ i ∈ F, (if i ∈ N then y i else 0) = 0 := Finset.sum_eq_zero fun i hi => if_neg fun k => Finset.disjoint_left.1 hd k hi
    have e2 : ∑ i ∈ N, (if i ∈ N then 0 else x i) = 0 := Finset.sum_eq_zero fun i hi => if_pos hi
    have e3 : ∑ i ∈ N, (if i ∈ N then y i else 0) = ∑ i ∈ N, y i := Finset.sum_congr rfl fun i hi => if_pos hi
    have e4 : ∑ i ∈ F, (if i ∈ N then 0 else x i) = ∑ i ∈ F, x i := Finset.sum_congr rfl fun i hi => if_neg fun k => Finset.disjoint_left.1 hd k hi
    rw [e1, e2, e3, e4]
    linarith [h.2.2]

def R28_6b (n g m k : ℝ) : Prop := n * g + k < m

theorem R28_6b_iff {β : Type*} {P : Finset β} {ω a d : β → ℝ} (hω : ∀ j ∈ P, 0 ≤ ω j) (hd : ∀ j ∈ P, 0 ≤ d j) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    R28_6b n g m k ↔ Sup P ω (fun j => a j - c * (n * g + k) * d j) (fun j => a j - c * m * d j) :=
  (LivesAgainstLives.averaged_sup_iff hω hd hc hj hωj hdj).symm

end Criminal

section Intl

variable {ι : Type*} {P : Finset ι} {v u c : ι → ℝ} {a b q h D H f wD wH F : ℝ}

def I17_1 (P : Finset ι) (v u c : ι → ℝ) (a b q h : ℝ) : Prop :=
  ∑ i ∈ P, v i * u i * c i ≤ q * h ∧ (∀ i ∈ P, 0 < v i * u i → 0 < c i → b - h ≤ a - c i) ∧ (b ≤ a ∨ ∑ i ∈ P with 0 < c i, v i * u i ≤ q)

theorem only_hit (w : ι → ℝ) {g : ι → ℝ} (hc : ∀ i ∈ P, 0 ≤ c i) (hg : ∀ i ∈ P, c i = 0 → g i = 0) :
    ∑ i ∈ P with 0 < c i, w i * g i = ∑ i ∈ P, w i * g i :=
  sum_filter_of_ne fun i hi k => (hc i hi).lt_of_ne fun e => k (show w i * g i = 0 by rw [hg i hi e.symm, mul_zero])

theorem I17_1_imp (hv : ∀ i ∈ P, 0 ≤ v i) (hu : ∀ i ∈ P, 0 ≤ u i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h) (some_loss : ∃ i ∈ P, 0 < v i * u i ∧ 0 < c i) (h1 : I17_1 P v u c a b q h) :
    Weak (insertNone P) (CountedForce.counted v u q) (CountedForce.forced a b c) (CountedForce.unforced a b h) := by
  obtain ⟨t, l, s⟩ := h1
  refine (CountedForce.accept_iff hv hu hc hq hh some_loss).2 ⟨l, ?_⟩
  rcases le_total b a with hba | hab
  · rwa [min_eq_left (by linarith)]
  · rcases s with s | s
    · rwa [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith)]
      have hw : ∀ i ∈ P, 0 ≤ v i * u i := fun i hi => mul_nonneg (hv i hi) (hu i hi)
      obtain ⟨j, hj, h2, h3⟩ := some_loss
      have h4 : 0 ≤ a - (b - h) := by linarith [l j hj h2 h3, hc j hj]
      calc ∑ i ∈ P, v i * u i * c i = ∑ i ∈ P with 0 < c i, v i * u i * c i := (only_hit (fun i => v i * u i) (g := c) hc fun _ _ e => e).symm
        _ ≤ ∑ i ∈ P with 0 < c i, v i * u i * (a - (b - h)) := sum_le_sum fun i hi => by
            obtain ⟨hi, e'⟩ := mem_filter.1 hi
            rcases (hw i hi).eq_or_lt with e | e
            · rw [← e, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (by linarith [l i hi e e']) e.le
        _ = (∑ i ∈ P with 0 < c i, v i * u i) * (a - (b - h)) := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right s h4

theorem capped (t : ℝ) (h1 : q * min (b - h) t + ∑ i ∈ P, v i * u i * min a t < q * min b t + ∑ i ∈ P, v i * u i * min (a - c i) t) :
    ∃ φ, Chooser φ ∧ ∑ o ∈ insertNone P, CountedForce.counted v u q o * φ (CountedForce.unforced a b h o) < ∑ o ∈ insertNone P, CountedForce.counted v u q o * φ (CountedForce.forced a b c o) :=
  ⟨fun z => min z t, chooser_min t, by rw [sum_insertNone, sum_insertNone]; exact h1⟩

theorem I17_1_above (hv : ∀ i ∈ P, 0 ≤ v i) (hu : ∀ i ∈ P, 0 ≤ u i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h) {j : ι} (hj : j ∈ P) (hwj : 0 < v j * u j) (hcj : 0 < c j)
    (habove : b - h < a - c j) (h1 : I17_1 P v u c a b q h) : Sup (insertNone P) (CountedForce.counted v u q) (CountedForce.forced a b c) (CountedForce.unforced a b h) := by
  refine ⟨I17_1_imp hv hu hc hq hh ⟨j, hj, hwj, hcj⟩ h1, capped (a - c j) ?_⟩
  obtain ⟨tot, l, s⟩ := h1
  have hw : ∀ i ∈ P, 0 ≤ v i * u i := fun i hi => mul_nonneg (hv i hi) (hu i hi)
  have hl : ∀ i ∈ P, 0 < v i * u i → c i ≤ a - b + h := fun i hi e => by
    rcases (hc i hi).eq_or_lt with e' | e'
    · linarith
    · linarith [l i hi e e']
  rw [min_eq_left habove.le, min_eq_right (show a - c j ≤ a by linarith)]
  have hd : ∀ i, v i * u i * (a - c j) = v i * u i * min (a - c i) (a - c j) + v i * u i * max 0 (c i - c j) := fun i => by
    rw [← mul_add]
    refine congrArg _ ?_
    rcases le_total (c i) (c j) with e | e
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), add_zero]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  rw [sum_congr rfl fun i _ => hd i, sum_add_distrib]
  suffices h2 : ∑ i ∈ P, v i * u i * max 0 (c i - c j) < q * (min b (a - c j) - (b - h)) by linarith
  have hL : 0 < a - b + h - c j := by linarith
  by_cases hba : b ≤ a
  · have hL' : 0 < a - b + h := by linarith
    have h3 : ∑ i ∈ P, (a - b + h) * (v i * u i * max 0 (c i - c j)) < ∑ i ∈ P, (a - b + h - c j) * (v i * u i * c i) := by
      have k : ∀ i ∈ P, 0 < v i * u i → (a - b + h) * max 0 (c i - c j) ≤ (a - b + h - c j) * c i := fun i hi e => by
        rcases le_total (c i) (c j) with e' | e'
        · rw [max_eq_left (by linarith), mul_zero]
          exact mul_nonneg hL.le (hc i hi)
        · rw [max_eq_right (by linarith)]
          linarith [mul_le_mul_of_nonneg_left (hl i hi e) hcj.le]
      refine sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
      · rcases (hw i hi).eq_or_lt with e | e
        · rw [← e, zero_mul, zero_mul, mul_zero, mul_zero]
        · linarith [mul_le_mul_of_nonneg_left (k i hi e) e.le]
      · rw [sub_self, max_self, mul_zero, mul_zero]
        exact mul_pos hL (mul_pos hwj hcj)
    rw [← mul_sum, ← mul_sum] at h3
    have h4 : (a - b + h - c j) * h ≤ (a - b + h) * (min b (a - c j) - (b - h)) := by
      rcases le_total b (a - c j) with e | e
      · rw [min_eq_left e]
        linarith [mul_nonneg hcj.le hh]
      · rw [min_eq_right e]
        linarith [mul_nonneg hL.le (sub_nonneg.2 hba)]
    have h5 := mul_le_mul_of_nonneg_left tot hL.le
    have h6 := mul_le_mul_of_nonneg_left h4 hq
    exact lt_of_mul_lt_mul_left (by linarith) hL'.le
  · have hW := s.resolve_left hba
    rw [min_eq_right (by linarith)]
    have h0 : ∑ i ∈ P with 0 < c i, v i * u i * max 0 (c i - c j) = ∑ i ∈ P, v i * u i * max 0 (c i - c j) :=
      only_hit (fun i => v i * u i) (g := fun i => max 0 (c i - c j)) hc fun i _ e => by
        show max 0 (c i - c j) = 0
        rw [e, max_eq_left (by linarith)]
    have h3 : ∑ i ∈ P with 0 < c i, v i * u i * max 0 (c i - c j) < ∑ i ∈ P with 0 < c i, v i * u i * (a - b + h - c j) := by
      refine sum_lt_sum (fun i hi => ?_) ⟨j, mem_filter.2 ⟨hj, hcj⟩, ?_⟩
      · have hi := (mem_filter.1 hi).1
        rcases (hw i hi).eq_or_lt with e | e
        · rw [← e, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (max_le hL.le (by linarith [hl i hi e])) e.le
      · rw [sub_self, max_self, mul_zero]
        exact mul_pos hwj hL
    rw [h0, ← sum_mul] at h3
    linarith [mul_le_mul_of_nonneg_right hW hL.le]

def I17_1_equal (P : Finset ι) (v u c : ι → ℝ) (a b q h : ℝ) : Prop :=
  b = a ∧ (∀ i ∈ P, 0 < v i * u i → 0 < c i → c i = h) ∧ ∑ i ∈ P, v i * u i * c i = q * h

theorem I17_1_alone (hv : ∀ i ∈ P, 0 ≤ v i) (hu : ∀ i ∈ P, 0 ≤ u i) (hc : ∀ i ∈ P, 0 ≤ c i) (hq : 0 ≤ q) (hh : 0 ≤ h) (some_loss : ∃ i ∈ P, 0 < v i * u i ∧ 0 < c i) (h1 : I17_1 P v u c a b q h) :
    Sup (insertNone P) (CountedForce.counted v u q) (CountedForce.forced a b c) (CountedForce.unforced a b h) ↔ ¬ I17_1_equal P v u c a b q h := by
  have hw : ∀ i ∈ P, 0 ≤ v i * u i := fun i hi => mul_nonneg (hv i hi) (hu i hi)
  have hpos : 0 < ∑ i ∈ P, v i * u i * c i := by
    obtain ⟨j, hj, h2, h3⟩ := some_loss
    exact sum_pos' (fun i hi => mul_nonneg (hw i hi) (hc i hi)) ⟨j, hj, mul_pos h2 h3⟩
  have hqh : 0 < q * h := hpos.trans_le h1.1
  have hh' : 0 < h := pos_of_mul_pos_right hqh hq
  constructor
  · rintro ⟨-, φ, -, h2⟩ ⟨rfl, e1, e2⟩
    rw [sum_insertNone, sum_insertNone] at h2
    simp only [CountedForce.counted, CountedForce.forced, CountedForce.unforced, Option.elim] at h2
    have e : h * ∑ i ∈ P, v i * u i * φ (b - c i) = h * ∑ i ∈ P, v i * u i * φ b - (φ b - φ (b - h)) * ∑ i ∈ P, v i * u i * c i := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rcases (hw i hi).eq_or_lt with e3 | e3
      · rw [← e3]
        ring
      · rcases (hc i hi).eq_or_lt with e4 | e4
        · rw [← e4, sub_zero]
          ring
        · rw [e1 i hi e3 e4]
          ring
    rw [e2] at e
    have h3 := mul_lt_mul_of_pos_left h2 hh'
    rw [mul_add, mul_add, e] at h3
    linarith
  · intro hne
    have weak := I17_1_imp hv hu hc hq hh some_loss h1
    rcases h1.1.lt_or_eq with h2 | h2
    · exact ForceFormula.sup_of_mean weak ((C109_1_iff (a := a) (b := b)).1 h2)
    by_cases h3 : ∃ j ∈ P, 0 < v j * u j ∧ 0 < c j ∧ b - h < a - c j
    · obtain ⟨j, hj, e1, e2, e3⟩ := h3
      exact I17_1_above hv hu hc hq hh hj e1 e2 e3 h1
    push Not at h3
    have hL : ∀ i ∈ P, 0 < v i * u i → 0 < c i → c i = a - b + h := fun i hi e1 e2 => by
      linarith [h3 i hi e1 e2, h1.2.1 i hi e1 e2]
    have hLpos : 0 < a - b + h := by
      obtain ⟨j, hj, e1, e2⟩ := some_loss
      exact hL j hj e1 e2 ▸ e2
    rcases lt_trichotomy b a with e | e | e
    · refine ⟨weak, capped b ?_⟩
      rw [min_eq_left (show b - h ≤ b by linarith), min_eq_right e.le, min_self]
      have k : (a - b + h) * ∑ i ∈ P, v i * u i * min (a - c i) b = (a - b + h) * ∑ i ∈ P, v i * u i * b - h * ∑ i ∈ P, v i * u i * c i := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rcases (hw i hi).eq_or_lt with e3 | e3
        · rw [← e3]
          ring
        · rcases (hc i hi).eq_or_lt with e4 | e4
          · rw [← e4, sub_zero, min_eq_right e.le]
            ring
          · rw [hL i hi e3 e4, min_eq_left (by linarith)]
            ring
      rw [h2] at k
      refine lt_of_mul_lt_mul_left ?_ hLpos.le
      rw [mul_add, mul_add, k]
      linarith [mul_pos (sub_pos.2 e) hqh]
    · subst e
      exact absurd ⟨rfl, fun i hi e1 e2 => by linarith [hL i hi e1 e2], h2⟩ hne
    · have hW := h1.2.2.resolve_left (not_le.2 e)
      have k : ∑ i ∈ P, v i * u i * c i ≤ ∑ i ∈ P with 0 < c i, v i * u i * (a - b + h) := by
        rw [← show ∑ i ∈ P with 0 < c i, v i * u i * c i = ∑ i ∈ P, v i * u i * c i from only_hit (fun i => v i * u i) (g := c) hc fun _ _ e => e]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi, e4⟩ := mem_filter.1 hi
        rcases (hw i hi).eq_or_lt with e3 | e3
        · rw [← e3, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hL i hi e3 e4).le e3.le
      rw [← sum_mul, h2] at k
      have k2 := mul_le_mul_of_nonneg_right hW hLpos.le
      have hq' : 0 < q := pos_of_mul_pos_left hqh hh
      exact absurd (k.trans k2) (not_le.2 (mul_lt_mul_of_pos_left (by linarith) hq'))

def I17_6 (q D H wD wH : ℝ) : Prop := wD * D / (wD * D + wH * H) < q

theorem I17_6_of_total (hD : 0 ≤ wD * D) (hH : 0 < wH * H) (hq : 0 ≤ q) (hF : 0 ≤ F) (h : (1 - q) * (wD * D) + q * F < q * (wH * H)) : I17_6 q D H wD wH := by
  rw [I17_6, div_lt_iff₀ (by linarith)]
  linarith [mul_nonneg hq hF]

theorem I17_6_exact {u f : ℝ} (hD : 0 ≤ D) (hu : u * f < H) :
    ((1 - q) * D + q * u * f < q * H ↔ D / (D + (H - u * f)) < q) ∧ (I17_6 q D H 1 1 ↔ D / (D + (H - 0 * f)) < q) ∧
      ∀ {u' : ℝ}, u * f ≤ u' * f → u' * f < H → D / (D + (H - u * f)) ≤ D / (D + (H - u' * f)) := by
  refine ⟨CountedForce.three_groups hD hu, by rw [I17_6, one_mul, one_mul, zero_mul, sub_zero], fun h1 h2 => ?_⟩
  exact div_le_div_of_nonneg_left hD (by linarith) (by linarith)

end Intl

end Lex.Clauses.Force
