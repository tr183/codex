import Lex.BareDoubt
import Lex.Assemble

namespace Lex.BareLastDay

open Finset Filter FiniteLots BareDoubt

section Cases

variable {J κ : Type*} [Fintype J] [Fintype κ]

noncomputable def cost (wt : J → κ → ℝ) (lev : Bool → Bool → J → κ → ℝ) (j : J) (r : Bool) (t : ℝ) : ℝ :=
  upTo univ (wt j) (lev r r j) (lev (!r) r j) t

def turn (b r a : Bool) : ℝ := if a = b then 0 else if a = r then 1 else -1

theorem turn_right (b r : Bool) : turn b r r = if r = b then 0 else 1 := by simp [turn]

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
  {D : ℕ} {Q : Finset W.Being} {e : ℕ → J × κ → W.Being} {wt : J → κ → ℝ} {lev : Bool → Bool → J → κ → ℝ}
  {real after : C.State → J → Bool} {ban : J → Bool}

abbrev LastDay (C : Contract W) (l' l : C.Law) (D : ℕ) (Q : Finset W.Being) (e : ℕ → J × κ → W.Being) (wt : J → κ → ℝ)
    (lev : Bool → Bool → J → κ → ℝ) (real after : C.State → J → Bool) (ban : J → Bool) : Prop :=
  Repeats C l' l D Q e (fun k => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
    (fun s k => lev (ban k.1) (real s k.1) k.1 k.2)

theorem each_eq (q : C.State → ℝ) (t : ℝ) : each C q (fun k : J × κ => wt k.1 k.2)
    (fun s k => lev (after s k.1) (real s k.1) k.1 k.2) (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z t) =
      ∑ s ∈ C.states, q s * ∑ j, turn (ban j) (real s j) (after s j) * cost wt lev j (real s j) t := by
  unfold each gain
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  unfold cost upTo gain turn
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases ban j <;> rcases real s j <;> rcases after s j <;> simp <;> ring

theorem once_nil {q : C.State → ℝ} {z t : ℝ} (ht : t ≤ z)
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b) :
    once C l' l Q q (fun x => min x t) = 0 :=
  sum_eq_zero fun k hk => by
    obtain ⟨h1, h2⟩ := hpay k.1 k.2 (mem_product.1 hk).2
    dsimp only
    rw [min_eq_right (ht.trans h1), min_eq_right (ht.trans (h1.trans h2)), sub_self, mul_zero]

theorem once_neg {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) (hq1 : ∃ s, 0 < q s)
    (hpay : ∀ s, ∀ b ∈ Q, C.welfare l' s b ≤ C.welfare l s b)
    (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b) : once C l' l Q q id < 0 := by
  obtain ⟨b, hb, hlt⟩ := hcost
  obtain ⟨s, hs⟩ := hq1
  refine sum_neg' (fun k hk => ?_) ⟨(s, b), mem_product.2 ⟨C.mem_states s, hb⟩, ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq _) (C.chance_pos _).le)
      (by simpa using hpay k.1 k.2 (mem_product.1 hk).2)
  · exact mul_neg_of_pos_of_neg (mul_pos hs (C.chance_pos b)) (by simpa using hlt s)

theorem once_neg_cap {q : C.State → ℝ} {t : ℝ} (hq : ∀ s, 0 ≤ q s) {s : C.State} (hs : 0 < q s) {b : W.Being} (hb : b ∈ Q)
    (hpay : ∀ s, ∀ b ∈ Q, C.welfare l' s b ≤ C.welfare l s b) (hlt : C.welfare l' s b < C.welfare l s b)
    (ht : C.welfare l' s b < t) : once C l' l Q q (fun z => min z t) < 0 := by
  refine sum_neg' (fun k hk => ?_) ⟨(s, b), mem_product.2 ⟨C.mem_states s, hb⟩, ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq _) (C.chance_pos _).le)
      (sub_nonpos.2 (min_le_min_right t (hpay k.1 k.2 (mem_product.1 hk).2)))
  · refine mul_neg_of_pos_of_neg (mul_pos hs (C.chance_pos b)) (sub_neg.2 ?_)
    show min (C.welfare l' s b) t < min (C.welfare l s b) t
    rw [min_eq_left ht.le]
    exact lt_min hlt ht

theorem each_certain {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) (hc : ∀ s, 0 < q s → ∀ j, ban j = real s j) (φ : ℝ → ℝ) :
    each C q (fun k : J × κ => wt k.1 k.2) (fun s k => lev (real s k.1) (real s k.1) k.1 k.2)
      (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) φ = 0 :=
  sum_eq_zero fun k _ => by
    rcases eq_or_lt_of_le (hq k.1) with h0 | h0
    · simp only [← h0, zero_mul]
    · simp only [hc k.1 h0 k.2.1, sub_self, mul_zero]

theorem each_real (q : C.State → ℝ) (t : ℝ) : each C q (fun k : J × κ => wt k.1 k.2)
    (fun s k => lev (real s k.1) (real s k.1) k.1 k.2) (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z t) =
      ∑ s ∈ C.states, q s * ∑ j, (if real s j = ban j then 0 else cost wt lev j (real s j) t) := by
  rw [each_eq (after := real)]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [turn_right]
  split_ifs <;> simp

theorem each_real_nonneg {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) {t : ℝ} (h : ∀ j r, 0 ≤ cost wt lev j r t) :
    0 ≤ each C q (fun k : J × κ => wt k.1 k.2) (fun s k => lev (real s k.1) (real s k.1) k.1 k.2)
      (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z t) := by
  rw [each_real]
  exact sum_nonneg fun s _ => mul_nonneg (hq s) (sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, h j _])

theorem each_real_pos {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) {t : ℝ} (h : ∀ j r, 0 < cost wt lev j r t)
    (hw : ∃ s, 0 < q s ∧ ∃ j, ban j ≠ real s j) :
    0 < each C q (fun k : J × κ => wt k.1 k.2) (fun s k => lev (real s k.1) (real s k.1) k.1 k.2)
      (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z t) := by
  obtain ⟨s, hs, j, hj⟩ := hw
  rw [each_real]
  refine sum_pos' (fun s _ => mul_nonneg (hq s) (sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, (h j _).le]))
    ⟨s, C.mem_states s, mul_pos hs (sum_pos' (fun j _ => by split_ifs; exacts [le_rfl, (h j _).le]) ⟨j, mem_univ j, ?_⟩)⟩
  rw [ite_eq_right (Ne.symm hj)]
  exact h j _

theorem last_day_beats_iff (h : LastDay C l' l D Q e wt lev real real ban) (hA : A.Nonempty)
    (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {z : ℝ}
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hhurt : ∀ j r t, z < t → 0 < cost wt lev j r t)
    (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b) :
    AdmittedPriors.Beats C A p l' l ↔ ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, ban j ≠ real s j := by
  constructor
  · intro hB θ hθ
    by_contra hno
    push Not at hno
    have hw := (weak_repeats_iff h (p θ)).2 (((beats_repeats_iff h).1 hB).1 θ hθ)
    obtain ⟨T, h1, h2⟩ := (hw.and (eventually_long h)).exists
    have h3 := h2 (p θ) id
    rw [each_certain (hp θ hθ) hno, mul_zero, zero_add] at h3
    have h4 := once_neg (hp θ hθ) (hp1 θ hθ) (fun s b hb => (hpay s b hb).2) hcost
    have h5 := h1 id chooser_id
    linarith
  · intro hw
    refine (beats_repeats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
    · rcases le_or_gt t z with ht | ht
      · rcases (each_real_nonneg (hp θ hθ) fun j r => hright j r t).lt_or_eq with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨h0.symm, (once_nil ht hpay).ge⟩
      · exact Or.inl (each_real_pos (hp θ hθ) (fun j r => hhurt j r t ht) (hw θ hθ))
    · obtain ⟨θ, hθ⟩ := hA
      exact ⟨θ, hθ, z + 1, Or.inl (each_real_pos (hp θ hθ) (fun j r => hhurt j r _ (by linarith)) (hw θ hθ))⟩

theorem strict_long (h : LastDay C l' l D Q e wt lev real real ban) {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) {t : ℝ}
    (hhurt : ∀ j r, 0 < cost wt lev j r t) (hw : ∃ s, 0 < q s ∧ ∃ j, ban j ≠ real s j) : ∀ᶠ T in atTop,
      AdmittedPriors.valueP C q T (fun z => min z t) l < AdmittedPriors.valueP C q T (fun z => min z t) l' := by
  have h0 := (eventually_shift D).2 (eventually_pos_iff.2 (Or.inl (each_real_pos hq hhurt hw)) : ∀ᶠ n : ℕ in atTop,
    0 < (n : ℝ) * _ + once C l' l Q q (fun z => min z t))
  filter_upwards [h0, eventually_long h] with T h1 h2
  rw [← h2] at h1
  linarith

section Main

variable (h : LastDay C l' l D Q e wt lev real real ban) (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {z : ℝ}
  (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
  (hhurt : ∀ j r t, z < t → 0 < cost wt lev j r t) (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b)
include h hright hpay hhurt hcost

theorem two_places (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) {j j' : J}
    (hj : ban j ≠ ban j') (hs : ∀ s, real s j = real s j') : AdmittedPriors.Beats C A p l' l := by
  refine (last_day_beats_iff h hA hp hp1 hright hpay hhurt hcost).2 fun θ hθ => ?_
  obtain ⟨s, h0⟩ := hp1 θ hθ
  refine ⟨s, h0, ?_⟩
  by_contra hno
  push Not at hno
  exact hj ((hno j).trans ((hs s).trans (hno j').symm))

theorem doubt_frees_beaten (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s)
    (hF : ∀ j, ban j = false) (hS : ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, real s j = true) :
    AdmittedPriors.Beats C A p l' l :=
  (last_day_beats_iff h hA hp hp1 hright hpay hhurt hcost).2 fun θ hθ => by
    obtain ⟨s, h0, j, hj⟩ := hS θ hθ
    exact ⟨s, h0, j, by rw [hF, hj]; simp⟩

theorem ban_stands_beaten (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s)
    (hB : ∀ j, ban j = true) (hS : ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, real s j = false) :
    AdmittedPriors.Beats C A p l' l :=
  (last_day_beats_iff h hA hp hp1 hright hpay hhurt hcost).2 fun θ hθ => by
    obtain ⟨s, h0, j, hj⟩ := hS θ hθ
    exact ⟨s, h0, j, by rw [hB, hj]; simp⟩

theorem of_SF (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) {b : Bool}
    (hB : ∀ j, ban j = b) (hS : ∀ θ ∈ A, ∀ r : Bool, ∃ s, 0 < p θ s ∧ ∃ j, real s j = r) :
    AdmittedPriors.Beats C A p l' l :=
  (last_day_beats_iff h hA hp hp1 hright hpay hhurt hcost).2 fun θ hθ => by
    obtain ⟨s, h0, j, hj⟩ := hS θ hθ (!b)
    exact ⟨s, h0, j, by rw [hB, hj]; simp⟩

theorem superior_iff : C.Superior l' l ↔ ∃ s, ∃ j, ban j ≠ real s j := by
  classical
  rcases isEmpty_or_nonempty C.State with hE | hE
  · refine ⟨fun hS => ?_, fun ⟨s, _⟩ => hE.elim s⟩
    obtain ⟨φ, -, hφ⟩ := hS.2
    obtain ⟨T, hT⟩ := hφ.exists
    have : C.states = ∅ := eq_empty_of_forall_notMem fun s _ => hE.elim s
    simp [Contract.value, this] at hT
  have h1 := last_day_beats_iff (A := ({()} : Finset Unit)) (p := fun _ => C.prob) h (singleton_nonempty _)
    (fun _ _ s => (C.prob_pos s).le) (fun _ _ => ⟨hE.some, C.prob_pos _⟩) hright hpay hhurt hcost
  rw [AdmittedPriors.beats_singleton_iff] at h1
  refine Iff.trans Iff.rfl (h1.trans ⟨fun h2 => ?_, fun ⟨s, hs⟩ _ _ => ⟨s, C.prob_pos s, hs⟩⟩)
  obtain ⟨s, -, hs⟩ := h2 () (mem_singleton_self _)
  exact ⟨s, hs⟩

theorem every_prior (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) (hA : A.Nonempty) {π : Θ → ℝ}
    (hπ : AdmittedPriors.FullSupport A π) : AdmittedPriors.SuperiorP C (AdmittedPriors.mix C A p π) l' l ↔
      ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, ban j ≠ real s j := by
  classical
  have h0 : ∀ s, 0 ≤ AdmittedPriors.mix C A p π s := fun s => sum_nonneg fun θ hθ => mul_nonneg (hπ θ hθ).le (hp θ hθ s)
  have hpos : ∀ s, 0 < AdmittedPriors.mix C A p π s ↔ ∃ θ ∈ A, 0 < p θ s := fun s => by
    constructor
    · intro hs
      by_contra hno
      push Not at hno
      refine absurd hs (not_lt.2 (sum_nonpos fun θ hθ => mul_nonpos_of_nonneg_of_nonpos (hπ θ hθ).le (hno θ hθ)))
    · rintro ⟨θ, hθ, hs⟩
      exact sum_pos' (fun θ hθ => mul_nonneg (hπ θ hθ).le (hp θ hθ s)) ⟨θ, hθ, mul_pos (hπ θ hθ) hs⟩
  have h1 := last_day_beats_iff (A := ({()} : Finset Unit)) (p := fun _ => AdmittedPriors.mix C A p π) h
    (singleton_nonempty _) (fun _ _ => h0) (fun _ _ => by
      obtain ⟨θ, hθ⟩ := hA
      obtain ⟨s, hs⟩ := hp1 θ hθ
      exact ⟨s, (hpos s).2 ⟨θ, hθ, hs⟩⟩) hright hpay hhurt hcost
  rw [AdmittedPriors.beats_singleton_iff] at h1
  refine h1.trans ⟨fun h2 => ?_, fun ⟨θ, hθ, s, hs, hj⟩ _ _ => ⟨s, (hpos s).2 ⟨θ, hθ, hs⟩, hj⟩⟩
  obtain ⟨s, hs, hj⟩ := h2 () (mem_singleton_self _)
  obtain ⟨θ, hθ, hs⟩ := (hpos s).1 hs
  exact ⟨θ, hθ, s, hs, hj⟩

theorem split_of_certain (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) {θ₀ θ₁ : Θ} (h0 : θ₀ ∈ A)
    (hc : ∀ s, 0 < p θ₀ s → ∀ j, ban j = real s j) (h1 : θ₁ ∈ A) (hw : ∃ s, 0 < p θ₁ s ∧ ∃ j, ban j ≠ real s j) :
    AdmittedPriors.Split C A p l' l := by
  constructor
  · intro hB
    obtain ⟨s, hs, j, hj⟩ := (last_day_beats_iff h ⟨θ₀, h0⟩ hp hp1 hright hpay hhurt hcost).1 hB θ₀ h0
    exact hj (hc s hs j)
  · intro hB
    obtain ⟨T, h2, h3⟩ := (hB.1.and (strict_long h (hp θ₁ h1) (t := z + 1) (fun j r => hhurt j r _ (by linarith)) hw)).exists
    exact absurd (h2 θ₁ h1 _ (chooser_min _)) (not_le.2 h3)

theorem SF_not_enough (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) {θ : Θ} (hθ : θ ∈ A)
    (hc : ∀ s, 0 < p θ s → ∀ j, ban j = real s j) {j j' : J} (hj : ban j = true) (hj' : ban j' = false) :
    (∀ r : Bool, ∃ s, 0 < p θ s ∧ ∃ j, real s j = r) ∧ ¬ AdmittedPriors.Beats C A p l' l := by
  obtain ⟨s, hs⟩ := hp1 θ hθ
  refine ⟨fun r => ⟨s, hs, ?_⟩, fun hB => ?_⟩
  · cases r
    · exact ⟨j', by rw [← hc s hs, hj']⟩
    · exact ⟨j, by rw [← hc s hs, hj]⟩
  · obtain ⟨s, hs, j, hne⟩ := (last_day_beats_iff h ⟨θ, hθ⟩ hp hp1 hright hpay hhurt hcost).1 hB θ hθ
    exact hne (hc s hs j)

theorem not_justified (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s)
    (hw : ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, ban j ≠ real s j) (hf : l' ∈ C.feasible) :
    ¬ AdmittedPriors.JustifiedAcross C A p l :=
  fun hj => hj.2 l' hf ((last_day_beats_iff h hA hp hp1 hright hpay hhurt hcost).2 hw)

end Main

theorem earlier_day_beats_iff {l₁ l₂ : C.Law} {k : ℕ} (hk : 0 < k) (h₁ : LastDay C l₁ l D Q e wt lev real real ban)
    (h₂ : LastDay C l₂ l (D + k) Q (fun g => e (g + k)) wt lev real real ban)
    (hQ : ∀ s, ∀ b ∈ Q, C.welfare l₁ s b = C.welfare l₂ s b) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {t₀ : ℝ} (hhurt : ∀ j r, 0 < cost wt lev j r t₀) :
    AdmittedPriors.Beats C A p l₁ l₂ ↔ ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, ban j ≠ real s j := by
  classical
  set E : Finset W.Being := (range k ×ˢ (univ : Finset (J × κ))).image fun q => e q.1 q.2 with hE
  have hin : Set.InjOn (fun q : ℕ × (J × κ) => e q.1 q.2) (range k ×ˢ (univ : Finset (J × κ)) : Finset _) := by
    rintro ⟨g, i⟩ - ⟨g', i'⟩ - hee
    obtain ⟨h1, h2⟩ := h₁.inj g i g' i' hee
    rw [h1, h2]
  have hlate : ∀ s g i, g < k → C.welfare l₂ s (e g i) = lev (ban i.1) (real s i.1) i.1 i.2 := fun s g i hg => by
    rw [h₂.same s _ (h₁.apart g i) fun g' i' hee => ?_, h₁.old]
    have := (h₁.inj _ _ _ _ hee).1
    omega
  have hsame : ∀ s b, b ∉ E → C.welfare l₁ s b = C.welfare l₂ s b := fun s b hb => by
    by_cases h1 : b ∈ Q
    · exact hQ s b h1
    by_cases h2 : ∃ g i, b = e g i
    · obtain ⟨g, i, rfl⟩ := h2
      have hg : k ≤ g := by
        by_contra hlt
        exact hb (mem_image.2 ⟨(g, i), mem_product.2 ⟨mem_range.2 (not_le.1 hlt), mem_univ _⟩, rfl⟩)
      have h3 := h₂.new s (g - k) i
      rw [show g - k + k = g by omega] at h3
      rw [h3, h₁.new]
    · push Not at h2
      rw [h₁.same s b h1 h2, h₂.same s b h1 fun g i => h2 _ i]
  have hval : ∀ (q : C.State → ℝ) (φ : ℝ → ℝ), once C l₁ l₂ E q φ = (k : ℝ) * each C q (fun k : J × κ => wt k.1 k.2)
      (fun s k => lev (real s k.1) (real s k.1) k.1 k.2) (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) φ := fun q φ => by
    unfold once each gain
    rw [sum_product, sum_product, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [hE, sum_image hin, sum_product]
    have : ∀ g ∈ range k, ∑ i : J × κ, q s * C.chance (e g i) * (φ (C.welfare l₁ s (e g i)) - φ (C.welfare l₂ s (e g i))) =
        ∑ i : J × κ, q s * wt i.1 i.2 * (φ (lev (real s i.1) (real s i.1) i.1 i.2) - φ (lev (ban i.1) (real s i.1) i.1 i.2)) :=
      fun g hg => sum_congr rfl fun i _ => by rw [h₁.chance, h₁.new, hlate s g i (mem_range.1 hg)]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [beats_finite_iff hsame]
  constructor
  · rintro ⟨-, θ, hθ, t, ht⟩
    refine ⟨θ, hθ, ?_⟩
    by_contra hno
    push Not at hno
    rw [hval, each_certain (hp θ hθ) hno, mul_zero] at ht
    exact lt_irrefl _ ht
  · rintro ⟨θ, hθ, hw⟩
    refine ⟨fun θ hθ t => ?_, θ, hθ, t₀, ?_⟩
    · rw [hval]
      exact mul_nonneg hk'.le (each_real_nonneg (hp θ hθ) fun j r => hright j r t)
    · rw [hval]
      exact mul_pos hk' (each_real_pos (hp θ hθ) hhurt hw)

section TwoPlaces

variable {wt₂ : κ → ℝ} {lev₂ : Bool → Bool → κ → ℝ} {truth found : C.State → Bool}

noncomputable abbrev cost₂ (wt₂ : κ → ℝ) (lev₂ : Bool → Bool → κ → ℝ) (r : Bool) (t : ℝ) : ℝ :=
  upTo univ wt₂ (lev₂ r r) (lev₂ (!r) r) t

abbrev TwoPlaces (C : Contract W) (l' l : C.Law) (D : ℕ) (Q : Finset W.Being) (e : ℕ → Bool × κ → W.Being) (wt₂ : κ → ℝ)
    (lev₂ : Bool → Bool → κ → ℝ) (truth found : C.State → Bool) : Prop :=
  LastDay C l' l D Q e (fun _ => wt₂) (fun a r _ => lev₂ a r) (fun s _ => truth s) (fun s _ => found s) id

variable {e : ℕ → Bool × κ → W.Being}

noncomputable def net (C : Contract W) (truth found : C.State → Bool) (q : C.State → ℝ) (r : Bool) : ℝ :=
  ∑ s ∈ C.states, if truth s = r then (if found s = r then q s else -q s) else 0

theorem each_two (q : C.State → ℝ) (t : ℝ) : each C q (fun k : Bool × κ => wt₂ k.2)
    (fun s k => lev₂ (found s) (truth s) k.2) (fun s k => lev₂ (id k.1) (truth s) k.2) (fun z => min z t) =
      net C truth found q true * cost₂ wt₂ lev₂ true t + net C truth found q false * cost₂ wt₂ lev₂ false t := by
  have h := each_eq (C := C) (J := Bool) (κ := κ) (wt := fun _ => wt₂) (lev := fun a r _ => lev₂ a r)
    (real := fun s _ => truth s) (after := fun s _ => found s) (ban := id) q t
  refine h.trans ?_
  unfold net
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool, turn, cost, cost₂, id]
  rcases truth s <;> rcases found s <;> simp

theorem errs_beats (h : TwoPlaces C l' l D Q e wt₂ lev₂ truth found) (hA : A.Nonempty)
    (hright : ∀ r t, 0 ≤ cost₂ wt₂ lev₂ r t) {z : ℝ}
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hhurt : ∀ r t, z < t → 0 < cost₂ wt₂ lev₂ r t)
    (hnet : ∀ θ ∈ A, (∀ r, 0 ≤ net C truth found (p θ) r) ∧ ∃ r, 0 < net C truth found (p θ) r) :
    AdmittedPriors.Beats C A p l' l := by
  have hpos : ∀ θ ∈ A, ∀ t, (∀ r, 0 < cost₂ wt₂ lev₂ r t) → 0 < each C (p θ) (fun k : Bool × κ => wt₂ k.2)
      (fun s k => lev₂ (found s) (truth s) k.2) (fun s k => lev₂ (id k.1) (truth s) k.2) (fun z => min z t) :=
    fun θ hθ t ht => by
      rw [each_two]
      obtain ⟨h1, r, h2⟩ := hnet θ hθ
      cases r
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (h1 _) (ht _).le) (mul_pos h2 (ht _))
      · exact add_pos_of_pos_of_nonneg (mul_pos h2 (ht _)) (mul_nonneg (h1 _) (ht _).le)
  refine (beats_repeats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
  · rcases le_or_gt t z with ht | ht
    · have h0 : 0 ≤ each C (p θ) (fun k : Bool × κ => wt₂ k.2) (fun s k => lev₂ (found s) (truth s) k.2)
          (fun s k => lev₂ (id k.1) (truth s) k.2) (fun z => min z t) := by
        rw [each_two]
        exact add_nonneg (mul_nonneg ((hnet θ hθ).1 _) (hright _ _)) (mul_nonneg ((hnet θ hθ).1 _) (hright _ _))
      rcases h0.lt_or_eq with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h0.symm, (once_nil ht hpay).ge⟩
    · exact Or.inl (hpos θ hθ t fun r => hhurt r t ht)
  · obtain ⟨θ, hθ⟩ := hA
    exact ⟨θ, hθ, z + 1, Or.inl (hpos θ hθ _ fun r => hhurt r _ (by linarith))⟩

theorem errs_fails (h : TwoPlaces C l' l D Q e wt₂ lev₂ truth found) (hright : ∀ r t, 0 ≤ cost₂ wt₂ lev₂ r t) {θ : Θ}
    (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hp1 : ∃ s, 0 < p θ s) (hpay : ∀ s, ∀ b ∈ Q, C.welfare l' s b < C.welfare l s b)
    (hQ : Q.Nonempty) (hnet : ∀ r, net C truth found (p θ) r ≤ 0) : ¬ AdmittedPriors.Beats C A p l' l := by
  intro hB
  obtain ⟨b, hb⟩ := hQ
  obtain ⟨s, hs⟩ := hp1
  have h1 := once_neg_cap (t := C.welfare l s b) hp hs hb (fun s b hb => (hpay s b hb).le) (hpay s b hb) (hpay s b hb)
  have h2 := ((beats_repeats_iff h).1 hB).1 θ hθ (C.welfare l s b)
  rw [each_two] at h2
  have h3 := mul_nonpos_of_nonpos_of_nonneg (hnet true) (hright true (C.welfare l s b))
  have h4 := mul_nonpos_of_nonpos_of_nonneg (hnet false) (hright false (C.welfare l s b))
  rcases h2 with h2 | ⟨-, h2⟩ <;> linarith

theorem payers_iff (h : TwoPlaces C l' l D Q e wt₂ lev₂ truth truth) (hQ : Q.Nonempty) (hA : A.Nonempty)
    (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s)
    (hpay : ∀ s, ∀ b ∈ Q, C.welfare l' s b < C.welfare l s b)
    (hsame : ∀ s s', ∀ b ∈ Q, C.welfare l' s b = C.welfare l' s' b)
    (hcert : ∀ r, ∃ θ ∈ A, ∀ s, 0 < p θ s → truth s = r) : AdmittedPriors.Beats C A p l' l ↔
      ∀ r t, 0 ≤ cost₂ wt₂ lev₂ r t ∧ ((∃ s, ∃ b ∈ Q, C.welfare l' s b < t) → 0 < cost₂ wt₂ lev₂ r t) := by
  have hnet : ∀ (q : C.State → ℝ) r, net C truth truth q r = ∑ s ∈ C.states, if truth s = r then q s else 0 := fun q r =>
    sum_congr rfl fun s _ => by by_cases h0 : truth s = r <;> simp [h0]
  have hnn : ∀ θ ∈ A, ∀ r, 0 ≤ net C truth truth (p θ) r := fun θ hθ r => by
    rw [hnet]
    exact sum_nonneg fun s _ => by split_ifs; exacts [hp θ hθ s, le_rfl]
  have hps : ∀ θ ∈ A, ∀ s, 0 < p θ s → 0 < net C truth truth (p θ) (truth s) := fun θ hθ s hs => by
    rw [hnet]
    exact sum_pos' (fun s _ => by split_ifs; exacts [hp θ hθ s, le_rfl]) ⟨s, C.mem_states s, by simpa using hs⟩
  constructor
  · intro hB r t
    obtain ⟨θ, hθ, hr⟩ := hcert r
    obtain ⟨s, hs⟩ := hp1 θ hθ
    have h0 : net C truth truth (p θ) (!r) = 0 := by
      rw [hnet]
      refine sum_eq_zero fun s _ => ?_
      split_ifs with h1
      · refine le_antisymm (not_lt.1 fun h2 => ?_) (hp θ hθ s)
        have := hr s h2
        rw [h1] at this
        cases r <;> simp at this
      · rfl
    have h1 : 0 < net C truth truth (p θ) r := by have := hps θ hθ s hs; rwa [hr s hs] at this
    have h2 := ((beats_repeats_iff h).1 hB).1 θ hθ t
    have h3 : each C (p θ) (fun k : Bool × κ => wt₂ k.2) (fun s k => lev₂ (truth s) (truth s) k.2)
        (fun s k => lev₂ (id k.1) (truth s) k.2) (fun z => min z t) = net C truth truth (p θ) r * cost₂ wt₂ lev₂ r t := by
      rw [each_two]
      cases r
      · rw [show net C truth truth (p θ) true = 0 from h0, zero_mul, zero_add]
      · rw [show net C truth truth (p θ) false = 0 from h0, zero_mul, add_zero]
    rw [h3] at h2
    refine ⟨?_, ?_⟩
    · rcases h2 with h2 | ⟨h2, -⟩
      · exact ((mul_pos_iff_of_pos_left h1).1 h2).le
      · exact ((mul_eq_zero.1 h2).resolve_left h1.ne').ge
    · rintro ⟨s', b, hb, hlt⟩
      rcases h2 with h2 | ⟨-, h2⟩
      · exact (mul_pos_iff_of_pos_left h1).1 h2
      · have := once_neg_cap (t := t) (hp θ hθ) hs hb (fun s b hb => (hpay s b hb).le) (hpay s b hb)
          (by rw [hsame s s' b hb]; exact hlt)
        linarith
  · intro hc
    have hpos : ∀ θ ∈ A, ∀ t, (∃ s, ∃ b ∈ Q, C.welfare l' s b < t) → 0 < each C (p θ) (fun k : Bool × κ => wt₂ k.2)
        (fun s k => lev₂ (truth s) (truth s) k.2) (fun s k => lev₂ (id k.1) (truth s) k.2) (fun z => min z t) :=
      fun θ hθ t ht => by
        obtain ⟨s, hs⟩ := hp1 θ hθ
        have h1 := hps θ hθ s hs
        rw [each_two]
        rcases h0 : truth s
        · rw [h0] at h1
          exact add_pos_of_nonneg_of_pos (mul_nonneg (hnn θ hθ _) (hc _ t).1) (mul_pos h1 ((hc _ t).2 ht))
        · rw [h0] at h1
          exact add_pos_of_pos_of_nonneg (mul_pos h1 ((hc _ t).2 ht)) (mul_nonneg (hnn θ hθ _) (hc _ t).1)
    refine (beats_repeats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
    · by_cases ht : ∃ s, ∃ b ∈ Q, C.welfare l' s b < t
      · exact Or.inl (hpos θ hθ t ht)
      · push Not at ht
        have h0 : 0 ≤ each C (p θ) (fun k : Bool × κ => wt₂ k.2) (fun s k => lev₂ (truth s) (truth s) k.2)
            (fun s k => lev₂ (id k.1) (truth s) k.2) (fun z => min z t) := by
          rw [each_two]
          exact add_nonneg (mul_nonneg (hnn θ hθ _) (hc _ t).1) (mul_nonneg (hnn θ hθ _) (hc _ t).1)
        rcases h0.lt_or_eq with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨h0.symm, (once_nil le_rfl fun s b hb => ⟨ht s b hb, (hpay s b hb).le⟩).ge⟩
    · obtain ⟨θ, hθ⟩ := hA
      obtain ⟨b, hb⟩ := hQ
      obtain ⟨s, hs⟩ := hp1 θ hθ
      exact ⟨θ, hθ, C.welfare l' s b + 1, Or.inl (hpos θ hθ _ ⟨s, b, hb, by linarith⟩)⟩

end TwoPlaces

end Cases

section Plain

variable {J : Type*} [Fintype J] {vy vx y f x h : J → ℝ}

def wtP (vy vx : J → ℝ) (j : J) (i : Bool) : ℝ := if i then vx j else vy j

def levP (y f x h : J → ℝ) (a r : Bool) (j : J) (i : Bool) : ℝ :=
  if i then (if r && !a then x j - h j else x j) else (if a then y j - f j else y j)

omit [Fintype J] in
theorem costP_true (j : J) (t : ℝ) : cost (wtP vy vx) (levP y f x h) j true t =
    vx j * (min (x j) t - min (x j - h j) t) - vy j * (min (y j) t - min (y j - f j) t) := by
  simp [cost, upTo, gain, wtP, levP]; ring

omit [Fintype J] in
theorem costP_false (j : J) (t : ℝ) : cost (wtP vy vx) (levP y f x h) j false t =
    vy j * (min (y j) t - min (y j - f j) t) := by
  simp [cost, upTo, gain, wtP, levP]

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
  {D : ℕ} {Q : Finset W.Being} {e : ℕ → J × Bool → W.Being} {real : C.State → J → Bool} {ban : J → Bool}

theorem last_day_plain (hL : LastDay C l' l D Q e (wtP vy vx) (levP y f x h) real real ban) (hA : A.Nonempty)
    (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) (hvy : ∀ j, 0 < vy j) (hvx : ∀ j, 0 < vx j)
    (hf : ∀ j, 0 < f j) (hh : ∀ j, 0 < h j) (hdeep : ∀ j, x j - h j < y j - f j)
    (hworth : ∀ j, vy j * f j < vx j * min (h j) (y j - (x j - h j))) {z : ℝ}
    (hz : ∀ j, x j - h j ≤ z ∧ y j - f j ≤ z)
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b) :
    AdmittedPriors.Beats C A p l' l ↔ ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, ban j ≠ real s j := by
  refine last_day_beats_iff hL hA hp hp1 (fun j r t => ?_) hpay (fun j r t ht => ?_) hcost
  · cases r
    · rw [costP_false]
      exact mul_nonneg (hvy j).le (sub_nonneg.2 (min_le_min_right t (by linarith [hf j])))
    · rw [costP_true, sub_nonneg]
      exact (two_losers_iff (hvy j) (hvx j) (hf j) (hh j)).2 ⟨(hdeep j).le, (hworth j).le⟩ t
  · cases r
    · rw [costP_false]
      refine mul_pos (hvy j) (sub_pos.2 ?_)
      rw [min_eq_left (show y j - f j ≤ t by linarith [(hz j).2])]
      exact lt_min (by linarith [hf j]) (by linarith [(hz j).2])
    · rw [costP_true, sub_pos]
      exact two_losers_lt (hvy j) (hvx j) (hf j) (hh j) (hdeep j) (hworth j) (by linarith [(hz j).1])

end Plain

namespace Example

abbrev world : World where
  Being := ℕ × Fin 5
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party _ := True
  actor b := b = (0, 0) ∨ b = (0, 2)
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Fin 5
  lineage b := b
  lives _ := trivial
  entity_backed _ := ⟨(0, 0), trivial⟩
  animal_sentient _ _ := trivial
  animal_not_party _ hb := by cases hb
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_Iic T).prod (Set.finite_univ (α := Fin 5))).subset fun b hb => ⟨hb, trivial⟩
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun b hb => hb
  lineage_single _ _ h _ := h

abbrev Finding := Bool → Bool → Bool

def sure : Finding := fun r _ => r

def errs : Finding := fun r c => if c then r else !r

def w (o : Bool → Bool) (fd : Finding) (l : Bool) (s : Bool × Bool × Bool) (b : ℕ × Fin 5) : ℝ :=
  let a (j : Bool) : Bool := if l && decide (1 ≤ b.1) then fd s.2.1 s.2.2 else o j
  match b.2 with
  | 0 => if a false then 8 else 9
  | 1 => if s.2.1 && !(a false) then 1 else 5
  | 2 => if a true then 8 else 9
  | 3 => if s.2.1 && !(a true) then 1 else 5
  | 4 => if l && decide (b.1 = 0) then 9 else 12

variable (o : Bool → Bool) (fd : Finding)

theorem w_nonneg (l s b) : 0 ≤ w o fd l s b := by
  obtain ⟨g, i⟩ := b
  fin_cases i <;> simp only [w] <;> split_ifs <;> norm_num

theorem w_le (l s b) : w o fd l s b ≤ 12 := by
  obtain ⟨g, i⟩ := b
  fin_cases i <;> simp only [w] <;> split_ifs <;> norm_num

noncomputable abbrev C : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Bool × Bool × Bool, states := Finset.univ
      bad := fun s b => b = if s.1 then (0, 0) else (0, 2)
      bad_actor := fun s b hb => by subst hb; rcases s with ⟨_ | _, _⟩ <;> simp
      some_bad := fun s => ⟨_, rfl⟩
      some_good := fun s => by
        rcases s with ⟨_ | _, r⟩
        · exact ⟨(0, 0), Or.inl rfl, by simp⟩
        · exact ⟨(0, 2), Or.inr rfl, by simp⟩
      bad_possible := fun b hb => by
        rcases hb with rfl | rfl
        · exact ⟨⟨(true, true, true), by simp⟩, ⟨(false, true, true), by simp⟩⟩
        · exact ⟨⟨(false, true, true), by simp⟩, ⟨(true, true, true), by simp⟩⟩
      animal_lower := fun _ _ hb _ => by cases hb }
    (Assemble.Economy.offset (w o fd) 0 60 (fun l s b => by simpa using w_nonneg o fd l s b) (by norm_num)
      fun l s _ n g hg => by
        have h1 : g.card ≤ 5 := by
          refine (card_le_card_of_injOn (t := (univ : Finset (Fin 5))) (fun b => b.2) (fun _ _ => mem_coe.2 (mem_univ _))
            fun b hb b' hb' he => Prod.ext ?_ he).trans (by simp)
          rw [show b.1 = n from (hg b hb).2, show b'.1 = n from (hg b' hb').2]
        have h2 : ∑ b ∈ g, (w o fd l s b + 0) ≤ g.card • (12 : ℝ) := sum_le_card_nsmul _ _ _ fun b _ => by
          rw [add_zero]; exact w_le o fd l s b
        have h3 : (g.card : ℝ) ≤ 5 := by exact_mod_cast h1
        rw [nsmul_eq_mul] at h2
        linarith)

noncomputable def p (a : ℝ) (θ : Bool) (s : Bool × Bool × Bool) : ℝ :=
  if s.2.1 = θ then (if s.2.2 then a / 2 else (1 - a) / 2) else 0

theorem p_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (θ s) : 0 ≤ p a θ s := by unfold p; split_ifs <;> linarith

def idx (k : Bool × Bool) : Fin 5 := match k with
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

theorem lastDay : LastDay (C o fd) true false 1 {(0, 4)} (fun g k => (1 + g, idx k)) (wtP (fun _ : Bool => 1) fun _ => 1)
    (levP (fun _ => 9) (fun _ => 1) (fun _ => 5) fun _ => 4) (fun s _ => s.2.1) (fun s _ => fd s.2.1 s.2.2) o where
  inj g i g' i' he := by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    refine ⟨by simpa using h1, ?_⟩
    rcases i with ⟨_ | _, _ | _⟩ <;> rcases i' with ⟨_ | _, _ | _⟩ <;> simp [idx] at h2 ⊢
  gen g i := rfl
  chance g i := by rcases i with ⟨_ | _, _ | _⟩ <;> rfl
  new s g i := by
    show w o fd true s (1 + g, idx i) = _
    rcases i with ⟨_ | _, _ | _⟩ <;> simp only [w, idx, levP] <;> simp <;> norm_num
  old s g i := by
    show w o fd false s (1 + g, idx i) = _
    rcases i with ⟨_ | _, _ | _⟩ <;> simp only [w, idx, levP] <;> simp <;> norm_num
  apart g i := by simp
  same s b hb hn := by
    obtain ⟨g, i⟩ := b
    show w o fd true s (g, i) = w o fd false s (g, i)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · fin_cases i <;> simp [w] at hb ⊢
    · obtain ⟨g, rfl⟩ : ∃ g', g = 1 + g' := ⟨g - 1, by omega⟩
      fin_cases i
      · exact absurd rfl (hn g (false, false))
      · exact absurd rfl (hn g (false, true))
      · exact absurd rfl (hn g (true, false))
      · exact absurd rfl (hn g (true, true))
      · simp [w]

theorem payer (s : Bool × Bool × Bool) {b : world.Being} (hb : b ∈ ({(0, 4)} : Finset world.Being)) :
    (C o fd).welfare true s b = 9 ∧ (C o fd).welfare false s b = 12 := by
  rw [mem_singleton.1 hb]
  show w o fd true s (0, 4) = 9 ∧ w o fd false s (0, 4) = 12
  simp [w]

theorem beats_iff : AdmittedPriors.Beats (C o sure) (univ : Finset Bool) (p 1) true false ↔
    ∀ θ : Bool, ∃ j, o j ≠ θ := by
  refine (last_day_plain (lastDay o sure) univ_nonempty (fun θ _ s => p_nonneg zero_le_one le_rfl θ s)
      (fun θ _ => ⟨(true, θ, true), by simp [p]⟩) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (z := 8) (fun _ => by norm_num)
      (fun s b hb => by obtain ⟨h1, h2⟩ := payer o sure s hb; rw [h1, h2]; norm_num)
      ⟨(0, 4), mem_singleton_self _, fun s => by
        obtain ⟨h1, h2⟩ := payer o sure s (mem_singleton_self _); rw [h1, h2]; norm_num⟩).trans ?_
  constructor
  · intro h θ
    obtain ⟨⟨a, r, c⟩, hs, j, hj⟩ := h θ (mem_univ _)
    refine ⟨j, ?_⟩
    have : r = θ := by by_contra hne; simp [p, hne] at hs
    exact this ▸ hj
  · intro h θ _
    obtain ⟨j, hj⟩ := h θ
    exact ⟨(true, θ, true), by simp [p], j, hj⟩

theorem opposite_laws : AdmittedPriors.Beats (C id sure) (univ : Finset Bool) (p 1) true false ∧
    ¬ AdmittedPriors.JustifiedAcross (C id sure) (univ : Finset Bool) (p 1) false :=
  have hB := (beats_iff id).2 fun θ => ⟨!θ, by simp⟩
  ⟨hB, fun hj => hj.2 true trivial hB⟩

theorem one_law : ¬ AdmittedPriors.Beats (C (fun _ => false) sure) (univ : Finset Bool) (p 1) true false := fun h => by
  obtain ⟨j, hj⟩ := (beats_iff _).1 h false
  exact hj rfl

def wtE (_ : Bool) : ℝ := 1

def levE (a r i : Bool) : ℝ := if i then (if r && !a then 1 else 5) else (if a then 8 else 9)

theorem costE_false (t : ℝ) : cost₂ wtE levE false t = min 9 t - min 8 t := by simp [upTo, gain, wtE, levE]

theorem costE_true (t : ℝ) : cost₂ wtE levE true t = 1 * (min 5 t - min (5 - 4) t) - 1 * (min 9 t - min (9 - 1) t) := by
  simp only [upTo, gain, wtE, levE, Fintype.sum_bool]
  norm_num
  ring

theorem costE_nonneg (r t) : 0 ≤ cost₂ wtE levE r t := by
  cases r
  · rw [costE_false]; exact sub_nonneg.2 (min_le_min_right t (by norm_num))
  · rw [costE_true]; exact sub_nonneg.2 ((two_losers_iff one_pos one_pos one_pos (by norm_num)).2 (by norm_num) t)

theorem costE_pos (r) {t : ℝ} (ht : 9 < t) : 0 < cost₂ wtE levE r t := by
  cases r
  · rw [costE_false, min_eq_left ht.le, min_eq_left (show (8 : ℝ) ≤ t by linarith)]; norm_num
  · rw [costE_true]
    exact sub_pos.2 (two_losers_lt one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by linarith))

theorem two : TwoPlaces (C id fd) true false 1 {(0, 4)} (fun g k => (1 + g, idx k)) wtE levE (fun s => s.2.1)
    (fun s => fd s.2.1 s.2.2) where
  inj := (lastDay id fd).inj
  gen g i := rfl
  chance g i := by rcases i with ⟨_ | _, _ | _⟩ <;> rfl
  new s g i := by
    show w id fd true s (1 + g, idx i) = _
    rcases i with ⟨_ | _, _ | _⟩ <;> simp only [w, idx, levE] <;> simp
  old s g i := by
    show w id fd false s (1 + g, idx i) = _
    rcases i with ⟨_ | _, _ | _⟩ <;> simp only [w, idx, levE] <;> simp
  apart g i := by simp
  same := (lastDay id fd).same

theorem payers : AdmittedPriors.Beats (C id sure) (univ : Finset Bool) (p 1) true false := by
  refine (payers_iff (two sure) (singleton_nonempty _) univ_nonempty
    (fun θ _ s => p_nonneg zero_le_one le_rfl θ s) (fun θ _ => ⟨(true, θ, true), by simp [p]⟩)
    (fun s b hb => by obtain ⟨h1, h2⟩ := payer id sure s hb; rw [h1, h2]; norm_num)
    (fun s s' b hb => by rw [(payer id sure s hb).1, (payer id sure s' hb).1])
    (fun r => ⟨r, mem_univ _, fun s hs => by by_contra hne; simp [p, hne] at hs⟩)).2 fun r t => ⟨costE_nonneg r t, ?_⟩
  rintro ⟨s, b, hb, ht⟩
  rw [(payer id sure s hb).1] at ht
  exact costE_pos r ht

theorem net_eq (a : ℝ) (θ r : Bool) : net (C id errs) (fun s : Bool × Bool × Bool => s.2.1) (fun s => errs s.2.1 s.2.2)
    (p a θ) r = if r = θ then 2 * a - 1 else 0 := by
  show ∑ s : Bool × Bool × Bool, (if s.2.1 = r then (if errs s.2.1 s.2.2 = r then p a θ s else -p a θ s) else 0) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, errs, p]
  cases θ <;> cases r <;> simp <;> ring

theorem erring : AdmittedPriors.Beats (C id errs) (univ : Finset Bool) (p (2 / 3)) true false ∧
    ¬ AdmittedPriors.Beats (C id errs) (univ : Finset Bool) (p (1 / 2)) true false := by
  constructor
  · exact errs_beats (two errs) univ_nonempty costE_nonneg (z := 9)
      (fun s b hb => by obtain ⟨h1, h2⟩ := payer id errs s hb; rw [h1, h2]; norm_num)
      (fun r t ht => costE_pos r ht)
      fun θ _ => ⟨fun r => by rw [net_eq]; split_ifs <;> norm_num, θ, by rw [net_eq]; norm_num⟩
  · exact errs_fails (two errs) costE_nonneg (mem_univ true) (fun s => p_nonneg (by norm_num) (by norm_num) _ s)
      ⟨(true, true, true), by norm_num [p]⟩
      (fun s b hb => by obtain ⟨h1, h2⟩ := payer id errs s hb; rw [h1, h2]; norm_num) (singleton_nonempty _)
      fun r => by rw [net_eq]; split_ifs <;> norm_num

end Example

end Lex.BareLastDay
