import Lex.Organs
import Lex.Majority
import Lex.Concentration

open Finset

namespace Lex.Elections

open Contract (chanceOf chanceOf_nonneg chanceOf_pos chanceOf_false selfish_gt_half bad_lt_half)
open Majority (winStanding_lt veilValue_lt majorityOn only sum_only majorityOn_isMajority)
open Concentration (lv_dominance prefers_of_lv superior_of_error_lt)

section RaeTaylor

variable {V : Type*} [Fintype V] [DecidableEq V]

open Majority

theorem stake_majority_best {w : V → ℝ} (E : Finset V) (hE : ∀ v, v ∉ E → w v = 0) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Majority.Decision V) :
    veilValue w μ φ f ≤ veilValue w μ φ (majorityOn w E) := by
  have hw : only w E = w := funext fun v => by
    unfold Majority.only
    split_ifs with h
    · rfl
    · exact (hE v h).symm
  have hg : IsMajority w (majorityOn w E) := by
    have := majorityOn_isMajority w E
    rwa [hw] at this
  exact veilValue_le hg hμ hφ f

end RaeTaylor

noncomputable def w3 : Fin 3 → ℝ := fun _ => 1

theorem exclusion_flips :
    majorityOn w3 {0} {1, 2} = false ∧ majorityOn w3 univ {1, 2} = true := by
  have e1 : ({1, 2}ᶜ ∩ {0} : Finset (Fin 3)) = {0} := by decide
  have e2 : ({1, 2} ∩ {0} : Finset (Fin 3)) = ∅ := by decide
  have e3 : ({1, 2}ᶜ ∩ univ : Finset (Fin 3)) = {0} := by decide
  have e4 : ({1, 2} ∩ univ : Finset (Fin 3)) = {1, 2} := by decide
  simp only [majorityOn, w3, e1, e2, e3, e4]
  norm_num [Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]

theorem w3_split : ∑ v ∈ ({1, 2} : Finset (Fin 3))ᶜ, w3 v ≠ ∑ v ∈ ({1, 2} : Finset (Fin 3)), w3 v := by
  have e : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  rw [e]
  norm_num [w3, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]

theorem exclusion_worse {μ : Finset (Fin 3) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {1, 2}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue w3 μ φ (majorityOn w3 {0}) < Majority.veilValue w3 μ φ (majorityOn w3 univ) := by
  have hw : only w3 univ = w3 := funext fun v => by simp [only]
  have hg : Majority.IsMajority w3 (majorityOn w3 univ) := by
    have := majorityOn_isMajority w3 univ
    rwa [hw] at this
  refine veilValue_lt hg hμ h01 hS w3_split ?_
  rw [exclusion_flips.1, exclusion_flips.2]
  decide

noncomputable def w4 : Fin 4 → ℝ := fun v => if v = 3 then 0 else 1

noncomputable def one4 : Fin 4 → ℝ := fun _ => 1

theorem membership_flips :
    majorityOn one4 {1, 2, 3} {0, 1} = false ∧ majorityOn w4 {0, 1, 2} {0, 1} = true := by
  have e1 : ({0, 1}ᶜ ∩ {1, 2, 3} : Finset (Fin 4)) = {2, 3} := by decide
  have e2 : ({0, 1} ∩ {1, 2, 3} : Finset (Fin 4)) = {1} := by decide
  have e3 : ({0, 1}ᶜ ∩ {0, 1, 2} : Finset (Fin 4)) = {2} := by decide
  have e4 : ({0, 1} ∩ {0, 1, 2} : Finset (Fin 4)) = {0, 1} := by decide
  simp only [majorityOn, w4, one4, e1, e2, e3, e4]
  norm_num [Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide), Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]

theorem w4_split : ∑ v ∈ ({0, 1} : Finset (Fin 4))ᶜ, w4 v ≠ ∑ v ∈ ({0, 1} : Finset (Fin 4)), w4 v := by
  have e : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  rw [e]
  norm_num [w4, Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide), Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]

theorem membership_worse {μ : Finset (Fin 4) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {0, 1}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue w4 μ φ (majorityOn one4 {1, 2, 3}) <
      Majority.veilValue w4 μ φ (majorityOn w4 {0, 1, 2}) := by
  have hw : only w4 {0, 1, 2} = w4 := funext fun v => by
    fin_cases v <;> simp [only, w4]
  have hg : Majority.IsMajority w4 (majorityOn w4 {0, 1, 2}) := by
    have := majorityOn_isMajority w4 {0, 1, 2}
    rwa [hw] at this
  refine veilValue_lt hg hμ h01 hS w4_split ?_
  rw [membership_flips.1, membership_flips.2]
  decide

section Proxy

variable {W : World} {C : Contract W}

structure Proxy (C : Contract W) (lAge lTest : C.Law) where

  c : W.Being → ℝ

  m : W.Being → ℝ
  wel : ∀ s b, C.welfare lAge s b = C.welfare lTest s b + c b - m b

namespace Proxy

variable {lAge lTest : C.Law} (X : Proxy C lAge lTest)

theorem expect_id_sub (b : W.Being) :
    C.expect id lAge b - C.expect id lTest b = Contract.mass C * (X.c b - X.m b) := by
  unfold Contract.expect Contract.mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by simp only [id, X.wel]; ring

theorem age_not_justified (hle : ∀ b, X.c b ≤ X.m b) {b₀ : W.Being} (hlt : X.c b₀ < X.m b₀)
    (hT : lTest ∈ C.feasible) [Nonempty C.State] : ¬ C.Justified lAge :=
  Contract.not_justified_of_better hT (fun s b => by rw [X.wel]; linarith [hle b])
    ⟨Classical.arbitrary _, b₀, by rw [X.wel]; linarith⟩

theorem test_not_justified (hle : ∀ b, X.m b ≤ X.c b) {b₀ : W.Being} (hlt : X.m b₀ < X.c b₀)
    (hA : lAge ∈ C.feasible) [Nonempty C.State] : ¬ C.Justified lTest :=
  Contract.not_justified_of_better hA (fun s b => by rw [X.wel]; linarith [hle b])
    ⟨Classical.arbitrary _, b₀, by rw [X.wel]; linarith⟩

end Proxy

end Proxy

section PR

variable {P : Type*} [Fintype P] [DecidableEq P]

open Majority

noncomputable def assembly (seats : P → ℝ) : Majority.Decision P := majorityOn seats univ

theorem assembly_isMajority {st seats : P → ℝ} {c : ℝ} (hc : 0 < c) (hs : ∀ p, seats p = c * st p) :
    IsMajority st (assembly seats) := by
  intro S
  have e : ∀ T : Finset P, ∑ v ∈ T ∩ univ, seats v = c * ∑ v ∈ T, st v := fun T => by
    rw [Finset.inter_univ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => hs v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [assembly, majorityOn, e, decide_eq_true_eq]
    exact mul_lt_mul_of_pos_left h hc
  · simp only [assembly, majorityOn, e, decide_eq_false_iff_not, not_lt]
    exact (mul_lt_mul_of_pos_left h hc).le

theorem pr_best {st seats : P → ℝ} {c : ℝ} (hc : 0 < c) (hs : ∀ p, seats p = c * st p) {μ : Finset P → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Majority.Decision P) :
    veilValue st μ φ f ≤ veilValue st μ φ (assembly seats) :=
  veilValue_le (assembly_isMajority hc hs) hμ hφ f

end PR

noncomputable def st2 : Fin 2 → ℝ := fun p => if p = 0 then 4 else 5

noncomputable def seats2 : Fin 2 → ℝ := fun p => if p = 0 then 2 else 1

theorem minority_wins_seats : assembly seats2 {0} = true ∧ assembly st2 {0} = false := by
  have e1 : ({0}ᶜ ∩ univ : Finset (Fin 2)) = {1} := by decide
  have e2 : ({0} ∩ univ : Finset (Fin 2)) = {0} := by decide
  simp only [assembly, majorityOn, seats2, st2, e1, e2]
  norm_num

theorem disproportional_worse {μ : Finset (Fin 2) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {0}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue st2 μ φ (assembly seats2) < Majority.veilValue st2 μ φ (assembly st2) := by
  have hg : Majority.IsMajority st2 (assembly st2) := assembly_isMajority one_pos fun p => (one_mul _).symm
  have e : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  refine veilValue_lt hg hμ h01 hS ?_ ?_
  · rw [e]
    norm_num [st2]
  · rw [minority_wins_seats.1, minority_wins_seats.2]
    decide

def wonSeats (d k : ℕ) (votes : ℕ → ℕ) : ℕ := ((range d).filter fun i => k < 2 * votes i).card

def totalVotes (d : ℕ) (votes : ℕ → ℕ) : ℕ := ∑ i ∈ range d, votes i

theorem seats_need_votes (d c : ℕ) (votes : ℕ → ℕ) : (c + 1) * wonSeats d (2 * c + 1) votes ≤ totalVotes d votes := by
  unfold wonSeats totalVotes
  calc (c + 1) * ((range d).filter fun i => 2 * c + 1 < 2 * votes i).card
      = ((range d).filter fun i => 2 * c + 1 < 2 * votes i).card • (c + 1) := by rw [smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ (range d).filter (fun i => 2 * c + 1 < 2 * votes i), votes i :=
        Finset.card_nsmul_le_sum _ _ _ fun i hi => by
          have := (Finset.mem_filter.1 hi).2
          omega
    _ ≤ ∑ i ∈ range d, votes i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem gerrymander (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ∃ votes : ℕ → ℕ, (∀ i, votes i ≤ 2 * c + 1) ∧ wonSeats (2 * a + 1) (2 * c + 1) votes = a + 1 ∧
      totalVotes (2 * a + 1) votes = (a + 1) * (c + 1) ∧ 2 * ((a + 1) * (c + 1)) < (2 * a + 1) * (2 * c + 1) := by
  refine ⟨fun i => if i < a + 1 then c + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, ?_, ?_, by nlinarith⟩
  · unfold wonSeats
    have : (range (2 * a + 1)).filter (fun i => 2 * c + 1 < 2 * (if i < a + 1 then c + 1 else 0)) =
        range (a + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      split_ifs <;> omega
    rw [this, card_range]
  · unfold totalVotes
    rw [show 2 * a + 1 = (a + 1) + a by ring, Finset.sum_range_add]
    have h1 : ∑ i ∈ range (a + 1), (if i < a + 1 then c + 1 else 0) = ∑ _i ∈ range (a + 1), (c + 1) :=
      Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.1 hi; simp [this]
    have h2 : ∑ j ∈ range a, (if a + 1 + j < a + 1 then c + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs <;> omega
    rw [h1, h2, Finset.sum_const, card_range, smul_eq_mul, add_zero]

theorem majority_of_seats_needs (a c : ℕ) (votes : ℕ → ℕ) (h : a + 1 ≤ wonSeats (2 * a + 1) (2 * c + 1) votes) :
    (a + 1) * (c + 1) ≤ totalVotes (2 * a + 1) votes := by
  have := seats_need_votes (2 * a + 1) c votes
  nlinarith

theorem district_example :
    wonSeats 3 3 (fun i => if i < 2 then 2 else 0) = 2 ∧ totalVotes 3 (fun i => if i < 2 then 2 else 0) = 4 := by
  decide

section Drawing

variable {W : World} {C : Contract W}

open Classical in

structure Drawing (C : Contract W) (l l' : C.Law) where

  E : C.State → Prop

  E' : C.State → Prop

  base : W.Being → ℝ

  harm : W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  wel : ∀ s b, C.welfare l s b = base b - if E s then harm b else 0
  wel' : ∀ s b, C.welfare l' s b = base b - if E' s then harm b else 0

namespace Drawing

variable {l l' : C.Law} (D : Drawing C l l')

open Classical in

theorem expect_eq {F : C.State → Prop} {l₀ : C.Law} {x h : ℝ} {b : W.Being}
    (hw : ∀ s, C.welfare l₀ s b = x - if F s then h else 0) (φ : ℝ → ℝ) :
    C.expect φ l₀ b = chanceOf C F * φ (x - h) + (Contract.mass C - chanceOf C F) * φ x := by
  have e : ∀ s, φ (C.welfare l₀ s b) = if F s then φ (x - h) else φ x := fun s => by
    rw [hw s]
    split_ifs <;> simp
  unfold Contract.expect
  simp only [e]
  exact Contract.sum_ite_prop F _ _

theorem expect_le (hm : chanceOf C D.E ≤ chanceOf C D.E') {φ : ℝ → ℝ} (hφ : Monotone φ) (b : W.Being) :
    C.expect φ l' b ≤ C.expect φ l b := by
  rw [expect_eq (D.wel' · b), expect_eq (D.wel · b)]
  have h1 : φ (D.base b - D.harm b) ≤ φ (D.base b) := hφ (by linarith [D.harm_nonneg b])
  nlinarith

theorem prefers (hm : chanceOf C D.E ≤ chanceOf C D.E') : C.Prefers l l' :=
  Contract.prefers_of_expect fun _ hφ b => D.expect_le hm hφ.1 b

theorem superior (hm : chanceOf C D.E < chanceOf C D.E') {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C.Superior l l' := by
  refine Contract.superior_of_expect (fun _ hφ b => D.expect_le hm.le hφ.1 b) ⟨b₀, ?_⟩
  rw [expect_eq (D.wel' · b₀), expect_eq (D.wel · b₀)]
  simp only [id]
  nlinarith

theorem not_justified (hm : chanceOf C D.E < chanceOf C D.E') {b₀ : W.Being} (hb₀ : 0 < D.harm b₀)
    (hf : l ∈ C.feasible) : ¬ C.Justified l' :=
  Contract.not_justified_of_superior hf (D.superior hm hb₀)

theorem lot_superior (hE : ∀ s, ¬ D.E s) {s₀ : C.State} (hs₀ : D.E' s₀) {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C.Superior l l' := by
  have h0 : chanceOf C D.E = 0 := by
    have : D.E = fun _ => False := funext fun s => propext ⟨fun h => hE s h, False.elim⟩
    rw [this, chanceOf_false]
  exact D.superior (by rw [h0]; exact chanceOf_pos hs₀) hb₀

theorem independent_superior (hG : BadMinority C) {ind inc : W.Being} (hind : W.actor ind) (hinc : W.actor inc)
    (hE : D.E = fun s => C.bad s ind) (hE' : D.E' = fun s => C.selfish s inc) {b₀ : W.Being}
    (hb₀ : 0 < D.harm b₀) : C.Superior l l' := by
  classical
  refine D.superior ?_ hb₀
  have h1 : chanceOf C D.E = Contract.pBad C ind := by
    rw [hE]
    rfl
  have h2 : chanceOf C D.E' = ∑ s ∈ C.states.filter (C.selfish · inc), C.prob s := by
    rw [hE']
    unfold chanceOf
    congr 1
  have h3 := hG.lt_half ind hind
  have h4 := C.mostly_selfish inc hinc
  rw [h1, h2]
  linarith

end Drawing

end Drawing

section Apportionment

variable {ι : Type*}

def IsDivisor (d : ℕ → ℝ) (p : ι → ℝ) (a : ι → ℕ) : Prop :=
  ∀ i j, 1 ≤ a j → p i * d (a j - 1) ≤ p j * d (a i)

theorem divisor_popMonotone {d : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hdm : Monotone d) {p p' : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) {a a' : ι → ℕ} (ha : IsDivisor d p a) (ha' : IsDivisor d p' a')
    {i j : ι} (hgrow : p' j * p i < p' i * p j) : ¬ (a' i < a i ∧ a j < a' j) := by
  rintro ⟨hi, hj⟩
  have h1 := ha' i j (by omega)
  have h2 := ha j i (by omega)
  have m1 : d (a' i) ≤ d (a i - 1) := hdm (by omega)
  have m2 : d (a j) ≤ d (a' j - 1) := hdm (by omega)
  have k1 : p' i * d (a j) ≤ p' j * d (a i - 1) :=
    calc p' i * d (a j) ≤ p' i * d (a' j - 1) := mul_le_mul_of_nonneg_left m2 (hp' i)
      _ ≤ p' j * d (a' i) := h1
      _ ≤ p' j * d (a i - 1) := mul_le_mul_of_nonneg_left m1 (hp' j)
  have k2 : p' i * p j * d (a j) ≤ p' j * p i * d (a j) :=
    calc p' i * p j * d (a j) = p j * (p' i * d (a j)) := by ring
      _ ≤ p j * (p' j * d (a i - 1)) := mul_le_mul_of_nonneg_left k1 (hp j)
      _ = p' j * (p j * d (a i - 1)) := by ring
      _ ≤ p' j * (p i * d (a j)) := mul_le_mul_of_nonneg_left h2 (hp' j)
      _ = p' j * p i * d (a j) := by ring
  have := le_of_mul_le_mul_right k2 (hd (a j))
  linarith

theorem isDivisor_zero (d : ℕ → ℝ) (p : ι → ℝ) : IsDivisor d p (fun _ => 0) := by
  intro i j h
  simp at h

theorem divisor_step [Fintype ι] [Nonempty ι] [DecidableEq ι] {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hdm : Monotone d) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ι → ℕ} (ha : IsDivisor d p a) :
    ∃ k, IsDivisor d p (Function.update a k (a k + 1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ (fun i => p i / d (a i)) univ_nonempty
  have hmax : ∀ i, p i * d (a k) ≤ p k * d (a i) := fun i => by
    have := hk i (mem_univ i)
    rwa [div_le_div_iff₀ (hd (a i)) (hd (a k))] at this
  refine ⟨k, fun i j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self] at hj ⊢
    rw [show a j + 1 - 1 = a j by omega]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact mul_le_mul_of_nonneg_left (hdm (by omega)) (hp i)
    · rw [Function.update_of_ne hij]
      exact hmax i
  · rw [Function.update_of_ne hjk] at hj ⊢
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      exact (ha i j hj).trans (mul_le_mul_of_nonneg_left (hdm (by omega)) (hp j))
    · rw [Function.update_of_ne hik]
      exact ha i j hj

theorem sum_update_succ [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (k : ι) :
    ∑ i, Function.update a k (a k + 1) i = ∑ i, a i + 1 := by
  have e : ∀ i, Function.update a k (a k + 1) i = a i + if i = k then 1 else 0 := fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]

theorem divisor_house_monotone [Fintype ι] [Nonempty ι] [DecidableEq ι] {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hdm : Monotone d) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ι → ℕ} (ha : IsDivisor d p a) :
    ∃ a', IsDivisor d p a' ∧ ∑ i, a' i = ∑ i, a i + 1 ∧ ∀ i, a i ≤ a' i := by
  obtain ⟨k, hk⟩ := divisor_step hd hdm hp ha
  refine ⟨_, hk, sum_update_succ a k, fun i => ?_⟩
  by_cases h : i = k
  · subst h; simp
  · rw [Function.update_of_ne h]

theorem divisor_exists [Fintype ι] [Nonempty ι] [DecidableEq ι] {d : ℕ → ℝ} (hd : ∀ k, 0 < d k)
    (hdm : Monotone d) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ℕ) : ∃ a, IsDivisor d p a ∧ ∑ i, a i = h := by
  induction h with
  | zero => exact ⟨fun _ => 0, isDivisor_zero d p, by simp⟩
  | succ h ih =>
    obtain ⟨a, ha, hs⟩ := ih
    obtain ⟨a', ha', hs', -⟩ := divisor_house_monotone hd hdm hp ha
    exact ⟨a', ha', by rw [hs', hs]⟩

def Quota [Fintype ι] (p : ι → ℝ) (h : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i, |(a i : ℝ) - h * p i / ∑ j, p j| < 1

def IsHamilton [Fintype ι] (p : ι → ℝ) (h : ℕ) (a : ι → ℕ) : Prop :=
  ∑ i, a i = h ∧ Quota p h a ∧
    ∀ i j, h * p i / ∑ k, p k < a i → (a j : ℝ) ≤ h * p j / ∑ k, p k →
      h * p j / ∑ k, p k - a j ≤ h * p i / ∑ k, p k - (a i - 1)

theorem IsHamilton.quota [Fintype ι] {p : ι → ℝ} {h : ℕ} {a : ι → ℕ} (ha : IsHamilton p h a) : Quota p h a :=
  ha.2.1

def dhondt (k : ℕ) : ℝ := k + 1

noncomputable def webster (k : ℕ) : ℝ := k + 1 / 2

theorem dhondt_pos (k : ℕ) : 0 < dhondt k := by unfold dhondt; positivity

theorem dhondt_mono : Monotone dhondt := fun x y h => by
  unfold dhondt
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  linarith

theorem webster_pos (k : ℕ) : 0 < webster k := by unfold webster; positivity

theorem webster_mono : Monotone webster := fun x y h => by
  unfold webster
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  linarith

theorem cast_pred {n : ℕ} (h : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = n - 1 := by
  rw [Nat.cast_sub h, Nat.cast_one]

end Apportionment

def pD : Fin 4 → ℝ := ![7, 1, 1, 1]

theorem dhondt_breaks_quota {a : Fin 4 → ℕ} (ha : IsDivisor dhondt pD a) (hs : ∑ i, a i = 5) :
    a = ![5, 0, 0, 0] ∧ ¬ Quota pD 5 a := by
  rw [Fin.sum_univ_four] at hs
  have small : ∀ j : Fin 4, j ≠ 0 → a j = 0 := by
    intro j hj
    by_contra hne
    have h1 : 1 ≤ a j := by omega
    have h := ha 0 j h1
    have hpj : pD j = 1 := by fin_cases j <;> simp_all [pD]
    rw [hpj] at h
    simp only [pD, dhondt, Matrix.cons_val_zero, cast_pred h1] at h
    have h' : 7 * a j ≤ a 0 + 1 := by
      have : (7 : ℝ) * a j ≤ a 0 + 1 := by linarith
      exact_mod_cast this
    have : a 0 ≤ 5 := by omega
    omega
  have e1 := small 1 (by decide)
  have e2 := small 2 (by decide)
  have e3 := small 3 (by decide)
  have e0 : a 0 = 5 := by omega
  have ha5 : a = ![5, 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  refine ⟨ha5, fun hq => ?_⟩
  have h0 := hq 0
  rw [ha5] at h0
  simp only [pD, Fin.sum_univ_four] at h0
  norm_num [abs_lt] at h0

def pW : Fin 4 → ℝ := ![1, 1, 6, 1]

theorem webster_breaks_quota {a : Fin 4 → ℕ} (ha : IsDivisor webster pW a) (hs : ∑ i, a i = 6) :
    a = ![1, 1, 3, 1] ∧ ¬ Quota pW 6 a := by
  rw [Fin.sum_univ_four] at hs
  have hp : ∀ j : Fin 4, j ≠ 2 → pW j = 1 := by intro j hj; fin_cases j <;> simp_all [pW]
  have hp2 : pW 2 = 6 := by simp [pW]
  have big : ∀ j : Fin 4, j ≠ 2 → 1 ≤ a j → 12 * a j ≤ 2 * a 2 + 7 := by
    intro j hj h1
    have h := ha 2 j h1
    rw [hp j hj, hp2] at h
    simp only [webster, cast_pred h1] at h
    have : (12 : ℝ) * a j ≤ 2 * a 2 + 7 := by linarith
    exact_mod_cast this
  have small : ∀ i : Fin 4, i ≠ 2 → 1 ≤ a 2 → 2 * a 2 ≤ 12 * a i + 7 := by
    intro i hi h1
    have h := ha i 2 h1
    rw [hp i hi, hp2] at h
    simp only [webster, cast_pred h1] at h
    have : (2 : ℝ) * a 2 ≤ 12 * a i + 7 := by linarith
    exact_mod_cast this
  have b0 := big 0 (by decide)
  have b1 := big 1 (by decide)
  have b3 := big 3 (by decide)
  have s0 := small 0 (by decide)
  have s1 := small 1 (by decide)
  have s3 := small 3 (by decide)
  have e0 : a 0 = 1 := by omega
  have e1 : a 1 = 1 := by omega
  have e3 : a 3 = 1 := by omega
  have e2 : a 2 = 3 := by omega
  have ha3 : a = ![1, 1, 3, 1] := by
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  refine ⟨ha3, fun hq => ?_⟩
  have h2 := hq 2
  rw [ha3] at h2
  simp only [pW, Fin.sum_univ_four] at h2
  norm_num [abs_lt] at h2

def pH : Fin 3 → ℝ := ![6, 2, 11]

def pH' : Fin 3 → ℝ := ![7, 2, 18]

theorem pH_sum : ∑ k, pH k = 19 := by
  simp only [pH, Fin.sum_univ_three]
  norm_num

theorem pH'_sum : ∑ k, pH' k = 27 := by
  simp only [pH', Fin.sum_univ_three]
  norm_num

theorem hamilton_pH {a : Fin 3 → ℕ} (ha : IsHamilton pH 5 a) : a = ![2, 0, 3] := by
  obtain ⟨hs, hq, hr⟩ := ha
  rw [Fin.sum_univ_three] at hs
  have q0 := abs_lt.1 (hq 0)
  have q1 := abs_lt.1 (hq 1)
  have q2 := abs_lt.1 (hq 2)
  rw [pH_sum] at q0 q1 q2 hr
  simp only [pH] at q0 q1 q2
  norm_num at q0 q1 q2
  have l0 : 0 < a 0 := by
    have : (0 : ℝ) < a 0 := by linarith
    exact_mod_cast this
  have u0 : a 0 < 3 := by
    have : (a 0 : ℝ) < 3 := by linarith
    exact_mod_cast this
  have u1 : a 1 < 2 := by
    have : (a 1 : ℝ) < 2 := by linarith
    exact_mod_cast this
  have l2 : 1 < a 2 := by
    have : (1 : ℝ) < a 2 := by linarith
    exact_mod_cast this
  have u2 : a 2 < 4 := by
    have : (a 2 : ℝ) < 4 := by linarith
    exact_mod_cast this
  have e1 : a 1 = 0 := by
    by_contra h1
    have e1 : a 1 = 1 := by omega
    rcases (by omega : a 0 = 1 ∨ a 0 = 2) with e0 | e0
    · have h := hr 1 0 (by rw [e1]; norm_num [pH]) (by rw [e0]; norm_num [pH])
      rw [e0, e1] at h
      norm_num [pH] at h
    · have e2 : a 2 = 2 := by omega
      have h := hr 1 2 (by rw [e1]; norm_num [pH]) (by rw [e2]; norm_num [pH])
      rw [e1, e2] at h
      norm_num [pH] at h
  have e0 : a 0 = 2 := by omega
  have e2 : a 2 = 3 := by omega
  funext i
  fin_cases i <;> simp [e0, e1, e2]

theorem hamilton_pH' {a : Fin 3 → ℕ} (ha : IsHamilton pH' 5 a) : a = ![1, 1, 3] := by
  obtain ⟨hs, hq, hr⟩ := ha
  rw [Fin.sum_univ_three] at hs
  have q0 := abs_lt.1 (hq 0)
  have q1 := abs_lt.1 (hq 1)
  have q2 := abs_lt.1 (hq 2)
  rw [pH'_sum] at q0 q1 q2 hr
  simp only [pH'] at q0 q1 q2
  norm_num at q0 q1 q2
  have l0 : 0 < a 0 := by
    have : (0 : ℝ) < a 0 := by linarith
    exact_mod_cast this
  have u0 : a 0 < 3 := by
    have : (a 0 : ℝ) < 3 := by linarith
    exact_mod_cast this
  have u1 : a 1 < 2 := by
    have : (a 1 : ℝ) < 2 := by linarith
    exact_mod_cast this
  have l2 : 2 < a 2 := by
    have : (2 : ℝ) < a 2 := by linarith
    exact_mod_cast this
  have u2 : a 2 < 5 := by
    have : (a 2 : ℝ) < 5 := by linarith
    exact_mod_cast this
  have e1 : a 1 = 1 := by
    by_contra h1
    have e1 : a 1 = 0 := by omega
    rcases (by omega : a 0 = 2 ∨ a 0 = 1) with e0 | e0
    · have h := hr 0 1 (by rw [e0]; norm_num [pH']) (by rw [e1]; norm_num [pH'])
      rw [e0, e1] at h
      norm_num [pH'] at h
    · have e2 : a 2 = 4 := by omega
      have h := hr 2 1 (by rw [e2]; norm_num [pH']) (by rw [e1]; norm_num [pH'])
      rw [e1, e2] at h
      norm_num [pH'] at h
  have e0 : a 0 = 1 := by omega
  have e2 : a 2 = 3 := by omega
  funext i
  fin_cases i <;> simp [e0, e1, e2]

theorem hamilton_paradox {a a' : Fin 3 → ℕ} (ha : IsHamilton pH 5 a) (ha' : IsHamilton pH' 5 a') :
    pH' 1 * pH 0 < pH' 0 * pH 1 ∧ a' 0 < a 0 ∧ a 1 < a' 1 := by
  rw [hamilton_pH ha, hamilton_pH' ha']
  refine ⟨by norm_num [pH, pH'], by decide, by decide⟩

theorem quota_or_monotone :
    (∀ a a' : Fin 3 → ℕ, IsHamilton pH 5 a → IsHamilton pH' 5 a' → a' 0 < a 0 ∧ a 1 < a' 1) ∧
    (∀ a : Fin 4 → ℕ, IsDivisor webster pW a → ∑ i, a i = 6 → ¬ Quota pW 6 a) :=
  ⟨fun _ _ ha ha' => (hamilton_paradox ha ha').2, fun _ ha hs => (webster_breaks_quota ha hs).2⟩

noncomputable def psi (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4 ^ m

theorem decisive_eq {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hn : Fintype.card V = 2 * m + 1) (i : V) :
    2 * (Majority.winChance i (m + 1) - 1 / 2) = psi m := by
  rw [Majority.winChance_eq, hn]
  have hg : Majority.gain (2 * m + 1 - 1) (m + 1) = Nat.centralBinom m := by
    simp [Majority.gain, Nat.centralBinom_eq_two_mul_choose]
  rw [hg, psi, pow_succ, pow_mul]
  norm_num
  ring

theorem psi_zero : psi 0 = 1 := by simp [psi]

theorem psi_pos (m : ℕ) : 0 < psi m := by
  unfold psi
  have := Nat.centralBinom_pos m
  positivity

theorem psi_succ (m : ℕ) : psi (m + 1) = psi m * (2 * m + 1) / (2 * m + 2) := by
  have h : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hcb : (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) := by
    rw [eq_div_iff hm.ne']
    linarith
  unfold psi
  rw [hcb, pow_succ]
  field_simp
  ring

theorem psi_strictAnti : StrictAnti psi := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  rw [psi_succ]
  have h := psi_pos m
  have hd : (0 : ℝ) < 2 * m + 2 := by positivity
  rw [div_lt_iff₀ hd]
  nlinarith

theorem psi_sq_le (m : ℕ) : psi m ^ 2 * (3 * m + 1) ≤ 1 := by
  induction m with
  | zero => simp [psi_zero]
  | succ m ih =>
    rw [psi_succ]
    have hd : (0 : ℝ) < 2 * m + 2 := by positivity
    have hX : 0 ≤ psi m ^ 2 := sq_nonneg _
    have hm : (0 : ℝ) ≤ m := by positivity
    have key : (2 * (m : ℝ) + 1) ^ 2 * (3 * m + 4) ≤ (3 * m + 1) * (2 * m + 2) ^ 2 := by nlinarith
    have e : (psi m * (2 * m + 1) / (2 * m + 2)) ^ 2 * (3 * ((m + 1 : ℕ) : ℝ) + 1) =
        psi m ^ 2 * ((2 * m + 1) ^ 2 * (3 * m + 4)) / (2 * m + 2) ^ 2 := by
      push_cast
      field_simp
      ring
    rw [e, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key hX, mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (m : ℝ) + 2))]

theorem psi_sq_ge {m : ℕ} (hm : 1 ≤ m) : 1 ≤ psi m ^ 2 * (4 * m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, psi_succ, psi_zero]
    norm_num
  | succ m hm ih =>
    rw [psi_succ]
    have hd : (0 : ℝ) < 2 * m + 2 := by positivity
    have hX : 0 ≤ psi m ^ 2 := sq_nonneg _
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have e : (psi m * (2 * m + 1) / (2 * m + 2)) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ)) =
        psi m ^ 2 * (4 * m) * ((2 * m + 1) ^ 2 / (4 * m * (m + 1))) := by
      push_cast
      field_simp
      ring
    rw [e]
    have hr : 1 ≤ (2 * (m : ℝ) + 1) ^ 2 / (4 * m * (m + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ psi m ^ 2 * (4 * m) * ((2 * m + 1) ^ 2 / (4 * m * (m + 1))) :=
        mul_le_mul ih hr zero_le_one (by positivity)

theorem size_psi_strictMono : StrictMono fun m : ℕ => (2 * (m : ℝ) + 1) * psi m := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  show (2 * (m : ℝ) + 1) * psi m < (2 * ((m + 1 : ℕ) : ℝ) + 1) * psi (m + 1)
  rw [psi_succ]
  have h := psi_pos m
  have hd : (0 : ℝ) < 2 * m + 2 := by positivity
  push_cast
  rw [show (2 * ((m : ℝ) + 1) + 1) * (psi m * (2 * m + 1) / (2 * m + 2)) =
    (2 * m + 3) * (2 * m + 1) * psi m / (2 * m + 2) by ring, lt_div_iff₀ hd]
  nlinarith

theorem sqrt_mul_psi {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt m * psi m = Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2 := by
  have hf : ((2 * m).factorial : ℝ) = Nat.centralBinom m * (m.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    ring
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hs4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt m := by
    rw [show (2 * ((2 * m : ℕ) : ℝ)) = 2 ^ 2 * m by push_cast; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hsm : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have hsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm0
  have hpow : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) = 4 ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    have h4 : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    push_cast
    rw [h4, show (2 * (m : ℝ)) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring]
    ring
  unfold psi Stirling.stirlingSeq
  rw [hf, hs4, hpow]
  set y := ((m : ℝ) / Real.exp 1) ^ m with hy
  have hy0 : 0 < y := by positivity
  rw [div_pow, mul_pow, hs2]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hmt : (m : ℝ) = Real.sqrt m ^ 2 := hsm.symm
  generalize Real.sqrt (m : ℝ) = t at hmt hsq ⊢
  rw [hmt]
  field_simp

theorem psi_sqrt_tendsto :
    Filter.Tendsto (fun m : ℕ => Real.sqrt m * psi m) Filter.atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have h2 : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have hA : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2
  have hB : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq m ^ 2) Filter.atTop
      (nhds (Real.sqrt Real.pi ^ 2)) := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hpi : Real.sqrt Real.pi ^ 2 ≠ 0 := by positivity
  have hQ := hA.div hB hpi
  have e : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi := by
    have : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  rw [e] at hQ
  refine hQ.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  exact (sqrt_mul_psi hm).symm

structure Council (K : Type*) where

  m : K → ℕ

  beta : K → ℝ
  beta_pos : ∀ k, 0 < beta k

namespace Council

variable {K : Type*} (Q : Council K)

noncomputable def power (k : K) : ℝ := psi (Q.m k) * Q.beta k

theorem power_pos (k : K) : 0 < Q.power k := mul_pos (psi_pos _) (Q.beta_pos k)

theorem equal_power_iff [Nonempty K] :
    (∀ k k', Q.power k = Q.power k') ↔ ∃ c, 0 < c ∧ ∀ k, Q.beta k = c / psi (Q.m k) := by
  constructor
  · intro h
    obtain ⟨k₀⟩ := ‹Nonempty K›
    refine ⟨Q.power k₀, Q.power_pos k₀, fun k => ?_⟩
    rw [← h k k₀, power, eq_div_iff (psi_pos _).ne']
    ring
  · rintro ⟨c, -, hc⟩ k k'
    simp only [power, hc]
    rw [mul_div_cancel₀ _ (psi_pos _).ne', mul_div_cancel₀ _ (psi_pos _).ne']

theorem penrose_sq_bounds {c : ℝ} (hc : ∀ k, Q.beta k = c / psi (Q.m k)) (k : K) :
    c ^ 2 * (3 * Q.m k + 1) ≤ Q.beta k ^ 2 ∧ (1 ≤ Q.m k → Q.beta k ^ 2 ≤ c ^ 2 * (4 * Q.m k)) := by
  have hp := psi_pos (Q.m k)
  have e : Q.beta k ^ 2 = c ^ 2 / psi (Q.m k) ^ 2 := by rw [hc, div_pow]
  rw [e]
  refine ⟨?_, fun hm => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [psi_sq_le (Q.m k), sq_nonneg c]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [psi_sq_ge hm, sq_nonneg c]

theorem equal_votes_favour_small {b : ℝ} (hb : ∀ k, Q.beta k = b) {k k' : K} (h : Q.m k < Q.m k') :
    Q.power k' < Q.power k := by
  simp only [power, hb]
  exact mul_lt_mul_of_pos_right (psi_strictAnti h) (by rw [← hb k]; exact Q.beta_pos k)

theorem proportional_favours_large {c : ℝ} (hc : 0 < c) (hb : ∀ k, Q.beta k = c * (2 * Q.m k + 1)) {k k' : K}
    (h : Q.m k < Q.m k') : Q.power k < Q.power k' := by
  simp only [power, hb]
  have := size_psi_strictMono h
  simp only at this
  nlinarith

end Council

theorem psi_four : psi 4 = 35 / 128 := by
  have h1 := psi_succ 0
  have h2 := psi_succ 1
  have h3 := psi_succ 2
  have h4 := psi_succ 3
  rw [psi_zero] at h1
  norm_num at h1 h2 h3 h4
  rw [h4, h3, h2, h1]
  norm_num

noncomputable def council19 (c : ℝ) (hc : 0 < c) : Council (Fin 2) where
  m := ![0, 4]
  beta k := c / psi (![0, 4] k)
  beta_pos _ := div_pos hc (psi_pos _)

theorem penrose_example {c : ℝ} (hc : 0 < c) :
    (council19 c hc).power 0 = (council19 c hc).power 1 ∧
      (council19 c hc).beta 1 / (council19 c hc).beta 0 = 128 / 35 := by
  have h0 := (psi_pos 0).ne'
  have h4 := (psi_pos 4).ne'
  refine ⟨?_, ?_⟩
  · simp only [Council.power, council19, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h4]
  · simp only [council19, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [psi_four, psi_zero]
    field_simp

noncomputable def nB : Fin 3 → ℝ := ![9, 4, 4]

noncomputable def sB : Fin 3 → ℝ := ![3, 2, 2]

theorem bloc_flips : assembly sB {1, 2} = true ∧ assembly nB {1, 2} = false := by
  have e1 : ({1, 2}ᶜ ∩ univ : Finset (Fin 3)) = {0} := by decide
  have e2 : ({1, 2} ∩ univ : Finset (Fin 3)) = {1, 2} := by decide
  simp only [assembly, majorityOn, sB, nB, e1, e2]
  norm_num [Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]

theorem bloc_sqrt_worse {μ : Finset (Fin 3) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (hS : 0 < μ {1, 2}) {φ : ℝ → ℝ}
    (h01 : φ 0 < φ 1) :
    Majority.veilValue nB μ φ (assembly sB) < Majority.veilValue nB μ φ (assembly nB) := by
  have hg : Majority.IsMajority nB (assembly nB) := assembly_isMajority one_pos fun p => (one_mul _).symm
  have e : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  refine veilValue_lt hg hμ h01 hS ?_ ?_
  · rw [e]
    norm_num [nB, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
  · rw [bloc_flips.1, bloc_flips.2]
    decide

section CommonValue

variable {W : World} {C : Contract W}

theorem referendum_superior {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ} (hR : E.Gives lR g w)
    (hA : E'.Gives lA g w) {q c β : ℝ} {m : ℕ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c) (hcq : c ≤ q)
    (hβ : 0 < β) (hE : E.p = 1 - Majority.jury q m) (hE' : E'.p = 1 - (1 - β) * c) (hwg : w < g) :
    C.Superior lR lA := by
  refine superior_of_error_lt E E' hR hA ?_ hwg le_rfl le_rfl
  have hj := Majority.jury_ge hq hq1 m
  rw [hE, hE']
  nlinarith

theorem referendum_on_own_stake {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ}
    (hR : E.Gives lR g w) (hA : E'.Gives lA g w) {q c β : ℝ} {m : ℕ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ 1) (hβ : 1 / 2 < β) (hE : E.p = 1 - Majority.jury q m)
    (hE' : E'.p = 1 - (1 - β) * c) (hwg : w < g) : C.Superior lR lA := by
  refine superior_of_error_lt E E' hR hA ?_ hwg le_rfl le_rfl
  have hj := Majority.jury_ge hq hq1 m
  have hlt : (1 - β) * c < 1 / 2 := by
    by_cases h : 0 ≤ 1 - β
    · have := mul_le_mul_of_nonneg_left hc h
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 h)) hc0
      linarith
  rw [hE, hE']
  linarith

theorem representation_superior {lR lA : C.Law} (E E' : Concentration.Exposure C) {g w : ℝ} (hR : E.Gives lR g w)
    (hA : E'.Gives lA g w) {q r : ℝ} {m : ℕ} (hq0 : 0 < q) (hq : q < 1 / 2) (hr : 1 / 2 < r)
    (hE : E.p = 1 - Majority.jury q m) (hE' : E'.p = 1 - r) (hwg : w < g) : C.Superior lA lR := by
  refine superior_of_error_lt E' E hA hR ?_ hwg le_rfl le_rfl
  have hj : Majority.jury q m ≤ q := by
    have := (Majority.jury_strictAnti hq0 hq).antitone (Nat.zero_le m)
    rwa [Majority.jury_zero] at this
  rw [hE, hE']
  linarith

theorem referendum_cost_iff {pR pA g w κ : ℝ} :
    Concentration.lv id pA g w < Concentration.lv id pR (g - κ) (w - κ) ↔ κ < (pA - pR) * (g - w) := by
  simp only [Concentration.lv, id]
  constructor <;> intro h <;> nlinarith

theorem referendum_bound {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hRl : l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible) (hpb : C.ParetoBetter l' l) :
    l ∉ C.Decision I t bySurrender irreversible task j E :=
  Contract.not_mem_decision_of_better hl' hRl hpb

end CommonValue

noncomputable def accForced (p q : ℝ) (m : ℕ) : ℝ :=
  q ^ 2 * Majority.tail p (2 * m + 1) m + 2 * q * (1 - q) * Majority.tail p (2 * m + 1) (m + 1) +
    (1 - q) ^ 2 * Majority.tail p (2 * m + 1) (m + 2)

theorem forced_sub (p q : ℝ) (m : ℕ) :
    accForced p q m - Majority.jury p m =
      ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m * (q ^ 2 * (1 - p) - (1 - q) ^ 2 * p) := by
  have hA := Majority.tail_sub_succ p (2 * m + 1) m
  have hB := Majority.tail_sub_succ p (2 * m + 1) (m + 1)
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
  unfold accForced Majority.jury
  unfold Majority.point at hA hB
  rw [show 2 * m + 1 - m = m + 1 by omega] at hA
  rw [show 2 * m + 1 - (m + 1) = m by omega, hsym] at hB
  rw [show Majority.tail p (2 * m + 1) m = Majority.tail p (2 * m + 1) (m + 1) +
      ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ (m + 1) by linarith,
    show Majority.tail p (2 * m + 1) (m + 2) = Majority.tail p (2 * m + 1) (m + 1) -
      ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ m by linarith]
  ring

theorem forced_raises_iff {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Majority.jury p m < accForced p q m ↔ (1 - q) ^ 2 * p < q ^ 2 * (1 - p) := by
  have hpos : 0 < ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega)
    have h1 : (0 : ℝ) < 1 - p := by linarith
    positivity
  have h := forced_sub p q m
  constructor
  · intro hlt
    by_contra hc
    have : ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m * (q ^ 2 * (1 - p) - (1 - q) ^ 2 * p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [not_lt.1 hc])
    linarith
  · intro hlt
    have := mul_pos hpos (sub_pos.2 hlt)
    linarith

theorem forced_uninformed_lowers {p q : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hq : q ≤ 1 / 2)
    (m : ℕ) : accForced p q m < Majority.jury p m := by
  have hpos : 0 < ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ m := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega)
    have h1 : (0 : ℝ) < 1 - p := by linarith
    have h2 : (0 : ℝ) < p := by linarith
    positivity
  have hneg : q ^ 2 * (1 - p) - (1 - q) ^ 2 * p < 0 := by
    have h1 : q ^ 2 ≤ (1 - q) ^ 2 := by nlinarith
    have h2 : 0 < (1 - q) ^ 2 := by nlinarith
    nlinarith
  have h := forced_sub p q m
  have := mul_neg_of_pos_of_neg hpos hneg
  linarith

theorem forced_slightly_informed_lowers (m : ℕ) : accForced (9 / 10) (3 / 5) m < Majority.jury (9 / 10) m := by
  have hpos : 0 < ((2 * m + 1).choose m : ℝ) * (9 / 10) ^ m * (1 - 9 / 10) ^ m := by
    have := Nat.choose_pos (show m ≤ 2 * m + 1 by omega)
    positivity
  have h := forced_sub (9 / 10) (3 / 5) m
  have := mul_neg_of_pos_of_neg hpos (show (3 / 5 : ℝ) ^ 2 * (1 - 9 / 10) - (1 - 3 / 5) ^ 2 * (9 / 10) < 0 by
    norm_num)
  linarith

section Compulsory

variable {W : World} {C : Contract W}

theorem voluntary_superior {lV lF : C.Law} (E E' : Concentration.Exposure C) {g w g' w' : ℝ}
    (hV : E.Gives lV g w) (hF : E'.Gives lF g' w') {p q : ℝ} {m : ℕ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hq : q ≤ 1 / 2) (hE : E.p = 1 - Majority.jury p m) (hE' : E'.p = 1 - accForced p q m) (hwg : w < g)
    (hg : g' ≤ g) (hw : w' ≤ w) : C.Superior lV lF := by
  refine superior_of_error_lt E E' hV hF ?_ hwg hg hw
  rw [hE, hE']
  linarith [forced_uninformed_lowers hp hp1 hq m]

theorem compulsory_not_justified {lV lF : C.Law} (E E' : Concentration.Exposure C) {g w g' w' : ℝ}
    (hV : E.Gives lV g w) (hF : E'.Gives lF g' w') {p q : ℝ} {m : ℕ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hq : q ≤ 1 / 2) (hE : E.p = 1 - Majority.jury p m) (hE' : E'.p = 1 - accForced p q m)
    (hwg : w < g) (hg : g' ≤ g) (hw : w' ≤ w) (hf : lV ∈ C.feasible) : ¬ C.Justified lF :=
  Contract.not_justified_of_superior hf (voluntary_superior E E' hV hF hp hp1 hq hE hE' hwg hg hw)

end Compulsory

noncomputable def tullockPay (V x S : ℝ) : ℝ := V * x / (x + S) - x

noncomputable def tullockSpend (n : ℕ) (V : ℝ) : ℝ := (n - 1) * V / n ^ 2

theorem tullock_payoff {n : ℕ} (hn : 2 ≤ n) {V : ℝ} (hV : 0 < V) :
    tullockPay V (tullockSpend n V) ((n - 1) * tullockSpend n V) = V / n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  unfold tullockPay tullockSpend
  have hd : (n - 1) * V / n ^ 2 + (n - 1) * ((n - 1) * V / n ^ 2) = (n - 1) * V / n := by
    field_simp
    ring
  rw [hd]
  field_simp
  ring

theorem tullock_best {n : ℕ} (hn : 2 ≤ n) {V : ℝ} (hV : 0 < V) {x : ℝ} (hx : 0 ≤ x) :
    tullockPay V x ((n - 1) * tullockSpend n V) ≤ tullockPay V (tullockSpend n V) ((n - 1) * tullockSpend n V) := by
  rw [tullock_payoff hn hV]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  unfold tullockPay tullockSpend
  have hS : 0 < (n - 1) * ((n - 1) * V / n ^ 2) := by positivity
  have ht : 0 < x + (n - 1) * ((n - 1) * V / n ^ 2) := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  have e : (V / n ^ 2 + x) * (x + (n - 1) * ((n - 1) * V / n ^ 2)) - V * x = (x - (n - 1) * V / n ^ 2) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (x - (n - 1) * V / n ^ 2)]

theorem tullock_total {n : ℕ} (hn : 1 ≤ n) (V : ℝ) : n * tullockSpend n V = (n - 1) * V / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tullockSpend
  field_simp

theorem tullock_total_strictMono {V : ℝ} (hV : 0 < V) {n n' : ℕ} (hn : 1 ≤ n) (h : n < n') :
    n * tullockSpend n V < n' * tullockSpend n' V := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) < n' := by exact_mod_cast h
  rw [tullock_total hn, tullock_total (hn.trans h.le), div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tullock_tendsto (V : ℝ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * tullockSpend n V) Filter.atTop (nhds V) := by
  have h : Filter.Tendsto (fun n : ℕ => V - V / (n : ℝ)) Filter.atTop (nhds (V - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat V)
  rw [sub_zero] at h
  refine h.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  show V - V / n = n * tullockSpend n V
  rw [tullock_total hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

section Contest

variable {W : World} {C : Contract W}

structure Contest (C : Contract W) (lD lR : C.Law) where

  seekers : Finset W.Being

  spend : ℝ
  spend_pos : 0 < spend
  nonempty : seekers.Nonempty
  wel_in : ∀ s b, b ∈ seekers → C.welfare lD s b = C.welfare lR s b - spend
  wel_out : ∀ s b, b ∉ seekers → C.welfare lD s b = C.welfare lR s b

namespace Contest

variable {lD lR : C.Law}

theorem rule_superior (K : Contest C lD lR) [Nonempty C.State] : C.Superior lR lD := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ K.seekers
    · rw [K.wel_in s b hb]; linarith [K.spend_pos]
    · rw [K.wel_out s b hb]
  · obtain ⟨b, hb⟩ := K.nonempty
    exact ⟨Classical.arbitrary _, b, by rw [K.wel_in _ b hb]; linarith [K.spend_pos]⟩

theorem discretion_not_justified (K : Contest C lD lR) [Nonempty C.State] (hR : lR ∈ C.feasible) :
    ¬ C.Justified lD :=
  Contract.not_justified_of_superior hR K.rule_superior

end Contest

end Contest

theorem public_funding_every_chooser {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds)
    (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ) (hκ : κ ≤ p * (D - Ds)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    Concentration.lv φ p G (G - D) ≤ Concentration.lv φ p (G - κ) (G - κ - Ds) :=
  Concentration.split_every_chooser hp0 hp1 hDs hDsD hκ0 hκ hφ

theorem private_funding_not_justified {W : World} {C : Contract W} (E : Concentration.Exposure C)
    {lPriv lPub : C.Law} {G D Ds κ : ℝ} (hPriv : E.Gives lPriv G (G - D)) (hPub : E.Gives lPub (G - κ) (G - κ - Ds))
    (hf : lPub ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ) (hκ : κ < E.p * (D - Ds)) :
    ¬ C.Justified lPriv :=
  E.split_rejects_concentrated hPriv hPub hf hDs hDsD hκ0 hκ

section Contributions

variable {W : World} {C : Contract W}

structure Bought (C : Contract W) (l : C.Law) (π : ℝ → ℝ) where

  given : C.State → W.Being ⊕ W.Entity → ℝ
  bought : ∀ s h, C.power l s .political h ≤ π (given s h)

theorem contribution_cap {l : C.Law} {π : ℝ → ℝ} (B : Bought C l π) (hπ : Monotone π) {c κ : ℝ}
    (hcap : ∀ s h, B.given s h ≤ c) (hc : π c ≤ κ) : ∀ s h, C.power l s .political h ≤ κ :=
  fun s h => (B.bought s h).trans ((hπ (hcap s h)).trans hc)

theorem least_restrictive_cap {π : ℝ → ℝ} (hπ : StrictMono π) {cStar κ : ℝ} (hc : π cStar = κ) (c : ℝ) :
    π c ≤ κ ↔ c ≤ cStar := by
  rw [← hc]
  exact hπ.le_iff_le

theorem contribution_cap_ctrl {K : Type*} [DecidableEq K] {l : C.Law} {π : ℝ → ℝ} (hπ : Monotone π)
    (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (given : C.State → K → ℝ)
    (bought : ∀ s k, Contract.ctrlPower C ctrl H l s .political k ≤ π (given s k)) {c κ : ℝ}
    (hcap : ∀ s k, given s k ≤ c) (hc : π c ≤ κ) : ∀ s, ∀ h ∈ H, C.power l s .political h ≤ κ :=
  fun s => Contract.cap_of_ctrlCap fun k => (bought s k).trans ((hπ (hcap s k)).trans hc)

theorem disclosure_before_cap {lCap lDisc : C.Law} {b : W.Being} {x : W.Liberty} (hD : C.Justified lDisc)
    (hkeeps : ∀ c u, C.free lCap c u → C.free lDisc c u) (hfree : C.free lDisc b x) (hcur : ¬ C.free lCap b x) :
    ¬ C.FreestJustified lCap :=
  Contract.not_freestJustified_of_freer hD hkeeps hfree hcur

theorem informed_ge {σ α : Type*} (S : Finset σ) (π : σ → ℝ) (hπ : ∀ s ∈ S, 0 ≤ π s) (u : α → σ → ℝ)
    (best : σ → α) (hbest : ∀ s a, u a s ≤ u (best s) s) (a₀ : α) :
    ∑ s ∈ S, π s * u a₀ s ≤ ∑ s ∈ S, π s * u (best s) s :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hbest s a₀) (hπ s hs)

end Contributions

section Threshold

variable {W : World} {C : Contract W}

open Classical in

structure Threshold (C : Contract W) (lT lN : C.Law) where

  Frag : C.State → Prop

  f : W.Being → ℝ

  r : W.Being → ℝ
  f_nonneg : ∀ b, 0 ≤ f b
  r_nonneg : ∀ b, 0 ≤ r b
  wel : ∀ s b, C.welfare lT s b = C.welfare lN s b + (if Frag s then f b else 0) - r b

namespace Threshold

variable {lT lN : C.Law} (Th : Threshold C lT lN)

open Classical in

theorem expect_id_sub (b : W.Being) :
    C.expect id lT b - C.expect id lN b = chanceOf C Th.Frag * Th.f b - Contract.mass C * Th.r b := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib]
  have e : ∀ s, C.prob s * id (C.welfare lT s b) - C.prob s * id (C.welfare lN s b) =
      C.prob s * (if Th.Frag s then Th.f b else 0) - C.prob s * Th.r b := fun s => by
    simp only [id, Th.wel]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := Contract.sum_ite_prop (C := C) Th.Frag (Th.f b) 0
  rw [h]
  unfold Contract.chanceOf Contract.mass
  ring

theorem not_justified_of_no_fragmentation (hf : ∀ b, Th.f b = 0) {b₀ : W.Being} (hr : 0 < Th.r b₀)
    (hN : lN ∈ C.feasible) [Nonempty C.State] : ¬ C.Justified lT := by
  refine Contract.not_justified_of_better hN (fun s b => ?_) ⟨Classical.arbitrary _, b₀, ?_⟩
  · rw [Th.wel, hf]
    split_ifs <;> linarith [Th.r_nonneg b]
  · rw [Th.wel, hf]
    split_ifs <;> linarith

end Threshold

end Threshold

namespace Models

open Worlds Worlds.Free

def drσ (l s b : Fin 3) : ℝ := if b = 2 ∧ (l = 0 ∨ (l = 1 ∧ s = 1)) then 1 else 0

theorem drσ_nonneg (l s b : Fin 3) : 0 ≤ drσ l s b := by
  unfold drσ
  split_ifs <;> norm_num

noncomputable abbrev drC : Contract (humans 3) :=
  mk (by norm_num) (Fin 3) Unit drσ drσ_nonneg (fun _ _ _ => ())

def drHarm (b : Fin 3) : ℝ := if b = 2 then 1 else 0

noncomputable def drawingIndInc : Drawing drC 1 0 where
  E s := drC.bad s 1
  E' s := drC.selfish s 0
  base _ := 0
  harm := drHarm
  harm_nonneg b := by unfold drHarm; split_ifs <;> norm_num
  wel s b := by
    rw [show drC.welfare 1 s b = -drσ 1 s b from rfl]
    split_ifs with h
    · have h' : (1 : Fin 3) = s := h
      subst h'
      fin_cases b <;> simp [drσ, drHarm]
    · have h' : ¬ (1 : Fin 3) = s := h
      fin_cases s <;> fin_cases b <;> simp_all [drσ]
  wel' s b := by
    rw [show drC.welfare 0 s b = -drσ 0 s b from rfl]
    split_ifs with h
    · fin_cases b <;> simp [drσ, drHarm]
    · exact absurd trivial h

noncomputable def drawingLotInd : Drawing drC 2 1 where
  E _ := False
  E' s := drC.bad s 1
  base _ := 0
  harm := drHarm
  harm_nonneg b := by unfold drHarm; split_ifs <;> norm_num
  wel s b := by
    rw [show drC.welfare 2 s b = -drσ 2 s b from rfl]
    split_ifs with h
    · exact h.elim
    · fin_cases b <;> simp [drσ]
  wel' s b := by
    rw [show drC.welfare 1 s b = -drσ 1 s b from rfl]
    split_ifs with h
    · have h' : (1 : Fin 3) = s := h
      subst h'
      fin_cases b <;> simp [drσ, drHarm]
    · have h' : ¬ (1 : Fin 3) = s := h
      fin_cases s <;> fin_cases b <;> simp_all [drσ]

theorem drawing_model : drC.Superior 1 0 ∧ drC.Superior 2 1 ∧ drC.Justified 2 := by
  have hG : BadMinority drC := mk_badMinority (by norm_num) le_rfl
  have hb : (0 : ℝ) < drHarm 2 := by simp [drHarm]
  refine ⟨drawingIndInc.independent_superior hG (ind := 1) (inc := 0) trivial trivial rfl rfl (b₀ := 2) hb,
    drawingLotInd.lot_superior (fun _ h => h) (s₀ := 1) (show drC.bad 1 1 from rfl) (b₀ := 2) hb,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩⟩
  change -drσ l' s b ≤ -drσ 2 s b
  have := drσ_nonneg l' s b
  simp [drσ] at this ⊢
  linarith

noncomputable def adσ (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 2 ∧ s = 0 then 1 else 0) else (if b = 2 then 1 / 2 else 0)

theorem adσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ adσ l s b := by
  unfold adσ
  split_ifs <;> norm_num

noncomputable abbrev adC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit adσ adσ_nonneg (fun _ _ _ => ())

theorem adapt_open : adC.Justified true ∧ adC.Justified false := by
  constructor
  · refine Checks.justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
    cases l'
    · rw [value_mk, value_mk]
      simp [adσ, Fin.sum_univ_three, Finset.filter_eq']
      norm_num
    · exact absurd rfl hne
  · refine Checks.justified_of_best_for (Set.mem_univ _) (chooser_min (-1 / 2)) fun l' _ hne =>
      Filter.Eventually.of_forall fun T => ?_
    cases l'
    · exact absurd rfl hne
    · rw [value_mk, value_mk]
      simp [adσ, Fin.sum_univ_three]
      norm_num

def cvσ (l : Bool) (s _b : Fin 3) : ℝ := if l then (if s = 0 then 1 else 0) else (if s = 0 ∨ s = 1 then 1 else 0)

theorem cvσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ cvσ l s b := by
  unfold cvσ
  split_ifs <;> norm_num

noncomputable abbrev cvC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit cvσ cvσ_nonneg (fun _ _ _ => ())

noncomputable def cvExpR : Concentration.Exposure cvC where
  exposed s _ := s = 0
  p := 1 / 3
  uniform _ := by
    rw [Finset.sum_filter, show cvC.states = Finset.univ from rfl, show cvC.prob = fun _ => (1 : ℝ) from rfl,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
    decide
  inhabited := ⟨0⟩

noncomputable def cvExpA : Concentration.Exposure cvC where
  exposed s _ := s = 0 ∨ s = 1
  p := 2 / 3
  uniform _ := by
    rw [Finset.sum_filter, show cvC.states = Finset.univ from rfl, show cvC.prob = fun _ => (1 : ℝ) from rfl,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
    decide
  inhabited := ⟨0⟩

theorem cv_model : cvC.Superior true false ∧ ¬ cvC.Justified false := by
  have hR : cvExpR.Gives true 0 (-1) := fun s b => by
    rw [show cvC.welfare true s b = -cvσ true s b from rfl]
    fin_cases s <;> simp [cvσ, cvExpR]
  have hA : cvExpA.Gives false 0 (-1) := fun s b => by
    rw [show cvC.welfare false s b = -cvσ false s b from rfl]
    fin_cases s <;> simp [cvσ, cvExpA]
  have hs : cvC.Superior true false :=
    superior_of_error_lt cvExpR cvExpA hR hA (by norm_num [cvExpR, cvExpA]) (by norm_num) le_rfl le_rfl
  exact ⟨hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

noncomputable def tlσ (l : Bool) (s b : Fin 3) : ℝ := (if b = s then 0 else 1) + if l then tullockSpend 3 1 else 0

theorem tlσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ tlσ l s b := by
  unfold tlσ tullockSpend
  split_ifs <;> norm_num

noncomputable abbrev tlC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit tlσ tlσ_nonneg (fun _ _ _ => ())

noncomputable def contest : Contest tlC true false where
  seekers := univ
  spend := tullockSpend 3 1
  spend_pos := by unfold tullockSpend; norm_num
  nonempty := univ_nonempty
  wel_in s b _ := by
    change -tlσ true s b = -tlσ false s b - tullockSpend 3 1
    simp only [tlσ]
    simp
    ring
  wel_out _ b hb := absurd (mem_univ b) hb

theorem tullock_model : tlC.Superior false true ∧ ¬ tlC.Justified true ∧ 3 * tullockSpend 3 1 = 2 / 3 := by
  have : Nonempty tlC.State := ⟨(0 : Fin 3)⟩
  refine ⟨contest.rule_superior, contest.discretion_not_justified (Set.mem_univ _), ?_⟩
  unfold tullockSpend
  norm_num

noncomputable def thσ (l : Bool) (s b : Fin 4) : ℝ :=
  if l then (if b = 3 then 3 / 2 else 0) else (if s.val < 2 then 1 else 0)

theorem thσ_nonneg (l : Bool) (s b : Fin 4) : 0 ≤ thσ l s b := by
  unfold thσ
  split_ifs <;> norm_num

noncomputable abbrev thC : Contract (humans 4) :=
  mk (by norm_num) Bool Unit thσ thσ_nonneg (fun _ _ _ => ())

noncomputable def threshold : Threshold thC true false where
  Frag s := s.val < 2
  f _ := 1
  r b := if b = 3 then 3 / 2 else 0
  f_nonneg _ := zero_le_one
  r_nonneg b := by split_ifs <;> norm_num
  wel s b := by
    rw [show thC.welfare true s b = -thσ true s b from rfl, show thC.welfare false s b = -thσ false s b from rfl]
    unfold thσ
    split_ifs <;> first | (norm_num; done) | (exfalso; simp_all)

theorem threshold_open : thC.Justified true ∧ thC.Justified false := by
  constructor
  · refine Checks.justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
    cases l'
    · rw [value_mk, value_mk]
      simp [thσ, Fin.sum_univ_four]
      norm_num
    · exact absurd rfl hne
  · refine Checks.justified_of_best_for (Set.mem_univ _) (chooser_min (-1)) fun l' _ hne =>
      Filter.Eventually.of_forall fun T => ?_
    cases l'
    · exact absurd rfl hne
    · rw [value_mk, value_mk]
      simp [thσ, Fin.sum_univ_four]
      norm_num

theorem models_badMinority :
    BadMinority drC ∧ BadMinority adC ∧ BadMinority cvC ∧ BadMinority tlC ∧ BadMinority thC :=
  ⟨mk_badMinority (by norm_num) le_rfl, mk_badMinority (by norm_num) le_rfl, mk_badMinority (by norm_num) le_rfl,
    mk_badMinority (by norm_num) le_rfl, mk_badMinority (by norm_num) (by norm_num)⟩

end Models

@[deprecated (since := "2026-12-11")] alias winStanding_lt := Majority.winStanding_lt
@[deprecated (since := "2026-12-11")] alias veilValue_lt := Majority.veilValue_lt
@[deprecated (since := "2026-12-11")] alias majorityOn := Majority.majorityOn
@[deprecated (since := "2026-12-11")] alias only := Majority.only
@[deprecated (since := "2026-12-11")] alias sum_only := Majority.sum_only
@[deprecated (since := "2026-12-11")] alias majorityOn_isMajority := Majority.majorityOn_isMajority
@[deprecated (since := "2026-12-11")] alias chanceOf := Contract.chanceOf
@[deprecated (since := "2026-12-11")] alias chanceOf_nonneg := Contract.chanceOf_nonneg
@[deprecated (since := "2026-12-11")] alias chanceOf_pos := Contract.chanceOf_pos
@[deprecated (since := "2026-12-11")] alias chanceOf_false := Contract.chanceOf_false
@[deprecated (since := "2026-12-11")] alias selfish_gt_half := Contract.selfish_gt_half
@[deprecated (since := "2026-12-11")] alias bad_lt_half := Contract.bad_lt_half
@[deprecated (since := "2026-12-11")] alias lv_dominance := Concentration.lv_dominance
@[deprecated (since := "2026-12-11")] alias prefers_of_lv := Concentration.prefers_of_lv
@[deprecated (since := "2026-12-11")] alias superior_of_error_lt := Concentration.superior_of_error_lt

end Lex.Elections
