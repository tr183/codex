import Lex.CDNBan

open Finset

namespace Lex
namespace CDNSC

open CDNOpen

def marketCost (s p lam aM : ℝ) : ℝ := s + (lam - 1) * p + aM

theorem marketCost_le {s p lam aM c b m η a : ℝ} (hc : 0 ≤ c) (hl1 : 1 ≤ lam) (hlam : lam ≤ 1 + m)
    (hp : p ≤ c) (hs : s + aM ≤ (1 + b) * c + η + a) : marketCost s p lam aM ≤ perTaking c b m η a := by
  unfold marketCost
  rw [perTaking_eq]
  have h1 : (lam - 1) * p ≤ (lam - 1) * c := mul_le_mul_of_nonneg_left hp (by linarith)
  have h2 : (lam - 1) * c ≤ m * c := mul_le_mul_of_nonneg_right (by linarith) hc
  have h3 : (1 + b + m) * c = (1 + b) * c + m * c := by ring
  linarith

theorem marketCost_le_of_s_le_c {s p lam c b m η a : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hl1 : 1 ≤ lam) (hlam : lam ≤ 1 + m) (hp : p ≤ c) (hs : s ≤ c) :
    marketCost s p lam 0 ≤ perTaking c b m η a := by
  refine marketCost_le hc hl1 hlam hp ?_
  have : 0 ≤ b * c := mul_nonneg hb hc
  have h3 : (1 + b) * c = c + b * c := by ring
  linarith

theorem excess_iff {s p lam aM c b m η a : ℝ} :
    marketCost s p lam aM ≤ perTaking c b m η a ↔ s ≤ (1 + b + m) * c + η + a - (lam - 1) * p - aM := by
  unfold marketCost
  rw [perTaking_eq]
  constructor <;> intro h <;> linarith

section Supply

variable {ι : Type*}

open Classical in

theorem card_ge_mul_le_sum (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (t : ℝ) :
    ((s.filter (fun i => t ≤ f i)).card : ℝ) * t ≤ ∑ i ∈ s, f i := by
  calc ((s.filter (fun i => t ≤ f i)).card : ℝ) * t = ∑ _i ∈ s.filter (fun i => t ≤ f i), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => t ≤ f i), f i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.1 hi).2)
    _ ≤ ∑ i ∈ s, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hf i hi)

open Classical in

theorem supply_meets_need (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (h : ∑ i ∈ s, f i < ((s.card : ℝ) - k) * t) : k < (s.filter (fun i => f i < t)).card := by
  have hM := card_ge_mul_le_sum s f hf t
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun i => f i < t)
  have hneg : s.filter (fun i => ¬ f i < t) = s.filter (fun i => t ≤ f i) := by
    ext i; simp [not_lt]
  rw [hneg] at hsplit
  have h1 : ((s.filter (fun i => t ≤ f i)).card : ℝ) < (s.card : ℝ) - k :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hM h) ht.le
  have h2 : ((s.filter (fun i => f i < t)).card : ℝ) + ((s.filter (fun i => t ≤ f i)).card : ℝ) = s.card := by
    exact_mod_cast hsplit
  have h3 : (k : ℝ) < ((s.filter (fun i => f i < t)).card : ℝ) := by linarith
  exact_mod_cast h3

theorem sum_le_of_each_le (s : Finset ι) (x : ι → ℝ) {p : ℝ} (h : ∀ i ∈ s, x i ≤ p) :
    ∑ i ∈ s, x i ≤ s.card * p := by
  calc ∑ i ∈ s, x i ≤ ∑ _i ∈ s, p := Finset.sum_le_sum h
    _ = s.card * p := by rw [Finset.sum_const, nsmul_eq_mul]

end Supply

theorem refuser_taking_banned {g lam p c b m η a : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hg : g ≤ lam * p) (hpc : lam * p ≤ (1 + m) * c) : g ≤ perTaking c b m η a := by
  rw [perTaking_eq]
  have : 0 ≤ b * c := mul_nonneg hb hc
  have h3 : (1 + b + m) * c = (1 + m) * c + b * c := by ring
  linarith

theorem refuser_taking_banned_of_le {g lam p c b m η a : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hm : 0 ≤ 1 + m) (hg : g ≤ lam * p) (hlam : lam ≤ 1 + m) (hpc : p ≤ c) :
    g ≤ perTaking c b m η a := by
  have hc : 0 ≤ c := le_trans hp hpc
  refine refuser_taking_banned hη ha hc hb hg ?_
  calc lam * p ≤ (1 + m) * p := mul_le_mul_of_nonneg_right hlam hp
    _ ≤ (1 + m) * c := mul_le_mul_of_nonneg_left hpc hm

theorem plasma_market_cheaper : marketCost 0.0006 0.0006 4 0 ≤ perTaking 0.007 0 3 0 0 := by
  unfold marketCost perTaking; norm_num

theorem kidney_donor_level_cheaper : marketCost 0.13 0.22 4 0 ≤ perTaking 0.22 0 3 0.1 0 := by
  unfold marketCost perTaking; norm_num

theorem iran_record_exceeds : perTaking 1.05 0.23 3 1 0 < marketCost 10 1.05 1.1 0 := by
  unfold marketCost perTaking; norm_num

end CDNSC
end Lex
