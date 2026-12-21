import Lex.WeightedSupermajority

open Finset Classical
namespace Lex.QuotaToWVote

variable {W : World} {C : Contract W}

theorem total_eq (Q : Supermajority.QuotaVote C) :
    WeightedSupermajority.total C Q.voters = Q.w * Q.n := by
  unfold WeightedSupermajority.total Supermajority.QuotaVote.n
  rw [Finset.sum_congr rfl fun v hv => Q.chance_voter v hv, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem pro_eq (Q : Supermajority.QuotaVote C) (s : C.State) :
    WeightedSupermajority.pro C Q.voters (fun s v => Q.favours s v = true) s = Q.w * Q.count s := by
  have h : ∑ v ∈ Q.voters.filter (fun u => Q.favours s u = true), C.chance v = Q.w * Q.count s := by
    rw [Finset.sum_congr rfl fun v hv => Q.chance_voter v (Finset.mem_filter.1 hv).1, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    rfl
  unfold WeightedSupermajority.pro
  convert h using 2
  ext v
  simp

theorem passes_iff (Q : Supermajority.QuotaVote C) (θ : ℝ) (s : C.State) :
    θ * WeightedSupermajority.total C Q.voters ≤
        WeightedSupermajority.pro C Q.voters (fun s v => Q.favours s v = true) s ↔
      ⌈θ * Q.n⌉₊ ≤ Q.count s := by
  rw [total_eq, pro_eq, Nat.ceil_le, show θ * (Q.w * Q.n) = Q.w * (θ * Q.n) by ring]
  exact mul_le_mul_iff_of_pos_left Q.w_pos

noncomputable def toWVote (Q : Supermajority.QuotaVote C) : WeightedSupermajority.WVote C where
  voters := Q.voters
  others := Q.others
  disjoint := Q.disjoint
  favours := fun s v => Q.favours s v = true
  law := fun θ => Q.law ⌈θ * Q.n⌉₊
  a := Q.a
  b := Q.b
  F₁ := Q.F₁
  F₂ := Q.F₂
  welfare_voter := fun θ s v hv => by
    rw [Q.welfare_voter _ s v hv]; simp only [passes_iff]
    split_ifs <;> simp_all [Supermajority.QuotaVote.count] <;> linarith
  welfare_other := fun θ s v hv => by
    rw [Q.welfare_other _ s v hv]; simp only [passes_iff]
    split_ifs <;> simp_all [Supermajority.QuotaVote.count] <;> linarith
  welfare_rest := fun θ s v h1 h2 => by
    simp only [zero_mul, Nat.ceil_zero]; exact Q.welfare_rest _ s v h1 h2

end Lex.QuotaToWVote
