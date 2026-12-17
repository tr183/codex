import Mathlib

namespace Lex
namespace DelegationService

theorem service_split (K : ℕ) (f g : ℕ → ℕ) (hf : ∀ a ≤ K, f a ≤ a) (hg : ∀ b ≤ K, g b ≤ b)
    (hsafe : ∀ a ≤ K, ∀ b ≤ K, f a + g b ≤ K) :
    ∃ c ≤ K, (∀ a ≤ K, f a ≤ min a c) ∧ ∀ b ≤ K, g b ≤ min b (K - c) := by
  set c := (Finset.range (K + 1)).sup f with hc
  have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩
  obtain ⟨a₀, ha₀, hca₀⟩ := Finset.exists_mem_eq_sup _ hne f
  have ha₀K : a₀ ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha₀)
  have hcf : c = f a₀ := hc.trans hca₀
  refine ⟨c, ?_, fun a ha => ?_, fun b hb => ?_⟩
  · rw [hcf]; exact (hf a₀ ha₀K).trans ha₀K
  · have h1 : f a ≤ c := hc ▸ Finset.le_sup (f := f) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
    exact le_min (hf a ha) h1
  · have h1 := hsafe a₀ ha₀K b hb
    rw [hcf]
    exact le_min (hg b hb) (by omega)

theorem split_none {K c a b fa gb : ℕ} (hfa : fa ≤ min a c) (hgb : gb ≤ min b (K - c)) :
    fa + gb ≤ min a c + min b (K - c) := Nat.add_le_add hfa hgb

theorem split_one_way {K c a b fa y : ℕ} (hfa : fa ≤ min a c) (hy : y ≤ b) (hK : fa + y ≤ K) :
    fa + y ≤ min a c + min b (K - min a c) := by
  simp only [Nat.min_def] at *
  split_ifs at * <;> omega

def finA (K c a b : ℕ) : ℕ :=
  if c ≤ a then c + min (a - c) (K - c - min b (K - c)) else a

def finB (K c a b : ℕ) : ℕ :=
  if K - c ≤ b then (K - c) + min (b - (K - c)) (c - min a c) else b

theorem split_both {K c a b : ℕ} (hc : c ≤ K) : finA K c a b + finB K c a b = min K (a + b) := by
  unfold finA finB
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem le_max_service {K a b x y : ℕ} (hx : x ≤ a) (hy : y ≤ b) (hK : x + y ≤ K) : x + y ≤ min K (a + b) :=
  le_min hK (Nat.add_le_add hx hy)

theorem no_more_than_half (K : ℕ) (f g : ℕ → ℕ) (hsafe : ∀ a ≤ K, ∀ b ≤ K, f a + g b ≤ K) :
    ¬ (K < 2 * f K ∧ K < 2 * g K) := by
  rintro ⟨h1, h2⟩
  have := hsafe K le_rfl K le_rfl
  omega

theorem two_each_half : ∀ a b : Fin 5, min 4 (a.val + b.val) ≤ 2 * (min a.val 2 + min b.val 2) := by
  decide

theorem batch_verdicts :
    ((0 : ℝ) = 0 ∧ (0 : ℝ) / 2 - 2 / 125 < 0) ∧
    ((0 : ℝ) < 32 / 2500 ∧ (32 / 2500 : ℝ) / 2 - 2 / 125 < 0) ∧
    ((0 : ℝ) < 200 / 2500 ∧ 0 < (200 / 2500 : ℝ) / 2 - 2 / 125) := by
  norm_num

theorem full_iff (L : ℝ) : (0 ≤ L ∧ 0 ≤ L / 2 - 2 / 125) ↔ 4 / 125 ≤ L := by
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith

end DelegationService
end Lex
