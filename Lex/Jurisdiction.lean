import Lex.Family

namespace Lex
namespace Jurisdiction

open Finset

section Default

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def defaultCost (π : ι → ℝ) (m : ℝ) (F : ι) : ℝ := ∑ i, π i * (if i = F then 0 else m)

theorem defaultCost_eq {π : ι → ℝ} (hπ : ∑ i, π i = 1) (m : ℝ) (F : ι) : defaultCost π m F = m * (1 - π F) := by
  unfold defaultCost
  have : ∀ i, π i * (if i = F then 0 else m) = π i * m - (if i = F then π i * m else 0) := by
    intro i
    split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hπ]
  ring

theorem majoritarian_iff {π : ι → ℝ} (hπ : ∑ i, π i = 1) {m : ℝ} (hm : 0 < m) (F G : ι) :
    defaultCost π m F ≤ defaultCost π m G ↔ π G ≤ π F := by
  rw [defaultCost_eq hπ, defaultCost_eq hπ]
  constructor <;> intro h <;> nlinarith

end Default

section Hardware

theorem hardware_iff (sh ρ κ sr : ℝ) : sh ≤ ρ * κ + sr ↔ sh - (ρ * κ + sr) ≤ 0 := by
  constructor <;> intro h <;> linarith

theorem coincide_idle (κ s : ℝ) : s = 0 * κ + s := by ring

end Hardware

section Universal

theorem universal_chance {p q : ℝ} (hp : p ≤ 1) (hq : 0 ≤ q) : p ≤ p + (1 - p) * q := by nlinarith

theorem universal_pays_iff (p q v c : ℝ) : c ≤ (p + (1 - p) * q - p) * v ↔ c ≤ (1 - p) * q * v := by
  constructor <;> intro h <;> nlinarith

theorem impunity_breakpoint {p q v c : ℝ} (hqv : 0 < q * v) : c ≤ (1 - p) * q * v ↔ c / (q * v) ≤ 1 - p := by
  rw [div_le_iff₀ hqv]
  constructor <;> intro h <;> linarith

theorem home_enforced_idle {p q v c : ℝ} (hqv : 0 < q * v) (_hc : 0 < c) (hp : 1 - c / (q * v) < p) :
    (1 - p) * q * v < c := by
  have h1 : 1 - p < c / (q * v) := by linarith
  have := (lt_div_iff₀ hqv).1 h1
  linarith

end Universal

section Race

theorem private_safety_le {α : Type*} [LinearOrder α] {f e : α → ℝ} (he : StrictMono e) {sf sg : α}
    (hf : ∀ s, f s ≤ f sf) (hg : ∀ s, f s + e s ≤ f sg + e sg) : sf ≤ sg := by
  by_contra h
  rw [not_le] at h
  have h1 := hg sf
  have h2 := hf sg
  have h3 := he h
  linarith

theorem treaty_gain_nonneg {α : Type*} {f e : α → ℝ} {sf sg : α} (hg : ∀ s, f s + e s ≤ f sg + e sg) :
    0 ≤ (f sg + e sg) - (f sf + e sf) := sub_nonneg.2 (hg sf)

theorem breach_deterred_iff {gbar pF : ℝ} (h0 : 0 ≤ gbar) :
    (∀ g : ℝ, 0 ≤ g → g ≤ gbar → g ≤ pF) ↔ gbar ≤ pF :=
  ⟨fun h => h _ h0 le_rfl, fun h _ _ hg => hg.trans h⟩

end Race

section Targeting

theorem conduct_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {k L m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hk : k ≤ m * L) :
    m * φ (-L) + (1 - m) * φ 0 ≤ φ (-k) :=
  Family.test_preferred hφ hm0 hm1 hk

theorem status_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {k L m : ℝ} (hm1 : m ≤ 1) (hL0 : 0 ≤ L) (hk : L ≤ k) :
    φ (-k) ≤ m * φ (-L) + (1 - m) * φ 0 :=
  Family.proxy_preferred hφ hm1 hL0 hk

end Targeting

end Jurisdiction
end Lex
