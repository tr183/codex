import Lex.ConsentDerived
import Lex.CareErrorsShips
import Lex.Family
import Lex.General.Thresholds

namespace Lex
namespace StatusProxies

open Contract

section Timing

theorem bound_iff_decided_iff (τ tc : ℝ) : (∀ w : ℝ, τ ≤ w ↔ tc ≤ w) ↔ τ = tc := by
  constructor
  · intro h
    exact le_antisymm ((h tc).2 le_rfl) ((h τ).1 le_rfl)
  · rintro rfl w
    exact Iff.rfl

theorem late_sheds {τ tc : ℝ} (h : tc < τ) : ∃ w, tc ≤ w ∧ ¬ τ ≤ w := ⟨tc, le_rfl, not_le.2 h⟩

theorem early_binds_nondecider {τ tc : ℝ} (h : τ < tc) : ∃ w, τ ≤ w ∧ ¬ tc ≤ w := ⟨τ, le_rfl, not_le.2 h⟩

end Timing

section Declaration

theorem donor_supply_mono {d b : ℝ} (hd : 0 ≤ d) (h : d ≤ b) : 0 ≤ b := hd.trans h

theorem donor_supply_strict {d b : ℝ} (hb : 0 ≤ b) (h : b < d) : 0 ≤ b ∧ ¬ d ≤ b := ⟨hb, not_le.2 h⟩

theorem separate_ge {ι : Type*} {f g : ι → ℝ} {i j : ι} (hi : ∀ k, f k ≤ f i) (hj : ∀ k, g k ≤ g j) (k : ι) :
    f k + g k ≤ f i + g j :=
  add_le_add (hi k) (hj k)

end Declaration

section Death

theorem fixed_payment_exact_iff {q R σ : ℝ} (hq : 0 < q) :
    (∀ k : ℝ, 0 ≤ (1 - q) * R + q * σ - k ↔ 0 ≤ R - k) ↔ σ = R := by
  constructor
  · intro h
    have h1 := (h R).1
    have h2 := (h ((1 - q) * R + q * σ)).1 (by linarith)
    have a : R ≤ σ := by
      by_contra hc
      rw [not_le] at hc
      have : (1 - q) * R + q * σ - R < 0 := by nlinarith
      have := (h R).2 (by linarith)
      linarith
    have b : σ ≤ R := by nlinarith
    linarith
  · rintro rfl k
    constructor <;> intro h <;> nlinarith

theorem none_loses {q R : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k :=
  Family.cohen hq hq1 hR

end Death

section Guardian

theorem ward_sanction_dearer {α x y : ℝ} (_hα : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) (heq : α * x = y) : y ≤ x := by
  nlinarith

theorem ward_sanction_idle (x : ℝ) : (0 : ℝ) * x = 0 := zero_mul x

theorem guardian_sanction_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {cg cw x y : ℝ} (hc : cw ≤ cg) (hy : 0 ≤ y)
    (hyx : y ≤ x) : φ (cw - x) + φ cg ≤ φ (cg - y) + φ cw := by
  rcases le_total (cg - y) cw with h | h
  · exact CareErrorsShips.two_point_le hφ h (by linarith) (by linarith)
  · have := CareErrorsShips.two_point_le hφ (a₁ := cw) (a₂ := cg - y) (b₁ := cw - x) (b₂ := cg) h (by linarith)
      (by linarith)
    linarith

end Guardian

section Wish

theorem wish_counts {S X Y A : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype A] {q : S → X × Y → ℝ}
    {u : A → S → ℝ} {r : X × Y → A} (hr : PaternalismInfo.Optimal q u r) (r₁ : X → A) :
    PaternalismInfo.val q u (fun p => r₁ p.1) ≤ PaternalismInfo.val q u r :=
  PaternalismInfo.disclosure_beats_alone hr r₁

def wloss (a b w : ℝ) : ℝ := (1 - w) ^ 2 * a + w ^ 2 * b

noncomputable def wstar (a b : ℝ) : ℝ := a / (a + b)

theorem wloss_sub {a b : ℝ} (h : 0 < a + b) (w : ℝ) :
    wloss a b w - wloss a b (wstar a b) = (a + b) * (w - wstar a b) ^ 2 := by
  unfold wloss wstar
  field_simp
  ring

theorem weight_optimal {a b : ℝ} (h : 0 < a + b) (w : ℝ) : wloss a b (wstar a b) ≤ wloss a b w := by
  have := wloss_sub h w
  nlinarith [sq_nonneg (w - wstar a b)]

theorem weight_anti {a b b' : ℝ} (ha : 0 ≤ a) (_hb' : 0 ≤ b') (hab : 0 < a + b') (hbb : b' ≤ b) :
    wstar a b ≤ wstar a b' := by
  unfold wstar
  exact div_le_div_of_nonneg_left ha hab (by linarith)

theorem weight_eq_one_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : wstar a b = 1 ↔ b = 0 := by
  unfold wstar
  rw [div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

theorem weight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : 0 < wstar a b := by
  unfold wstar
  exact div_pos ha (by linarith)

end Wish

section Advance

theorem advance_dominated {S X Y A : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype A] {q : S → X × Y → ℝ}
    {u : A → S → ℝ} {r : X × Y → A} (hr : PaternalismInfo.Optimal q u r) (rAdv : X → A) :
    PaternalismInfo.val q u (fun p => rAdv p.1) ≤ PaternalismInfo.val q u r :=
  PaternalismInfo.disclosure_beats_alone hr rAdv

theorem bind_all_iff {p vb vg : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ φ, Chooser φ → p * φ vb + (1 - p) * φ vg ≤ φ 0) ↔ p * vb + (1 - p) * vg ≤ 0 :=
  General.Thresholds.mean_le_iff hp0 hp1

theorem bind_split {p vb vg : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hvb : vb < 0) (hm : 0 < p * vb + (1 - p) * vg) :
    id 0 < p * id vb + (1 - p) * id vg ∧
      p * min vb 0 + (1 - p) * min vg 0 < min (0 : ℝ) 0 := by
  refine ⟨by simpa using hm, ?_⟩
  have hvg : 0 ≤ vg := by
    by_contra h
    rw [not_le] at h
    nlinarith
  rw [min_eq_left hvb.le, min_eq_right hvg, min_self]
  nlinarith

end Advance

end StatusProxies
end Lex
