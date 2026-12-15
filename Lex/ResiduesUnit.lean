import Lex.ScaleRanges
import Lex.AlphaRange

open Finset

namespace Lex
namespace ResiduesUnit

section Symmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in

theorem invariant_of_affine (U : ι → ℝ) (τ : Equiv.Perm ι) {a c : ℝ} (ha : 0 < a)
    (h : ∀ i, U (τ i) = a * U i + c) : ∀ i, U (τ i) = U i := by
  intro i
  obtain ⟨M, -, hM⟩ := Finset.univ.exists_max_image U ⟨i, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.univ.exists_min_image U ⟨i, Finset.mem_univ _⟩
  have eM : a * U M + c = U M := by
    apply le_antisymm
    · rw [← h]; exact hM _ (Finset.mem_univ _)
    · have e := h (τ.symm M)
      rw [Equiv.apply_symm_apply] at e
      have hle := hM (τ.symm M) (Finset.mem_univ _)
      have := mul_le_mul_of_nonneg_left hle ha.le
      linarith
  have em : a * U m + c = U m := by
    apply le_antisymm
    · have e := h (τ.symm m)
      rw [Equiv.apply_symm_apply] at e
      have hle := hm (τ.symm m) (Finset.mem_univ _)
      have := mul_le_mul_of_nonneg_left hle ha.le
      linarith
    · rw [← h]; exact hm _ (Finset.mem_univ _)
  have key : (a - 1) * (U M - U m) = 0 := by linear_combination eM - em
  rcases mul_eq_zero.1 key with h1 | h2
  · have ha1 : a = 1 := by linarith
    have hc : c = 0 := by rw [ha1] at eM; linarith
    rw [h i, ha1, hc]; ring
  · have hMm : U M = U m := by linarith
    have u1 := hM (τ i) (Finset.mem_univ _)
    have u2 := hm (τ i) (Finset.mem_univ _)
    have u3 := hM i (Finset.mem_univ _)
    have u4 := hm i (Finset.mem_univ _)
    linarith

theorem invariant_of_symmetry (U : ι → ℝ) (τ : Equiv.Perm ι)
    (h : ScaleRanges.SamePrefOn Finset.univ U (U ∘ τ)) : ∀ i, U (τ i) = U i := by
  obtain ⟨a, c, ha, hv⟩ := ScaleRanges.samePref_iff_affine.1 h
  exact invariant_of_affine U τ ha fun i => hv i

theorem alike_same_scale {β X : Type*} (who : ι → β) (cond : ι → X) (U : ι → ℝ) (τ : Equiv.Perm ι) {b b' : β}
    (hsym : ScaleRanges.SamePrefOn Finset.univ U (U ∘ τ))
    (hτ : ∀ i, who i = b → who (τ i) = b' ∧ cond (τ i) = cond i) :
    ∀ i, who i = b → who (τ i) = b' ∧ cond (τ i) = cond i ∧ U (τ i) = U i :=
  fun i hi => ⟨(hτ i hi).1, (hτ i hi).2, invariant_of_symmetry U τ hsym i⟩

theorem alike_same_unit {β X : Type*} (who : ι → β) (cond : ι → X) (U : ι → ℝ) (τ : Equiv.Perm ι) {b b' : β}
    (hsym : ScaleRanges.SamePrefOn Finset.univ U (U ∘ τ))
    (hτ : ∀ i, who i = b → who (τ i) = b' ∧ cond (τ i) = cond i) {i j : ι} (hi : who i = b) (hj : who j = b) :
    U (τ i) - U (τ j) = U i - U j := by
  rw [(alike_same_scale who cond U τ hsym hτ i hi).2.2, (alike_same_scale who cond U τ hsym hτ j hj).2.2]

end Symmetry

section Conditions

variable {β X : Type*}

def CondOnly (R : β → Set X) (W : X → ℝ) (a c : β → ℝ) : Prop :=
  ∃ W' : X → ℝ, ∀ b, ∀ x ∈ R b, a b * W x + c b = W' x

def Linked (R : β → Set X) (W : X → ℝ) (b b' : β) : Prop :=
  ∃ x y, x ∈ R b ∧ y ∈ R b ∧ x ∈ R b' ∧ y ∈ R b' ∧ W x ≠ W y

theorem unit_eq_of_linked {R : β → Set X} {W : X → ℝ} {a c : β → ℝ} (h : CondOnly R W a c) {b b' : β}
    (hl : Linked R W b b') : a b = a b' ∧ c b = c b' := by
  obtain ⟨W', hW⟩ := h
  obtain ⟨x, y, hxb, hyb, hxb', hyb', hne⟩ := hl
  have e1 := hW b x hxb
  have e2 := hW b y hyb
  have e3 := hW b' x hxb'
  have e4 := hW b' y hyb'
  have key : (a b - a b') * (W x - W y) = 0 := by linear_combination e1 - e2 - e3 + e4
  have hd : W x - W y ≠ 0 := sub_ne_zero.2 hne
  have ha : a b = a b' := by
    rcases mul_eq_zero.1 key with h1 | h1
    · linarith
    · exact absurd h1 hd
  refine ⟨ha, ?_⟩
  rw [ha] at e1
  linarith

theorem unit_eq_of_chain {R : β → Set X} {W : X → ℝ} {a c : β → ℝ} (h : CondOnly R W a c) {b b' : β}
    (hc : Relation.ReflTransGen (Linked R W) b b') : a b = a b' ∧ c b = c b' := by
  induction hc with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hl ih =>
    obtain ⟨h1, h2⟩ := unit_eq_of_linked h hl
    exact ⟨ih.1.trans h1, ih.2.trans h2⟩

theorem cfc_of_connected {R : β → Set X} {W : X → ℝ} {a c : β → ℝ} (h : CondOnly R W a c) (b₀ : β)
    (hconn : ∀ b, Relation.ReflTransGen (Linked R W) b₀ b) : ∀ b, a b = a b₀ ∧ c b = c b₀ := fun b =>
  let ⟨h1, h2⟩ := unit_eq_of_chain h (hconn b)
  ⟨h1.symm, h2.symm⟩

theorem condOnly_of_common (R : β → Set X) (W : X → ℝ) {a c : β → ℝ} {α γ : ℝ} (h : ∀ b, a b = α ∧ c b = γ) :
    CondOnly R W a c :=
  ⟨fun x => α * W x + γ, fun b _ _ => by rw [(h b).1, (h b).2]⟩

theorem unit_free_of_one_shared (a₀ a₁ : ℝ) :
    CondOnly (fun b : Fin 2 => if b = 0 then ({0, 1} : Set (Fin 3)) else {0, 2}) ![0, 1, 1] ![a₀, a₁]
      (fun _ => 0) := by
  refine ⟨![0, a₀, a₁], fun b x hx => ?_⟩
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp

end Conditions

section Classes

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

noncomputable def val2 (w₁ : κ₁ → ℝ) (w₂ : κ₂ → ℝ) (a c : ℝ) (f : κ₂ → ℝ → ℝ) (φ : ℝ → ℝ)
    (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) : ℝ :=
  ∑ k, w₁ k * φ (a * x₁ k + c) + ∑ k, w₂ k * φ (f k (x₂ k))

noncomputable def val1 (w₁ : κ₁ → ℝ) (φ : ℝ → ℝ) (x₁ : κ₁ → ℝ) : ℝ := ∑ k, w₁ k * φ (x₁ k)

theorem val2_eq (w₁ : κ₁ → ℝ) (w₂ : κ₂ → ℝ) (a c : ℝ) (f : κ₂ → ℝ → ℝ) (φ : ℝ → ℝ) (x₁ : κ₁ → ℝ)
    (x₂ : κ₂ → ℝ) :
    val2 w₁ w₂ a c f φ x₁ x₂ = val1 w₁ (fun t => φ (a * t + c)) x₁ + ∑ k, w₂ k * φ (f k (x₂ k)) := rfl

theorem inv_affine {a : ℝ} (ha : 0 < a) (c t : ℝ) : 1 / a * (a * t + c) + -c / a = t := by
  field_simp; ring

theorem val1_inv (w₁ : κ₁ → ℝ) (φ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) (x₁ : κ₁ → ℝ) :
    val1 w₁ (fun t => (fun s => φ (1 / a * s + -c / a)) (a * t + c)) x₁ = val1 w₁ φ x₁ := by
  unfold val1; simp only [inv_affine ha]

theorem allPref_one_class_iff (w₁ : κ₁ → ℝ) (w₂ : κ₂ → ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) (f : κ₂ → ℝ → ℝ)
    (x₁ y₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) :
    (∀ φ, Chooser φ → val2 w₁ w₂ a c f φ y₁ x₂ ≤ val2 w₁ w₂ a c f φ x₁ x₂) ↔
      ∀ φ, Chooser φ → val1 w₁ φ y₁ ≤ val1 w₁ φ x₁ := by
  constructor
  · intro h φ hφ
    have hψ := ScaleRanges.chooser_affine hφ (one_div_pos.2 ha) (-c / a)
    have := h _ hψ
    rw [val2_eq, val2_eq, val1_inv w₁ φ ha, val1_inv w₁ φ ha] at this
    linarith
  · intro h φ hφ
    have := h _ (ScaleRanges.chooser_affine hφ ha c)
    rw [val2_eq, val2_eq]
    linarith

theorem sup_one_class_iff (w₁ : κ₁ → ℝ) (w₂ : κ₂ → ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) (f : κ₂ → ℝ → ℝ)
    (x₁ y₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) :
    (∃ φ, Chooser φ ∧ val2 w₁ w₂ a c f φ y₁ x₂ < val2 w₁ w₂ a c f φ x₁ x₂) ↔
      ∃ φ, Chooser φ ∧ val1 w₁ φ y₁ < val1 w₁ φ x₁ := by
  constructor
  · rintro ⟨φ, hφ, hs⟩
    refine ⟨fun t => φ (a * t + c), ScaleRanges.chooser_affine hφ ha c, ?_⟩
    rw [val2_eq, val2_eq] at hs
    linarith
  · rintro ⟨φ, hφ, hs⟩
    refine ⟨fun s => φ (1 / a * s + -c / a), ScaleRanges.chooser_affine hφ (one_div_pos.2 ha) (-c / a), ?_⟩
    rw [val2_eq, val2_eq, val1_inv w₁ φ ha, val1_inv w₁ φ ha]
    linarith

theorem util_diff_two (w₁ : κ₁ → ℝ) (w₂ : κ₂ → ℝ) (a₁ a₂ : ℝ) (x₁ y₁ : κ₁ → ℝ) (x₂ y₂ : κ₂ → ℝ) :
    (∑ k, w₁ k * (a₁ * x₁ k) + ∑ k, w₂ k * (a₂ * x₂ k)) - (∑ k, w₁ k * (a₁ * y₁ k) + ∑ k, w₂ k * (a₂ * y₂ k)) =
      a₁ * ∑ k, w₁ k * (x₁ k - y₁ k) + a₂ * ∑ k, w₂ k * (x₂ k - y₂ k) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  have e1 : ∑ k, w₁ k * (a₁ * x₁ k) - ∑ k, w₁ k * (a₁ * y₁ k) = ∑ k, a₁ * (w₁ k * (x₁ k - y₁ k)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, w₂ k * (a₂ * x₂ k) - ∑ k, w₂ k * (a₂ * y₂ k) = ∑ k, a₂ * (w₂ k * (x₂ k - y₂ k)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem tradeoff_flip {D₁ D₂ : ℝ} (h1 : 0 < D₁) (h2 : D₂ < 0) :
    (∃ a₂ : ℝ, 0 < a₂ ∧ 0 < 1 * D₁ + a₂ * D₂) ∧ (∃ a₂ : ℝ, 0 < a₂ ∧ 1 * D₁ + a₂ * D₂ < 0) := by
  have hn : 0 < -D₂ := by linarith
  refine ⟨⟨D₁ / (2 * -D₂), div_pos h1 (by linarith), ?_⟩, ⟨2 * D₁ / -D₂, div_pos (by linarith) hn, ?_⟩⟩
  · have : D₁ / (2 * -D₂) * D₂ = -(D₁ / 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
    linarith
  · have : 2 * D₁ / -D₂ * D₂ = -(2 * D₁) := by
      rw [div_mul_eq_mul_div, div_eq_iff hn.ne']; ring
    linarith

end Classes

section Sigma

def Exchange (φ : ℝ → ℝ) (ch cb wx wy : ℝ) : Prop := ch * φ wx + cb * φ wy = ch * φ wy + cb * φ wx

theorem chance_eq_of_exchange {ch cb wx wy : ℝ} (hne : wx ≠ wy) (h : Exchange id ch cb wx wy) : ch = cb := by
  unfold Exchange at h
  simp only [id] at h
  have key : (ch - cb) * (wx - wy) = 0 := by linear_combination h
  rcases mul_eq_zero.1 key with h1 | h1
  · linarith
  · exact absurd (sub_eq_zero.1 h1) hne

theorem exchange_of_chance_eq (φ : ℝ → ℝ) (c wx wy : ℝ) : Exchange φ c c wx wy := by
  unfold Exchange; ring

theorem exchange_family_iff {ch cb wx wy : ℝ} (hne : wx ≠ wy) :
    (∀ φ, Chooser φ → Exchange φ ch cb wx wy) ↔ ch = cb := by
  constructor
  · intro h; exact chance_eq_of_exchange hne (h id chooser_id)
  · rintro rfl φ _; exact exchange_of_chance_eq φ ch wx wy

theorem sigma_eq_one {ch σ wx wy : ℝ} (hch : ch ≠ 0) (hne : wx ≠ wy) (h : Exchange id ch (σ * ch) wx wy) :
    σ = 1 := by
  have := chance_eq_of_exchange hne h
  have h2 : (σ - 1) * ch = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 hch

theorem weight_sigma_one (p r : ℝ) : AlphaRange.weight p 1 r = p * r := AlphaRange.no_free_alpha p r

theorem lower_iff_credence {p s : ℝ} (hs : 0 < s) : p * 1 * s < s ↔ p < 1 := by
  constructor
  · intro h; by_contra hn; have := not_lt.mp hn; nlinarith
  · intro h; nlinarith

theorem product_only (σ ch a e : ℝ) : (σ * ch) * (a * e) = (σ * a) * (ch * e) := by ring

end Sigma

section Partition

variable {τ : Type*} [Fintype τ]

noncomputable def lifeVal (φ : ℝ → ℝ) (w : τ → ℝ) : ℝ := φ (∑ t, w t)

noncomputable def momentVal (φ : ℝ → ℝ) (w : τ → ℝ) : ℝ := ∑ t, φ (w t)

noncomputable def refine (w : τ → ℝ) (k : ℕ) : τ × Fin k → ℝ := fun p => w p.1 / k

theorem sum_refine (w : τ → ℝ) {k : ℕ} (hk : 0 < k) : ∑ p : τ × Fin k, refine w k p = ∑ t, w t := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [refine, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem lifeVal_refine (φ : ℝ → ℝ) (w : τ → ℝ) {k : ℕ} (hk : 0 < k) :
    lifeVal φ (refine w k) = lifeVal φ w := by
  unfold lifeVal; rw [sum_refine w hk]

theorem moment_eq_life_id (w : τ → ℝ) : momentVal id w = lifeVal id w := rfl

theorem moment_refine_flip :
    Chooser (fun x : ℝ => min x 1) ∧
      momentVal (fun x : ℝ => min x 1) (![2, 0] : Fin 2 → ℝ) <
        momentVal (fun x : ℝ => min x 1) (![9 / 10, 9 / 10] : Fin 2 → ℝ) ∧
      momentVal (fun x : ℝ => min x 1) (refine (![9 / 10, 9 / 10] : Fin 2 → ℝ) 2) <
        momentVal (fun x : ℝ => min x 1) (refine (![2, 0] : Fin 2 → ℝ) 2) := by
  refine ⟨chooser_min 1, ?_, ?_⟩
  · simp only [momentVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [momentVal, refine, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

theorem life_flip_free (φ : ℝ → ℝ) (hφ : Monotone φ) {k : ℕ} (hk : 0 < k) :
    lifeVal φ (refine (![9 / 10, 9 / 10] : Fin 2 → ℝ) k) ≤ lifeVal φ (refine (![2, 0] : Fin 2 → ℝ) k) := by
  rw [lifeVal_refine φ _ hk, lifeVal_refine φ _ hk]
  unfold lifeVal
  apply hφ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Partition

end ResiduesUnit
end Lex
