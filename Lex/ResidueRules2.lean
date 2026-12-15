import Lex.ResidueRules

open Finset Filter

namespace Lex.ResidueRules2

open Contract

theorem gravity_cancels {g H D : ℝ} (hg : 0 < g) : g * D < g * H ↔ D < H :=
  mul_lt_mul_iff_of_pos_left hg

theorem homogeneous_iff {c H : ℝ} (hH : 0 < H) : c * H < H ↔ c < 1 := by
  constructor
  · intro h; by_contra hc; have hc' : 1 ≤ c := not_lt.mp hc; nlinarith
  · intro h; nlinarith

theorem sized_not_below {p H : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hH : 0 ≤ H) : ¬ H / p < H := by
  intro h
  have : H ≤ H / p := by rw [le_div_iff₀ hp]; nlinarith
  linarith

def convictCost (c : ℝ → ℝ) (D : ℝ) (n : ℕ) : ℝ := c D + n * c 0

noncomputable def acquitCost (c : ℝ → ℝ) (H : ℝ) (n : ℕ) : ℝ := c 0 + n * c (H / n)

theorem acquit_of_ge {c : ℝ → ℝ} (hc : Monotone c ∧ ConvexOn ℝ Set.univ c) {n : ℕ} (hn : 1 ≤ n) {H D : ℝ}
    (hD : H ≤ D) : acquitCost c H n ≤ convictCost c D n := by
  unfold acquitCost convictCost
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have ha : (0 : ℝ) ≤ 1 / n := by positivity
  have hb : (0 : ℝ) ≤ 1 - 1 / n := by
    rw [sub_nonneg, div_le_one hnpos]; exact hn'
  have hj := hc.2.2 (Set.mem_univ H) (Set.mem_univ (0 : ℝ)) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hj
  have e : 1 / (n : ℝ) * H = H / n := by ring
  rw [e] at hj
  have hj' : (n : ℝ) * c (H / n) ≤ c H + ((n : ℝ) - 1) * c 0 := by
    have := mul_le_mul_of_nonneg_left hj hnpos.le
    have e2 : (n : ℝ) * (1 / n * c H + (1 - 1 / n) * c 0) = c H + ((n : ℝ) - 1) * c 0 := by
      field_simp
    linarith
  have hm : c H ≤ c D := hc.1 hD
  linarith

theorem convict_of_le {c : ℝ → ℝ} (hc : Monotone c) {n : ℕ} (hn : 1 ≤ n) {H D : ℝ} (hH : 0 ≤ H)
    (hD : D ≤ H / n) : convictCost c D n ≤ acquitCost c H n := by
  unfold acquitCost convictCost
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : c D ≤ c (H / n) := hc hD
  have h0 : c 0 ≤ c (H / n) := hc (by positivity)
  have : ((n : ℝ) - 1) * c 0 ≤ ((n : ℝ) - 1) * c (H / n) :=
    mul_le_mul_of_nonneg_left h0 (by linarith)
  nlinarith

theorem threshold_averse (t : ℝ) : Monotone (fun x : ℝ => max (x - t) 0) ∧
    ConvexOn ℝ Set.univ (fun x : ℝ => max (x - t) 0) := by
  refine ⟨fun x y h => max_le_max (by linarith) le_rfl, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx := le_max_left (x - t) 0
  have hx0 := le_max_right (x - t) 0
  have hy := le_max_left (y - t) 0
  have hy0 := le_max_right (y - t) 0
  refine max_le ?_ (by positivity)
  have e : a * x + b * y - t = a * (x - t) + b * (y - t) := by linear_combination t * hab
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem split_band {n : ℕ} (hn : 1 ≤ n) {H D : ℝ} (h1 : H / n < D) (h2 : D < H) :
    convictCost id D n < acquitCost id H n ∧
      acquitCost (fun x => max (x - H / n) 0) H n < convictCost (fun x => max (x - H / n) 0) D n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : 0 ≤ H := by
    by_contra hneg
    have hneg' : H < 0 := not_le.mp hneg
    have : H ≤ H / n := by rw [le_div_iff₀ hnpos]; nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    linarith
  unfold convictCost acquitCost
  refine ⟨?_, ?_⟩
  · simp only [id, mul_zero, add_zero, zero_add]
    rw [mul_div_cancel₀ _ hnpos.ne']
    exact h2
  · have hz : H / n - H / n = 0 := sub_self _
    have h0 : max (0 - H / n) 0 = 0 := max_eq_right (by have : 0 ≤ H / n := by positivity
                                                        linarith)
    simp only [hz, max_self, mul_zero, h0, add_zero]
    exact lt_max_of_lt_left (by linarith)

theorem convict_band_homogeneous {c : ℝ} {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 1 ≤ n) :
    c * H ≤ H / n ↔ c ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_mul_one_div H (n : ℝ), mul_comm H, mul_le_mul_iff_of_pos_right hH]

def acquitCostDeep (c : ℝ → ℝ) (K q : ℝ) (n : ℕ) : ℝ := c 0 + (q * c K + (1 - q) * c 0) + ((n : ℝ) - 1) * c 0

theorem deep_acquit_of_le {c : ℝ → ℝ} (hc : Monotone c) {n : ℕ} {K q D : ℝ} (hq1 : q ≤ 1)
    (hK : 0 ≤ K) (hKD : K ≤ D) : acquitCostDeep c K q n ≤ convictCost c D n := by
  unfold acquitCostDeep convictCost
  have h0 : c 0 ≤ c K := hc hK
  have h1 : c K ≤ c D := hc hKD
  have : q * c K + (1 - q) * c 0 ≤ c K := by nlinarith
  linarith

theorem deep_linear_iff {n : ℕ} {K q D : ℝ} : convictCost id D n < acquitCostDeep id K q n ↔ D < q * K := by
  unfold acquitCostDeep convictCost
  simp only [id]
  constructor <;> intro h <;> linarith

section Floor

variable {W : World} {C : Contract W}

theorem floor_ban_fails_step1 {lE lF : C.Law} (hF : lF ∈ C.feasible) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering lE s b = C.suffering lF s b)
    (hle : ∀ s b, C.suffering lF s b ≤ C.suffering lE s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lF s₀ x < C.suffering lE s₀ x) : ¬ Step1Veiled.VeiledProtects C lE :=
  ResidueRules.bondage_fails_step1 hF hA hle hx

theorem floor_ban_dropped {S : Set C.Law} {lE lF : C.Law} (hF : lF ∈ C.feasible) (hFS : lF ∈ S)
    (hFp : Step1Veiled.VeiledProtects C lF) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering lE s b = C.suffering lF s b)
    (hle : ∀ s b, C.suffering lF s b ≤ C.suffering lE s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lF s₀ x < C.suffering lE s₀ x) : lE ∉ Step1Veiled.stepVeiled C S :=
  ResidueRules.bondage_dropped hF hFS hFp hA hle hx

structure Garnish (C : Contract W) (lE lG : C.Law) (lender : W.Being) : Prop where
  others : ∀ s b, b ≠ lender → C.welfare lE s b ≤ C.welfare lG s b
  lender_mean : ∀ s, (∑ t ∈ C.states, C.prob t * C.welfare lE t lender) / mass C ≤ C.welfare lG s lender

theorem Garnish.superior {lE lG : C.Law} {lender : W.Being} (h : Garnish C lE lG lender) {b₀ : W.Being}
    (hb₀ : b₀ ≠ lender) {s₀ : C.State} (hs₀ : C.welfare lE s₀ b₀ < C.welfare lG s₀ b₀) : C.Superior lG lE := by
  have hall : ∀ φ, Chooser φ → ∀ b, C.expect φ lE b ≤ C.expect φ lG b := by
    intro φ hφ b
    by_cases hb : b = lender
    · subst hb; exact expect_le_of_mean_floor hφ h.lender_mean
    · unfold Contract.expect
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others s b hb)) (C.prob_pos s).le
  refine superior_of_expect' hall chooser_id (b0 := b₀) ?_
  unfold Contract.expect
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h.others s b₀ hb₀) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩

theorem Garnish.not_justified {lE lG : C.Law} {lender : W.Being} (h : Garnish C lE lG lender) {b₀ : W.Being}
    (hb₀ : b₀ ≠ lender) {s₀ : C.State} (hs₀ : C.welfare lE s₀ b₀ < C.welfare lG s₀ b₀) (hG : lG ∈ C.feasible) :
    ¬ C.Justified lE :=
  not_justified_of_superior hG (h.superior hb₀ hs₀)

end Floor

theorem holdup_payoff {X : Set ℝ} {T x o : ℝ} (hx : x ∈ X) (hopt : ∀ y ∈ X, T - y ≤ T - x) (ho : o ∈ X)
    (hpart : ∀ y ∈ X, o ≤ y) : x = o :=
  le_antisymm (by linarith [hopt o ho]) (hpart x hx)

theorem holdup_no_gain {X : Set ℝ} {T x o r : ℝ} (hx : x ∈ X) (hopt : ∀ y ∈ X, T - y ≤ T - x) (ho : o ∈ X)
    (hpart : ∀ y ∈ X, o ≤ y) (hor : o ≤ r) : x ≤ r := by
  rw [holdup_payoff hx hopt ho hpart]; exact hor

namespace Models

open Worlds Tab3

noncomputable def wH (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 0 then (if s = 0 then -4 else -3 / 2) else 0) else (if b = 0 then -3 / 2 else 0)

theorem wH_nonpos (l : Bool) (s b : Fin 3) : wH l s b ≤ 0 := by
  unfold wH; split_ifs <;> norm_num

theorem holdup_wins : (mk3 Bool wH wH_nonpos).Superior false true ∧ ¬ (mk3 Bool wH wH_nonpos).Justified true := by
  have hsup : (mk3 Bool wH wH_nonpos).Superior false true := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · rw [welfare_mk3, welfare_mk3]; unfold wH
      split_ifs <;> first | contradiction | norm_num
    · rw [welfare_mk3, welfare_mk3]; norm_num [wH]
  exact ⟨hsup, not_justified_of_superior (Set.mem_univ _) hsup⟩

theorem g3 : BadMinority (mk3 Bool wH wH_nonpos) := badMinority_mk3

end Models

end Lex.ResidueRules2
