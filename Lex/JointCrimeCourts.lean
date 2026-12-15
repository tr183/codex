import Lex.Basic

namespace Lex.JointCrimeCourts

def Deterred (g p ε s : ℝ) : Prop := g - p * s ≤ -(ε * s)

theorem deterred_iff {g p ε s : ℝ} : Deterred g p ε s ↔ g ≤ (p - ε) * s := by
  unfold Deterred; constructor <;> intro h <;> linarith

def DeterredConf (g p ε F : ℝ) : Prop := (1 - p) * g - p * F ≤ -(ε * F)

theorem deterredConf_iff {g p ε F : ℝ} : DeterredConf g p ε F ↔ (1 - p) * g ≤ (p - ε) * F := by
  unfold DeterredConf; constructor <;> intro h <;> linarith

def DeterredComp (g p ε s c : ℝ) : Prop := g - p * s ≤ -(ε * (s - c))

theorem deterredComp_iff {g p ε s c : ℝ} : DeterredComp g p ε s c ↔ g ≤ (p - ε) * s + ε * c := by
  unfold DeterredComp; constructor <;> intro h <;> linarith

theorem compensation_raises_deterrence {g p ε s c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (h : Deterred g p ε s) :
    DeterredComp g p ε s c := by
  rw [deterredComp_iff]; rw [deterred_iff] at h; nlinarith

theorem least_sanction_iff {g p ε s : ℝ} (hp : ε < p) : Deterred g p ε s ↔ g / (p - ε) ≤ s := by
  rw [deterred_iff, div_le_iff₀ (by linarith), mul_comm]

theorem separate_fine_underdeters {g p ε : ℝ} (hg : 0 < g) (hε : 0 < ε) (hp : ε < p) :
    ¬ Deterred g p ε (g / p) := by
  rw [deterred_iff]
  have hp0 : 0 < p := by linarith
  have e : (p - ε) * (g / p) = g - ε * g / p := by field_simp
  rw [e]
  have : 0 < ε * g / p := by positivity
  linarith

theorem least_conf_iff {g p ε F : ℝ} (hp : ε < p) : DeterredConf g p ε F ↔ (1 - p) * g / (p - ε) ≤ F := by
  rw [deterredConf_iff, div_le_iff₀ (by linarith), mul_comm F]

theorem separate_conf_underdeters {g p ε : ℝ} (hg : 0 < g) (hε : 0 < ε) (hp : ε < p) (hp1 : p < 1) :
    ¬ DeterredConf g p ε ((1 - p) * g / p) := by
  rw [deterredConf_iff]
  have hp0 : 0 < p := by linarith
  have e : (p - ε) * ((1 - p) * g / p) = (1 - p) * g - ε * ((1 - p) * g) / p := by field_simp
  rw [e]
  have h1 : 0 < 1 - p := by linarith
  have : 0 < ε * ((1 - p) * g) / p := by positivity
  linarith

theorem least_ratio {g p ε : ℝ} (hp : ε < p) (hp0 : 0 < p) : g / (p - ε) = (p / (p - ε)) * (g / p) := by
  have : p - ε ≠ 0 := by linarith
  field_simp

noncomputable def burden (no ni ĝ p ε : ℝ) : ℝ := (p * no + ε * ni) * ĝ / (p - ε)

theorem burden_eq {no ni ĝ p ε : ℝ} (hp : ε < p) :
    burden no ni ĝ p ε = no * ĝ + ε * (no + ni) * ĝ / (p - ε) := by
  unfold burden
  have : p - ε ≠ 0 := by linarith
  field_simp; ring

theorem burden_no_error {no ni ĝ p : ℝ} (hp : 0 < p) : burden no ni ĝ p 0 = no * ĝ := by
  rw [burden_eq (by linarith)]; simp

theorem burden_strict_anti {no ni ĝ p p' ε : ℝ} (hε : 0 < ε) (hn : 0 < no + ni) (hg : 0 < ĝ) (hp : ε < p)
    (hpp : p < p') : burden no ni ĝ p' ε < burden no ni ĝ p ε := by
  rw [burden_eq hp, burden_eq (by linarith)]
  have hK : 0 < ε * (no + ni) * ĝ := by positivity
  have : ε * (no + ni) * ĝ / (p' - ε) < ε * (no + ni) * ĝ / (p - ε) :=
    div_lt_div_of_pos_left hK (by linarith) (by linarith)
  linarith

noncomputable def total (lam γ ε C K x : ℝ) : ℝ := lam * γ * (x + ε) + C + K / x

theorem joint_optimum {lam γ ε C K xs x : ℝ} (hlg : 0 < lam * γ) (_hxs : 0 < xs) (hx : 0 < x)
    (hK : lam * γ * xs ^ 2 = K) : total lam γ ε C K xs ≤ total lam γ ε C K x := by
  have e : total lam γ ε C K x - total lam γ ε C K xs = lam * γ * (x - xs) ^ 2 / x := by
    unfold total; rw [← hK]; field_simp; ring
  have : 0 ≤ lam * γ * (x - xs) ^ 2 / x := by positivity
  linarith

theorem becker_corner {lam γ ε C x x' : ℝ} (hlg : 0 < lam * γ) (hxx : x < x') :
    total lam γ ε C 0 x < total lam γ ε C 0 x' := by
  unfold total; simp only [zero_div, add_zero]; nlinarith

theorem optimum_anti_lambda {l1 l2 γ K x1 x2 : ℝ} (hγ : 0 < γ) (hl : 0 < l1) (h12 : l1 < l2) (hx1 : 0 < x1)
    (hx2 : 0 < x2) (h1 : l1 * γ * x1 ^ 2 = K) (h2 : l2 * γ * x2 ^ 2 = K) : x2 < x1 := by
  by_contra hc
  have hc' : x1 ≤ x2 := not_lt.1 hc
  have hsq : x1 ^ 2 ≤ x2 ^ 2 := pow_le_pow_left₀ hx1.le hc' 2
  have : l1 * γ * x1 ^ 2 < l2 * γ * x2 ^ 2 := by
    have a1 : l1 * γ * x1 ^ 2 ≤ l1 * γ * x2 ^ 2 := by
      apply mul_le_mul_of_nonneg_left hsq; positivity
    have a2 : l1 * γ * x2 ^ 2 < l2 * γ * x2 ^ 2 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_right h12 hγ
    linarith
  linarith

theorem cap_forces_certainty {ĝ p ε s M : ℝ} (hg : 0 < ĝ) (hs : 0 ≤ s) (hM : 0 < M) (hsM : s ≤ M)
    (h : Deterred ĝ p ε s) : ĝ / M ≤ p - ε := by
  rw [deterred_iff] at h
  have hpe : 0 < p - ε := by
    by_contra hc
    have : (p - ε) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hs
    linarith
  rw [div_le_iff₀ hM]
  nlinarith

theorem mild_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {c x y q q' : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hq : 0 ≤ q) (hqq : q * y = q' * x) :
    q' * φ (c - x) + (1 - q') * φ c ≤ q * φ (c - y) + (1 - q) * φ c := by
  have ha : (0 : ℝ) ≤ y / x := div_nonneg hy hx.le
  have hb : (0 : ℝ) ≤ 1 - y / x := by rw [sub_nonneg, div_le_one hx]; exact hyx
  have hj := hφ.2.2 (Set.mem_univ (c - x)) (Set.mem_univ c) ha hb (by ring)
  simp only [smul_eq_mul] at hj
  have e : y / x * (c - x) + (1 - y / x) * c = c - y := by field_simp; ring
  rw [e] at hj
  have hq' : q' = q * y / x := by field_simp; linarith
  have := mul_le_mul_of_nonneg_left hj hq
  rw [hq']
  have e2 : q * (y / x * φ (c - x) + (1 - y / x) * φ c) =
      q * y / x * φ (c - x) + (q - q * y / x) * φ c := by ring
  rw [e2] at this
  linarith

theorem mild_util_tie {c x y q q' : ℝ} (hqq : q * y = q' * x) :
    q' * (c - x) + (1 - q') * c = q * (c - y) + (1 - q) * c := by
  linear_combination hqq

theorem burden_lt_iff_ratio {p ε p' ε' : ℝ} (hp : ε < p) (hp' : ε' < p') (hp0 : 0 < p) (hp0' : 0 < p') :
    ε' / (p' - ε') < ε / (p - ε) ↔ ε' / p' < ε / p := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith), div_lt_div_iff₀ hp0' hp0]
  constructor <;> intro h <;> nlinarith

theorem legal_aid_joint_gt {no ni ĝ p ε ε' : ℝ} (hno : 0 < no) (hni : 0 ≤ ni) (hg : 0 < ĝ) (hε' : 0 ≤ ε')
    (hεε : ε' < ε) (hp : ε < p) :
    ni * (ε - ε') * (ĝ / (p - ε)) < burden no ni ĝ p ε - burden no ni ĝ p ε' := by
  have h1 : 0 < p - ε := by linarith
  have h2 : 0 < p - ε' := by linarith
  have hp0 : 0 < p := by linarith
  have e : burden no ni ĝ p ε - burden no ni ĝ p ε' - ni * (ε - ε') * (ĝ / (p - ε)) =
      ĝ * (ε - ε') * (no * p + ni * ε') / ((p - ε) * (p - ε')) := by
    unfold burden; field_simp; ring
  have h3 : 0 < ε - ε' := by linarith
  have h4 : 0 < no * p + ni * ε' := by positivity
  have : 0 < ĝ * (ε - ε') * (no * p + ni * ε') / ((p - ε) * (p - ε')) := by positivity
  linarith

theorem sized_joint_iff {K p ε q ρ : ℝ} (hK : 0 < K) (_hp : ε < p) :
    K / (p - ε) + ρ * K < q * K ↔ 1 / (p - ε) + ρ < q := by
  have e : K / (p - ε) + ρ * K = (1 / (p - ε) + ρ) * K := by ring
  rw [e]
  exact mul_lt_mul_iff_left₀ hK

theorem qstar_joint_gt {p ε ρ : ℝ} (hε : 0 < ε) (hp : ε < p) : 1 / p + ρ < 1 / (p - ε) + ρ := by
  have : 1 / p < 1 / (p - ε) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

theorem central_acquits {p ε q ρ : ℝ} (hε : 0 ≤ ε) (hp : ε < p) (hp1 : p ≤ 1) (hρ : 0 ≤ ρ) (hq : q ≤ 1 / 10) :
    q < 1 / (p - ε) + ρ := by
  have h1 : 1 ≤ 1 / (p - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  linarith

theorem qstar_rises_with_lambda {x1 x2 ρ : ℝ} (hx2 : 0 < x2) (h : x2 < x1) : 1 / x1 + ρ < 1 / x2 + ρ := by
  have : 1 / x1 < 1 / x2 := one_div_lt_one_div_of_lt hx2 h
  linarith

end Lex.JointCrimeCourts
