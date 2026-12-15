import Lex.AdmissionPremises

open Finset Set Filter

namespace EvidenceBreakpoint

open Lex ModelCertify Admission

variable {Θ : Type*}

def Adm (L : Θ → ℝ) (M α : ℝ) : Set Θ := {θ | α * M ≤ L θ}

def AdmPost (π L : Θ → ℝ) (M α : ℝ) : Set Θ := Adm (fun θ => π θ * L θ) M α

theorem adm_anti {L : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M) {α α' : ℝ} (h : α ≤ α') : Adm L M α' ⊆ Adm L M α :=
  fun _ hθ => le_trans (mul_le_mul_of_nonneg_right h hM) hθ

theorem best_mem {L : Θ → ℝ} {M α : ℝ} (hM : 0 ≤ M) (hα : α ≤ 1) {θ : Θ} (hθ : L θ = M) : θ ∈ Adm L M α := by
  show α * M ≤ L θ
  rw [hθ]
  exact mul_le_of_le_one_left hM hα

theorem weakOn_level_mono {L : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M) {α α' : ℝ} (h : α ≤ α')
    {a b : Θ → (ℝ → ℝ) → ℝ} (hw : WeakOn (Adm L M α) a b) : WeakOn (Adm L M α') a b :=
  hw.mono (adm_anti hM h)

theorem beats_level_mono {L : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M) {θh : Θ} (hθh : L θh = M)
    {a b : Θ → (ℝ → ℝ) → ℝ} (hstr : ∃ φ, Chooser φ ∧ b θh φ < a θh φ) {α α' : ℝ} (h : α ≤ α') (hα' : α' ≤ 1)
    (hb : Beats (Adm L M α) a b) : Beats (Adm L M α') a b :=
  ⟨hb.1.mono (adm_anti hM h), θh, best_mem hM hα' hθh, hstr⟩

noncomputable def L2 : Bool → ℝ := fun θ => if θ then 1 else 1 / 2

def a2 : Bool → (ℝ → ℝ) → ℝ := fun θ φ => if θ then φ 0 else φ 1
def b2 : Bool → (ℝ → ℝ) → ℝ := fun _ φ => φ 0

theorem beats_not_monotone : Beats (Adm L2 1 (1 / 2)) a2 b2 ∧ ¬ Beats (Adm L2 1 1) a2 b2 := by
  refine ⟨⟨fun θ _ φ hφ => ?_, false, by show (1 / 2 : ℝ) * 1 ≤ L2 false; norm_num [L2], id, chooser_id,
    by norm_num [a2, b2]⟩, ?_⟩
  · cases θ
    · exact hφ.1 (by norm_num)
    · exact le_rfl
  · rintro ⟨-, θ, hθ, φ, -, hlt⟩
    cases θ
    · exact absurd hθ (by show ¬ (1 : ℝ) * 1 ≤ L2 false; norm_num [L2])
    · exact lt_irrefl _ hlt

def Against (a b : Θ → (ℝ → ℝ) → ℝ) : Set Θ := {θ | ∃ φ, Chooser φ ∧ a θ φ < b θ φ}

theorem weakOn_adm_iff {L : Θ → ℝ} {M α : ℝ} {a b : Θ → (ℝ → ℝ) → ℝ} :
    WeakOn (Adm L M α) a b ↔ ∀ θ ∈ Against a b, L θ < α * M := by
  constructor
  · rintro hw θ ⟨φ, hφ, hlt⟩
    by_contra hc
    push Not at hc
    exact absurd (hw θ hc φ hφ) (not_le.2 hlt)
  · intro h θ hθ φ hφ
    by_contra hc
    push Not at hc
    exact absurd (show α * M ≤ L θ from hθ) (not_le.2 (h θ ⟨φ, hφ, hc⟩))

theorem beats_adm_iff {L : Θ → ℝ} {M : ℝ} (hM : 0 < M) {θh : Θ} (hθh : L θh = M)
    {a b : Θ → (ℝ → ℝ) → ℝ} (hstr : ∃ φ, Chooser φ ∧ b θh φ < a θh φ) {α : ℝ} (hα : α ≤ 1) :
    Beats (Adm L M α) a b ↔ ∀ θ ∈ Against a b, L θ / M < α := by
  constructor
  · intro hb θ hθ
    rw [div_lt_iff₀ hM]
    exact weakOn_adm_iff.1 hb.1 θ hθ
  · intro h
    refine ⟨weakOn_adm_iff.2 fun θ hθ => (div_lt_iff₀ hM).1 (h θ hθ), θh, best_mem hM.le hα hθh, hstr⟩

def HoldsSet (L : Θ → ℝ) (M : ℝ) (a b : Θ → (ℝ → ℝ) → ℝ) : Set ℝ :=
  {α | 0 < α ∧ α ≤ 1 ∧ Beats (Adm L M α) a b}

noncomputable def breakpoint (L : Θ → ℝ) (M : ℝ) (a b : Θ → (ℝ → ℝ) → ℝ) : ℝ := sInf (HoldsSet L M a b)

theorem holds_above_breakpoint {L : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M) {θh : Θ} (hθh : L θh = M)
    {a b : Θ → (ℝ → ℝ) → ℝ} (hstr : ∃ φ, Chooser φ ∧ b θh φ < a θh φ) (hne : (HoldsSet L M a b).Nonempty)
    {α : ℝ} (hα : breakpoint L M a b < α) (hα1 : α ≤ 1) : Beats (Adm L M α) a b := by
  obtain ⟨α₀, ⟨-, -, hb⟩, hlt⟩ := exists_lt_of_csInf_lt hne hα
  exact beats_level_mono hM hθh hstr hlt.le hα1 hb

theorem breakpoint_le {L : Θ → ℝ} {M : ℝ} {a b : Θ → (ℝ → ℝ) → ℝ} {α : ℝ} (h : α ∈ HoldsSet L M a b) :
    breakpoint L M a b ≤ α :=
  csInf_le ⟨0, fun _ hx => hx.1.le⟩ h

theorem weakOn_iff_priors {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} :
    WeakOn A a b ↔ ∀ (F : Finset Θ) (p : Θ → ℝ), (∀ θ ∈ F, θ ∈ A ∧ 0 ≤ p θ) → ∀ φ, Chooser φ →
      ∑ θ ∈ F, p θ * b θ φ ≤ ∑ θ ∈ F, p θ * a θ φ := by
  constructor
  · intro h F p hF φ hφ
    exact Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h θ (hF θ hθ).1 φ hφ) (hF θ hθ).2
  · intro h θ hθ φ hφ
    have := h {θ} (fun _ => 1) (fun θ' h' => by rw [Finset.mem_singleton.1 h']; exact ⟨hθ, zero_le_one⟩) φ hφ
    simpa using this

theorem beats_iff_priors {A : Set Θ} {a b : Θ → (ℝ → ℝ) → ℝ} :
    Beats A a b ↔ (∀ (F : Finset Θ) (p : Θ → ℝ), (∀ θ ∈ F, θ ∈ A ∧ 0 ≤ p θ) → ∀ φ, Chooser φ →
      ∑ θ ∈ F, p θ * b θ φ ≤ ∑ θ ∈ F, p θ * a θ φ) ∧
      ∃ (F : Finset Θ) (p : Θ → ℝ), (∀ θ ∈ F, θ ∈ A ∧ 0 ≤ p θ) ∧ ∃ φ, Chooser φ ∧
        ∑ θ ∈ F, p θ * b θ φ < ∑ θ ∈ F, p θ * a θ φ := by
  rw [Beats, weakOn_iff_priors]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, φ, hφ, hlt⟩
    refine ⟨{θ}, fun _ => 1, fun θ' h' => by rw [Finset.mem_singleton.1 h']; exact ⟨hθ, zero_le_one⟩, φ, hφ, ?_⟩
    simpa using hlt
  · rintro ⟨F, p, hF, φ, hφ, hlt⟩
    obtain ⟨θ, hθ, h⟩ := Finset.exists_lt_of_sum_lt hlt
    exact ⟨θ, (hF θ hθ).1, φ, hφ, lt_of_mul_lt_mul_left h (hF θ hθ).2⟩

section Merging

variable {k : ℕ}

noncomputable def lik (p : Fin k → ℝ) (n : ℕ) (ω : Fin n → Fin k) : ℝ := ∏ i, p (ω i)

noncomputable def bc (p q : Fin k → ℝ) : ℝ := ∑ x, Real.sqrt (p x * q x)

theorem lik_nonneg {p : Fin k → ℝ} (hp : ∀ x, 0 < p x) (n : ℕ) (ω : Fin n → Fin k) : 0 ≤ lik p n ω :=
  Finset.prod_nonneg fun i _ => (hp (ω i)).le

theorem lik_pos {p : Fin k → ℝ} (hp : ∀ x, 0 < p x) (n : ℕ) (ω : Fin n → Fin k) : 0 < lik p n ω :=
  Finset.prod_pos fun i _ => hp (ω i)

theorem bc_nonneg (p q : Fin k → ℝ) : 0 ≤ bc p q := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem sqrt_mul_le_avg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Real.sqrt (u * v) ≤ (u + v) / 2 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (u - v)]

theorem sqrt_mul_lt_avg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v) : Real.sqrt (u * v) < (u + v) / 2 := by
  have huv : 0 < u + v := by
    by_contra h
    push Not at h
    exact hne (by linarith)
  have hsq : 0 < (u - v) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

theorem bc_lt_one {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (sp : ∑ x, p x = 1)
    (sq : ∑ x, q x = 1) (hne : p ≠ q) : bc p q < 1 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have h1 : bc p q < ∑ y, (p y + q y) / 2 :=
    Finset.sum_lt_sum (fun y _ => sqrt_mul_le_avg (hp y).le (hq y).le)
      ⟨x, Finset.mem_univ x, sqrt_mul_lt_avg (hp x).le (hq x).le hx⟩
  have h2 : ∑ y, (p y + q y) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, sp, sq]
    norm_num
  linarith

noncomputable def rho (p q : Fin k → ℝ) (n : ℕ) (ω : Fin n → Fin k) : ℝ := ∏ i, Real.sqrt (p (ω i) * q (ω i))

theorem rho_nonneg (p q : Fin k → ℝ) (n : ℕ) (ω : Fin n → Fin k) : 0 ≤ rho p q n ω :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

theorem sum_rho (p q : Fin k → ℝ) (n : ℕ) : ∑ ω : Fin n → Fin k, rho p q n ω = bc p q ^ n := by
  unfold bc rho
  rw [Fintype.sum_pow]

theorem rho_eq {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (n : ℕ) (ω : Fin n → Fin k) :
    rho p q n ω = Real.sqrt (lik p n ω * lik q n ω) := by
  have hsq : rho p q n ω ^ 2 = lik p n ω * lik q n ω := by
    unfold rho lik
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hp (ω i)).le (hq (ω i)).le)
  rw [← hsq, Real.sqrt_sq (rho_nonneg p q n ω)]

theorem false_admitted_le {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (n : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Fin k => α * lik q n ω ≤ lik p n ω), lik q n ω ≤
      bc p q ^ n / Real.sqrt α := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  rw [← sum_rho, Finset.sum_div]
  refine (Finset.sum_le_sum fun ω hω => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun ω _ _ => div_nonneg (rho_nonneg p q n ω) hs.le)
  have hω' := (Finset.mem_filter.1 hω).2
  rw [le_div_iff₀ hs, rho_eq hp hq]
  refine Real.le_sqrt_of_sq_le ?_
  have hq0 := lik_nonneg hq n ω
  rw [mul_pow, Real.sq_sqrt hα.le]
  nlinarith

theorem false_admitted_eventually {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) (hne : p ≠ q) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∑ ω ∈ univ.filter (fun ω : Fin n → Fin k => α * lik q n ω ≤ lik p n ω), lik q n ω < ε := by
  have ht : Tendsto (fun n : ℕ => bc p q ^ n / Real.sqrt α) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (bc_nonneg p q) (bc_lt_one hp hq sp sq hne)).div_const
      (Real.sqrt α)
  exact ((tendsto_order.1 ht).2 ε hε).mono fun n hn => lt_of_le_of_lt (false_admitted_le hp hq n hα) hn

theorem posterior_merges {p q : Fin k → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (n : ℕ) {K ε πp πq : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (hπq : 0 < πq) (hπ : πp ≤ K * πq) :
    ∑ ω ∈ univ.filter (fun ω : Fin n → Fin k => ε * (πq * lik q n ω) ≤ πp * lik p n ω), lik q n ω ≤
      bc p q ^ n / Real.sqrt (ε / K) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => lik_nonneg hq n ω)
    (false_admitted_le hp hq n (div_pos hε hK))
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  have hp0 := lik_nonneg hp n ω
  have h1 : πq * (ε * lik q n ω) ≤ πq * (K * lik p n ω) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hπq
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

end Merging

section Band

def Band (m w j : ℝ) : Set ℝ := {θ | (θ - m) ^ 2 ≤ w ^ 2 * j}

theorem band_mono {m w j j' : ℝ} (h : j ≤ j') : Band m w j ⊆ Band m w j' :=
  fun _ hθ => le_trans hθ (mul_le_mul_of_nonneg_left h (sq_nonneg w))

theorem band_sub_Iic_iff {m w j t : ℝ} (hj : 0 ≤ j) (hmt : m ≤ t) : Band m w j ⊆ Iic t ↔ w ^ 2 * j ≤ (t - m) ^ 2 :=
  Chooser.sqBand_sub_Iic_iff (mul_nonneg (sq_nonneg w) hj) hmt

end Band

section Torture

open AdmissionPremises

theorem weak_of_le_two {θ : ℝ} (hθ : θ ≤ 2) {φ : ℝ → ℝ} (hφ : Chooser φ) : permit θ φ ≤ ban θ φ := by
  have h := Chooser.two_point_spread hφ (a := -2) (b := -1) (c := 0) (d := -1 + θ) (by norm_num) (by norm_num)
    (by linarith)
  simp only [AdmissionPremises.permit, AdmissionPremises.ban, Admission.affineLot, Fin.sum_univ_two]
  norm_num
  linarith

theorem permit_id (θ : ℝ) : permit θ id = (θ - 3) / 2 := by
  simp [permit, affineLot, Fin.sum_univ_two]; ring

theorem ban_id (θ : ℝ) : ban θ id = -1 / 2 := by
  simp [ban, affineLot, Fin.sum_univ_two]; norm_num

theorem cautious_strict (θ : ℝ) : permit θ (fun x => min x (-1)) < ban θ (fun x => min x (-1)) := by
  exact Chooser.cautious_lt_of_low_high (S := (Finset.univ : Finset (Fin 2))) (p := ![1 / 2, 1 / 2])
    (u := fun i => ![-2, -1] i + ![0, 1] i * θ) (v := fun i => ![0, -1] i + ![0, 0] i * θ) (d := -1)
    (fun i _ => by fin_cases i <;> norm_num) (Finset.mem_univ 0) (by norm_num) (by norm_num)
    (fun i _ => by fin_cases i <;> norm_num)

theorem ban_beats_iff {A : Set ℝ} (hne : A.Nonempty) : Beats A ban permit ↔ A ⊆ Iic 2 := by
  constructor
  · rintro ⟨hw, -⟩ θ hθ
    have := hw θ hθ id chooser_id
    rw [permit_id, ban_id] at this
    show θ ≤ 2
    linarith
  · intro hA
    obtain ⟨θ₀, h₀⟩ := hne
    exact ⟨fun θ hθ φ hφ => weak_of_le_two (hA hθ) hφ, θ₀, h₀, _, chooser_min (-1), cautious_strict θ₀⟩

theorem torture_band_iff {j : ℝ} (hj : 0 ≤ j) : Beats (Band (1 / 2) 1 j) ban permit ↔ j ≤ 9 / 4 := by
  have hne : (Band (1 / 2) 1 j).Nonempty := ⟨1 / 2, by show ((1 : ℝ) / 2 - 1 / 2) ^ 2 ≤ 1 ^ 2 * j; simp [hj]⟩
  rw [ban_beats_iff hne, band_sub_Iic_iff hj (by norm_num)]
  constructor <;> intro h <;> nlinarith

theorem torture_reference : Beats (Band (1 / 2) 1 1) ban permit := (torture_band_iff zero_le_one).2 (by norm_num)

end Torture

section CareErrors

noncomputable def binLik (N e : ℕ) (ε : ℝ) : ℝ := ε ^ e * (1 - ε) ^ (N - e)

theorem binLik_zero {N e : ℕ} (he : 1 ≤ e) : binLik N e 0 = 0 := by
  simp [binLik, zero_pow (by omega : e ≠ 0)]

theorem zero_not_admitted {N e : ℕ} (he : 1 ≤ e) {M α : ℝ} (hM : 0 < M) (hα : 0 < α) :
    (0 : ℝ) ∉ Adm (binLik N e) M α := by
  intro h
  have : α * M ≤ binLik N e 0 := h
  rw [binLik_zero he] at this
  nlinarith [mul_pos hα hM]

theorem admitted_pos {N e : ℕ} (he : 1 ≤ e) {M α : ℝ} (hM : 0 < M) (hα : 0 < α) {ε : ℝ}
    (h : ε ∈ Adm (binLik N e) M α) (h0 : 0 ≤ ε) : 0 < ε := by
  rcases eq_or_lt_of_le h0 with h' | h'
  · exact absurd (h' ▸ h) (zero_not_admitted he hM hα)
  · exact h'

end CareErrors

end EvidenceBreakpoint
