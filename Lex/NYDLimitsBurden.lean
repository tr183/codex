import Lex.Basic

namespace Lex.NYDLimitsBurden

def acqV (φ : ℝ → ℝ) (w K q N : ℝ) : ℝ := q * φ (w - K) + (N - q) * φ w

def convV (φ : ℝ → ℝ) (w D K ρ N : ℝ) : ℝ := φ (w - D) + ρ * φ (w - K) + (N - 1 - ρ) * φ w

theorem diff_eq (φ : ℝ → ℝ) (w D K q ρ N : ℝ) :
    acqV φ w K q N - convV φ w D K ρ N =
      (φ w - φ (w - D)) + ρ * (φ w - φ (w - K)) - q * (φ w - φ (w - K)) := by
  unfold acqV convV; ring

theorem chord_loss {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w K D : ℝ} (hK : 0 < K) (hKD : K ≤ D) :
    D * (φ w - φ (w - K)) ≤ K * (φ w - φ (w - D)) := by
  have hD : 0 < D := lt_of_lt_of_le hK hKD
  have ha : (0 : ℝ) ≤ K / D := (div_pos hK hD).le
  have hb : (0 : ℝ) ≤ 1 - K / D := by rw [sub_nonneg, div_le_one hD]; exact hKD
  have hj := hφ.2 (Set.mem_univ (w - D)) (Set.mem_univ w) ha hb (by ring)
  simp only [smul_eq_mul] at hj
  have e : K / D * (w - D) + (1 - K / D) * w = w - K := by field_simp; ring
  rw [e] at hj
  have hj' : D * (K / D * φ (w - D) + (1 - K / D) * φ w) = K * φ (w - D) + (D - K) * φ w := by
    field_simp
  have := mul_le_mul_of_nonneg_left hj hD.le
  rw [hj'] at this
  nlinarith

theorem acquit_all {φ : ℝ → ℝ} (hφ : Chooser φ) {w D K q ρ N : ℝ} (hK : 0 < K) (hKD : K ≤ D) (_hρ : 0 ≤ ρ)
    (hq : q * K ≤ D + ρ * K) : convV φ w D K ρ N ≤ acqV φ w K q N := by
  have hA : 0 ≤ φ w - φ (w - K) := sub_nonneg.2 (hφ.1 (by linarith))
  have hc := chord_loss hφ.2 (w := w) hK hKD
  have hd := diff_eq φ w D K q ρ N

  have h1 : q * K * (φ w - φ (w - K)) ≤ (D + ρ * K) * (φ w - φ (w - K)) :=
    mul_le_mul_of_nonneg_right hq hA
  have h2 : K * (q * (φ w - φ (w - K))) ≤
      K * ((φ w - φ (w - D)) + ρ * (φ w - φ (w - K))) := by nlinarith
  have h3 : q * (φ w - φ (w - K)) ≤ (φ w - φ (w - D)) + ρ * (φ w - φ (w - K)) :=
    le_of_mul_le_mul_left h2 hK
  linarith

theorem acquit_of_q_le_one {φ : ℝ → ℝ} (hφ : Chooser φ) {w D K q ρ N : ℝ} (hK : 0 < K) (hKD : K ≤ D)
    (hρ : 0 ≤ ρ) (hq : q ≤ 1) : convV φ w D K ρ N ≤ acqV φ w K q N :=
  acquit_all hφ hK hKD hρ (by nlinarith)

theorem linear_iff {w D K q ρ N : ℝ} : acqV id w K q N < convV id w D K ρ N ↔ D + ρ * K < q * K := by
  have hd := diff_eq id w D K q ρ N
  simp only [id] at hd ⊢
  constructor <;> intro h <;> nlinarith

theorem split_of_gt {w D K q ρ N : ℝ} (hK : 0 < K) (hKD : K < D) (hgt : D + ρ * K < q * K) :
    acqV id w K q N < convV id w D K ρ N ∧
      convV (fun x => min x (w - K)) w D K ρ N < acqV (fun x => min x (w - K)) w K q N := by
  refine ⟨linear_iff.2 hgt, ?_⟩
  have hd := diff_eq (fun x => min x (w - K)) w D K q ρ N
  have e1 : min (w - D) (w - K) = w - D := min_eq_left (by linarith)
  have e2 : min (w - K) (w - K) = w - K := min_self _
  have e3 : min w (w - K) = w - K := min_eq_right (by linarith)
  simp only [e1, e2, e3, sub_self, mul_zero, add_zero, sub_zero] at hd
  linarith

theorem convict_all_of_exact {w K q ρ N : ℝ} (hK : 0 < K) (hq : 1 + ρ < q) :
    (∀ φ : ℝ → ℝ, Chooser φ → acqV φ w K q N ≤ convV φ w K K ρ N) ∧
      acqV id w K q N < convV id w K K ρ N := by
  refine ⟨fun φ hφ => ?_, linear_iff.2 (by nlinarith)⟩
  have hA : 0 ≤ φ w - φ (w - K) := sub_nonneg.2 (hφ.1 (by linarith))
  have hd := diff_eq φ w K K q ρ N
  nlinarith

def ContractConvicts (w D K q ρ N : ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → acqV φ w K q N ≤ convV φ w D K ρ N) ∧
    ∃ φ : ℝ → ℝ, Chooser φ ∧ acqV φ w K q N < convV φ w D K ρ N

def Split (w D K q ρ N : ℝ) : Prop :=
  (∃ φ : ℝ → ℝ, Chooser φ ∧ convV φ w D K ρ N < acqV φ w K q N) ∧
    ∃ φ : ℝ → ℝ, Chooser φ ∧ acqV φ w K q N < convV φ w D K ρ N

def Step2Convicts (w D K q ρ N : ℝ) : Prop := acqV id w K q N < convV id w D K ρ N

def OrderConvicts (w D K q ρ N : ℝ) : Prop :=
  ContractConvicts w D K q ρ N ∨ (Split w D K q ρ N ∧ Step2Convicts w D K q ρ N)

theorem verdict_iff {w D K q ρ N : ℝ} (hK : 0 < K) (hKD : K ≤ D) (hρ : 0 ≤ ρ) :
    OrderConvicts w D K q ρ N ↔ D + ρ * K < q * K := by
  constructor
  · rintro (⟨hall, φ, hφ, hlt⟩ | ⟨_, h2⟩)
    · by_contra hn
      have hle : q * K ≤ D + ρ * K := not_lt.1 hn
      have := acquit_all hφ (w := w) (N := N) hK hKD hρ hle
      linarith
    · exact linear_iff.1 h2
  · intro hgt
    have hlin : acqV id w K q N < convV id w D K ρ N := linear_iff.2 hgt
    rcases eq_or_lt_of_le hKD with he | hlt
    · subst he
      have hq : 1 + ρ < q := by
        by_contra hn
        have : q * K ≤ (1 + ρ) * K := mul_le_mul_of_nonneg_right (not_lt.1 hn) hK.le
        nlinarith
      exact Or.inl ⟨(convict_all_of_exact (w := w) (N := N) hK hq).1, id, chooser_id, hlin⟩
    · have hs := split_of_gt (w := w) (N := N) (ρ := ρ) hK hlt hgt
      exact Or.inr ⟨⟨⟨_, chooser_min _, hs.2⟩, id, chooser_id, hs.1⟩, hlin⟩

theorem acquit_derived {w D K q ρ N : ℝ} (hK : 0 < K) (hKD : K ≤ D) (hρ : 0 ≤ ρ) (hq : q * K ≤ D + ρ * K) :
    (∀ φ : ℝ → ℝ, Chooser φ → convV φ w D K ρ N ≤ acqV φ w K q N) ∧ ¬ OrderConvicts w D K q ρ N :=
  ⟨fun _ hφ => acquit_all hφ hK hKD hρ hq, fun h => absurd ((verdict_iff hK hKD hρ).1 h) (not_lt.2 hq)⟩

theorem verdict_sized_iff {w K p q ρ N : ℝ} (hK : 0 < K) (hp : 0 < p) (hp1 : p ≤ 1) (hρ : 0 ≤ ρ) :
    OrderConvicts w (K / p) K q ρ N ↔ 1 / p + ρ < q := by
  have hKD : K ≤ K / p := by rw [le_div_iff₀ hp]; nlinarith
  rw [verdict_iff hK hKD hρ]
  have e : K / p + ρ * K = (1 / p + ρ) * K := by field_simp
  rw [e]
  exact mul_lt_mul_iff_of_pos_right hK

theorem crude_indicator_convicts {w K N : ℝ} (hK : 0 < K) : OrderConvicts w (K / (1 / 2)) K 10 0 N := by
  rw [verdict_sized_iff hK (by norm_num) (by norm_num) le_rfl]; norm_num

theorem low_band_acquits {w D K ρ N : ℝ} (hK : 0 < K) (hKD : K ≤ D) (hρ : 0 ≤ ρ) :
    ¬ OrderConvicts w D K 0.03 ρ N :=
  (acquit_derived (w := w) (N := N) hK hKD hρ (by nlinarith)).2

end Lex.NYDLimitsBurden
