import Lex.PartialResponse
import Lex.LastBestPeriod
import Lex.CostsAndCover
import Lex.CoreAPG

namespace Lex.StandardsTermsAndCosts

open Finset

section Standard

variable {A B : Set ℝ} {p t G L M : ℝ}

open Classical in

noncomputable def kept (A B : Set ℝ) (p t : ℝ) : ℝ := (1 - p) * (if t ∈ A then t else 0) + p * (if t ∈ B then t else 0)

theorem three_candidates (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : IsGreatest A G) (hL : IsGreatest B L) (hM : IsGreatest (A ∩ B) M)
    (hG0 : 0 ≤ G) (t : ℝ) : kept A B p t ≤ max ((1 - p) * G) (max (p * L) M) := by
  have hp : 0 ≤ 1 - p := by linarith
  unfold kept
  split_ifs with h1 h2 h2
  · exact le_max_of_le_right (le_max_of_le_right (by linarith [hM.2 ⟨h1, h2⟩]))
  · exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left (hG.2 h1) hp])
  · exact le_max_of_le_right (le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left (hL.2 h2) hp0]))
  · exact le_max_of_le_left (by linarith [mul_nonneg hp hG0])

theorem best_standard (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : IsGreatest A G) (hL : IsGreatest B L) (hM : IsGreatest (A ∩ B) M)
    (hG0 : 0 ≤ G) (hL0 : 0 ≤ L) :
    (∀ t, kept A B p t ≤ kept A B p G) ∨ (∀ t, kept A B p t ≤ kept A B p L) ∨ ∀ t, kept A B p t ≤ kept A B p M := by
  have hp : 0 ≤ 1 - p := by linarith
  have h := three_candidates hp0 hp1 hG hL hM hG0
  have g1 : (1 - p) * G ≤ kept A B p G := by
    unfold kept; rw [ite_eq_left hG.1]
    split_ifs
    · linarith [mul_nonneg hp0 hG0]
    · linarith
  have g2 : p * L ≤ kept A B p L := by
    unfold kept; rw [ite_eq_left hL.1]
    split_ifs
    · linarith [mul_nonneg hp hL0]
    · linarith
  have g3 : M ≤ kept A B p M := by unfold kept; rw [ite_eq_left hM.1.1, ite_eq_left hM.1.2]; linarith
  rcases le_total (max (p * L) M) ((1 - p) * G) with e | e
  · exact Or.inl fun t => (h t).trans ((max_eq_left e).le.trans g1)
  · rcases le_total M (p * L) with e' | e'
    · exact Or.inr (Or.inl fun t => (h t).trans (((max_eq_right e).trans (max_eq_left e')).le.trans g2))
    · exact Or.inr (Or.inr fun t => (h t).trans (((max_eq_right e).trans (max_eq_right e')).le.trans g3))

theorem loss_of_curves {μ X V : ℝ} (hμ : 0 ≤ μ) (a b : ℝ → ℝ) (t : ℝ) :
    PartialResponse.loss p μ X V (a t) (b t) (X - t) = X - kept {t | t ≤ a t * V} {t | t ≤ b t * V / (1 + μ)} p t := by
  rw [PartialResponse.loss_eq hμ]
  simp only [kept, Set.mem_ofPred_eq]

end Standard

section Period

open BandsPeriods

theorem end_strict {f : ℕ → ℝ} {T : ℕ} (hT : ∀ M, T < M → ∑ t ∈ Ico T M, f t < 0)
    (hmin : ∀ M < T, ∃ N, M ≤ N ∧ 0 < ∑ t ∈ Ico M N, f t) {M : ℕ} (hM : M ≠ T) : V f M < V f T := by
  rcases lt_or_gt_of_ne hM with h | h
  · refine (LastBestPeriod.end_is_best (fun N hN => ?_) hmin).2 M h
    rcases hN.eq_or_lt with e | h'
    · subst e; simp
    · exact (hT N h').le
  · rw [V_add h.le]; linarith [hT M h]

variable {ι : Type*} {f : ι → ℕ → ℝ} {T : ℕ}

def Left (f : ι → ℕ → ℝ) (T : ℕ) : Prop := ¬ ∃ M, (∀ m, V (f m) T ≤ V (f m) M) ∧ ∃ m, V (f m) T < V (f m) M

theorem end_left (m : ι) (hT : ∀ M, T < M → ∑ t ∈ Ico T M, f m t < 0)
    (hmin : ∀ M < T, ∃ N, M ≤ N ∧ 0 < ∑ t ∈ Ico M N, f m t) : Left f T := by
  rintro ⟨M, h1, m', h2⟩
  by_cases e : M = T
  · subst e; exact lt_irrefl _ h2
  · exact absurd (h1 m) (not_le.2 (end_strict hT hmin e))

theorem one_model [Unique ι] (hT : ∀ M, T < M → ∑ t ∈ Ico T M, f default t < 0)
    (hmin : ∀ M < T, ∃ N, M ≤ N ∧ 0 < ∑ t ∈ Ico M N, f default t) (M : ℕ) : Left f M ↔ M = T := by
  refine ⟨fun h => ?_, fun h => h ▸ end_left default hT hmin⟩
  by_contra hn
  have h1 := end_strict hT hmin hn
  exact h ⟨T, fun m => by rw [Unique.eq_default m]; exact h1.le, default, h1⟩

end Period

section Contest

variable {θ p q c Δ : ℝ}

noncomputable def sponsor (θ p q c Δ : ℝ) : ℝ := p * (θ * (Δ - c / q) + (c / q - c)) - (1 - p) * c

theorem sponsor_eq (θ p q c Δ : ℝ) : sponsor θ p q c Δ = θ * (p * Δ) - c * (1 - p / q * (1 - θ)) := by
  unfold sponsor; ring

theorem run_iff (hθ : 0 < θ) : 0 < sponsor θ p q c Δ ↔ c * (1 - p / q * (1 - θ)) / θ < p * Δ := by
  rw [sponsor_eq, sub_pos, div_lt_iff₀ hθ, mul_comm θ]

theorem run_worth (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hc : 0 ≤ c) (h : 0 < sponsor θ p q c Δ) : c < p * Δ := by
  have h1 : p / q ≤ 1 := div_le_one_of_le₀ hpq (hp.trans hpq)
  rw [sponsor_eq] at h
  have h2 : c * θ ≤ c * (1 - p / q * (1 - θ)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - θ)]) hc
  by_contra hn
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hn) hθ.le]

theorem none_lost (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ c)
    (h : 0 < sponsor θ p 1 c Δ) : 0 < sponsor θ p q c Δ ∧ c / q < Δ := by
  have h0 := run_worth hθ hθ1 hp (hpq.trans hq1) hc h
  have hΔ : 0 < Δ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hp (not_lt.1 hn)]
  refine ⟨?_, (div_lt_iff₀ hq).2 (by nlinarith [mul_le_mul_of_nonneg_right hpq hΔ.le])⟩
  rw [sponsor_eq] at h ⊢
  have h1 : p / 1 ≤ p / q := div_le_div_of_nonneg_left hp hq hq1
  nlinarith [mul_nonneg hc (mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 1 - θ))]

theorem sponsor_bare : sponsor θ p 1 c Δ = p * (θ * (Δ - c)) - (1 - p) * c := by unfold sponsor; ring

end Contest

section Duty

open Contract

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {without duty : C.Law} {r : C.State → W.Being → ℝ} {c : W.Being → ℝ}

theorem conductPart_sub (w : C.State → W.Being → ℝ) (c : W.Being → ℝ) (s : C.State) (b : W.Being) :
    C.conductPart (fun s b => w s b - c b) s b = C.conductPart w s b - c b := by
  have h := (classWeight_pos (C := C) s).ne'
  rw [conductPart_eq, conductPart_eq]
  have e : C.classSum (fun x => w x b - c b) s = C.classSum (fun x => w x b) s - C.classWeight s * c b := by
    unfold Contract.classSum Contract.classWeight
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [e, sub_div, mul_div_cancel_left₀ _ h]

theorem duty_beaten [Nonempty C.State] (hcap : ∀ b, cap b → ∀ s, C.welfare duty s b = C.welfare without s b - c b + r s b)
    (fair : ∀ b, cap b → ∀ s, C.classSum (fun x => r x b) s = 0) (hc : ∀ b, cap b → 0 ≤ c b)
    (hout : ∀ b, ¬ cap b → ∀ s, C.welfare duty s b ≤ C.welfare without s b) (hs : ∃ b, cap b ∧ 0 < c b) :
    C.SuperiorAPG cap without duty := by
  have key : ∀ b, cap b → ∀ s, C.conductPart (C.welfare duty) s b = C.conductPart (C.welfare without) s b - c b := fun b hb s => by
    rw [← conductPart_sub, conductPart_add_nature (w := fun s b => C.welfare without s b - c b) (r := fun x => r x b) (hcap b hb) (fair b hb)]
  refine superiorP_of_le (w := C.apgProfile cap (C.welfare without)) (w' := C.apgProfile cap (C.welfare duty)) (fun s b => ?_) ?_
  · unfold Contract.apgProfile
    by_cases hb : cap b
    · simp only [hb, ite_true]; rw [key b hb]; linarith [hc b hb]
    · simp only [hb, ite_false]; exact hout b hb s
  · obtain ⟨b, hb, hpos⟩ := hs
    obtain ⟨s⟩ : Nonempty C.State := inferInstance
    refine ⟨s, b, ?_⟩
    unfold Contract.apgProfile
    simp only [hb, ite_true]; rw [key b hb]; linarith

theorem duty_not_justified [Nonempty C.State] (hf : without ∈ C.feasible)
    (hcap : ∀ b, cap b → ∀ s, C.welfare duty s b = C.welfare without s b - c b + r s b)
    (fair : ∀ b, cap b → ∀ s, C.classSum (fun x => r x b) s = 0) (hc : ∀ b, cap b → 0 ≤ c b)
    (hout : ∀ b, ¬ cap b → ∀ s, C.welfare duty s b ≤ C.welfare without s b) (hs : ∃ b, cap b ∧ 0 < c b) :
    ¬ C.JustifiedAPG cap duty := fun h => h.2 without hf (duty_beaten hcap fair hc hout hs)

end Duty

end Lex.StandardsTermsAndCosts
