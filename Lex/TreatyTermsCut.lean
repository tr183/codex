import Lex.BenchmarkGapsII

namespace Lex.TreatyTermsCut

open Finset Filter Topology BenchmarkGapsII

variable {J : Type*} [Fintype J] [DecidableEq J]

def cut (xs : J → ℝ) (j : J) (d : ℝ) : J → ℝ := fun i => xs i - if i = j then d else 0

noncomputable def slope (a p : ℝ) (m θ xs : J → ℝ) (j i : J) : ℝ :=
  m j * (((if i = j then 1 else 0) - m i) * (a - worldTerm m xs) + p * ((if i = j then 1 else 0) - θ i))

noncomputable def bend (m e : J → ℝ) (j i : J) : ℝ := m i * m j ^ 2 / 2 + if i = j then m i * e i / 2 else 0

theorem world_cut (m xs : J → ℝ) (j : J) (d : ℝ) : worldTerm m (cut xs j d) = worldTerm m xs - d * m j := by
  unfold worldTerm cut
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem polW_cut {a p : ℝ} {m e θ xs : J → ℝ} (h : Opt a m e xs) (j i : J) (d : ℝ) :
    polW a p m e θ (cut xs j d) i = polW a p m e θ xs i + d * slope a p m θ xs j i - d ^ 2 * bend m e j i := by
  unfold polW slope bend IPII.benefit
  rw [world_cut]
  unfold cut
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    linear_combination (m i * d) * h i
  · simp only [hij, ite_false]
    ring

theorem slope_sum {a p : ℝ} {m θ xs : J → ℝ} (hm : ∑ i, m i = 1) (hθ : ∑ i, θ i = 1) (j : J) : ∑ i, slope a p m θ xs j i = 0 := by
  unfold slope
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hm, hθ, Finset.sum_ite_eq' Finset.univ j]
  simp

theorem slope_losers {a p : ℝ} {m θ xs : J → ℝ} (hm : ∑ i, m i = 1) (hθ : ∑ i, θ i = 1) (hm0 : ∀ i, 0 ≤ m i) (hθ0 : ∀ i, 0 ≤ θ i) (hp : 0 ≤ p) (hX : worldTerm m xs < a) {N : Finset J} {j : J} (hj : j ∈ N) (hmj : 0 < m j)
    (hout : ∃ i ∉ N, 0 < m i) : 0 < ∑ i ∈ N, slope a p m θ xs j i := by
  have e1 : ∑ i ∈ N, m i + ∑ i ∈ Nᶜ, m i = 1 := by rw [Finset.sum_add_sum_compl, hm]
  have e2 : ∑ i ∈ N, θ i + ∑ i ∈ Nᶜ, θ i = 1 := by rw [Finset.sum_add_sum_compl, hθ]
  have h1 : 0 < ∑ i ∈ Nᶜ, m i := by
    obtain ⟨i, hi, hlt⟩ := hout
    exact Finset.sum_pos' (fun i _ => hm0 i) ⟨i, Finset.mem_compl.2 hi, hlt⟩
  have h2 : 0 ≤ ∑ i ∈ Nᶜ, θ i := Finset.sum_nonneg fun i _ => hθ0 i
  have e : ∑ i ∈ N, slope a p m θ xs j i = m j * ((∑ i ∈ Nᶜ, m i) * (a - worldTerm m xs) + p * ∑ i ∈ Nᶜ, θ i) := by
    unfold slope
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' N j, ite_eq_left hj]
    rw [show (1 : ℝ) - ∑ i ∈ N, m i = ∑ i ∈ Nᶜ, m i by linarith, show (1 : ℝ) - ∑ i ∈ N, θ i = ∑ i ∈ Nᶜ, θ i by linarith]
  rw [e]
  exact mul_pos hmj (add_pos_of_pos_of_nonneg (mul_pos h1 (sub_pos.2 hX)) (mul_nonneg hp h2))

theorem terms_below {a p lam : ℝ} {m e θ x xs t : J → ℝ} (hm : ∑ i, m i = 1) (hθ : ∑ i, θ i = 1) (h : Opt a m e xs) (hm0 : ∀ i, 0 ≤ m i) (hθ0 : ∀ i, 0 ≤ θ i) (hp : 0 ≤ p) (hX : worldTerm m xs < a) (hlam : 1 < lam)
    {N : Finset J} {j : J} (hj : j ∈ N) (hmj : 0 < m j) (hout : ∃ i ∉ N, 0 < m i) (hlose : ∀ k ∈ N, polW a p m e θ xs k < polW a p m e θ x k) (ht : ∀ i ∉ N, 0 < t i)
    (hpay : ∑ i ∈ Nᶜ, t i = lam * ∑ k ∈ N, (polW a p m e θ x k - polW a p m e θ xs k)) {D : ℝ} (hD : 0 < D) :
    ∃ d, 0 < d ∧ d < D ∧ ∃ t' : J → ℝ, (∀ i ∉ N, 0 < t' i) ∧ (∀ k ∈ N, polW a p m e θ (cut xs j d) k < polW a p m e θ x k) ∧
      ∑ i ∈ Nᶜ, t' i = lam * ∑ k ∈ N, (polW a p m e θ x k - polW a p m e θ (cut xs j d) k) ∧ ∀ i ∉ N, polW a p m e θ xs i - t i < polW a p m e θ (cut xs j d) i - t' i := by
  set s := slope a p m θ xs j with hs
  set q := bend m e j with hq
  have hA := slope_losers hm hθ hm0 hθ0 hp hX hj hmj hout
  have h0 : ∑ i ∈ N, s i + ∑ i ∈ Nᶜ, s i = 0 := by rw [Finset.sum_add_sum_compl, hs, slope_sum hm hθ]
  set A := (lam - 1) * ∑ i ∈ N, s i with hAdef
  set K := ∑ i ∈ Nᶜ, q i + lam * ∑ i ∈ N, q i with hK
  have hApos : 0 < A := mul_pos (by linarith) hA
  have hn : (0 : ℝ) < (Nᶜ.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := hout
    exact_mod_cast Finset.card_pos.2 ⟨i, Finset.mem_compl.2 hi⟩
  set n : ℝ := (Nᶜ.card : ℝ) with hndef
  have e1 : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ i, i ∉ N → 0 < t i + d * s i - d ^ 2 * q i - d * (A - K * d) / n := eventually_all.2 fun i => by
    by_cases hi : i ∈ N
    · exact Eventually.of_forall fun d hd => absurd hi hd
    · have c : Continuous fun d : ℝ => t i + d * s i - d ^ 2 * q i - d * (A - K * d) / n := by fun_prop
      exact ((c.tendsto' 0 (t i) (by simp)).eventually (eventually_gt_nhds (ht i hi))).mono fun d hd _ => hd
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ k, k ∈ N → polW a p m e θ xs k + d * s k - d ^ 2 * q k < polW a p m e θ x k := eventually_all.2 fun k => by
    by_cases hk : k ∈ N
    · have c : Continuous fun d : ℝ => polW a p m e θ xs k + d * s k - d ^ 2 * q k := by fun_prop
      exact ((c.tendsto' 0 (polW a p m e θ xs k) (by simp)).eventually (eventually_lt_nhds (hlose k hk))).mono fun d hd _ => hd
    · exact Eventually.of_forall fun d hd => absurd hd hk
  have e3 : ∀ᶠ d in 𝓝 (0 : ℝ), 0 < A - K * d := by
    have c : Continuous fun d : ℝ => A - K * d := by fun_prop
    exact (c.tendsto' 0 A (by simp)).eventually (eventually_gt_nhds hApos)
  obtain ⟨d, ⟨d1, d2, d3⟩, d4, d5⟩ := (((e1.and (e2.and e3)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and (Ioo_mem_nhdsGT hD)).exists
  have w : ∀ i, polW a p m e θ (cut xs j d) i = polW a p m e θ xs i + d * s i - d ^ 2 * q i := fun i => polW_cut h j i d
  refine ⟨d, d4, d5, fun i => t i + d * s i - d ^ 2 * q i - d * (A - K * d) / n, d1, fun k hk => by rw [w]; exact d2 k hk, ?_, fun i _ => ?_⟩
  · have l1 : ∑ i ∈ Nᶜ, (t i + d * s i - d ^ 2 * q i - d * (A - K * d) / n) = ∑ i ∈ Nᶜ, t i + d * ∑ i ∈ Nᶜ, s i - d ^ 2 * ∑ i ∈ Nᶜ, q i - d * (A - K * d) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hndef, mul_div_cancel₀ _ hn.ne']
    have l2 : ∑ k ∈ N, (polW a p m e θ x k - polW a p m e θ (cut xs j d) k) = ∑ k ∈ N, (polW a p m e θ x k - polW a p m e θ xs k) - d * ∑ k ∈ N, s k + d ^ 2 * ∑ k ∈ N, q k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [w]; ring
    rw [l1, l2, hpay, hAdef, hK]
    linear_combination d * h0
  · rw [w]
    have : 0 < d * (A - K * d) / n := div_pos (mul_pos d4 d3) hn
    linarith

theorem numbers_terms : ∃ d, 0 < d ∧ d < 1 ∧ ∃ t' : Fin 2 → ℝ,
    0 < t' 1 ∧ polW 2 (1 / 2) (fun _ => 1 / 2) (fun _ => 1) ![0, 1] (fun _ => 1) 1 - 3 / 8 < polW 2 (1 / 2) (fun _ => 1 / 2) (fun _ => 1) ![0, 1] (cut (fun _ => 1) 0 d) 1 - t' 1 := by
  obtain ⟨d, h1, h2, t', h3, -, -, h4⟩ := terms_below (J := Fin 2) (a := 2) (p := 1 / 2) (lam := 2) (m := fun _ => 1 / 2) (e := fun _ => 1) (θ := ![0, 1]) (x := ![0, 1]) (xs := fun _ => 1) (t := fun _ => 3 / 8) (N := {0}) (j := 0)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) (fun i => by norm_num [worldTerm, Fin.sum_univ_two]) (fun _ => by norm_num) (fun i => by fin_cases i <;> norm_num) (by norm_num) (by norm_num [worldTerm, Fin.sum_univ_two]) (by norm_num)
    (by decide) (by norm_num) ⟨1, by decide, by norm_num⟩ (fun k hk => by rw [Finset.mem_singleton.1 hk]; norm_num [polW, worldTerm, IPII.benefit, Fin.sum_univ_two]) (fun _ _ => by norm_num)
    (by rw [show ({0} : Finset (Fin 2))ᶜ = {1} from by decide, Finset.sum_singleton, Finset.sum_singleton]; norm_num [polW, worldTerm, IPII.benefit, Fin.sum_univ_two]) one_pos
  exact ⟨d, h1, h2, t', h3 1 (by decide), h4 1 (by decide)⟩

end Lex.TreatyTermsCut
