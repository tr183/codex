import Lex.WelfareExclusions

open Finset Filter

namespace Lex.WelfareExclusions

section TaxRoute

theorem two_state_jensen {φ : ℝ → ℝ} (hφ : Chooser φ) {e u v y : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hm : e * u + (1 - e) * v ≤ y) : e * φ u + (1 - e) * φ v ≤ φ y :=
  (Chooser.jensen2 hφ he0 he1).trans (hφ.1 hm)

noncomputable def errorRoute (φ : ℝ → ℝ) (e t a b y ka kb r wy : ℝ) : ℝ :=
  (e * φ (a - ka - t) + (1 - e) * φ (a - ka)) + (e * φ (b - kb + t) + (1 - e) * φ (b - kb)) + wy * φ (y - r)

noncomputable def taxRoute (φ : ℝ → ℝ) (e t a b y Pa Pb Py wy : ℝ) : ℝ :=
  φ (a - Pa) + φ (b + e * t - Pb) + wy * φ (y - Py)

theorem tax_route_allPrefer {φ : ℝ → ℝ} (hφ : Chooser φ) {e t a b y ka kb r wy Pa Pb Py : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hwy : 0 ≤ wy)
    (hPa : Pa ≤ e * t + ka) (hPb : Pb ≤ kb) (hPy : Py ≤ r) :
    errorRoute φ e t a b y ka kb r wy ≤ taxRoute φ e t a b y Pa Pb Py wy := by
  unfold errorRoute taxRoute
  have h1 := two_state_jensen hφ he0 he1 (u := a - ka - t) (v := a - ka) (y := a - Pa) (by nlinarith)
  have h2 := two_state_jensen hφ he0 he1 (u := b - kb + t) (v := b - kb) (y := b + e * t - Pb) (by nlinarith)
  have h3 : wy * φ (y - r) ≤ wy * φ (y - Py) := mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) hwy
  linarith

theorem tax_shares_exist {e t ka kb r wy lam : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (hka : 0 ≤ ka) (hkb : 0 ≤ kb)
    (hr : 0 ≤ r) (hwy : 0 ≤ wy) (hlam : 1 ≤ lam) (hband : (lam - 1) * (e * t) ≤ ka + kb + wy * r) :
    ∃ Pa Pb Py : ℝ, Pa ≤ e * t + ka ∧ Pb ≤ kb ∧ Py ≤ r ∧ Pa + Pb + wy * Py = lam * (e * t) := by
  set C := e * t + ka + kb + wy * r with hC
  have het : 0 ≤ e * t := mul_nonneg he ht
  have hwr : 0 ≤ wy * r := mul_nonneg hwy hr
  have hle : lam * (e * t) ≤ C := by nlinarith
  rcases (show 0 ≤ C by linarith).eq_or_lt with h0 | hpos
  · have het0 : e * t = 0 := by linarith
    refine ⟨0, 0, 0, by linarith, hkb, hr, by rw [het0]; ring⟩
  · set θ := lam * (e * t) / C
    have hθ1 : θ ≤ 1 := (div_le_one hpos).2 hle
    have hθ0 : 0 ≤ θ := div_nonneg (by nlinarith) hpos.le
    refine ⟨θ * (e * t + ka), θ * kb, θ * r, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · have : θ * C = lam * (e * t) := div_mul_cancel₀ _ hpos.ne'
      rw [← this, hC]; ring

theorem tax_band {e t a b y ka kb r wy lam Pa Pb Py : ℝ}
    (hbud : Pa + Pb + wy * Py = lam * (e * t)) (hout : ka + kb + wy * r < (lam - 1) * (e * t)) :
    taxRoute id e t a b y Pa Pb Py wy < errorRoute id e t a b y ka kb r wy := by
  unfold taxRoute errorRoute; simp only [id]; nlinarith

theorem induced_claims {φ : ℝ → ℝ} (hφ : Chooser φ) {e t c cd a b : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ht : 0 ≤ t) (hcd : 0 ≤ cd) (hfree : e * t = c) :
    (e * φ (a - cd - t) + (1 - e) * φ (a - cd)) + (e * φ (b - c + t) + (1 - e) * φ (b - c)) ≤ φ a + φ b := by
  have h1 := two_state_jensen hφ he0 he1 (u := a - cd - t) (v := a - cd) (y := a) (by nlinarith)
  have h2 := two_state_jensen hφ he0 he1 (u := b - c + t) (v := b - c) (y := b) (by nlinarith)
  linarith

end TaxRoute

section Endogenous

variable {ι : Type*}

theorem path_free_iff (s : Finset ι) (w f DF : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    AllPrefer s w (fun i => f i - DF i) zero ↔ ∀ i ∈ s, 0 < w i → DF i ≤ f i := by
  rw [allPrefer_lottery_iff _ _ _ hw]
  exact ⟨fun h i hi hwi => by linarith [h i hi hwi], fun h i hi hwi => by linarith [h i hi hwi]⟩

theorem self_defeating (s : Finset ι) (w f DF : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hle : ∀ i ∈ s, DF i ≤ f i) (hlt : ∃ i ∈ s, 0 < w i ∧ DF i < f i) :
    Sup s w (fun i => f i - DF i) zero := by
  refine ⟨(path_free_iff s w f DF hw).2 fun i hi _ => hle i hi, id, chooser_id, ?_⟩
  unfold val zero
  apply Finset.sum_lt_sum
  · intro i hi; simp only [id, mul_zero]; exact mul_nonneg (hw i hi) (by linarith [hle i hi])
  · obtain ⟨i, hi, hwi, h⟩ := hlt
    exact ⟨i, hi, by simp only [id, mul_zero]; exact mul_pos hwi (by linarith)⟩

theorem self_defeating_two :
    let P0 : Disap (Fin 2) := ⟨Finset.univ, fun _ => 1, fun _ => 1, fun _ => 2,
      fun _ _ => zero_le_one, fun _ => zero_le_one, fun _ => zero_le_two⟩
    Sup P0.s P0.w zero P0.counted ∧
      Sup (Finset.univ : Finset (Fin 2)) (fun _ => 1) (fun _ => (1 : ℝ) - 1 / 2) zero := by
  intro P0
  refine ⟨P0.sen (fun _ _ => by norm_num [P0]) ⟨0, Finset.mem_univ _, by norm_num [P0]⟩, ?_⟩
  exact self_defeating Finset.univ (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) (fun _ _ => zero_le_one)
    (fun _ _ => by norm_num) ⟨0, Finset.mem_univ _, by norm_num, by norm_num⟩

theorem longrun_positive (D : ℕ → ℝ) (f Dinf : ℝ) (T₀ : ℕ) (hinf : Dinf < f) (htail : ∀ n, T₀ ≤ n → D n = Dinf) :
    ∀ᶠ T in atTop, 0 < ∑ n ∈ Finset.range T, (f - D n) := by
  set S := ∑ n ∈ Finset.range T₀, (f - D n)
  obtain ⟨N, hN⟩ := exists_nat_gt (-S / (f - Dinf))
  have hd : 0 < f - Dinf := by linarith
  rw [eventually_atTop]
  refine ⟨T₀ + N, fun T hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [show T₀ + N + k = T₀ + (N + k) by ring, Finset.sum_range_add]
  have htl : ∑ x ∈ Finset.range (N + k), (f - D (T₀ + x)) = ((N + k : ℕ) : ℝ) * (f - Dinf) := by
    rw [Finset.sum_congr rfl fun x _ => by rw [htail (T₀ + x) (by omega)]]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [htl]
  have h1 : -S < (N : ℝ) * (f - Dinf) := by rwa [div_lt_iff₀ hd] at hN
  have h2 : (N : ℝ) * (f - Dinf) ≤ ((N + k : ℕ) : ℝ) * (f - Dinf) := by
    apply mul_le_mul_of_nonneg_right _ hd.le; push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith

theorem compensated_superior (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {lam Def Sur : ℝ}
    (hSur : 0 < Sur) (hcov : lam * Def ≤ Sur) (hDef : 0 ≤ Def) (hlam : 0 ≤ lam) :
    let θ := lam * Def / Sur
    AllPrefer s w (fun i => if x i < 0 then 0 else (1 - θ) * x i) zero ∧
      ((lam * Def < Sur) → (∃ i ∈ s, 0 < w i ∧ 0 < x i) →
        Sup s w (fun i => if x i < 0 then 0 else (1 - θ) * x i) zero) := by
  intro θ
  have hθ1 : θ ≤ 1 := (div_le_one hSur).2 hcov
  have hnn : ∀ i, 0 ≤ (if x i < 0 then 0 else (1 - θ) * x i) := fun i => by
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (by linarith) (not_lt.1 h)
  have hall : AllPrefer s w (fun i => if x i < 0 then 0 else (1 - θ) * x i) zero :=
    (allPrefer_lottery_iff _ _ _ hw).2 fun i _ _ => hnn i
  refine ⟨hall, fun hstrict hpos => ⟨hall, id, chooser_id, ?_⟩⟩
  have hθ : θ < 1 := (div_lt_one hSur).2 hstrict
  unfold val zero
  apply Finset.sum_lt_sum
  · intro i hi; simp only [id, mul_zero]; exact mul_nonneg (hw i hi) (hnn i)
  · obtain ⟨i, hi, hwi, hxi⟩ := hpos
    refine ⟨i, hi, ?_⟩
    simp only [id, mul_zero, if_neg (not_lt.2 hxi.le)]
    exact mul_pos hwi (mul_pos (by linarith) hxi)

theorem compensated_budget {lam Def Sur : ℝ} (hSur : 0 < Sur) : (lam * Def / Sur) * Sur = lam * Def :=
  div_mul_cancel₀ _ hSur.ne'

theorem compensated_claims {lam Def Defc Sur : ℝ} (hlam : 0 ≤ lam) (hc : Def ≤ Defc) (h : lam * Defc ≤ Sur) :
    lam * Def ≤ Sur := le_trans (mul_le_mul_of_nonneg_left hc hlam) h

end Endogenous

section Spite

variable {ι : Type*} [DecidableEq ι]

theorem invited_lowers (A B : Finset ι) (w g h c : ι → ℝ) (hAB : A ⊆ B) (hw : ∀ i ∈ B, 0 ≤ w i)
    (hadd : ∀ i ∈ B, i ∉ A → g i < h i + c i) :
    ∑ i ∈ B, w i * (g i - (h i + c i)) ≤ ∑ i ∈ A, w i * (g i - (h i + c i)) := by
  rw [← Finset.sum_sdiff hAB]
  have : ∑ i ∈ B \ A, w i * (g i - (h i + c i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    rw [Finset.mem_sdiff] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (hw i hi.1) (by linarith [hadd i hi.1 hi.2])
  linarith

end Spite

end Lex.WelfareExclusions
