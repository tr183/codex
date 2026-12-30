import Lex.EvenDivision

namespace Lex.CopyDivision

open Finset FiniteLots EvenDivision
open Contract hiding bad

variable {k : ℕ} {P : Finset (Fin k) → ℝ} {σ τ : Fin k → ℝ} {H : ℝ → ℝ} {g p A : ℝ}

theorem bad_univ : bad σ univ = ∑ i, σ i := rfl

theorem sum_even (hk : 0 < k) : ∑ i, even σ i = ∑ i, σ i := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [even, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem mean_bad (hm : ∀ i, ∑ S : Finset (Fin k), (if i ∈ S then P S else 0) = p) :
    ∑ S, P S * bad σ S = p * ∑ i, σ i := by
  classical
  have h1 : ∀ S : Finset (Fin k), P S * bad σ S = ∑ i, σ i * (if i ∈ S then P S else 0) := fun S => by
    unfold bad
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, mul_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, hm i, mul_comm]

theorem chance_same (hE : Exchangeable P) (i j : Fin k) :
    ∑ S : Finset (Fin k), (if i ∈ S then P S else 0) = ∑ S : Finset (Fin k), if j ∈ S then P S else 0 := by
  classical
  rw [← Equiv.sum_comp (Equiv.swap i j).finsetCongr]
  refine sum_congr rfl fun S _ => ?_
  rw [Equiv.finsetCongr_apply, hE _ S (card_map _)]
  have : i ∈ S.map (Equiv.swap i j).toEmbedding ↔ j ∈ S := by
    rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
  simp only [this]

theorem part_le (hH : ConcaveOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0) (hA : 0 < A) {z : ℝ} (hz : 0 ≤ z) (hzA : z ≤ A) :
    z / A * H A ≤ H z := by
  have := hH.2 (Set.mem_Ici.2 hA.le) (Set.mem_Ici.2 le_rfl) (div_nonneg hz hA.le)
    (sub_nonneg.2 ((div_le_one hA).2 hzA)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at this
  rwa [div_mul_cancel₀ _ hA.ne'] at this

theorem part_lt (hH : StrictConcaveOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0) (hA : 0 < A) {z : ℝ} (hz : 0 < z) (hzA : z < A) :
    z / A * H A < H z := by
  have := hH.2 (Set.mem_Ici.2 hA.le) (Set.mem_Ici.2 le_rfl) hA.ne' (div_pos hz hA)
    (sub_pos.2 ((div_lt_one hA).2 hzA)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at this
  rwa [div_mul_cancel₀ _ hA.ne'] at this

theorem parts_sum (hm : ∀ i, ∑ S : Finset (Fin k), (if i ∈ S then P S else 0) = p) (hA : 0 < ∑ i, σ i) (y : ℝ) :
    ∑ S, P S * (bad σ S / (∑ i, σ i) * y) = p * y := by
  rw [show ∑ S, P S * (bad σ S / (∑ i, σ i) * y) = (∑ S, P S * bad σ S) * (y / ∑ i, σ i) by
    rw [sum_mul]; exact sum_congr rfl fun S _ => by ring, mean_bad hm]
  field_simp

theorem whole_least_harm (hP : ∀ S, 0 ≤ P S) (hm : ∀ i, ∑ S : Finset (Fin k), (if i ∈ S then P S else 0) = p)
    (hH : ConcaveOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0) (hσ : ∀ i, 0 ≤ σ i) (hA : 0 < ∑ i, σ i) :
    p * H (∑ i, σ i) ≤ ∑ S, P S * H (bad σ S) := by
  rw [← parts_sum hm hA]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (part_le hH h0 hA (bad_nonneg hσ S) (sum_le_univ_sum_of_nonneg hσ)) (hP S)

theorem whole_less_harm (hP : ∀ S, 0 ≤ P S) (hm : ∀ i, ∑ S : Finset (Fin k), (if i ∈ S then P S else 0) = p)
    (hH : StrictConcaveOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0) (hσ : ∀ i, 0 ≤ σ i) (hA : 0 < ∑ i, σ i)
    (hs : ∃ S, 0 < P S ∧ 0 < bad σ S ∧ bad σ S < ∑ i, σ i) : p * H (∑ i, σ i) < ∑ S, P S * H (bad σ S) := by
  obtain ⟨S, h1, h2, h3⟩ := hs
  rw [← parts_sum hm hA]
  exact sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left
    (part_le hH.concaveOn h0 hA (bad_nonneg hσ S) (sum_le_univ_sum_of_nonneg hσ)) (hP S))
    ⟨S, mem_univ _, mul_lt_mul_of_pos_left (part_lt hH h0 hA h2 h3) h1⟩

def whole (i : Fin k) (A : ℝ) : Fin k → ℝ := fun j => if j = i then A else 0

theorem bad_whole (i : Fin k) (S : Finset (Fin k)) : bad (whole i A) S = if i ∈ S then A else 0 := by
  classical
  simp [bad, whole, sum_ite_eq']

theorem sum_whole (i : Fin k) : ∑ j, whole i A j = A := by
  have := bad_whole (A := A) i univ
  rwa [ite_eq_left (mem_univ i), bad_univ] at this

theorem whole_harm (hm : ∀ i, ∑ S : Finset (Fin k), (if i ∈ S then P S else 0) = p) (h0 : H 0 = 0) (i : Fin k) :
    ∑ S, P S * H (bad (whole i A) S) = p * H A := by
  rw [← hm i, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [bad_whole]
  split_ifs
  · rfl
  · rw [h0]; ring

theorem exists_worse (hE : Exchangeable P) (hσ : ∀ i, 0 ≤ σ i) (hne : σ ≠ even σ)
    (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < P S) :
    ∃ T : Finset (Fin k), T ≠ univ ∧ 0 < P T ∧ ∀ S : Finset (Fin k), S ≠ univ → 0 < P S → bad (even σ) S < bad σ T := by
  classical

  obtain ⟨S₁, h1, h2, h3⟩ := hj
  obtain ⟨S₀, hS₀, hmax⟩ := exists_max_image (univ.filter fun S : Finset (Fin k) => S ≠ univ ∧ 0 < P S) card
    ⟨S₁, mem_filter.2 ⟨mem_univ _, h2, h3⟩⟩
  obtain ⟨-, hS₀u, hS₀P⟩ := mem_filter.1 hS₀
  have hcard : 0 < S₀.card := (card_pos.2 h1).trans_le (hmax S₁ (mem_filter.2 ⟨mem_univ _, h2, h3⟩))
  obtain ⟨i₁, hi₁⟩ := card_pos.1 hcard
  obtain ⟨i₂, hi₂⟩ : ∃ i, i ∉ S₀ := by
    by_contra h; push Not at h; exact hS₀u (eq_univ_iff_forall.2 h)
  have hk : 0 < k := i₁.pos
  have hq : 0 ≤ (∑ i, σ i) / k := even_nonneg hσ i₁

  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin k), bad (even σ) S₀ < bad σ (S₀.map e.toEmbedding) := by
    by_contra hno
    push Not at hno
    have hsum := sum_perm_bad (σ := σ) S₀
    have hconst : ∑ _e : Equiv.Perm (Fin k), bad (even σ) S₀ = Fintype.card (Equiv.Perm (Fin k)) * bad (even σ) S₀ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    have hall := (sum_eq_sum_iff_of_le fun e _ => hno e).1 (hsum.trans hconst.symm)

    have hswap : ∀ e : Equiv.Perm (Fin k), σ (e i₁) = σ (e i₂) := fun e => by
      have a1 := hall e (mem_univ _)
      have a2 := hall ((Equiv.swap i₁ i₂).trans e) (mem_univ _)
      have b1 : ∀ f : Equiv.Perm (Fin k), bad σ (S₀.map f.toEmbedding) = σ (f i₁) + ∑ i ∈ S₀.erase i₁, σ (f i) := fun f => by
        unfold bad
        rw [sum_map, ← add_sum_erase _ _ hi₁]; rfl
      rw [b1] at a1 a2
      have b2 : ∑ i ∈ S₀.erase i₁, σ (((Equiv.swap i₁ i₂).trans e) i) = ∑ i ∈ S₀.erase i₁, σ (e i) :=
        sum_congr rfl fun i hi => by
          have c1 : i ≠ i₁ := ne_of_mem_erase hi
          have c2 : i ≠ i₂ := fun h => hi₂ (h ▸ mem_of_mem_erase hi)
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne c1 c2]
      rw [b2, Equiv.trans_apply, Equiv.swap_apply_left] at a2
      linarith
    refine hne (funext fun a => ?_)
    have hcon : ∀ b, σ b = σ a := fun b => by
      rcases eq_or_ne b a with rfl | hab
      · rfl
      have hi : i₁ ≠ i₂ := fun h => hi₂ (h ▸ hi₁)
      have c1 : a ≠ (Equiv.swap i₁ a) i₂ := fun h => hi ((Equiv.swap i₁ a).injective (by rw [Equiv.swap_apply_left, ← h]))
      have := hswap ((Equiv.swap i₁ a).trans (Equiv.swap ((Equiv.swap i₁ a) i₂) b))
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne c1 hab.symm] at this
      exact this.symm
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    show σ a = (∑ i, σ i) / k
    rw [sum_congr rfl fun b _ => hcon b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨S₀.map e.toEmbedding, fun h => ?_, ?_, fun S hS hPS => lt_of_le_of_lt ?_ he⟩
  · have := card_map (s := S₀) e.toEmbedding
    rw [h, card_univ, Fintype.card_fin] at this
    exact hS₀u ((card_eq_iff_eq_univ S₀).1 (by rw [Fintype.card_fin]; exact this.symm))
  · rw [hE _ S₀ (card_map _)]; exact hS₀P
  · rw [bad_even, bad_even]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax S (mem_filter.2 ⟨mem_univ _, hS, hPS⟩)) hq

theorem even_unbeaten (hP : ∀ S, 0 ≤ P S) (hE : Exchangeable P) (hH : StrictMonoOn H (Set.Ici 0)) (hσ : ∀ i, 0 ≤ σ i)
    (hne : σ ≠ even σ) (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < P S) :
    ¬ Weak univ P (held H g σ) (held H g (even σ)) := by
  classical
  obtain ⟨T, hTu, hTP, hT⟩ := exists_worse hE hσ hne hj
  have hk : 0 < k := by
    obtain ⟨S, ⟨i, -⟩, -⟩ := hj; exact i.pos

  obtain ⟨S₀, hS₀, hmax⟩ := exists_max_image (univ.filter fun S : Finset (Fin k) => S ≠ univ ∧ 0 < P S) (bad (even σ))
    ⟨T, mem_filter.2 ⟨mem_univ _, hTu, hTP⟩⟩
  obtain ⟨-, hS₀u, hS₀P⟩ := mem_filter.1 hS₀
  have he0 : ∀ S, 0 ≤ bad (even σ) S := bad_nonneg fun i => even_nonneg hσ i
  have hge : ∀ S : Finset (Fin k), S ≠ univ → 0 < P S → g - H (bad (even σ) S₀) ≤ held H g (even σ) S := fun S h1 h2 =>
    sub_le_sub_left (hH.monotoneOn (he0 S) (he0 S₀) (hmax S (mem_filter.2 ⟨mem_univ _, h1, h2⟩))) g
  intro hW
  refine absurd (weak_iff_caps.1 hW (g - H (bad (even σ) S₀))) (not_le.2 (sum_lt_sum (fun S _ => ?_) ⟨T, mem_univ _, ?_⟩))
  · rcases (hP S).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ h.le
      by_cases hu : S = univ
      · have : held H g σ S = held H g (even σ) S := by
          unfold held; rw [hu, bad_univ, bad_univ, sum_even hk]
        rw [this]
      · rw [min_eq_right (hge S hu h)]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ hTP
    rw [min_eq_right (hge T hTu hTP)]
    exact (min_le_left _ _).trans_lt (sub_lt_sub_left (hH (he0 S₀) (bad_nonneg hσ T) (hT S₀ hS₀u hS₀P)) g)

theorem even_highest_low (hE : Exchangeable P) (hH : StrictMonoOn H (Set.Ici 0)) (hσ : ∀ i, 0 ≤ σ i) (hne : σ ≠ even σ)
    (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < P S) (hu : P univ = 0) :
    ∃ T, 0 < P T ∧ ∀ S, 0 < P S → held H g σ T < held H g (even σ) S := by
  obtain ⟨T, -, hTP, hT⟩ := exists_worse hE hσ hne hj
  refine ⟨T, hTP, fun S hS => sub_lt_sub_left (hH (bad_nonneg (fun i => even_nonneg hσ i) S) (bad_nonneg hσ T) (hT S ?_ hS)) g⟩
  rintro rfl
  exact absurd hu hS.ne'

theorem none_for_all (hP : ∀ S, 0 ≤ P S) (hE : Exchangeable P) (hH : StrictMonoOn H (Set.Ici 0))
    (hc : StrictConcaveOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0) (hA : 0 < A) (i : Fin k)
    (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < P S) :
    ¬ Weak univ P (held H g (whole i A)) (held H g (even (whole i A))) ∧
      ¬ Weak univ P (held H g (even (whole i A))) (held H g (whole i A)) := by
  classical
  have hσ : ∀ j, 0 ≤ whole i A j := fun j => by unfold whole; split_ifs <;> linarith
  have hk : 0 < k := i.pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := sum_whole (A := A) i
  obtain ⟨S, hS1, hS2, hS3⟩ := hj
  have hcard : S.card < k := by
    have := card_lt_card (ssubset_univ_iff.2 hS2); rwa [card_univ, Fintype.card_fin] at this
  have hb : bad (even (whole i A)) S = S.card * (A / k) := by rw [bad_even, hsum]
  have hAk := div_pos hA hk'
  have hb0 : 0 < bad (even (whole i A)) S := by
    rw [hb]; exact mul_pos (by exact_mod_cast card_pos.2 hS1) hAk
  have hb1 : bad (even (whole i A)) S < A := by
    rw [hb]
    calc (S.card : ℝ) * (A / k) < k * (A / k) := mul_lt_mul_of_pos_right (by exact_mod_cast hcard) hAk
      _ = A := by field_simp
  refine ⟨even_unbeaten hP hE hH hσ (fun h => ?_) ⟨S, hS1, hS2, hS3⟩, fun hW => ?_⟩
  ·
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra hno; push Not at hno
      have h1 : Fintype.card (Fin k) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hno a).trans (hno b).symm
      rw [Fintype.card_fin] at h1
      have := card_pos.2 hS1; omega
    have := congrFun h j
    rw [show whole i A j = 0 from ite_eq_right hj, show even (whole i A) j = A / k by unfold even; rw [hsum]] at this
    exact hAk.ne this
  · have hm : ∀ j, ∑ S : Finset (Fin k), (if j ∈ S then P S else 0) = ∑ S : Finset (Fin k), if i ∈ S then P S else 0 :=
      fun j => chance_same hE j i
    have h1 := hW.mean
    have h2 := whole_less_harm (σ := even (whole i A)) hP hm hc h0 (even_nonneg hσ) (by rw [sum_even hk, hsum]; exact hA)
      ⟨S, hS3, hb0, by rw [sum_even hk, hsum]; exact hb1⟩
    rw [sum_even hk, hsum, ← whole_harm (A := A) hm h0 i] at h2
    simp only [held, mul_sub, sum_sub_distrib] at h1
    linarith

theorem sum_two (f : Finset (Fin 2) → ℝ) : ∑ S, f S = f ∅ + f {0} + f {1} + f univ := by
  have h : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide
  have a1 : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, univ} : Finset (Finset (Fin 2))) := by decide
  have a2 : ({0} : Finset (Fin 2)) ∉ ({{1}, univ} : Finset (Finset (Fin 2))) := by decide
  have a3 : ({1} : Finset (Fin 2)) ∉ ({univ} : Finset (Finset (Fin 2))) := by decide
  rw [h, sum_insert a1, sum_insert a2, sum_insert a3, sum_singleton]; ring

theorem nearer_more (hc : StrictConcaveOn ℝ (Set.Ici 0) H) {m n B : ℝ} (hm : 0 ≤ m) (h1 : m < n) (h2 : n < B - m) :
    H m + H (B - m) < H n + H (B - n) := by
  have hd : 0 < B - m - m := by linarith
  have hB : 0 ≤ B - m := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t * (B - m - m) = n - m := ⟨(n - m) / (B - m - m), div_mul_cancel₀ _ hd.ne'⟩
  have ht0 : 0 < t := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hd.le; linarith
  have ht1 : 0 < 1 - t := by
    by_contra h; push Not at h
    have := mul_nonneg (by linarith : 0 ≤ t - 1) hd.le; linarith
  have e1 := hc.2 (Set.mem_Ici.2 hm) (Set.mem_Ici.2 hB) (by linarith) ht1 ht0 (by ring)
  have e2 := hc.2 (Set.mem_Ici.2 hm) (Set.mem_Ici.2 hB) (by linarith) ht0 ht1 (by ring)
  simp only [smul_eq_mul] at e1 e2
  rw [show (1 - t) * m + t * (B - m) = n by linear_combination ht] at e1
  rw [show t * m + (1 - t) * (B - m) = B - n by linear_combination -ht] at e2
  linarith

theorem two_unbeaten {P : Finset (Fin 2) → ℝ} {σ τ : Fin 2 → ℝ} (hE : P {0} = P {1}) (hr : 0 < P {0})
    (hH : StrictMonoOn H (Set.Ici 0)) (hc : StrictConcaveOn ℝ (Set.Ici 0) H) (hσ : ∀ i, 0 ≤ σ i) (hτ : ∀ i, 0 ≤ τ i)
    (hs : ∑ i, σ i = ∑ i, τ i) : ¬ Sup univ P (held H g τ) (held H g σ) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hs

  have hv : ∀ (φ : ℝ → ℝ) (ρ : Fin 2 → ℝ), ∑ S, P S * φ (held H g ρ S) = P ∅ * φ (g - H 0) + P univ * φ (g - H (ρ 0 + ρ 1)) +
      P {0} * (φ (g - H (min (ρ 0) (ρ 1))) + φ (g - H (ρ 0 + ρ 1 - min (ρ 0) (ρ 1)))) := fun φ ρ => by
    rw [sum_two, ← hE]
    have b0 : bad ρ {0} = ρ 0 := by simp [bad]
    have b1 : bad ρ {1} = ρ 1 := by simp [bad]
    have b2 : bad ρ univ = ρ 0 + ρ 1 := by simp [bad, Fin.sum_univ_two]
    have b3 : bad ρ ∅ = 0 := by simp [bad]
    unfold held
    rw [b0, b1, b2, b3]
    rcases le_total (ρ 0) (ρ 1) with h | h
    · rw [min_eq_left h, add_sub_cancel_left]; ring
    · rw [min_eq_right h, add_sub_cancel_right]; ring
  have hmσ : 0 ≤ min (σ 0) (σ 1) := le_min (hσ 0) (hσ 1)
  have hmτ : 0 ≤ min (τ 0) (τ 1) := le_min (hτ 0) (hτ 1)
  have h2σ : 2 * min (σ 0) (σ 1) ≤ σ 0 + σ 1 := by linarith [min_le_left (σ 0) (σ 1), min_le_right (σ 0) (σ 1)]
  have h2τ : 2 * min (τ 0) (τ 1) ≤ σ 0 + σ 1 := by rw [hs]; linarith [min_le_left (τ 0) (τ 1), min_le_right (τ 0) (τ 1)]
  rintro ⟨hW, φ, hφ, hlt⟩
  rcases lt_trichotomy (min (τ 0) (τ 1)) (min (σ 0) (σ 1)) with h | h | h
  ·
    have := hW _ (chooser_min (g - H (σ 0 + σ 1 - min (σ 0) (σ 1))))
    have t1 := hv (fun x => min x (g - H (σ 0 + σ 1 - min (σ 0) (σ 1)))) σ
    have t2 := hv (fun x => min x (g - H (σ 0 + σ 1 - min (σ 0) (σ 1)))) τ
    rw [t1, t2, ← hs] at this
    have c1 : g - H (σ 0 + σ 1 - min (σ 0) (σ 1)) ≤ g - H (min (σ 0) (σ 1)) :=
      sub_le_sub_left (hH.monotoneOn (Set.mem_Ici.2 hmσ) (Set.mem_Ici.2 (by linarith)) (by linarith)) g
    have c2 : g - H (σ 0 + σ 1 - min (τ 0) (τ 1)) < g - H (σ 0 + σ 1 - min (σ 0) (σ 1)) :=
      sub_lt_sub_left (hH (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)) g
    simp only [min_self, min_eq_right c1, min_eq_left c2.le] at this
    have c3 := min_le_right (g - H (min (τ 0) (τ 1))) (g - H (σ 0 + σ 1 - min (σ 0) (σ 1)))
    have := mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt c3 c2) hr
    linarith
  · rw [hv, hv, ← hs, h] at hlt; exact lt_irrefl _ hlt
  ·
    have := hW _ chooser_id
    have t1 := hv id σ
    have t2 := hv id τ
    rw [t1, t2, ← hs] at this
    have hn : min (τ 0) (τ 1) < σ 0 + σ 1 - min (σ 0) (σ 1) := by linarith
    have c := mul_lt_mul_of_pos_left (nearer_more hc hmσ h hn) hr
    simp only [id] at this
    linarith

section InContract

variable {W : World} {C : Contract W}

theorem even_not_beaten {who : C.State → Finset (Fin k)} (b₀ : W.Being) (hP : Exchangeable (chanceOf C who))
    (hH : StrictMonoOn H (Set.Ici 0)) (hσ : ∀ i, 0 ≤ σ i) (hne : σ ≠ even σ)
    (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < chanceOf C who S) {lE lU : C.Law}
    (h : ∀ s b, C.welfare lE s b = held H g (even σ) (who s)) (h' : ∀ s b, C.welfare lU s b = held H g σ (who s)) :
    ¬ C.Superior lU lE := by
  rw [superior_iff (lots b₀ h' h)]
  exact fun hs => even_unbeaten (chanceOf_nonneg who) hP hH hσ hne hj hs.1

end InContract

section Numbers

noncomputable def P2 (S : Finset (Fin 2)) : ℝ := if S = ∅ then 1 / 4 else if S = univ then 3 / 8 else 3 / 16

theorem P2_vals : P2 ∅ = 1 / 4 ∧ P2 {0} = 3 / 16 ∧ P2 {1} = 3 / 16 ∧ P2 univ = 3 / 8 := by
  have h1 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have h3 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  simp [P2, h1, h2, h3]

theorem P2_nonneg (S : Finset (Fin 2)) : 0 ≤ P2 S := by unfold P2; split_ifs <;> norm_num

theorem P2_exch : Exchangeable P2 :=
  exchangeable_two_iff.2 (by
    have : ({0, 1} : Finset (Fin 2)) = univ := by decide
    rw [this]; obtain ⟨-, h1, h2, -⟩ := P2_vals; rw [h1, h2])

noncomputable def slow (z : ℝ) : ℝ := z / (1 + z)

theorem slow_strictMono : StrictMonoOn slow (Set.Ici 0) := fun x hx y hy h => by
  have hx := Set.mem_Ici.1 hx
  have hy := Set.mem_Ici.1 hy
  unfold slow
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem slow_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) slow := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx := Set.mem_Ici.1 hx
  have hy := Set.mem_Ici.1 hy
  have e : ∀ z : ℝ, 0 ≤ z → slow z = 1 - 1 / (1 + z) := fun z hz => by
    unfold slow; have : (1 + z) ≠ 0 := by linarith
    field_simp; ring
  have hz : 0 ≤ a * x + b * y := by positivity
  simp only [smul_eq_mul]
  rw [e x hx, e y hy, e _ hz]
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  have h3 : 0 < 1 + (a * x + b * y) := by linarith
  have key : 1 / (1 + (a * x + b * y)) < a * (1 / (1 + x)) + b * (1 / (1 + y)) := by
    have hb' : b = 1 - a := by linarith
    have hs : 0 < (x - y) ^ 2 := by have := sub_ne_zero.2 hxy; positivity
    rw [show a * (1 / (1 + x)) + b * (1 / (1 + y)) = (a * (1 + y) + b * (1 + x)) / ((1 + x) * (1 + y)) by field_simp,
      div_lt_div_iff₀ h3 (mul_pos h1 h2)]
    have hp := mul_pos (mul_pos ha hb) hs
    subst hb'
    nlinarith
  have : a * (1 - 1 / (1 + x)) + b * (1 - 1 / (1 + y)) = (a + b) - (a * (1 / (1 + x)) + b * (1 / (1 + y))) := by ring
  rw [this, hab]; linarith

example : (¬ Weak univ P2 (held slow 0 (whole 0 1)) (held slow 0 (even (whole 0 1))) ∧
    ¬ Weak univ P2 (held slow 0 (even (whole 0 1))) (held slow 0 (whole 0 1))) ∧
    ¬ Sup univ P2 (held slow 0 ![1 / 4, 3 / 4]) (held slow 0 ![1 / 3, 2 / 3]) := by
  obtain ⟨-, h1, h2, -⟩ := P2_vals
  refine ⟨none_for_all P2_nonneg P2_exch slow_strictMono slow_strictConcave (by simp [slow]) one_pos 0
    ⟨{0}, singleton_nonempty 0, by decide, by rw [h1]; norm_num⟩, ?_⟩
  exact two_unbeaten (by rw [h1, h2]) (by rw [h1]; norm_num) slow_strictMono slow_strictConcave
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])

example : Sup univ P2 (held (fun z => min (2 * z) 1) 0 (whole 0 1)) (held (fun z => min (2 * z) 1) 0 (even (whole 0 1))) := by
  obtain ⟨h0, h1, h2, h3⟩ := P2_vals
  have hv : ∀ (φ : ℝ → ℝ) (y : Finset (Fin 2) → ℝ), ∑ S, P2 S * φ (y S) =
      1 / 4 * φ (y ∅) + 3 / 16 * φ (y {0}) + 3 / 16 * φ (y {1}) + 3 / 8 * φ (y univ) := fun φ y => by
    rw [sum_two, h0, h1, h2, h3]
  have hs : ∑ i, whole (0 : Fin 2) 1 i = 1 := sum_whole 0
  have w0 : held (fun z => min (2 * z) 1) 0 (whole (0 : Fin 2) 1) ∅ = 0 := by simp [held, bad]
  have w1 : held (fun z => min (2 * z) 1) 0 (whole (0 : Fin 2) 1) {0} = -1 := by simp [held, bad, whole]
  have w2 : held (fun z => min (2 * z) 1) 0 (whole (0 : Fin 2) 1) {1} = 0 := by simp [held, bad, whole]
  have w3 : held (fun z => min (2 * z) 1) 0 (whole (0 : Fin 2) 1) univ = -1 := by
    unfold held; rw [bad_univ, hs]; norm_num
  have e0 : held (fun z => min (2 * z) 1) 0 (even (whole (0 : Fin 2) 1)) ∅ = 0 := by simp [held, bad]
  have e1 : ∀ i : Fin 2, held (fun z => min (2 * z) 1) 0 (even (whole (0 : Fin 2) 1)) {i} = -1 := fun i => by
    unfold held; rw [bad_even, hs, card_singleton]; norm_num
  have e3 : held (fun z => min (2 * z) 1) 0 (even (whole (0 : Fin 2) 1)) univ = -1 := by
    unfold held; rw [bad_even, hs, card_univ, Fintype.card_fin]; norm_num
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [hv, hv, w0, w1, w2, w3, e0, e1, e1, e3]
    linarith [hφ.1 (by norm_num : (-1 : ℝ) ≤ 0)]
  · rw [hv, hv, w0, w1, w2, w3, e0, e1, e1, e3]; norm_num

end Numbers

end Lex.CopyDivision
