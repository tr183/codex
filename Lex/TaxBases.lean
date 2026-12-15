import Lex.DoubleDistortion
import Lex.Lineages
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.TaxBases

open Contract

section ManyBases

theorem exchange_improves {f g : ℝ → ℝ} {r₁ r₂ d₁ d₂ : ℝ} (hf : HasDerivAt f d₁ r₁) (hg : HasDerivAt g d₂ r₂)
    (hne : d₁ ≠ d₂) : ∃ ε, f (r₁ + ε) + g (r₂ - ε) < f r₁ + g r₂ := by
  have h1 : HasDerivAt (fun ε => f (r₁ + ε)) d₁ 0 :=
    HasDerivAt.comp_const_add r₁ 0 (by simpa using hf)
  have h2 : HasDerivAt (fun ε => g (r₂ - ε)) (-d₂) 0 :=
    HasDerivAt.comp_const_sub r₂ 0 (by simpa using hg)
  have hk := h1.add h2
  by_contra hcon
  push Not at hcon
  have hmin : IsLocalMin (fun ε => f (r₁ + ε) + g (r₂ - ε)) 0 :=
    Filter.Eventually.of_forall fun ε => by simpa using hcon ε
  have := hmin.hasDerivAt_eq_zero hk
  exact hne (by linarith)

theorem equal_marginal_burden {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ} {r d : ι → ℝ}
    (hd : ∀ i, HasDerivAt (f i) (d i) (r i))
    (hmin : ∀ r' : ι → ℝ, ∑ i, r' i = ∑ i, r i → ∑ i, f i (r i) ≤ ∑ i, f i (r' i)) (i j : ι) :
    d i = d j := by
  by_contra hne
  have hij : i ≠ j := fun h => hne (h ▸ rfl)
  obtain ⟨ε, hε⟩ := exchange_improves (hd i) (hd j) hne
  set r' : ι → ℝ := fun k => r k + (if k = i then ε else 0) - (if k = j then ε else 0) with hr'
  have hsum : ∑ k, r' k = ∑ k, r k := by
    simp only [hr', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  have hri : r' i = r i + ε := by simp [hr', hij]
  have hrj : r' j = r j - ε := by simp [hr', Ne.symm hij]
  have hdiff : ∑ k, (f k (r' k) - f k (r k)) =
      (f i (r' i) - f i (r i)) + (f j (r' j) - f j (r j)) :=
    Fintype.sum_eq_add i j hij fun k hk => by simp [hr', hk.1, hk.2]
  have := hmin r' hsum
  rw [Finset.sum_sub_distrib, hri, hrj] at hdiff
  linarith

theorem quad_burden_ge {ι : Type*} (s : Finset ι) (k r : ι → ℝ) (hk : ∀ i ∈ s, 0 < k i) :
    (∑ i ∈ s, r i) ^ 2 / (2 * ∑ i ∈ s, k i) ≤ ∑ i ∈ s, r i ^ 2 / (2 * k i) := by
  have h := Finset.sq_sum_div_le_sum_sq_div s r hk
  have e1 : (∑ i ∈ s, r i) ^ 2 / (2 * ∑ i ∈ s, k i) = ((∑ i ∈ s, r i) ^ 2 / ∑ i ∈ s, k i) / 2 := by
    rw [div_div, mul_comm]
  have e2 : ∑ i ∈ s, r i ^ 2 / (2 * k i) = (∑ i ∈ s, r i ^ 2 / k i) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_div, mul_comm]
  rw [e1, e2]
  linarith

theorem quad_burden_prop {ι : Type*} (s : Finset ι) (k : ι → ℝ) (hk : ∀ i ∈ s, 0 < k i) (R : ℝ) :
    ∑ i ∈ s, (k i * R / ∑ j ∈ s, k j) ^ 2 / (2 * k i) = R ^ 2 / (2 * ∑ j ∈ s, k j) ∧
      ∀ i ∈ s, (k i * R / ∑ j ∈ s, k j) / k i = R / ∑ j ∈ s, k j := by
  refine ⟨?_, fun i hi => by field_simp [(hk i hi).ne']⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hK : 0 < ∑ j ∈ s, k j := Finset.sum_pos hk hne
  have e : ∀ i ∈ s, (k i * R / ∑ j ∈ s, k j) ^ 2 / (2 * k i) = k i * (R ^ 2 / (2 * (∑ j ∈ s, k j) ^ 2)) :=
    fun i hi => by field_simp [(hk i hi).ne']
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  field_simp

theorem zero_burden_first {f : ℝ → ℝ} (hmono : StrictMonoOn f (Set.Ici 0)) {q ρ r : ℝ} (hq : q < ρ) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ q + δ ≤ ρ ∧ 0 ≤ r - δ ∧ f (r - δ) < f r := by
  refine ⟨min r (ρ - q), lt_min hr (by linarith), by linarith [min_le_right r (ρ - q)],
    by linarith [min_le_left r (ρ - q)], hmono (by simp) (Set.mem_Ici.2 hr.le) ?_⟩
  linarith [lt_min hr (by linarith : 0 < ρ - q)]

theorem sandmo_markup {β h R x τ t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht2 : t < 1 / 2) (hβ : 2 * h < β) :
    ∃ tp' t', h < tp' ∧ t' < t ∧ Tax.revenue β R x h τ t ≤ Tax.revenue β R x tp' τ t' ∧
      Tax.surplus β h R x h τ t < Tax.surplus β h R x tp' τ t' := by
  set a := β - 2 * h with ha
  set b := 1 - 2 * t with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  set K := 4 * x * b ^ 2 / a ^ 2 + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 4 * x * b ^ 2 / a ^ 2 := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  set η := min b t / K with hη
  have hm0 : 0 < min b t := lt_min hb0 ht
  have hη0 : 0 < η := div_pos hm0 hK0
  have hηK : η * K = min b t := by rw [hη]; field_simp
  have hηb : η * K ≤ b := hηK ▸ min_le_left b t
  have hηt : η * K ≤ t := hηK ▸ min_le_right b t
  set δ := 2 * x * b * η / a with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδa : δ * a = 2 * x * b * η := by rw [hδ]; field_simp
  have hδsq : δ ^ 2 + x * η ^ 2 = x * η ^ 2 * K := by
    rw [hK, hδ]; field_simp; ring
  refine ⟨h + δ, t - η, by linarith, by linarith, ?_, ?_⟩
  · unfold Tax.revenue
    have e : (h + δ) * (β - (h + δ)) + τ * R + (t - η) * (1 - (t - η)) * x -
        (h * (β - h) + τ * R + t * (1 - t) * x) = δ * a - δ ^ 2 - x * η * b - x * η ^ 2 := by
      rw [ha, hb]; ring
    have : 0 ≤ δ * a - δ ^ 2 - x * η * b - x * η ^ 2 := by
      rw [hδa]
      have h1 : δ ^ 2 + x * η ^ 2 ≤ x * η * b := by
        rw [hδsq]
        have := mul_le_mul_of_nonneg_left hηb (by positivity : (0 : ℝ) ≤ x * η)
        nlinarith
      linarith
    linarith
  · unfold Tax.surplus
    have e : (β - h) * (β - (h + δ)) - (β - (h + δ)) ^ 2 / 2 + R + x * (1 - (t - η) ^ 2) / 2 -
        ((β - h) * (β - h) - (β - h) ^ 2 / 2 + R + x * (1 - t ^ 2) / 2) =
        x * t * η - (δ ^ 2 + x * η ^ 2) / 2 := by ring
    have : 0 < x * t * η - (δ ^ 2 + x * η ^ 2) / 2 := by
      rw [hδsq]
      have h2 : x * η * (η * K) ≤ x * η * t := mul_le_mul_of_nonneg_left hηt (by positivity)
      have h3 : 0 < x * η * t := by positivity
      nlinarith
    linarith

variable {W : World} {C : Contract W}

theorem pigou_exact_not_justified_flat_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    (hS : Contract.SharesGains C G) {β h R x τ t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht2 : t < 1 / 2) (hβ : 2 * h < β)
    {l : C.Law}
    (hfeas : ∀ tp' t', Tax.revenue β R x h τ t ≤ Tax.revenue β R x tp' τ t' →
      ∃ l' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
        ∀ s, total C G l s - Tax.surplus β h R x h τ t = total C G l' s - Tax.surplus β h R x tp' τ t') :
    ¬ C.Justified l := by
  intro hj
  obtain ⟨tp', t', -, -, hrev, hSur⟩ := sandmo_markup (R := R) (τ := τ) hx ht ht2 hβ
  obtain ⟨l', hl', hout, hacc⟩ := hfeas tp' t' hrev
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact (hS l hj.1 l' hl' fun s => by linarith [hacc s]).not_justified hout ⟨s, by linarith [hacc s]⟩ hj

theorem pigou_exact_not_justified_flat [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {β h R x τ t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht2 : t < 1 / 2) (hβ : 2 * h < β) {l : C.Law}
    (hfeas : ∀ tp' t', Tax.revenue β R x h τ t ≤ Tax.revenue β R x tp' τ t' →
      ∃ l' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
        ∀ s, total C G l s - Tax.surplus β h R x h τ t = total C G l' s - Tax.surplus β h R x tp' τ t') :
    ¬ C.Justified l :=
  pigou_exact_not_justified_flat_of_sharesGain hTr.sharesGains hx ht ht2 hβ hfeas

end ManyBases

section ManyTypes

def SingleCrossing (v : ℕ → ℝ → ℝ) : Prop :=
  ∀ i j, i ≤ j → ∀ y y', 0 ≤ y → y ≤ y' → v j y' - v j y ≤ v i y' - v i y

theorem downward_local_global {v : ℕ → ℝ → ℝ} {c y : ℕ → ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hadj : ∀ k, c k - v (k + 1) (y k) ≤ c (k + 1) - v (k + 1) (y (k + 1))) {i j : ℕ}
    (hij : i ≤ j) : c i - v j (y i) ≤ c j - v j (y j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := hadj j
    have h2 := hsc j (j + 1) (Nat.le_succ j) (y i) (y j) (hy0 i) (hmono hij)
    linarith

theorem upward_local_global {v : ℕ → ℝ → ℝ} {c y : ℕ → ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hadj : ∀ k, c (k + 1) - v k (y (k + 1)) ≤ c k - v k (y k)) {i j : ℕ} (hij : i ≤ j) :
    c j - v i (y j) ≤ c i - v i (y i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := hadj j
    have h2 := hsc i j hij (y j) (y (j + 1)) (hy0 j) (hmono (Nat.le_succ j))
    linarith

def ICn (v : ℕ → ℝ → ℝ) (n : ℕ) (c y : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, c j - v i (y j) ≤ c i - v i (y i)

def Budn (w : ℕ → ℝ) (n : ℕ) (E : ℝ) (c y : ℕ → ℝ) : Prop :=
  ∑ k ∈ Finset.range (n + 1), w k * (c k - y k) + E ≤ 0

theorem icn_of_adjacent {v : ℕ → ℝ → ℝ} {c y : ℕ → ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hdown : ∀ k, c k - v (k + 1) (y k) ≤ c (k + 1) - v (k + 1) (y (k + 1)))
    (hup : ∀ k, c (k + 1) - v k (y (k + 1)) ≤ c k - v k (y k)) (n : ℕ) : ICn v n c y := by
  intro i _ j _
  rcases le_total j i with h | h
  · exact downward_local_global hsc hy0 hmono hdown h
  · exact upward_local_global hsc hy0 hmono hup h

theorem crossing_needed :
    let v : ℕ → ℝ → ℝ := fun k y => if k = 2 then y - 1 else 0
    let c : ℕ → ℝ := fun k => if k = 2 then 1 else 0
    let y : ℕ → ℝ := fun k => k
    (c 0 - v 1 (y 0) ≤ c 1 - v 1 (y 1)) ∧ (c 1 - v 2 (y 1) ≤ c 2 - v 2 (y 2)) ∧ Monotone y ∧
      c 2 - v 2 (y 2) < c 0 - v 2 (y 0) ∧ ¬ SingleCrossing v := by
  intro v c y
  refine ⟨by norm_num [v, c, y], by norm_num [v, c, y], fun a b h => by simp [y]; exact_mod_cast h,
    by norm_num [v, c, y], fun h => ?_⟩
  have := h 1 2 (by norm_num) 0 1 le_rfl (by norm_num)
  norm_num [v] at this

theorem top_undistorted_n {v : ℕ → ℝ → ℝ} {n : ℕ} {w : ℕ → ℝ} {E : ℝ} {c y : ℕ → ℝ} {ys : ℝ}
    (hsc : SingleCrossing v) (hw : ∀ k ≤ n, 0 < w k) (hIC : ICn v n c y) (hB : Budn w n E c y)
    (hy0 : 0 ≤ y n) (hlow : y n < ys) (hgain : y n - v n (y n) < ys - v n ys) :
    ∃ c' y' : ℕ → ℝ, ICn v n c' y' ∧ Budn w n E c' y' ∧ y' n = ys ∧ (∀ k, k ≠ n → y' k = y k) ∧
      ∀ k ≤ n, c k - v k (y k) < c' k - v k (y' k) := by
  set Wt := ∑ k ∈ Finset.range (n + 1), w k with hWt
  have hW : 0 < Wt := Finset.sum_pos (fun k hk => hw k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n)⟩
  set g := (ys - v n ys) - (y n - v n (y n)) with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ := w n * g / Wt with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos (hw n le_rfl) hg0) hW
  have hWδ : Wt * δ = w n * g := by rw [hδ]; field_simp
  let y' : ℕ → ℝ := fun k => if k = n then ys else y k
  let c' : ℕ → ℝ := fun k => if k = n then c n + v n ys - v n (y n) + δ else c k + δ
  have hc'n : c' n = c n + v n ys - v n (y n) + δ := by simp [c']
  have hy'n : y' n = ys := by simp [y']
  have hc'k : ∀ k, k ≠ n → c' k = c k + δ := fun k hk => by simp [c', hk]
  have hy'k : ∀ k, k ≠ n → y' k = y k := fun k hk => by simp [y', hk]
  refine ⟨c', y', ?_, ?_, hy'n, hy'k, fun k hk => ?_⟩
  · intro i hi j hj
    have h0 := hIC i hi j hj
    by_cases hin : i = n
    · by_cases hjn : j = n
      · rw [hin, hjn]
      · rw [hc'k j hjn, hy'k j hjn, hin, hc'n, hy'n]
        rw [hin] at h0
        linarith
    · by_cases hjn : j = n
      · have h2 := hsc i n hi (y n) ys hy0 hlow.le
        rw [hjn] at h0
        rw [hjn, hc'n, hy'n, hc'k i hin, hy'k i hin]
        linarith
      · rw [hc'k j hjn, hy'k j hjn, hc'k i hin, hy'k i hin]
        linarith
  · unfold Budn at hB ⊢
    have e1 : ∀ k ∈ Finset.range (n + 1), w k * (c' k - y' k) =
        w k * (c k - y k) + w k * δ - (if k = n then w n * g else 0) := by
      intro k _
      by_cases hk : k = n
      · have hi : (if k = n then w n * g else 0) = w n * g := by simp [hk]
        rw [hi, hk, hc'n, hy'n, hg]
        ring
      · have hi : (if k = n then w n * g else 0) = 0 := by simp [hk]
        rw [hi, hc'k k hk, hy'k k hk]
        ring
    have e3 : ∑ k ∈ Finset.range (n + 1), (if k = n then w n * g else 0) = w n * g := by simp
    have e : ∑ k ∈ Finset.range (n + 1), w k * (c' k - y' k) =
        ∑ k ∈ Finset.range (n + 1), w k * (c k - y k) + Wt * δ - w n * g := by
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, e3]
    rw [e, hWδ]
    linarith
  · by_cases hkn : k = n
    · rw [hkn, hc'n, hy'n]
      linarith
    · rw [hc'k k hkn, hy'k k hkn]
      linarith

variable {W : World} {C : Contract W}

structure NTypes (C : Contract W) (G : Finset W.Being) (ty : W.Being → ℕ) (v : ℕ → ℝ → ℝ) (n : ℕ) (w : ℕ → ℝ)
    (E : ℝ) (sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)) : Prop where
  ty_le : ∀ b ∈ G, ty b ≤ n
  w_pos : ∀ k ≤ n, 0 < w k
  inside : ∀ l s b, b ∈ G → C.welfare l s b = (sched l).1 (ty b) - v (ty b) ((sched l).2 (ty b))
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ c y, ICn v n c y → Budn w n E c y → ∃ l ∈ C.feasible, sched l = (c, y)

theorem NTypes.toHidden {G : Finset W.Being} {ty : W.Being → ℕ} {v : ℕ → ℝ → ℝ} {n : ℕ} {w : ℕ → ℝ} {E : ℝ}
    {sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)} (P : NTypes C G ty v n w E sched) :
    HiddenAbility C G ty (fun k A => A.1 k - v k (A.2 k)) {A | ICn v n A.1 A.2 ∧ Budn w n E A.1 A.2} sched := by
  refine ⟨P.inside, P.outside, fun A hA => ?_⟩
  obtain ⟨l, hl, h⟩ := P.rich A.1 A.2 hA.1 hA.2
  exact ⟨l, hl, h⟩

theorem Justified.top_not_below [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → ℕ} {v : ℕ → ℝ → ℝ} {n : ℕ}
    {w : ℕ → ℝ} {E : ℝ} {sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)} (P : NTypes C G ty v n w E sched) (hG : G.Nonempty)
    (hsc : SingleCrossing v) {ys : ℝ} (htop : ∀ y, y ≠ ys → y - v n y < ys - v n ys) {l : C.Law}
    (hl : C.Justified l) (hIC : ICn v n (sched l).1 (sched l).2) (hB : Budn w n E (sched l).1 (sched l).2)
    (hy0 : 0 ≤ (sched l).2 n) : ¬ (sched l).2 n < ys := by
  intro hlow
  obtain ⟨c', y', hIC', hB', -, -, hgain⟩ :=
    top_undistorted_n hsc P.w_pos hIC hB hy0 hlow (htop _ hlow.ne)
  obtain ⟨l', hl', hsl'⟩ := P.rich c' y' hIC' hB'
  obtain ⟨b₀, hb₀⟩ := hG
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine General.not_justified_of_group hl' (fun s b hb => ?_) (fun s b hb => (P.outside l l' s b hb).le)
    ⟨s₀, b₀, hb₀, ?_⟩ hl
  · rw [P.inside l s b hb, P.inside l' s b hb, hsl']
    exact (hgain (ty b) (P.ty_le b hb)).le
  · rw [P.inside l s₀ b₀ hb₀, P.inside l' s₀ b₀ hb₀, hsl']

    exact hgain (ty b₀) (P.ty_le b₀ hb₀)

noncomputable def topU (n zb τ z : ℝ) : ℝ := z - τ * (z - zb) - z ^ 2 / (2 * n)

theorem top_choice {n : ℝ} (hn : 0 < n) (zb τ z : ℝ) :
    topU n zb τ z ≤ topU n zb τ (n * (1 - τ)) ∧ topU n zb τ (n * (1 - τ)) = n * (1 - τ) ^ 2 / 2 + τ * zb := by
  constructor
  · have e : topU n zb τ (n * (1 - τ)) - topU n zb τ z = (z - n * (1 - τ)) ^ 2 / (2 * n) := by
      unfold topU; field_simp; ring
    have : 0 ≤ (z - n * (1 - τ)) ^ 2 / (2 * n) := by positivity
    linarith
  · unfold topU; field_simp; ring

theorem top_welfare_anti {n zb τ τ' : ℝ} (hn : 0 ≤ n) (hτ : τ' ≤ τ) (hin : zb ≤ n * (1 - τ)) :
    n * (1 - τ) ^ 2 / 2 + τ * zb ≤ n * (1 - τ') ^ 2 / 2 + τ' * zb := by
  have e : n * (1 - τ') ^ 2 / 2 + τ' * zb - (n * (1 - τ) ^ 2 / 2 + τ * zb) =
      (τ - τ') * ((n * (1 - τ) + n * (1 - τ')) / 2 - zb) := by ring
  have h2 : n * (1 - τ) ≤ n * (1 - τ') := mul_le_mul_of_nonneg_left (by linarith) hn
  have h3 : 0 ≤ (n * (1 - τ) + n * (1 - τ')) / 2 - zb := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hτ) h3]

noncomputable def dsRev (nb zb τ : ℝ) : ℝ := τ * (nb * (1 - τ) - zb)

noncomputable def dsPeak (nb zb : ℝ) : ℝ := (nb - zb) / (2 * nb)

theorem dsRev_peak {nb : ℝ} (hnb : 0 < nb) (zb τ : ℝ) :
    dsRev nb zb τ = dsRev nb zb (dsPeak nb zb) - nb * (τ - dsPeak nb zb) ^ 2 := by
  unfold dsRev dsPeak; field_simp; ring

theorem diamond_saez_unit {nb zb : ℝ} (hzb : 0 < zb) (hlt : zb < nb) :
    dsPeak nb zb = 1 / (1 + 1 * (nb * (1 - dsPeak nb zb) / (nb * (1 - dsPeak nb zb) - zb))) := by
  have hnb : 0 < nb := hzb.trans hlt
  have e1 : nb * (1 - dsPeak nb zb) = (nb + zb) / 2 := by unfold dsPeak; field_simp; ring
  rw [e1]
  have h2 : (nb + zb) / 2 - zb = (nb - zb) / 2 := by ring
  rw [h2]
  have h3 : nb - zb ≠ 0 := by linarith
  unfold dsPeak
  field_simp
  ring

theorem diamond_saez_foc {Z e zb τ : ℝ} (hZ : 0 < Z) (he : 0 < e) (hτ : τ < 1)
    (hgap : zb < Z * (1 - τ) ^ e) :
    HasDerivAt (fun τ => τ * (Z * (1 - τ) ^ e - zb))
        (Z * (1 - τ) ^ e - zb - τ * (e * (Z * (1 - τ) ^ e) / (1 - τ))) τ ∧
      (Z * (1 - τ) ^ e - zb - τ * (e * (Z * (1 - τ) ^ e) / (1 - τ)) = 0 ↔
        τ = 1 / (1 + (Z * (1 - τ) ^ e / (Z * (1 - τ) ^ e - zb)) * e)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have hd1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 1
  have hd2 : HasDerivAt (fun τ : ℝ => (1 - τ) ^ e) (-1 * e * (1 - τ) ^ (e - 1)) τ :=
    hd1.rpow_const (Or.inl h1τ.ne')
  have hpow : (1 - τ) ^ (e - 1) = (1 - τ) ^ e / (1 - τ) := Real.rpow_sub_one h1τ.ne' e
  have hd3 : HasDerivAt (fun τ : ℝ => Z * (1 - τ) ^ e - zb) (Z * (-1 * e * (1 - τ) ^ (e - 1))) τ :=
    (hd2.const_mul Z).sub_const zb
  have hd4 := (hasDerivAt_id τ).mul hd3
  refine ⟨hd4.congr_deriv ?_, ?_⟩
  · simp only [id, one_mul]
    rw [hpow]
    ring
  · set zm := Z * (1 - τ) ^ e with hzm
    have hD : 0 < zm - zb := by linarith
    have hzm0 : 0 < zm := by rw [hzm]; positivity
    have e1 : zm - zb - τ * (e * zm / (1 - τ)) = ((zm - zb) * (1 - τ) - τ * e * zm) / (1 - τ) := by
      field_simp
    have e2 : 1 / (1 + zm / (zm - zb) * e) = (zm - zb) / ((zm - zb) + e * zm) := by
      field_simp
    have hden : 0 < (zm - zb) + e * zm := by positivity
    rw [e1, e2, div_eq_zero_iff, eq_div_iff hden.ne']
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h h1τ.ne'
    · intro h
      left
      linarith

noncomputable def partOwn (w q p : ℝ) : ℝ := max (w - q - p) 0

theorem partOwn_anti (w q : ℝ) : Antitone (partOwn w q) := fun _ _ h =>
  max_le_max (by linarith) le_rfl

noncomputable def partRev {ι : Type*} [Fintype ι] (w : ℝ) (q : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ i, p * (if q i ≤ w - p then 1 else 0)

theorem partRev_example :
    partRev 1 (![0, 3 / 5, 3 / 5] : Fin 3 → ℝ) (1 / 2) = 1 / 2 ∧
      partRev 1 (![0, 3 / 5, 3 / 5] : Fin 3 → ℝ) (2 / 5) = 6 / 5 := by
  constructor <;> norm_num [partRev, Fin.sum_univ_three]

end ManyTypes

section Joint

open Tax (SAlloc SUL SUH SIC SBudget SAdmissible)

variable {vL vH h : ℝ → ℝ} {e wL wH p E : ℝ}

noncomputable def harm (e wL wH : ℝ) (A : SAlloc) : ℝ := e * (wL * A.bL + wH * A.bH)

noncomputable def shiftH (e wL wH : ℝ) (A : SAlloc) : SAlloc :=
  ⟨A.yL, A.aL - harm e wL wH A, A.bL, A.yH, A.aH - harm e wL wH A, A.bH⟩

noncomputable def unshiftH (e wL wH : ℝ) (A : SAlloc) : SAlloc :=
  ⟨A.yL, A.aL + harm e wL wH A, A.bL, A.yH, A.aH + harm e wL wH A, A.bH⟩

theorem harm_shiftH (A : SAlloc) : harm e wL wH (shiftH e wL wH A) = harm e wL wH A := rfl

theorem harm_unshiftH (A : SAlloc) : harm e wL wH (unshiftH e wL wH A) = harm e wL wH A := rfl

theorem shiftH_unshiftH (A : SAlloc) : shiftH e wL wH (unshiftH e wL wH A) = A := by
  cases A; simp [shiftH, unshiftH, harm]

theorem sul_shiftH (A : SAlloc) : SUL vL h (shiftH e wL wH A) = SUL vL h A - harm e wL wH A := by
  simp only [SUL, shiftH]; ring

theorem suh_shiftH (A : SAlloc) : SUH vH h (shiftH e wL wH A) = SUH vH h A - harm e wL wH A := by
  simp only [SUH, shiftH]; ring

theorem sic_shiftH (A : SAlloc) : SIC vL vH h h (shiftH e wL wH A) ↔ SIC vL vH h h A := by
  simp only [SIC, SUL, SUH, shiftH]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem sbudget_shiftH (A : SAlloc) :
    SBudget wL wH (p + e * (wL + wH)) E (shiftH e wL wH A) ↔ SBudget wL wH p E A := by
  have e1 : wL * ((shiftH e wL wH A).aL + (p + e * (wL + wH)) * (shiftH e wL wH A).bL - (shiftH e wL wH A).yL) +
      wH * ((shiftH e wL wH A).aH + (p + e * (wL + wH)) * (shiftH e wL wH A).bH - (shiftH e wL wH A).yH) + E =
      wL * (A.aL + p * A.bL - A.yL) + wH * (A.aH + p * A.bH - A.yH) + E := by
    simp only [shiftH, harm]; ring
  simp only [SBudget]
  rw [e1]

theorem sadm_shiftH (A : SAlloc) :
    SAdmissible vL vH h h wL wH (p + e * (wL + wH)) E (shiftH e wL wH A) ↔ SAdmissible vL vH h h wL wH p E A := by
  simp only [SAdmissible]
  rw [sic_shiftH, sbudget_shiftH]
  simp [shiftH]

theorem charge_exact_clean (hwL : 0 < wL) (hwH : 0 < wH) {xo : ℝ} (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (wL + wH)) * x < h xo - (p + e * (wL + wH)) * xo) {A : SAlloc}
    (hA : SAdmissible vL vH h h wL wH p E A) (hd : A.bL ≠ xo ∨ A.bH ≠ xo) :
    ∃ A', SAdmissible vL vH h h wL wH p E A' ∧ A'.bL = xo ∧ A'.bH = xo ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧
      SUL vL h A - harm e wL wH A < SUL vL h A' - harm e wL wH A' ∧
      SUH vH h A - harm e wL wH A < SUH vH h A' - harm e wL wH A' := by
  obtain ⟨A'', hA'', hbL, hbH, hyL, hyH, h1, h2⟩ :=
    Tax.atkinson_stiglitz hwL hwH hxo0 hxo ((sadm_shiftH A).2 hA) hd
  refine ⟨unshiftH e wL wH A'', (sadm_shiftH _).1 (by rwa [shiftH_unshiftH]), hbL, hbH, hyL, hyH, ?_, ?_⟩
  · have e1 := sul_shiftH (vL := vL) (h := h) (e := e) (wL := wL) (wH := wH) (unshiftH e wL wH A'')
    rw [shiftH_unshiftH] at e1
    rw [← sul_shiftH, ← e1]
    exact h1
  · have e1 := suh_shiftH (vH := vH) (h := h) (e := e) (wL := wL) (wH := wH) (unshiftH e wL wH A'')
    rw [shiftH_unshiftH] at e1
    rw [← suh_shiftH, ← e1]
    exact h2

theorem charge_as_price {xo m d : ℝ} (hpos : 0 < xo) (hbest : ∀ x, 0 ≤ x → h x - (p + m) * x ≤ h xo - (p + m) * xo)
    (hd : HasDerivAt h d xo) : d = p + m := by
  have := Tax.saving_wedge_zero hpos hbest hd
  linarith

variable {W : World} {C : Contract W}

structure TwoTypesX (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH h : ℝ → ℝ) (p e E : ℝ)
    (alloc : C.Law → SAlloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ l s b, b ∈ G → C.welfare l s b =
    (if ty b then SUH vH h (alloc l) else SUL vL h (alloc l)) - harm e (wt C G ty false) (wt C G ty true) (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E A → ∃ l ∈ C.feasible, alloc l = A

variable {G : Finset W.Being} {ty : W.Being → Bool} {alloc : C.Law → SAlloc}

theorem TwoTypesX.toHidden (P : TwoTypesX C G ty vL vH h p e E alloc) :
    HiddenAbility C G ty
      (fun i A => (if i then SUH vH h A else SUL vL h A) - harm e (wt C G ty false) (wt C G ty true) A)
      {A | SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E A} alloc :=
  ⟨P.inside, P.outside, fun A hA => P.rich A hA⟩

theorem TwoTypesX.toS (P : TwoTypesX C G ty vL vH h p e E alloc) :
    Tax.TwoTypesS C G ty vL vH h h (p + e * (wt C G ty false + wt C G ty true)) E
      (fun l => shiftH e (wt C G ty false) (wt C G ty true) (alloc l)) where
  wL_pos := P.wL_pos
  wH_pos := P.wH_pos
  inside l s b hb := by
    rw [P.inside l s b hb]
    split_ifs
    · rw [suh_shiftH]
    · rw [sul_shiftH]
  outside := P.outside
  rich A hA := by
    obtain ⟨l, hl, hal⟩ := P.rich (unshiftH e (wt C G ty false) (wt C G ty true) A)
      ((sadm_shiftH _).1 (by rwa [shiftH_unshiftH]))
    exact ⟨l, hl, by simp only [hal, shiftH_unshiftH]⟩

theorem Justified.charge_exact [Nonempty C.State] (P : TwoTypesX C G ty vL vH h p e E alloc) {xo : ℝ}
    (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (wt C G ty false + wt C G ty true)) * x <
      h xo - (p + e * (wt C G ty false + wt C G ty true)) * xo)
    {l : C.Law} (hl : C.Justified l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = xo ∧ (alloc l).bH = xo :=
  Tax.Justified.saving_undistorted P.toS hxo0 hxo hl ((sadm_shiftH _).2 hA)

theorem Justified.uniform_goods [Nonempty C.State] (P : TwoTypesX C G ty vL vH h p 0 E alloc) {xo : ℝ}
    (hxo0 : 0 ≤ xo) (hxo : ∀ x, x ≠ xo → h x - p * x < h xo - p * xo) {l : C.Law} (hl : C.Justified l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = xo ∧ (alloc l).bH = xo :=
  Justified.charge_exact P hxo0 (by simpa using hxo) hl hA

end Joint

section VAT

theorem input_tax_loss {F : ℝ → ℝ} {p t mt mo d : ℝ} (hp : p ≠ 0) (ht : t ≠ 0)
    (hmt : ∀ m, F m - (1 + t) * p * m ≤ F mt - (1 + t) * p * mt) (hd : HasDerivAt F d mt)
    (hmo : ∀ m, m ≠ mo → F m - p * m < F mo - p * mo) : F mt - p * mt < F mo - p * mo :=
  MarketFailures.wedge_loss (q := (1 + t) * p) hmt hd hmo (by
    intro h
    have : t * p = 0 := by linarith
    exact (mul_ne_zero ht hp) this)

theorem vat_telescopes (S : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, t * (S (i + 1) - S i) = t * (S n - S 0) := by
  rw [← Finset.mul_sum, Finset.sum_range_sub]

theorem turnover_cascades (v₁ v₂ t : ℝ) :
    (v₁ * (1 + t) + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂) + t * v₁ * (1 + t) ∧
      ((v₁ + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂)) := by
  constructor <;> ring

theorem turnover_excess_pos {v₁ t : ℝ} (hv : 0 < v₁) (ht : 0 < t) : 0 < t * v₁ * (1 + t) := by positivity

theorem exemption_cascades (v₁ v₂ v₃ t : ℝ) :
    t * v₁ + t * (v₁ * (1 + t) + v₂ + v₃) = t * (v₁ + v₂ + v₃) + t * v₁ * (1 + t) ∧
      t * v₁ + t * v₂ = t * (v₁ + v₂) := by
  constructor <;> ring

theorem destination_neutral {pA pB t : ℝ} (ht : 0 < 1 + t) : pA * (1 + t) ≤ pB * (1 + t) ↔ pA ≤ pB :=
  mul_le_mul_iff_of_pos_right ht

theorem origin_distorts : (1 : ℝ) < 11 / 10 ∧ (11 / 10 : ℝ) * (1 + 0) < 1 * (1 + 1 / 5) := by
  constructor <;> norm_num

theorem threshold_optimal {ι : Type*} (S U : Finset ι) (hS : S ⊆ U) (g : ι → ℝ) :
    ∑ i ∈ S, g i ≤ ∑ i ∈ U.filter (fun i => 0 ≤ g i), g i :=
  Lex.threshold_optimal U S hS g

theorem threshold_form {μ t c v : ℝ} (hμt : 0 < μ * t) : 0 ≤ μ * t * v - c ↔ c / (μ * t) ≤ v := by
  rw [div_le_iff₀ hμt]
  constructor <;> intro h <;> linarith

end VAT

section Excise

theorem excise_loss {β h R x tp τ t : ℝ} (hne : tp ≠ h) :
    Tax.surplus β h R x tp τ t < Tax.surplus β h R x h τ t := by
  have e := Tax.pigou_best β h R x tp τ t
  have : 0 < (tp - h) ^ 2 / 2 := by have := sub_ne_zero.2 hne; positivity
  linarith

variable {W : World} {C : Contract W}

theorem excise_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {β h R x tp τ t : ℝ}
    (hne : tp ≠ h) {l l' : C.Law} (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - Tax.surplus β h R x tp τ t =
      Contract.total C G l' s - Tax.surplus β h R x h τ t) : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  have := excise_loss (β := β) (R := R) (x := x) (τ := τ) (t := t) hne
  exact hS.not_justified hout ⟨s, by linarith [hacc s]⟩

theorem excise_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {β h R x tp τ t : ℝ}
    (hne : tp ≠ h) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - Tax.surplus β h R x tp τ t = total C G l' s - Tax.surplus β h R x h τ t) :
    ¬ C.Justified l := by
  have := excise_loss (β := β) (R := R) (x := x) (τ := τ) (t := t) hne
  exact excise_not_justified_of_sharesGain hne (hTr.sharesGain hl' fun s => by linarith [hacc s]) hout hacc

end Excise

section Incidence

theorem incidence_invariance (D S : ℝ → ℝ) (t P : ℝ) :
    D (P + t) = S P ↔ D (P + t) = S ((P + t) - t) := by
  rw [add_sub_cancel_right]

theorem incidence_linear {a b c d t : ℝ} (hb : 0 < b) (hd : 0 < d) :
    let pb := (a - c + d * t) / (b + d)
    a - b * pb = c + d * (pb - t) ∧ pb - (a - c) / (b + d) = d * t / (b + d) ∧
      (a - c) / (b + d) - (pb - t) = b * t / (b + d) := by
  intro pb
  have hbd : b + d ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [pb] <;> field_simp <;> ring

theorem harberger_closed {a₁ a₂ b₁ b₂ K K₁ τ : ℝ} (hb : 0 < b₁ + b₂)
    (heq : a₁ - b₁ * K₁ - τ = a₂ - b₂ * (K - K₁)) :
    a₂ - b₂ * (K - K₁) = (a₂ * b₁ + a₁ * b₂ - b₁ * b₂ * K - b₂ * τ) / (b₁ + b₂) := by
  rw [eq_div_iff hb.ne']
  have : K₁ * (b₁ + b₂) = a₁ - a₂ + b₂ * K - τ := by linarith
  linear_combination b₂ * this

theorem harberger_open {a₁ b₁ r τ τ' : ℝ} (hb : 0 < b₁) (hτ : τ < τ') (hpos : 0 ≤ a₁ - r - τ') :
    let K₁ := fun τ => (a₁ - r - τ) / b₁
    a₁ - b₁ * K₁ τ - τ = r ∧
      a₁ * K₁ τ - b₁ * K₁ τ ^ 2 / 2 - (r + τ) * K₁ τ = b₁ * K₁ τ ^ 2 / 2 ∧
      b₁ * K₁ τ' ^ 2 / 2 < b₁ * K₁ τ ^ 2 / 2 := by
  intro K₁
  refine ⟨by simp only [K₁]; field_simp; ring, by simp only [K₁]; field_simp; ring, ?_⟩
  have h1 : K₁ τ' < K₁ τ := by
    simp only [K₁]
    exact div_lt_div_of_pos_right (by linarith) hb
  have h0 : 0 ≤ K₁ τ' := by simp only [K₁]; positivity
  have : K₁ τ' ^ 2 < K₁ τ ^ 2 := by nlinarith
  nlinarith

variable {W : World} {C : Contract W}

theorem incidence_only {l l' : C.Law} (h : ∀ s b, C.welfare l' s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l' = C.value T φ l :=
  Contract.value_congr h T φ

end Incidence

section Entities

noncomputable def npv (r I R : ℝ) : ℝ := -I + R / (1 + r)

theorem cashflow_neutral {r τ : ℝ} (hτ : τ < 1) (I R I' R' : ℝ) :
    -(1 - τ) * I + (1 - τ) * R / (1 + r) = (1 - τ) * npv r I R ∧
      ((1 - τ) * npv r I R ≤ (1 - τ) * npv r I' R' ↔ npv r I R ≤ npv r I' R') := by
  refine ⟨by unfold npv; ring, ?_⟩
  exact mul_le_mul_iff_of_pos_left (by linarith)

theorem ace_eq_cashflow {r τ I R : ℝ} (hr : 1 + r ≠ 0) :
    -I + (R - τ * (R - (1 + r) * I)) / (1 + r) = (1 - τ) * npv r I R := by
  unfold npv; field_simp; ring

theorem income_tax_distorts {R : ℝ → ℝ} {r τ It Io d : ℝ} (hr : 0 < r) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hIt : ∀ I, -I + (R I - τ * (R I - I)) / (1 + r) ≤ -It + (R It - τ * (R It - It)) / (1 + r))
    (hd : HasDerivAt R d It) (hIo : ∀ I, I ≠ Io → npv r I (R I) < npv r Io (R Io)) :
    npv r It (R It) < npv r Io (R Io) := by
  have h1r : 0 < 1 + r := by linarith

  have hq : ∀ I, R I - (1 + r - τ) / (1 - τ) * I ≤ R It - (1 + r - τ) / (1 - τ) * It := by
    intro I
    have := hIt I
    have h1τ : 0 < 1 - τ := by linarith
    have e1 : -I + (R I - τ * (R I - I)) / (1 + r) = (1 - τ) / (1 + r) * (R I - (1 + r - τ) / (1 - τ) * I) := by
      field_simp; ring
    have e2 : -It + (R It - τ * (R It - It)) / (1 + r) =
        (1 - τ) / (1 + r) * (R It - (1 + r - τ) / (1 - τ) * It) := by
      field_simp; ring
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hIo' : ∀ I, I ≠ Io → R I - (1 + r) * I < R Io - (1 + r) * Io := by
    intro I hI
    have := hIo I hI
    unfold npv at this
    have e : ∀ J, -J + R J / (1 + r) = (R J - (1 + r) * J) / (1 + r) := fun J => by field_simp; ring
    rw [e, e] at this
    exact (div_lt_div_iff_of_pos_right h1r).1 this
  have hne : (1 + r - τ) / (1 - τ) ≠ 1 + r := by
    intro h
    have h1τ : (1 - τ) ≠ 0 := by linarith
    rw [div_eq_iff h1τ] at h
    nlinarith
  have := MarketFailures.wedge_loss hq hd hIo' hne
  unfold npv
  have e : ∀ J, -J + R J / (1 + r) = (R J - (1 + r) * J) / (1 + r) := fun J => by field_simp; ring
  rw [e, e]
  exact (div_lt_div_iff_of_pos_right h1r).2 this

theorem debt_bias {r τ d d' : ℝ} (hrτ : 0 < r * τ) (hd : d < d') :
    (1 - d') * r + d' * (r * (1 - τ)) < (1 - d) * r + d * (r * (1 - τ)) ∧
      (1 - d) * (r * (1 - τ)) + d * (r * (1 - τ)) = r * (1 - τ) := by
  constructor
  · nlinarith
  · ring

def dbcftBase (D _X K _M _π : ℝ) : ℝ := D - K

def originBase (D X K M π : ℝ) : ℝ := D + X - K - π * M

theorem dbcft_shift_proof (D X K M π π' : ℝ) :
    dbcftBase D X K M π' = dbcftBase D X K M π ∧
      originBase D X K M π' - originBase D X K M π = -(π' - π) * M := by
  constructor
  · rfl
  · unfold originBase; ring

end Entities

section Gains

noncomputable def keepVal (V B rA τ : ℝ) : ℝ := V * (1 + rA) - τ * (V * (1 + rA) - B)

noncomputable def switchVal (V B r τ : ℝ) : ℝ := (V - τ * (V - B)) * (1 + r * (1 - τ))

theorem lock_in_iff {V rA r τ : ℝ} (hV : 0 < V) (hτ : τ < 1) :
    keepVal V 0 rA τ < switchVal V 0 r τ ↔ rA < r * (1 - τ) := by
  have e : switchVal V 0 r τ - keepVal V 0 rA τ = V * (1 - τ) * (r * (1 - τ) - rA) := by
    unfold switchVal keepVal; ring
  have hp : 0 < V * (1 - τ) := mul_pos hV (by linarith)
  constructor
  · intro h
    have : 0 < V * (1 - τ) * (r * (1 - τ) - rA) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 hp
    linarith
  · intro h
    have : 0 < V * (1 - τ) * (r * (1 - τ) - rA) := mul_pos hp (by linarith)
    linarith

theorem lock_in {V r τ : ℝ} (hV : 0 < V) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r) :
    r * (1 - τ / 2) < r ∧ switchVal V 0 r τ < keepVal V 0 (r * (1 - τ / 2)) τ := by
  constructor
  · nlinarith
  · have e : keepVal V 0 (r * (1 - τ / 2)) τ - switchVal V 0 r τ = V * (1 - τ) * (r * τ / 2) := by
      unfold switchVal keepVal; ring
    have : 0 < V * (1 - τ) * (r * τ / 2) := by
      have : 0 < 1 - τ := by linarith
      positivity
    linarith

noncomputable def retroKeep (V B rA r τ : ℝ) : ℝ := V * (1 + rA * (1 - τ)) - τ * (V - B) * (1 + r * (1 - τ))

theorem retrospective_neutral (V B rA r τ : ℝ) :
    switchVal V B r τ - retroKeep V B rA r τ = (1 - τ) * V * (r - rA) := by
  unfold switchVal retroKeep; ring

theorem stepup_forgives (V B rA τ : ℝ) :
    V * (1 + rA) - keepVal V B rA τ = τ * (V * (1 + rA) - B) ∧
      switchVal 1 0 (1 / 10) (1 / 4) < 1 * (1 + 0) := by
  constructor
  · unfold keepVal; ring
  · norm_num [switchVal]

theorem nominal_gain_real_loss {V B π : ℝ} (h1 : B < V) (h2 : V < B * (1 + π)) : 0 < V - B ∧ V - B * (1 + π) < 0 :=
  ⟨by linarith, by linarith⟩

end Gains

section Wealth

theorem wealth_as_return_tax {r : ℝ} (hr : r ≠ 0) (w A : ℝ) : w * A = w / r * (r * A) := by
  field_simp

theorem wealth_tax_heavier_on_low_return {w r₁ r₂ : ℝ} (hw : 0 ≤ w) (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) :
    w / r₂ ≤ w / r₁ :=
  div_le_div_of_nonneg_left hw h1 h12

theorem immortal_equiv {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) (r : ℝ) :
    ((1 + r) * (1 - Lineages.annualRate τ G)) ^ G = (1 + r) ^ G * (1 - τ) := by
  rw [mul_pow, (Lineages.annualRate_equiv hτ0 hτ1 hG).1]

end Wealth

section Filing

theorem split_le {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {k y : ℝ} (hk : 1 ≤ k)
    (hy : 0 ≤ y) : k * T (y / k) ≤ T y := by
  have hk0 : 0 < k := by linarith
  have ha : (0 : ℝ) ≤ 1 / k := by positivity
  have hb : (0 : ℝ) ≤ 1 - 1 / k := by rw [sub_nonneg, div_le_one hk0]; exact hk
  have h := hT.2 (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (le_refl (0 : ℝ))) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h
  have e : 1 / k * y = y / k := by ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hk0.le
  have e2 : k * (1 / k * T y) = T y := by field_simp
  linarith

theorem split_strictAnti {T : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {k k' y : ℝ}
    (hk : 1 ≤ k) (hkk : k < k') (hy : 0 < y) : k' * T (y / k') < k * T (y / k) := by
  have hk0 : 0 < k := by linarith
  have hk'0 : 0 < k' := by linarith
  have hyk : 0 < y / k := div_pos hy hk0
  have ha : (0 : ℝ) < k / k' := div_pos hk0 hk'0
  have hb : (0 : ℝ) < 1 - k / k' := by rw [sub_pos, div_lt_one hk'0]; exact hkk
  have h := hT.2 (Set.mem_Ici.2 hyk.le) (Set.mem_Ici.2 (le_refl (0 : ℝ))) hyk.ne' ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h
  have e : k / k' * (y / k) = y / k' := by field_simp
  rw [e] at h
  have := mul_lt_mul_of_pos_left h hk'0
  have e2 : k' * (k / k' * T (y / k)) = k * T (y / k) := by field_simp
  linarith

end Filing

section Robots

theorem robot_choice {α p τ β : ℝ} (hβ : 0 < β) (k : ℝ) :
    (α - p - τ) * k - β * k ^ 2 / 2 ≤
      (α - p - τ) * ((α - p - τ) / β) - β * ((α - p - τ) / β) ^ 2 / 2 := by
  have e : (α - p - τ) * ((α - p - τ) / β) - β * ((α - p - τ) / β) ^ 2 / 2 -
      ((α - p - τ) * k - β * k ^ 2 / 2) = β * (k - (α - p - τ) / β) ^ 2 / 2 := by
    field_simp; ring
  have : 0 ≤ β * (k - (α - p - τ) / β) ^ 2 / 2 := by positivity
  linarith

theorem robot_effects {α p τ β γ w₀ : ℝ} (hβ : 0 < β) :
    let k := fun τ => (α - p - τ) / β
    ((α - p) * k 0 - β * k 0 ^ 2 / 2) - ((α - p) * k τ - β * k τ ^ 2 / 2) = τ ^ 2 / (2 * β) ∧
      (w₀ - γ * k τ) - (w₀ - γ * k 0) = γ * τ / β := by
  intro k
  constructor <;> simp only [k] <;> field_simp <;> ring

theorem grt_short_run {gR gO γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hg : gO < gR) (hgO : 0 ≤ gO) :
    ∃ τ, 0 < τ ∧ 0 < gR * (γ * τ / β) - gO * (γ * τ / β + τ ^ 2 / (2 * β)) := by
  set D := gR - gO with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  set τ := γ * D / (gO + 1) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have h1 : gO * τ ≤ γ * D := by
    rw [hτ, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hγ hD0]
  refine ⟨τ, hτ0, ?_⟩
  have e : gR * (γ * τ / β) - gO * (γ * τ / β + τ ^ 2 / (2 * β)) = τ / β * (γ * D - gO * τ / 2) := by
    rw [hD]; field_simp; ring
  rw [e]
  have : 0 < γ * D - gO * τ / 2 := by nlinarith [mul_pos hγ hD0]
  positivity

theorem grt_long_run {g gR γ β τ : ℝ} (hβ : 0 < β) (hg : 0 < g) (hτ : τ ≠ 0) :
    gR * (0 * τ / β) - g * (0 * τ / β + τ ^ 2 / (2 * β)) < 0 ∧
      g * (γ * τ / β) - g * (γ * τ / β + τ ^ 2 / (2 * β)) < 0 := by
  have : 0 < g * (τ ^ 2 / (2 * β)) := by have := pow_pos (abs_pos.2 hτ) 2; rw [sq_abs] at this; positivity
  have e1 : gR * (0 * τ / β) - g * (0 * τ / β + τ ^ 2 / (2 * β)) = -(g * (τ ^ 2 / (2 * β))) := by ring
  have e2 : g * (γ * τ / β) - g * (γ * τ / β + τ ^ 2 / (2 * β)) = -(g * (τ ^ 2 / (2 * β))) := by ring
  constructor <;> linarith

end Robots

section Expenditures

theorem convex_incr {T : ℝ → ℝ} (hT : ConvexOn ℝ Set.univ T) {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    T (a + d) + T b ≤ T a + T (b + d) := by
  rcases (add_nonneg (sub_nonneg.2 hab) hd).eq_or_lt with hL | hL
  · have hba : b = a := by linarith
    have hd0 : d = 0 := by linarith
    subst hba hd0
    simp
  have hL' : b - a + d ≠ 0 := hL.ne'
  have hlam : 0 ≤ (b - a) / (b - a + d) := div_nonneg (sub_nonneg.2 hab) hL.le
  have hmu : 0 ≤ d / (b - a + d) := div_nonneg hd hL.le
  have hsum : (b - a) / (b - a + d) + d / (b - a + d) = 1 := by rw [← add_div]; exact div_self hL'
  have hsum' : d / (b - a + d) + (b - a) / (b - a + d) = 1 := by linarith
  have h1 := hT.2 (Set.mem_univ a) (Set.mem_univ (b + d)) hlam hmu hsum
  have h2 := hT.2 (Set.mem_univ a) (Set.mem_univ (b + d)) hmu hlam hsum'
  simp only [smul_eq_mul] at h1 h2
  have e1 : (b - a) / (b - a + d) * a + d / (b - a + d) * (b + d) = a + d := by field_simp; ring
  have e2 : d / (b - a + d) * a + (b - a) / (b - a + d) * (b + d) = b := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : (b - a) / (b - a + d) * T a + d / (b - a + d) * T a = T a := by rw [← add_mul, hsum, one_mul]
  have e4 : d / (b - a + d) * T (b + d) + (b - a) / (b - a + d) * T (b + d) = T (b + d) := by
    rw [← add_mul, hsum', one_mul]
  linarith

theorem deduction_rises {T : ℝ → ℝ} (hT : ConvexOn ℝ Set.univ T) {y y' d : ℝ} (hd : 0 ≤ d) (hy : y ≤ y') :
    T y - T (y - d) ≤ T y' - T (y' - d) := by
  have := convex_incr hT (a := y - d) (b := y' - d) (by linarith) hd
  simp only [sub_add_cancel] at this
  linarith

theorem deduction_wrong_rate {u : ℝ → ℝ} {m e gm go d : ℝ} (hgm : ∀ g, u g - (1 - m) * g ≤ u gm - (1 - m) * gm)
    (hd : HasDerivAt u d gm) (hgo : ∀ g, g ≠ go → u g - (1 - e) * g < u go - (1 - e) * go) (hme : m ≠ e) :
    u gm - (1 - e) * gm < u go - (1 - e) * go :=
  MarketFailures.wedge_loss hgm hd hgo fun h => hme (by linarith)

end Expenditures

section Transactions

noncomputable def saleSurplus (vb vs t : ℝ) : ℝ := if t ≤ vb - vs then vb - vs else 0

theorem transfer_tax_blocks {vb vs t : ℝ} (h0 : 0 < vb - vs) (ht : vb - vs < t) :
    saleSurplus vb vs t = 0 ∧ saleSurplus vb vs 0 = vb - vs := by
  constructor
  · simp [saleSurplus, not_le.2 ht]
  · simp [saleSurplus, h0.le]

theorem land_value_tax_neutral (vb vs L : ℝ) : (vb - L) - (vs - L) = vb - vs := by ring

end Transactions

section Gifts

theorem gift_loophole {G τ r : ℝ} (hG : 0 < G) (hτ : 0 < τ) (hr : 0 < 1 + r) :
    (1 - τ) * G * (1 + r) < G * (1 + r) ∧ (1 - τ) * G * (1 + r) = (1 - τ) * (G * (1 + r)) := by
  constructor
  · nlinarith [mul_pos (mul_pos hτ hG) hr]
  · ring

theorem superadd_of_convex {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : T a + T b ≤ T (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [h0]
  have hab := Set.mem_Ici.2 hs.le
  have z0 := Set.mem_Ici.2 (le_refl (0 : ℝ))
  have hpa : 0 ≤ a / (a + b) := div_nonneg ha hs.le
  have hpb : 0 ≤ b / (a + b) := div_nonneg hb hs.le
  have h1 := hT.2 hab z0 hpa hpb (by rw [← add_div]; exact div_self hs.ne')
  have h2 := hT.2 hab z0 hpb hpa (by rw [← add_div, add_comm]; exact div_self hs.ne')
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h1 h2
  have e1 : a / (a + b) * (a + b) = a := by field_simp
  have e2 : b / (a + b) * (a + b) = b := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have e3 : a / (a + b) * T (a + b) + b / (a + b) * T (a + b) = T (a + b) := by field_simp
  linarith

theorem split_gifts_le {ι : Type*} {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) (s : Finset ι)
    (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, T (g i) ≤ T (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hga := hg a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have := superadd_of_convex hT h0 hga hs
    linarith

theorem cumulation (T : ℝ → ℝ) (Gc : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (T (Gc (k + 1)) - T (Gc k)) = T (Gc n) - T (Gc 0) :=
  Finset.sum_range_sub (fun k => T (Gc k)) n

theorem gst_equal {τ τg : ℝ} (hτ : τ ≠ 1) : (1 - τ) * (1 - τg) = (1 - τ) * (1 - τ) ↔ τg = τ := by
  have h : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  constructor
  · intro e
    have := mul_left_cancel₀ h e
    linarith
  · rintro rfl
    rfl

end Gifts

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)
open Tax (SAlloc SUL SUH SAdmissible)

theorem crossing_consistent : SingleCrossing fun k y => y / ((k : ℝ) + 1) := by
  intro i j hij y y' _ hy
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  have e1 : y' / ((j : ℝ) + 1) - y / ((j : ℝ) + 1) = (y' - y) / ((j : ℝ) + 1) := by ring
  have e2 : y' / ((i : ℝ) + 1) - y / ((i : ℝ) + 1) = (y' - y) / ((i : ℝ) + 1) := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by linarith) hi hij'

noncomputable def v3 (k : ℕ) (y : ℝ) : ℝ := y ^ 2 / (2 * ((k : ℝ) + 1))

theorem v3_deriv (k : ℕ) (y : ℝ) : HasDerivAt (v3 k) (y / ((k : ℝ) + 1)) y := by
  have hk : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have := (hasDerivAt_pow 2 y).div_const (2 * ((k : ℝ) + 1))
  refine this.congr_deriv ?_
  field_simp
  ring

noncomputable def c3 (k : ℕ) : ℝ := if k = 0 then 23 / 24 else if k = 1 then 35 / 24 else 31 / 12

noncomputable def y3 (k : ℕ) : ℝ := if k = 0 then 1 / 2 else if k = 1 then 3 / 2 else 3

theorem s3_admissible : ICn v3 2 c3 y3 ∧ Budn (fun _ => 1) 2 0 c3 y3 := by
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · interval_cases i <;> interval_cases j <;> norm_num [v3, c3, y3]
  · norm_num [Budn, Finset.sum_range_succ, c3, y3]

theorem s3_shape :
    c3 0 - v3 0 (y3 0) = 5 / 6 ∧ c3 1 - v3 1 (y3 1) = 43 / 48 ∧ c3 2 - v3 2 (y3 2) = 13 / 12 ∧
      1 - y3 0 / ((0 : ℕ) + 1 : ℝ) = 1 / 2 ∧ 1 - y3 1 / ((1 : ℕ) + 1 : ℝ) = 1 / 4 ∧
      1 - y3 2 / ((2 : ℕ) + 1 : ℝ) = 0 := by
  norm_num [v3, c3, y3]

theorem s3_identity (c y : ℕ → ℝ) :
    3 * (c 0 - v3 0 (y 0)) + 2 * ((c 1 - v3 1 (y 1)) - (c 0 - v3 1 (y 0))) +
        ((c 2 - v3 2 (y 2)) - (c 1 - v3 2 (y 1))) + ((y 0 + y 1 + y 2) - (c 0 + c 1 + c 2)) +
        (y 0 - 1 / 2) ^ 2 + (y 1 - 3 / 2) ^ 2 / 3 + (y 2 - 3) ^ 2 / 6 = 5 / 2 := by
  simp only [v3]; norm_num; ring

theorem s3_bound {c y : ℕ → ℝ} (hIC : ICn v3 2 c y) (hB : Budn (fun _ => 1) 2 0 c y) :
    c 0 - v3 0 (y 0) ≤ 5 / 6 := by
  have h1 := hIC 1 (by norm_num) 0 (by norm_num)
  have h2 := hIC 2 le_rfl 1 (by norm_num)
  have hb : (y 0 + y 1 + y 2) - (c 0 + c 1 + c 2) ≥ 0 := by
    simp only [Budn, Finset.sum_range_succ, Finset.sum_range_zero] at hB
    linarith
  have := s3_identity c y
  nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]

theorem s3_unique {c y : ℕ → ℝ} (hIC : ICn v3 2 c y) (hB : Budn (fun _ => 1) 2 0 c y)
    (h : c 0 - v3 0 (y 0) = 5 / 6) : ∀ k ≤ 2, c k - v3 k (y k) = c3 k - v3 k (y3 k) := by
  have h1 := hIC 1 (by norm_num) 0 (by norm_num)
  have h2 := hIC 2 le_rfl 1 (by norm_num)
  have hb : (y 0 + y 1 + y 2) - (c 0 + c 1 + c 2) ≥ 0 := by
    simp only [Budn, Finset.sum_range_succ, Finset.sum_range_zero] at hB
    linarith
  have hid := s3_identity c y
  have q0 : (y 0 - 1 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have q1 : (y 1 - 3 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have s1 : (c 1 - v3 1 (y 1)) - (c 0 - v3 1 (y 0)) = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have s2 : (c 2 - v3 2 (y 2)) - (c 1 - v3 2 (y 1)) = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have hy0 : y 0 = 1 / 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q0; linarith
  have hy1 : y 1 = 3 / 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q1; linarith
  intro k hk
  interval_cases k
  · rw [h]; norm_num [v3, c3, y3]
  · have e : c 1 - v3 1 (y 1) = c 0 - v3 0 (y 0) + (v3 0 (y 0) - v3 1 (y 0)) := by linarith
    rw [e, h, hy0]; norm_num [v3, c3, y3]
  · have e : c 2 - v3 2 (y 2) = c 0 - v3 0 (y 0) + (v3 0 (y 0) - v3 1 (y 0)) + (v3 1 (y 1) - v3 2 (y 1)) := by
      linarith
    rw [e, h, hy0, hy1]; norm_num [v3, c3, y3]

noncomputable def w3 (A : (ℕ → ℝ) × (ℕ → ℝ)) (_ : Fin 3) (b : B3) : ℝ := A.1 b.val - v3 b.val (A.2 b.val)

noncomputable abbrev s3C : Contract world :=
  econS ((ℕ → ℝ) × (ℕ → ℝ)) {A | ICn v3 2 A.1 A.2 ∧ Budn (fun _ => 1) 2 0 A.1 A.2} w3

theorem s3_justified : s3C.Justified (c3, y3) ∧ BadMinority s3C := by
  refine ⟨⟨s3_admissible, fun l' hl' hsup => ?_⟩, econS_badMinority⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply _ (chooser_min (5 / 6))).and (Filter.eventually_ge_atTop 1)).exists
  rw [econS_value hT1, econS_value hT1] at hT
  simp only [Fin.sum_univ_three, w3] at hT
  have hS := s3_shape
  have hval : ∀ k : ℕ, min (c3 k - v3 k (y3 k)) (5 / 6) = 5 / 6 ∨ k > 2 := by
    intro k
    rcases Nat.lt_or_ge 2 k with h | h
    · exact Or.inr h
    · left; interval_cases k <;> simp only [hS.1, hS.2.1, hS.2.2.1] <;> norm_num
  have m0 := min_le_left (l'.1 0 - v3 0 (l'.2 0)) (5 / 6)
  have m0' := min_le_right (l'.1 0 - v3 0 (l'.2 0)) (5 / 6)
  have m1 := min_le_right (l'.1 1 - v3 1 (l'.2 1)) (5 / 6)
  have m2 := min_le_right (l'.1 2 - v3 2 (l'.2 2)) (5 / 6)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hT
  rw [(hval 0).resolve_right (by norm_num), (hval 1).resolve_right (by norm_num),
    (hval 2).resolve_right (by norm_num)] at hT
  have hb := s3_bound hl'.1 hl'.2
  have h0 : l'.1 0 - v3 0 (l'.2 0) = 5 / 6 := by linarith
  have heq := s3_unique hl'.1 hl'.2 h0
  have hw : ∀ s b, s3C.welfare l' s b = s3C.welfare (c3, y3) s b := fun s b => by
    show w3 l' s b = w3 (c3, y3) s b
    simp only [w3]
    exact heq b.val (Nat.lt_succ_iff.1 b.isLt)
  obtain ⟨T', hT'⟩ := hlt.exists
  rw [Contract.value_congr hw] at hT'
  exact lt_irrefl _ hT'

theorem v3_crossing : SingleCrossing v3 := by
  intro i j hij y y' hy hyy
  have hd : 0 ≤ y' ^ 2 - y ^ 2 := by nlinarith
  have hi : (0 : ℝ) < 2 * ((i : ℝ) + 1) := by positivity
  have hij' : 2 * ((i : ℝ) + 1) ≤ 2 * ((j : ℝ) + 1) := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have e : ∀ k : ℕ, v3 k y' - v3 k y = (y' ^ 2 - y ^ 2) / (2 * ((k : ℝ) + 1)) := fun k => by
    simp only [v3]; ring
  rw [e, e]
  exact div_le_div_of_nonneg_left hd hi hij'

theorem s3_nTypes : NTypes s3C Finset.univ (fun b => b.val) v3 2 (fun _ => 1) 0 id where
  ty_le b _ := Nat.lt_succ_iff.1 b.isLt
  w_pos _ _ := one_pos
  inside _ _ _ _ := rfl
  outside _ _ _ b hb := absurd (Finset.mem_univ b) hb
  rich c y hIC hB := ⟨(c, y), ⟨hIC, hB⟩, rfl⟩

theorem s3_top (l : (ℕ → ℝ) × (ℕ → ℝ)) (hl : s3C.Justified l) (hy0 : 0 ≤ l.2 2) : ¬ l.2 2 < 3 := by
  have : Nonempty s3C.State := ⟨(0 : Fin 3)⟩
  refine Justified.top_not_below s3_nTypes ⟨0, Finset.mem_univ _⟩ v3_crossing (ys := 3) (fun y hy => ?_) hl
    hl.1.1 hl.1.2 hy0
  have : 0 < (y - 3) ^ 2 := by have := sub_ne_zero.2 hy; positivity
  simp only [v3]
  norm_num
  nlinarith

noncomputable def wX (A : SAlloc) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then SUL Tax.Models.vLq Tax.Models.hq A - harm (1 / 4) 1 1 A
  else if b = 1 then SUH Tax.Models.vHq Tax.Models.hq A - harm (1 / 4) 1 1 A else 0

def tyX (b : B3) : Bool := decide (b = 1)

noncomputable abbrev xC : Contract world :=
  econS SAlloc {A | SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A} wX

theorem wt_econS {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} (i : Bool) :
    wt (econS L F w) {0, 1} tyX i = 1 := by
  cases i <;> simp [wt, tyX, Finset.filter_insert, Finset.filter_singleton]

theorem x_twoTypes : TwoTypesX xC {0, 1} tyX Tax.Models.vLq Tax.Models.vHq Tax.Models.hq 1 (1 / 4) 0 id where
  wL_pos := by rw [wt_econS]; norm_num
  wH_pos := by rw [wt_econS]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [wt_econS, wt_econS]
    rcases hb with rfl | rfl <;> simp [wX, tyX]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wX]
  rich := fun A hA => ⟨A, by rw [wt_econS, wt_econS] at hA; exact hA, rfl⟩

theorem xo_unique : ∀ x, x ≠ 1 / 2 →
    Tax.Models.hq x - (1 + 1 / 4 * (1 + 1)) * x < Tax.Models.hq (1 / 2) - (1 + 1 / 4 * (1 + 1)) * (1 / 2) := by
  intro x hx
  have : 0 < (x - 1 / 2) ^ 2 := by have := sub_ne_zero.2 hx; positivity
  simp only [Tax.Models.hq]
  nlinarith

noncomputable def Amkt : SAlloc := ⟨1, 0, 1, 2, 1, 1⟩

theorem Amkt_admissible :
    SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 Amkt := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Amkt, Tax.SUL, Tax.SUH, Tax.SBudget, Tax.Models.vLq, Tax.Models.vHq, Tax.Models.hq]

theorem x_consistent : ¬ xC.Justified Amkt ∧ BadMinority xC := by
  refine ⟨fun h => ?_, econS_badMinority⟩
  have : Nonempty xC.State := ⟨(0 : Fin 3)⟩
  have hx := Justified.charge_exact x_twoTypes (xo := 1 / 2) (by norm_num)
    (by rw [wt_econS, wt_econS]; exact xo_unique) h (by rw [wt_econS, wt_econS]; exact Amkt_admissible)
  norm_num [Amkt] at hx

noncomputable def qP : B3 → ℝ := ![0, 3 / 5, 3 / 5]

noncomputable def wP (p : ℝ) (_ : Fin 3) (b : B3) : ℝ := partOwn 1 (qP b) p + 1 / 3 * partRev 1 qP p

noncomputable abbrev pC : Contract world := econS ℝ Set.univ wP

theorem p_rateLaws : RateLaws pC Finset.univ id (fun b p => partOwn 1 (qP b) p) (partRev 1 qP) (fun _ => 1 / 3) where
  inside _ _ _ _ := rfl
  outside _ _ _ b hb := absurd (Finset.mem_univ b) hb
  sh_nonneg _ _ := by norm_num

theorem nit_not_justified : ¬ pC.Justified (1 / 2) ∧ BadMinority pC := by
  have : Nonempty pC.State := ⟨(0 : Fin 3)⟩
  refine ⟨Justified.not_past_peak p_rateLaws (τ' := 2 / 5) (Set.mem_univ _) ?_ ?_ ?_, econS_badMinority⟩
  · norm_num [partRev, Fin.sum_univ_three, qP]
  · exact fun b _ => partOwn_anti 1 (qP b) (by norm_num)
  · exact ⟨0, Finset.mem_univ _, by norm_num [partOwn, qP]⟩

noncomputable def wDS (τ : ℝ) (_ : Fin 3) (_ : B3) : ℝ :=
  (2 * (1 - τ) ^ 2 / 2 + τ * (1 / 2)) + 1 / 3 * (3 * dsRev 2 (1 / 2) τ)

noncomputable abbrev dsC : Contract world := econS ℝ Set.univ wDS

theorem ds_rateLaws :
    RateLaws dsC Finset.univ id (fun _ τ => 2 * (1 - τ) ^ 2 / 2 + τ * (1 / 2)) (fun τ => 3 * dsRev 2 (1 / 2) τ)
      (fun _ => 1 / 3) where
  inside _ _ _ _ := rfl
  outside _ _ _ b hb := absurd (Finset.mem_univ b) hb
  sh_nonneg _ _ := by norm_num

theorem ds_not_justified : dsPeak 2 (1 / 2) = 3 / 8 ∧ ¬ dsC.Justified (3 / 4) ∧ BadMinority dsC := by
  have : Nonempty dsC.State := ⟨(0 : Fin 3)⟩
  refine ⟨by norm_num [dsPeak], Justified.not_past_peak ds_rateLaws (τ' := 3 / 8) (Set.mem_univ _) ?_ ?_ ?_,
    econS_badMinority⟩
  · norm_num [dsRev]
  · exact fun _ _ => top_welfare_anti (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨0, Finset.mem_univ _, by norm_num⟩

noncomputable def wE (t : ℝ) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (4 - t ^ 2) / 2 else if b = 1 then (4 - t ^ 2) / 2 - (2 - t) else 0

noncomputable abbrev eC : Contract world := econS ℝ {0, 1 / 2} wE

theorem internality_welfare (t : ℝ) : 2 * (2 - t) - (2 - t) ^ 2 / 2 - t * (2 - t) + t * (2 - t) = (4 - t ^ 2) / 2 := by
  ring

theorem excise_internality : eC.Superior (1 / 2) 0 ∧ ¬ eC.Justified 0 ∧ BadMinority eC := by
  have hsup : eC.Superior (1 / 2) 0 := by
    refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, id, chooser_id,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, wE]
      norm_num
      have := Contract.two_contract hφ (p := 1) (q := 1) (c := 0) (a := 2) (x := 3 / 8) (y := 15 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this
      linarith
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, wE, id]
      norm_num
  exact ⟨hsup, fun h => h.2 (1 / 2) (by simp) hsup, econS_badMinority⟩

noncomputable def wSz (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![3 / 2, 3 / 2, 1] b else ![6 / 5, 6 / 5, 6 / 5] b

theorem saez_split :
    (econS Bool Set.univ wSz).Justified true ∧ (econS Bool Set.univ wSz).Justified false ∧
      BadMinority (econS Bool Set.univ wSz) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wSz]
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (6 / 5)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wSz, min_def]

end Models

@[deprecated (since := "2026-12-11")] alias not_justified_of_deadweight := MarketFailures.not_justified_of_deadweight
@[deprecated (since := "2026-12-11")] alias RateLaws := Contract.RateLaws
@[deprecated (since := "2026-12-11")] alias Justified.not_past_peak := Contract.Justified.not_past_peak
@[deprecated (since := "2026-12-11")] alias wedge_loss := MarketFailures.wedge_loss
@[deprecated (since := "2026-12-11")] alias not_justified_of_wedge := MarketFailures.not_justified_of_wedge

end Lex.TaxBases
