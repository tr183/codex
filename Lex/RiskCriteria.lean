import Lex.CoreOD

open Finset Filter

namespace Lex.RiskCriteria

section Finite

variable {I J : Type} [Fintype I] [Fintype J]

def Worsens (p x : I → ℝ) (q y : J → ℝ) : Prop :=
  ∃ M : I → J → ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = p i) ∧ (∀ j, ∑ i, M i j = q j) ∧
    ∀ i, ∑ j, M i j * y j ≤ p i * x i

def AddsRisk (p x : I → ℝ) (q y : J → ℝ) : Prop :=
  ∃ M : I → J → ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = p i) ∧ (∀ j, ∑ i, M i j = q j) ∧
    ∀ i, ∑ j, M i j * y j = p i * x i

theorem row_le {φ : ℝ → ℝ} (hφ : Chooser φ) {m y : J → ℝ} {P X : ℝ} (hm : ∀ j, 0 ≤ m j) (hP : ∑ j, m j = P)
    (hX : ∑ j, m j * y j ≤ P * X) : ∑ j, m j * φ (y j) ≤ P * φ X := by
  have hP0 : 0 ≤ P := hP ▸ sum_nonneg fun j _ => hm j
  rcases hP0.eq_or_lt with h0 | hpos
  · have hz : ∀ j ∈ univ, m j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => hm j).1 (hP.trans h0.symm)
    rw [sum_eq_zero fun j hj => by rw [hz j hj, zero_mul], ← h0, zero_mul]
  · have h1 : ∑ j, m j / P = 1 := by rw [← sum_div, hP, div_self hpos.ne']
    have key := hφ.2.le_map_sum (t := univ) (w := fun j => m j / P) (p := y)
      (fun j _ => div_nonneg (hm j) hP0) h1 (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at key
    have e1 : ∑ j, m j / P * φ (y j) = (∑ j, m j * φ (y j)) / P := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, m j / P * y j = (∑ j, m j * y j) / P := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    rw [e1, e2] at key
    have h2 : (∑ j, m j * y j) / P ≤ X := by rw [div_le_iff₀ hpos]; linarith
    have h3 := key.trans (hφ.1 h2)
    rw [div_le_iff₀ hpos] at h3
    linarith

theorem le_of_worsens {p x : I → ℝ} {q y : J → ℝ} (h : Worsens p x q y) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ j, q j * φ (y j) ≤ ∑ i, p i * φ (x i) := by
  obtain ⟨M, h0, hr, hc, hb⟩ := h
  calc ∑ j, q j * φ (y j) = ∑ j, ∑ i, M i j * φ (y j) :=
        sum_congr rfl fun j _ => by rw [← hc j, sum_mul]
    _ = ∑ i, ∑ j, M i j * φ (y j) := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => row_le hφ (h0 i) (hr i) (hb i)

theorem chooser_inf' [Nonempty I] (a g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    Chooser fun z => univ.inf' univ_nonempty fun i => a i + g i * z := by
  refine ⟨fun z z' hz => ?_, convex_univ, fun z _ z' _ s t hs ht hst => ?_⟩
  · refine le_inf' _ _ fun i hi => (inf'_le _ hi).trans ?_
    have := mul_le_mul_of_nonneg_left hz (hg i)
    linarith
  · refine le_inf' _ _ fun i hi => ?_
    have h1 := mul_le_mul_of_nonneg_left (inf'_le (fun i => a i + g i * z) hi) hs
    have h2 := mul_le_mul_of_nonneg_left (inf'_le (fun i => a i + g i * z') hi) ht
    simp only [smul_eq_mul]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    have : t = 1 - s := by linarith
    subst this; ring

def Splits (J : Type) [Fintype J] (p : I → ℝ) : Set (I → J → ℝ) := {M | (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = p i}

omit [Fintype I] in
theorem splits_convex (p : I → ℝ) : Convex ℝ (Splits J p) := by
  intro M hM N hN s t hs ht hst
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hM.1 i j)) (mul_nonneg ht (hN.1 i j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hM.2 i, hN.2 i]
    rw [← add_mul, hst, one_mul]

omit [Fintype I] in
theorem splits_compact (p : I → ℝ) : IsCompact (Splits J p) := by
  have hsub : Splits J p ⊆ Set.pi Set.univ fun i => Set.pi Set.univ fun _ : J => Set.Icc 0 (p i) := by
    intro M hM i _ j _
    exact ⟨hM.1 i j, hM.2 i ▸ single_le_sum (f := M i) (fun j _ => hM.1 i j) (mem_univ j)⟩
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have e : Splits J p = (⋂ i, ⋂ j, {M : I → J → ℝ | 0 ≤ M i j}) ∩ ⋂ i, {M : I → J → ℝ | ∑ j, M i j = p i} := by
    ext M; simp [Splits]
  rw [e]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter (isClosed_iInter fun i => ?_)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const

def colsRows (y : J → ℝ) : (I → J → ℝ) →ₗ[ℝ] (J → ℝ) × (I → ℝ) where
  toFun M := (fun j => ∑ i, M i j, fun i => ∑ j, M i j * y j)
  map_add' M N := by
    ext k <;> simp [sum_add_distrib, add_mul]
  map_smul' c M := by
    ext k <;> simp [mul_sum, mul_assoc]

theorem prefers_iff_worsens {p x : I → ℝ} {q y : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    (∀ φ, Chooser φ → ∑ j, q j * φ (y j) ≤ ∑ i, p i * φ (x i)) ↔ Worsens p x q y := by
  classical
  refine ⟨fun h => ?_, fun h φ hφ => le_of_worsens h hφ⟩
  have hconst : ∀ c : ℝ, Chooser fun _ => c := fun c => ⟨monotone_const, concaveOn_const c convex_univ⟩
  have hm1 := h _ (hconst 1)
  have hm2 := h _ (hconst (-1))
  simp only [mul_one, mul_neg, sum_neg_distrib, neg_le_neg_iff] at hm1 hm2
  have hmass : ∑ j, q j = ∑ i, p i := le_antisymm hm1 hm2
  rcases isEmpty_or_nonempty I with hI | hI
  · have hq0 : ∀ j ∈ univ, q j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => hq j).1 (by rw [hmass]; simp)
    exact ⟨fun i _ => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun j => by simp [hq0 j (mem_univ j)], fun i => isEmptyElim i⟩
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have hp0 : ∀ i ∈ univ, p i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hp i).1 (by rw [← hmass]; simp)
    exact ⟨fun _ j => isEmptyElim j, fun _ j => isEmptyElim j, fun i => by simp [hp0 i (mem_univ i)],
      fun j => isEmptyElim j, fun i => by simp [hp0 i (mem_univ i)]⟩
  by_contra hno
  let A := (colsRows (I := I) y)
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  let K : Set ((J → ℝ) × (I → ℝ)) := A '' Splits J p
  let B : Set ((J → ℝ) × (I → ℝ)) := {c | c.1 = q ∧ ∀ i, c.2 i ≤ p i * x i}
  have hKc : IsCompact K := (splits_compact p).image hAc
  have hKv : Convex ℝ K := (splits_convex p).linear_image A
  have hBv : Convex ℝ B := by
    intro c hc d hd s t hs ht hst
    refine ⟨?_, fun i => ?_⟩
    · show s • c.1 + t • d.1 = q
      rw [hc.1, hd.1, ← add_smul, hst, one_smul]
    · show s * c.2 i + t * d.2 i ≤ _
      have h1 := mul_le_mul_of_nonneg_left (hc.2 i) hs
      have h2 := mul_le_mul_of_nonneg_left (hd.2 i) ht
      calc _ ≤ s * (p i * x i) + t * (p i * x i) := add_le_add h1 h2
        _ = p i * x i := by rw [← add_mul, hst, one_mul]
  have hBc : IsClosed B := by
    have e : B = {c | c.1 = q} ∩ ⋂ i, {c | c.2 i ≤ p i * x i} := by ext c; simp [B]
    rw [e]
    exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have hd : Disjoint K B := by
    rw [Set.disjoint_left]
    rintro _ ⟨M, hM, rfl⟩ hB
    exact hno ⟨M, hM.1, hM.2, fun j => congrFun hB.1 j, hB.2⟩
  obtain ⟨f, u, v, hfK, huv, hfB⟩ := geometric_hahn_banach_compact_closed hKv hKc hBv hBc hd
  let β : J → ℝ := fun j => f (Pi.single j 1, 0)
  let g : I → ℝ := fun i => f (0, Pi.single i 1)
  have hf : ∀ c : (J → ℝ) × (I → ℝ), f c = ∑ j, c.1 j * β j + ∑ i, c.2 i * g i := by
    intro c
    have e : c = ∑ j, c.1 j • ((Pi.single j 1, 0) : (J → ℝ) × (I → ℝ)) +
        ∑ i, c.2 i • ((0, Pi.single i 1) : (J → ℝ) × (I → ℝ)) := by
      ext k
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, β, g]

  have hg : ∀ i, g i ≤ 0 := by
    intro i₀
    by_contra hpos
    push Not at hpos
    let t : ℝ := (∑ j, q j * β j + ∑ i, p i * x i * g i - v) / g i₀ + 1
    have hv0 := hfB (q, fun i => p i * x i) ⟨rfl, fun _ => le_rfl⟩
    rw [hf] at hv0
    have ht0 : 0 ≤ t := by
      have : 0 ≤ (∑ j, q j * β j + ∑ i, p i * x i * g i - v) / g i₀ := div_nonneg (by linarith) hpos.le
      show 0 ≤ _ + 1
      linarith
    have h1 := hfB (q, fun i => p i * x i - if i = i₀ then t else 0) ⟨rfl, fun i => by
      show p i * x i - (if i = i₀ then t else 0) ≤ _
      split_ifs <;> linarith⟩
    rw [hf] at h1
    have e : ∑ i, (p i * x i - if i = i₀ then t else 0) * g i = ∑ i, p i * x i * g i - t * g i₀ := by
      simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp only [e] at h1
    have h2 : t * g i₀ = (∑ j, q j * β j + ∑ i, p i * x i * g i - v) + g i₀ := by
      show (_ / g i₀ + 1) * g i₀ = _
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    linarith

  have hex : ∀ i, ∃ j₀, ∀ j, β j + y j * g i ≤ β j₀ + y j₀ * g i := fun i => by
    obtain ⟨j₀, -, h⟩ := exists_max_image univ (fun j => β j + y j * g i) univ_nonempty
    exact ⟨j₀, fun j => h j (mem_univ j)⟩
  choose k hk using hex
  have h1 := hfK (A fun i j => if j = k i then p i else 0) ⟨_, ⟨fun i j => by
    split_ifs; exacts [hp i, le_rfl], fun i => by simp⟩, rfl⟩
  rw [hf] at h1
  have e1 : ∑ j, (A fun i j => if j = k i then p i else 0).1 j * β j +
      ∑ i, (A fun i j => if j = k i then p i else 0).2 i * g i = ∑ i, p i * (β (k i) + y (k i) * g i) := by
    show ∑ j, (∑ i, if j = k i then p i else 0) * β j + ∑ i, (∑ j, (if j = k i then p i else 0) * y j) * g i = _
    have a1 : ∑ j, (∑ i, if j = k i then p i else 0) * β j = ∑ i, p i * β (k i) := by
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp
    have a2 : ∑ i, (∑ j, (if j = k i then p i else 0) * y j) * g i = ∑ i, p i * y (k i) * g i :=
      sum_congr rfl fun i _ => by simp
    rw [a1, a2, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1] at h1
  have h2 := hfB (q, fun i => p i * x i) ⟨rfl, fun _ => le_rfl⟩
  rw [hf] at h2

  have hφ := chooser_inf' (fun i => β (k i) + y (k i) * g i) (fun i => - g i) fun i => neg_nonneg.2 (hg i)
  have h3 := h _ hφ
  have h4 : ∑ j, q j * β j ≤ ∑ j, q j * univ.inf' univ_nonempty fun i => β (k i) + y (k i) * g i + - g i * y j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_inf' _ _ fun i _ => by have := hk i j; linarith) (hq j)
  have h5 : ∑ i, p i * (univ.inf' univ_nonempty fun i' => β (k i') + y (k i') * g i' + - g i' * x i) ≤
      ∑ i, p i * (β (k i) + y (k i) * g i + - g i * x i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ i)) (hp i)
  have h6 : ∑ i, p i * (β (k i) + y (k i) * g i + - g i * x i) =
      ∑ i, p i * (β (k i) + y (k i) * g i) - ∑ i, p i * x i * g i := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  beta_reduce at h3
  linarith

noncomputable def mass (p x : I → ℝ) : ℝ → ℝ := fun z => ∑ i, open Classical in if x i = z then p i else 0

structure RiskAverse (V : (ℝ → ℝ) → ℝ) : Prop where
  raise : ∀ (I : Type) [Fintype I] (p x x' : I → ℝ), (∀ i, 0 ≤ p i) → (∀ i, x' i ≤ x i) → V (mass p x') ≤ V (mass p x)
  risk : ∀ (I J : Type) [Fintype I] [Fintype J] (p x : I → ℝ) (q y : J → ℝ), (∀ i, 0 ≤ p i) → AddsRisk p x q y →
    V (mass q y) ≤ V (mass p x)

theorem RiskAverse.le_of_worsens {V : (ℝ → ℝ) → ℝ} (hV : RiskAverse V) {p x : I → ℝ} {q y : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (h : Worsens p x q y) : V (mass q y) ≤ V (mass p x) := by
  obtain ⟨M, h0, hr, hc, hb⟩ := h
  let x' : I → ℝ := fun i => if p i = 0 then x i else (∑ j, M i j * y j) / p i
  have hx' : ∀ i, x' i ≤ x i := by
    intro i
    by_cases h : p i = 0
    · simp [x', h]
    · have hpos := lt_of_le_of_ne (hp i) (Ne.symm h)
      simp only [x', h, ite_false]
      rw [div_le_iff₀ hpos]; linarith [hb i]
  refine (hV.risk I J p x' q y hp ⟨M, h0, hr, hc, fun i => ?_⟩).trans (hV.raise I p x x' hp hx')
  by_cases h : p i = 0
  · have hz : ∀ j ∈ univ, M i j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => h0 i j).1 ((hr i).trans h)
    rw [h, zero_mul, sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]]
  · simp only [x', h, ite_false]
    field_simp

noncomputable def expected (φ : ℝ → ℝ) (m : ℝ → ℝ) : ℝ := ∑ᶠ z, m z * φ z

theorem expected_mass (φ : ℝ → ℝ) (p x : I → ℝ) : expected φ (mass p x) = ∑ i, p i * φ (x i) := by
  classical
  unfold expected
  rw [finsum_eq_sum_of_support_subset (s := univ.image x)]
  · simp only [mass, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (x i)]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (mem_image_of_mem x (mem_univ i)) h
  · intro z hz
    by_contra hno
    apply hz
    have : ∀ i, x i ≠ z := fun i e => hno (by simpa using ⟨i, e⟩)
    simp [mass, this]

theorem riskAverse_expected {φ : ℝ → ℝ} (hφ : Chooser φ) : RiskAverse (expected φ) where
  raise I _ p x x' hp hx := by
    rw [expected_mass, expected_mass]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (hx i)) (hp i)
  risk I J _ _ p x q y _ h := by
    rw [expected_mass, expected_mass]
    obtain ⟨M, h0, hr, hc, hb⟩ := h
    exact Lex.RiskCriteria.le_of_worsens ⟨M, h0, hr, hc, fun i => (hb i).le⟩ hφ

theorem criteria_iff_choosers {p x : I → ℝ} {q y : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    (∀ V, RiskAverse V → V (mass q y) ≤ V (mass p x)) ↔
      ∀ φ, Chooser φ → ∑ j, q j * φ (y j) ≤ ∑ i, p i * φ (x i) := by
  refine ⟨fun h φ hφ => ?_, fun h V hV => hV.le_of_worsens hp ((prefers_iff_worsens hp hq).1 h)⟩
  have := h _ (riskAverse_expected hφ)
  rwa [expected_mass, expected_mass] at this

noncomputable def cara (x : ℝ) : ℝ := -Real.exp (-x)

theorem cara_tangent (x y : ℝ) : cara y ≤ cara x + Real.exp (-x) * (y - x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + (x - y) = -y by ring] at h
  unfold cara; nlinarith

theorem cara_tangent_lt {x y : ℝ} (hxy : y ≠ x) : cara y < cara x + Real.exp (-x) * (y - x) := by
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.2 (Ne.symm hxy))) (Real.exp_pos (-x))
  rw [← Real.exp_add, show -x + (x - y) = -y by ring] at h
  unfold cara; nlinarith

theorem chooser_cara : Chooser cara := by
  refine ⟨fun x y h => neg_le_neg (Real.exp_le_exp.2 (neg_le_neg h)), convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (cara_tangent (a * x + b * y) x) ha
  have h2 := mul_le_mul_of_nonneg_left (cara_tangent (a * x + b * y) y) hb
  have e : b = 1 - a := by linarith
  subst e
  nlinarith

theorem cara_strict {p x : I → ℝ} {q y : J → ℝ} (h : Worsens p x q y) (hne : mass q y ≠ mass p x) :
    ∑ j, q j * cara (y j) < ∑ i, p i * cara (x i) := by
  classical
  obtain ⟨M, h0, hr, hc, hb⟩ := h
  have hmove : ∃ i j, 0 < M i j ∧ y j ≠ x i := by
    by_contra hno
    push Not at hno
    apply hne
    funext z
    unfold mass
    calc ∑ j, (if y j = z then q j else 0) = ∑ j, ∑ i, if y j = z then M i j else 0 :=
          sum_congr rfl fun j _ => by split_ifs <;> simp [← hc j]
      _ = ∑ j, ∑ i, if x i = z then M i j else 0 := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
          rcases (h0 i j).eq_or_lt with h | h
          · simp [← h]
          · rw [hno i j h]
      _ = ∑ i, ∑ j, if x i = z then M i j else 0 := sum_comm
      _ = ∑ i, if x i = z then p i else 0 := sum_congr rfl fun i _ => by split_ifs <;> simp [← hr i]
  obtain ⟨i₀, j₀, hpos, hxy⟩ := hmove
  have hrow : ∀ i, ∑ j, M i j * (cara (x i) + Real.exp (-x i) * (y j - x i)) ≤ p i * cara (x i) := by
    intro i
    have e : ∑ j, M i j * (cara (x i) + Real.exp (-x i) * (y j - x i)) =
        p i * cara (x i) + Real.exp (-x i) * (∑ j, M i j * y j - p i * x i) := by
      rw [← hr i, sum_mul, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    have := mul_nonneg (Real.exp_pos (-x i)).le (sub_nonneg.2 (hb i))
    linarith
  calc ∑ j, q j * cara (y j) = ∑ j, ∑ i, M i j * cara (y j) :=
        sum_congr rfl fun j _ => by rw [← hc j, sum_mul]
    _ = ∑ i, ∑ j, M i j * cara (y j) := sum_comm
    _ < ∑ i, ∑ j, M i j * (cara (x i) + Real.exp (-x i) * (y j - x i)) := by
        refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cara_tangent _ _) (h0 i j))
          ⟨i₀, mem_univ _, sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (cara_tangent _ _) (h0 i₀ j))
            ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left (cara_tangent_lt hxy) hpos⟩⟩
    _ ≤ _ := sum_le_sum fun i _ => hrow i

theorem strict_iff_mass_ne {p x : I → ℝ} {q y : J → ℝ} (h : Worsens p x q y) :
    ∑ j, q j * cara (y j) < ∑ i, p i * cara (x i) ↔ mass q y ≠ mass p x := by
  refine ⟨fun hlt e => ?_, cara_strict h⟩
  rw [← expected_mass, ← expected_mass, e] at hlt
  exact lt_irrefl _ hlt

end Finite

section Core

variable {W : World} (C : Contract W)

abbrev Pos (T : ℕ) : Type := ↥(C.states ×ˢ W.upto T)

noncomputable def pw (T : ℕ) (i : Pos C T) : ℝ := C.prob i.1.1 * C.chance i.1.2

def lev (T : ℕ) (w : C.State → W.Being → ℝ) (i : Pos C T) : ℝ := w i.1.1 i.1.2

noncomputable def dist (T : ℕ) (w : C.State → W.Being → ℝ) : ℝ → ℝ := mass (pw C T) (lev C T w)

variable {C}

theorem pw_nonneg (T : ℕ) (i : Pos C T) : 0 ≤ pw C T i := mul_nonneg (C.prob_pos _).le (C.chance_pos _).le

theorem valueP_eq_pos (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    C.valueP T φ w = ∑ i : Pos C T, pw C T i * φ (lev C T w i) := by
  unfold Contract.valueP pw lev
  rw [← sum_product']
  exact (sum_coe_sort (C.states ×ˢ W.upto T) fun i => C.prob i.1 * C.chance i.2 * φ (w i.1 i.2)).symm

def PrefersAll (C : Contract W) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ V, RiskAverse V → V (dist C T w') ≤ V (dist C T w)

def SuperiorAll (C : Contract W) (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersAll C w w' ∧ ∃ V, RiskAverse V ∧ ∀ᶠ T in atTop, V (dist C T w') < V (dist C T w)

theorem prefersAll_iff {w w' : C.State → W.Being → ℝ} : PrefersAll C w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersAll Contract.PrefersP
  refine eventually_congr (Eventually.of_forall fun T => ?_)
  simp only [valueP_eq_pos]
  exact criteria_iff_choosers (pw_nonneg T) (pw_nonneg T)

theorem superiorP_iff_prefers_and_differ {w w' : C.State → W.Being → ℝ} :
    Contract.SuperiorP C w w' ↔ Contract.PrefersP C w w' ∧ ∀ᶠ T in atTop, dist C T w' ≠ dist C T w := by
  unfold Contract.SuperiorP
  refine and_congr_right fun hw => ⟨?_, fun h => ⟨cara, chooser_cara, ?_⟩⟩
  · rintro ⟨φ, -, h⟩
    refine h.mono fun T hT e => ?_
    rw [valueP_eq_pos, valueP_eq_pos, ← expected_mass, ← expected_mass] at hT
    exact lt_irrefl _ (lt_of_lt_of_eq hT (congrArg (expected φ) e).symm)
  · refine (hw.and h).mono fun T hT => ?_
    have h1 := hT.1
    simp only [valueP_eq_pos] at h1 ⊢
    exact cara_strict ((prefers_iff_worsens (pw_nonneg T) (pw_nonneg T)).1 h1) hT.2

theorem superiorAll_iff {w w' : C.State → W.Being → ℝ} : SuperiorAll C w w' ↔ Contract.SuperiorP C w w' := by
  constructor
  · rintro ⟨h, V, -, hV⟩
    exact superiorP_iff_prefers_and_differ.2 ⟨prefersAll_iff.1 h, hV.mono fun T hT e => lt_irrefl _ (e ▸ hT)⟩
  · rintro ⟨h, φ, hφ, hs⟩
    refine ⟨prefersAll_iff.2 h, expected φ, riskAverse_expected hφ, hs.mono fun T hT => ?_⟩
    rwa [valueP_eq_pos, valueP_eq_pos, ← expected_mass, ← expected_mass] at hT

theorem justifiedAll_iff {l : C.Law} :
    (l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorAll C (C.welfare l') (C.welfare l)) ↔ C.Justified l :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => not_congr superiorAll_iff)

theorem justifiedAllAPG_iff {cap : W.Being → Prop} {l : C.Law} :
    (l ∈ C.feasible ∧ ∀ l' ∈ C.feasible,
      ¬ SuperiorAll C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l))) ↔ C.JustifiedAPG cap l :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => not_congr superiorAll_iff)

theorem sufferingTest_iff {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {l : C.Law} :
    (∀ l' ∈ S, SuperiorAll C (A (Contract.negS C l')) (A (Contract.negS C l)) →
      PrefersAll C (A (C.welfare l)) (A (C.welfare l'))) ↔ Contract.SufferingTest C A S l :=
  forall₂_congr fun _ _ => imp_congr superiorAll_iff prefersAll_iff

theorem excuse_iff_coincide {w w' : C.State → W.Being → ℝ} :
    (Contract.PrefersP C w w' ∧ ¬ Contract.SuperiorP C w w') ↔
      Contract.PrefersP C w w' ∧ ∃ᶠ T in atTop, dist C T w' = dist C T w := by
  refine and_congr_right fun h => ?_
  rw [superiorP_iff_prefers_and_differ, not_and]
  exact ⟨fun hn => fun hc => hn h hc, fun hf _ => hf⟩

theorem excusedV_of_class_means {cap : W.Being → Prop} {l l' : C.Law}
    (h1 : ∀ b, cap b → ∀ s, C.conductPart (C.welfare l') s b ≤ C.conductPart (C.welfare l) s b)
    (h2 : ∀ b, ¬ cap b → ∀ s, C.welfare l' s b ≤ C.welfare l s b) :
    Contract.ExcusedV C (C.apgProfile cap) l l' := by
  refine Eventually.of_forall fun T φ hφ => ?_
  unfold Contract.valueP
  refine sum_le_sum fun s _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 ?_) (mul_nonneg (C.prob_pos s).le (C.chance_pos b).le)
  unfold Contract.apgProfile
  split_ifs with hb
  exacts [h1 b hb s, h2 b hb s]

theorem excusedV_of_own_means {cap : W.Being → Prop} {l l' : C.Law}
    (h : ∀ b, (∀ s, C.welfare l s b = C.welfare l' s b) ∨
      (cap b ∧ HybridRisk.ex C (C.welfare l') b ≤ HybridRisk.ex C (C.welfare l) b ∧
        (∀ s, C.conductPart (C.welfare l) s b = HybridRisk.ex C (C.welfare l) b) ∧
        ∀ s, C.conductPart (C.welfare l') s b = HybridRisk.ex C (C.welfare l') b)) :
    Contract.ExcusedV C (C.apgProfile cap) l l' := by
  refine excusedV_of_class_means (fun b _ s => ?_) fun b hb s => ?_
  · rcases h b with e | ⟨-, hle, h1, h2⟩
    · exact (Contract.conductPart_col (fun s => (e s).symm) s).le
    · rw [h1, h2]; exact hle
  · rcases h b with e | ⟨hc, -⟩
    · exact (e s).ge
    · exact absurd hc hb

theorem unique_of_joint_ties {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}
    (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (h1 : ∀ w w', (∀ b, cap b → ∀ s, HybridRisk.cmean C κ w s b = HybridRisk.cmean C κ w' s b) →
      (∀ b, ¬ cap b → ∀ s, w s b = w' s b) → R w w')
    (h2 : ∀ w w', APCommonFactor.AllOnFactor C cap κ w → APCommonFactor.AllOnFactor C cap κ w' →
      (R w w' ↔ Contract.PrefersP C w w'))
    (w w' : C.State → W.Being → ℝ) : R w w' ↔ APCommonFactor.PrefersF C cap κ w w' := by
  have hm : ∀ v : C.State → W.Being → ℝ, ∀ b, cap b → ∀ s,
      HybridRisk.cmean C κ v s b = HybridRisk.cmean C κ (APCommonFactor.flatF C cap κ v) s b := by
    intro v b hb s
    have e := APCommonFactor.cmean_col (C := C) (κ := κ) (w := APCommonFactor.flatF C cap κ v)
      (v := fun s a => HybridRisk.cmean C κ v s a) (b := b)
      (fun s => by simp only [APCommonFactor.flatF, hb, ite_true]) s
    rw [e, APCommonFactor.cmean_cmean]
  have hn : ∀ v : C.State → W.Being → ℝ, ∀ b, ¬ cap b → ∀ s, v s b = APCommonFactor.flatF C cap κ v s b :=
    fun v b hb s => by simp only [APCommonFactor.flatF, hb, ite_false]
  have a1 : ∀ v, R v (APCommonFactor.flatF C cap κ v) := fun v => h1 _ _ (hm v) (hn v)
  have a2 : ∀ v, R (APCommonFactor.flatF C cap κ v) v :=
    fun v => h1 _ _ (fun b hb s => (hm v b hb s).symm) fun b hb s => (hn v b hb s).symm
  rw [APCommonFactor.prefersF_iff_flat,
    ← h2 _ _ (APCommonFactor.allOnFactor_flatF w) (APCommonFactor.allOnFactor_flatF w')]
  exact ⟨fun h => htrans _ _ _ (a2 w) (htrans _ _ _ h (a1 w')), fun h => htrans _ _ _ (a1 w) (htrans _ _ _ h (a2 w'))⟩

end Core

end Lex.RiskCriteria

#print axioms Lex.RiskCriteria.criteria_iff_choosers
#print axioms Lex.RiskCriteria.superiorAll_iff
#print axioms Lex.RiskCriteria.justifiedAllAPG_iff
#print axioms Lex.RiskCriteria.sufferingTest_iff
#print axioms Lex.RiskCriteria.excuse_iff_coincide
#print axioms Lex.RiskCriteria.excusedV_of_class_means
#print axioms Lex.RiskCriteria.excusedV_of_own_means
#print axioms Lex.RiskCriteria.justifiedAll_iff
#print axioms Lex.RiskCriteria.prefers_iff_worsens
#print axioms Lex.RiskCriteria.strict_iff_mass_ne
#print axioms Lex.RiskCriteria.superiorP_iff_prefers_and_differ
#print axioms Lex.RiskCriteria.unique_of_joint_ties
