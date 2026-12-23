import Lex.Axioms
import Lex.Assemble
import Lex.Subsidiarity
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.International

open Contract

section Birthplace

variable {W : World} {C : Contract W}

theorem chance_eq_of_copies {b b' : W.Being} (hb : W.kind b ≠ .animal) (hb' : W.kind b' ≠ .animal)
    (h : copies b = copies b') : C.chance b = C.chance b' := by
  have e := copies_mul_chance (C := C) b
  have e' := copies_mul_chance (C := C) b'
  rw [C.persons_equal b b' hb hb', ← e', h] at e
  have hpos : (0 : ℝ) < (copies b' : ℝ) := by exact_mod_cast copies_pos b'
  exact mul_left_cancel₀ hpos.ne' e

theorem value_by_polity {ι : Type*} [DecidableEq ι] (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ p ∈ (W.upto T).image pol,
      ∑ b ∈ (W.upto T).filter (fun b => pol b = p), C.chance b * expect C φ l b := by
  rw [value_eq]
  exact (Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem pol hb) _).symm

theorem justified_iff_of_welfare {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hl hl' h

open Classical in

theorem prefers_equalize {b b' : W.Being} (hne : b ≠ b') (hch : C.chance b = C.chance b') {l l' : C.Law}
    (hb : ∀ s, C.welfare l' s b = (C.welfare l s b + C.welfare l s b') / 2)
    (hb' : ∀ s, C.welfare l' s b' = (C.welfare l s b + C.welfare l s b') / 2)
    (hrest : ∀ s c, c ≠ b → c ≠ b' → C.welfare l' s c = C.welfare l s c) : C.Prefers l' l := by
  refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT φ hφ => ?_⟩
  have hbT : b ∈ W.upto T := W.mem_upto.2 (le_trans (le_max_left _ _) hT)
  have hb'T : b' ∈ (W.upto T).erase b :=
    Finset.mem_erase.2 ⟨hne.symm, W.mem_upto.2 (le_trans (le_max_right _ _) hT)⟩
  have split : ∀ f : W.Being → ℝ, ∑ c ∈ W.upto T, f c =
      f b + (f b' + ∑ c ∈ ((W.upto T).erase b).erase b', f c) := fun f => by
    rw [← Finset.add_sum_erase _ f hbT, ← Finset.add_sum_erase _ f hb'T]
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  rw [split, split]
  have hrest' : ∑ c ∈ ((W.upto T).erase b).erase b', C.prob s * C.chance c * φ (C.welfare l s c) =
      ∑ c ∈ ((W.upto T).erase b).erase b', C.prob s * C.chance c * φ (C.welfare l' s c) :=
    Finset.sum_congr rfl fun c hc => by
      rw [hrest s c (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)]
  rw [hrest', hb s, hb' s, hch]
  have hconc := hφ.2.2 (Set.mem_univ (C.welfare l s b)) (Set.mem_univ (C.welfare l s b'))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hm : (1 / 2 : ℝ) * C.welfare l s b + 1 / 2 * C.welfare l s b' =
      (C.welfare l s b + C.welfare l s b') / 2 := by ring
  rw [hm] at hconc
  have hw := mul_le_mul_of_nonneg_left hconc (weight_pos (C := C) s b').le
  nlinarith

end Birthplace

noncomputable def oneWeightMerged (w : Fin 3 → ℝ) : ℝ := (w 0 + w 1) / 2 + w 2

noncomputable def oneWeightSplit (w : Fin 3 → ℝ) : ℝ := w 0 + w 1 + w 2

theorem oneWeight_depends_on_borders :
    oneWeightMerged ![2, 2, 0] < oneWeightMerged ![0, 0, 3] ∧
      oneWeightSplit ![0, 0, 3] < oneWeightSplit ![2, 2, 0] := by
  constructor <;> norm_num [oneWeightMerged, oneWeightSplit]

theorem veil_ignores_borders {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 0 + φ 0 + φ 3 ≤ φ 2 + φ 2 + φ 0 := by
  have h := chord_le hφ.2 (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  have h3 := hφ.1 (by norm_num : (0 : ℝ) ≤ 3)
  have e : (φ 3 - φ 0) / (3 - 0) * (2 - 0) = 2 / 3 * (φ 3 - φ 0) := by ring
  rw [e] at h
  linarith

theorem le_of_argmax {D : Set ℝ} {c : ℝ → ℝ} {β β' x y : ℝ} (hβ : β < β') (hx : x ∈ D) (hy : y ∈ D)
    (hxmax : ∀ z ∈ D, β * z - c z ≤ β * x - c x) (hymax : ∀ z ∈ D, β' * z - c z ≤ β' * y - c y) :
    x ≤ y := by
  have h1 := hxmax y hy
  have h2 := hymax x hx
  by_contra h
  have h' := not_le.1 h
  nlinarith

structure Economy (ι : Type*) [Fintype ι] where
  n : ι → ℝ
  β : ι → ℝ
  κ : ι → ℝ
  n_pos : ∀ i, 0 < n i
  β_nonneg : ∀ i, 0 ≤ β i
  κ_pos : ∀ i, 0 < κ i

namespace Economy

variable {ι : Type*} [Fintype ι] (E : Economy ι)

noncomputable def U (a : ι → ℝ) (i : ι) : ℝ := E.β i * ∑ j, a j - E.κ i * a i ^ 2 / 2

noncomputable def own (i : ι) (R x : ℝ) : ℝ := E.β i * (x + R) - E.κ i * x ^ 2 / 2

noncomputable def S (a : ι → ℝ) : ℝ := ∑ i, E.n i * E.U a i

noncomputable def B : ℝ := ∑ j, E.n j * E.β j

noncomputable def N : ℝ := ∑ j, E.n j

noncomputable def aN (i : ι) : ℝ := E.β i / E.κ i

noncomputable def aE (i : ι) : ℝ := E.B / (E.n i * E.κ i)

noncomputable def τ (i : ι) : ℝ := E.U E.aN i - E.U E.aE i + (E.S E.aE - E.S E.aN) / E.N

theorem U_eq_own [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    E.U a i = E.own i (∑ j ∈ Finset.univ.erase i, a j) (a i) := by
  unfold U own
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ i)]

theorem own_gap (i : ι) (R x : ℝ) : E.own i R (E.aN i) - E.own i R x = E.κ i / 2 * (x - E.aN i) ^ 2 := by
  have hk := (E.κ_pos i).ne'
  unfold own aN
  field_simp
  ring

theorem nash_dominant (i : ι) (R x : ℝ) : E.own i R x ≤ E.own i R (E.aN i) := by
  have h := E.own_gap i R x
  have h2 : 0 ≤ E.κ i / 2 * (x - E.aN i) ^ 2 :=
    mul_nonneg (by linarith [E.κ_pos i]) (sq_nonneg _)
  linarith

theorem best_eq_aN {i : ι} {R y : ℝ} (h : ∀ x, E.own i R x ≤ E.own i R y) : y = E.aN i := by
  have h1 := h (E.aN i)
  have h2 := E.own_gap i R y
  have hk := E.κ_pos i
  have h3 : (y - E.aN i) ^ 2 ≤ 0 := by nlinarith
  have h4 : (y - E.aN i) ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)

theorem S_eq (a : ι → ℝ) : E.S a = ∑ i, (E.B * a i - E.n i * E.κ i * a i ^ 2 / 2) := by
  unfold S U B
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem S_gap (a : ι → ℝ) : E.S E.aE - E.S a = ∑ i, E.n i * E.κ i / 2 * (a i - E.aE i) ^ 2 := by
  rw [E.S_eq, E.S_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn := (E.n_pos i).ne'
  have hk := (E.κ_pos i).ne'
  unfold aE
  field_simp
  ring

theorem S_le (a : ι → ℝ) : E.S a ≤ E.S E.aE := by
  have h := E.S_gap a
  have h0 : 0 ≤ ∑ i, E.n i * E.κ i / 2 * (a i - E.aE i) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (mul_pos (E.n_pos i) (E.κ_pos i)).le (by norm_num)) (sq_nonneg _)
  linarith

theorem aE_sub_aN (i : ι) : E.aE i - E.aN i = (E.B - E.n i * E.β i) / (E.n i * E.κ i) := by
  have hn := (E.n_pos i).ne'
  have hk := (E.κ_pos i).ne'
  unfold aE aN
  field_simp

theorem nβ_le_B (i : ι) : E.n i * E.β i ≤ E.B :=
  Finset.single_le_sum (f := fun j => E.n j * E.β j)
    (fun j _ => mul_nonneg (E.n_pos j).le (E.β_nonneg j)) (Finset.mem_univ i)

theorem aN_le_aE (i : ι) : E.aN i ≤ E.aE i := by
  have h := E.aE_sub_aN i
  have : 0 ≤ (E.B - E.n i * E.β i) / (E.n i * E.κ i) :=
    div_nonneg (by linarith [E.nβ_le_B i]) (mul_pos (E.n_pos i) (E.κ_pos i)).le
  linarith

theorem aN_lt_aE {i : ι} (h : E.n i * E.β i < E.B) : E.aN i < E.aE i := by
  have e := E.aE_sub_aN i
  have : 0 < (E.B - E.n i * E.β i) / (E.n i * E.κ i) :=
    div_pos (by linarith) (mul_pos (E.n_pos i) (E.κ_pos i))
  linarith

theorem nash_loss (h : ∃ i, E.n i * E.β i < E.B) : E.S E.aN < E.S E.aE := by
  obtain ⟨i, hi⟩ := h
  have hg := E.S_gap E.aN
  have hlt := E.aN_lt_aE hi
  have hsq : 0 < (E.aN i - E.aE i) ^ 2 := by nlinarith
  have hpos : 0 < ∑ j, E.n j * E.κ j / 2 * (E.aN j - E.aE j) ^ 2 := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg
      (div_nonneg (mul_pos (E.n_pos j) (E.κ_pos j)).le (by norm_num)) (sq_nonneg _)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (div_pos (mul_pos (E.n_pos i) (E.κ_pos i)) (by norm_num)) hsq
  linarith

theorem τ_balanced [Nonempty ι] : ∑ i, E.n i * E.τ i = 0 := by
  have hN : 0 < E.N := Finset.sum_pos (fun i _ => E.n_pos i) Finset.univ_nonempty
  have e3 : ∑ i, E.n i * ((E.S E.aE - E.S E.aN) / E.N) = E.S E.aE - E.S E.aN := by
    rw [← Finset.sum_mul]
    change E.N * _ = _
    field_simp
  unfold τ
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e3]
  change E.S E.aN - E.S E.aE + (E.S E.aE - E.S E.aN) = 0
  ring

theorem τ_gain [Nonempty ι] (h : ∃ i, E.n i * E.β i < E.B) (i : ι) : E.U E.aN i < E.U E.aE i + E.τ i := by
  have hN : 0 < E.N := Finset.sum_pos (fun i _ => E.n_pos i) Finset.univ_nonempty
  have hg := E.nash_loss h
  have : 0 < (E.S E.aE - E.S E.aN) / E.N := div_pos (by linarith) hN
  unfold τ
  linarith

noncomputable def charged (i : ι) (R x : ℝ) : ℝ := E.own i R x - (E.B / E.n i - E.β i) * (E.aE i - x)

theorem charged_gap (i : ι) (R x : ℝ) :
    E.charged i R (E.aE i) - E.charged i R x = E.κ i / 2 * (x - E.aE i) ^ 2 := by
  have hn := (E.n_pos i).ne'
  have hk := (E.κ_pos i).ne'
  unfold charged own aE
  field_simp
  ring

theorem treaty_dominant (i : ι) (R x : ℝ) : E.charged i R x ≤ E.charged i R (E.aE i) := by
  have h := E.charged_gap i R x
  have h2 : 0 ≤ E.κ i / 2 * (x - E.aE i) ^ 2 := mul_nonneg (by linarith [E.κ_pos i]) (sq_nonneg _)
  linarith

theorem treaty_best_eq {i : ι} {R y : ℝ} (h : ∀ x, E.charged i R x ≤ E.charged i R y) : y = E.aE i := by
  have h1 := h (E.aE i)
  have h2 := E.charged_gap i R y
  have hk := E.κ_pos i
  have h3 : (y - E.aE i) ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _)))

theorem local_efficient {i : ι} (h : E.n i * E.β i = E.B) : E.aN i = E.aE i := by
  have e := E.aE_sub_aN i
  rw [h, sub_self, zero_div] at e
  linarith

end Economy

section ClimateVeil

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

structure ClimateLaws (C : Contract W) (E : Economy ι) (pol : W.Being → Option ι) (lN lT : C.Law) : Prop where
  nash : ∀ s b i, pol b = some i → C.welfare lN s b = E.U E.aN i
  treaty : ∀ s b i, pol b = some i → C.welfare lT s b = E.U E.aE i + E.τ i
  outside : ∀ s b, pol b = none → C.welfare lT s b = C.welfare lN s b

theorem ClimateLaws.paretoBetter [Nonempty ι] {E : Economy ι} {pol : W.Being → Option ι} {lN lT : C.Law}
    (h : ClimateLaws C E pol lN lT) (hspill : ∃ i, E.n i * E.β i < E.B) (hb : ∃ b i, pol b = some i)
    (hst : Nonempty C.State) : C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · cases hp : pol b with
    | none => rw [h.outside s b hp]
    | some i => rw [h.nash s b i hp, h.treaty s b i hp]; exact (E.τ_gain hspill i).le
  · obtain ⟨b, i, hp⟩ := hb
    obtain ⟨s⟩ := hst
    exact ⟨s, b, by rw [h.nash s b i hp, h.treaty s b i hp]; exact E.τ_gain hspill i⟩

theorem ClimateLaws.not_justified [Nonempty ι] {E : Economy ι} {pol : W.Being → Option ι} {lN lT : C.Law}
    (h : ClimateLaws C E pol lN lT) (hspill : ∃ i, E.n i * E.β i < E.B) (hb : ∃ b i, pol b = some i)
    (hst : Nonempty C.State) (hT : lT ∈ C.feasible) : ¬ C.Justified lN :=
  fun hj => hj.2 lT hT (superior_of_paretoBetter (h.paretoBetter hspill hb hst))

structure Unenforced (C : Contract W) (E : Economy ι) (pol : W.Being → Option ι) (lN lU : C.Law) (a : ι → ℝ) :
    Prop where
  best : ∀ i R x, E.own i R x ≤ E.own i R (a i)
  welfare : ∀ s b i, pol b = some i → C.welfare lU s b = E.U a i
  outside : ∀ s b, pol b = none → C.welfare lU s b = C.welfare lN s b

theorem Unenforced.same_as_nash {E : Economy ι} {pol : W.Being → Option ι} {lN lT lU : C.Law} {a : ι → ℝ}
    (hU : Unenforced C E pol lN lU a) (hN : ClimateLaws C E pol lN lT) (s : C.State) (b : W.Being) :
    C.welfare lU s b = C.welfare lN s b := by
  have ha : a = E.aN := funext fun i => E.best_eq_aN (hU.best i 0)
  cases hp : pol b with
  | none => exact hU.outside s b hp
  | some i => rw [hU.welfare s b i hp, hN.nash s b i hp, ha]

theorem Unenforced.not_justified [Nonempty ι] {E : Economy ι} {pol : W.Being → Option ι} {lN lT lU : C.Law}
    {a : ι → ℝ} (hU : Unenforced C E pol lN lU a) (hN : ClimateLaws C E pol lN lT)
    (hspill : ∃ i, E.n i * E.β i < E.B) (hb : ∃ b i, pol b = some i) (hst : Nonempty C.State)
    (hT : lT ∈ C.feasible) : ¬ C.Justified lU := by
  have hp := hN.paretoBetter hspill hb hst
  refine not_justified_of_better hT (fun s b => ?_) ?_
  · rw [hU.same_as_nash hN]; exact hp.1 s b
  · obtain ⟨s, b, h⟩ := hp.2
    exact ⟨s, b, by rw [hU.same_as_nash hN]; exact h⟩

theorem planetary_of_global {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {G : Set W.Being}
    (ht : G ⊆ C.affected t) : G ⊆ C.scope (C.assigned l t) :=
  ht.trans (C.able_scope _ _ (hP4 t).1)

theorem not_above_able {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {j : C.Level} (hj : C.able j t) :
    ¬ C.smaller j (C.assigned l t) :=
  fun h => (hP4 t).2 j h hj

theorem planetary_of_global_v2 (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} {G : Set W.Being} (ht : G ⊆ C.affected t) : G ⊆ C.scope (C.assigned l t) :=
  ht.trans (hP4 t).1.1

theorem not_above_capable (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} {j : C.Level} (hj : C.Capable V.move V.can j t) : ¬ C.smaller j (C.assigned l t) :=
  fun h => (hP4 t).2 j h hj

end ClimateVeil

theorem ricardo {a₁ a₂ b₁ b₂ qA₁ qA₂ qB₁ qB₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hca : a₁ * b₂ < a₂ * b₁) (hA₁ : 0 ≤ qA₁) (hA₂ : 0 < qA₂) (hB₁ : 0 < qB₁) (hB₂ : 0 ≤ qB₂) :
    ∃ pA₁ pA₂ pB₁ pB₂ : ℝ, 0 ≤ pA₁ ∧ 0 ≤ pA₂ ∧ 0 ≤ pB₁ ∧ 0 ≤ pB₂ ∧
      a₁ * pA₁ + a₂ * pA₂ = a₁ * qA₁ + a₂ * qA₂ ∧ b₁ * pB₁ + b₂ * pB₂ = b₁ * qB₁ + b₂ * qB₂ ∧
      pA₁ + pB₁ = qA₁ + qB₁ ∧ qA₂ + qB₂ < pA₂ + pB₂ := by
  have ha₂' := ha₂.ne'
  have hb₂' := hb₂.ne'
  set e := min qB₁ (a₂ * qA₂ / a₁) with he
  have he0 : 0 < e := lt_min hB₁ (div_pos (mul_pos ha₂ hA₂) ha₁)
  have he1 : e ≤ qB₁ := min_le_left _ _
  have he2 : e ≤ a₂ * qA₂ / a₁ := min_le_right _ _
  rw [le_div_iff₀ ha₁] at he2
  refine ⟨qA₁ + e, qA₂ - a₁ * e / a₂, qB₁ - e, qB₂ + b₁ * e / b₂, by linarith, ?_, by linarith, ?_, ?_, ?_,
    by ring, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ ha₂]
    linarith
  · exact add_nonneg hB₂ (div_nonneg (mul_nonneg hb₁.le he0.le) hb₂.le)
  · field_simp
    ring
  · field_simp
    ring
  · have e1 : b₁ * e / b₂ - a₁ * e / a₂ = e * (a₂ * b₁ - a₁ * b₂) / (a₂ * b₂) := by
      field_simp
    have e2 : 0 < e * (a₂ * b₁ - a₁ * b₂) / (a₂ * b₂) :=
      div_pos (mul_pos he0 (by linarith)) (mul_pos ha₂ hb₂)
    linarith

theorem gains_from_trade {a₁ a₂ b₁ b₂ qA₁ qA₂ qB₁ qB₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hca : a₁ * b₂ < a₂ * b₁) (hA₁ : 0 ≤ qA₁) (hA₂ : 0 < qA₂) (hB₁ : 0 < qB₁) (hB₂ : 0 ≤ qB₂)
    (uA uB : ℝ → ℝ → ℝ) (huA : ∀ x, StrictMono (uA x)) (huB : ∀ x, StrictMono (uB x)) :
    ∃ pA₁ pA₂ pB₁ pB₂ cA₁ cA₂ cB₁ cB₂ : ℝ, 0 ≤ pA₁ ∧ 0 ≤ pA₂ ∧ 0 ≤ pB₁ ∧ 0 ≤ pB₂ ∧
      a₁ * pA₁ + a₂ * pA₂ = a₁ * qA₁ + a₂ * qA₂ ∧ b₁ * pB₁ + b₂ * pB₂ = b₁ * qB₁ + b₂ * qB₂ ∧
      cA₁ + cB₁ = pA₁ + pB₁ ∧ cA₂ + cB₂ = pA₂ + pB₂ ∧
      uA qA₁ qA₂ < uA cA₁ cA₂ ∧ uB qB₁ qB₂ < uB cB₁ cB₂ := by
  obtain ⟨pA₁, pA₂, pB₁, pB₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    ricardo ha₁ ha₂ hb₁ hb₂ hca hA₁ hA₂ hB₁ hB₂
  set δ := (pA₂ + pB₂) - (qA₂ + qB₂) with hδ
  have hδ0 : 0 < δ := by linarith
  refine ⟨pA₁, pA₂, pB₁, pB₂, qA₁, qA₂ + δ / 2, qB₁, qB₂ + δ / 2, h1, h2, h3, h4, h5, h6, by linarith,
    by linarith, huA qA₁ (by linarith), huB qB₁ (by linarith)⟩

noncomputable def tariffSurplus (α pw t : ℝ) : ℝ :=
  (α - (pw + t)) ^ 2 / 2 + (pw + t) ^ 2 / 2 + t * ((α - (pw + t)) - (pw + t))

theorem tariff_loss (α pw t : ℝ) : tariffSurplus α pw t = tariffSurplus α pw 0 - t ^ 2 := by
  unfold tariffSurplus
  ring

theorem compensation {α : Type*} {G : Finset α} (hG : G.Nonempty) (wR : α → ℝ) {SF : ℝ}
    (h : ∑ b ∈ G, wR b < SF) :
    ∑ b ∈ G, (wR b + (SF - ∑ c ∈ G, wR c) / G.card) = SF ∧
      ∀ b ∈ G, wR b < wR b + (SF - ∑ c ∈ G, wR c) / G.card := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  refine ⟨?_, fun b _ => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  · have : 0 < (SF - ∑ c ∈ G, wR c) / G.card := div_pos (by linarith) hc
    linarith

section TradeVeil

variable {W : World} {C : Contract W}

structure TradeLaws (C : Contract W) (G : Finset W.Being) (lR lC : C.Law) (SF : C.State → ℝ) : Prop where
  gain : ∀ s, ∑ b ∈ G, C.welfare lR s b < SF s
  comp : ∀ s b, b ∈ G → C.welfare lC s b = C.welfare lR s b + (SF s - ∑ c ∈ G, C.welfare lR s c) / G.card
  outside : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lR s b

theorem TradeLaws.total {G : Finset W.Being} {lR lC : C.Law} {SF : C.State → ℝ} (h : TradeLaws C G lR lC SF)
    (hG : G.Nonempty) (s : C.State) : ∑ b ∈ G, C.welfare lC s b = SF s := by
  rw [Finset.sum_congr rfl fun b hb => h.comp s b hb]
  exact (compensation hG (C.welfare lR s) (h.gain s)).1

theorem TradeLaws.paretoBetter {G : Finset W.Being} {lR lC : C.Law} {SF : C.State → ℝ}
    (h : TradeLaws C G lR lC SF) (hG : G.Nonempty) (hst : Nonempty C.State) : C.ParetoBetter lC lR := by
  obtain ⟨s₀⟩ := hst
  obtain ⟨b₀, hb₀⟩ := id hG
  have hc := fun s => compensation hG (C.welfare lR s) (h.gain s)
  exact General.paretoBetter_of_group (G := G) (fun s b hb => by rw [h.comp s b hb]; exact ((hc s).2 b hb).le)
    (fun s b hb => by rw [h.outside s b hb]) ⟨s₀, b₀, hb₀, by rw [h.comp s₀ b₀ hb₀]; exact (hc s₀).2 b₀ hb₀⟩

theorem TradeLaws.not_justified {G : Finset W.Being} {lR lC : C.Law} {SF : C.State → ℝ}
    (h : TradeLaws C G lR lC SF) (hG : G.Nonempty) (hst : Nonempty C.State) (hC : lC ∈ C.feasible) :
    ¬ C.Justified lR :=
  fun hj => hj.2 lC hC (superior_of_paretoBetter (h.paretoBetter hG hst))

theorem uncompensated_not_superior {lR lF : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lR s b)
    (hlow : ∃ s b, C.welfare lF s b < t) : ¬ C.Superior lF lR :=
  not_superior_of_floor hfl hlow

end TradeVeil

section Migration

variable {W : World} {C : Contract W}

theorem judged_eq_of_le (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (h : ∀ s, C.welfare l s b ≤ C.welfare l' s b) : judged C compt l l' b = C.welfare l' := by
  funext s c
  unfold judged
  split_ifs with hc
  · rw [hc.1]
    exact max_eq_left (h s)
  · rfl

theorem welfare_le_judged (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c)
    (hself : ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare l' s b) (s : C.State) (c : W.Being) :
    C.welfare l s c ≤ judged C compt l l' b s c := by
  unfold judged
  split_ifs with hc
  · rw [hc.1]
    exact le_max_right _ _
  · by_cases hcb : c = b
    · subst hcb
      exact hself s fun h => hc ⟨rfl, h⟩
    · exact hothers s c hcb

theorem restriction_rejected (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l := by
  intro h
  refine h b x hx hf (superiorP_of_le (welfare_le_judged L.competent hothers hself) ?_)
  obtain ⟨s, hs⟩ := hgain
  refine ⟨s, b, ?_⟩
  unfold judged
  split_ifs with hc
  · exact lt_of_lt_of_le hs (le_max_left _ _)
  · exact hs

theorem ExAnteFreedom.protects (L : Liberties C) {l : C.Law} (hP7 : C.ExAnteFreedom L.competent L.lift l)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ∃ s c, c ≠ b ∧ C.welfare (L.lift l b x) s c < C.welfare l s c := by
  by_contra hno
  refine restriction_rejected L hx hf (fun s c hc => ?_) hself hgain hP7
  by_contra hlt
  exact hno ⟨s, c, hc, not_le.1 hlt⟩

theorem Justified.restriction_protects {l l' : C.Law} (hl : C.Justified l) (hf : l' ∈ C.feasible) {b : W.Being}
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ∃ s c, c ≠ b ∧ C.welfare l' s c < C.welfare l s c := by
  by_contra hno
  exact not_justified_of_unharmed hf (fun s c hc => not_lt.1 fun hlt => hno ⟨s, c, hc, hlt⟩) hself hgain hl

open Classical in

theorem migration_weighing (l l' : C.Law) (b : W.Being) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T id l' - C.value T id l = C.chance b * (C.expWelfare l' b - C.expWelfare l b) -
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [value_id_eq, value_id_eq, ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT),
    ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT)]
  have : ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) =
      ∑ c ∈ (W.upto T).erase b, C.chance c * C.expWelfare l c -
        ∑ c ∈ (W.upto T).erase b, C.chance c * C.expWelfare l' c := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this]
  ring

open Classical in

theorem migration_passes_iff (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    valueP C T id (judged C compt l l' b) ≤ C.value T id l ↔
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) ≤
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [judged_eq_of_le compt hsov]
  have h := migration_weighing l l' b hT
  change C.value T id l' ≤ C.value T id l ↔ _
  constructor <;> intro h' <;> linarith

open Classical in

theorem migration_passes_strict_iff (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    valueP C T id (judged C compt l l' b) < C.value T id l ↔
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [judged_eq_of_le compt hsov]
  have h := migration_weighing l l' b hT
  change C.value T id l' < C.value T id l ↔ _
  constructor <;> intro h' <;> linarith

open Classical in

theorem WeighedFreedom.movement (L : Liberties C) {l : C.Law} (h : WeighedFreedom C L.competent L.lift l)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (L.lift l b x) b - C.expWelfare l b) ≤
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) :=
  ((h b x hx hf).and (Filter.eventually_ge_atTop (W.gen b))).mono fun _ hT =>
    (migration_passes_iff L.competent hsov hT.2).1 hT.1

open Classical in

theorem WeighedFreedomStrict.movement (L : Liberties C) {l : C.Law}
    (h : WeighedFreedomStrict C L.competent L.lift l) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (L.lift l b x) b - C.expWelfare l b) <
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) :=
  ((h b x hx hf).and (Filter.eventually_ge_atTop (W.gen b))).mono fun _ hT =>
    (migration_passes_strict_iff L.competent hsov hT.2).1 hT.1

open Classical in

theorem cascade_movement (I : Institutions C) {t : ℝ}
    (hex : ∃ l' ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l') {l : C.Law}
    (hl : l ∈ Cascade C I t) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (I.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (I.lift l b x) b - C.expWelfare l b) ≤
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (I.lift l b x) c) :=
  WeighedFreedom.movement I.toLiberties (cascade_freedom hex hl).weighed hx hf hsov

open Classical in

theorem cascade_movement_strict (I : Institutions C) {t : ℝ}
    (hex : ∃ l' ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l') {l : C.Law}
    (hl : l ∈ Cascade C I t) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (I.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (I.lift l b x) b - C.expWelfare l b) <
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (I.lift l b x) c) :=
  WeighedFreedomStrict.movement I.toLiberties (cascade_freedom hex hl) hx hf hsov

open Classical in

theorem migration_persons {b : W.Being} {T : ℕ} (gain : ℝ) (loss : W.Being → ℝ)
    (hc : ∀ c ∈ (W.upto T).erase b, C.chance c = C.chance b) :
    C.chance b * gain ≤ ∑ c ∈ (W.upto T).erase b, C.chance c * loss c ↔
      gain ≤ ∑ c ∈ (W.upto T).erase b, loss c := by
  have e : ∑ c ∈ (W.upto T).erase b, C.chance c * loss c = C.chance b * ∑ c ∈ (W.upto T).erase b, loss c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc' => by rw [hc c hc']
  rw [e]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h (C.chance_pos b)
  · intro h
    exact mul_le_mul_of_nonneg_left h (C.chance_pos b).le

open Classical in

theorem mover_risk_same (hE : C.EqualBadChance) {m r : W.Being} (hm : W.actor m) (hr : W.actor r) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s m then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s r then A else B) :=
  same_chance hE hm hr A B

end Migration

theorem bargaining_range {p cA cB x : ℝ} (hx1 : p - cA < x) (hx2 : x < p + cB) :
    p - cA < x ∧ (1 - p) - cB < 1 - x :=
  ⟨hx1, by linarith⟩

theorem bargaining_range_nonempty {p cA cB : ℝ} (h : 0 < cA + cB) : ∃ x, p - cA < x ∧ x < p + cB :=
  ⟨p + (cB - cA) / 2, by linarith, by linarith⟩

def attackGain (π g k : ℝ) : ℝ := (1 - π) * g - π * k

theorem deterred_iff (π g k : ℝ) : attackGain π g k ≤ 0 ↔ g ≤ π * (g + k) := by
  unfold attackGain
  constructor <;> intro h <;> linarith

theorem deterred_iff_threshold {π g k : ℝ} (hgk : 0 < g + k) : attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π := by
  unfold Lex.International.attackGain
  rw [← Chooser.two_error_le_iff hgk]
  constructor <;> intro h <;> linarith

theorem deterred_mono {π π' g k : ℝ} (hgk : 0 ≤ g + k) (hπ : π ≤ π') (hd : attackGain π g k ≤ 0) :
    attackGain π' g k ≤ 0 := by
  rw [deterred_iff] at hd ⊢
  nlinarith

theorem deterred_of_le {π g g' k : ℝ} (hπ : π ≤ 1) (hg : g' ≤ g) (hd : attackGain π g k ≤ 0) :
    attackGain π g' k ≤ 0 := by
  unfold attackGain at hd ⊢
  nlinarith

theorem deters_all {ι σ : Type*} {g : ι → σ → ℝ} {M π k : ℝ} (hM : ∀ i s, g i s ≤ M) (hπ : π ≤ 1)
    (hd : attackGain π M k ≤ 0) (i : ι) (s : σ) : attackGain π (g i s) k ≤ 0 :=
  deterred_of_le hπ (hM i s) hd

theorem undeterred {π g k : ℝ} (hgk : 0 < g + k) (hπ : π < g / (g + k)) : 0 < attackGain π g k := by
  by_contra h
  exact absurd ((deterred_iff_threshold hgk).1 (not_lt.1 h)) (not_le.2 hπ)

section WarVeil

variable {W : World} {C : Contract W}

structure War (C : Contract W) (lW lP : C.Law) (d : C.State → W.Being → ℝ) : Prop where
  destroys : ∀ s b, C.welfare lW s b = C.welfare lP s b - d s b
  nonneg : ∀ s b, 0 ≤ d s b
  somewhere : ∃ s b, 0 < d s b

theorem War.paretoBetter {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : War C lW lP d) :
    C.ParetoBetter lP lW := by
  refine ⟨fun s b => by rw [h.destroys]; linarith [h.nonneg s b], ?_⟩
  obtain ⟨s, b, hd⟩ := h.somewhere
  exact ⟨s, b, by rw [h.destroys]; linarith⟩

theorem War.not_justified {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : War C lW lP d)
    (hP : lP ∈ C.feasible) : ¬ C.Justified lW :=
  fun hj => hj.2 lP hP (superior_of_paretoBetter h.paretoBetter)

structure Security (C : Contract W) (lN lS : C.Law) (w V c : W.Being → ℝ) : Prop where
  cost_nonneg : ∀ b, 0 ≤ c b
  cost_le : ∀ b, c b ≤ V b
  without : ∀ s b, C.welfare lN s b = w b ∨ C.welfare lN s b = w b - V b
  deterred : ∀ s b, C.welfare lS s b = w b - c b
  fair : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b)

theorem Security.expect_le {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (b : W.Being) : Contract.expect C φ lN b ≤ Contract.expect C φ lS b := by
  unfold Contract.expect
  have hV : w b - V b ≤ w b := by linarith [h.cost_nonneg b, h.cost_le b]
  refine two_point (X := fun s => C.welfare lS s b) (Y := fun s => C.welfare lN s b)
    (fun s _ => (C.prob_pos s).le) hφ hV (fun s _ => h.without s b) (fun s _ => ?_) ?_
  · show w b - V b ≤ C.welfare lS s b ∧ C.welfare lS s b ≤ w b
    rw [h.deterred]
    constructor <;> linarith [h.cost_nonneg b, h.cost_le b]
  · calc ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b) := h.fair b
      _ = ∑ s ∈ C.states, C.prob s * C.welfare lS s b :=
          Finset.sum_congr rfl fun s _ => by rw [h.deterred]

theorem Security.prefers {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c) :
    C.Prefers lS lN :=
  prefers_of_expect fun _ hφ b => h.expect_le hφ b

theorem Security.superior {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lS lN := by
  refine superior_of_expect (fun _ hφ b => h.expect_le hφ b) ?_
  · obtain ⟨b, hb⟩ := hstrict
    refine ⟨b, ?_⟩
    unfold Contract.expect
    calc ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) < ∑ s ∈ C.states, C.prob s * (w b - c b) := hb
      _ = ∑ s ∈ C.states, C.prob s * id (C.welfare lS s b) :=
          Finset.sum_congr rfl fun s _ => by rw [h.deterred]; rfl

theorem force_cap_governments {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) (s : C.State)
    (e : W.Entity) : C.power l s .force (.inr e) ≤ κ .force :=
  h s .force (.inr e)

end WarVeil

theorem mars_light_delay :
    (180 : ℝ) < 54600000000 / 299792458 ∧ (401000000000 : ℝ) / 299792458 < 1340 :=
  ⟨(Subsidiarity.mars_delay (d := 54600000000) (by norm_num) (by norm_num)).1,
    (Subsidiarity.mars_delay (d := 401000000000) (by norm_num) (by norm_num)).2⟩

section Colonies

variable {W : World} {C : Contract W}

structure LightDelay (C : Contract W) (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place)
    (response : C.Task → ℝ) : Prop where
  can_delay : ∀ j t, V.can j t → delay (V.seat j) (site t) ≤ response t

theorem lightDelay_iff_delay (V : Levels C) {dist : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} :
    LightDelay C V (fun p q => dist p q / Subsidiarity.lightSpeed) site response ↔
      Subsidiarity.Delay C V.can V.seat site response dist :=
  ⟨fun h => ⟨h.can_delay⟩, fun h => ⟨h.in_time⟩⟩

def Fast (delay : Place → Place → ℝ) (site : C.Task → Place) (response : C.Task → ℝ) (t : C.Task) : Prop :=
  ∀ p, p ≠ site t → response t < delay p (site t)

theorem colony_decides (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (hD : LightDelay C V delay site response) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} (hfast : Fast delay site response t) : V.seat (C.assigned l t) = site t := by
  by_contra hne
  have h1 := hD.can_delay _ t (hP4 t).1.2.1
  exact absurd h1 (not_le.2 (hfast _ hne))

structure UnableBeaten (C : Contract W) (V : Levels C) : Prop where
  beaten : ∀ l t, l ∈ C.feasible → ¬ V.can (C.assigned l t) t → ∃ l' ∈ C.feasible, C.Superior l' l

theorem Justified.decides_at_site (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : LightDelay C V delay site response) (hU : UnableBeaten C V) {l : C.Law}
    (hl : C.Justified l) {t : C.Task} (hfast : Fast delay site response t) :
    V.seat (C.assigned l t) = site t := by
  have hcan : V.can (C.assigned l t) t := by
    by_contra hc
    obtain ⟨l', hl', hs⟩ := hU.beaten l t hl.1 hc
    exact hl.2 l' hl' hs
  by_contra hne
  exact absurd (hD.can_delay _ t hcan) (not_le.2 (hfast _ hne))

theorem env_own {l l' : C.Law} {s s' : C.State} {p : Place} (h0 : C.env l s p 0 = C.env l' s' p 0)
    (huse : ∀ n, C.use l s p n = C.use l' s' p n) (n : ℕ) : C.env l s p n = C.env l' s' p n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [C.env_step, C.env_step, ih, huse n]

theorem welfare_congr_place {l l' : C.Law} {s s' : C.State} {b : W.Being}
    (hsh : C.share l s b = C.share l' s' b) (hsu : C.suffering l s b = C.suffering l' s' b)
    (henv : C.env l s (W.place b) (W.gen b) = C.env l' s' (W.place b) (W.gen b)) :
    C.welfare l s b = C.welfare l' s' b := by
  rw [C.welfare_eq, C.welfare_eq, hsh, hsu, henv]

theorem colonist_unaffected {l l' : C.Law} {s s' : C.State} {b : W.Being}
    (hsh : C.share l s b = C.share l' s' b) (hsu : C.suffering l s b = C.suffering l' s' b)
    (h0 : C.env l s (W.place b) 0 = C.env l' s' (W.place b) 0)
    (huse : ∀ n, C.use l s (W.place b) n = C.use l' s' (W.place b) n) :
    C.welfare l s b = C.welfare l' s' b :=
  welfare_congr_place hsh hsu (env_own h0 huse _)

theorem cyber_on_earth_now (b : W.Being) (h0 : W.gen b = 0) : W.place b = .earth :=
  W.earth_now b h0

structure Territorial (C : Contract W) (terr : C.Level → Set Place) : Prop where
  scope_eq : ∀ j b, b ∈ C.scope j ↔ W.place b ∈ terr j

theorem Territorial.same_place {terr : C.Level → Set Place} (h : Territorial C terr) {b b' : W.Being}
    (hp : W.place b = W.place b') (j : C.Level) : b ∈ C.scope j ↔ b' ∈ C.scope j := by
  rw [h.scope_eq, h.scope_eq, hp]

theorem decided_at_hardware (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : LightDelay C V delay site response) {l : C.Law}
    (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task} {b : W.Being} (hsite : site t = W.place b)
    (hfast : Fast delay site response t) : V.seat (C.assigned l t) = W.place b :=
  (colony_decides V hD hP4 hfast).trans hsite

end Colonies

namespace Models

abbrev B4 := Fin 4

def kind4 : B4 → Kind := ![.human, .human, .ai, .human]

def substrate4 : B4 → Substrate := ![.body, .body, .cyber, .body]

def place4 : B4 → Place := ![.earth, .earth, .earth, .colony 0]

def gen4 : B4 → ℕ := ![0, 0, 0, 1]

abbrev world4 : World where
  Being := B4
  Entity := Fin 2
  kind := kind4
  substrate := substrate4
  place := place4
  gen := gen4
  sentient _ := True
  party _ := True
  actor _ := True
  members e := if e = 0 then {0} else {1, 2}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B4
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kind4, substrate4, Kind.Lives]
  entity_backed := fun e => by
    fin_cases e
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kind4]
  earth_now := fun b hb => by fin_cases b <;> simp_all [gen4, place4]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

def bad4 (s : Fin 2) (b : B4) : Prop := (s = 0 ∧ (b = 0 ∨ b = 2)) ∨ (s = 1 ∧ (b = 1 ∨ b = 3))

instance (s : Fin 2) (b : B4) : Decidable (bad4 s b) := by unfold bad4; infer_instance

def scope4 : Fin 3 → Set B4 := ![{3}, {0, 1, 2}, Set.univ]

def affected4 : Fin 2 → Set B4 := ![{3}, {0, 1, 2}]

noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → Fin 2 → B4 → ℝ) (fr : L → B4 → Unit → Prop)
    (asg : L → Fin 2 → Fin 3) : Contract world4 :=
  Assemble.assemble L feas
    { State := Fin 2, states := Finset.univ, bad := bad4, some_bad := by decide, some_good := by decide
      bad_possible := by decide
      standing_split := fun L => by
        have : (world4.finite_lineage L).toFinset = {L} := by ext; simp
        rw [this, Finset.sum_singleton]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kind4] }
    (.table w fun _ _ _ h => (h trivial).elim)
    (N := { free := fr, Measure := Empty, without := fun _ m => m.elim, needs := fun _ _ => ∅
            Level := Fin 3, Task := Fin 2, smaller := fun j k => j ≠ 2 ∧ k = 2, scope := scope4
            affected := affected4, able := fun j t => affected4 t ⊆ scope4 j, assigned := asg
            smaller_scope := fun j k h => by rw [h.2]; simp [scope4]
            smaller_irrefl := fun _ h => h.1 h.2, able_scope := fun _ _ h => h })

theorem upto4 {T : ℕ} (hT : 1 ≤ T) : world4.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ b, fun _ => world4.mem_upto.2 ?_⟩
  fin_cases b <;> simp [gen4]
  omega

theorem birthplace_model (C : Contract world4) : C.chance 0 = C.chance 1 ∧ C.chance 0 = C.chance 3 :=
  ⟨chance_eq_of_human rfl rfl (fun _ h => h) (fun _ h => h), chance_eq_of_human rfl rfl (fun _ h => h) (fun _ h => h)⟩

noncomputable def E2 : Economy (Fin 2) where
  n := ![1, 2]
  β := ![1, 1]
  κ := ![1, 1]
  n_pos := by intro i; fin_cases i <;> norm_num
  β_nonneg := by intro i; fin_cases i <;> norm_num
  κ_pos := by intro i; fin_cases i <;> norm_num

def pol4 : B4 → Option (Fin 2) := ![some 0, some 1, some 1, none]

noncomputable def wClimate (l : Fin 3) (_ : Fin 2) (b : B4) : ℝ :=
  match pol4 b with
  | some i => if l = 2 then E2.U E2.aE i + E2.τ i else E2.U E2.aN i
  | none => 1

noncomputable abbrev climC (feas : Set (Fin 3)) : Contract world4 :=
  mk (Fin 3) feas wClimate (fun _ _ _ => True) (fun _ _ => 1)

theorem E2_spill : ∃ i, E2.n i * E2.β i < E2.B :=
  ⟨0, by norm_num [E2, Economy.B, Fin.sum_univ_two]⟩

theorem climate_laws (feas : Set (Fin 3)) : ClimateLaws (climC feas) E2 pol4 0 2 where
  nash := fun s b i h => by show wClimate 0 s b = _; simp [wClimate, h]
  treaty := fun s b i h => by show wClimate 2 s b = _; simp [wClimate, h]
  outside := fun s b h => by show wClimate 2 s b = wClimate 0 s b; simp [wClimate, h]

theorem climate_unenforced (feas : Set (Fin 3)) : Unenforced (climC feas) E2 pol4 0 1 E2.aN where
  best := fun i R x => E2.nash_dominant i R x
  welfare := fun s b i h => by show wClimate 1 s b = _; simp [wClimate, h]
  outside := fun s b h => by show wClimate 1 s b = wClimate 0 s b; simp [wClimate, h]

theorem climate_consistent :
    ClimateLaws (climC Set.univ) E2 pol4 0 2 ∧ Unenforced (climC Set.univ) E2 pol4 0 1 E2.aN ∧
      (climC Set.univ).Justified 2 ∧ ¬ (climC Set.univ).Justified 0 ∧ ¬ (climC Set.univ).Justified 1 := by
  have hb : ∃ b i, pol4 b = some i := ⟨0, 0, rfl⟩
  have hst : Nonempty (climC Set.univ).State := ⟨(0 : Fin 2)⟩
  have hp := (climate_laws Set.univ).paretoBetter E2_spill hb hst
  refine ⟨climate_laws _, climate_unenforced _, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    (climate_laws _).not_justified E2_spill hb hst (Set.mem_univ _),
    (climate_unenforced _).not_justified (climate_laws _) E2_spill hb hst (Set.mem_univ _)⟩
  refine not_superior_of_le fun s b => ?_
  fin_cases l'
  · exact hp.1 s b
  · show (climC Set.univ).welfare 1 s b ≤ _
    rw [(climate_unenforced Set.univ).same_as_nash (climate_laws Set.univ) s b]
    exact hp.1 s b
  · exact le_rfl

theorem transfers_needed : E2.U E2.aE 0 < E2.U E2.aN 0 := by
  norm_num [E2, Economy.U, Economy.aE, Economy.aN, Economy.B, Fin.sum_univ_two]

theorem climate_needs_enforcement :
    (climC {0, 1}).Justified 0 ∧ (climC {0, 1}).Justified 1 := by
  have he : ∀ l : Fin 3, l ∈ ({0, 1} : Set (Fin 3)) → ∀ s b,
      (climC {0, 1}).welfare l s b = (climC {0, 1}).welfare 0 s b := by
    intro l hl s b
    rcases hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      exact (climate_unenforced {0, 1}).same_as_nash (climate_laws {0, 1}) s b
  refine ⟨⟨Or.inl rfl, fun l' hl' => not_superior_of_le fun s b => (he l' hl' s b).le⟩,
    ⟨Or.inr rfl, fun l' hl' => not_superior_of_le fun s b => ?_⟩⟩
  rw [he l' hl' s b, he 1 (Or.inr rfl) s b]

noncomputable def wTrade (l : Bool) (_ : Fin 2) (b : B4) : ℝ := if l = true ∧ b ≠ 3 then 4 / 3 else 1

noncomputable abbrev tradeC : Contract world4 := mk Bool Set.univ wTrade (fun _ _ _ => True) (fun _ _ => 1)

theorem trade_consistent :
    TradeLaws tradeC {0, 1, 2} false true (fun _ => 4) ∧ tradeC.Justified true ∧ ¬ tradeC.Justified false := by
  have hT : TradeLaws tradeC {0, 1, 2} false true (fun _ => 4) := by
    refine ⟨fun s => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show ∑ b ∈ ({0, 1, 2} : Finset B4), wTrade false s b < 4
      simp [wTrade]
      norm_num
    · show wTrade true s b = wTrade false s b + (4 - ∑ c ∈ ({0, 1, 2} : Finset B4), wTrade false s c) / 3
      have hb3 : b ≠ 3 := by
        intro h; subst h; simp at hb
      simp [wTrade, hb3]
      norm_num
    · show wTrade true s b = wTrade false s b
      have hb3 : b = 3 := by fin_cases b <;> simp_all
      simp [wTrade, hb3]
  refine ⟨hT, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => ?_⟩,
    hT.not_justified ⟨0, by simp⟩ ⟨(0 : Fin 2)⟩ (Set.mem_univ _)⟩
  show wTrade l' s b ≤ wTrade true s b
  by_cases hb : b = 3
  · simp [wTrade, hb]
  · cases l' <;> norm_num [wTrade, hb]

noncomputable def wTradeU (l : Bool) (_ : Fin 2) (b : B4) : ℝ :=
  if l = true then (if b = 0 then 3 else if b = 3 then 1 else 1 / 2) else 1

noncomputable abbrev tradeUC : Contract world4 := mk Bool Set.univ wTradeU (fun _ _ _ => True) (fun _ _ => 1)

theorem trade_needs_compensation : tradeUC.Justified false ∧ tradeUC.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_floor (t := 1) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (1 : ℝ) ≤ wTradeU false s b
        norm_num [wTradeU]
      · show wTradeU true 0 1 < 1
        norm_num [wTradeU]
  · cases l'
    · intro hs
      obtain ⟨T, hT⟩ := ((hs.1.apply id chooser_id).and (Filter.eventually_ge_atTop 1)).exists
      have h1 := hT.1
      unfold Contract.value at h1
      rw [upto4 hT.2] at h1
      change (∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wTradeU true s b)) ≤
        ∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wTradeU false s b) at h1
      norm_num [wTradeU, Fin.sum_univ_two, Fin.sum_univ_four] at h1
    · exact superior_irrefl _

noncomputable abbrev migC (w : Bool → Fin 2 → B4 → ℝ) : Contract world4 :=
  mk Bool Set.univ w (fun l b _ => l = true ∨ b ≠ 0) (fun _ _ => 1)

def migLib (w : Bool → Fin 2 → B4 → ℝ) : Liberties (migC w) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True
  exact l b x hx _ :=
    { frees := Or.inl rfl
      free_else := fun c y hc => iff_of_true (Or.inl rfl)
        (Or.inr fun e => hx (Or.inr fun e' => hc ⟨e.trans e'.symm, Subsingleton.elim _ _⟩))
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _

def wFree (l : Bool) (_ : Fin 2) (b : B4) : ℝ := if l = true ∧ b = 0 then 2 else 1

def wCostly (l : Bool) (_ : Fin 2) (b : B4) : ℝ :=
  if l = true then (if b = 0 then 2 else if b = 3 then 1 else 0) else 1

theorem migration_consistent :
    ¬ (migC wFree).ExAnteFreedom (migLib wFree).competent (migLib wFree).lift false ∧
      (migC wFree).Justified true ∧ ¬ (migC wFree).Justified false := by
  have hle : ∀ (l : Bool) s b, (migC wFree).welfare l s b ≤ (migC wFree).welfare true s b := by
    intro l s b
    show wFree l s b ≤ wFree true s b
    by_cases hb : b = 0
    · cases l <;> norm_num [wFree, hb]
    · norm_num [wFree, hb]
  refine ⟨restriction_rejected (migLib wFree) (b := 0) (x := ()) (by simp) (Set.mem_univ _)
      (fun s c _ => hle false s c) (fun s h => absurd trivial h)
      ⟨0, show wFree false 0 0 < wFree true 0 0 by norm_num [wFree]⟩,
    ⟨Set.mem_univ _, fun l' _ => not_superior_of_le (hle l')⟩,
    not_justified_of_better (Set.mem_univ true) (hle false) ⟨0, 0, by norm_num [wFree]⟩⟩

theorem migration_needs_protection :
    (migC wCostly).Justified false ∧
      (migC wCostly).ExAnteFreedom (migLib wCostly).competent (migLib wCostly).lift false ∧
      ¬ (migC wCostly).free false 0 () := by
  have hfl : ∀ s b, (1 : ℝ) ≤ (migC wCostly).welfare false s b := fun s b => by
    show (1 : ℝ) ≤ wCostly false s b
    simp [wCostly]
  have hlow : ∃ s b, (migC wCostly).welfare true s b < 1 := ⟨0, 1, by norm_num [wCostly]⟩
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun b x hx _ => ?_, by simp⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_floor hfl hlow
  · have hb : b = 0 := by
      by_contra h
      exact hx (Or.inr h)
    subst hb
    have hsov : ∀ s, (migC wCostly).welfare false s 0 ≤ (migC wCostly).welfare true s 0 := fun s => by
      show wCostly false s 0 ≤ wCostly true s 0
      norm_num [wCostly]
    rw [show (migLib wCostly).lift false 0 x = true from rfl,
      judged_eq_of_le (migLib wCostly).competent hsov]
    exact not_superior_of_floor hfl hlow

def wSec (cost : ℝ) (l : Bool) (s : Fin 2) (b : B4) : ℝ :=
  if b = 3 then 4 else if l = true then 4 - cost else
    if (s = 0 ∧ (b = 1 ∨ b = 2)) ∨ (s = 1 ∧ b = 0) then 0 else 4

def V4 (b : B4) : ℝ := if b = 3 then 0 else 4

def c4 (cost : ℝ) (b : B4) : ℝ := if b = 3 then 0 else cost

noncomputable abbrev secC (cost : ℝ) : Contract world4 :=
  mk Bool Set.univ (wSec cost) (fun _ _ _ => True) (fun _ _ => 1)

theorem security_consistent :
    Security (secC 1) false true (fun _ => 4) V4 (c4 1) ∧ (secC 1).Justified true ∧
      ¬ (secC 1).Justified false := by
  have hS : Security (secC 1) false true (fun _ => 4) V4 (c4 1) := by
    refine ⟨fun b => ?_, fun b => ?_, fun s b => ?_, fun s b => ?_, fun b => ?_⟩
    · show (0 : ℝ) ≤ c4 1 b
      fin_cases b <;> norm_num [c4]
    · show c4 1 b ≤ V4 b
      fin_cases b <;> norm_num [c4, V4]
    · show wSec 1 false s b = 4 ∨ wSec 1 false s b = 4 - V4 b
      fin_cases s <;> fin_cases b <;> norm_num [wSec, V4]
    · show wSec 1 true s b = 4 - c4 1 b
      fin_cases b <;> norm_num [wSec, c4]
    · show ∑ s : Fin 2, 1 * wSec 1 false s b ≤ ∑ s : Fin 2, 1 * (4 - c4 1 b)
      fin_cases b <;> norm_num [wSec, c4, Fin.sum_univ_two]
  refine ⟨hS, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 true (Set.mem_univ _) (hS.superior
    ⟨0, ?_⟩)⟩
  · cases l'
    · refine not_superior_of_floor (t := 3) (fun s b => ?_) ⟨0, 1, by norm_num [wSec]⟩
      show (3 : ℝ) ≤ wSec 1 true s b
      by_cases hb : b = 3 <;> norm_num [wSec, hb]
    · exact superior_irrefl _
  · show ∑ s : Fin 2, 1 * wSec 1 false s 0 < ∑ s : Fin 2, 1 * (4 - c4 1 0)
    norm_num [wSec, c4, Fin.sum_univ_two]

theorem security_needs_fair : ¬ (secC 3).Prefers true false := by
  intro h
  obtain ⟨T, hT⟩ := ((h.apply id chooser_id).and (Filter.eventually_ge_atTop 1)).exists
  have h1 := hT.1
  unfold Contract.value at h1
  rw [upto4 hT.2] at h1
  change (∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wSec 3 false s b)) ≤
    ∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wSec 3 true s b) at h1
  norm_num [wSec, Fin.sum_univ_two, Fin.sum_univ_four] at h1

def wWar (l : Bool) (_ : Fin 2) (b : B4) : ℝ := if l = false ∧ b ≠ 3 then 1 else 2

noncomputable abbrev warC : Contract world4 := mk Bool Set.univ wWar (fun _ _ _ => True) (fun _ _ => 1)

def dWar (_ : Fin 2) (b : B4) : ℝ := if b = 3 then 0 else 1

theorem war_consistent : War warC false true dWar ∧ warC.Justified true ∧ ¬ warC.Justified false := by
  have hW : War warC false true dWar := by
    refine ⟨fun s b => ?_, fun s b => ?_, ⟨0, 0, by norm_num [dWar]⟩⟩
    · show wWar false s b = wWar true s b - dWar s b
      by_cases hb : b = 3 <;> norm_num [wWar, dWar, hb]
    · show (0 : ℝ) ≤ dWar s b
      by_cases hb : b = 3 <;> norm_num [dWar, hb]
  refine ⟨hW, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => ?_⟩, hW.not_justified (Set.mem_univ _)⟩
  show wWar l' s b ≤ wWar true s b
  by_cases hb : b = 3
  · simp [wWar, hb]
  · cases l' <;> norm_num [wWar, hb]

def seat4 : Fin 3 → Place := ![.colony 0, .earth, .earth]

def site4 : Fin 2 → Place := ![.colony 0, .earth]

def resp4 : Fin 2 → ℝ := ![60, 1000000]

def delay4 (p q : Place) : ℝ := if p = q then 0 else 1000

def wColony (l : Fin 2 → Fin 3) (_ : Fin 2) (b : B4) : ℝ := if b = 3 ∧ l 0 ≠ 0 then 0 else 1

noncomputable abbrev colonyC (feas : Set (Fin 2 → Fin 3)) : Contract world4 :=
  mk (Fin 2 → Fin 3) feas wColony (fun _ _ _ => True) (fun l => l)

def colonyLevels (feas : Set (Fin 2 → Fin 3)) : Levels (colonyC feas) where
  move l t j := Function.update l t j
  move_assigned l t j := by simp
  can j t := delay4 (seat4 j) (site4 t) ≤ resp4 t
  seat := seat4

theorem fast_colony (feas : Set (Fin 2 → Fin 3)) :
    Fast (C := colonyC feas) delay4 site4 resp4 0 := by
  intro p hp
  show resp4 0 < delay4 p (site4 0)
  norm_num [delay4, hp, resp4]

theorem colony_consistent :
    LightDelay (colonyC Set.univ) (colonyLevels Set.univ) delay4 site4 resp4 ∧
      UnableBeaten (colonyC Set.univ) (colonyLevels Set.univ) ∧ (colonyC Set.univ).Justified ![0, 1] ∧
      (colonyLevels Set.univ).seat ((colonyC Set.univ).assigned ![0, 1] 0) = site4 0 ∧
      Territorial (colonyC Set.univ) ![{.colony 0}, {.earth}, Set.univ] ∧
      ∀ j, (2 : B4) ∈ (colonyC Set.univ).scope j ↔ (0 : B4) ∈ (colonyC Set.univ).scope j := by
  have hD : LightDelay (colonyC Set.univ) (colonyLevels Set.univ) delay4 site4 resp4 := ⟨fun _ _ h => h⟩
  have hU : UnableBeaten (colonyC Set.univ) (colonyLevels Set.univ) := by
    refine ⟨fun l t _ hcan => ?_⟩
    have ht : t = 0 := by
      by_contra ht
      have : t = 1 := by fin_cases t <;> simp_all
      subst this
      apply hcan
      show delay4 (seat4 (l 1)) (site4 1) ≤ resp4 1
      unfold delay4
      split_ifs <;> norm_num [resp4]
    subst ht
    have hl0 : l 0 ≠ 0 := by
      intro h0
      apply hcan
      show delay4 (seat4 (l 0)) (site4 0) ≤ resp4 0
      rw [h0]
      norm_num [delay4, seat4, site4, resp4]
    refine ⟨Function.update l 0 0, Set.mem_univ _, superior_of_paretoBetter ⟨fun s b => ?_, 0, 3, ?_⟩⟩
    · show wColony l s b ≤ wColony (Function.update l 0 0) s b
      unfold wColony
      split_ifs <;> simp_all
    · show wColony l 0 3 < wColony (Function.update l 0 0) 0 3
      simp [wColony, hl0]
  have hJ : (colonyC Set.univ).Justified ![0, 1] :=
    ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => by
      show wColony l' s b ≤ wColony ![0, 1] s b
      unfold wColony
      split_ifs <;> simp_all⟩
  have hTerr : Territorial (colonyC Set.univ) ![{.colony 0}, {.earth}, Set.univ] := by
    refine ⟨fun j b => ?_⟩
    show b ∈ scope4 j ↔ place4 b ∈ (![{.colony 0}, {.earth}, Set.univ] : Fin 3 → Set Place) j
    fin_cases j <;> fin_cases b <;> simp [scope4, place4]
  exact ⟨hD, hU, hJ, Justified.decides_at_site _ hD hU hJ (fast_colony _), hTerr,
    fun j => hTerr.same_place (b := (2 : B4)) (b' := 0) rfl j⟩

theorem subsidiary_model :
    (colonyC Set.univ).Subsidiary ![0, 1] ∧ ¬ (colonyC Set.univ).Subsidiary ![0, 2] := by
  refine ⟨fun t => ?_, fun h => ?_⟩
  · fin_cases t
    · refine ⟨?_, fun j hj => absurd hj.2 (by decide)⟩
      show affected4 0 ⊆ scope4 0
      simp [affected4, scope4]
    · refine ⟨?_, fun j hj => absurd hj.2 (by decide)⟩
      show affected4 1 ⊆ scope4 1
      simp [affected4, scope4]
  · refine not_above_able h (t := 1) (j := 1) ?_ ⟨by decide, rfl⟩
    show affected4 1 ⊆ scope4 1
    simp [affected4, scope4]

theorem colony_needs_unable :
    (colonyC {![1, 1]}).Justified ![1, 1] ∧
      (colonyLevels {![1, 1]}).seat ((colonyC {![1, 1]}).assigned ![1, 1] 0) ≠ site4 0 ∧
      ¬ UnableBeaten (colonyC {![1, 1]}) (colonyLevels {![1, 1]}) := by
  have hJ : (colonyC {![1, 1]}).Justified ![1, 1] := justified_of_feasible_eq_singleton rfl
  have hne : (colonyLevels {![1, 1]}).seat ((colonyC {![1, 1]}).assigned ![1, 1] 0) ≠ site4 0 := by
    show seat4 (![1, 1] 0) ≠ site4 0
    simp [seat4, site4]
  exact ⟨hJ, hne, fun hU => hne (Justified.decides_at_site _ ⟨fun _ _ h => h⟩ hU hJ (fast_colony _))⟩

end Models

end Lex.International

namespace Lex.International

open Finset
variable {W : World} {C : Contract W}

theorem War.toSpares {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : War C lW lP d) : Contract.Spares C lW lP d :=
  ⟨h.destroys, h.nonneg, h.somewhere⟩

theorem _root_.Lex.Contract.Spares.toWar {l l' : C.Law} {d : C.State → W.Being → ℝ} (h : Contract.Spares C l l' d) : International.War C l l' d :=
  ⟨h.less, h.nonneg, h.somewhere⟩

structure RoundTrip (C : Contract W) (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place)
    (response : C.Task → ℝ) : Prop where
  can_rt : ∀ j t, V.can j t → delay (site t) (V.seat j) + delay (V.seat j) (site t) ≤ response t

section CoreV7

variable {W : World} {C : Contract W}

open Contract in

theorem ban_fails_freedom_step (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible) (hu : Unharmed C l (L.lift l b x) b)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) :
    ¬ WeighedFreedomStrict C L.competent L.lift l := by
  intro h
  obtain ⟨T, hT⟩ := (h b x hx hf).exists
  have hle : C.value T id l ≤ valueP C T id (judged C L.competent l (L.lift l b x) b) := by
    unfold Contract.value valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (welfare_le_judged L.competent hu hself s c) (weight_pos s c).le
  linarith

structure SureLoss (C : Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ) : Prop where
  drafted : ∀ s b, C.welfare lD s b = w b ∨ C.welfare lD s b = w b - V b
  V_nonneg : ∀ b, 0 ≤ V b
  paid : ∀ s b, C.welfare lP s b = w b - c b
  cost_le : ∀ b, c b ≤ V b
  fair : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b)

theorem SureLoss.expect_le {lD lP : C.Law} {w V c : W.Being → ℝ} (h : SureLoss C lD lP w V c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (b : W.Being) : Contract.expect C φ lD b ≤ Contract.expect C φ lP b := by
  unfold Contract.expect
  rcases le_or_gt (c b) 0 with hc | hc
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
    rw [h.paid]
    rcases h.drafted s b with e | e <;> rw [e] <;> linarith [h.V_nonneg b]
  · have hV : w b - V b ≤ w b := by linarith [h.V_nonneg b]
    refine Contract.two_point (X := fun s => C.welfare lP s b) (Y := fun s => C.welfare lD s b)
      (fun s _ => (C.prob_pos s).le) hφ hV (fun s _ => h.drafted s b) (fun s _ => ?_) ?_
    · show w b - V b ≤ C.welfare lP s b ∧ C.welfare lP s b ≤ w b
      rw [h.paid]
      constructor <;> linarith [h.cost_le b]
    · calc ∑ s ∈ C.states, C.prob s * C.welfare lD s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b) := h.fair b
        _ = ∑ s ∈ C.states, C.prob s * C.welfare lP s b :=
            Finset.sum_congr rfl fun s _ => by rw [h.paid]

theorem SureLoss.prefers {lD lP : C.Law} {w V c : W.Being → ℝ} (h : SureLoss C lD lP w V c) : C.Prefers lP lD :=
  Contract.prefers_of_expect fun _ hφ b => h.expect_le hφ b

theorem SureLoss.superior {lD lP : C.Law} {w V c : W.Being → ℝ} (h : SureLoss C lD lP w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lP lD := by
  refine Contract.superior_of_expect (fun _ hφ b => h.expect_le hφ b) ?_
  obtain ⟨b, hb⟩ := hstrict
  refine ⟨b, ?_⟩
  unfold Contract.expect
  calc ∑ s ∈ C.states, C.prob s * id (C.welfare lD s b) < ∑ s ∈ C.states, C.prob s * (w b - c b) := hb
    _ = ∑ s ∈ C.states, C.prob s * id (C.welfare lP s b) :=
        Finset.sum_congr rfl fun s _ => by rw [h.paid]; rfl

theorem Security.toSureLoss {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c) :
    SureLoss C lN lS w V c :=
  ⟨h.without, fun b => (h.cost_nonneg b).trans (h.cost_le b), h.deterred, h.cost_le, h.fair⟩

end CoreV7

end Lex.International
