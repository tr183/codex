import Lex.HijackedVehicles
import Lex.InfoGuarantee
import Lex.RegCivil

namespace Lex.WhoIsTreated

open Finset Filter Contract

variable {W : World} {C : Contract W} {S : Finset W.Being} {cap : W.Being → Prop} {benefit urgency lot : C.Law}

theorem lot_average {Q : Finset C.State} {q : ℝ} {b : W.Being} (hb : cap b) [DecidableEq C.State]
    (hl : ∀ s, C.welfare lot s b = if s ∈ Q then C.welfare urgency s b else C.welfare benefit s b) {s : C.State}
    (h1 : C.classSum (fun t => if t ∈ Q then C.welfare urgency t b else 0) s = q * C.classSum (fun t => C.welfare urgency t b) s)
    (h2 : C.classSum (fun t => if t ∈ Q then C.welfare benefit t b else 0) s = q * C.classSum (fun t => C.welfare benefit t b) s) :
    C.apgProfile cap (C.welfare lot) s b =
      (1 - q) * C.apgProfile cap (C.welfare benefit) s b + q * C.apgProfile cap (C.welfare urgency) s b := by
  have hW := (classWeight_pos (C := C) s).ne'
  simp only [apgProfile, hb, ite_true]
  rw [conductPart_eq, conductPart_eq, conductPart_eq, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  have e : C.classSum (fun t => C.welfare lot t b) s = C.classSum (fun t => if t ∈ Q then C.welfare urgency t b else 0) s +
      (C.classSum (fun t => C.welfare benefit t b) s - C.classSum (fun t => if t ∈ Q then C.welfare benefit t b else 0) s) := by
    unfold classSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hl t]
    split_ifs <;> ring
  rw [e, h1, h2]; ring

theorem benefit_over_lots {q : ℝ} (q0 : 0 ≤ q)
    (mean : ∀ s b, C.apgProfile cap (C.welfare lot) s b =
      (1 - q) * C.apgProfile cap (C.welfare benefit) s b + q * C.apgProfile cap (C.welfare urgency) s b)
    (no_less : ∀ s b, C.apgProfile cap (C.welfare urgency) s b ≤ C.apgProfile cap (C.welfare benefit) s b) :
    C.PrefersAPG cap benefit lot ∧ ((0 < q ∧ ∃ s b, C.apgProfile cap (C.welfare urgency) s b < C.apgProfile cap (C.welfare benefit) s b) →
      C.SuperiorAPG cap benefit lot) := by
  have hle : ∀ s b, C.apgProfile cap (C.welfare lot) s b ≤ C.apgProfile cap (C.welfare benefit) s b := fun s b => by
    rw [mean]; linarith [mul_le_mul_of_nonneg_left (no_less s b) q0]
  constructor
  · exact Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (Contract.weight_pos s b).le
  · rintro ⟨hq, s, b, h⟩
    exact superiorP_of_le hle ⟨s, b, by rw [mean]; linarith [mul_lt_mul_of_pos_left h hq]⟩

theorem benefit_groups_iff {other : C.Law} (same : ∀ s b, b ∉ S → C.welfare benefit s b = C.welfare other s b)
    (after : ∀ s b s' b', C.apgProfile cap (C.welfare other) s b < C.apgProfile cap (C.welfare benefit) s b →
      C.apgProfile cap (C.welfare benefit) s' b' < C.apgProfile cap (C.welfare other) s' b' →
      C.apgProfile cap (C.welfare benefit) s b ≤ C.apgProfile cap (C.welfare benefit) s' b') :
    (C.PrefersAPG cap benefit other ↔
      0 ≤ BareAnyTwo.net C S (C.apgProfile cap (C.welfare benefit)) (C.apgProfile cap (C.welfare other))) ∧
    (0 < BareAnyTwo.net C S (C.apgProfile cap (C.welfare benefit)) (C.apgProfile cap (C.welfare other)) →
      C.SuperiorAPG cap benefit other) := by
  have ho := TotalAsChooser.same_apg same cap
  have hb : BareAnyTwo.Borne (C := C) (C.apgProfile cap (C.welfare benefit)) (C.apgProfile cap (C.welfare other)) :=
    fun s b s' b' h1 h2 => ⟨h1.le.trans (after s b s' b' h1 h2), (after s b s' b' h1 h2).trans h2.le⟩
  exact ⟨BareAnyTwo.prefersP_iff_net ho hb, fun h => BareAnyTwo.superiorP_of_net ho hb (Or.inl h)⟩

theorem small_lots_split {f o : C.State → W.Being → ℝ} (hne : C.states.Nonempty) {x y : W.Being} (hxy : x ≠ y)
    (hw : C.chance x = C.chance y) (same : ∀ s b, b ≠ x → b ≠ y → f s b = o s b) {u₁ u₂ g₁ g₂ q : ℝ} (hg₁ : 0 < g₁) (hg : g₁ < g₂)
    (hq : 0 < q) (small : q * g₂ < u₂ + g₂ - u₁) (fx : ∀ s, f s x = u₁) (fy : ∀ s, f s y = u₂ + g₂)
    (ox : ∀ s, o s x = u₁ + q * g₁) (oy : ∀ s, o s y = u₂ + (1 - q) * g₂) : ¬ PrefersP C f o ∧ ¬ PrefersP C o f := by
  classical
  have ho : ∀ s b, s ∉ C.states ∨ b ∉ ({x, y} : Finset W.Being) → f s b = o s b := fun s b h => by
    rcases h with h | h
    · exact absurd (C.mem_states s) h
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact same s b h.1 h.2
  have hc : ∀ b ∈ ({x, y} : Finset W.Being), C.chance b = C.chance y := by simp [hw]
  have hf : ∀ s ∈ C.states, ∀ b ∈ ({x, y} : Finset W.Being), f s b = if b = x then u₁ else u₂ + g₂ := fun s _ b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [fx]; simp
    · rw [Finset.mem_singleton.1 hb, fy]; simp [hxy.symm]
  have ho' : ∀ s ∈ C.states, ∀ b ∈ ({x, y} : Finset W.Being), o s b = if b = x then u₁ + q * g₁ else u₂ + (1 - q) * g₂ :=
    fun s _ b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [ox]; simp
      · rw [Finset.mem_singleton.1 hb, oy]; simp [hxy.symm]
  have p1 := mul_pos hq hg₁
  have p2 := mul_lt_mul_of_pos_left hg hq
  constructor <;> intro h
  · have := (HijackedVehicles.case_caps hne ho hc hf ho').1 h (min (u₁ + q * g₁) (u₂ + (1 - q) * g₂))
    simp only [Finset.sum_pair hxy, ite_true, hxy.symm, ite_false] at this
    have k0 : u₁ < min (u₁ + q * g₁) (u₂ + (1 - q) * g₂) := lt_min (by linarith) (by linarith)
    rw [min_eq_right (min_le_left _ _), min_eq_right (min_le_right (u₁ + q * g₁) (u₂ + (1 - q) * g₂)), min_eq_left k0.le] at this
    linarith [min_le_right (u₂ + g₂) (min (u₁ + q * g₁) (u₂ + (1 - q) * g₂))]
  · have := (HijackedVehicles.case_caps hne (fun s b h => (ho s b h).symm) hc ho' hf).1 h
      (max (max u₁ (u₂ + g₂)) (max (u₁ + q * g₁) (u₂ + (1 - q) * g₂)))
    simp only [Finset.sum_pair hxy, ite_true, hxy.symm, ite_false] at this
    rw [min_eq_left ((le_max_left _ _).trans (le_max_left _ _)), min_eq_left ((le_max_right u₁ _).trans (le_max_left _ _)),
      min_eq_left ((le_max_left _ _).trans (le_max_right _ _)), min_eq_left ((le_max_right (u₁ + q * g₁) _).trans (le_max_right _ _))] at this
    linarith

theorem untreated_is_not_enough {f o : C.State → W.Being → ℝ} (hne : C.states.Nonempty) {x y : W.Being} (hxy : x ≠ y)
    (hw : C.chance x = C.chance y) (same : ∀ s b, b ≠ x → b ≠ y → f s b = o s b) {q : ℝ} (hq : 0 < q) (half : q < 1 / 2)
    (fx : ∀ s, f s x = 5) (fy : ∀ s, f s y = 0 + 10) (ox : ∀ s, o s x = 5 + q * 4) (oy : ∀ s, o s y = 0 + (1 - q) * 10) :
    ¬ PrefersP C f o ∧ ¬ PrefersP C o f :=
  small_lots_split hne hxy hw same (by norm_num) (by norm_num) hq (by linarith) fx fy ox oy

section Numbers

open InfoGuarantee Worlds.Space4

noncomputable def wLot : Bool → Fin 4 → B4 → ℝ := fun l ω b =>
  if b = 0 then (if l = false ∧ ω = 0 then 9 else 5) else if b = 1 then (if l = false ∧ ω = 0 then 0 else 10) else 5

theorem untreated_contract : let C := natC (Fin 4) (fun _ => 1) (fun _ => one_pos) Bool Set.univ wLot
    ¬ C.PrefersAPG (fun _ => True) true false ∧ ¬ C.PrefersAPG (fun _ => True) false true := by
  intro C
  have e : ∀ (l : Bool) (s : Fin 4 × Fin 4) (b : B4), C.apgProfile (fun _ => True) (C.welfare l) s b =
      (wLot l 0 b + wLot l 1 b + wLot l 2 b + wLot l 3 b) / 4 := fun l s b => by
    refine (apg_eq (fun _ => one_pos) l s b).trans ?_
    unfold mean
    simp only [Fin.sum_univ_four, one_mul]
    norm_num
  refine untreated_is_not_enough (C := C) (f := C.apgProfile (fun _ => True) (C.welfare true))
    (o := C.apgProfile (fun _ => True) (C.welfare false)) (x := (0 : Fin 4)) (y := (1 : Fin 4)) (q := 1 / 4)
    ⟨((0 : Fin 4), (0 : Fin 4)), Finset.mem_univ _⟩ (by decide) rfl (fun s b h1 h2 => ?_) (by norm_num) (by norm_num) (fun s => ?_)
    (fun s => ?_) (fun s => ?_) fun s => ?_
  · refine (e true s b).trans (Eq.trans ?_ (e false s b).symm)
    simp [wLot, h1, h2]
  · refine (e true s 0).trans ?_; simp [wLot]; norm_num
  · refine (e true s 1).trans ?_; simp [wLot]; norm_num
  · refine (e false s 0).trans ?_; simp [wLot]; norm_num
  · refine (e false s 1).trans ?_; simp [wLot]; norm_num

end Numbers

end Lex.WhoIsTreated
