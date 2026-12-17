import Lex.PublicCoinLawT

namespace Lex.PublicCoinLaw

set_option linter.unusedVariables false

open Classical

variable {W : World}

theorem le_provEq (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P)
    (hfix : FixesProv C.holds P ∧ FixesProv C.free P ∧ FixesProv C.inForce P ∧ FixesProv C.checks P ∧
      FixesProv C.needs P ∧ FixesProv C.assigned P) {x y : C.Law} (h : P x y) : ProvEq C x y :=
  (draw_iff_provEq C P hP hfix).1 ⟨⟨![x, y], h⟩, rfl, rfl⟩

theorem provEq_greatest (C : Contract W) :
    SameProv C (ProvEq C) ∧
      (FixesProv C.holds (ProvEq C) ∧ FixesProv C.free (ProvEq C) ∧ FixesProv C.inForce (ProvEq C) ∧
        FixesProv C.checks (ProvEq C) ∧ FixesProv C.needs (ProvEq C) ∧ FixesProv C.assigned (ProvEq C)) ∧
      ∀ P : C.Law → C.Law → Prop, SameProv C P →
        (FixesProv C.holds P ∧ FixesProv C.free P ∧ FixesProv C.inForce P ∧ FixesProv C.checks P ∧
          FixesProv C.needs P ∧ FixesProv C.assigned P) → ∀ x y, P x y → ProvEq C x y :=
  ⟨provEq_sameProv C, provEq_fixes C, fun P hP hfix x y h => le_provEq C P hP hfix h⟩

theorem draw_iff_provEq_at (C : Contract W) {x y : C.Law} :
    (∃ f : (coinExt C (ProvEq C) (provEq_sameProv C)).Law, f.1 0 = x ∧ f.1 1 = y) ↔ ProvEq C x y :=
  ⟨(draw_iff_provEq C (ProvEq C) (provEq_sameProv C) (provEq_fixes C)).1, fun h => ⟨⟨![x, y], h⟩, rfl, rfl⟩⟩

theorem drawT_iff_provEq_at (C : Contract W) {x y : C.Law} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∃ f : (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).Law, f.1 0 = x ∧ f.1 1 = y) ↔ ProvEq C x y :=
  ⟨(drawT_iff_provEq C (ProvEq C) (provEq_sameProv C) (provEq_fixes C) ht0 ht1).1,
    fun h => ⟨⟨![x, y], h⟩, rfl, rfl⟩⟩

theorem eq_sameProv (C : Contract W) : SameProv C (fun x y : C.Law => x = y) where
  refl x := rfl
  inForce x y m h hx := h ▸ hx
  without x y m h := h ▸ rfl

theorem eq_fixes (C : Contract W) :
    FixesProv C.holds (fun x y : C.Law => x = y) ∧ FixesProv C.free (fun x y : C.Law => x = y) ∧
      FixesProv C.inForce (fun x y : C.Law => x = y) ∧ FixesProv C.checks (fun x y : C.Law => x = y) ∧
      FixesProv C.needs (fun x y : C.Law => x = y) ∧ FixesProv C.assigned (fun x y : C.Law => x = y) :=
  ⟨fun x y h => h ▸ rfl, fun x y h => h ▸ rfl, fun x y h => h ▸ rfl, fun x y h => h ▸ rfl, fun x y h => h ▸ rfl,
    fun x y h => h ▸ rfl⟩

theorem eq_no_coin (C : Contract W) {x y : C.Law} (hxy : x ≠ y) :
    ¬ ∃ f : (coinExt C (fun x y : C.Law => x = y) (eq_sameProv C)).Law, f.1 0 = x ∧ f.1 1 = y := by
  rintro ⟨f, h0, h1⟩
  have := f.2
  rw [h0, h1] at this
  exact hxy this

end Lex.PublicCoinLaw
