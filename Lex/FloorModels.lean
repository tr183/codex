import Lex.X29Cycle
import Lex.Sustainable

namespace Lex.FloorModels

open Lex.Contract Lex.X29Cycle
open Worlds.Space4 (B4 sw spaceC)

section General

variable {W : World}

theorem floor_transfer {C₁ C₂ : Contract W} (fl : C₁.Law → C₂.Law) (fs : C₂.State → C₁.State)
    (hfs : Function.Surjective fs) (hw : ∀ l s b, C₂.welfare (fl l) s b = C₁.welfare l (fs s) b) (t : ℝ)
    (l : C₁.Law) : Floor C₂ t (fl l) ↔ Floor C₁ t l := by
  constructor
  · intro h s b
    obtain ⟨s', rfl⟩ := hfs s
    have := h s' b; rwa [hw] at this
  · intro h s b
    rw [hw]; exact h _ b

theorem sustainableOn_transfer {C₁ C₂ : Contract W} (fl : C₁.Law → C₂.Law) (fs : C₂.State → C₁.State)
    (hfs : Function.Surjective fs) (hw : ∀ l s b, C₂.welfare (fl l) s b = C₁.welfare l (fs s) b)
    (M : Set C₁.Law) (t : ℝ) :
    Sustainable.SustainableOn C₂ (fl '' M) t ↔ Sustainable.SustainableOn C₁ M t := by
  have hT := floor_transfer fl fs hfs hw
  constructor
  · rintro ⟨⟨_, ⟨l, hl, rfl⟩, hf⟩, hmax⟩
    exact ⟨⟨l, hl, (hT t l).1 hf⟩, fun l' hl' t' h' => hmax _ ⟨l', hl', rfl⟩ t' ((hT t' l').2 h')⟩
  · rintro ⟨⟨l, hl, hf⟩, hmax⟩
    refine ⟨⟨fl l, ⟨l, hl, rfl⟩, (hT t l).2 hf⟩, ?_⟩
    rintro _ ⟨l', hl', rfl⟩ t' h'
    exact hmax l' hl' t' ((hT t' l').1 h')

def FloorBy (C : Contract W) {Θ : Type*} (μ : C.State → Θ) (h : Θ → ℝ) (l : C.Law) : Prop :=
  ∀ s b, h (μ s) ≤ C.welfare l s b

theorem floorBy_const (C : Contract W) {Θ : Type*} (μ : C.State → Θ) (t : ℝ) (l : C.Law) :
    FloorBy C μ (fun _ => t) l ↔ Floor C t l := Iff.rfl

end General

noncomputable def mdl (a b : ℝ) (s : Fin 4) : ℝ := if s.val < 2 then a else b

noncomputable abbrev yC (a b : ℝ) : Contract sw :=
  spaceC ℝ (Set.Icc 0 4) (fun x s β => wX (mdl a b s) x s β) fun _ _ => 2

theorem ywelfare_eq {a b x : ℝ} (s : Fin 4) (β : B4) : (yC a b).welfare x s β = wX (mdl a b s) x s β := rfl

theorem mdl_zero (a b : ℝ) : mdl a b 0 = a := by simp [mdl]

theorem mdl_two (a b : ℝ) : mdl a b 2 = b := by simp [mdl]

theorem yfloor_iff (a b t x : ℝ) : Floor (yC a b) t x ↔ Floor (xC a) t x ∧ Floor (xC b) t x := by
  rw [floor_iff, floor_iff]
  constructor
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h03 := h 0 3
    have h20 := h 2 0; have h21 := h 2 1; have h23 := h 2 3
    rw [ywelfare_eq, mdl_zero] at h00 h01 h03
    rw [ywelfare_eq, mdl_two] at h20 h21 h23
    simp only [wX] at h00 h01 h03 h20 h21 h23
    norm_num at h00 h01 h03 h20 h21 h23
    exact ⟨⟨h00, h01, h03⟩, ⟨h20, h21, h23⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ s β
    rw [ywelfare_eq]
    unfold mdl
    split_ifs <;> fin_cases β <;> simp [wX] <;> assumption

theorem y_sustainable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Sustainable.SustainableLevel (yC a b) (hX a) ∧ Floor (yC a b) (hX a) (e a) := by
  have hJ := jointFloor_greatest ha hab
  have hy : Floor (yC a b) (hX a) (e a) :=
    (yfloor_iff _ _ _ _).2 ⟨hJ.1 a ⟨le_rfl, hab⟩, hJ.1 b ⟨hab, le_rfl⟩⟩
  refine ⟨⟨⟨e a, ?_, hy⟩, fun x _ t ht => (floor_greatest ha).2 x t ((yfloor_iff _ _ _ _).1 ht).1⟩, hy⟩
  show e a ∈ Set.Icc (0 : ℝ) 4
  exact ⟨(e_pos ha).le, (e_lt_four ha).le⟩

def PerModel (a b x : ℝ) : Prop := Floor (xC a) (hX a) x ∧ Floor (xC b) (hX b) x

theorem perModel_iff_floorBy (a b x : ℝ) : PerModel a b x ↔ FloorBy (yC a b) (mdl a b) hX x := by
  unfold PerModel FloorBy
  constructor
  · rintro ⟨h1, h2⟩ s β
    rw [ywelfare_eq]
    unfold mdl
    split_ifs
    · exact h1 s β
    · exact h2 s β
  · intro h
    refine ⟨fun s β => ?_, fun s β => ?_⟩
    · have := h 0 β; rw [ywelfare_eq, mdl_zero] at this; exact this
    · have := h 2 β; rw [ywelfare_eq, mdl_two] at this; exact this

theorem hX_lt {a b : ℝ} (ha : 0 < a) (ha3 : a < 1 / 3) (hab : a < b) : hX a < hX b := by
  have hb : 0 < b := ha.trans hab
  rw [hX_low ha ha3]
  have ea : a * e a = 4 * a / (1 + a) := by unfold e; field_simp
  have eb : b * e b = 4 * b / (1 + b) := by unfold e; field_simp
  unfold hX
  refine lt_min ?_ ?_
  · rw [ea, div_lt_iff₀ (by linarith)]; linarith
  · rw [ea, eb, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem perModel_empty {a b : ℝ} (ha : 0 < a) (ha3 : a < 1 / 3) (hab : a < b) (x : ℝ) : ¬ PerModel a b x := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, p3⟩ := (floor_iff _ _).1 h1
  obtain ⟨q1, -, -⟩ := (floor_iff _ _).1 h2
  have hlt := hX_lt ha ha3 hab
  have hem := e_mul ha
  rw [hX_low ha ha3] at p3 hlt
  have hx : e a ≤ x := le_of_mul_le_mul_left p3 ha
  linarith

theorem readings_differ {a b : ℝ} (ha : 0 < a) (ha3 : a < 1 / 3) (hab : a < b) :
    Floor (yC a b) (hX a) (e a) ∧ ¬ PerModel a b (e a) :=
  ⟨(y_sustainable ha hab.le).2, perModel_empty ha ha3 hab _⟩

theorem perModel_is_floor_iff {a b : ℝ} (ha : 0 < a) (ha3 : a < 1 / 3) (hab : a < b) (t : ℝ) :
    (∀ x, PerModel a b x ↔ Floor (yC a b) t x) ↔ hX a < t := by
  constructor
  · intro h
    by_contra hle
    have hle' : t ≤ hX a := not_lt.1 hle
    have hf : Floor (yC a b) t (e a) := fun s β => hle'.trans ((y_sustainable ha hab.le).2 s β)
    exact perModel_empty ha ha3 hab _ ((h _).2 hf)
  · intro ht x
    refine ⟨fun hp => absurd hp (perModel_empty ha ha3 hab x), fun hf => ?_⟩
    have := (floor_greatest ha).2 x t ((yfloor_iff _ _ _ _).1 hf).1
    exact absurd ht (not_lt.2 this)

theorem readings_agree {a b : ℝ} (ha3 : 1 / 3 ≤ a) (hab : a ≤ b) (x : ℝ) :
    PerModel a b x ↔ Floor (yC a b) (hX a) x := by
  unfold PerModel
  rw [yfloor_iff, hX_high ha3, hX_high (ha3.trans hab)]

theorem readings_agree_single (a x : ℝ) : PerModel a a x ↔ Floor (yC a a) (hX a) x := by
  unfold PerModel
  rw [yfloor_iff]

theorem instance_fifth :
    hX (1 / 5) = 2 / 3 ∧ e (1 / 5) = 10 / 3 ∧ Floor (yC (1 / 5) (3 / 5)) (2 / 3) (10 / 3) ∧
      ∀ x, ¬ PerModel (1 / 5) (3 / 5) x := by
  have h1 : hX (1 / 5) = 2 / 3 := by
    rw [hX_low (by norm_num) (by norm_num)]; unfold e; norm_num
  have h2 : e (1 / 5) = 10 / 3 := by unfold e; norm_num
  refine ⟨h1, h2, ?_, perModel_empty (by norm_num) (by norm_num) (by norm_num)⟩
  have := (y_sustainable (a := 1 / 5) (b := 3 / 5) (by norm_num) (by norm_num)).2
  rwa [h1, h2] at this

end Lex.FloorModels
