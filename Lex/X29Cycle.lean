import Lex.Space
import Lex.Admission

namespace Lex.X29Cycle

open Finset Filter Lex.Contract
open Worlds.Space4 (B4 sw spaceC spaceC_value)

noncomputable def wX (ρ x : ℝ) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 4 - x else if b = 3 then ρ * x else 1

noncomputable abbrev xC (ρ : ℝ) : Contract sw := spaceC ℝ (Set.Icc 0 4) (wX ρ) fun _ _ => 2

theorem record_band (l : Bool) (s : Fin 4) (b : B4) :
    Space.Models.wTr l s b = wX (1 / 2) (if l then 2 else 0) s b := by
  fin_cases b <;> cases l <;> norm_num [Space.Models.wTr, wX]

theorem record_overshoot (s : Fin 4) (b : B4) : Space.Models.wOver true s b = wX (1 / 2) 4 s b := by
  fin_cases b <;> norm_num [Space.Models.wOver, wX]

noncomputable def vX (x ρ : ℝ) (φ : ℝ → ℝ) : ℝ := φ (4 - x) + 2 * φ 1 + φ (ρ * x)

theorem value_eq {ρ : ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (x : ℝ) : (xC ρ).value T φ x = 4 * vX x ρ φ := by
  rw [spaceC_value hT]
  simp [Fin.sum_univ_four, wX, vX]
  ring

theorem welfare_eq {ρ x : ℝ} (s : Fin 4) (b : B4) : (xC ρ).welfare x s b = wX ρ x s b := rfl

noncomputable def e (ρ : ℝ) : ℝ := 4 / (1 + ρ)

theorem e_pos {ρ : ℝ} (h0 : 0 < ρ) : 0 < e ρ := by unfold e; positivity

theorem e_mul {ρ : ℝ} (h0 : 0 < ρ) : ρ * e ρ = 4 - e ρ := by
  unfold e; field_simp; ring

theorem e_lt_four {ρ : ℝ} (h0 : 0 < ρ) : e ρ < 4 := by
  unfold e; rw [div_lt_iff₀ (by linarith)]; linarith

theorem le_e_iff {ρ x : ℝ} (h0 : 0 < ρ) : x ≤ e ρ ↔ ρ * x ≤ 4 - x := by
  unfold e; rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

theorem justified_iff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (x : ℝ) :
    (xC ρ).Justified x ↔ 0 ≤ x ∧ x ≤ e ρ := by
  have hem := e_mul h0
  have hep := e_pos h0
  constructor
  · rintro ⟨hx, hJ⟩
    refine ⟨hx.1, ?_⟩
    by_contra hgt
    push Not at hgt
    have : Nonempty (xC ρ).State := ⟨(0 : Fin 4)⟩
    refine hJ (e ρ) ⟨hep.le, (e_lt_four h0).le⟩ ?_
    refine Space.overshoot_superior (C := xC ρ) (l := x) (l' := e ρ) (gv := 0) (rc := 3) (d := x - e ρ)
      (g := ρ * (x - e ρ)) (by decide) rfl (by nlinarith) (by nlinarith) (fun s => ?_) (fun s => ?_)
      (fun s => ?_) (fun s b h0' h3 => ?_)
    · simp only [wX]; norm_num
    · simp only [wX]; norm_num; ring
    · simp only [wX]; norm_num; nlinarith
    · simp [wX, h0', h3]
  · rintro ⟨h0x, hxe⟩
    have hc : ρ * x ≤ 4 - x := (le_e_iff h0).1 hxe
    refine ⟨⟨h0x, hxe.trans (e_lt_four h0).le⟩, fun y hy => ?_⟩
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · refine not_superior_of_lt (chooser_min (ρ * x)) (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [value_eq hT, value_eq hT]
      simp only [vX]
      rw [min_eq_right (by linarith : ρ * x ≤ 4 - y), min_eq_right hc,
        min_eq_left (by nlinarith : ρ * y ≤ ρ * x), min_self]
      nlinarith [mul_lt_mul_of_pos_left hlt h0]
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [value_eq hT, value_eq hT]
      simp only [vX, id]
      nlinarith

theorem floor_iff {ρ : ℝ} (t x : ℝ) : Floor (xC ρ) t x ↔ t ≤ 4 - x ∧ t ≤ 1 ∧ t ≤ ρ * x := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [welfare_eq, wX] using h 0 0
    · simpa [welfare_eq, wX] using h 0 1
    · simpa [welfare_eq, wX] using h 0 3
  · rintro ⟨ha, hb, hc⟩ s b
    rw [welfare_eq]
    fin_cases b <;> simp [wX] <;> assumption

noncomputable def hX (ρ : ℝ) : ℝ := min 1 (ρ * e ρ)

theorem hX_pos {ρ : ℝ} (h0 : 0 < ρ) : 0 < hX ρ := by
  unfold hX; have := e_pos h0; exact lt_min one_pos (by positivity)

theorem floor_greatest {ρ : ℝ} (h0 : 0 < ρ) :
    Floor (xC ρ) (hX ρ) (e ρ) ∧ ∀ x, ∀ t, Floor (xC ρ) t x → t ≤ hX ρ := by
  have hem := e_mul h0
  refine ⟨(floor_iff _ _).2 ⟨?_, min_le_left _ _, min_le_right _ _⟩, fun x t ht => ?_⟩
  · rw [← hem]; exact min_le_right _ _
  · obtain ⟨ha, hb, hc⟩ := (floor_iff t x).1 ht
    refine le_min hb ?_
    have hm : (1 + ρ) * t ≤ 4 * ρ := by nlinarith
    have : ρ * e ρ = 4 * ρ / (1 + ρ) := by unfold e; field_simp
    rw [this, le_div_iff₀ (by linarith)]
    linarith

theorem undom_append_tied {α : Type*} {Ps : List (α → Prop)} {Fl : α → Prop} {S : Set α}
    (hc : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, P a → P b) (hne : ∃ b ∈ S, Fl b) :
    MinCascade.undom (Ps ++ [Fl]) S = {a | a ∈ S ∧ Fl a} := by
  ext a
  constructor
  · rintro ⟨haS, hnd⟩
    refine ⟨haS, ?_⟩
    by_contra hfa
    obtain ⟨b, hb, hfb⟩ := hne
    refine hnd b hb ⟨fun P hP hPa => ?_, Fl, by simp, hfb, hfa⟩
    rcases List.mem_append.1 hP with hP | hP
    · exact hc P hP a haS b hb hPa
    · rw [List.mem_singleton] at hP; subst hP; exact hfb
  · rintro ⟨haS, hfa⟩
    refine ⟨haS, fun b hb ⟨_, P, hP, hPb, hPa⟩ => ?_⟩
    rcases List.mem_append.1 hP with hP | hP
    · exact hPa (hc P hP b hb a haS hPb)
    · rw [List.mem_singleton] at hP; subst hP; exact hPa hfa

def Jset (ρ : ℝ) : Set ℝ := {x | (xC ρ).Justified x}

def OtherTestsTie (ρ : ℝ) (A : ((xC ρ).State → sw.Being → ℝ) → (xC ρ).State → sw.Being → ℝ)
    (compt : (xC ρ).State → sw.Being → Prop) (lift : (xC ρ).Law → sw.Being → sw.Liberty → (xC ρ).Law) : Prop :=
  ∀ P ∈ [SufferingTest (xC ρ) A (Jset ρ), WeighedFreedomStrict (xC ρ) compt lift, RightsTest (xC ρ)],
    ∀ a ∈ Jset ρ, ∀ b ∈ Jset ρ, P a → P b

theorem permitted_iff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {A compt lift} (htie : OtherTestsTie ρ A compt lift)
    (x : ℝ) : x ∈ (xC ρ).OrderOfDecision A (Jset ρ) compt lift (hX ρ) ↔ hX ρ / ρ ≤ x ∧ x ≤ e ρ := by
  have hem := e_mul h0
  have hhp := hX_pos h0
  have hne : ∃ b ∈ Jset ρ, Floor (xC ρ) (hX ρ) b :=
    ⟨e ρ, (justified_iff h0 h1 _).2 ⟨(e_pos h0).le, le_rfl⟩, (floor_greatest h0).1⟩
  have hOD : (xC ρ).OrderOfDecision A (Jset ρ) compt lift (hX ρ) =
      MinCascade.undom ([SufferingTest (xC ρ) A (Jset ρ), WeighedFreedomStrict (xC ρ) compt lift,
        RightsTest (xC ρ)] ++ [Floor (xC ρ) (hX ρ)]) (Jset ρ) := rfl
  rw [hOD, undom_append_tied htie hne]
  show (xC ρ).Justified x ∧ Floor (xC ρ) (hX ρ) x ↔ _
  rw [justified_iff h0 h1, floor_iff, div_le_iff₀ h0]
  constructor
  · rintro ⟨⟨-, hxe⟩, -, -, hc⟩; exact ⟨by linarith, hxe⟩
  · rintro ⟨hc, hxe⟩
    have hle : hX ρ ≤ ρ * e ρ := min_le_right _ _
    refine ⟨⟨by nlinarith, hxe⟩, by linarith, min_le_left _ _, by linarith⟩

theorem hX_high {ρ : ℝ} (h : 1 / 3 ≤ ρ) : hX ρ = 1 := by
  have h0 : 0 < ρ := by linarith
  refine min_eq_left ?_
  have : ρ * e ρ = 4 * ρ / (1 + ρ) := by unfold e; field_simp
  rw [this, le_div_iff₀ (by linarith)]; linarith

theorem hX_low {ρ : ℝ} (h0 : 0 < ρ) (h : ρ < 1 / 3) : hX ρ = ρ * e ρ := by
  refine min_eq_right ?_
  have : ρ * e ρ = 4 * ρ / (1 + ρ) := by unfold e; field_simp
  rw [this, div_le_iff₀ (by linarith)]; linarith

theorem permitted_high {ρ : ℝ} (h : 1 / 3 ≤ ρ) (h1 : ρ < 1) {A compt lift} (htie : OtherTestsTie ρ A compt lift)
    (x : ℝ) : x ∈ (xC ρ).OrderOfDecision A (Jset ρ) compt lift (hX ρ) ↔ 1 / ρ ≤ x ∧ x ≤ 4 / (1 + ρ) := by
  rw [permitted_iff (by linarith) h1 htie, hX_high h]; rfl

theorem permitted_low {ρ : ℝ} (h0 : 0 < ρ) (h : ρ < 1 / 3) {A compt lift} (htie : OtherTestsTie ρ A compt lift)
    (x : ℝ) : x ∈ (xC ρ).OrderOfDecision A (Jset ρ) compt lift (hX ρ) ↔ x = 4 / (1 + ρ) := by
  rw [permitted_iff h0 (by linarith) htie, hX_low h0 h, mul_div_cancel_left₀ _ h0.ne']
  constructor
  · rintro ⟨a, b⟩; exact le_antisymm b a
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

theorem record_instance {A compt lift} (htie : OtherTestsTie (1 / 2) A compt lift) (x : ℝ) :
    hX (1 / 2) = 1 ∧ (x ∈ (xC (1 / 2)).OrderOfDecision A (Jset (1 / 2)) compt lift (hX (1 / 2)) ↔
      2 ≤ x ∧ x ≤ 8 / 3) := by
  refine ⟨hX_high (by norm_num), ?_⟩
  rw [permitted_high (by norm_num) (by norm_num) htie]
  norm_num

def JJ (a b x : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 4 ∧ ∀ y ∈ Set.Icc (0 : ℝ) 4, ¬ Admission.Beats (Set.Icc a b) (vX y) (vX x)

theorem joint_justified_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (x : ℝ) :
    JJ a b x ↔ 0 ≤ x ∧ x ≤ e a := by
  have hem := e_mul ha
  have hep := e_pos ha
  have haA : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  constructor
  · rintro ⟨hx, hJ⟩
    refine ⟨hx.1, ?_⟩
    by_contra hgt
    push Not at hgt
    refine hJ (e a) ⟨hep.le, (e_lt_four ha).le⟩ ⟨fun θ hθ φ hφ => ?_, a, haA, id, chooser_id, ?_⟩
    · have hθ0 : 0 ≤ θ := by linarith [hθ.1]
      have hθ1 : θ < 1 := by linarith [hθ.2]
      have hyz : 4 - e a - (x - e a) ≤ θ * e a := by nlinarith [hθ.1]
      have key := Contract.lossy_transfer_le hφ (y := θ * e a) (z := 4 - e a) (d := x - e a)
        (g := θ * (x - e a)) (by nlinarith) (by nlinarith) hyz
      have e1 : 4 - e a - (x - e a) = 4 - x := by ring
      have e2 : θ * e a + θ * (x - e a) = θ * x := by ring
      rw [e1, e2] at key
      simp only [vX]
      linarith
    · simp only [vX, id]
      nlinarith
  · rintro ⟨h0x, hxe⟩
    have hc : a * x ≤ 4 - x := (le_e_iff ha).1 hxe
    refine ⟨⟨h0x, hxe.trans (e_lt_four ha).le⟩, fun y hy ⟨hw, hs⟩ => ?_⟩
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have := hw a haA _ (chooser_min (a * x))
      simp only [vX] at this
      rw [min_eq_right (by linarith : a * x ≤ 4 - y), min_eq_right hc,
        min_eq_left (by nlinarith : a * y ≤ a * x), min_self] at this
      nlinarith [mul_lt_mul_of_pos_left hlt ha]
    · obtain ⟨θ, -, φ, -, h⟩ := hs; exact lt_irrefl _ h
    · have := hw a haA id chooser_id
      simp only [vX, id] at this
      nlinarith

def FloorJ (a b t x : ℝ) : Prop := ∀ θ ∈ Set.Icc a b, Floor (xC θ) t x

theorem jointFloor_greatest {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    FloorJ a b (hX a) (e a) ∧ ∀ x, ∀ t, FloorJ a b t x → t ≤ hX a := by
  have hem := e_mul ha
  have hep := e_pos ha
  refine ⟨fun θ hθ => (floor_iff _ _).2 ⟨?_, min_le_left _ _, ?_⟩, fun x t ht =>
    (floor_greatest ha).2 x t (ht a ⟨le_rfl, hab⟩)⟩
  · rw [← hem]; exact min_le_right _ _
  · exact (min_le_right _ _).trans (by nlinarith [hθ.1])

theorem floorJ_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    FloorJ a b (hX a) x ↔ Floor (xC a) (hX a) x := by
  refine ⟨fun h => h a ⟨le_rfl, hab⟩, fun h θ hθ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (floor_iff _ _).1 h
  have hx : 0 ≤ x := by
    have := hX_pos ha
    by_contra hneg; push Not at hneg; nlinarith
  exact (floor_iff _ _).2 ⟨h1, h2, h3.trans (by nlinarith [hθ.1])⟩

theorem joint_permitted_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) {Ps : List (ℝ → Prop)}
    (htie : ∀ P ∈ Ps, ∀ u ∈ {x | JJ a b x}, ∀ v ∈ {x | JJ a b x}, P u → P v) (x : ℝ) :
    x ∈ MinCascade.undom (Ps ++ [FloorJ a b (hX a)]) {x | JJ a b x} ↔ hX a / a ≤ x ∧ x ≤ e a := by
  have hne : ∃ y ∈ {x | JJ a b x}, FloorJ a b (hX a) y :=
    ⟨e a, (joint_justified_iff ha hab hb _).2 ⟨(e_pos ha).le, le_rfl⟩, (jointFloor_greatest ha hab).1⟩
  rw [undom_append_tied htie hne]
  show JJ a b x ∧ FloorJ a b (hX a) x ↔ _
  rw [joint_justified_iff ha hab hb, floorJ_iff ha hab, floor_iff, div_le_iff₀ ha]
  have hem := e_mul ha
  have hhp := hX_pos ha
  constructor
  · rintro ⟨⟨-, hxe⟩, -, -, hc⟩; exact ⟨by linarith, hxe⟩
  · rintro ⟨hc, hxe⟩
    have hle : hX a ≤ a * e a := min_le_right _ _
    exact ⟨⟨by nlinarith, hxe⟩, by linarith, min_le_left _ _, by linarith⟩

theorem joint_instance {Ps : List (ℝ → Prop)}
    (htie : ∀ P ∈ Ps, ∀ u ∈ {x | JJ (2 / 5) (4 / 5) x}, ∀ v ∈ {x | JJ (2 / 5) (4 / 5) x}, P u → P v) (x : ℝ) :
    x ∈ MinCascade.undom (Ps ++ [FloorJ (2 / 5) (4 / 5) (hX (2 / 5))]) {x | JJ (2 / 5) (4 / 5) x} ↔
      5 / 2 ≤ x ∧ x ≤ 20 / 7 := by
  rw [joint_permitted_iff (by norm_num) (by norm_num) (by norm_num) htie, hX_high (by norm_num)]
  unfold e; norm_num

theorem across_empty {A₁ c₁ l₁ A₂ c₂ l₂} (h₁ : OtherTestsTie (2 / 5) A₁ c₁ l₁)
    (h₂ : OtherTestsTie (4 / 5) A₂ c₂ l₂) (x : ℝ) :
    ¬ (x ∈ (xC (2 / 5)).OrderOfDecision A₁ (Jset (2 / 5)) c₁ l₁ (hX (2 / 5)) ∧
      x ∈ (xC (4 / 5)).OrderOfDecision A₂ (Jset (4 / 5)) c₂ l₂ (hX (4 / 5))) := by
  rw [permitted_high (by norm_num) (by norm_num) h₁, permitted_high (by norm_num) (by norm_num) h₂]
  rintro ⟨⟨h1, -⟩, -, h2⟩
  norm_num at h1 h2
  linarith

def Pset (ρ : ℝ) : Set ℝ := {x | hX ρ / ρ ≤ x ∧ x ≤ e ρ}

theorem mem_Pset_high {ρ x : ℝ} (h : 1 / 3 ≤ ρ) : x ∈ Pset ρ ↔ 1 / ρ ≤ x ∧ x ≤ 4 / (1 + ρ) := by
  show hX ρ / ρ ≤ x ∧ x ≤ e ρ ↔ _
  rw [hX_high h]; rfl

theorem reach_iff {r s : ℝ} (hr : 1 / 3 ≤ r) (hrs : r ≤ s) :
    (∃ x, x ∈ Pset r ∧ x ∈ Pset s) ↔ s ≤ 4 * r - 1 := by
  have hr0 : 0 < r := by linarith
  simp only [mem_Pset_high hr, mem_Pset_high (hr.trans hrs)]
  constructor
  · rintro ⟨x, ⟨h1, -⟩, -, h4⟩
    have := h1.trans h4
    rw [div_le_div_iff₀ hr0 (by linarith)] at this
    linarith
  · intro h
    refine ⟨1 / r, ⟨le_rfl, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [div_le_div_iff₀ hr0 (by linarith)]; linarith
    · exact one_div_le_one_div_of_le hr0 hrs
    · rw [div_le_div_iff₀ hr0 (by linarith)]; linarith

theorem mem_Pset_u {ρ x : ℝ} (h : 1 / 3 ≤ ρ) (hx : x ∈ Pset ρ) :
    1 / x - 1 / 3 ≤ ρ - 1 / 3 ∧ ρ - 1 / 3 ≤ 4 * (1 / x - 1 / 3) := by
  have hr0 : 0 < ρ := by linarith
  obtain ⟨h1, h2⟩ := (mem_Pset_high h).1 hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  refine ⟨by linarith [(one_div_le hr0 hx0).1 h1], ?_⟩
  rw [le_div_iff₀ (by linarith)] at h2
  have : ρ ≤ 4 / x - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hx0]; linarith
  have e4 : 4 / x = 4 * (1 / x) := by ring
  linarith

theorem cover_bound : ∀ (n : ℕ) (c : Fin n → ℝ) (p q : ℝ), 0 < p → p ≤ q →
    (∀ u ∈ Set.Icc p q, ∃ i, c i ≤ u ∧ u ≤ 4 * c i) → q ≤ 4 ^ n * p
  | 0, c, p, q, _, hpq, hcov => by
    obtain ⟨i, -⟩ := hcov q ⟨hpq, le_rfl⟩
    exact i.elim0
  | n + 1, c, p, q, hp, hpq, hcov => by
    obtain ⟨i, hi1, hi2⟩ := hcov q ⟨hpq, le_rfl⟩
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    by_cases hcp : c i ≤ p
    · rw [pow_succ]; nlinarith
    · push Not at hcp
      set U : Set ℝ := ⋃ k : Fin n, Set.Icc (c (i.succAbove k)) (4 * c (i.succAbove k))
      have hU : IsClosed U := isClosed_iUnion_of_finite fun k => isClosed_Icc
      have hsub : Set.Ico p (c i) ⊆ U := by
        intro u hu
        obtain ⟨j, hj1, hj2⟩ := hcov u ⟨hu.1, by linarith [hu.2]⟩
        have hji : j ≠ i := by rintro rfl; linarith [hu.2]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        exact Set.mem_iUnion.2 ⟨k, hj1, hj2⟩
      have hcl : Set.Icc p (c i) ⊆ U := by
        rw [← closure_Ico hcp.ne]; exact hU.closure_subset_iff.2 hsub
      have ih := cover_bound n (fun k => c (i.succAbove k)) p (c i) hp hcp.le fun u hu => by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcl hu)
        exact ⟨k, hk.1, hk.2⟩
      rw [pow_succ]; nlinarith

theorem schedule_bound {a b : ℝ} (ha : 1 / 3 < a) (hab : a ≤ b) {n : ℕ} (xs : Fin n → ℝ)
    (hcov : ∀ ρ ∈ Set.Icc a b, ∃ i, xs i ∈ Pset ρ) : 3 * b - 1 ≤ 4 ^ n * (3 * a - 1) := by
  have := cover_bound n (fun i => 1 / xs i - 1 / 3) (a - 1 / 3) (b - 1 / 3) (by linarith) (by linarith)
    fun u hu => by
      obtain ⟨i, hi⟩ := hcov (u + 1 / 3) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have := mem_Pset_u (by linarith [hu.1]) hi
      exact ⟨i, by linarith [this.1], by linarith [this.2]⟩
  nlinarith

theorem schedule_half : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) (4 / 5), (2 : ℝ) ∈ Pset ρ := by
  intro ρ hρ
  rw [mem_Pset_high (by linarith [hρ.1])]
  have h0 : 0 < ρ := by linarith [hρ.1]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ h0]; linarith [hρ.1]
  · rw [le_div_iff₀ (by linarith)]; linarith [hρ.2]

theorem schedule_two :
    (¬ ∃ xs : Fin 1 → ℝ, ∀ ρ ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), ∃ i, xs i ∈ Pset ρ) ∧
      ∀ ρ ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), ∃ i : Fin 2, ![5 / 2, 5 / 3] i ∈ Pset ρ := by
  refine ⟨fun ⟨xs, h⟩ => ?_, fun ρ hρ => ?_⟩
  · have := schedule_bound (by norm_num) (by norm_num) xs h; norm_num at this
  · have h0 : 0 < ρ := by linarith [hρ.1]
    rcases le_total ρ (3 / 5) with h | h
    · refine ⟨0, ?_⟩
      simp only [Matrix.cons_val_zero]
      rw [mem_Pset_high (by linarith [hρ.1])]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ h0]; linarith [hρ.1]
      · rw [le_div_iff₀ (by linarith)]; linarith
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mem_Pset_high (by linarith [hρ.1])]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ h0]; linarith
      · rw [le_div_iff₀ (by linarith)]; linarith [hρ.2]

theorem schedule_four :
    (¬ ∃ xs : Fin 3 → ℝ, ∀ ρ ∈ Set.Icc (17 / 50 : ℝ) (4 / 5), ∃ i, xs i ∈ Pset ρ) ∧
      ∀ ρ ∈ Set.Icc (17 / 50 : ℝ) (4 / 5), ∃ i : Fin 4, ![50 / 17, 25 / 9, 25 / 11, 25 / 19] i ∈ Pset ρ := by
  refine ⟨fun ⟨xs, h⟩ => ?_, fun ρ hρ => ?_⟩
  · have := schedule_bound (by norm_num) (by norm_num) xs h; norm_num at this
  · have h0 : 0 < ρ := by linarith [hρ.1]
    have hP : ∀ x : ℝ, 1 ≤ x * ρ → x * (1 + ρ) ≤ 4 → x ∈ Pset ρ := fun x h1 h2 => by
      rw [mem_Pset_high (by linarith [hρ.1])]
      exact ⟨by rw [div_le_iff₀ h0]; linarith, by rw [le_div_iff₀ (by linarith)]; linarith⟩
    rcases le_total ρ (9 / 25) with h1 | h1
    · exact ⟨0, hP _ (by norm_num; linarith [hρ.1]) (by norm_num; linarith)⟩
    rcases le_total ρ (11 / 25) with h2 | h2
    · exact ⟨1, hP _ (by norm_num; linarith) (by norm_num; linarith)⟩
    rcases le_total ρ (19 / 25) with h3 | h3
    · exact ⟨2, hP _ (by norm_num; linarith) (by norm_num; linarith)⟩
    · exact ⟨3, hP _ (by norm_num; linarith) (by norm_num; linarith [hρ.2])⟩

theorem no_finite_schedule_third (n : ℕ) (xs : Fin n → ℝ) :
    ¬ ∀ ρ ∈ Set.Icc (1 / 3 : ℝ) (3 / 5), ∃ i, xs i ∈ Pset ρ := by
  intro h
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  set δ : ℝ := 1 / (5 * 4 ^ n)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 5 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 4)]
  have := schedule_bound (a := (1 + δ) / 3) (b := 3 / 5) (by linarith) (by linarith) xs
    fun ρ hρ => h ρ ⟨by linarith [hρ.1], hρ.2⟩
  have hd : 4 ^ n * δ = 1 / 5 := by simp only [δ]; field_simp
  nlinarith

theorem countable_schedule_third :
    ∃ s : ℕ → ℝ, ∀ ρ ∈ Set.Icc (1 / 3 : ℝ) (3 / 5), ∃ k, s k ∈ Pset ρ := by
  set ub : ℝ := 4 / 15
  let s : ℕ → ℝ := fun k => Nat.casesOn k 3 fun k => 1 / (1 / 3 + ub / 4 ^ (k + 1))
  refine ⟨s, fun ρ hρ => ?_⟩
  have h0 : 0 < ρ := by linarith [hρ.1]
  rcases eq_or_lt_of_le hρ.1 with h | h
  · refine ⟨0, ?_⟩
    subst h
    rw [mem_Pset_high le_rfl]
    show 1 / (1 / 3) ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ 4 / (1 + 1 / 3)
    norm_num
  · set u := ρ - 1 / 3
    have hu : 0 < u := by simp only [u]; linarith
    have hex : ∃ k : ℕ, ub / 4 ^ (k + 1) ≤ u := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ub / u) (by norm_num : (1 : ℝ) < 4)
      refine ⟨k, ?_⟩
      have : ub / u < 4 ^ (k + 1) := hk.trans (pow_lt_pow_right₀ (by norm_num) (by omega))
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hu] at this
      linarith
    classical
    let k := Nat.find hex
    have hk1 : ub / 4 ^ (k + 1) ≤ u := Nat.find_spec hex
    have hk2 : u ≤ ub / 4 ^ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · rw [hk0]; simp only [u, ub, pow_zero, div_one]; linarith [hρ.2]
      · have := Nat.find_min hex (show k - 1 < k by omega)
        push Not at this
        rw [show k - 1 + 1 = k by omega] at this
        exact this.le
    refine ⟨k + 1, ?_⟩
    rw [mem_Pset_high hρ.1]
    set c := ub / 4 ^ (k + 1)
    have hc0 : 0 < c := by positivity
    have hc4 : ub / 4 ^ k = 4 * c := by simp only [c]; rw [pow_succ]; field_simp
    show 1 / ρ ≤ 1 / (1 / 3 + c) ∧ 1 / (1 / 3 + c) ≤ 4 / (1 + ρ)
    refine ⟨one_div_le_one_div_of_le (by positivity) (by simp only [u] at hk1; linarith), ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    simp only [u] at hk2
    linarith

theorem no_countable_schedule_low (sel : ℝ → ℝ) (hsel : ∀ ρ ∈ Set.Icc (1 / 5 : ℝ) (3 / 5), sel ρ ∈ Pset ρ) :
    ¬ (sel '' Set.Icc (1 / 5 : ℝ) (3 / 5)).Countable := by
  intro hc
  have hinj : Set.InjOn sel (Set.Ico (1 / 5 : ℝ) (1 / 3)) := by
    have hval : ∀ ρ ∈ Set.Ico (1 / 5 : ℝ) (1 / 3), sel ρ = 4 / (1 + ρ) := by
      intro ρ hρ
      have h0 : 0 < ρ := by linarith [hρ.1]
      obtain ⟨h1, h2⟩ := hsel ρ ⟨hρ.1, by linarith [hρ.2]⟩
      rw [hX_low h0 hρ.2, mul_div_cancel_left₀ _ h0.ne'] at h1
      exact le_antisymm h2 h1
    intro r hr t ht hrt
    rw [hval r hr, hval t ht, div_eq_div_iff (by linarith [hr.1]) (by linarith [ht.1])] at hrt
    linarith
  have hsub : sel '' Set.Ico (1 / 5 : ℝ) (1 / 3) ⊆ sel '' Set.Icc (1 / 5 : ℝ) (3 / 5) :=
    Set.image_mono fun ρ hρ => ⟨hρ.1, by linarith [hρ.2]⟩
  have := Set.countable_of_injective_of_countable_image hinj (hc.mono hsub)
  rw [Cardinal.Real.Ico_countable_iff] at this
  norm_num at this

section Contingent

variable {Θ α : Type*}

def cv (u : α → Θ → (ℝ → ℝ) → ℝ) (f : Θ → α) : Θ → (ℝ → ℝ) → ℝ := fun θ φ => u (f θ) θ φ

theorem contingent_unbeaten_iff [DecidableEq Θ] (A : Set Θ) (u : α → Θ → (ℝ → ℝ) → ℝ) (F : Set α) (f : Θ → α)
    (hf : ∀ θ, f θ ∈ F) :
    (∀ g : Θ → α, (∀ θ, g θ ∈ F) → ¬ Admission.Beats A (cv u g) (cv u f)) ↔
      ∀ θ ∈ A, ∀ y ∈ F, ¬ Admission.Beats {θ} (fun θ' φ => u y θ' φ) (fun θ' φ => u (f θ) θ' φ) := by
  constructor
  · intro h θ hθ y hy hb
    refine h (fun θ' => if θ' = θ then y else f θ') ?_ ⟨fun θ' hθ' φ hφ => ?_, ?_⟩
    · intro θ'; split_ifs
      · exact hy
      · exact hf θ'
    · by_cases he : θ' = θ
      · subst he; simpa [cv] using hb.1 θ' rfl φ hφ
      · simp [cv, he]
    · obtain ⟨θ', hθ', φ, hφ, hs⟩ := hb.2
      rw [Set.mem_singleton_iff] at hθ'
      subst hθ'
      exact ⟨θ', hθ, φ, hφ, by simpa [cv] using hs⟩
  · rintro h g hg ⟨hw, θ, hθ, φ, hφ, hs⟩
    refine h θ hθ (g θ) (hg θ) ⟨fun θ' hθ' φ' hφ' => ?_, θ, rfl, φ, hφ, hs⟩
    rw [Set.mem_singleton_iff] at hθ'
    subst hθ'
    exact hw θ' hθ φ' hφ'

end Contingent

end Lex.X29Cycle
