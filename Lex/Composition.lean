import Lex.Suffering
import Lex.GeneralTheorems
import Lex.CoreOD

section Articles

open Finset Filter

namespace Lex.Composition

open Contract

structure Split {W : World} (C : Contract W) where
  LA : Type
  LB : Type
  pair : LA → LB → C.Law
  fA : Set LA
  fB : Set LB
  base : C.State → W.Being → ℝ
  uA : LA → C.State → W.Being → ℝ
  uB : LB → C.State → W.Being → ℝ

  sep : ∀ a b s x, C.welfare (pair a b) s x = base s x + uA a s x + uB b s x

  feasible_pair : ∀ a b, pair a b ∈ C.feasible ↔ a ∈ fA ∧ b ∈ fB

  feasible_cover : ∀ l ∈ C.feasible, ∃ a b, l = pair a b

variable {W : World} {C : Contract W} (D : Split C)

namespace Split

noncomputable def vA (T : ℕ) (a : D.LA) : ℝ := valueP C T id (D.uA a)

noncomputable def vB (T : ℕ) (b : D.LB) : ℝ := valueP C T id (D.uB b)

def JustifiedAtA (b : D.LB) (a : D.LA) : Prop :=
  a ∈ D.fA ∧ ∀ a' ∈ D.fA, ¬ C.Superior (D.pair a' b) (D.pair a b)

def JustifiedAtB (a : D.LA) (b : D.LB) : Prop :=
  b ∈ D.fB ∧ ∀ b' ∈ D.fB, ¬ C.Superior (D.pair a b') (D.pair a b)

end Split

theorem valueP_id_add (T : ℕ) (f g : C.State → W.Being → ℝ) :
    valueP C T id (fun s x => f s x + g s x) = valueP C T id f + valueP C T id g := by
  unfold valueP
  simp only [id, mul_add, Finset.sum_add_distrib]

theorem valueP_congr' {T : ℕ} {φ : ℝ → ℝ} {f g : C.State → W.Being → ℝ} (h : ∀ s x, f s x = g s x) :
    valueP C T φ f = valueP C T φ g := by
  unfold valueP
  simp only [h]

theorem util_value_pair (T : ℕ) (a : D.LA) (b : D.LB) :
    C.value T id (D.pair a b) = valueP C T id D.base + D.vA T a + D.vB T b := by
  have h : C.value T id (D.pair a b) =
      valueP C T id (fun s x => (fun s x => D.base s x + D.uA a s x) s x + D.uB b s x) := by
    unfold Contract.value valueP
    simp only [D.sep]
  rw [h, valueP_id_add, valueP_id_add]
  rfl

theorem util_frame_free (T : ℕ) (a a' : D.LA) (b b' : D.LB) :
    C.value T id (D.pair a b) - C.value T id (D.pair a' b) =
      C.value T id (D.pair a b') - C.value T id (D.pair a' b') := by
  rw [util_value_pair, util_value_pair, util_value_pair, util_value_pair]
  ring

theorem util_compose {a a' : D.LA} {b b' : D.LB} (hA : ∀ᶠ T in atTop, D.vA T a' ≤ D.vA T a)
    (hB : ∀ᶠ T in atTop, D.vB T b' ≤ D.vB T b) :
    ∀ᶠ T in atTop, C.value T id (D.pair a' b') ≤ C.value T id (D.pair a b) := by
  filter_upwards [hA, hB] with T h1 h2
  rw [util_value_pair, util_value_pair]
  linarith

theorem util_compose_strict {a a' : D.LA} {b b' : D.LB} (hA : ∀ᶠ T in atTop, D.vA T a' < D.vA T a)
    (hB : ∀ᶠ T in atTop, D.vB T b' ≤ D.vB T b) :
    ∀ᶠ T in atTop, C.value T id (D.pair a' b') < C.value T id (D.pair a b) := by
  filter_upwards [hA, hB] with T h1 h2
  rw [util_value_pair, util_value_pair]
  linarith

theorem prefers_compose {a a' : D.LA} {b b' : D.LB} (hA : C.Prefers (D.pair a b) (D.pair a' b))
    (hB : C.Prefers (D.pair a' b) (D.pair a' b')) : C.Prefers (D.pair a b) (D.pair a' b') :=
  prefers_trans hA hB

theorem superior_compose {a a' : D.LA} {b b' : D.LB} (hA : C.Superior (D.pair a b) (D.pair a' b))
    (hB : C.Prefers (D.pair a' b) (D.pair a' b')) : C.Superior (D.pair a b) (D.pair a' b') :=
  superior_of_superior_of_prefers hA hB

theorem superior_compose' {a a' : D.LA} {b b' : D.LB} (hA : C.Prefers (D.pair a b) (D.pair a' b))
    (hB : C.Superior (D.pair a' b) (D.pair a' b')) : C.Superior (D.pair a b) (D.pair a' b') :=
  superior_of_prefers_of_superior hA hB

theorem compose_robust {a a' : D.LA} {b b' : D.LB} (ha' : a' ∈ D.fA) (hb : b ∈ D.fB)
    (hA : ∀ b'' ∈ D.fB, C.Prefers (D.pair a b'') (D.pair a' b''))
    (hB : ∀ a'' ∈ D.fA, C.Prefers (D.pair a'' b) (D.pair a'' b')) :
    C.Prefers (D.pair a b) (D.pair a' b') :=
  prefers_compose D (hA b hb) (hB a' ha')

theorem frame_all_iff {X X' : C.State → W.Being → ℝ} :
    (∀ Z : C.State → W.Being → ℝ, PrefersP C (fun s x => Z s x + X s x) (fun s x => Z s x + X' s x)) ↔
      ∀ s x, X' s x ≤ X s x := by
  constructor
  · intro h s₀ x₀
    by_contra hlt
    push_neg at hlt
    classical
    set c := X' s₀ x₀
    let Z : C.State → W.Being → ℝ := fun s x => if s = s₀ ∧ x = x₀ then 0 else c + |X s x| + |X' s x|
    have hle : ∀ s x, min (Z s x + X s x) c ≤ min (Z s x + X' s x) c := by
      intro s x
      by_cases hsx : s = s₀ ∧ x = x₀
      · obtain ⟨rfl, rfl⟩ := hsx
        simp only [Z, and_self, if_true, zero_add]
        exact min_le_min_right c hlt.le
      · have h1 : c ≤ Z s x + X s x := by
          simp only [Z, hsx, if_false]; linarith [neg_abs_le (X s x), abs_nonneg (X' s x)]
        have h2 : c ≤ Z s x + X' s x := by
          simp only [Z, hsx, if_false]; linarith [neg_abs_le (X' s x), abs_nonneg (X s x)]
        rw [min_eq_right h1, min_eq_right h2]
    have hlt' : min (Z s₀ x₀ + X s₀ x₀) c < min (Z s₀ x₀ + X' s₀ x₀) c := by
      simp only [Z, and_self, if_true, zero_add]
      rw [min_eq_left hlt.le]
      exact lt_min hlt hlt
    have ev := General.eventually_valueP_lt (C := C) (φ := fun t => min t c)
      (w := fun s x => Z s x + X s x) (w' := fun s x => Z s x + X' s x) hle hlt'
    obtain ⟨T, h1, h2⟩ := ((h Z).and ev).exists
    exact absurd (h1 _ (chooser_min c)) (not_le.2 h2)
  · intro h Z
    exact PrefersP.of_forall fun T φ hφ => valueP_le_of_le (fun s x => by linarith [h s x]) hφ T

theorem dom_compose {a a' : D.LA} {b b' : D.LB} (hA : ∀ s x, D.uA a' s x ≤ D.uA a s x)
    (hB : ∀ s x, D.uB b' s x ≤ D.uB b s x) : C.Prefers (D.pair a b) (D.pair a' b') :=
  prefers_of_le fun s x => by rw [D.sep, D.sep]; linarith [hA s x, hB s x]

theorem dom_compose_superior {a a' : D.LA} {b b' : D.LB} (hA : ∀ s x, D.uA a' s x ≤ D.uA a s x)
    (hB : ∀ s x, D.uB b' s x ≤ D.uB b s x) (hs : ∃ s x, D.uA a' s x < D.uA a s x) :
    C.Superior (D.pair a b) (D.pair a' b') := by
  refine superior_of_paretoBetter ⟨fun s x => by rw [D.sep, D.sep]; linarith [hA s x, hB s x], ?_⟩
  obtain ⟨s, x, h⟩ := hs
  exact ⟨s, x, by rw [D.sep, D.sep]; linarith [hB s x]⟩

theorem justifiedAtA_of_justified {a : D.LA} {b : D.LB} (h : C.Justified (D.pair a b)) : D.JustifiedAtA b a :=
  ⟨((D.feasible_pair a b).1 h.1).1, fun a' ha' hs =>
    h.2 _ ((D.feasible_pair a' b).2 ⟨ha', ((D.feasible_pair a b).1 h.1).2⟩) hs⟩

theorem justifiedAtB_of_justified {a : D.LA} {b : D.LB} (h : C.Justified (D.pair a b)) : D.JustifiedAtB a b :=
  ⟨((D.feasible_pair a b).1 h.1).2, fun b' hb' hs =>
    h.2 _ ((D.feasible_pair a b').2 ⟨((D.feasible_pair a b).1 h.1).1, hb'⟩) hs⟩

def UtilOptA (a : D.LA) : Prop :=
  ∀ a' ∈ D.fA, (∀ s x, D.uA a' s x = D.uA a s x) ∨ ∀ᶠ T in atTop, D.vA T a' < D.vA T a

def UtilOptB (b : D.LB) : Prop :=
  ∀ b' ∈ D.fB, (∀ s x, D.uB b' s x = D.uB b s x) ∨ ∀ᶠ T in atTop, D.vB T b' < D.vB T b

theorem justified_pair_of_util {a : D.LA} {b : D.LB} (ha : a ∈ D.fA) (hb : b ∈ D.fB) (hA : UtilOptA D a)
    (hB : UtilOptB D b) : C.Justified (D.pair a b) := by
  refine ⟨(D.feasible_pair a b).2 ⟨ha, hb⟩, fun l' hl' hsup => ?_⟩
  obtain ⟨a', b', rfl⟩ := D.feasible_cover l' hl'
  obtain ⟨ha', hb'⟩ := (D.feasible_pair a' b').1 hl'
  have eA : (∀ s x, D.uA a' s x = D.uA a s x) → ∀ T, D.vA T a' = D.vA T a := fun h T => valueP_congr' h
  have eB : (∀ s x, D.uB b' s x = D.uB b s x) → ∀ T, D.vB T b' = D.vB T b := fun h T => valueP_congr' h
  rcases hA a' ha' with hA' | hA' <;> rcases hB b' hb' with hB' | hB'
  · exact not_superior_of_le (fun s x => by rw [D.sep, D.sep, hA' s x, hB' s x]) hsup
  · exact not_superior_of_lt chooser_id (by
      filter_upwards [hB'] with T h
      rw [util_value_pair, util_value_pair, eA hA' T]; linarith) hsup
  · exact not_superior_of_lt chooser_id (by
      filter_upwards [hA'] with T h
      rw [util_value_pair, util_value_pair, eB hB' T]; linarith) hsup
  · exact not_superior_of_lt chooser_id (by
      filter_upwards [hA', hB'] with T h1 h2
      rw [util_value_pair, util_value_pair]; linarith) hsup

def filterOrT {α : Type*} (S : Set α) (P : α → Prop) : Set α := {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

theorem filterOr_eq (S : Set C.Law) (P : C.Law → Prop) : filterOr C S P = filterOrT S P := rfl

theorem filterOrT_prod {α β : Type*} (SA : Set α) (SB : Set β) (PA : α → Prop) (PB : β → Prop)
    (hbind : (∃ a ∈ SA, PA a) ↔ (∃ b ∈ SB, PB b)) :
    filterOrT (SA ×ˢ SB) (fun p => PA p.1 ∧ PB p.2) = filterOrT SA PA ×ˢ filterOrT SB PB := by
  ext ⟨a, b⟩
  simp only [filterOrT, Set.mem_prod, Set.mem_setOf_eq, Prod.forall]
  constructor
  · rintro ⟨⟨ha, hb⟩, h | h⟩
    · exact ⟨⟨ha, Or.inl h.1⟩, ⟨hb, Or.inl h.2⟩⟩
    · by_cases hA : ∃ a ∈ SA, PA a
      · obtain ⟨a₀, ha₀, hPa⟩ := hA
        obtain ⟨b₀, hb₀, hPb⟩ := hbind.1 ⟨a₀, ha₀, hPa⟩
        exact absurd ⟨hPa, hPb⟩ (h a₀ b₀ ⟨ha₀, hb₀⟩)
      · have hB : ¬ ∃ b ∈ SB, PB b := fun hb' => hA (hbind.2 hb')
        push_neg at hA hB
        exact ⟨⟨ha, Or.inr hA⟩, ⟨hb, Or.inr hB⟩⟩
  · rintro ⟨⟨ha, hA⟩, ⟨hb, hB⟩⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact Or.inl ⟨hA, hB⟩
    · exact absurd (hbind.1 ⟨a, ha, hA⟩) (by push_neg; exact hB)
    · exact absurd (hbind.2 ⟨b, hb, hB⟩) (by push_neg; exact hA)
    · exact Or.inr fun a' b' h hP => hA a' h.1 hP.1

theorem filterOrT_prod_ne {α β : Type*} {SA : Set α} {SB : Set β} {PA : α → Prop} {PB : β → Prop}
    (hfail : ∃ a ∈ SA, ¬ PA a) (hpass : ∃ a ∈ SA, PA a) (hne : SB.Nonempty) (hB : ∀ b ∈ SB, ¬ PB b) :
    filterOrT (SA ×ˢ SB) (fun p => PA p.1 ∧ PB p.2) ≠ filterOrT SA PA ×ˢ filterOrT SB PB := by
  obtain ⟨a₀, ha₀, hn⟩ := hfail
  obtain ⟨b₀, hb₀⟩ := hne
  intro heq
  have hmem : (a₀, b₀) ∈ filterOrT (SA ×ˢ SB) (fun p => PA p.1 ∧ PB p.2) :=
    ⟨⟨ha₀, hb₀⟩, Or.inr fun p hp hP => hB p.2 hp.2 hP.2⟩
  rw [heq] at hmem
  obtain ⟨⟨-, h | h⟩, -⟩ := hmem
  · exact hn h
  · obtain ⟨a₁, ha₁, hP⟩ := hpass
    exact h a₁ ha₁ hP

def c (i : Bool) : ℝ := if i then 1 else 0

theorem c_nonneg (i : Bool) : 0 ≤ c i := by cases i <;> norm_num [c]
theorem c_le_one (i : Bool) : c i ≤ 1 := by cases i <;> norm_num [c]

open Suffering

noncomputable abbrev mk {B : Type} [Fintype B] (g σ : Bool × Bool → Fin 2 → B → ℝ) (cap : ℝ)
    (hg : ∀ l s x, 0 ≤ g l s x) (hσ : ∀ l s x, 0 ≤ σ l s x) (hcap : ∀ l s, ∑ x, g l s x ≤ cap) : Spec B where
  kind _ := .human
  Law := Bool × Bool
  goods := g
  suffering := σ
  animalChance := 1 / 2
  cap := cap
  goods_nonneg := hg
  suffering_nonneg := hσ
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget := hcap

section Mk

variable {B : Type} [Fintype B] {g σ : Bool × Bool → Fin 2 → B → ℝ} {cap : ℝ} {hg : ∀ l s x, 0 ≤ g l s x}
  {hσ : ∀ l s x, 0 ≤ σ l s x} {hcap : ∀ l s, ∑ x, g l s x ≤ cap}

theorem val_mk (φ : ℝ → ℝ) (l : Bool × Bool) :
    val (mk g σ cap hg hσ hcap) φ l = ∑ s : Fin 2, ∑ x : B, φ (g l s x - σ l s x) := by
  simp [Suffering.val]

noncomputable def splitOf (hadd : ∀ s x, (g (true, true) s x - σ (true, true) s x) + (g (false, false) s x -
    σ (false, false) s x) = (g (true, false) s x - σ (true, false) s x) + (g (false, true) s x - σ (false, true) s x)) :
    Split (contract (mk g σ cap hg hσ hcap)) where
  LA := Bool
  LB := Bool
  pair i j := (i, j)
  fA := Set.univ
  fB := Set.univ
  base s x := match x with
    | .inl _ => 0
    | .inr y => g (false, false) s y - σ (false, false) s y
  uA i s x := match x with
    | .inl _ => 0
    | .inr y => (g (i, false) s y - σ (i, false) s y) - (g (false, false) s y - σ (false, false) s y)
  uB j s x := match x with
    | .inl _ => 0
    | .inr y => (g (false, j) s y - σ (false, j) s y) - (g (false, false) s y - σ (false, false) s y)
  sep i j s x := by
    cases x with
    | inl _ => simp
    | inr y =>
      rw [welfare_inr]
      show g (i, j) s y - σ (i, j) s y = _
      cases i <;> cases j <;> simp only <;> linarith [hadd s y]
  feasible_pair _ _ := by simp
  feasible_cover l _ := ⟨l.1, l.2, rfl⟩

end Mk

namespace CE5

def w : Bool × Bool → Fin 3 → ℝ
  | (false, false) => ![4, 5, 7]
  | (true, false) => ![5, 6, 5]
  | (false, true) => ![6, 5, 5]
  | (true, true) => ![7, 6, 3]

noncomputable abbrev spec : Spec (Fin 3) :=
  mk (fun l _ x => w l x) (fun _ _ _ => 0) 16
    (fun l _ x => by rcases l with ⟨_ | _, _ | _⟩ <;> fin_cases x <;> norm_num [w])
    (fun _ _ _ => le_rfl) (fun l _ => by rcases l with ⟨_ | _, _ | _⟩ <;> norm_num [w, Fin.sum_univ_three])

noncomputable def split : Split (contract spec) :=
  splitOf (fun _ x => by fin_cases x <;> norm_num [w])

theorem v00 (φ : ℝ → ℝ) : val spec φ (false, false) = 2 * (φ 4 + φ 5 + φ 7) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring
theorem v10 (φ : ℝ → ℝ) : val spec φ (true, false) = 2 * (φ 5 + φ 6 + φ 5) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring
theorem v01 (φ : ℝ → ℝ) : val spec φ (false, true) = 2 * (φ 6 + φ 5 + φ 5) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring
theorem v11 (φ : ℝ → ℝ) : val spec φ (true, true) = 2 * (φ 7 + φ 6 + φ 3) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring

theorem a_superior : (contract spec).Superior (true, false) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 5) (chooser_min 5) ?_
  · rw [v10, v00]
    linarith [Chooser.two_point_spread hφ (a := 4) (b := 5) (c := 6) (d := 7) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [v10, v00]; norm_num

theorem b_superior : (contract spec).Superior (false, true) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 5) (chooser_min 5) ?_
  · rw [v01, v00]
    linarith [Chooser.two_point_spread hφ (a := 4) (b := 5) (c := 6) (d := 7) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [v01, v00]; norm_num

theorem separately_justified : split.JustifiedAtA false true ∧ split.JustifiedAtB false true := by
  refine ⟨⟨trivial, fun a' _ hs => ?_⟩, ⟨trivial, fun b' _ hs => ?_⟩⟩
  · cases a'
    · exact superior_asymm a_superior hs
    · exact superior_irrefl (C := contract spec) _ hs
  · cases b'
    · exact superior_asymm b_superior hs
    · exact superior_irrefl (C := contract spec) _ hs

theorem package_beaten : (contract spec).Superior (false, false) (true, true) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 4) (chooser_min 4) ?_
  · rw [v00, v11]
    linarith [Chooser.two_point_spread hφ (a := 3) (b := 4) (c := 5) (d := 6) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [v00, v11]; norm_num

theorem package_not_justified : ¬ (contract spec).Justified (true, true) :=
  not_justified_of_superior (Set.mem_univ _) package_beaten

theorem a_reversed_at_b : (contract spec).Superior (false, true) (true, true) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 5) (chooser_min 5) ?_
  · rw [v01, v11]
    linarith [Chooser.two_point_spread hφ (a := 3) (b := 5) (c := 5) (d := 7) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [v01, v11]; norm_num

end CE5

namespace CE6

def g : Bool × Bool → Fin 2 → Fin 2 → ℝ
  | (false, false), 0 => ![7, 4]
  | (false, false), _ => ![7, 5]
  | (true, false), 0 => ![9, 6]
  | (true, false), _ => ![6, 5]
  | (false, true), 0 => ![7, 4]
  | (false, true), _ => ![7, 7]
  | (true, true), 0 => ![9, 6]
  | (true, true), _ => ![6, 7]

def σ : Bool × Bool → Fin 2 → Fin 2 → ℝ
  | (false, false), _ => ![0, 0]
  | (true, false), 0 => ![2, 0]
  | (true, false), _ => ![1, 1]
  | (false, true), 0 => ![0, 1]
  | (false, true), _ => ![0, 0]
  | (true, true), 0 => ![2, 1]
  | (true, true), _ => ![1, 1]

noncomputable abbrev spec : Spec (Fin 2) :=
  mk g σ 15
    (fun l s x => by rcases l with ⟨_ | _, _ | _⟩ <;> fin_cases s <;> fin_cases x <;> norm_num [g])
    (fun l s x => by rcases l with ⟨_ | _, _ | _⟩ <;> fin_cases s <;> fin_cases x <;> norm_num [σ])
    (fun l s => by rcases l with ⟨_ | _, _ | _⟩ <;> fin_cases s <;> norm_num [g, Fin.sum_univ_two])

noncomputable def split : Split (contract spec) :=
  splitOf (fun s x => by fin_cases s <;> fin_cases x <;> norm_num [g, σ])

theorem v00 (φ : ℝ → ℝ) : val spec φ (false, false) = φ 7 + φ 4 + (φ 7 + φ 5) := by
  rw [val_mk]; norm_num [g, σ, Fin.sum_univ_two]
theorem v10 (φ : ℝ → ℝ) : val spec φ (true, false) = φ 7 + φ 6 + (φ 5 + φ 4) := by
  rw [val_mk]; norm_num [g, σ, Fin.sum_univ_two]
theorem v01 (φ : ℝ → ℝ) : val spec φ (false, true) = φ 7 + φ 3 + (φ 7 + φ 7) := by
  rw [val_mk]; norm_num [g, σ, Fin.sum_univ_two]
theorem v11 (φ : ℝ → ℝ) : val spec φ (true, true) = φ 7 + φ 5 + (φ 5 + φ 6) := by
  rw [val_mk]; norm_num [g, σ, Fin.sum_univ_two]

theorem a_rejected : (contract spec).Superior (false, false) (true, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [v00, v10]; linarith [hφ.1 (show (6 : ℝ) ≤ 7 by norm_num)]
  · rw [v00, v10]; norm_num

theorem b_not_superior : ¬ (contract spec).Superior (false, true) (false, false) :=
  not_superior_of_val spec (φ := fun x => min x 4) (chooser_min 4) (by rw [v01, v00]; norm_num)

theorem separately_justified : split.JustifiedAtA false false ∧ split.JustifiedAtB false false := by
  refine ⟨⟨trivial, fun a' _ hs => ?_⟩, ⟨trivial, fun b' _ hs => ?_⟩⟩
  · cases a'
    · exact superior_irrefl (C := contract spec) _ hs
    · exact superior_asymm a_rejected hs
  · cases b'
    · exact superior_irrefl (C := contract spec) _ hs
    · exact b_not_superior hs

theorem package_superior : (contract spec).Superior (true, true) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 5) (chooser_min 5) ?_
  · rw [v11, v00]
    linarith [Chooser.two_point_spread hφ (a := 4) (b := 5) (c := 6) (d := 7) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [v11, v00]; norm_num

theorem status_quo_not_justified : ¬ (contract spec).Justified (false, false) :=
  not_justified_of_superior (Set.mem_univ _) package_superior

theorem b_util_better : val spec id (false, false) < val spec id (false, true) := by
  rw [v00, v01]; norm_num

end CE6

namespace CE7

def w : Bool × Bool → Fin 3 → ℝ
  | (false, false) => ![4, 3, 4]
  | (true, false) => ![3, 5, 4]
  | (false, true) => ![4, 5, 3]
  | (true, true) => ![3, 7, 3]

noncomputable abbrev spec : Spec (Fin 3) :=
  mk (fun l _ x => w l x) (fun _ _ _ => 0) 13
    (fun l _ x => by rcases l with ⟨_ | _, _ | _⟩ <;> fin_cases x <;> norm_num [w])
    (fun _ _ _ => le_rfl) (fun l _ => by rcases l with ⟨_ | _, _ | _⟩ <;> norm_num [w, Fin.sum_univ_three])

noncomputable def split : Split (contract spec) :=
  splitOf (fun _ x => by fin_cases x <;> norm_num [w])

theorem v00 (φ : ℝ → ℝ) : val spec φ (false, false) = 2 * (φ 4 + φ 3 + φ 4) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring
theorem v10 (φ : ℝ → ℝ) : val spec φ (true, false) = 2 * (φ 3 + φ 5 + φ 4) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring
theorem v01 (φ : ℝ → ℝ) : val spec φ (false, true) = 2 * (φ 4 + φ 5 + φ 3) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring
theorem v11 (φ : ℝ → ℝ) : val spec φ (true, true) = 2 * (φ 3 + φ 7 + φ 3) := by
  rw [val_mk]; norm_num [w, Fin.sum_univ_two, Fin.sum_univ_three]; ring

theorem a_superior : (contract spec).Superior (true, false) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [v10, v00]; linarith [hφ.1 (show (4 : ℝ) ≤ 5 by norm_num)]
  · rw [v10, v00]; norm_num

theorem b_superior : (contract spec).Superior (false, true) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [v01, v00]; linarith [hφ.1 (show (4 : ℝ) ≤ 5 by norm_num)]
  · rw [v01, v00]; norm_num

theorem package_incomparable : ¬ (contract spec).Superior (true, true) (false, false) ∧
    ¬ (contract spec).Superior (false, false) (true, true) :=
  ⟨not_superior_of_val spec (φ := fun x => min x 4) (chooser_min 4) (by rw [v11, v00]; norm_num),
    not_superior_of_val spec chooser_id (by rw [v11, v00]; norm_num)⟩

theorem package_voted_down : w (true, true) 0 < w (false, false) 0 ∧ w (true, true) 2 < w (false, false) 2 ∧
    w (false, false) 1 < w (true, true) 1 := by
  norm_num [w]

theorem b_fails_at_a : ¬ (contract spec).Superior (true, true) (true, false) :=
  not_superior_of_val spec (φ := fun x => min x 4) (chooser_min 4) (by rw [v11, v10]; norm_num)

end CE7

namespace CE8

def w : Bool × Bool → Fin 2 → ℝ
  | (false, false) => ![6, 4]
  | (false, true) => ![5, 5]
  | (true, false) => ![4, 4]
  | (true, true) => ![3, 5]

noncomputable abbrev spec : Spec (Fin 2) :=
  mk (fun l _ x => w l x) (fun _ _ _ => 0) 10
    (fun l _ x => by rcases l with ⟨_ | _, _ | _⟩ <;> fin_cases x <;> norm_num [w])
    (fun _ _ _ => le_rfl) (fun l _ => by rcases l with ⟨_ | _, _ | _⟩ <;> norm_num [w, Fin.sum_univ_two])

noncomputable def split : Split (contract spec) :=
  splitOf (fun _ x => by fin_cases x <;> norm_num [w])

theorem vv (φ : ℝ → ℝ) (l : Bool × Bool) : val spec φ l = 2 * (φ (w l 0) + φ (w l 1)) := by
  rw [val_mk]; simp [Fin.sum_univ_two]; ring

theorem b_flips : (contract spec).Superior (false, true) (false, false) ∧
    (contract spec).Superior (true, false) (true, true) := by
  refine ⟨superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 5) (chooser_min 5) ?_,
    superior_of_val spec (fun φ hφ => ?_) (φ := fun x => min x 4) (chooser_min 4) ?_⟩
  · rw [vv, vv]; norm_num [w]
    linarith [Chooser.two_point_spread hφ (a := 4) (b := 5) (c := 5) (d := 6) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [vv, vv]; norm_num [w]
  · rw [vv, vv]; norm_num [w]
    linarith [Chooser.two_point_spread hφ (a := 3) (b := 4) (c := 4) (d := 5) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [vv, vv]; norm_num [w]

end CE8

namespace Purse

noncomputable abbrev spec : Spec (Fin 3) where
  kind _ := .human
  Law := Bool × Bool
  goods l _ x := if x = 0 then 5 - (c l.1 + c l.2) - (c l.1 + c l.2) ^ 2 / 2
    else if x = 1 then 2 + 2 * c l.1 else 2 + 2 * c l.2
  suffering _ _ _ := 0
  animalChance := 1 / 2
  cap := 10
  goods_nonneg l _ x := by
    have h1 := c_nonneg l.1; have h2 := c_nonneg l.2; have h3 := c_le_one l.1; have h4 := c_le_one l.2
    split_ifs <;> nlinarith
  suffering_nonneg _ _ _ := le_rfl
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by
    have h1 := c_nonneg l.1; have h2 := c_nonneg l.2; have h3 := c_le_one l.1; have h4 := c_le_one l.2
    simp [Fin.sum_univ_three]; nlinarith

theorem cross_term : spec.goods (true, true) 0 0 - spec.goods (true, false) 0 0 - spec.goods (false, true) 0 0 +
    spec.goods (false, false) 0 0 = -1 := by
  norm_num [c]

theorem not_sep_purse : ¬ ∃ (base : ℝ) (uA uB : Bool → ℝ),
    ∀ i j, spec.goods (i, j) 0 0 = base + uA i + uB j := by
  rintro ⟨base, uA, uB, h⟩
  have := cross_term
  rw [h, h, h, h] at this
  linarith

theorem val_eq (φ : ℝ → ℝ) (l : Bool × Bool) :
    val spec φ l = 2 * (φ (5 - (c l.1 + c l.2) - (c l.1 + c l.2) ^ 2 / 2) + φ (2 + 2 * c l.1) +
      φ (2 + 2 * c l.2)) := by
  simp [Suffering.val, Fin.sum_univ_three]
  ring

theorem a_superior : (contract spec).Superior (true, false) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [val_eq, val_eq]; norm_num [c]
    linarith [Chooser.two_point_spread hφ (a := 2) (b := 7 / 2) (c := 4) (d := 5) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [val_eq, val_eq]; norm_num [c]

theorem b_superior : (contract spec).Superior (false, true) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [val_eq, val_eq]; norm_num [c]
    linarith [Chooser.two_point_spread hφ (a := 2) (b := 7 / 2) (c := 4) (d := 5) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [val_eq, val_eq]; norm_num [c]

theorem pair_beaten : (contract spec).Superior (true, false) (true, true) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [val_eq, val_eq]; norm_num [c]
    linarith [Chooser.two_point_spread hφ (a := 1) (b := 2) (c := 7 / 2) (d := 4) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [val_eq, val_eq]; norm_num [c]

theorem bundling_failure : (contract spec).Superior (true, false) (false, false) ∧
    (contract spec).Superior (false, true) (false, false) ∧ ¬ (contract spec).Justified (true, true) :=
  ⟨a_superior, b_superior, not_justified_of_superior (Set.mem_univ _) pair_beaten⟩

end Purse

namespace PurseFlat

noncomputable abbrev spec : Spec (Fin 3) where
  kind _ := .human
  Law := Bool × Bool
  goods l _ x := if x = 0 then 5 - 3 / 2 * (c l.1 + c l.2) else if x = 1 then 2 + 2 * c l.1 else 2 + 2 * c l.2
  suffering _ _ _ := 0
  animalChance := 1 / 2
  cap := 10
  goods_nonneg l _ x := by
    have h1 := c_nonneg l.1; have h2 := c_nonneg l.2; have h3 := c_le_one l.1; have h4 := c_le_one l.2
    split_ifs <;> linarith
  suffering_nonneg _ _ _ := le_rfl
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by
    have h1 := c_nonneg l.1; have h2 := c_nonneg l.2; have h3 := c_le_one l.1; have h4 := c_le_one l.2
    simp [Fin.sum_univ_three]; linarith

noncomputable def split : Split (contract spec) where
  LA := Bool
  LB := Bool
  pair i j := (i, j)
  fA := Set.univ
  fB := Set.univ
  base _ x := match x with
    | .inl _ => 0
    | .inr y => if y = 0 then 5 else 2
  uA i _ x := match x with
    | .inl _ => 0
    | .inr y => if y = 0 then - 3 / 2 * c i else if y = 1 then 2 * c i else 0
  uB j _ x := match x with
    | .inl _ => 0
    | .inr y => if y = 0 then - 3 / 2 * c j else if y = 1 then 0 else 2 * c j
  sep i j s x := by
    cases x with
    | inl _ => simp
    | inr y => rw [welfare_inr]; simp only [spec]; split_ifs <;> ring
  feasible_pair _ _ := by simp
  feasible_cover l _ := ⟨l.1, l.2, rfl⟩

theorem val_eq (φ : ℝ → ℝ) (l : Bool × Bool) :
    val spec φ l = 2 * (φ (5 - 3 / 2 * (c l.1 + c l.2)) + φ (2 + 2 * c l.1) + φ (2 + 2 * c l.2)) := by
  simp [Suffering.val, Fin.sum_univ_three]
  ring

theorem pair_justified : (contract spec).Justified (true, true) := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  obtain ⟨i, j⟩ := l'
  cases i <;> cases j
  · exact not_superior_of_val spec chooser_id (by rw [val_eq, val_eq]; norm_num [c]) hs
  · exact not_superior_of_val spec chooser_id (by rw [val_eq, val_eq]; norm_num [c]) hs
  · exact not_superior_of_val spec chooser_id (by rw [val_eq, val_eq]; norm_num [c]) hs
  · exact superior_irrefl (C := contract spec) _ hs

theorem pair_superior : (contract spec).Superior (true, true) (false, false) := by
  refine superior_of_val spec (fun φ hφ => ?_) (φ := id) chooser_id ?_
  · rw [val_eq, val_eq]; norm_num [c]
    linarith [Chooser.two_point_spread hφ (a := 2) (b := 4) (c := 4) (d := 5) (by norm_num) (by norm_num)
      (by norm_num)]
  · rw [val_eq, val_eq]; norm_num [c]

end PurseFlat

noncomputable def gl (κ x : ℝ) : ℝ := min x (κ * x)

theorem gl_of_nonneg {κ x : ℝ} (hκ : 1 ≤ κ) (hx : 0 ≤ x) : gl κ x = x :=
  min_eq_left (by nlinarith)

theorem gl_of_nonpos {κ x : ℝ} (hκ : 1 ≤ κ) (hx : x ≤ 0) : gl κ x = κ * x :=
  min_eq_right (by nlinarith)

theorem gl_add_of_same_sign {κ x y : ℝ} (hκ : 1 ≤ κ) (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    gl κ (x + y) = gl κ x + gl κ y := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [gl_of_nonneg hκ hx, gl_of_nonneg hκ hy, gl_of_nonneg hκ (by linarith)]
  · rw [gl_of_nonpos hκ hx, gl_of_nonpos hκ hy, gl_of_nonpos hκ (by linarith)]; ring

theorem gl_add_lt_of_opposite {κ x y : ℝ} (hκ : 1 < κ) (hx : 0 < x) (hy : y < 0) :
    gl κ x + gl κ y < gl κ (x + y) := by
  rw [gl_of_nonneg hκ.le hx.le, gl_of_nonpos hκ.le hy.le]
  rcases le_total 0 (x + y) with h | h
  · rw [gl_of_nonneg hκ.le h]; nlinarith
  · rw [gl_of_nonpos hκ.le h]; nlinarith

theorem gl_example : gl 2 1 + gl 2 (-1) = -1 ∧ gl 2 (1 + -1) = 0 := by
  norm_num [gl]

end Lex.Composition

end Articles

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Classical Finset

namespace Lex

namespace Composition

structure Tests (α : Type*) where

  beats : α → α → Prop

  sup : α → α → Prop

  exc : α → α → Prop

  fl : α → Prop

namespace Tests

variable {α : Type*} [DecidableEq α] (T : Tests α)

structure Strict : Prop where
  beats_trans : ∀ a b c, T.beats a b → T.beats b c → T.beats a c
  beats_irrefl : ∀ a, ¬ T.beats a a
  sup_trans : ∀ a b c, T.sup a b → T.sup b c → T.sup a c
  sup_irrefl : ∀ a, ¬ T.sup a a

def J (N : Finset α) : Finset α := N.filter fun l => ∀ m ∈ N, ¬ T.beats m l

def SuffPass (S : Finset α) (l : α) : Prop := ∀ m ∈ S, T.sup m l → T.exc l m

def Dom2 (S : Finset α) (a b : α) : Prop :=
  (T.SuffPass S a → T.SuffPass S b) ∧ (T.fl a → T.fl b) ∧
    ((T.SuffPass S b ∧ ¬ T.SuffPass S a) ∨ (T.fl b ∧ ¬ T.fl a))

def PermOf (S : Finset α) : Finset α := S.filter fun a => ∀ b ∈ S, ¬ T.Dom2 S a b

def Perm (N : Finset α) : Finset α := T.PermOf (T.J N)

def Protected (N : Finset α) : Prop := ∀ a ∈ T.Perm N, T.fl a

variable {T}

theorem mem_J {N : Finset α} {l : α} : l ∈ T.J N ↔ l ∈ N ∧ ∀ m ∈ N, ¬ T.beats m l := by
  simp [J]

theorem mem_PermOf {S : Finset α} {a : α} : a ∈ T.PermOf S ↔ a ∈ S ∧ ∀ b ∈ S, ¬ T.Dom2 S a b := by
  simp [PermOf]

theorem J_subset (N : Finset α) : T.J N ⊆ N := filter_subset _ _

theorem J_contract {N N' : Finset α} {l : α} (h : l ∈ T.J N) (hsub : N' ⊆ N) (hl : l ∈ N') : l ∈ T.J N' :=
  mem_J.2 ⟨hl, fun m hm => (mem_J.1 h).2 m (hsub hm)⟩

theorem exists_top (r : α → α → Prop) (htr : ∀ a b c, r a b → r b c → r a c) (hir : ∀ a, ¬ r a a)
    {s : Finset α} (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, ¬ r x m := by
  let R : s → s → Prop := fun x y => r x y
  have : IsTrans s R := ⟨fun a b c h1 h2 => htr _ _ _ h1 h2⟩
  have : Std.Irrefl R := ⟨fun a => hir a⟩
  have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  obtain ⟨x, hx⟩ := hs
  obtain ⟨a, -, ha⟩ := wf.has_min Set.univ ⟨⟨x, hx⟩, trivial⟩
  exact ⟨a, a.2, fun y hy h => ha ⟨y, hy⟩ trivial h⟩

theorem exists_J_above (hs : T.Strict) {N : Finset α} {l : α} (hl : l ∈ N) (hn : l ∉ T.J N) :
    ∃ m ∈ T.J N, T.beats m l := by
  have hne : (N.filter fun m => T.beats m l).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hn (mem_J.2 ⟨hl, h⟩)
  obtain ⟨m, hm, htop⟩ := exists_top T.beats hs.beats_trans hs.beats_irrefl hne
  rw [mem_filter] at hm
  refine ⟨m, mem_J.2 ⟨hm.1, fun x hx hxm => htop x ?_ hxm⟩, hm.2⟩
  exact mem_filter.2 ⟨hx, hs.beats_trans _ _ _ hxm hm.2⟩

theorem J_nonempty (hs : T.Strict) {N : Finset α} (hN : N.Nonempty) : (T.J N).Nonempty := by
  obtain ⟨m, hm, htop⟩ := exists_top T.beats hs.beats_trans hs.beats_irrefl hN
  exact ⟨m, mem_J.2 ⟨hm, htop⟩⟩

theorem exists_suffPass (hs : T.Strict) {S : Finset α} (hS : S.Nonempty) : ∃ l ∈ S, T.SuffPass S l := by
  obtain ⟨m, hm, htop⟩ := exists_top T.sup hs.sup_trans hs.sup_irrefl hS
  exact ⟨m, hm, fun x hx h => absurd h (htop x hx)⟩

theorem protected_of_witness {N : Finset α} {w : α} (hw : w ∈ T.J N) (hsw : T.SuffPass (T.J N) w)
    (hfw : T.fl w) : T.Protected N := by
  intro a ha
  by_contra hfa
  exact (mem_PermOf.1 ha).2 w hw ⟨fun _ => hsw, fun _ => hfw, Or.inr ⟨hfw, hfa⟩⟩

theorem mem_perm_of_both {N : Finset α} {w : α} (hw : w ∈ T.J N) (hsw : T.SuffPass (T.J N) w)
    (hfw : T.fl w) : w ∈ T.Perm N :=
  mem_PermOf.2 ⟨hw, fun _ _ hd => by
    rcases hd.2.2 with h | h
    · exact h.2 hsw
    · exact h.2 hfw⟩

theorem protected_iff (hs : T.Strict) {N : Finset α} (hN : N.Nonempty) :
    T.Protected N ↔ ∃ w ∈ T.J N, T.SuffPass (T.J N) w ∧ T.fl w := by
  constructor
  · intro hP
    by_contra hno
    push Not at hno
    obtain ⟨a, ha, hsa⟩ := exists_suffPass hs (J_nonempty hs hN)
    have hfa : ¬ T.fl a := hno a ha hsa
    apply hfa
    apply hP
    refine mem_PermOf.2 ⟨ha, fun b hb hd => ?_⟩
    have hsb : T.SuffPass (T.J N) b := hd.1 hsa
    rcases hd.2.2 with h | h
    · exact h.2 hsa
    · exact hno b hb hsb h.1
  · rintro ⟨w, hw, hsw, hfw⟩
    exact protected_of_witness hw hsw hfw

theorem not_protected_of {N : Finset α} {a : α} (ha : a ∈ T.Perm N) (hfa : ¬ T.fl a) : ¬ T.Protected N :=
  fun hP => hfa (hP a ha)

theorem single_iff (hs : T.Strict) {M : Finset α} {e : α} :
    (T.Protected (insert e M) ∧ e ∈ T.Perm (insert e M)) ↔
      (e ∈ T.J (insert e M) ∧ T.SuffPass (T.J (insert e M)) e ∧ T.fl e) := by
  constructor
  · rintro ⟨hP, he⟩
    have heJ : e ∈ T.J (insert e M) := (mem_PermOf.1 he).1
    have hfe : T.fl e := hP e he
    refine ⟨heJ, ?_, hfe⟩
    obtain ⟨w, hw, hsw, hfw⟩ := (protected_iff hs ⟨e, mem_insert_self e M⟩).1 hP
    by_contra hse
    exact (mem_PermOf.1 he).2 w hw ⟨fun _ => hsw, fun _ => hfw, Or.inl ⟨hsw, hse⟩⟩
  · rintro ⟨heJ, hse, hfe⟩
    exact ⟨protected_of_witness heJ hse hfe, mem_perm_of_both heJ hse hfe⟩

theorem compose_core (hs : T.Strict) {M E : Finset α} (hE : E.Nonempty)
    (h : ∀ e ∈ E, e ∈ T.J (insert e M) ∧ T.SuffPass (T.J (insert e M)) e ∧ T.fl e) :
    ∃ w ∈ E, w ∈ T.J (M ∪ E) ∧ T.SuffPass (T.J (M ∪ E)) w ∧ T.fl w := by
  set N := M ∪ E with hN
  have hins : ∀ e ∈ E, insert e M ⊆ N := fun e he x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_union_right _ he
    · exact mem_union_left _ hx

  have hne : (E.filter fun e => e ∈ T.J N).Nonempty := by
    obtain ⟨e, he⟩ := hE
    by_cases heJ : e ∈ T.J N
    · exact ⟨e, mem_filter.2 ⟨he, heJ⟩⟩
    · obtain ⟨m, hmJ, hme⟩ := exists_J_above hs (mem_union_right _ he) heJ
      have hmN := (mem_J.1 hmJ).1
      by_cases hmE : m ∈ E
      · exact ⟨m, mem_filter.2 ⟨hmE, hmJ⟩⟩
      · have hmM : m ∈ M := by
          rcases mem_union.1 hmN with h' | h'
          · exact h'
          · exact absurd h' hmE
        exact absurd hme ((mem_J.1 (h e he).1).2 m (mem_insert_of_mem hmM))

  obtain ⟨w, hwT, htop⟩ := exists_top T.sup hs.sup_trans hs.sup_irrefl hne
  rw [mem_filter] at hwT
  obtain ⟨hwE, hwJ⟩ := hwT
  refine ⟨w, hwE, hwJ, fun m hmJ hsup => ?_, (h w hwE).2.2⟩
  by_cases hmE : m ∈ E
  · exact absurd hsup (htop m (mem_filter.2 ⟨hmE, hmJ⟩))
  · have hmM : m ∈ M := by
      rcases mem_union.1 (mem_J.1 hmJ).1 with h' | h'
      · exact h'
      · exact absurd h' hmE
    have hmJ' : m ∈ T.J (insert w M) := J_contract hmJ (hins w hwE) (mem_insert_of_mem hmM)
    exact (h w hwE).2.1 m hmJ' hsup

theorem compose (hs : T.Strict) {M E : Finset α}
    (h : ∀ e ∈ E, T.Protected (insert e M) ∧ e ∈ T.Perm (insert e M)) {S : Finset α} (hSE : S ⊆ E)
    (hS : S.Nonempty) : T.Protected (M ∪ S) := by
  obtain ⟨w, -, hwJ, hsw, hfw⟩ :=
    compose_core hs hS fun e he => (single_iff hs).1 (h e (hSE he))
  exact protected_of_witness hwJ hsw hfw

theorem rival (hs : T.Strict) {N : Finset α}
    (hex : ∀ a ∈ N, ∀ b ∈ N, T.exc a b → ¬ T.beats a b → (T.fl a ↔ T.fl b))
    (hnp : ¬ T.Protected N) {w : α} (hw : w ∈ T.J N) (hfw : T.fl w) :
    ∃ r ∈ T.J N, T.sup r w ∧ ¬ T.exc w r ∧ ¬ T.fl r := by
  have hN : N.Nonempty := ⟨w, (mem_J.1 hw).1⟩
  have hno : ∀ x ∈ T.J N, T.SuffPass (T.J N) x → ¬ T.fl x := fun x hx hsx hfx =>
    hnp ((protected_iff hs hN).2 ⟨x, hx, hsx, hfx⟩)
  have hsw : ¬ T.SuffPass (T.J N) w := fun h => hno w hw h hfw
  have hne : ((T.J N).filter fun r => T.sup r w).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hsw fun m hm hsup => absurd hsup (h hm)
  obtain ⟨r, hr, htop⟩ := exists_top T.sup hs.sup_trans hs.sup_irrefl hne
  rw [mem_filter] at hr
  obtain ⟨hrJ, hrw⟩ := hr
  have hsr : T.SuffPass (T.J N) r := fun m hm hmr =>
    absurd hmr (htop m (mem_filter.2 ⟨hm, hs.sup_trans _ _ _ hmr hrw⟩))
  have hfr : ¬ T.fl r := hno r hrJ hsr
  refine ⟨r, hrJ, hrw, fun hexc => hfr ?_, hfr⟩
  have hnb : ¬ T.beats w r := (mem_J.1 hrJ).2 w (mem_J.1 hw).1
  exact (hex w (mem_J.1 hw).1 r (mem_J.1 hrJ).1 hexc hnb).1 hfw

theorem J_erase (hs : T.Strict) {N : Finset α} {e : α} (he : e ∉ T.J N) : T.J (N.erase e) = T.J N := by
  ext l
  simp only [mem_J, mem_erase]
  constructor
  · rintro ⟨⟨hle, hlN⟩, h⟩
    refine ⟨hlN, fun m hm hb => ?_⟩
    by_cases hme : m = e
    · subst hme
      obtain ⟨m', hm'J, hb'⟩ := exists_J_above hs hm he
      have hne : m' ≠ m := fun h' => he (h' ▸ hm'J)
      exact h m' ⟨hne, (mem_J.1 hm'J).1⟩ (hs.beats_trans _ _ _ hb' hb)
    · exact h m ⟨hme, hm⟩ hb
  · rintro ⟨hlN, h⟩
    have hle : l ≠ e := fun h' => he (h' ▸ mem_J.2 ⟨hlN, h⟩)
    exact ⟨⟨hle, hlN⟩, fun m hm => h m hm.2⟩

theorem protected_empty : T.Protected ∅ := by
  intro a ha
  have : a ∈ (∅ : Finset α) := J_subset _ (mem_PermOf.1 ha).1
  simp at this

theorem lower_bound (hs : T.Strict) {M E : Finset α} (hd : Disjoint M E) (hE : E.Nonempty)
    (hEf : ∀ e ∈ E, T.fl e)
    (hex : ∀ a ∈ M ∪ E, ∀ b ∈ M ∪ E, T.exc a b → ¬ T.beats a b → (T.fl a ↔ T.fl b))
    (hbase : ¬ T.Protected M) (hunion : ¬ T.Protected (M ∪ E))
    (hdel : ∀ e ∈ E, T.Protected ((M ∪ E).erase e)) : E.card + 2 ≤ M.card := by
  set N := M ∪ E with hN
  have hMN : M ⊆ N := subset_union_left
  have heM : ∀ e ∈ E, e ∉ M := fun e he hm => disjoint_left.1 hd hm he
  have hMe : ∀ e ∈ E, M ⊆ N.erase e := fun e he x hx =>
    mem_erase.2 ⟨fun h => heM e he (h ▸ hx), hMN hx⟩
  have hMne : M.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hbase (h ▸ protected_empty)

  have hEJ : ∀ e ∈ E, e ∈ T.J N := by
    intro e he
    by_contra hn
    apply hunion
    have h := hdel e he
    unfold Protected Perm at h ⊢
    rwa [J_erase hs hn] at h

  have hwit : ∀ e ∈ E, ∃ w, w ∈ M ∧ T.fl w ∧ T.beats e w ∧ w ∈ T.J (N.erase e) ∧
      T.SuffPass (T.J (N.erase e)) w ∧ w ∉ T.J N := by
    intro e he
    have hNe : (N.erase e).Nonempty := hMne.mono (hMe e he)
    obtain ⟨w, hwJe, hsw, hfw⟩ := (protected_iff hs hNe).1 (hdel e he)
    have hwN : w ∈ N := (mem_erase.1 (mem_J.1 hwJe).1).2
    have hwe : w ≠ e := (mem_erase.1 (mem_J.1 hwJe).1).1
    have hwnJ : w ∉ T.J N := by
      intro hwJ
      obtain ⟨r, hrJ, hrw, hnex, hfr⟩ := rival hs hex hunion hwJ hfw
      have hrN : r ∈ N := (mem_J.1 hrJ).1
      have hrM : r ∈ M := by
        rcases mem_union.1 hrN with h | h
        · exact h
        · exact absurd (hEf r h) hfr
      exact hnex (hsw r (J_contract hrJ (erase_subset e N) (hMe e he hrM)) hrw)
    have hbe : T.beats e w := by
      by_contra hb
      apply hwnJ
      refine mem_J.2 ⟨hwN, fun m hm hmw => ?_⟩
      by_cases hme : m = e
      · exact hb (hme ▸ hmw)
      · exact (mem_J.1 hwJe).2 m (mem_erase.2 ⟨hme, hm⟩) hmw
    have hwM : w ∈ M := by
      rcases mem_union.1 hwN with h | h
      · exact h
      · exact absurd (hEJ w h) hwnJ
    exact ⟨w, hwM, hfw, hbe, hwJe, hsw, hwnJ⟩
  choose! w hw using hwit
  have hinj : Set.InjOn w E := by
    intro e₁ h₁ e₂ h₂ heq
    by_contra hne
    have hJ2 := (hw e₂ h₂).2.2.2.1
    have he1 : e₁ ∈ N.erase e₂ := mem_erase.2 ⟨hne, mem_union_right _ h₁⟩
    exact (mem_J.1 hJ2).2 e₁ he1 (heq ▸ (hw e₁ h₁).2.2.1)

  obtain ⟨b, hbP, hfb⟩ : ∃ b ∈ T.Perm N, ¬ T.fl b := by
    by_contra h
    push Not at h
    exact hunion h
  have hbJ : b ∈ T.J N := (mem_PermOf.1 hbP).1
  have hbM : b ∈ M := by
    rcases mem_union.1 (mem_J.1 hbJ).1 with h | h
    · exact h
    · exact absurd (hEf b h) hfb
  have hbw : b ∉ E.image w := by
    rw [mem_image]
    rintro ⟨e, he, rfl⟩
    exact (hw e he).2.2.2.2.2 hbJ

  obtain ⟨e₀, he₀⟩ := hE
  have hw0J : w e₀ ∈ T.J M := J_contract (hw e₀ he₀).2.2.2.1 (hMe e₀ he₀) (hw e₀ he₀).1
  have hexM : ∀ a ∈ M, ∀ b ∈ M, T.exc a b → ¬ T.beats a b → (T.fl a ↔ T.fl b) :=
    fun a ha b hb => hex a (hMN ha) b (hMN hb)
  obtain ⟨r, hrJ, hrw, hnex, hfr⟩ := rival hs hexM hbase hw0J (hw e₀ he₀).2.1
  have hrM : r ∈ M := (mem_J.1 hrJ).1
  have hrw' : r ∉ E.image w := by
    rw [mem_image]
    rintro ⟨e, he, rfl⟩
    exact hfr (hw e he).2.1
  have hrb : r ≠ b := by
    rintro rfl
    have hrJe : r ∈ T.J (N.erase e₀) := J_contract hbJ (erase_subset e₀ N) (hMe e₀ he₀ hbM)
    exact hnex ((hw e₀ he₀).2.2.2.2.1 r hrJe hrw)
  have hsub : insert r (insert b (E.image w)) ⊆ M := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hrM
    rcases mem_insert.1 hx with rfl | hx
    · exact hbM
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (hw e he).1
  have hcard : (insert r (insert b (E.image w))).card = E.card + 2 := by
    rw [card_insert_of_notMem (by
      rw [mem_insert]; rintro (h | h)
      · exact hrb h
      · exact hrw' h),
      card_insert_of_notMem hbw, card_image_of_injOn hinj]
  have := card_le_card hsub
  omega

theorem lower_bound_total (hs : T.Strict) {M E : Finset α} (hd : Disjoint M E) (hE : E.Nonempty)
    (hEf : ∀ e ∈ E, T.fl e)
    (hex : ∀ a ∈ M ∪ E, ∀ b ∈ M ∪ E, T.exc a b → ¬ T.beats a b → (T.fl a ↔ T.fl b))
    (hbase : ¬ T.Protected M) (hunion : ¬ T.Protected (M ∪ E))
    (hdel : ∀ e ∈ E, T.Protected ((M ∪ E).erase e)) : 2 * E.card + 2 ≤ (M ∪ E).card := by
  have h := lower_bound hs hd hE hEf hex hbase hunion hdel
  rw [card_union_of_disjoint hd]
  omega

end Tests

section Bridge

variable {W : World} (C : Contract W)

theorem orderOfDecision_tied (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)
    (hF : ∀ a ∈ S, ∀ b ∈ S, C.WeighedFreedomStrict compt lift a → C.WeighedFreedomStrict compt lift b)
    (hR : ∀ a ∈ S, ∀ b ∈ S, C.RightsTest a → C.RightsTest b) :
    C.OrderOfDecision A S compt lift t = MinCascade.undom [C.SufferingTest A S, C.Floor t] S := by
  ext a
  simp only [Contract.OrderOfDecision, MinCascade.undom, MinCascade.Dom, Contract.odTests, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hd => h b hb ⟨⟨hd.1.1, hF a ha b hb, hR a ha b hb, hd.1.2⟩, ?_⟩⟩
    rcases hd.2 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr (Or.inr hx))
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hd => h b hb ⟨⟨hd.1.1, hd.1.2.2.2⟩, ?_⟩⟩
    rcases hd.2 with hx | hx | hx | hx
    · exact Or.inl hx
    · exact absurd (hF b hb a ha hx.1) hx.2
    · exact absurd (hR b hb a ha hx.1) hx.2
    · exact Or.inr hx

def odTests (rej : C.Law → C.Law → Prop) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (t : ℝ) :
    Tests C.Law :=
  ⟨rej, fun m l => Contract.SuperiorP C (A (Contract.negS C m)) (A (Contract.negS C l)), Contract.ExcusedV C A,
    C.Floor t⟩

theorem sufferingTest_iff (rej : C.Law → C.Law → Prop) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (t : ℝ) (S : Finset C.Law) (l : C.Law) :
    C.SufferingTest A (↑S : Set C.Law) l ↔ (odTests C rej A t).SuffPass S l := by
  simp [Contract.SufferingTest, Tests.SuffPass, odTests]

theorem orderOfDecision_eq_perm [DecidableEq C.Law] (rej : C.Law → C.Law → Prop)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (N : Finset C.Law)
    (hF : ∀ a ∈ (odTests C rej A t).J N, ∀ b ∈ (odTests C rej A t).J N,
      C.WeighedFreedomStrict compt lift a → C.WeighedFreedomStrict compt lift b)
    (hR : ∀ a ∈ (odTests C rej A t).J N, ∀ b ∈ (odTests C rej A t).J N, C.RightsTest a → C.RightsTest b) :
    C.OrderOfDecision A (↑((odTests C rej A t).J N) : Set C.Law) compt lift t =
      ↑((odTests C rej A t).Perm N) := by
  rw [orderOfDecision_tied C A _ compt lift t (fun a ha b hb => hF a ha b hb) (fun a ha b hb => hR a ha b hb)]
  ext a
  simp only [MinCascade.undom, MinCascade.Dom, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Finset.mem_coe, Tests.Perm, Tests.mem_PermOf,
    Tests.Dom2, sufferingTest_iff C rej A t, and_assoc]
  rfl

theorem odTests_strict [DecidableEq C.Law] (rej : C.Law → C.Law → Prop)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (t : ℝ)
    (htr : ∀ a b c, rej a b → rej b c → rej a c) (hir : ∀ a, ¬ rej a a) : (odTests C rej A t).Strict :=
  ⟨htr, hir, fun _ _ _ h₁ h₂ => CoreOD.superiorP_trans h₁ h₂, fun _ => CoreOD.superiorP_irrefl _⟩

end Bridge

section Choosers

variable {n : ℕ}

def val (u : ℝ → ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, u (x i)

def WeakAll (x y : Fin n → ℝ) : Prop := ∀ u, Chooser u → val u y ≤ val u x

def Beats (x y : Fin n → ℝ) : Prop := WeakAll x y ∧ ∃ u, Chooser u ∧ val u y < val u x

theorem weakAll_refl (x : Fin n → ℝ) : WeakAll x x := fun _ _ => le_rfl

theorem weakAll_trans {x y z : Fin n → ℝ} (h₁ : WeakAll x y) (h₂ : WeakAll y z) : WeakAll x z :=
  fun u hu => (h₂ u hu).trans (h₁ u hu)

theorem beats_trans {x y z : Fin n → ℝ} (h₁ : Beats x y) (h₂ : Beats y z) : Beats x z := by
  obtain ⟨w₁, u, hu, hlt⟩ := h₁
  exact ⟨weakAll_trans w₁ h₂.1, u, hu, lt_of_le_of_lt (h₂.1 u hu) hlt⟩

theorem beats_irrefl (x : Fin n → ℝ) : ¬ Beats x x := fun ⟨_, _, _, h⟩ => lt_irrefl _ h

theorem weakAll_of_le {x y : Fin n → ℝ} (h : ∀ i, y i ≤ x i) : WeakAll x y :=
  fun _ hu => Finset.sum_le_sum fun i _ => hu.1 (h i)

theorem not_beats_of_le {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) : ¬ Beats x y := by
  rintro ⟨-, u, hu, hlt⟩
  exact absurd (weakAll_of_le h u hu) (not_le.mpr hlt)

theorem not_beats_of_not_weakAll {x y : Fin n → ℝ} (h : ¬ WeakAll x y) : ¬ Beats x y := fun hb => h hb.1

theorem transfer {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hs : a + d = b + c) : u a + u d ≤ u b + u c := by
  rcases eq_or_lt_of_le (hab.trans (hbc.trans hcd)) with had | had
  · rw [show b = a by linarith, show c = a by linarith, show d = a by linarith]
  · have hda : 0 < d - a := by linarith
    have hl0 : 0 ≤ (d - b) / (d - a) := div_nonneg (by linarith) hda.le
    have hm0 : 0 ≤ (b - a) / (d - a) := div_nonneg (by linarith) hda.le
    have hlm : (d - b) / (d - a) + (b - a) / (d - a) = 1 := by
      rw [← add_div]; exact (div_eq_one_iff_eq hda.ne').2 (by ring)
    have hb : (d - b) / (d - a) * a + (b - a) / (d - a) * d = b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hda.ne']; ring
    have hc : (b - a) / (d - a) * a + (d - b) / (d - a) * d = c := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hda.ne',
        show c = a + d - b by linarith]; ring
    have h1 := hu.2 (Set.mem_univ a) (Set.mem_univ d) hl0 hm0 hlm
    have h2 := hu.2 (Set.mem_univ a) (Set.mem_univ d) hm0 hl0 (by linarith)
    simp only [smul_eq_mul] at h1 h2
    rw [hb] at h1
    rw [hc] at h2
    have : u a + u d = ((d - b) / (d - a) + (b - a) / (d - a)) * u a +
        ((d - b) / (d - a) + (b - a) / (d - a)) * u d := by rw [hlm]; ring
    linarith

theorem val3 (u : ℝ → ℝ) (x : Fin 3 → ℝ) : val u x = u (x 0) + u (x 1) + u (x 2) := by
  simp [val, Fin.sum_univ_three]

theorem val4 (u : ℝ → ℝ) (x : Fin 4 → ℝ) : val u x = u (x 0) + u (x 1) + u (x 2) + u (x 3) := by
  simp [val, Fin.sum_univ_four]

theorem prefix3 {x y : Fin 3 → ℝ} (h01 : y 0 ≤ y 1) (h12 : y 1 ≤ y 2) (h : WeakAll x y) :
    y 0 ≤ x 0 ∧ y 0 + y 1 ≤ x 0 + x 1 ∧ y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2 := by
  have c1 := h _ (chooser_min (y 0))
  have c2 := h _ (chooser_min (y 1))
  have c3 := h _ chooser_id
  simp only [val3, id] at c1 c2 c3
  rw [min_self, min_eq_right h01, min_eq_right (h01.trans h12)] at c1
  rw [min_eq_left h01, min_self, min_eq_right h12] at c2
  have := min_le_left (x 0) (y 0); have := min_le_right (x 1) (y 0); have := min_le_right (x 2) (y 0)
  have := min_le_left (x 0) (y 1); have := min_le_left (x 1) (y 1); have := min_le_right (x 2) (y 1)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem prefix4 {x y : Fin 4 → ℝ} (h01 : y 0 ≤ y 1) (h12 : y 1 ≤ y 2) (h23 : y 2 ≤ y 3) (h : WeakAll x y) :
    y 0 ≤ x 0 ∧ y 0 + y 1 ≤ x 0 + x 1 ∧ y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2 ∧
      y 0 + y 1 + y 2 + y 3 ≤ x 0 + x 1 + x 2 + x 3 := by
  have c1 := h _ (chooser_min (y 0))
  have c2 := h _ (chooser_min (y 1))
  have c3 := h _ (chooser_min (y 2))
  have c4 := h _ chooser_id
  simp only [val4, id] at c1 c2 c3 c4
  rw [min_self, min_eq_right h01, min_eq_right (h01.trans h12), min_eq_right (h01.trans (h12.trans h23))] at c1
  rw [min_eq_left h01, min_self, min_eq_right h12, min_eq_right (h12.trans h23)] at c2
  rw [min_eq_left (h01.trans h12), min_eq_left h12, min_self, min_eq_right h23] at c3
  have := min_le_left (x 0) (y 0); have := min_le_right (x 1) (y 0); have := min_le_right (x 2) (y 0)
  have := min_le_right (x 3) (y 0)
  have := min_le_left (x 0) (y 1); have := min_le_left (x 1) (y 1); have := min_le_right (x 2) (y 1)
  have := min_le_right (x 3) (y 1)
  have := min_le_left (x 0) (y 2); have := min_le_left (x 1) (y 2); have := min_le_left (x 2) (y 2)
  have := min_le_right (x 3) (y 2)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem not_weakAll3 {x y : Fin 3 → ℝ} (h01 : y 0 ≤ y 1) (h12 : y 1 ≤ y 2)
    (h : x 0 < y 0 ∨ x 0 + x 1 < y 0 + y 1 ∨ x 0 + x 1 + x 2 < y 0 + y 1 + y 2) : ¬ WeakAll x y := by
  intro hw
  have := prefix3 h01 h12 hw
  rcases h with h | h | h <;> linarith [this.1, this.2.1, this.2.2]

theorem not_weakAll4 {x y : Fin 4 → ℝ} (h01 : y 0 ≤ y 1) (h12 : y 1 ≤ y 2) (h23 : y 2 ≤ y 3)
    (h : x 0 < y 0 ∨ x 0 + x 1 < y 0 + y 1 ∨ x 0 + x 1 + x 2 < y 0 + y 1 + y 2 ∨
      x 0 + x 1 + x 2 + x 3 < y 0 + y 1 + y 2 + y 3) : ¬ WeakAll x y := by
  intro hw
  have := prefix4 h01 h12 h23 hw
  rcases h with h | h | h | h <;> linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]

theorem least_eq_of_weakAll4 {x y : Fin 4 → ℝ} (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2) (hx23 : x 2 ≤ x 3)
    (hy01 : y 0 ≤ y 1) (hy12 : y 1 ≤ y 2) (hy23 : y 2 ≤ y 3) (h₁ : WeakAll x y) (h₂ : WeakAll y x) :
    x 0 = y 0 :=
  le_antisymm (prefix4 hx01 hx12 hx23 h₂).1 (prefix4 hy01 hy12 hy23 h₁).1

def negL3 (l : ℝ) : Fin 3 → ℝ := ![0, 0, -l]

def negL4 (l : ℝ) : Fin 4 → ℝ := ![0, 0, 0, -l]

theorem beats_negL3_iff (a b : ℝ) : Beats (negL3 a) (negL3 b) ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    exact not_beats_of_le (fun i => by fin_cases i <;> simp [negL3, hab]) h
  · intro hab
    refine ⟨weakAll_of_le fun i => by fin_cases i <;> simp [negL3, hab.le], id, chooser_id, ?_⟩
    simp [val3, negL3]; linarith

theorem beats_negL4_iff (a b : ℝ) : Beats (negL4 a) (negL4 b) ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    exact not_beats_of_le (fun i => by fin_cases i <;> simp [negL4, hab]) h
  · intro hab
    refine ⟨weakAll_of_le fun i => by fin_cases i <;> simp [negL4, hab.le], id, chooser_id, ?_⟩
    simp [val4, negL4]; linarith

end Choosers

namespace Six

inductive L
  | A | B | U | V | X | Y
  deriving DecidableEq

open L

def w : L → Fin 3 → ℝ
  | A => ![0, 4, 7]
  | B => ![0, 1, 12]
  | U => ![1, 2, 9]
  | V => ![1, 4, 4]
  | X => ![1, 3, 8]
  | Y => ![1, 4, 6]

def loss : L → ℝ
  | A => 0
  | B => 2
  | U => 1
  | V => 1
  | X => 3
  | Y => 3

def T : Tests L :=
  ⟨fun a b => Beats (w a) (w b), fun a b => Beats (negL3 (loss a)) (negL3 (loss b)),
    fun a b => WeakAll (w a) (w b), fun a => ∀ j, 1 ≤ w a j⟩

theorem strict : T.Strict :=
  ⟨fun _ _ _ h₁ h₂ => beats_trans h₁ h₂, fun _ => beats_irrefl _, fun _ _ _ h₁ h₂ => beats_trans h₁ h₂,
    fun _ => beats_irrefl _⟩

theorem weak_X_U : WeakAll (w X) (w U) := fun u hu => by
  simp only [val3, w]; norm_num
  have := transfer hu.2 (a := 2) (b := 3) (c := 8) (d := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem weak_X_A : WeakAll (w X) (w A) := fun u hu => by
  simp only [val3, w]; norm_num
  have := transfer hu.2 (a := 0) (b := 1) (c := 3) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := hu.1 (show (7 : ℝ) ≤ 8 by norm_num)
  linarith

theorem weak_Y_A : WeakAll (w Y) (w A) := fun u hu => by
  simp only [val3, w]; norm_num
  have := transfer hu.2 (a := 0) (b := 1) (c := 6) (d := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem weak_Y_V : WeakAll (w Y) (w V) :=
  weakAll_of_le fun i => by fin_cases i <;> norm_num [w]

theorem beats_X_U : Beats (w X) (w U) :=
  ⟨weak_X_U, fun z => min z 3, chooser_min 3, by simp only [val3, w]; norm_num⟩

theorem beats_X_A : Beats (w X) (w A) := ⟨weak_X_A, id, chooser_id, by simp only [val3, w, id]; norm_num⟩

theorem beats_Y_A : Beats (w Y) (w A) :=
  ⟨weak_Y_A, fun z => min z 1, chooser_min 1, by simp only [val3, w]; norm_num⟩

theorem beats_Y_V : Beats (w Y) (w V) := ⟨weak_Y_V, id, chooser_id, by simp only [val3, w, id]; norm_num⟩

theorem mono (a : L) : w a 0 ≤ w a 1 ∧ w a 1 ≤ w a 2 := by
  cases a <;> norm_num [w]

theorem weak_iff (a b : L) :
    WeakAll (w a) (w b) ↔ a = b ∨ (a = X ∧ (b = A ∨ b = U)) ∨ (a = Y ∧ (b = A ∨ b = V)) := by
  constructor
  · intro h
    by_contra hn
    have hm := mono b
    cases a <;> cases b <;> simp at hn <;>
      exact not_weakAll3 hm.1 hm.2 (by norm_num [w]) h
  · rintro (rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact weakAll_refl _
    · exact weak_X_A
    · exact weak_X_U
    · exact weak_Y_A
    · exact weak_Y_V

theorem beats_iff (a b : L) :
    T.beats a b ↔ (a = X ∧ (b = A ∨ b = U)) ∨ (a = Y ∧ (b = A ∨ b = V)) := by
  show Beats (w a) (w b) ↔ _
  constructor
  · intro h
    rcases (weak_iff a b).1 h.1 with rfl | h'
    · exact absurd h (beats_irrefl _)
    · exact h'
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact beats_X_A
    · exact beats_X_U
    · exact beats_Y_A
    · exact beats_Y_V

theorem exc_iff (a b : L) :
    T.exc a b ↔ a = b ∨ (a = X ∧ (b = A ∨ b = U)) ∨ (a = Y ∧ (b = A ∨ b = V)) := weak_iff a b

theorem sup_iff (a b : L) : T.sup a b ↔ loss a < loss b := beats_negL3_iff _ _

theorem fl_iff (a : L) : T.fl a ↔ (a = U ∨ a = V ∨ a = X ∨ a = Y) := by
  show (∀ j, 1 ≤ w a j) ↔ _
  constructor
  · intro h
    have := h 0
    cases a <;> simp_all [w] <;> norm_num at this
  · rintro (rfl | rfl | rfl | rfl) <;> intro j <;> fin_cases j <;> norm_num [w]

def base : Finset L := {A, B, U, V}

theorem J_base : T.J base = {A, B, U, V} := by
  ext l; rw [Tests.mem_J]; cases l <;> simp [base, beats_iff]

theorem J_X : T.J (insert X base) = {B, V, X} := by
  ext l; rw [Tests.mem_J]; cases l <;> simp [base, beats_iff]

theorem J_Y : T.J (insert Y base) = {B, U, Y} := by
  ext l; rw [Tests.mem_J]; cases l <;> simp [base, beats_iff]

theorem J_XY : T.J (base ∪ {X, Y}) = {B, X, Y} := by
  ext l; rw [Tests.mem_J]; cases l <;> simp [base, beats_iff]

theorem perm_base : T.Perm base = {A, U, V} := by
  unfold Tests.Perm; rw [J_base]
  ext l; rw [Tests.mem_PermOf]
  cases l <;> norm_num [Tests.Dom2, Tests.SuffPass, sup_iff, exc_iff, fl_iff, loss]

theorem perm_X : T.Perm (insert X base) = {V} := by
  unfold Tests.Perm; rw [J_X]
  ext l; rw [Tests.mem_PermOf]
  cases l <;> norm_num [Tests.Dom2, Tests.SuffPass, sup_iff, exc_iff, fl_iff, loss]

theorem perm_Y : T.Perm (insert Y base) = {U} := by
  unfold Tests.Perm; rw [J_Y]
  ext l; rw [Tests.mem_PermOf]
  cases l <;> norm_num [Tests.Dom2, Tests.SuffPass, sup_iff, exc_iff, fl_iff, loss]

theorem perm_XY : T.Perm (base ∪ {X, Y}) = {B, X, Y} := by
  unfold Tests.Perm; rw [J_XY]
  ext l; rw [Tests.mem_PermOf]
  cases l <;> norm_num [Tests.Dom2, Tests.SuffPass, sup_iff, exc_iff, fl_iff, loss]

theorem table :
    T.J base = {A, B, U, V} ∧ T.Perm base = {A, U, V} ∧ ¬ T.Protected base ∧
    T.J (insert X base) = {B, V, X} ∧ T.Perm (insert X base) = {V} ∧ T.Protected (insert X base) ∧
    T.J (insert Y base) = {B, U, Y} ∧ T.Perm (insert Y base) = {U} ∧ T.Protected (insert Y base) ∧
    T.J (base ∪ {X, Y}) = {B, X, Y} ∧ T.Perm (base ∪ {X, Y}) = {B, X, Y} ∧ ¬ T.Protected (base ∪ {X, Y}) ∧
    X ∉ T.Perm (insert X base) ∧ Y ∉ T.Perm (insert Y base) := by
  refine ⟨J_base, perm_base, ?_, J_X, perm_X, ?_, J_Y, perm_Y, ?_, J_XY, perm_XY, ?_, ?_, ?_⟩
  · exact Tests.not_protected_of (a := A) (by rw [perm_base]; simp) (by rw [fl_iff]; simp)
  · intro a ha; rw [perm_X, mem_singleton] at ha; subst ha; rw [fl_iff]; simp
  · intro a ha; rw [perm_Y, mem_singleton] at ha; subst ha; rw [fl_iff]; simp
  · exact Tests.not_protected_of (a := B) (by rw [perm_XY]; simp) (by rw [fl_iff]; simp)
  · rw [perm_X]; simp
  · rw [perm_Y]; simp

theorem guarantee :
    (∃ a ∈ T.Perm base, w a 0 = 0) ∧
    (∀ a ∈ T.Perm (insert X base), ∀ j, 1 ≤ w a j) ∧ (∃ a ∈ T.Perm (insert X base), w a 0 = 1) ∧
    (∀ a ∈ T.Perm (insert Y base), ∀ j, 1 ≤ w a j) ∧ (∃ a ∈ T.Perm (insert Y base), w a 0 = 1) ∧
    (∃ a ∈ T.Perm (base ∪ {X, Y}), w a 0 = 0) ∧ (∀ a, ∀ j, 0 ≤ w a j) := by
  refine ⟨⟨A, by rw [perm_base]; simp, by simp [w]⟩, table.2.2.2.2.2.1, ⟨V, by rw [perm_X]; simp, by simp [w]⟩,
    table.2.2.2.2.2.2.2.2.1, ⟨U, by rw [perm_Y]; simp, by simp [w]⟩,
    ⟨B, by rw [perm_XY]; simp, by simp [w]⟩, ?_⟩
  intro a j; cases a <;> fin_cases j <;> norm_num [w]

end Six

namespace KFam

inductive L
  | A | B | U (i : ℕ) | X (i : ℕ)
  deriving DecidableEq

open L

variable (k : ℕ)

def Kc : ℝ := (k : ℝ) ^ 2 + 2 * k + 11

def z (i : ℕ) : ℝ := Kc k - (i : ℝ) ^ 2 - 7 - i

def w : L → Fin 4 → ℝ
  | A => ![0, 4, 4, 4]
  | B => ![0, 1, 1, Kc k - 2]
  | U i => ![1, 2, 4 + i, z k i]
  | X i => ![1, 3, 3 + i, z k i]

def loss : L → ℝ
  | A => 0
  | B => 2
  | U _ => 1
  | X _ => 3

theorem wA (j : Fin 4) : w k A j = ![0, 4, 4, 4] j := rfl

@[simp] theorem wB0 : w k B 0 = 0 := rfl
@[simp] theorem wB1 : w k B 1 = 1 := rfl
@[simp] theorem wB2 : w k B 2 = 1 := rfl
@[simp] theorem wB3 : w k B 3 = Kc k - 2 := rfl
@[simp] theorem wA0 : w k A 0 = 0 := rfl
@[simp] theorem wA1 : w k A 1 = 4 := rfl
@[simp] theorem wA2 : w k A 2 = 4 := rfl
@[simp] theorem wA3 : w k A 3 = 4 := rfl
@[simp] theorem wU0 (i : ℕ) : w k (U i) 0 = 1 := rfl
@[simp] theorem wU1 (i : ℕ) : w k (U i) 1 = 2 := rfl
@[simp] theorem wU2 (i : ℕ) : w k (U i) 2 = 4 + i := rfl
@[simp] theorem wU3 (i : ℕ) : w k (U i) 3 = z k i := rfl
@[simp] theorem wX0 (i : ℕ) : w k (X i) 0 = 1 := rfl
@[simp] theorem wX1 (i : ℕ) : w k (X i) 1 = 3 := rfl
@[simp] theorem wX2 (i : ℕ) : w k (X i) 2 = 3 + i := rfl
@[simp] theorem wX3 (i : ℕ) : w k (X i) 3 = z k i := rfl
@[simp] theorem lossA : loss A = 0 := rfl
@[simp] theorem lossB : loss B = 2 := rfl
@[simp] theorem lossU (i : ℕ) : loss (U i) = 1 := rfl
@[simp] theorem lossX (i : ℕ) : loss (X i) = 3 := rfl

def T : Tests L :=
  ⟨fun a b => Beats (w k a) (w k b), fun a b => Beats (negL4 (loss a)) (negL4 (loss b)),
    fun a b => WeakAll (w k a) (w k b), fun a => ∀ j, 1 ≤ w k a j⟩

def base : Finset L := {A, B} ∪ (Icc 1 k).image U

def menu (S : Finset ℕ) : Finset L := base k ∪ S.image X

theorem strict : (T k).Strict :=
  ⟨fun _ _ _ h₁ h₂ => beats_trans h₁ h₂, fun _ => beats_irrefl _, fun _ _ _ h₁ h₂ => beats_trans h₁ h₂,
    fun _ => beats_irrefl _⟩

variable {k}

theorem mem_menu {S : Finset ℕ} {l : L} :
    l ∈ menu k S ↔ l = A ∨ l = B ∨ (∃ i ∈ Icc 1 k, l = U i) ∨ (∃ i ∈ S, l = X i) := by
  simp only [menu, base, mem_union, mem_insert, mem_singleton, mem_image]
  constructor
  · rintro (((rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨i, hi, rfl⟩

theorem idx {i : ℕ} (hi : i ∈ Icc 1 k) : (1 : ℝ) ≤ i ∧ (i : ℝ) ≤ k := by
  rw [mem_Icc] at hi
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem z_ge {i : ℕ} (hi : i ∈ Icc 1 k) : (k : ℝ) + 4 ≤ z k i ∧ 4 + (i : ℝ) ≤ z k i := by
  obtain ⟨h1, h2⟩ := idx hi
  have hk : (0 : ℝ) ≤ k := by linarith
  have e : z k i - ((k : ℝ) + 4) = ((k : ℝ) - i) * ((k : ℝ) + i + 1) := by simp only [z, Kc]; ring
  have : 0 ≤ ((k : ℝ) - i) * ((k : ℝ) + i + 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> linarith

theorem total_U (i : ℕ) : w k (U i) 0 + w k (U i) 1 + w k (U i) 2 + w k (U i) 3 = Kc k - (i : ℝ) ^ 2 := by
  simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; simp only [z]; ring

theorem total_X (i : ℕ) : w k (X i) 0 + w k (X i) 1 + w k (X i) 2 + w k (X i) 3 = Kc k - (i : ℝ) ^ 2 := by
  simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; simp only [z]; ring

theorem asc_U {i : ℕ} (hi : i ∈ Icc 1 k) : w k (U i) 0 ≤ w k (U i) 1 ∧ w k (U i) 1 ≤ w k (U i) 2 ∧
    w k (U i) 2 ≤ w k (U i) 3 := by
  have := z_ge hi; have := idx hi
  simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]
  exact ⟨by norm_num, by linarith, by linarith⟩

theorem asc_X {i : ℕ} (hi : i ∈ Icc 1 k) : w k (X i) 0 ≤ w k (X i) 1 ∧ w k (X i) 1 ≤ w k (X i) 2 ∧
    w k (X i) 2 ≤ w k (X i) 3 := by
  have := z_ge hi; have := idx hi
  simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]
  exact ⟨by norm_num, by linarith, by linarith⟩

theorem asc_A : w k A 0 ≤ w k A 1 ∧ w k A 1 ≤ w k A 2 ∧ w k A 2 ≤ w k A 3 := by
  simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; norm_num

theorem asc_B : w k B 0 ≤ w k B 1 ∧ w k B 1 ≤ w k B 2 ∧ w k B 2 ≤ w k B 3 := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; simp only [Kc]; refine ⟨by norm_num, le_rfl, by nlinarith⟩

theorem beats_X_A {i : ℕ} (hi : i ∈ Icc 1 k) : (T k).beats (X i) A := by
  obtain ⟨h1, h2⟩ := idx hi
  have hz := z_ge hi
  refine ⟨fun u hu => ?_, id, chooser_id, ?_⟩
  · simp only [val4]; simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]
    have := transfer hu.2 (a := 0) (b := 1) (c := 3) (d := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have := hu.1 (show (4 : ℝ) ≤ 3 + i by linarith)
    have := hu.1 (show (4 : ℝ) ≤ z k i by linarith)
    linarith
  · have ht := total_X (k := k) i
    simp only [val4, id]
    rw [ht]
    simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]
    have : (i : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
    simp only [Kc]
    nlinarith

theorem beats_X_U {i : ℕ} (hi : i ∈ Icc 1 k) : (T k).beats (X i) (U i) := by
  obtain ⟨h1, h2⟩ := idx hi
  have hz := z_ge hi
  refine ⟨fun u hu => ?_, fun t => min t 3, chooser_min 3, ?_⟩
  · simp only [val4]; simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]
    have := transfer hu.2 (a := 2) (b := 3) (c := 3 + i) (d := 4 + i) (by norm_num) (by linarith) (by linarith)
      (by ring)
    linarith
  · simp only [val4]; simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]
    rw [min_eq_right (show (3 : ℝ) ≤ 4 + i by linarith), min_eq_right (show (3 : ℝ) ≤ 3 + i by linarith),
      min_eq_right (show (3 : ℝ) ≤ z k i by linarith), min_eq_left (show (1 : ℝ) ≤ 3 by norm_num),
      min_eq_left (show (2 : ℝ) ≤ 3 by norm_num), min_self]
    norm_num

theorem not_beats_U {S : Finset ℕ} {i : ℕ} (hi : i ∈ Icc 1 k) {m : L} (hm : m ∈ menu k S) (hmX : m ≠ X i) :
    ¬ (T k).beats m (U i) := by
  obtain ⟨h1, h2⟩ := idx hi
  have hzi := z_ge hi
  have hasc := asc_U hi
  rcases mem_menu.1 hm with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact not_beats_of_not_weakAll (not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inl (by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; norm_num)))
  · exact not_beats_of_not_weakAll (not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inl (by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; norm_num)))
  · by_cases hji : j = i
    · subst hji; exact beats_irrefl _
    · apply not_beats_of_not_weakAll
      have hj' := idx hj
      rcases lt_or_gt_of_ne hji with hlt | hlt
      · have : (j : ℝ) < i := by exact_mod_cast hlt
        exact not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inr (Or.inl (by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; linarith))))
      · have : (i : ℝ) < j := by exact_mod_cast hlt
        have e1 := total_U (k := k) j; have e2 := total_U (k := k) i
        refine not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inr (Or.inr ?_)))
        rw [e1, e2]; nlinarith
  · apply not_beats_of_not_weakAll
    have hji : j ≠ i := fun h => hmX (h ▸ rfl)
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · have : (j : ℝ) < i := by exact_mod_cast hlt
      exact not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inr (Or.inl (by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; linarith))))
    · have : (i : ℝ) < j := by exact_mod_cast hlt
      have e1 := total_X (k := k) j; have e2 := total_U (k := k) i
      refine not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inr (Or.inr ?_)))
      rw [e1, e2]; nlinarith

theorem not_weak_A {m : L} (hm : m ∈ base k) (hmA : m ≠ A) : ¬ WeakAll (w k m) (w k A) := by
  have hasc := asc_A (k := k)
  simp only [base, mem_union, mem_insert, mem_singleton, mem_image] at hm
  rcases hm with (rfl | rfl) | ⟨j, hj, rfl⟩
  · exact absurd rfl hmA
  · exact not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inl (by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; norm_num)))
  · exact not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inl (by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; norm_num)))

theorem not_weak_B {S : Finset ℕ} (hS : S ⊆ Icc 1 k) {m : L} (hm : m ∈ menu k S) (hmB : m ≠ B) (hk : 1 ≤ k) : ¬ WeakAll (w k m) (w k B) := by
  have hasc := asc_B (k := k)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine not_weakAll4 hasc.1 hasc.2.1 hasc.2.2 (Or.inr (Or.inr (Or.inr ?_)))
  have tB : w k B 0 + w k B 1 + w k B 2 + w k B 3 = Kc k := by simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; ring
  rw [tB]
  rcases mem_menu.1 hm with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · simp only [wA0, wA1, wA2, wA3, wB0, wB1, wB2, wB3, wU0, wU1, wU2, wU3, wX0, wX1, wX2, wX3]; simp only [Kc]; nlinarith
  · exact absurd rfl hmB
  · rw [total_U]; have := (idx hj).1; nlinarith
  · rw [total_X]; have := (idx (hS hj)).1; nlinarith

theorem sup_iff (a b : L) : (T k).sup a b ↔ loss a < loss b := beats_negL4_iff _ _

theorem fl_U {i : ℕ} (hi : i ∈ Icc 1 k) : (T k).fl (U i) := by
  have := z_ge hi; have := idx hi
  intro j; fin_cases j <;> simp [w] <;> linarith

theorem fl_X {i : ℕ} (hi : i ∈ Icc 1 k) : (T k).fl (X i) := by
  have := z_ge hi; have := idx hi
  intro j; fin_cases j <;> simp [w] <;> linarith

theorem not_fl_A : ¬ (T k).fl A := fun h => by have := h 0; rw [wA0] at this; norm_num at this

theorem not_fl_B : ¬ (T k).fl B := fun h => by have := h 0; rw [wB0] at this; norm_num at this

theorem A_not_J {S : Finset ℕ} (hS : S ⊆ Icc 1 k) {j : ℕ} (hj : j ∈ S) : A ∉ (T k).J (menu k S) := fun h =>
  (Tests.mem_J.1 h).2 (X j) (mem_menu.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))) (beats_X_A (hS hj))

theorem protected_of_proper {S : Finset ℕ} (hS : S ⊆ Icc 1 k) (hne : S.Nonempty) {i : ℕ} (hi : i ∈ Icc 1 k)
    (hiS : i ∉ S) : (T k).Protected (menu k S) ∧ U i ∈ (T k).Perm (menu k S) := by
  have hUm : U i ∈ menu k S := mem_menu.2 (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  have hUJ : U i ∈ (T k).J (menu k S) := by
    refine Tests.mem_J.2 ⟨hUm, fun m hm => not_beats_U (S := S) hi hm ?_⟩
    rintro rfl
    rcases mem_menu.1 hm with h | h | ⟨j, -, h⟩ | ⟨j, hj, h⟩
    · cases h
    · cases h
    · cases h
    · cases h; exact hiS hj
  obtain ⟨j, hj⟩ := hne
  have hsU : (T k).SuffPass ((T k).J (menu k S)) (U i) := by
    intro m hmJ hsup
    rw [sup_iff] at hsup
    have hmm := (Tests.mem_J.1 hmJ).1
    rcases mem_menu.1 hmm with rfl | rfl | ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩
    · exact absurd hmJ (A_not_J hS hj)
    · simp only [lossB, lossU] at hsup; norm_num at hsup
    · simp only [lossU] at hsup; exact absurd hsup (lt_irrefl _)
    · simp only [lossX, lossU] at hsup; norm_num at hsup
  exact ⟨Tests.protected_of_witness hUJ hsU (fl_U hi), Tests.mem_perm_of_both hUJ hsU (fl_U hi)⟩

theorem A_perm_empty : A ∈ (T k).Perm (menu k ∅) := by
  have hAm : A ∈ menu k ∅ := mem_menu.2 (Or.inl rfl)
  have hbase : ∀ m ∈ menu k ∅, m ∈ base k := by
    intro m hm; simpa [menu] using hm
  have hAJ : A ∈ (T k).J (menu k ∅) := by
    refine Tests.mem_J.2 ⟨hAm, fun m hm hb => ?_⟩
    by_cases hmA : m = A
    · subst hmA; exact beats_irrefl _ hb
    · exact not_weak_A (hbase m hm) hmA hb.1
  have hsA : (T k).SuffPass ((T k).J (menu k ∅)) A := by
    intro m _ hsup
    rw [sup_iff] at hsup
    have : (0 : ℝ) ≤ loss m := by cases m <;> norm_num [loss]
    rw [lossA] at hsup; linarith
  refine Tests.mem_PermOf.2 ⟨hAJ, fun b hbJ hd => ?_⟩
  have hsb : (T k).SuffPass ((T k).J (menu k ∅)) b := hd.1 hsA
  rcases hd.2.2 with h | h
  · exact h.2 hsA
  · have hbA : b ≠ A := fun hb => not_fl_A (hb ▸ h.1)
    have hbm := (Tests.mem_J.1 hbJ).1
    have hlb : loss A < loss b := by
      rcases mem_menu.1 hbm with rfl | rfl | ⟨l, -, rfl⟩ | ⟨l, hl, rfl⟩
      · exact absurd rfl hbA
      · simp [loss]
      · simp [loss]
      · simp at hl
    exact not_weak_A (hbase b hbm) hbA (hsb A hAJ ((sup_iff A b).2 hlb))

theorem B_perm_full (hk : 1 ≤ k) : B ∈ (T k).Perm (menu k (Icc 1 k)) := by
  have h1 : 1 ∈ Icc 1 k := mem_Icc.2 ⟨le_rfl, hk⟩
  have hBm : B ∈ menu k (Icc 1 k) := mem_menu.2 (Or.inr (Or.inl rfl))
  have hBJ : B ∈ (T k).J (menu k (Icc 1 k)) := by
    refine Tests.mem_J.2 ⟨hBm, fun m hm hb => ?_⟩
    by_cases hmB : m = B
    · subst hmB; exact beats_irrefl _ hb
    · exact not_weak_B subset_rfl hm hmB hk hb.1
  have hUnJ : ∀ j ∈ Icc 1 k, U j ∉ (T k).J (menu k (Icc 1 k)) := fun j hj h =>
    (Tests.mem_J.1 h).2 (X j) (mem_menu.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))) (beats_X_U hj)
  have hsB : (T k).SuffPass ((T k).J (menu k (Icc 1 k))) B := by
    intro m hmJ hsup
    rw [sup_iff] at hsup
    rcases mem_menu.1 (Tests.mem_J.1 hmJ).1 with rfl | rfl | ⟨l, hl, rfl⟩ | ⟨l, -, rfl⟩
    · exact absurd hmJ (A_not_J subset_rfl h1)
    · exact absurd hsup (lt_irrefl _)
    · exact absurd hmJ (hUnJ l hl)
    · norm_num at hsup
  refine Tests.mem_PermOf.2 ⟨hBJ, fun b hbJ hd => ?_⟩
  have hsb : (T k).SuffPass ((T k).J (menu k (Icc 1 k))) b := hd.1 hsB
  rcases hd.2.2 with h | h
  · exact h.2 hsB
  · have hbm := (Tests.mem_J.1 hbJ).1
    rcases mem_menu.1 hbm with rfl | rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · exact absurd hbJ (A_not_J subset_rfl h1)
    · exact not_fl_B h.1
    · exact absurd hbJ (hUnJ l hl)
    · exact not_weak_B subset_rfl hbm (by simp) hk (hsb B hBJ ((sup_iff B (X l)).2 (by simp; norm_num)))

theorem protected_iff (hk : 1 ≤ k) {S : Finset ℕ} (hS : S ⊆ Icc 1 k) :
    (T k).Protected (menu k S) ↔ S.Nonempty ∧ S ≠ Icc 1 k := by
  constructor
  · intro hP
    refine ⟨?_, ?_⟩
    · rw [nonempty_iff_ne_empty]
      rintro rfl
      exact not_fl_A (hP A A_perm_empty)
    · rintro rfl
      exact not_fl_B (hP B (B_perm_full hk))
  · rintro ⟨hne, hfull⟩
    obtain ⟨i, hi, hiS⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hS hfull)
    exact (protected_of_proper hS hne hi hiS).1

theorem guarantee (hk : 1 ≤ k) {S : Finset ℕ} (hS : S ⊆ Icc 1 k) :
    (S.Nonempty ∧ S ≠ Icc 1 k →
      (∀ a ∈ (T k).Perm (menu k S), ∀ j, 1 ≤ w k a j) ∧ ∃ a ∈ (T k).Perm (menu k S), w k a 0 = 1) ∧
    (¬ (S.Nonempty ∧ S ≠ Icc 1 k) → ∃ a ∈ (T k).Perm (menu k S), w k a 0 = 0) ∧
    (∀ a ∈ menu k S, ∀ j, 0 ≤ w k a j) := by
  refine ⟨fun h => ⟨(protected_iff hk hS).2 h, ?_⟩, fun h => ?_, ?_⟩
  · obtain ⟨i, hi, hiS⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hS h.2)
    exact ⟨U i, (protected_of_proper hS h.1 hi hiS).2, by simp [w]⟩
  · by_cases hne : S.Nonempty
    · have hfull : S = Icc 1 k := by by_contra h'; exact h ⟨hne, h'⟩
      subst hfull
      exact ⟨B, B_perm_full hk, by simp [w]⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨A, A_perm_empty, by simp [w]⟩
  · intro a ha j
    rcases mem_menu.1 ha with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · fin_cases j <;> simp [w]
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      fin_cases j <;> first | (simp [w, Kc]; done) | (simp [w, Kc]; nlinarith)
    · have := fl_U hi j; linarith
    · have := fl_X (hS hi) j; linarith

theorem asc_mem {S : Finset ℕ} (hS : S ⊆ Icc 1 k) {a : L} (ha : a ∈ menu k S) :
    w k a 0 ≤ w k a 1 ∧ w k a 1 ≤ w k a 2 ∧ w k a 2 ≤ w k a 3 := by
  rcases mem_menu.1 ha with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact asc_A
  · exact asc_B
  · exact asc_U hi
  · exact asc_X (hS hi)

theorem tie_floor {S : Finset ℕ} (hS : S ⊆ Icc 1 k) {a b : L} (ha : a ∈ menu k S) (hb : b ∈ menu k S)
    (hexc : (T k).exc a b) (hnb : ¬ (T k).beats a b) : ((T k).fl a ↔ (T k).fl b) := by
  have hba : WeakAll (w k b) (w k a) := fun u hu => by
    by_contra hlt
    exact hnb ⟨hexc, u, hu, lt_of_not_ge hlt⟩
  have h1 := asc_mem hS ha
  have h2 := asc_mem hS hb
  have h0 := least_eq_of_weakAll4 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hexc hba
  have key : ∀ x : L, x ∈ menu k S → ((T k).fl x ↔ 1 ≤ w k x 0) := by
    intro x hx
    have hx' := asc_mem hS hx
    constructor
    · intro h; exact h 0
    · intro h j; fin_cases j
      · exact h
      · exact h.trans hx'.1
      · exact h.trans (hx'.1.trans hx'.2.1)
      · exact h.trans (hx'.1.trans (hx'.2.1.trans hx'.2.2))
  rw [key a ha, key b hb, h0]

def entrants (k : ℕ) : Finset L := (Icc 1 k).image X

theorem menu_full : menu k (Icc 1 k) = base k ∪ entrants k := rfl

theorem menu_erase (i : ℕ) : (base k ∪ entrants k).erase (X i) = menu k ((Icc 1 k).erase i) := by
  ext l
  simp only [mem_erase, menu, base, entrants, mem_union, mem_insert, mem_singleton, mem_image]
  constructor
  · rintro ⟨hne, ((h | h) | h) | ⟨j, hj, rfl⟩⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨j, ⟨fun h' => hne (h' ▸ rfl), hj⟩, rfl⟩
  · rintro (((h | h) | h) | ⟨j, hj, rfl⟩)
    · subst h; exact ⟨by simp, Or.inl (Or.inl (Or.inl rfl))⟩
    · subst h; exact ⟨by simp, Or.inl (Or.inl (Or.inr rfl))⟩
    · obtain ⟨j, hj, rfl⟩ := h; exact ⟨by simp, Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩
    · exact ⟨fun h' => hj.1 (by injection h'), Or.inr ⟨j, hj.2, rfl⟩⟩

theorem card_base : (base k).card = k + 2 := by
  have hd : Disjoint ({A, B} : Finset L) ((Icc 1 k).image U) := by
    rw [disjoint_left]; intro a ha hb
    simp only [mem_insert, mem_singleton] at ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rcases ha with h | h <;> cases h
  rw [base, card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
  simp; omega

theorem card_entrants : (entrants k).card = k := by
  rw [entrants, card_image_of_injective _ (fun a b h => by injection h)]; simp

theorem disjoint_base_entrants : Disjoint (base k) (entrants k) := by
  rw [disjoint_left]; intro a ha hb
  obtain ⟨j, -, rfl⟩ := mem_image.1 hb
  simp only [base, mem_union, mem_insert, mem_singleton, mem_image] at ha
  rcases ha with (h | h) | ⟨i, -, h⟩ <;> cases h

theorem attains_bound (hk : 2 ≤ k) :
    Disjoint (base k) (entrants k) ∧ (entrants k).Nonempty ∧ (∀ e ∈ entrants k, (T k).fl e) ∧
    (∀ a ∈ base k ∪ entrants k, ∀ b ∈ base k ∪ entrants k, (T k).exc a b → ¬ (T k).beats a b →
      ((T k).fl a ↔ (T k).fl b)) ∧
    ¬ (T k).Protected (base k) ∧ ¬ (T k).Protected (base k ∪ entrants k) ∧
    (∀ e ∈ entrants k, (T k).Protected ((base k ∪ entrants k).erase e)) ∧
    (base k ∪ entrants k).card = 2 * (entrants k).card + 2 := by
  have hk1 : 1 ≤ k := by omega
  have hbase : base k = menu k ∅ := by simp [menu]
  refine ⟨disjoint_base_entrants, ⟨X 1, mem_image.2 ⟨1, mem_Icc.2 ⟨le_rfl, hk1⟩, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨i, hi, rfl⟩ := mem_image.1 he; exact fl_X hi
  · intro a ha b hb; rw [← menu_full] at ha hb; exact tie_floor subset_rfl ha hb
  · rw [hbase, protected_iff hk1 (empty_subset _)]; simp
  · rw [← menu_full, protected_iff hk1 subset_rfl]; simp
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    rw [menu_erase i, protected_iff hk1 (erase_subset _ _)]
    refine ⟨?_, fun h => ?_⟩
    · obtain ⟨j, hj, hji⟩ : ∃ j ∈ Icc 1 k, j ≠ i := by
        by_cases h1 : i = 1
        · exact ⟨2, mem_Icc.2 ⟨by norm_num, hk⟩, by omega⟩
        · exact ⟨1, mem_Icc.2 ⟨le_rfl, hk1⟩, fun h' => h1 h'.symm⟩
      exact ⟨j, mem_erase.2 ⟨hji, hj⟩⟩
    · have : i ∈ (Icc 1 k).erase i := by rw [h]; exact hi
      simp at this
  · rw [card_union_of_disjoint disjoint_base_entrants, card_base, card_entrants]; omega

end KFam

end Composition

end Lex
