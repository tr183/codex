import Lex.Suffering
import Lex.GeneralTheorems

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
