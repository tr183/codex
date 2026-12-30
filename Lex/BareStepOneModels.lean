import Lex.BareStepOne
import Lex.SmallTable

namespace Lex.BareStepOneModels

open Filter Contract MinCascade BareStepOne SmallTable
open Lex.Checks.TwoOffices (world)

section Read

variable {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop}

theorem suffering_eq (l : Law) (s : Fin 3) (b : Fin 5) : (mk w free).suffering l s b = max (-(w l s b)) 0 := rfl

theorem welfare_eq (l : Law) (s : Fin 3) (b : Fin 5) : (mk w free).welfare l s b = w l s b := rfl

theorem not_prefers {l l' : Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∑ s : Fin 3, ∑ b : Fin 5, φ (w l s b) < ∑ s : Fin 3, ∑ b : Fin 5, φ (w l' s b)) :
    ¬ PrefersP (mk w free) ((mk w free).welfare l) ((mk w free).welfare l') := by
  intro hp
  obtain ⟨T, hT⟩ := (hp.apply φ hφ).exists
  rw [valueP_eq, valueP_eq] at hT
  exact absurd hT (not_le.2 h)

theorem value_lt {l l' : Law} (h : ∑ s : Fin 3, ∑ b : Fin 5, w l s b < ∑ s : Fin 3, ∑ b : Fin 5, w l' s b) :
    ∀ᶠ T in atTop, (mk w free).value T id l < (mk w free).value T id l' :=
  Eventually.of_forall fun T => by rw [SmallTable.value_eq, SmallTable.value_eq]; exact h

end Read

def lev (p q : ℝ) : Fin 3 → Fin 5 → ℝ := fun _ b => if b = 0 then p else if b = 1 then q else 0

def below (z : ℝ) : ℝ := min z 0

theorem chooser_below : Chooser below := chooser_min 0

theorem lev_sum (φ : ℝ → ℝ) (p q : ℝ) : ∑ s : Fin 3, ∑ b : Fin 5, φ (lev p q s b) = 3 * (φ p + φ q + 3 * φ 0) := by
  simp only [lev, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.ext_iff]
  ring

theorem lev_cases {P : ℝ → Prop} {p q : ℝ} (h0 : P p) (h1 : P q) (h2 : P 0) (s : Fin 3) (b : Fin 5) : P (lev p q s b) := by
  unfold lev; split_ifs <;> assumption

def two (p q p' q' : ℝ) (l : Bool) : Fin 3 → Fin 5 → ℝ := if l then lev p q else lev p' q'

theorem floor_two {free : Bool → Fin 5 → Prop} {p q p' q' t : ℝ} :
    (Floor (mk (two p q p' q') free) t true ↔ t ≤ p ∧ t ≤ q ∧ t ≤ 0) ∧
      (Floor (mk (two p q p' q') free) t false ↔ t ≤ p' ∧ t ≤ q' ∧ t ≤ 0) := by
  constructor <;>
  · refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h s b => lev_cases (P := fun v => t ≤ v) h.1 h.2.1 h.2.2 s b⟩
    · simpa [welfare_eq, two, lev] using h (0 : Fin 3) (0 : Fin 5)
    · simpa [welfare_eq, two, lev] using h (0 : Fin 3) (1 : Fin 5)
    · simpa [welfare_eq, two, lev] using h (0 : Fin 3) (2 : Fin 5)

theorem plain_spares_model (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk (two (-1) 0 (-2) 5)) id {true, false} compt t = {true} := by
  have hs : Spares (mk (two (-1) 0 (-2) 5)) true false := by
    refine ⟨fun s x => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩
    · rw [suffering_eq, suffering_eq]
      fin_cases x <;> norm_num [two, lev]
    · rw [suffering_eq, suffering_eq]; norm_num [two, lev]
  refine (plain_spares_alone_iff hs (fun _ _ => trivial) (iff_of_true (rights _) (rights _))
    (not_prefers chooser_below ?_)).2 fun h => ?_
  · show ∑ s : Fin 3, ∑ b : Fin 5, below (lev (-2) 5 s b) <
      ∑ s : Fin 3, ∑ b : Fin 5, below (lev (-1) 0 s b)
    rw [lev_sum, lev_sum]; norm_num [below]
  · rw [floor_two.2] at h; rw [floor_two.1]
    exact ⟨by linarith [h.1], h.2.2, h.2.2⟩

theorem plain_alike_model (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk (two 1 3 2 2)) id {true, false} compt t = {true, false} := by
  have hs : Alike (mk (two 1 3 2 2)) true false := fun s x => by
    rw [suffering_eq, suffering_eq]
    fin_cases x <;> norm_num [two, lev]
  refine (plain_alike hs (fun _ _ => trivial) (fun _ _ => trivial) (iff_of_true (rights _) (rights _))).1 ?_
  rw [floor_two.1, floor_two.2]
  constructor <;> rintro ⟨-, -, h⟩ <;> exact ⟨by linarith, by linarith, h⟩

example (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk fun (l : Bool) _ b => if l then (if b = 1 then 4 else 1) else 2) id {true, false} compt 2 = {false} := by
  refine (alike_at_guarantee (ma := 1) (mb := 2) (fun s x => ?_) (fun _ _ => trivial) (fun _ _ => trivial)
    (iff_of_true (rights _) (rights _)) (fun t => ⟨fun h => ?_, fun h s b => ?_⟩) fun t => ⟨fun h => ?_, fun h s b => ?_⟩).1
    (by norm_num)
  · rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num
  · simpa [welfare_eq] using h (0 : Fin 3) (0 : Fin 5)
  · rw [welfare_eq]; fin_cases b <;> norm_num <;> linarith
  · simpa [welfare_eq] using h (0 : Fin 3) (0 : Fin 5)
  · rw [welfare_eq]; simpa using h

example (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk (two (-1) 0 (-2) 5)) id {true, false} compt (-1) = {true} := by
  refine (spares_at_guarantee (ma := -1) (mb := -2) ?_ (fun _ _ => trivial) (iff_of_true (rights _) (rights _))
    (not_prefers chooser_below ?_) (fun t => ?_) fun t => ?_).1 (by norm_num)
  · refine ⟨fun s x => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩
    · rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
    · rw [suffering_eq, suffering_eq]; norm_num [two, lev]
  · show ∑ s : Fin 3, ∑ b : Fin 5, below (lev (-2) 5 s b) <
      ∑ s : Fin 3, ∑ b : Fin 5, below (lev (-1) 0 s b)
    rw [lev_sum, lev_sum]; norm_num [below]
  · rw [floor_two.1]; exact ⟨fun h => h.1, fun h => ⟨h, by linarith, by linarith⟩⟩
  · rw [floor_two.2]; exact ⟨fun h => h.1, fun h => ⟨h, by linarith, by linarith⟩⟩

def fr (l : Bool) (b : Fin 5) : Prop := b = 0 → l = true

section Curb

variable {w : Bool → Fin 3 → Fin 5 → ℝ}

theorem bound : ¬ (mk w fr).free false (0 : Fin 5) () := fun h => absurd (h rfl) (by decide)

theorem freed (c : world.Being) (y : world.Liberty) : (mk w fr).free true c y := fun _ => rfl

theorem holder {c : Fin 5} {y : Unit} (h : ¬ (mk w fr).free false c y) : c = 0 := by
  by_contra hc; exact h fun e => absurd e hc

theorem lift : ExactLift (mk w fr) false (0 : Fin 5) () true :=
  ⟨fun _ => rfl, fun _ _ hn => iff_of_true (fun h => absurd ⟨h, rfl⟩ hn) fun h => absurd ⟨h, rfl⟩ hn, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem only {c : world.Being} {y : world.Liberty} (h : ¬ (mk w fr).free false c y) {l : Bool}
    (hl : (mk w fr).free l c y) : l = true := by
  cases l
  · exact absurd hl h
  · rfl

theorem lowers {p q p' q' : ℝ} (hh : p' ≤ p) (hu : p + q < p' + q') (compt : Fin 3 → Fin 5 → Prop) :
    FreeingLowers (mk (two p q p' q') fr) compt false := by
  intro c y hc l _ he
  rw [only hc he.frees, holder hc]
  refine ⟨fun s _ => ?_, value_lt ?_⟩
  · show lev p' q' s 0 ≤ lev p q s 0
    simpa [lev] using hh
  · show ∑ s : Fin 3, ∑ b : Fin 5, id (lev p q s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev p' q' s b)
    rw [lev_sum, lev_sum]; simp only [id]; linarith

end Curb

theorem curb_alike_model (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    FreedomTest (mk (two 1 0 0 2) fr) compt false ∧
      OrderOfDecision (mk (two 1 0 0 2) fr) id {false, true} compt t = {false, true} := by
  have hF := lowers (p := 1) (q := 0) (p' := 0) (q' := 2) (by norm_num) (by norm_num) compt
  have hs : Alike (mk (two 1 0 0 2) fr) false true := fun s x => by
    rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
  refine ⟨passes hF, ((curb_alike hs freed (iff_of_true (rights _) (rights _))).2 (Or.inr hF)).1 ?_⟩
  rw [floor_two.1, floor_two.2]
  constructor <;> rintro ⟨-, -, h⟩ <;> exact ⟨by linarith, by linarith, h⟩

theorem curb_keeps_model (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    ¬ FreedomTest (mk (two 3 0 0 2) fr) compt false ∧
      OrderOfDecision (mk (two 3 0 0 2) fr) id {false, true} compt t = {true} := by
  have hF : FreeingKeeps (mk (two 3 0 0 2) fr) false := by
    refine ⟨(0 : Fin 5), (), bound, true, Set.mem_univ _, lift, (value_lt ?_).mono fun T hT => hT.le⟩
    show ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev 3 0 s b)
    rw [lev_sum, lev_sum]; norm_num
  have hs : Alike (mk (two 3 0 0 2) fr) false true := fun s x => by
    rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
  refine ⟨fails hF, ((curb_alike hs freed (iff_of_true (rights _) (rights _))).1 (Or.inr hF)).1 ?_⟩
  rw [floor_two.1, floor_two.2]
  by_cases h : t ≤ 0
  · exact Or.inl ⟨by linarith, h, h⟩
  · exact Or.inr fun h' => h h'.2.2

theorem curb_spares_model (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk (two 1 (-2) 0 0) fr) id {false, true} compt t = {false} := by
  have hF := lowers (p := 1) (q := -2) (p' := 0) (q' := 0) (by norm_num) (by norm_num) compt
  have hs : Spares (mk (two 1 (-2) 0 0) fr) false true := by
    refine ⟨fun s x => ?_, (0 : Fin 3), (1 : Fin 5), ?_⟩
    · rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
    · rw [suffering_eq, suffering_eq]; norm_num [two, lev]
  have hfl : Floor (mk (two 1 (-2) 0 0) fr) t false ∨ ¬ Floor (mk (two 1 (-2) 0 0) fr) t true := by
    rw [floor_two.1, floor_two.2]
    by_cases h : t ≤ 0
    · exact Or.inl ⟨h, h, h⟩
    · exact Or.inr fun h' => h h'.2.2
  have hR : RightsTest (mk (two 1 (-2) 0 0) fr) false ↔ RightsTest (mk (two 1 (-2) 0 0) fr) true :=
    iff_of_true (rights _) (rights _)
  have hx := not_excused_of_passes (passes hF) bound lift (Set.mem_univ _)
  have := ((curb_passes (t := t) bound lift (Set.mem_univ _) freed hR (Or.inr hF)).1 hs.superior).1 hfl
  exact ((curb_spares hs freed hR (Or.inl hx)).2 (Or.inr hF)).1 hfl

theorem curb_freer_spares_model (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk (two 0 0 (-1) 4) fr) id {false, true} compt t = {true} := by
  have hs : Spares (mk (two 0 0 (-1) 4) fr) true false := by
    refine ⟨fun s x => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩
    · rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
    · rw [suffering_eq, suffering_eq]; norm_num [two, lev]
  refine (curb_freer_spares hs freed (iff_of_true (rights _) (rights _)) (not_prefers chooser_below ?_)).1 ?_
  · show ∑ s : Fin 3, ∑ b : Fin 5, below (lev (-1) 4 s b) <
      ∑ s : Fin 3, ∑ b : Fin 5, below (lev 0 0 s b)
    rw [lev_sum, lev_sum]; norm_num [below]
  · rw [floor_two.1, floor_two.2]
    by_cases h : t ≤ 0
    · exact Or.inl ⟨h, h, h⟩
    · exact Or.inr fun h' => h h'.2.2

example (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (mk (two 1 (-2) 0 0) fr) id {false, true} compt 1 = {false} := by
  have hF := lowers (p := 1) (q := -2) (p' := 0) (q' := 0) (by norm_num) (by norm_num) compt
  refine ((ban_two_readings (t := 1) (Or.inr hF) freed (iff_of_true (rights _) (rights _)) ?_).2 ?_
    (Or.inl (not_excused_of_passes (passes hF) bound lift (Set.mem_univ _)))).2 ?_
  · rw [floor_two.2]; norm_num
  · refine ⟨fun s x => ?_, (0 : Fin 3), (1 : Fin 5), ?_⟩
    · rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
    · rw [suffering_eq, suffering_eq]; norm_num [two, lev]
  · rw [floor_two.1]; norm_num

example (compt : Fin 3 → Fin 5 → Prop) :
    StruckLift.FreedomTestS (mk (two 1 0 0 2) fr) compt false ∧ FreedomTest (mk (two 1 0 0 2) fr) compt false :=
  struck_passes fun c y hc l hl he => by
    have h := lowers (p := 1) (q := 0) (p' := 0) (q' := 2) (by norm_num) (by norm_num) compt (0 : Fin 5) () bound true
      (Set.mem_univ _) lift
    rw [only hc he.frees, holder hc]; exact h

def three (v : ℝ) (l : Fin 3) : Fin 3 → Fin 5 → ℝ := if l = 0 then lev 0 2 else if l = 1 then lev 1 0 else lev v 0

def fr3 (l : Fin 3) (b : Fin 5) : Prop := b = 0 → l ≠ 0

section TwoLifts

variable {v : ℝ}

theorem lift3 {l : Fin 3} (hl : l ≠ 0) : ExactLift (mk (three v) fr3) 0 (0 : Fin 5) () l :=
  ⟨fun _ => hl, fun _ _ hn => iff_of_true (fun h => absurd ⟨h, rfl⟩ hn) fun h => absurd ⟨h, rfl⟩ hn, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem bound3 : ¬ (mk (three v) fr3).free 0 (0 : Fin 5) () := fun h => h rfl rfl

theorem two_lifts (hv : 0 ≤ v) (compt : Fin 3 → Fin 5 → Prop) :
    (∀ s, (mk (three v) fr3).welfare 0 s (0 : Fin 5) ≤ (mk (three v) fr3).welfare 1 s (0 : Fin 5)) ∧
      (∀ᶠ T in atTop, (mk (three v) fr3).value T id 1 < (mk (three v) fr3).value T id 0) ∧
      (v ≠ 1 → ¬ ProvisionsComplete (mk (three v) fr3)) ∧
      (FreedomTest (mk (three v) fr3) compt 0 ↔ v < 2) ∧ (v < 2 → FreeingLowers (mk (three v) fr3) compt 0) := by
  have h1 : ∑ s : Fin 3, ∑ b : Fin 5, three v 1 s b < ∑ s : Fin 3, ∑ b : Fin 5, three v 0 s b := by
    show ∑ s : Fin 3, ∑ b : Fin 5, id (lev 1 0 s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b)
    rw [lev_sum, lev_sum]; norm_num
  have low : v < 2 → FreeingLowers (mk (three v) fr3) compt 0 := by
    intro h2 c y hc l _ he
    have hc0 : c = (0 : Fin 5) := by
      by_contra hn; exact hc fun e => absurd e hn
    subst hc0
    have hl : l ≠ 0 := he.frees rfl
    have hl' : l = 1 ∨ l = 2 := (show ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = 2 by decide) l hl
    rcases hl' with rfl | rfl
    · refine ⟨fun s _ => ?_, value_lt h1⟩
      show lev 0 2 s 0 ≤ lev 1 0 s 0
      norm_num [lev]
    · refine ⟨fun s _ => ?_, value_lt ?_⟩
      · show lev 0 2 s 0 ≤ lev v 0 s 0
        simpa [lev] using hv
      · show ∑ s : Fin 3, ∑ b : Fin 5, id (lev v 0 s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b)
        rw [lev_sum, lev_sum]; simp only [id]; linarith
  refine ⟨fun s => ?_, value_lt h1, fun hne hP => ?_, ⟨fun h => ?_, fun h => passes (low h)⟩, low⟩
  · show lev 0 2 s 0 ≤ lev 1 0 s 0
    norm_num [lev]
  · have e := ExactLift.welfare_eq _ hP (Set.mem_univ _) (Set.mem_univ _) (lift3 (v := v) (l := 2) (by decide))
      (lift3 (l := 1) (by decide))
    have e0 : lev v 0 (0 : Fin 3) 0 = lev 1 0 (0 : Fin 3) 0 := congrFun (congrFun e (0 : Fin 3)) (0 : Fin 5)
    exact hne (by simpa [lev] using e0)
  · by_contra h2
    refine fails ⟨(0 : Fin 5), (), bound3, (2 : Fin 3), Set.mem_univ _, lift3 (by decide), Eventually.of_forall fun T => ?_⟩ h
    rw [SmallTable.value_eq, SmallTable.value_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b) ≤ ∑ s : Fin 3, ∑ b : Fin 5, id (lev v 0 s b)
    rw [lev_sum, lev_sum]; simp only [id]; linarith [not_lt.1 h2]

example (compt : Fin 3 → Fin 5 → Prop) :
    ¬ FreedomTest (mk (three 3) fr3) compt 0 ∧
      ¬ ProvisionsComplete (mk (three (3 / 2)) fr3) ∧ FreedomTest (mk (three (3 / 2)) fr3) compt 0 :=
  ⟨fun h => absurd ((two_lifts (by norm_num) compt).2.2.2.1.1 h) (by norm_num),
    (two_lifts (by norm_num) compt).2.2.1 (by norm_num), (two_lifts (by norm_num) compt).2.2.2.1.2 (by norm_num)⟩

end TwoLifts

example (compt : Fin 3 → Fin 5 → Prop) (k : Fin 3) (hk : k ≠ 0) :
    WeighedFreedomStrict (mk (three (3 / 2)) fr3) compt (fun _ _ _ => k) 0 := by
  have h : ∀ p x, ¬ (mk (three (3 / 2)) fr3).free 0 p x → ExactLift (mk (three (3 / 2)) fr3) 0 p x k := by
    intro p x hx
    have hp : p = (0 : Fin 5) := by
      by_contra hn; exact hx fun e => absurd e hn
    subst hp; exact lift3 hk
  exact (freedomTest_iff_every_pick (lift₀ := fun _ _ _ => k) fun p x hx _ => h p x hx).1
    ((two_lifts (by norm_num) compt).2.2.2.1.2 (by norm_num)) _ fun p x hx _ => h p x hx

example (p q p' q' : ℝ) : Alike (mk (two p q p' q')) true false ↔
    ∀ (s : Fin 3) (b : Fin 5), max (-(two p q p' q' true s b)) 0 = max (-(two p q p' q' false s b)) 0 :=
  alike_iff_of_deprivation (C := mk (two p q p' q')) (g := two p q p' q') (d := fun _ _ _ => 0)
    (σ := fun y => max (-y) 0) (θ := 0)
    ⟨fun _ _ _ => (zero_add _).symm, fun _ _ h => max_le_max (neg_le_neg h) le_rfl,
      fun _ hy => max_eq_right (neg_nonpos.2 hy)⟩ fun _ _ => rfl

example : ∀ l, (VSuperior (mk (two 1 3 2 2)) l true ↔ VSuperior (mk (two 1 3 2 2)) l false) ∧
    (SuperiorP (mk (two 1 3 2 2)) (negS _ l) (negS _ true) ↔ SuperiorP (mk (two 1 3 2 2)) (negS _ l) (negS _ false)) := by
  have hs : Alike (mk (two 1 3 2 2)) true false := fun s x => by
    rw [suffering_eq, suffering_eq]; fin_cases x <;> norm_num [two, lev]
  exact (alike_same_verdict hs fun _ _ => Iff.rfl).2

example (compt : Fin 3 → Fin 5 → Prop) : FreedomTest (mk (two 1 0 0 2) fr) compt false := by
  refine passes_of_only (b := true) (fun p x hx l _ he => only hx he.frees) (fun p x hx s _ => ?_) (value_lt ?_)
  · rw [holder hx]
    show lev 0 2 s 0 ≤ lev 1 0 s 0
    norm_num [lev]
  · show ∑ s : Fin 3, ∑ b : Fin 5, id (lev 1 0 s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b)
    rw [lev_sum, lev_sum]; norm_num

open GroupLift.Example (freeE)

def sep (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l.1 then 1 else 0) else if b = 1 then (if l.2 then 1 else 0)
  else if b = 2 then (if l.1 then -2 else 0) else if b = 3 then (if l.2 then -2 else 0) else 0

theorem sep_sum (l : Bool × Bool) : ∑ s : Fin 3, ∑ b : Fin 5, sep l s b =
    -3 * ((if l.1 then 1 else 0) + if l.2 then 1 else 0) := by
  obtain ⟨x, y⟩ := l
  cases x <;> cases y <;> simp only [Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num [sep]

theorem separate_model (compt : Fin 3 → Fin 5 → Prop) : FreedomTest (mk sep freeE) compt (false, false) := by
  have hchange : ∀ (l : Bool × Bool) (T : ℕ), GroupLift.change (mk sep freeE) T (false, false) l =
      -3 * ((if l.1 then 1 else 0) + if l.2 then 1 else 0) := fun l T => by
    unfold GroupLift.change; rw [SmallTable.value_eq, SmallTable.value_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, sep l s b - ∑ s : Fin 3, ∑ b : Fin 5, sep (false, false) s b = _
    rw [sep_sum, sep_sum]; norm_num
  refine (separate_iff (C := mk sep freeE) (lF := (true, true)) (I := (Finset.univ : Finset (Fin 2)))
    (p := fun i => if i = 0 then (0 : Fin 5) else (1 : Fin 5)) (x := fun _ => ())
    (L := fun i => if i = 0 then (true, false) else (false, true))
    (K := fun i => if i = 0 then ({0, 2} : Set (Fin 5)) else ({1, 3} : Set (Fin 5))) (δ := fun _ => -3)
    ⟨?_, ?_, ?_, ?_⟩ ⟨0, Finset.mem_univ _⟩ ?_ ?_ (fun _ _ => Set.mem_univ _) ?_).2
    (Eventually.of_forall fun T => ?_)
  · intro i _ j _ c hi hj
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hi hj; fin_cases c <;> simp)
  · intro i _ s c hc
    show sep _ s c = sep _ s c
    revert hc; fin_cases i <;> fin_cases c <;> simp [sep, Fin.ext_iff]
  · intro i _ s c hc
    show sep _ s c = sep _ s c
    revert hc; fin_cases i <;> fin_cases c <;> simp [sep, Fin.ext_iff]
  · intro s c hc
    show sep _ s c = sep _ s c
    have h0 := hc 0 (Finset.mem_univ _)
    have h1 := hc 1 (Finset.mem_univ _)
    revert h0 h1; fin_cases c <;> simp [sep, Fin.ext_iff]
  · intro i _
    fin_cases i
    · exact not_free_zero false
    · exact not_free_one false
  · intro i _
    fin_cases i
    · exact lift_zero false
    · exact lift_one false
  · intro c y hc l _ he
    have key : (c = 0 ∧ l = (true, false)) ∨ (c = 1 ∧ l = (false, true)) := by
      obtain ⟨l1, l2⟩ := l
      rcases curtailed hc with ⟨h, -⟩ | ⟨h, -⟩ <;> subst h
      · have e1 : l1 = true := he.frees.1 rfl
        have e2 : l2 = false := by
          by_contra hn
          exact not_free_one false ((he.free_else (1 : Fin 5) () fun h => absurd h.1 (by decide)).1
            ⟨fun h => absurd h (by decide), fun _ => by simpa using hn⟩)
        exact Or.inl ⟨rfl, by rw [e1, e2]⟩
      · have e2 : l2 = true := he.frees.2 rfl
        have e1 : l1 = false := by
          by_contra hn
          exact not_free_zero false ((he.free_else (0 : Fin 5) () fun h => absurd h.1 (by decide)).1
            ⟨fun _ => by simpa using hn, fun h => absurd h (by decide)⟩)
        exact Or.inr ⟨rfl, by rw [e1, e2]⟩
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun s _ => ?_, Eventually.of_forall fun T => by rw [hchange]; norm_num⟩
      show sep _ s 0 ≤ sep _ s 0
      norm_num [sep]
    · refine ⟨fun s _ => ?_, Eventually.of_forall fun T => by rw [hchange]; norm_num⟩
      show sep _ s 1 ≤ sep _ s 1
      norm_num [sep]
  · have := hchange (true, true) T
    unfold GroupLift.change at this
    norm_num at this
    linarith

end Lex.BareStepOneModels
