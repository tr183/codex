import Lex.ForceOnTheEvidence
import Lex.GoodsAndPain
import Lex.ShareOfTheUnfree

namespace Lex.ThreeClassesOfCases

open Finset Contract FiniteLots GoodsAndPain ForceOnTheEvidence Account
open ForceFormula (shot)
open OrderInForce (Family)
open MinCascade
open Lex.Checks.TwoOffices (world)

noncomputable abbrev rape : ℝ := 561 / 17791

noncomputable def D (u : ℝ) : Account (Fin 3) where
  w := fun _ => 1
  q := ![95 / 100, 90 / 100, 80 / 100]
  A := fun _ => rape
  f := fun _ => shot
  h := fun _ => shot
  u := fun _ => u
  r := fun _ => 0
  b := fun _ => shot

def cl : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

def kind : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

def who : Fin 3 → Fin 5 := ![1, 2, 3]

noncomputable def pr (u : ℝ) : Fin 9 → ℝ :=
  ![95 / 100 * (1 - u), 95 / 100 * u, 5 / 100, 90 / 100 * (1 - u), 90 / 100 * u, 10 / 100, 80 / 100 * (1 - u), 80 / 100 * u, 20 / 100]

noncomputable def loss (S : Finset (Fin 3)) (s : Fin 9) (b : Fin 5) : ℝ :=
  if b = 4 then 1 else if cl s ∈ S then (if b = 0 ∧ kind s ≠ 0 then shot else 0) else (if b = who (cl s) ∧ kind s ≠ 2 then rape else 0)

theorem loss_mem (S : Finset (Fin 3)) (s : Fin 9) (b : Fin 5) : 0 ≤ loss S s b ∧ loss S s b ≤ 1 := by
  unfold loss
  split_ifs <;> norm_num [shot]

noncomputable abbrev table (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : Table (Finset (Fin 3)) 7 where
  pr := pr u
  pr_pos := fun s => by fin_cases s <;> simp [pr] <;> linarith
  g := fun S s b => 1 - 1 / 2 * loss S s b
  g_nonneg := fun S s b => by linarith [(loss_mem S s b).2]
  p := fun S s b => 1 / 2 * loss S s b
  p_nonneg := fun S s b => by linarith [(loss_mem S s b).1]
  fr := fun S b => ∀ i, b = who i → i ∈ S

variable {u : ℝ} (h0 : 0 < u) (h1 : u < 1)

noncomputable abbrev con : Contract world := mk (table u h0 h1)

theorem level (S : Finset (Fin 3)) (s : Fin 9) (b : Fin 5) : (con h0 h1).welfare S s b = 1 - loss S s b := by
  show _ - _ = _
  ring

theorem pain (S : Finset (Fin 3)) (s : Fin 9) (b : Fin 5) : negS (con h0 h1) S s b = 0 - 1 / 2 * loss S s b := by
  show -_ = _
  ring

theorem sum_nine (f : Fin 9 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

theorem lots_welfare (S S' : Finset (Fin 3)) : OnLots (con h0 h1) ((con h0 h1).welfare S) ((con h0 h1).welfare S') (univ ×ˢ (univ : Finset (Fin 4))) (D u).wt ((D u).lv 1 S) ((D u).lv 1 S') := by
  refine ⟨fun _ => 1, fun _ φ => (9 - 265 / 100 * u) * φ 1 + 3 * φ 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq, sum_classes, Fin.sum_univ_three, sum_nine]
    simp only [Fin.sum_univ_five]
  · by_cases a : (0 : Fin 3) ∈ S <;> by_cases b : (1 : Fin 3) ∈ S <;> by_cases d : (2 : Fin 3) ∈ S <;> simp [loss, cl, kind, who, pr, D, a, b, d] <;> ring
  · by_cases a : (0 : Fin 3) ∈ S' <;> by_cases b : (1 : Fin 3) ∈ S' <;> by_cases d : (2 : Fin 3) ∈ S' <;> simp [loss, cl, kind, who, pr, D, a, b, d] <;> ring

theorem lots_pain (S S' : Finset (Fin 3)) : OnLots (con h0 h1) (negS (con h0 h1) S) (negS (con h0 h1) S') (univ ×ˢ (univ : Finset (Fin 4))) (D u).wt (((D u).scale (1 / 2)).lv 0 S) (((D u).scale (1 / 2)).lv 0 S') := by
  refine ⟨fun _ => 1, fun _ φ => (9 - 265 / 100 * u) * φ 0 + 3 * φ (-(1 / 2)), Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq]
    show _ = 1 * ∑ p ∈ univ ×ˢ (univ : Finset (Fin 4)), ((D u).scale (1 / 2)).wt p * φ (((D u).scale (1 / 2)).lv 0 _ p) + _
    rw [sum_classes, Fin.sum_univ_three, sum_nine]
    simp only [pain, Fin.sum_univ_five]
  · by_cases a : (0 : Fin 3) ∈ S <;> by_cases b : (1 : Fin 3) ∈ S <;> by_cases d : (2 : Fin 3) ∈ S <;> simp [loss, cl, kind, who, pr, D, scale, a, b, d] <;> ring_nf
  · by_cases a : (0 : Fin 3) ∈ S' <;> by_cases b : (1 : Fin 3) ∈ S' <;> by_cases d : (2 : Fin 3) ∈ S' <;> simp [loss, cl, kind, who, pr, D, scale, a, b, d] <;> ring_nf

theorem net_eq (i : Fin 3) : (D u).net i = (![95 / 100, 90 / 100, 80 / 100] : Fin 3 → ℝ) i * rape - ((1 - (![95 / 100, 90 / 100, 80 / 100] : Fin 3 → ℝ) i) * shot + (![95 / 100, 90 / 100, 80 / 100] : Fin 3 → ℝ) i * u * shot) := by
  unfold net worth
  simp [D]

theorem first_enough (h : u ≤ 1 / 20) : 0 < (D u).net 0 := by
  rw [net_eq]; simp only [Matrix.cons_val_zero]; norm_num [shot]; linarith

theorem second_enough : 0 < (D (1 / 1000)).net 1 := by
  rw [net_eq]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num [shot]

theorem second_short : (D (1 / 20)).net 1 < 0 := by
  rw [net_eq]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num [shot]

theorem third_short (h : 0 < u) : (D u).net 2 < 0 := by
  rw [net_eq]; simp only [Matrix.cons_val]; norm_num [shot]; linarith

theorem fits : (D (1 / 1000)).Fits univ {0, 1} := fun i _ => by
  fin_cases i
  · exact ⟨fun _ => by simp, fun _ => (first_enough (by norm_num)).le⟩
  · exact ⟨fun _ => by simp, fun _ => second_enough.le⟩
  · exact ⟨fun h => absurd h (not_lt.2 (third_short (by norm_num)).le), fun h => absurd h (by decide)⟩

theorem fits_high : (D (1 / 20)).Fits univ {0} := fun i _ => by
  fin_cases i
  · exact ⟨fun _ => by simp, fun _ => (first_enough le_rfl).le⟩
  · exact ⟨fun h => absurd h (not_lt.2 second_short.le), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (not_lt.2 (third_short (by norm_num)).le), fun h => absurd h (by decide)⟩

variable {compt : Fin 9 → Fin 5 → Prop}

theorem who_inj : ∀ i j, who i = who j → i = j := by decide

theorem who_not_last : ∀ i, who i ≠ 4 ∧ who i ≠ 0 := by decide

theorem lift_insert (S : Finset (Fin 3)) (i : Fin 3) : ExactLift (con h0 h1) S (who i) () (insert i S) :=
  lift (table u h0 h1) (l := S) (l' := insert i S) (b := who i) (fun j e => by rw [← who_inj i j e]; exact mem_insert_self i S)
    (fun c hc => forall₂_congr fun j e => ⟨fun h => (mem_insert.1 h).resolve_left fun e' => hc (by rw [e, e']), mem_insert_of_mem⟩) _

theorem passes_set {S : Finset (Fin 3)} (hS : ∀ i, i ∉ S → (D u).net i < 0) : FreedomTest (con h0 h1) compt S := by
  refine ShareOfTheUnfree.passes_of (D := D u) (I := univ) (E := S) (y := 1) (fun i _ => hS i) (fun _ _ => one_pos) (Z := Set.univ) (fun _ z hz => absurd (Set.mem_univ z) hz) fun b₀ z _ hz L _ hL => ?_
  change Finset (Fin 3) at L
  change Fin 5 at b₀
  have hz' : ¬ ∀ i, b₀ = who i → i ∈ S := hz
  push Not at hz'
  obtain ⟨i, rfl, hiS⟩ := hz'
  have hf : ∀ j, who i = who j → j ∈ L := hL.frees
  have hiL : i ∈ L := hf i rfl
  refine ⟨fun s => ?_, L, lots_welfare _ _ _ _, fun j _ hj => ?_, i, mem_univ _, hiL, hiS⟩
  · rw [level, level]
    change Fin 9 at s
    have e : loss L s (who i) = 0 := by
      unfold loss
      rw [ite_eq_right (who_not_last i).1]
      split_ifs with a b b
      · exact absurd b.1 (who_not_last i).2
      · rfl
      · exact absurd hiL (by rw [who_inj _ _ b.1]; exact a)
      · rfl
    linarith [(loss_mem S s (who i)).1]
  · have hji : who j ≠ who i := fun e => hiS (by rw [← who_inj _ _ e]; exact hj)
    have := (hL.free_else (who j) () fun e => hji e.1).2 fun k e => by rw [← who_inj _ _ e]; exact hj
    exact this j rfl

noncomputable def share (θ : Bool) : ℝ := if θ then 1 / 20 else 1 / 1000

theorem share_pos (θ : Bool) : 0 < share θ := by cases θ <;> norm_num [share]
theorem share_lt (θ : Bool) : share θ < 1 := by cases θ <;> norm_num [share]
theorem share_low (θ : Bool) : share false ≤ share θ := by cases θ <;> norm_num [share]

noncomputable def fam : Family world (Finset (Fin 3)) Bool := ⟨fun θ => con (share_pos θ) (share_lt θ), fun _ S => S, Set.univ⟩

theorem setting : ShareOfTheUnfree.Setting fam Set.univ (D 0) (fun θ _ => share θ) univ (fun S => S) (fun _ => 1) (1 / 2) where
  hc := by norm_num
  wel := fun θ _ S _ S' _ => lots_welfare (share_pos θ) (share_lt θ) S S'
  suf := fun θ _ S _ S' _ => lots_pain (share_pos θ) (share_lt θ) S S'
  rights := fun _ _ _ _ _ _ _ => rights _ _

theorem floor_same {t : ℝ} {S S' : Finset (Fin 3)} (h : fam.FloorAll Set.univ t S) : fam.FloorAll Set.univ t S' := fun θ _ s b => by
  have h4 : t ≤ (con (share_pos θ) (share_lt θ)).welfare S (0 : Fin 9) (4 : Fin 5) := h θ (Set.mem_univ θ) (0 : Fin 9) (4 : Fin 5)
  rw [level, show loss S 0 4 = 1 from ite_eq_left rfl, sub_self] at h4
  refine h4.trans ?_
  change Fin 9 at s
  change Fin 5 at b
  show 0 ≤ (con (share_pos θ) (share_lt θ)).welfare S' s b
  rw [level]
  linarith [(loss_mem S' s b).2]

theorem clear (θ : Bool) : ∀ i ∈ (univ : Finset (Fin 3)), 0 < (D 0).w i ∧ ((D 0).withShare fun _ => share θ).net i ≠ 0 := fun i _ => by
  refine ⟨one_pos, ?_⟩
  change (D (share θ)).net i ≠ 0
  cases θ
  · fin_cases i
    · exact (first_enough (by norm_num [share])).ne'
    · exact second_enough.ne'
    · exact (third_short (share_pos false)).ne
  · fin_cases i
    · exact (first_enough (by norm_num [share])).ne'
    · exact second_short.ne
    · exact (third_short (share_pos true)).ne

theorem passes (θ : Bool) : FreedomTest (fam.C θ) compt (fam.law θ {0, 1}) :=
  passes_set (share_pos θ) (share_lt θ) fun i hi => by
    have h : i = 2 := (by decide : ∀ i : Fin 3, i ∉ ({0, 1} : Finset (Fin 3)) → i = 2) i hi
    subst h
    exact third_short (share_pos θ)

theorem omits {S : Finset (Fin 3)} {i : Fin 3} (hi : i ∈ ({0, 1} : Finset (Fin 3))) (hS : i ∉ S) : ¬ FreedomTest (fam.C false) compt (fam.law false S) := by
  refine ShareOfTheUnfree.omission_fails (D := D (share false)) (I := univ) (S := S) (y := 1) (i := i) one_pos ?_ (b₀ := who i) (z := ()) (L := (insert i S : Finset (Fin 3))) (fun h => hS (h i rfl)) (lift_insert _ _ S i) (Set.mem_univ _) (lots_welfare _ _ _ _)
  rcases mem_insert.1 hi with rfl | h
  · exact first_enough (by norm_num [share])
  · rw [mem_singleton.1 h]; exact second_enough

theorem ground : (∀ θ ∈ (Set.univ : Set Bool), ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ share θ ∧ share false ≤ share θ) ∧ (∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ (D 0).q i ∧ (D 0).q i ≤ 1) ∧
    (∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ (D 0).r i) ∧ ∀ i ∈ (univ : Finset (Fin 3)), 0 < (D 0).A i ∧ (D 0).A i ≤ (D 0).f i ∧ (D 0).A i ≤ (D 0).h i ∧ (D 0).A i ≤ (D 0).b i := by
  refine ⟨fun θ _ _ _ => ⟨(share_pos θ).le, share_low θ⟩, fun i _ => ?_, fun _ _ => le_rfl, fun i _ => ?_⟩
  · fin_cases i <;> norm_num [D]
  · norm_num [D, shot]

theorem only_law {t : ℝ} :
    fam.order Set.univ (fun _ => False) (fun l => ∀ θ, FreedomTest (fam.C θ) compt (fam.law θ l)) (fam.RightsAll Set.univ fun _ => False) (fam.FloorAll Set.univ t) = {({0, 1} : Finset (Fin 3))} :=
  setting.only_low (Set.mem_univ _) (θ₁ := false) (Set.mem_univ _) fits (clear false) ground.1 ground.2.1 ground.2.2.1 ground.2.2.2 (fun _ _ h => Finset.ext fun i => h i (mem_univ i))
    passes (fun _ _ _ _ h1 h2 H => omits h1 h2 (H false)) fun _ _ => floor_same

theorem kept_any_suffering (Su Ri Fl : Finset (Fin 3) → Prop) :
    ({0, 1} : Finset (Fin 3)) ∈ undom (List.ofFn ![Su, fun l => ∀ θ, FreedomTest (fam.C θ) compt (fam.law θ l), Ri, Fl]) (fam.J Set.univ fun _ => False) :=
  setting.low_kept (Set.mem_univ _) (θ₁ := false) (Set.mem_univ _) fits (clear false) ground.1 ground.2.1 ground.2.2.1 ground.2.2.2 (fun _ _ h => Finset.ext fun i => h i (mem_univ i))
    passes (fun _ _ _ _ h1 h2 H => omits h1 h2 (H false)) Su Ri Fl

theorem kept_presumed {t : ℝ} :
    fam.order Set.univ (fun _ => False) (fun l => FreedomTest (fam.C false) compt (fam.law false l)) (fam.RightsAll Set.univ fun _ => False) (fam.FloorAll Set.univ t) = {({0, 1} : Finset (Fin 3))} :=
  setting.only_low (Set.mem_univ _) (θ₁ := false) (Set.mem_univ _) fits (clear false) ground.1 ground.2.1 ground.2.2.1 ground.2.2.2 (fun _ _ h => Finset.ext fun i => h i (mem_univ i))
    (passes false) (fun _ _ _ _ h1 h2 H => omits h1 h2 H) fun _ _ => floor_same

theorem passes_high : FreedomTest (fam.C true) compt (fam.law true {0}) :=
  passes_set (share_pos true) (share_lt true) fun i hi => by
    have h : i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i ∉ ({0} : Finset (Fin 3)) → i = 1 ∨ i = 2) i hi
    rcases h with rfl | rfl
    · exact second_short
    · exact third_short (share_pos true)

theorem strict_too {t : ℝ} : ∀ S ∈ ({{0, 1}, {0}} : Set (Finset (Fin 3))),
    S ∈ fam.order Set.univ (fun _ => False) (fun l => ∃ θ, FreedomTest (fam.C θ) compt (fam.law θ l)) (fam.RightsAll Set.univ fun _ => False) (fam.FloorAll Set.univ t) := by
  rintro S (rfl | rfl)
  · exact setting.kept_if_fits (Set.mem_univ _) (θ₁ := false) (Set.mem_univ _) fits (clear false) ⟨false, passes false⟩ fun _ _ => floor_same
  · exact setting.kept_if_fits (Set.mem_univ _) (θ₁ := true) (Set.mem_univ _) fits_high (clear true) ⟨true, passes_high⟩ fun _ _ => floor_same

abbrev Law2 := Finset (Fin 3) × Bool

def used (l : Law2) : Finset (Fin 3) := if l.2 then l.1.erase 1 else l.1

noncomputable abbrev priced (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : Table Law2 7 where
  pr := pr u
  pr_pos := (table u h0 h1).pr_pos
  g := fun l s b => 1 - 1 / 2 * loss (used l) s b
  g_nonneg := fun l => (table u h0 h1).g_nonneg (used l)
  p := fun l s b => 1 / 2 * loss (used l) s b
  p_nonneg := fun l => (table u h0 h1).p_nonneg (used l)
  fr := fun l b => ∀ i, b = who i → i ∈ l.1

def plain : Law2 := ({0, 1}, false)
def dear : Law2 := ({0, 1}, true)

noncomputable def fam2 : Family world Law2 Bool := ⟨fun θ => mk (priced (share θ) (share_pos θ) (share_lt θ)), fun _ l => l, {plain, dear}⟩

theorem used_eq : used plain = {0, 1} ∧ used dear = {0} := by decide

theorem setting2 : ShareOfTheUnfree.Setting fam2 Set.univ (D 0) (fun θ _ => share θ) univ used (fun _ => 1) (1 / 2) where
  hc := by norm_num
  wel := fun θ _ l _ l' _ => lots_welfare (share_pos θ) (share_lt θ) (used l) (used l')
  suf := fun θ _ l _ l' _ => lots_pain (share_pos θ) (share_lt θ) (used l) (used l')
  rights := fun _ _ _ _ _ _ _ => rights _ _

theorem floor_same2 {t : ℝ} {l l' : Law2} (h : fam2.FloorAll Set.univ t l) : fam2.FloorAll Set.univ t l' := fun θ hθ s b =>
  floor_same (S := used l) (S' := used l') (fun θ hθ s b => h θ hθ s b) θ hθ s b

theorem sums (θ : Bool) : (D (share θ)).net 2 < 0 ∧ (D (share θ)).net 1 + (D (share θ)).net 2 < 0 ∧ (D (share θ)).net 2 < (D (share θ)).net 1 := by
  have h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 20 → (D u).net 2 < 0 ∧ (D u).net 1 + (D u).net 2 < 0 ∧ (D u).net 2 < (D u).net 1 := fun u h0 h1 => by
    rw [net_eq, net_eq]
    simp only [Matrix.cons_val]
    norm_num [shot]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  exact h _ (share_pos θ).le (by cases θ <;> norm_num [share])

theorem both_pass (p θ : Bool) : FreedomTest (fam2.C θ) compt (fam2.law θ (({0, 1} : Finset (Fin 3)), p)) := by
  intro b₀ z hz L _ hL
  change Law2 at L
  change Fin 5 at b₀
  have key : ∀ b : Fin 5, ¬ (∀ i, b = who i → i ∈ ({0, 1} : Finset (Fin 3))) → b = 3 := by decide
  obtain rfl := key b₀ hz
  have hf : ∀ i, (3 : Fin 5) = who i → i ∈ L.1 := hL.frees
  have h2 : (2 : Fin 3) ∈ L.1 := hf 2 rfl
  have h01 : ∀ j : Fin 3, j ≠ 2 → j ∈ L.1 := fun j hj => by
    refine (hL.free_else (who j) () fun e => hj (who_inj j 2 e.1)).2 (fun k e => ?_) j rfl
    rw [← who_inj _ _ e]
    exact (by decide : ∀ j : Fin 3, j ≠ 2 → j ∈ ({0, 1} : Finset (Fin 3))) j hj
  have hL1 : L.1 = univ := eq_univ_iff_forall.2 fun j => by
    by_cases h : j = 2
    · rw [h]; exact h2
    · exact h01 j h
  obtain ⟨S, q⟩ := L
  change S = univ at hL1
  subst hL1
  have h3 : (2 : Fin 3) ∈ used (univ, q) := by cases q <;> decide
  have e : judged (fam2.C θ) compt (fam2.law θ (({0, 1} : Finset (Fin 3)), p)) (univ, q) 3 = (fam2.C θ).welfare (univ, q) := by
    funext s c
    unfold judged
    split_ifs with h
    · rw [h.1]
      refine max_eq_left ?_
      change Fin 9 at s
      show 1 - 1 / 2 * loss (used (({0, 1} : Finset (Fin 3)), p)) s 3 - 1 / 2 * loss (used (({0, 1} : Finset (Fin 3)), p)) s 3 ≤ 1 - 1 / 2 * loss (used (univ, q)) s 3 - 1 / 2 * loss (used (univ, q)) s 3
      have h4 : loss (used (univ, q)) s 3 = 0 := by
        fin_cases s <;> simp [loss, cl, kind, who, h3]
      rw [h4]
      linarith [(loss_mem (used (({0, 1} : Finset (Fin 3)), p)) s 3).1]
    · rfl
  rw [e]
  refine total_lt (lots_welfare (share_pos θ) (share_lt θ) (used (({0, 1} : Finset (Fin 3)), p)) (used (univ, q))) ?_
  show (D (share θ)).total univ 1 _ < (D (share θ)).total univ 1 _
  rw [total_eq (S := used (univ, q)), total_eq (S := used (({0, 1} : Finset (Fin 3)), p))]
  refine add_lt_add_right ?_ _
  have hw : ∀ i, (D (share θ)).w i = 1 := fun _ => rfl
  obtain ⟨s1, s2, s3⟩ := sums θ
  unfold gain
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hw, one_mul]
  cases p <;> cases q <;> simp [used] <;> linarith

theorem price_beside {t : ℝ} : ∀ l ∈ ({plain, dear} : Set Law2),
    l ∈ fam2.order Set.univ (fun _ => False) (fun l => ∀ θ, FreedomTest (fam2.C θ) compt (fam2.law θ l)) (fam2.RightsAll Set.univ fun _ => False) (fam2.FloorAll Set.univ t) := by
  rintro l (rfl | rfl)
  · exact setting2.kept_if_fits (Or.inl rfl) (θ₁ := false) (Set.mem_univ _) (by rw [used_eq.1]; exact fits) (clear false) (fun θ => both_pass false θ) fun _ _ => floor_same2
  · exact setting2.kept_if_fits (Or.inr rfl) (θ₁ := true) (Set.mem_univ _) (by rw [used_eq.2]; exact fits_high) (clear true) (fun θ => both_pass true θ) fun _ _ => floor_same2

def SufferingEach (l : Law2) : Prop := ∀ θ, ∀ l' ∈ fam2.J Set.univ fun _ => False, SuperiorP (fam2.C θ) (negS (fam2.C θ) (fam2.law θ l')) (negS (fam2.C θ) (fam2.law θ l)) → (fam2.C θ).Prefers (fam2.law θ l) (fam2.law θ l')

theorem inJ (l : Law2) (h : l ∈ ({plain, dear} : Set Law2)) : l ∈ fam2.J Set.univ fun _ => False := by
  rcases h with rfl | rfl
  · exact ⟨Or.inl rfl, fun l hl => (setting2.unbeaten (Or.inl rfl) (θ₁ := false) (Set.mem_univ _) (by rw [used_eq.1]; exact fits) (clear false) hl).1⟩
  · exact ⟨Or.inr rfl, fun l hl => (setting2.unbeaten (Or.inr rfl) (θ₁ := true) (Set.mem_univ _) (by rw [used_eq.2]; exact fits_high) (clear true) hl).1⟩

theorem plain_fails : ¬ SufferingEach plain := fun h => by
  have hsup : SuperiorP (fam2.C true) (negS (fam2.C true) (fam2.law true dear)) (negS (fam2.C true) (fam2.law true plain)) := by
    refine (superiorP_iff (lots_pain (share_pos true) (share_lt true) (used dear) (used plain))).2 ?_
    rw [used_eq.1, used_eq.2]
    have g := ground
    have hf : ((D (share true)).scale (1 / 2)).Fits univ {0} := fun i hi => by
      have e : ((D (share true)).scale (1 / 2)).net i = 1 / 2 * (D (share true)).net i := by
        unfold net worth scale; ring
      rw [e]
      have : (0 < (D (share true)).net i → i ∈ ({0} : Finset (Fin 3))) ∧ (i ∈ ({0} : Finset (Fin 3)) → 0 ≤ (D (share true)).net i) := fits_high i hi
      exact ⟨fun h => this.1 (by linarith), fun h => by have := this.2 h; show 0 ≤ 1 / 2 * (D (share true)).net i; exact mul_nonneg (by norm_num) this⟩
    refine ⟨over_wider hf (fun i _ hi => by simp at hi ⊢; exact Or.inl hi) (fun _ _ => zero_le_one) (fun i hi => g.2.1 i hi) (fun _ _ => (share_pos true).le) (fun _ _ => le_rfl) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_),
      id, chooser_id, ?_⟩
    · show 0 < 1 / 2 * rape; norm_num
    · show 1 / 2 * rape ≤ 1 / 2 * shot; norm_num [shot]
    · show 1 / 2 * rape ≤ 1 / 2 * shot; norm_num [shot]
    · show 1 / 2 * rape ≤ 1 / 2 * shot; norm_num [shot]
    · show ((D (share true)).scale (1 / 2)).total univ 0 _ < ((D (share true)).scale (1 / 2)).total univ 0 _
      rw [scale_total, scale_total]
      refine mul_lt_mul_of_pos_left ?_ (by norm_num)
      exact best_strict fits_high (fun _ _ => zero_le_one) (mem_univ 1) one_pos (Or.inr ⟨second_short, by decide⟩)
  have hp := h true dear (inJ dear (Or.inr rfl)) hsup
  have hm := (prefersP_iff (lots_welfare (share_pos true) (share_lt true) (used plain) (used dear))).1 hp id chooser_id
  rw [used_eq.1, used_eq.2] at hm
  exact absurd hm (not_le.2 (best_strict (y := 1) fits_high (fun _ _ => zero_le_one) (mem_univ 1) one_pos (Or.inr ⟨second_short, by decide⟩)))

theorem dear_passes : SufferingEach dear := fun θ l' hl' hs => by
  have hs' := (superiorP_iff (lots_pain (share_pos θ) (share_lt θ) (used l') (used dear))).1 hs
  rcases hl'.1 with rfl | rfl
  · exfalso
    rw [used_eq.1, used_eq.2] at hs'
    have := hs'.1 _ (chooser_min (-(1 / 2 * rape)))
    have e : ∀ S : Finset (Fin 3), ∑ p ∈ univ ×ˢ (univ : Finset (Fin 4)), (D (share θ)).wt p * min (((D (share θ)).scale (1 / 2)).lv 0 S p) (-(1 / 2 * rape)) = _ := fun S =>
      ((D (share θ)).scale (1 / 2)).sum_classes (fun x => min x (-(1 / 2 * rape))) univ S 0
    rw [e, e, Fin.sum_univ_three, Fin.sum_univ_three] at this
    simp [scale, D] at this
    have hu := share_pos θ
    norm_num [shot] at this
    linarith
  · exact absurd hs' not_sup_self

theorem price_alone {t : ℝ} :
    undom (List.ofFn ![SufferingEach, fun l => ∀ θ, FreedomTest (fam2.C θ) compt (fam2.law θ l), fam2.RightsAll Set.univ fun _ => False, fam2.FloorAll Set.univ t]) (fam2.J Set.univ fun _ => False) = {dear} := by
  have hJ : (fam2.J Set.univ fun _ => False) = {dear, plain} := Set.ext fun l => ⟨fun h => h.1.symm, fun h => inJ l h.symm⟩
  rw [hJ]
  refine (undom_ahead _ (List.mem_ofFn.2 ⟨0, rfl⟩) dear_passes plain_fails).2 fun P hP hPl => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
  fin_cases i
  · exact dear_passes
  · exact fun θ => both_pass true θ
  · exact setting2.rightsAll (Or.inl rfl) (Or.inr rfl) hPl
  · exact floor_same2 hPl

end Lex.ThreeClassesOfCases
