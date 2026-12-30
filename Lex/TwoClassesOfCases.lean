import Lex.ForceOnTheEvidence
import Lex.GoodsAndPain

namespace Lex.TwoClassesOfCases

open Finset Contract FiniteLots GoodsAndPain ForceOnTheEvidence Account
open ForceFormula (shot)
open OrderOnForce (kept)
open Lex.Checks.TwoOffices (world)

noncomputable abbrev rape : ℝ := 561 / 17791

noncomputable def D (u : ℝ) : Account (Fin 2) where
  w := fun _ => 1
  q := ![95 / 100, 90 / 100]
  A := fun _ => rape
  f := fun _ => shot
  h := fun _ => shot
  u := fun _ => u
  r := fun _ => 0
  b := fun _ => 0

def cl : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

def who : Fin 2 → Fin 5 := ![1, 2]

noncomputable def pr (u : ℝ) : Fin 6 → ℝ := ![95 / 100 * (1 - u), 95 / 100 * u, 5 / 100, 90 / 100 * (1 - u), 90 / 100 * u, 10 / 100]

noncomputable def loss (S : Finset (Fin 2)) (s : Fin 6) (b : Fin 5) : ℝ :=
  if cl s ∈ S then (if b = 0 ∧ s ≠ 0 ∧ s ≠ 3 then shot else 0) else (if b = who (cl s) ∧ s ≠ 2 ∧ s ≠ 5 then rape else 0)

theorem loss_mem (S : Finset (Fin 2)) (s : Fin 6) (b : Fin 5) : 0 ≤ loss S s b ∧ loss S s b ≤ 1 := by
  unfold loss
  split_ifs <;> norm_num [shot]

noncomputable abbrev table (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : Table (Finset (Fin 2)) 4 where
  pr := pr u
  pr_pos := fun s => by fin_cases s <;> simp [pr] <;> linarith
  g := fun S s b => 1 - 1 / 2 * loss S s b
  g_nonneg := fun S s b => by linarith [(loss_mem S s b).2]
  p := fun S s b => 1 / 2 * loss S s b
  p_nonneg := fun S s b => by linarith [(loss_mem S s b).1]
  fr := fun S b => (b = 1 → 0 ∈ S) ∧ (b = 2 → 1 ∈ S)

variable {u : ℝ} (h0 : 0 < u) (h1 : u < 1)

noncomputable abbrev con : Contract world := mk (table u h0 h1)

theorem level (S : Finset (Fin 2)) (s : Fin 6) (b : Fin 5) : (con h0 h1).welfare S s b = 1 - loss S s b := by
  show _ - _ = _
  ring

theorem pain (S : Finset (Fin 2)) (s : Fin 6) (b : Fin 5) : negS (con h0 h1) S s b = 0 - 1 / 2 * loss S s b := by
  show -_ = _
  ring

theorem lots_welfare (S S' : Finset (Fin 2)) : OnLots (con h0 h1) ((con h0 h1).welfare S) ((con h0 h1).welfare S') (univ ×ˢ (univ : Finset (Fin 4))) (D u).wt ((D u).lv 1 S) ((D u).lv 1 S') := by
  refine ⟨fun _ => 1, fun _ φ => (8 - 185 / 100 * u) * φ 1, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq, sum_classes, Fin.sum_univ_two, Fin.sum_univ_six]
    simp only [Fin.sum_univ_five]
  · by_cases a : (0 : Fin 2) ∈ S <;> by_cases b : (1 : Fin 2) ∈ S <;> simp [loss, cl, who, pr, D, a, b] <;> ring
  · by_cases a : (0 : Fin 2) ∈ S' <;> by_cases b : (1 : Fin 2) ∈ S' <;> simp [loss, cl, who, pr, D, a, b] <;> ring

theorem lots_pain (S S' : Finset (Fin 2)) : OnLots (con h0 h1) (negS (con h0 h1) S) (negS (con h0 h1) S') (univ ×ˢ (univ : Finset (Fin 4))) (D u).wt (((D u).scale (1 / 2)).lv 0 S) (((D u).scale (1 / 2)).lv 0 S') := by
  refine ⟨fun _ => 1, fun _ φ => (8 - 185 / 100 * u) * φ 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq]
    show _ = 1 * ∑ p ∈ univ ×ˢ (univ : Finset (Fin 4)), ((D u).scale (1 / 2)).wt p * φ (((D u).scale (1 / 2)).lv 0 _ p) + _
    rw [sum_classes, Fin.sum_univ_two, Fin.sum_univ_six]
    simp only [pain, Fin.sum_univ_five]
  · by_cases a : (0 : Fin 2) ∈ S <;> by_cases b : (1 : Fin 2) ∈ S <;> simp [loss, cl, who, pr, D, scale, a, b] <;> ring
  · by_cases a : (0 : Fin 2) ∈ S' <;> by_cases b : (1 : Fin 2) ∈ S' <;> simp [loss, cl, who, pr, D, scale, a, b] <;> ring

theorem case : Case (con h0 h1) ({0} : Finset (Fin 2)) (∅ : Finset (Fin 2)) (D u) univ {0} 1 (1 / 2) where
  hR := Set.mem_univ _
  hB := Set.mem_univ _
  hc := by norm_num
  wel := lots_welfare h0 h1 _ _
  suf := lots_pain h0 h1 _ _
  rights := iff_of_true (rights _ _) (rights _ _)

theorem first_enough (h : u ≤ 1 / 20) : 0 < (D u).net 0 := by
  unfold net worth
  simp only [D, Matrix.cons_val_zero]
  norm_num [shot]
  linarith

theorem second_short : (D (1 / 20)).net 1 < 0 := by
  unfold net worth
  simp only [D, Matrix.cons_val_one]
  norm_num [shot]

theorem second_enough : 0 < (D (1 / 1000)).net 1 := by
  unfold net worth
  simp only [D, Matrix.cons_val_one]
  norm_num [shot]

theorem fits : (D (1 / 20)).Fits univ {0} := fun i _ => by
  fin_cases i
  · exact ⟨fun _ => mem_singleton_self _, fun _ => (first_enough le_rfl).le⟩
  · exact ⟨fun h => absurd h (not_lt.2 second_short.le), fun h => absurd h (by decide)⟩

theorem none_fits_both (E : Finset (Fin 2)) : ¬ ((D (1 / 1000)).Fits univ E ∧ (D (1 / 20)).Fits univ E) :=
  fun h => absurd ((h.2 1 (mem_univ _)).2 ((h.1 1 (mem_univ _)).1 second_enough)) (not_le.2 second_short)

variable {compt : Fin 6 → Fin 5 → Prop}

theorem lift_first : ExactLift (con h0 h1) (∅ : Finset (Fin 2)) (1 : Fin 5) () ({0} : Finset (Fin 2)) := by
  refine lift (table u h0 h1) (l := (∅ : Finset (Fin 2))) (l' := ({0} : Finset (Fin 2))) (b := (1 : Fin 5)) ⟨fun _ => mem_singleton_self _, fun h => absurd h (by decide)⟩ (fun c hc => ?_) _
  simp [hc]

theorem lift_second : ExactLift (con h0 h1) ({0} : Finset (Fin 2)) (2 : Fin 5) () (univ : Finset (Fin 2)) := by
  refine lift (table u h0 h1) (l := ({0} : Finset (Fin 2))) (l' := (univ : Finset (Fin 2))) (b := (2 : Fin 5)) ⟨fun h => absurd h (by decide), fun _ => mem_univ _⟩ (fun c hc => ?_) _
  simp [hc]

theorem ban_fails (h : u ≤ 1 / 20) : ¬ FreedomTest (con h0 h1) compt (∅ : Finset (Fin 2)) := by
  refine ForceOnTheEvidence.ban_fails (b₀ := (1 : Fin 5)) (z := ()) (D := D u) (I := univ) (E := {0}) (y := 1) (fun h => absurd (h.1 rfl) (notMem_empty _)) (lift_first h0 h1) (Set.mem_univ _) ?_ (lots_welfare h0 h1 _ _)
  unfold gain
  rw [Fin.sum_univ_two, ite_eq_left (mem_singleton_self _), ite_eq_right (by decide), add_zero]
  exact mul_nonneg zero_le_one (first_enough h).le

theorem passes : FreedomTest (con (u := 1 / 20) (by norm_num) (by norm_num)) compt ({0} : Finset (Fin 2)) := by
  refine fits_passes (D := D (1 / 20)) (I := univ) (E := {0}) (y := 1) fits (fun _ _ => zero_le_one) (Z := Set.univ) (fun _ z hz => absurd (Set.mem_univ z) hz) fun b₀ z _ hz L _ hL => ?_
  change Finset (Fin 2) at L
  change Fin 5 at b₀
  have hb : b₀ = 2 := by
    by_contra hb
    exact hz ⟨fun _ => mem_singleton_self _, fun h => absurd h hb⟩
  subst hb
  have hf : (((2 : Fin 5) = 1 → 0 ∈ L) ∧ ((2 : Fin 5) = 2 → 1 ∈ L)) := hL.frees
  refine ⟨fun s => ?_, L, lots_welfare _ _ _ _, 1, mem_univ _, hf.2 rfl, one_pos, second_short⟩
  rw [level, level]
  change Fin 6 at s
  have e : ∀ s : Fin 6, loss L s 2 ≤ loss {0} s 2 := fun s => by
    have := hf.2 rfl
    fin_cases s <;> simp [loss, cl, who, this] <;> norm_num
  linarith [e s]

theorem kept_one {t : ℝ} (hn : ¬ (Floor (con (u := 1 / 20) (by norm_num) (by norm_num)) t (∅ : Finset (Fin 2)) ∧ ¬ Floor (con (u := 1 / 20) (by norm_num) (by norm_num)) t ({0} : Finset (Fin 2)))) :
    kept (con (u := 1 / 20) (by norm_num) (by norm_num)) compt t ({0} : Finset (Fin 2)) (∅ : Finset (Fin 2)) = {({0} : Finset (Fin 2))} :=
  (kept_on_evidence (case _ _) (fits.gain_pos (fun _ _ => zero_le_one) ⟨0, mem_univ _, one_pos, first_enough le_rfl⟩) passes (ban_fails _ _ le_rfl)).2 hn

theorem fails_at_low_share : ¬ FreedomTest (con (u := 1 / 1000) (by norm_num) (by norm_num)) compt ({0} : Finset (Fin 2)) := by
  refine PairModels.freedom_fail (p := (2 : Fin 5)) (x := ()) (b := (univ : Finset (Fin 2))) (fun h => absurd (h.2 rfl) (by decide)) (lift_second _ _) (Set.mem_univ _) (total_le (lots_welfare _ _ _ _) ?_)
  show (D (1 / 1000)).total univ 1 {0} ≤ (D (1 / 1000)).total univ 1 univ
  rw [total_eq (S := {0}), total_eq (S := univ)]
  refine add_le_add_right ?_ _
  unfold gain
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ite_eq_left (mem_singleton_self _), ite_eq_right (by decide), ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  exact add_le_add_right (mul_nonneg zero_le_one second_enough.le) _

noncomputable def share (θ : Bool) : ℝ := if θ then 1 / 20 else 1 / 1000

theorem share_pos (θ : Bool) : 0 < share θ := by cases θ <;> norm_num [share]
theorem share_lt (θ : Bool) : share θ < 1 := by cases θ <;> norm_num [share]
theorem share_le (θ : Bool) : share θ ≤ 1 / 20 := by cases θ <;> norm_num [share]

noncomputable def fam : OrderInForce.Family world (Finset (Fin 2)) Bool := ⟨fun θ => con (share_pos θ) (share_lt θ), fun _ S => S, {{0}, ∅}⟩

theorem kept_two {t : ℝ} (hn : ¬ (fam.FloorAll Set.univ t ∅ ∧ ¬ fam.FloorAll Set.univ t {0})) :
    fam.order Set.univ (fun _ => False) (fun l => ∃ θ ∈ (Set.univ : Set Bool), FreedomTest (fam.C θ) compt (fam.law θ l)) (fam.RightsAll Set.univ fun _ => False) (fam.FloorAll Set.univ t) = {({0} : Finset (Fin 2))} :=
  (kept_at_highest_share (M := fam) (A := Set.univ) (compt := fun _ => compt) (D := D 0) (u := fun θ _ => share θ) (I := univ) (E := {0}) (y := fun _ => 1) (c := 1 / 2) rfl
    (fun θ _ => case (share_pos θ) (share_lt θ)) (θ₁ := true) (Set.mem_univ _) fits (fun _ _ => zero_le_one) ⟨0, mem_univ _, one_pos, first_enough le_rfl⟩ passes
    fun θ _ => ban_fails (share_pos θ) (share_lt θ) (share_le θ)).2 hn

theorem neither_in_both : ∀ l ∈ fam.F, ¬ ∀ θ, FreedomTest (fam.C θ) compt (fam.law θ l) := fun l hl h => by
  rcases hl with rfl | hl
  · exact fails_at_low_share (h false)
  · rw [Set.mem_singleton_iff.1 hl] at h
    exact ban_fails (share_pos true) (share_lt true) (share_le true) (h true)

end Lex.TwoClassesOfCases
