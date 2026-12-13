/-
Lex.ConstGaps: results for open points of Chapter 1 (the constitution). Every result is in the general axiom system
(`Contract`, every increasing concave chooser) or is a model; models show the hypotheses are not vacuous.

1. Animal protection over the whole menu and through the cascade (Article 9g(2)). Where every eligible law that leaves
   animals without a protection has a protective version that relieves, for every being in every state, at least the
   concern it costs, and more for some (premise AW), on a finite menu some protective law is justified, no law without
   the protection is, and every law the cascade admits protects (`protection_justified_over_menu`,
   `cascade_protects`).
2. A panel against a single checker whose stops are not nested (Article 25(4)). Where the act either passes, giving
   every being one outcome, or is stopped, giving it another, and the two checks cost the same, the panel is superior
   to the single checker exactly when the act passes with smaller chance under it, for every chooser, nested or not
   (`panel_superior_iff`); at equal chances neither is (`panel_tie`).
3. The trustee's veto reviewed by a fallible court (Article 20(4)): a model of `Representation.ReviewedShape` whose
   court errs in some state and is right in another (`Models.reviewed_model`).
4. The declassification office under G3 (Article 15d): Lex.Checks' two-office model lifted to its G3 form, in which
   every actor is bad with chance one third; the independent declassifier is superior there and the law without it is
   not justified (`Models.declassifier_model_G3`).
-/
import Lex.HumansOnly
import Lex.ConstPremises
import Lex.NationalSecurity
import Lex.ThreeActorsII

open Finset Filter

namespace Lex.ConstGaps

/-! ## 1. Animal protection over the whole menu and through the cascade (Article 9g(2)) -/

section Animals

variable {W : World} {C : Contract W}

/-- **Premise AW at every unprotected law.** Every feasible law `l` that leaves animals without the protection
(`unprot l`) has a feasible protective version `lift l`, which costs each being `cost l s b` and relieves its concern
by `concern l s b` (`HumansOnly.AnimalConcern`), the relief at least the cost for every being in every state and more
for some. -/
def ProtectsEverywhere (C : Contract W) (unprot : C.Law → Prop) (lift : C.Law → C.Law)
    (cost concern : C.Law → C.State → W.Being → ℝ) : Prop :=
  ∀ l ∈ C.feasible, unprot l → lift l ∈ C.feasible ∧ HumansOnly.AnimalConcern C (lift l) l (cost l) (concern l) ∧
    (∀ s b, cost l s b ≤ concern l s b) ∧ ∃ s b, cost l s b < concern l s b

/-- **No justified law leaves animals without the protection** (every chooser; Article 9g(2)), under premise AW at
every unprotected law. -/
theorem justified_protects {unprot : C.Law → Prop} {lift : C.Law → C.Law}
    {cost concern : C.Law → C.State → W.Being → ℝ} (h : ProtectsEverywhere C unprot lift cost concern)
    {l : C.Law} (hl : C.Justified l) : ¬ unprot l := by
  intro hu
  obtain ⟨hlift, hAW, hle, hlt⟩ := h l hl.1 hu
  exact HumansOnly.AnimalConcern.unprotected_rejected hAW hlift hle hlt hl

/-- **A protective law is justified over the whole menu** (every chooser; Article 9g(2)). On a finite nonempty menu,
under premise AW at every unprotected law, some law is justified, and every justified law protects. The comparison with
the lift alone (`HumansOnly.AnimalConcern.superior`) does not give this: here every eligible law is compared. It does
not say which protective law, nor at what level: that is the legislature's choice among the justified laws. -/
theorem protection_justified_over_menu (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ProtectsEverywhere C unprot lift cost concern) :
    (∃ l, C.Justified l ∧ ¬ unprot l) ∧ ∀ l, C.Justified l → ¬ unprot l := by
  obtain ⟨l, hl⟩ := Contract.exists_justified hfin hne
  exact ⟨⟨l, hl, justified_protects h hl⟩, fun _ hl' => justified_protects h hl'⟩

/-- **Through the cascade** (Article 9g(2) with Article 23): on a finite nonempty menu, under premise AW at every
unprotected law, the cascade admits some law, and every law it admits protects. -/
theorem cascade_protects (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (I : Institutions C)
    (t : ℝ) {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ProtectsEverywhere C unprot lift cost concern) :
    (Contract.Cascade C I t).Nonempty ∧ ∀ l ∈ Contract.Cascade C I t, ¬ unprot l :=
  ⟨Contract.cascade_nonempty I t hfin hne, fun _ hl => justified_protects h (Contract.cascade_justified hl)⟩

end Animals

/-! ## 2. A panel against a single checker, stops not nested (Article 25(4)) -/

section Panel

variable {W : World} {C : Contract W}

/-- **A panel against a single checker, nested or not** (every chooser, exact; Article 25(4)). Under the single checker
`lS` the act passes in the states `ES`, under the panel `lP` in the states `EP`; neither set need contain the other.
Where the act passes every being gets `x b`, where it is stopped (or not attempted) `y b`, the same under both laws
(the two checks cost the same), and passing is a loss for some being and a gain for none. Then the panel is superior
to the single checker exactly when the act passes with smaller chance under it. -/
theorem panel_superior_iff {lS lP : C.Law} {ES EP : C.State → Prop} {x y : W.Being → ℝ}
    (hS : ConstPremises.TwoOutcome C lS ES x y) (hP : ConstPremises.TwoOutcome C lP EP x y)
    (hxy : ∀ b, x b ≤ y b) (hlt : ∃ b, x b < y b) :
    C.Superior lP lS ↔ ConstPremises.evMass C EP < ConstPremises.evMass C ES := by
  refine ConstPremises.superior_iff_twoOutcome hS hP (fun φ hφ => Eventually.of_forall fun T => ?_) ?_
  · exact sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le
      (sub_nonpos.2 (hφ.1 (hxy b)))
  · obtain ⟨b₀, hb₀⟩ := hlt
    refine ⟨id, chooser_id, (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
    refine sum_neg' (fun b _ => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le (sub_nonpos.2 (hxy b)))
      ⟨b₀, W.mem_upto.2 hT, mul_neg_of_pos_of_neg (C.chance_pos b₀) (sub_neg.2 hb₀)⟩

/-- **At equal chances neither is superior** (Article 25(4)). -/
theorem panel_tie {lS lP : C.Law} {ES EP : C.State → Prop} {x y : W.Being → ℝ}
    (hS : ConstPremises.TwoOutcome C lS ES x y) (hP : ConstPremises.TwoOutcome C lP EP x y)
    (hxy : ∀ b, x b ≤ y b) (hlt : ∃ b, x b < y b) (heq : ConstPremises.evMass C EP = ConstPremises.evMass C ES) :
    ¬ C.Superior lP lS ∧ ¬ C.Superior lS lP := by
  rw [panel_superior_iff hS hP hxy hlt, panel_superior_iff hP hS hxy hlt, heq]
  exact ⟨lt_irrefl _, lt_irrefl _⟩

end Panel

/-! ## 3, 4. Models -/

namespace Models

open Lex.Representation Lex.Representation.Models

open Classical in
/-- Welfare in model R: the voters (beings 0 and 1) at 3 in both states; the represented beings at 0 in state 1 (the
trustee bad, and the court errs) and at 1 in state 0 (the trustee good, and the court right). -/
noncomputable def welfareR (s : Fin 2) (b : Fin 5) : ℝ :=
  if Voter worldA () b then 3 else (if s = 1 then 0 else 1)

theorem welfareR_bounds (s : Fin 2) (b : Fin 5) : 0 ≤ welfareR s b ∧ welfareR s b ≤ 4 := by
  unfold welfareR; split_ifs <;> norm_num

/-- Model R's spec: model A's world, chances and sides, one law. -/
noncomputable abbrev specR : Spec worldA where
  Law := Unit
  feasible := Set.univ
  welfare _ := welfareR
  K := 0
  M := 5 * 4
  low _ s b := by linarith [(welfareR_bounds s b).1]
  room _ s p n := by
    have := room_fin (W := worldA) (fun b => welfareR s b + 0) (B := 4)
      (fun b => by linarith [(welfareR_bounds s b).1]) (fun b => by linarith [(welfareR_bounds s b).2]) p n
    simpa using this
  M_nonneg := by norm_num
  side := sideA
  sides := (specA 0 le_rfl).sides
  chance := chanceA
  chance_pos := (specA 0 le_rfl).chance_pos
  standing := chanceA
  standing_split := (specA 0 le_rfl).standing_split
  copies_equal := (specA 0 le_rfl).copies_equal
  persons_equal := (specA 0 le_rfl).persons_equal
  animal_lower := (specA 0 le_rfl).animal_lower

/-- **The trustee's veto reviewed by a fallible court: a model** (Article 20(4)). In model A's world (two voters, a
child, a dolphin, a later individual; the trustee, being 1, bad in state 1), with model A's parameters, the law of
model R is the checked veto reviewed by a court that errs exactly in state 1: there the bad trustee's obstruction of
the voters' benefit stands, and the represented beings bear the harmful proposal it let through. The court is right in
state 0, where the trustee is good, as `reviewed_vs_majority` asks. So the premise `ReviewedShape` is consistent with a
court that errs. -/
theorem reviewed_model :
    ReviewedShape specR.contract (Voter worldA ()) 1 (fun s => s = 1) (pA 0 le_rfl) () ∧
      (∃ s, specR.contract.bad s 1 ∧ s = 1) ∧ (∃ s, ¬ specR.contract.bad s 1 ∧ ¬ s = 1) := by
  have hbad : ∀ s : Fin 2, specR.contract.bad s 1 ↔ s = 1 := by
    intro s
    show (worldA.actor 1 ∧ sideA 1 = s) ↔ s = 1
    constructor
    · rintro ⟨-, h⟩; rw [← h]; decide
    · rintro rfl; exact ⟨by decide, by decide⟩
  refine ⟨fun s b => ?_, ⟨1, (hbad 1).2 rfl, rfl⟩, ⟨0, fun h => absurd ((hbad 0).1 h) (by decide), by decide⟩⟩
  show welfareR s b = _
  have hs1 : sideA 1 = 1 := by decide
  fin_cases s
  · by_cases hv : Voter worldA () b <;> simp [welfareR, hv, hs1, pA]; norm_num
  · by_cases hv : Voter worldA () b <;> simp [welfareR, hv, hs1, pA]; norm_num

open Checks.TwoOffices in
/-- In Lex.Checks' two-office model every actor is bad in two of the four states: chance one half. -/
theorem cm_half (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) :
    ∀ b, world.actor b → 2 * (cm H c hH hc r).pBad b = ∑ s ∈ (cm H c hH hc r).states, (cm H c hH hc r).prob s := by
  intro b _
  simp only [Contract.pBad, Finset.sum_filter]
  fin_cases b <;> simp [badT, Fintype.sum_prod_type] <;> norm_cast

open Checks.TwoOffices in
/-- Lex.Checks' two-office model (harm 4, cost 1/2 borne by the taxpayer) in its G3 form (`ThreeActorsII.g3`). -/
noncomputable abbrev declassG3 : Contract (ThreeActorsII.ext world) :=
  ThreeActorsII.g3 (cm 4 (1 / 2) (by norm_num) (by norm_num) false)
    (cm_half 4 (1 / 2) (by norm_num) (by norm_num) false) 0 rfl (false, false)

/-- **The independent declassifier under G3** (Article 15d). Lex.Checks' two-office model, in which every actor is bad
with chance one half, lifted to its G3 form (a third of the states with a bystander bad in place of the model's actors,
so each actor is bad with chance one third). There G3 holds, the law with the independent declassification office is
superior to the law without it (every chooser weakly, the utilitarian strictly), and the law without it is not
justified. -/
theorem declassifier_model_G3 :
    BadMinority declassG3 ∧ declassG3.Superior (true, false) (false, false) ∧
      ¬ declassG3.Justified (false, false) := by
  have hsup : declassG3.Superior (true, false) (false, false) :=
    (ThreeActorsII.g3_superior_iff _ _ _ _ _ _ _).2 NationalSecurity.Models.declassifier_model
  exact ⟨ThreeActorsII.g3_badMinority _ _ _ _ _, hsup, fun hj => hj.2 _ (Set.mem_univ _) hsup⟩

end Models

end Lex.ConstGaps
