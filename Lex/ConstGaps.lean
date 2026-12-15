import Lex.HumansOnly
import Lex.ConstPremises
import Lex.NationalSecurity
import Lex.ThreeActorsII

open Finset Filter

namespace Lex.ConstGaps

section Animals

variable {W : World} {C : Contract W}

def ProtectsEverywhere (C : Contract W) (unprot : C.Law → Prop) (lift : C.Law → C.Law)
    (cost concern : C.Law → C.State → W.Being → ℝ) : Prop :=
  ∀ l ∈ C.feasible, unprot l → lift l ∈ C.feasible ∧ HumansOnly.AnimalConcern C (lift l) l (cost l) (concern l) ∧
    (∀ s b, cost l s b ≤ concern l s b) ∧ ∃ s b, cost l s b < concern l s b

theorem justified_protects {unprot : C.Law → Prop} {lift : C.Law → C.Law}
    {cost concern : C.Law → C.State → W.Being → ℝ} (h : ProtectsEverywhere C unprot lift cost concern)
    {l : C.Law} (hl : C.Justified l) : ¬ unprot l := by
  intro hu
  obtain ⟨hlift, hAW, hle, hlt⟩ := h l hl.1 hu
  exact HumansOnly.AnimalConcern.unprotected_rejected hAW hlift hle hlt hl

theorem protection_justified_over_menu (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ProtectsEverywhere C unprot lift cost concern) :
    (∃ l, C.Justified l ∧ ¬ unprot l) ∧ ∀ l, C.Justified l → ¬ unprot l := by
  obtain ⟨l, hl⟩ := Contract.exists_justified hfin hne
  exact ⟨⟨l, hl, justified_protects h hl⟩, fun _ hl' => justified_protects h hl'⟩

theorem cascade_protects (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (I : Institutions C)
    (t : ℝ) {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ProtectsEverywhere C unprot lift cost concern) :
    (Contract.Cascade C I t).Nonempty ∧ ∀ l ∈ Contract.Cascade C I t, ¬ unprot l :=
  ⟨Contract.cascade_nonempty I t hfin hne, fun _ hl => justified_protects h (Contract.cascade_justified hl)⟩

end Animals

section Panel

variable {W : World} {C : Contract W}

theorem panel_superior_iff {lS lP : C.Law} {ES EP : C.State → Prop} {x y : W.Being → ℝ}
    (hS : ConstPremises.TwoOutcome C lS ES x y) (hP : ConstPremises.TwoOutcome C lP EP x y)
    (hxy : ∀ b, x b ≤ y b) (hlt : ∃ b, x b < y b) :
    C.Superior lP lS ↔ ConstPremises.evMass C EP < ConstPremises.evMass C ES := by
  refine ConstPremises.superior_iff_twoOutcome hS hP (Eventually.of_forall fun T φ hφ => ?_) ?_
  · exact sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le
      (sub_nonpos.2 (hφ.1 (hxy b)))
  · obtain ⟨b₀, hb₀⟩ := hlt
    refine ⟨id, chooser_id, (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
    refine sum_neg' (fun b _ => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le (sub_nonpos.2 (hxy b)))
      ⟨b₀, W.mem_upto.2 hT, mul_neg_of_pos_of_neg (C.chance_pos b₀) (sub_neg.2 hb₀)⟩

theorem panel_tie {lS lP : C.Law} {ES EP : C.State → Prop} {x y : W.Being → ℝ}
    (hS : ConstPremises.TwoOutcome C lS ES x y) (hP : ConstPremises.TwoOutcome C lP EP x y)
    (hxy : ∀ b, x b ≤ y b) (hlt : ∃ b, x b < y b) (heq : ConstPremises.evMass C EP = ConstPremises.evMass C ES) :
    ¬ C.Superior lP lS ∧ ¬ C.Superior lS lP := by
  rw [panel_superior_iff hS hP hxy hlt, panel_superior_iff hP hS hxy hlt, heq]
  exact ⟨lt_irrefl _, lt_irrefl _⟩

end Panel

namespace Models

open Lex.Representation Lex.Representation.Models

open Classical in

noncomputable def welfareR (s : Fin 2) (b : Fin 5) : ℝ :=
  if Voter worldA () b then 3 else (if s = 1 then 0 else 1)

theorem welfareR_bounds (s : Fin 2) (b : Fin 5) : 0 ≤ welfareR s b ∧ welfareR s b ≤ 4 := by
  unfold welfareR; split_ifs <;> norm_num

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

theorem cm_half (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) :
    ∀ b, world.actor b → 2 * (cm H c hH hc r).pBad b = ∑ s ∈ (cm H c hH hc r).states, (cm H c hH hc r).prob s := by
  intro b _
  simp only [Contract.pBad, Finset.sum_filter]
  fin_cases b <;> simp [badT, Fintype.sum_prod_type] <;> norm_cast

open Checks.TwoOffices in

noncomputable abbrev declassG3 : Contract (ThreeActorsII.ext world) :=
  ThreeActorsII.g3 (cm 4 (1 / 2) (by norm_num) (by norm_num) false)
    (cm_half 4 (1 / 2) (by norm_num) (by norm_num) false) 0 rfl (false, false)

theorem declassifier_model_G3 :
    BadMinority declassG3 ∧ declassG3.Superior (true, false) (false, false) ∧
      ¬ declassG3.Justified (false, false) := by
  have hsup : declassG3.Superior (true, false) (false, false) :=
    (ThreeActorsII.g3_superior_iff _ _ _ _ _ _ _).2 NationalSecurity.Models.declassifier_model
  exact ⟨ThreeActorsII.g3_badMinority _ _ _ _ _, hsup, fun hj => hj.2 _ (Set.mem_univ _) hsup⟩

end Models

end Lex.ConstGaps
