import Lex.DeepSplitOrder

open Filter

namespace Lex.DeepSplitOrder.KillingModel

open Contract MinCascade OrdinalSuffering Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wKill (D h : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -h else 0) else (if b = 2 then 0 else -D)

noncomputable abbrev killC (D h : ℝ) : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit (wKill D h) (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)

theorem killing_banded {D h : ℝ} (hD : 0 < D) (h1 : D < h) :
    Banded (killC (kd := kd) (hna := hna) D h) true false (-D) 0 := by
  intro s b
  change (wKill D h true s b < wKill D h false s b → wKill D h true s b ≤ -D ∧ wKill D h false s b ≤ 0) ∧
    (wKill D h false s b < wKill D h true s b → -D ≤ wKill D h false s b ∧ 0 ≤ wKill D h true s b)
  by_cases hb : b = 2 <;> simp only [wKill, hb, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> intro <;> constructor <;> linarith

theorem killing_deepest {D h : ℝ} (h1 : D < h) (hD : 0 < D) :
    RuleResidues.DeepestLoss (killC (kd := kd) (hna := hna) D h) true false (-D) := by
  refine ⟨((0 : Fin 3), ()), (2 : Fin 3), ?_, ?_⟩
  · change wKill D h true ((0 : Fin 3), ()) 2 < -D
    simp only [wKill, ↓reduceIte]; linarith
  · change wKill D h true ((0 : Fin 3), ()) 2 < wKill D h false ((0 : Fin 3), ()) 2
    simp only [wKill, Bool.false_eq_true, ↓reduceIte]; linarith

theorem killing_net_pos {D h : ℝ} (h2 : h < 2 * D) :
    ∀ᶠ T in atTop, 0 < netGain (killC (kd := kd) (hna := hna) D h) true false T :=
  Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton, wKill, id]
    norm_num
    linarith

theorem killing_exactLift (D h : ℝ) :
    ExactLift (killC (kd := kd) (hna := hna) D h) false 0 () true where
  frees := Or.inl rfl
  free_else c y hc := by
    have hc0 : c ≠ 0 := fun e => hc ⟨e, rfl⟩
    change (true = true ∨ c ≠ 0) ↔ (false = true ∨ c ≠ 0)
    exact iff_of_true (Or.inl rfl) (Or.inr hc0)
  holds_eq _ _ := Iff.rfl
  checks_eq _ _ := Iff.rfl
  needs_eq _ := rfl
  assigned_eq _ := rfl
  inForce_eq _ := Iff.rfl

theorem killing_kept_both {D h : ℝ} (hD : 0 < D) (h1 : D < h) (h2 : h < 2 * D)
    {compt : (killC (kd := kd) (hna := hna) D h).State → (Worlds.pers 3 kd hna).Being → Prop} :
    OrderOfDecision (killC (kd := kd) (hna := hna) D h) id {false, true} compt (-D) = {false, true} := by
  have hx : ¬ (killC (kd := kd) (hna := hna) D h).free false 0 () := by
    change ¬ (false = true ∨ (0 : Fin 3) ≠ 0); simp
  have hfb : ∀ x y, (killC (kd := kd) (hna := hna) D h).free true x y := fun _ _ => by
    change true = true ∨ _; exact Or.inl rfl
  have hl := killing_exactLift (kd := kd) (hna := hna) D h
  have hR : RightsTest (killC (kd := kd) (hna := hna) D h) false ↔
      RightsTest (killC (kd := kd) (hna := hna) D h) true :=
    ⟨fun _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  have ha : ∀ s y, -D ≤ (killC (kd := kd) (hna := hna) D h).welfare false s y := by
    intro s y
    change -D ≤ wKill D h false s y
    by_cases hy : y = 2 <;> simp only [wKill, hy, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have h0 : (killC (kd := kd) (hna := hna) D h).welfare true ((0 : Fin 3), ()) 2 < -D := by
    change wKill D h true ((0 : Fin 3), ()) 2 < -D
    simp only [wKill, ↓reduceIte]; linarith
  exact deep_split_decided hx hl (Set.mem_univ _) hfb hR (killing_banded hD h1) (killing_deepest h1 hD)
    (killing_net_pos h2) ha h0

end Lex.DeepSplitOrder.KillingModel
