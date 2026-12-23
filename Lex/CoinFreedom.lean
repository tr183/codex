import Lex.PublicCoinLaw
import Lex.JointWitnessVI

namespace Lex.CoinFreedom

open Contract PublicCoinLaw

variable {W : World} {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}

theorem arms_eq_of_complete (h : ProvisionsComplete (coinExt C P hP)) {x y : C.Law} (hx : x ∈ C.feasible)
    (hy : y ∈ C.feasible) (hxy : P x y) : C.welfare x = C.welfare y := by
  have e := h ⟨![x, y], hxy⟩ (fun n => by fin_cases n; exacts [hx, hy]) ⟨fun _ => x, hP.refl x⟩ (fun _ => hx)
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  funext s b
  exact (congrFun (congrFun e (s, 1)) b).symm

theorem valueP_coin (T : ℕ) (w : (coinExt C P hP).State → W.Being → ℝ) :
    valueP (coinExt C P hP) T id w =
      (valueP C T id (fun s b => w (s, 0) b) + valueP C T id fun s b => w (s, 1) b) / 2 := by
  unfold Contract.valueP
  refine (sum_coin (C := C) fun st => ∑ b ∈ W.upto T, (coinExt C P hP).prob st * (coinExt C P hP).chance b * id (w st b)).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  show C.prob s / 2 * C.chance b * w (s, 0) b + C.prob s / 2 * C.chance b * w (s, 1) b =
    (C.prob s * C.chance b * w (s, 0) b + C.prob s * C.chance b * w (s, 1) b) / 2
  ring

theorem freedom_of_arms (hfix : ∀ x y, P x y → ProvAgree C x y) {compt : C.State → W.Being → Prop}
    (f : (coinExt C P hP).Law) (h : ∀ n, FreedomTest C compt (f.1 n)) :
    FreedomTest (coinExt C P hP) (fun st => compt st.1) f := by
  intro b x hx g hg hL
  have pf := hfix _ _ f.2
  have pg := hfix _ _ g.2
  have L0 : ExactLift C (f.1 0) b x (g.1 0) :=
    ⟨hL.frees, hL.free_else, hL.holds_eq, hL.checks_eq, hL.needs_eq, hL.assigned_eq, hL.inForce_eq⟩
  have L1 : ExactLift C (f.1 1) b x (g.1 1) := by
    refine ⟨?_, fun c y hc => ?_, fun c r => ?_, fun o o' => ?_, fun a => ?_, fun t => ?_, fun m => ?_⟩
    · rw [← pg.free]; exact L0.frees
    · rw [← pg.free, ← pf.free]; exact L0.free_else c y hc
    · rw [← pg.holds, ← pf.holds]; exact L0.holds_eq c r
    · rw [← pg.checks, ← pf.checks]; exact L0.checks_eq o o'
    · rw [← pg.needs, ← pf.needs]; exact L0.needs_eq a
    · rw [← pg.assigned, ← pf.assigned]; exact L0.assigned_eq t
    · rw [← pg.inForce, ← pf.inForce]; exact L0.inForce_eq m
  have hx0 : ¬ C.free (f.1 0) b x := hx
  have hx1 : ¬ C.free (f.1 1) b x := by rw [← pf.free]; exact hx0
  filter_upwards [h 0 b x hx0 _ (hg 0) L0, h 1 b x hx1 _ (hg 1) L1] with T h0 h1
  have e1 : valueP (coinExt C P hP) T id (judged (coinExt C P hP) (fun st => compt st.1) f g b) =
      (valueP C T id (judged C compt (f.1 0) (g.1 0) b) + valueP C T id (judged C compt (f.1 1) (g.1 1) b)) / 2 :=
    valueP_coin T _
  have e2 : (coinExt C P hP).value T id f = (C.value T id (f.1 0) + C.value T id (f.1 1)) / 2 :=
    valueP_coin T ((coinExt C P hP).welfare f)
  rw [e1, e2]
  linarith

open JointWitnessVI JointAllII

theorem not_complete_CX {lam : ℝ} (hlam : 1 < lam) : ¬ ProvisionsComplete (CX lam) := fun h => by
  obtain ⟨f, hf, hn⟩ := ni_nontrivialX (lam := lam) hlam
  refine hn fun st st' hc => ?_
  have e := h f hf (cX lam (f.1 0)) (fun _ => hf 0)
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  rw [e]
  exact (ni_X (lam := lam) hlam).2.2.2.2 (f.1 0) (3, 0) st st' hc

theorem freedom_star (lam : ℝ) (compt : (CX lam).State → _ → Prop) :
    FreedomTest (CX lam) compt (cX lam (.inl JointSociety.lStar)) :=
  freedomTest_of_free _ (starX_free (lam := lam))

end Lex.CoinFreedom

#print axioms Lex.CoinFreedom.freedom_of_arms
#print axioms Lex.CoinFreedom.not_complete_CX
#print axioms Lex.CoinFreedom.freedom_star
