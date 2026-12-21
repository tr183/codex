import Lex.CoreOD

namespace Lex.NatureFreeOrder

open Contract MinCascade CoreOD

variable {W : World} {C : Contract W}

section Dom

variable {α : Type*}

theorem dom_cons_congr {P Q : α → Prop} {Ps : List (α → Prop)} {a b : α} (ha : P a ↔ Q a) (hb : P b ↔ Q b) :
    Dom (P :: Ps) a b ↔ Dom (Q :: Ps) a b := by
  unfold Dom
  simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, ha, hb]

theorem undom_cons_congr {P Q : α → Prop} {Ps : List (α → Prop)} {S : Set α} (h : ∀ a ∈ S, P a ↔ Q a) :
    undom (P :: Ps) S = undom (Q :: Ps) S := by
  ext a
  simp only [undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun b hb hd => hn b hb ((dom_cons_congr (h a ha) (h b hb)).2 hd)⟩
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun b hb hd => hn b hb ((dom_cons_congr (h a ha) (h b hb)).1 hd)⟩

end Dom

variable (C) in

def SufferingNatureFree (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ b, cap b → ∀ s s', C.conduct s = C.conduct s' → C.suffering l s b = C.suffering l s' b

theorem sufferingNatureFree_of_sep (hs : C.Separating) (cap : W.Being → Prop) (l : C.Law) :
    SufferingNatureFree C cap l :=
  fun _ _ s s' h => by rw [hs s s' h]

theorem apgProfile_negS_of_sufferingNatureFree {cap : W.Being → Prop} {l : C.Law} (h : SufferingNatureFree C cap l) :
    C.apgProfile cap (negS C l) = negS C l := by
  funext s b
  unfold Contract.apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true]
    exact Contract.conductPart_of_const (fun s s' hss => by simp only [negS, h b hb s s' hss]) s
  · simp only [hb, ite_false]

theorem sufferingTest_apg_iff {cap : W.Being → Prop} {S : Set C.Law} (hw : ∀ l ∈ S, C.NatureFree cap l)
    (hs : ∀ l ∈ S, SufferingNatureFree C cap l) {l : C.Law} (hl : l ∈ S) :
    SufferingTest C (C.apgProfile cap) S l ↔ SufferingTest C id S l := by
  unfold SufferingTest ExcusedV
  refine forall₂_congr fun l' hl' => ?_
  rw [apgProfile_negS_of_sufferingNatureFree (hs l' hl'), apgProfile_negS_of_sufferingNatureFree (hs l hl),
    Contract.apgProfile_of_natureFree (hw l hl), Contract.apgProfile_of_natureFree (hw l' hl')]
  rfl

theorem orderOfDecision_apg_eq {cap : W.Being → Prop} {S : Set C.Law} (hw : ∀ l ∈ S, C.NatureFree cap l)
    (hs : ∀ l ∈ S, SufferingNatureFree C cap l) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    OrderOfDecision C (C.apgProfile cap) S compt lift t = OrderOfDecision C id S compt lift t := by
  unfold OrderOfDecision odTests
  exact undom_cons_congr fun l hl => sufferingTest_apg_iff hw hs hl

theorem orderG_eq_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l)
    (hs : ∀ l, C.Justified l → SufferingNatureFree C cap l) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt lift t := by
  have e : JG C cap = StepOrder.J C := Set.ext fun _ => Contract.justifiedAPG_iff_of_natureFree hw
  show OrderOfDecision C (C.apgProfile cap) (JG C cap) compt lift t = _
  rw [e]
  exact orderOfDecision_apg_eq (fun l (hl : C.Justified l) => hw l hl.1) (fun l hl => hs l hl) compt lift t

theorem JG_eq_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l) :
    JG C cap = StepOrder.J C :=
  Set.ext fun _ => Contract.justifiedAPG_iff_of_natureFree hw

theorem orderG_of_sep' (hsep : C.Separating) (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt lift t :=
  orderG_eq_of_natureFree (fun l _ => Contract.natureFree_of_sep hsep cap l)
    (fun l _ => sufferingNatureFree_of_sep hsep cap l) compt lift t

end Lex.NatureFreeOrder
