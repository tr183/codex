import Lex.CoreOD
import Lex.AlikeBase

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

theorem undom_first_third_congr {P Q F R R' G : α → Prop} {S : Set α} (h : ∀ a ∈ S, P a ↔ Q a)
    (h' : ∀ a ∈ S, R a ↔ R' a) : undom [P, F, R, G] S = undom [Q, F, R', G] S := by
  have k : ∀ a ∈ S, ∀ b ∈ S, (Dom [P, F, R, G] a b ↔ Dom [Q, F, R', G] a b) := fun a ha b hb => by
    unfold Dom
    simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, h a ha, h b hb, h' a ha, h' b hb]
  ext a
  exact and_congr_right fun ha => forall₂_congr fun b hb => not_congr (k a ha b hb)

theorem undom_third_tied {P Q F R R' G : α → Prop} {S : Set α} (h : ∀ a ∈ S, P a ↔ Q a)
    (hR : ∀ a ∈ S, ∀ b ∈ S, R a → R b) (hR' : ∀ a ∈ S, ∀ b ∈ S, R' a → R' b) :
    undom [P, F, R, G] S = undom [Q, F, R', G] S := by
  have k : ∀ a ∈ S, ∀ b ∈ S, (Dom [P, F, R, G] a b ↔ Dom [Q, F, R', G] a b) := fun a ha b hb => by
    have h1 := hR a ha b hb
    have h2 := hR b hb a ha
    have h3 := hR' a ha b hb
    have h4 := hR' b hb a ha
    unfold Dom
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, exists_eq_or_imp, forall_eq, exists_eq_left,
      h a ha, h b hb]
    tauto
  ext a
  exact and_congr_right fun ha => forall₂_congr fun b hb => not_congr (k a ha b hb)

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

open Classical in

theorem alikeR_apg_iff_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l)
    (hs : ∀ l ∈ C.feasible, SufferingNatureFree C cap l) {b b' : W.Being} :
    AlikeR C (C.apgProfile cap) b b' ↔ AlikeR C id b b' := by
  have e : ∀ l ∈ C.feasible, AlikeReading.obsJ C (C.apgProfile cap) l = AlikeReading.obsJ C id l := fun l hl => by
    funext s c
    unfold AlikeReading.obsJ
    rw [Contract.apgProfile_of_natureFree (hw l hl), apgProfile_negS_of_sufferingNatureFree (hs l hl)]
    rfl
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨m⟩ => ⟨⟨m.γ, m.nonneg, m.left, m.right, ?_, ?_⟩⟩,
    fun ⟨m⟩ => ⟨⟨m.γ, m.nonneg, m.left, m.right, ?_, ?_⟩⟩⟩
  · intro l hl
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', h.holds, fun s s' p c => by have := h.obs s s' p c; simpa only [e l hl, e l' hl'] using this⟩
  · intro l' hl'
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, h.holds, fun s s' p c => by have := h.obs s s' p c; simpa only [e l hl, e l' hl'] using this⟩
  · intro l hl
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', h.holds, fun s s' p c => by have := h.obs s s' p c; simpa only [e l hl, e l' hl'] using this⟩
  · intro l' hl'
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, h.holds, fun s s' p c => by have := h.obs s s' p c; simpa only [e l hl, e l' hl'] using this⟩

open Classical in

theorem alikeAt_apg_iff_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l)
    (hs : ∀ l, C.Justified l → SufferingNatureFree C cap l) {l : C.Law} (hl : C.Justified l)
    {b b' : W.Being} : AlikeAt C (C.apgProfile cap) l b b' ↔ AlikeAt C id l b b' := by
  refine ⟨AlikeReading.AlikeAt.exPost, fun ⟨h1, h2, k, hk, m, hm⟩ => ?_⟩
  have hv : ∀ T, max (W.gen b) (W.gen b') ≤ T → ∀ φ : ℝ → ℝ,
      valueP C T φ (C.welfare k) = valueP C T φ (C.welfare l) := fun T hT φ =>
    AlikeReading.valueP_of_lotteries h1 (le_of_max_le_left hT) (le_of_max_le_right hT) φ fun c =>
      m.sum_eq fun s s' p => congrArg φ (congrArg (·.1.1.1) (hm.obs s s' p c))
  have hkj : C.Justified k := ⟨hk, fun j hj hsup =>
    hl.2 j hj ((AlikeReading.superiorP_congr (N := max (W.gen b) (W.gen b')) (fun _ _ _ => rfl) hv).2.1 hsup)⟩
  have e : ∀ j, C.Justified j → AlikeReading.obsJ C (C.apgProfile cap) j = AlikeReading.obsJ C id j := fun j hj => by
    funext s c
    unfold AlikeReading.obsJ
    rw [Contract.apgProfile_of_natureFree (hw j hj.1), apgProfile_negS_of_sufferingNatureFree (hs j hj)]
    rfl
  exact ⟨h1, h2, k, hk, m, hm.holds, fun s s' p c => by
    have := hm.obs s s' p c; simpa only [e l hl, e k hkj] using this⟩

theorem rightsTestR_apg_iff_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l)
    (hs : ∀ l, C.Justified l → SufferingNatureFree C cap l) {l : C.Law} (hl : C.Justified l) :
    RightsTestR C (C.apgProfile cap) l ↔ RightsTest C l :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_left (alikeAt_apg_iff_of_natureFree hw hs hl)

theorem orderOfDecision_apg_eq {cap : W.Being → Prop} {S : Set C.Law} (hw : ∀ l ∈ S, C.NatureFree cap l)
    (hs : ∀ l ∈ S, SufferingNatureFree C cap l) (hr : ∀ l ∈ S, RightsTestR C (C.apgProfile cap) l → RightsTest C l)
    (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C (C.apgProfile cap) S compt t = OrderOfDecision C id S compt t := by
  unfold OrderOfDecision odTests
  exact undom_first_third_congr (fun l hl => sufferingTest_apg_iff hw hs hl) fun l hl => ⟨hr l hl, RightsTest.toR⟩

theorem orderG_eq_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l)
    (hs : ∀ l, C.Justified l → SufferingNatureFree C cap l) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt t := by
  have e : JG C cap = StepOrder.J C := Set.ext fun _ => Contract.justifiedAPG_iff_of_natureFree hw
  show OrderOfDecision C (C.apgProfile cap) (JG C cap) compt t = _
  rw [e]
  exact orderOfDecision_apg_eq (fun l (hl : C.Justified l) => hw l hl.1) (fun l hl => hs l hl)
    (fun _ hl => (rightsTestR_apg_iff_of_natureFree hw hs hl).1) compt t

theorem JG_eq_of_natureFree {cap : W.Being → Prop} (hw : ∀ l ∈ C.feasible, C.NatureFree cap l) :
    JG C cap = StepOrder.J C :=
  Set.ext fun _ => Contract.justifiedAPG_iff_of_natureFree hw

theorem orderG_of_sep' (hsep : C.Separating) (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt t :=
  orderG_eq_of_natureFree (fun l _ => Contract.natureFree_of_sep hsep cap l)
    (fun l _ => sufferingNatureFree_of_sep hsep cap l) compt lift t

end Lex.NatureFreeOrder
