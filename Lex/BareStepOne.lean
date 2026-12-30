import Lex.GroupLift
import Lex.StruckLift

open Filter

namespace Lex.BareStepOne

open Contract MinCascade

variable {W : World} {C : Contract W} {a b : C.Law}

def Alike (C : Contract W) (a b : C.Law) : Prop := ∀ s x, C.suffering a s x = C.suffering b s x

def Spares (C : Contract W) (a b : C.Law) : Prop :=
  (∀ s x, C.suffering a s x ≤ C.suffering b s x) ∧ ∃ s x, C.suffering a s x < C.suffering b s x

def Crosses (C : Contract W) (a b : C.Law) : Prop :=
  (∃ s x, C.suffering a s x < C.suffering b s x) ∧ ∃ s x, C.suffering b s x < C.suffering a s x

theorem Alike.negS_eq (h : Alike C a b) : negS C a = negS C b := by
  funext s x; simp only [negS, h s x]

theorem Alike.symm (h : Alike C a b) : Alike C b a := fun s x => (h s x).symm

theorem Spares.superior (h : Spares C a b) : SuperiorP C (negS C a) (negS C b) :=
  superiorP_of_le (fun s x => neg_le_neg (h.1 s x)) (let ⟨s, x, h⟩ := h.2; ⟨s, x, neg_lt_neg h⟩)

theorem cases (a b : C.Law) :
    (Alike C a b ∧ ¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a)) ∨
      (Spares C a b ∧ SuperiorP C (negS C a) (negS C b)) ∨ (Spares C b a ∧ SuperiorP C (negS C b) (negS C a)) ∨
      Crosses C a b := by
  by_cases h1 : ∃ s x, C.suffering a s x < C.suffering b s x
  · by_cases h2 : ∃ s x, C.suffering b s x < C.suffering a s x
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · push Not at h2
      exact Or.inr (Or.inl ⟨⟨h2, h1⟩, Spares.superior ⟨h2, h1⟩⟩)
  · push Not at h1
    by_cases h2 : ∃ s x, C.suffering b s x < C.suffering a s x
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h1, h2⟩, Spares.superior ⟨h1, h2⟩⟩))
    · push Not at h2
      have h : Alike C a b := fun s x => le_antisymm (h2 s x) (h1 s x)
      exact Or.inl ⟨h, CrossingLottery.neither_of_eq h.negS_eq⟩

theorem alike_same_verdict (h : Alike C a b) (hc : ∀ s x, C.consents a s x ↔ C.consents b s x) :
    (VeiledProtects C a ↔ VeiledProtects C b) ∧
      ∀ l, (VSuperior C l a ↔ VSuperior C l b) ∧
        (SuperiorP C (negS C l) (negS C a) ↔ SuperiorP C (negS C l) (negS C b)) :=
  ⟨Step1Goods.veiledProtects_congr h hc, fun _ => ⟨Step1Goods.vSuperior_congr_right h, by rw [h.negS_eq]⟩⟩

theorem deprivation_always (C : Contract W) (g : C.Law → C.State → W.Being → ℝ) (θ : ℝ) :
    ∃ d σ, Step1Goods.Deprivation C g d σ θ :=
  ⟨C.suffering, fun _ => 0, fun _ _ _ => (add_zero _).symm, antitone_const, fun _ _ => rfl⟩

section Line

variable {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}

theorem alike_iff_of_deprivation (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x) :
    Alike C a b ↔ ∀ s x, σ (g a s x) = σ (g b s x) := by
  refine forall_congr' fun s => forall_congr' fun x => ?_
  rw [hD.split, hD.split, hd s x, add_right_inj]

theorem spares_iff_of_deprivation (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x) :
    Spares C a b ↔ (∀ s x, σ (g a s x) ≤ σ (g b s x)) ∧ ∃ s x, σ (g a s x) < σ (g b s x) := by
  unfold Spares
  simp only [hD.split, hd, add_le_add_iff_left, add_lt_add_iff_left]

theorem alike_of_line (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) : Alike C a b :=
  hD.suffering_eq_of_above hd hg

theorem spares_of_line (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) (hdep : ∃ s x, σ (g a s x) < σ (g b s x)) : Spares C a b :=
  ⟨PairModels.dep_le hD hd hsafe, PairModels.dep_lt hD hd hdep⟩

end Line

def FreeingKeeps (C : Contract W) (a : C.Law) : Prop :=
  ∃ p x, ¬ C.free a p x ∧ ∃ l ∈ C.feasible, ExactLift C a p x l ∧ ∀ᶠ T in atTop, C.value T id a ≤ C.value T id l

def FreeingLowers (C : Contract W) (compt : C.State → W.Being → Prop) (a : C.Law) : Prop :=
  ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, ExactLift C a p x l →
    (∀ s, compt s p → C.welfare a s p ≤ C.welfare l s p) ∧ ∀ᶠ T in atTop, C.value T id l < C.value T id a

variable {compt : C.State → W.Being → Prop}

theorem fails (h : FreeingKeeps C a) : ¬ FreedomTest C compt a := by
  obtain ⟨p, x, hx, l, hl, he, hu⟩ := h
  exact PermitOD.freedomTest_fails_of_exactLift C hx he hl hu

theorem passes (h : FreeingLowers C compt a) : FreedomTest C compt a :=
  (GroupLift.freedomTest_iff_of_holder_gains fun p x hx l hl he => (h p x hx l hl he).1).2
    fun p x hx l hl he => (h p x hx l hl he).2

theorem freeingLowers_of_provisions (hP : ProvisionsComplete C) (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in atTop, C.value T id b < C.value T id a) : FreeingLowers C compt a := by
  intro p x hx l hlf he
  have e := ExactLift.welfare_eq C hP hlf hf he (hl p x hx)
  refine ⟨fun s _ => by rw [e]; exact hh p x hx s, hu.mono fun T hT => ?_⟩
  rw [PairModels.value_eq_valueP, e]; exact hT

theorem passes_of_only (honly : ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, ExactLift C a p x l → l = b)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, compt s p → C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in atTop, C.value T id b < C.value T id a) : FreedomTest C compt a :=
  passes fun p x hx l hl he => by rw [honly p x hx l hl he]; exact ⟨hh p x hx, hu⟩

theorem not_excused_of_passes (hF : FreedomTest C compt a) {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x)
    (hl : ExactLift C a p x b) (hf : b ∈ C.feasible) : ¬ PrefersP C (C.welfare b) (C.welfare a) :=
  not_prefersP_of_util ((hF p x hx b hf hl).mono fun T hT =>
    (PermitOD.value_le_valueP_judged C compt a b p T).trans_lt hT)

theorem freedomTest_iff_every_pick {l : C.Law} {lift₀ : C.Law → W.Being → W.Liberty → C.Law}
    (h₀ : ∀ p x, ¬ C.free l p x → lift₀ l p x ∈ C.feasible → ExactLift C l p x (lift₀ l p x)) :
    FreedomTest C compt l ↔ ∀ lift : C.Law → W.Being → W.Liberty → C.Law,
      (∀ p x, ¬ C.free l p x → lift l p x ∈ C.feasible → ExactLift C l p x (lift l p x)) →
        WeighedFreedomStrict C compt lift l := by
  classical
  refine ⟨fun h lift hex p x hx hf => h p x hx _ hf (hex p x hx hf), fun h p x hx l' hf he => ?_⟩
  have := h (fun k q y => if q = p ∧ y = x then l' else lift₀ k q y) (fun q y hy => ?_) p x hx
  · simpa using this (by simpa using hf)
  · by_cases e : q = p ∧ y = x
    · obtain ⟨rfl, rfl⟩ := e; simpa using fun _ => he
    · simpa only [e, ite_false] using h₀ q y hy

section Table

variable {α : Type*} {S F R L : α → Prop} {u v : α}

theorem not_dom_self (Ps : List (α → Prop)) (u : α) : ¬ Dom Ps u u := by
  rintro ⟨-, P, -, h, hn⟩; exact hn h

theorem kept_first {Ps : List (α → Prop)} (h : Dom Ps v u) : undom Ps {u, v} = {u} := by
  obtain ⟨h1, P, hP, hu, hv⟩ := h
  refine Set.Subset.antisymm ?_ ?_
  · rintro w ⟨hw, hn⟩
    rcases hw with rfl | hw
    · rfl
    · rw [Set.mem_singleton_iff] at hw; subst hw
      exact absurd ⟨h1, P, hP, hu, hv⟩ (hn u (Or.inl rfl))
  · rintro w rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro m (rfl | hm)
    · exact not_dom_self _ _
    · rw [Set.mem_singleton_iff] at hm; subst hm
      rintro ⟨h2, -⟩; exact hv (h2 P hP hu)

theorem kept_both {Ps : List (α → Prop)} (h1 : ¬ Dom Ps u v) (h2 : ¬ Dom Ps v u) : undom Ps {u, v} = {u, v} := by
  refine Set.Subset.antisymm (fun w hw => hw.1) ?_
  rintro w (rfl | hw)
  · refine ⟨Or.inl rfl, ?_⟩
    rintro m (rfl | hm)
    · exact not_dom_self _ _
    · rw [Set.mem_singleton_iff] at hm; subst hm; exact h1
  · rw [Set.mem_singleton_iff] at hw; subst hw
    refine ⟨Or.inr rfl, ?_⟩
    rintro m (rfl | hm)
    · exact h2
    · rw [Set.mem_singleton_iff] at hm; subst hm; exact not_dom_self _ _

theorem dom_four : Dom [S, F, R, L] u v ↔ ((S u → S v) ∧ (F u → F v) ∧ (R u → R v) ∧ (L u → L v)) ∧
    ((S v ∧ ¬ S u) ∨ (F v ∧ ¬ F u) ∨ (R v ∧ ¬ R u) ∨ (L v ∧ ¬ L u)) := by
  unfold Dom
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]

theorem last_decides (hS : S u ↔ S v) (hF : F u ↔ F v) (hR : R u ↔ R v) :
    ((L u ↔ L v) → undom [S, F, R, L] {u, v} = {u, v}) ∧
      (L u → ¬ L v → undom [S, F, R, L] {u, v} = {u}) ∧ (L v → ¬ L u → undom [S, F, R, L] {u, v} = {v}) := by
  refine ⟨fun h => kept_both ?_ ?_, fun h1 h2 => kept_first ?_, fun h1 h2 => ?_⟩
  · rw [dom_four]; tauto
  · rw [dom_four]; tauto
  · rw [dom_four]; tauto
  · rw [Set.pair_comm]; refine kept_first ?_; rw [dom_four]; tauto

theorem first_ahead (hS : S v → S u) (hF : F v → F u) (hR : R v → R u) (h : (S u ∧ ¬ S v) ∨ (F u ∧ ¬ F v)) :
    ((L u ∨ ¬ L v) → undom [S, F, R, L] {u, v} = {u}) ∧
      (L v → ¬ L u → undom [S, F, R, L] {u, v} = {u, v}) := by
  refine ⟨fun hl => kept_first ?_, fun h1 h2 => kept_both ?_ ?_⟩
  · rw [dom_four]; tauto
  · rw [dom_four]; tauto
  · rw [dom_four]; tauto

theorem second_ahead (hS : S u → S v) (hF : F u → F v) (hR : R u → R v) (h : (S v ∧ ¬ S u) ∨ (F v ∧ ¬ F u)) :
    ((L v ∨ ¬ L u) → undom [S, F, R, L] {u, v} = {v}) ∧
      (L u → ¬ L v → undom [S, F, R, L] {u, v} = {u, v}) := by
  rw [Set.pair_comm]; exact first_ahead hS hF hR h

theorem opposed (h1 : S u) (h2 : ¬ S v) (h3 : F v) (h4 : ¬ F u) : undom [S, F, R, L] {u, v} = {u, v} := by
  refine kept_both ?_ ?_ <;> rw [dom_four] <;> tauto

end Table

section Shapes

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {t : ℝ}

theorem Alike.pass (h : Alike C a b) : SufferingTest C A {a, b} a ∧ SufferingTest C A {a, b} b :=
  PairModels.suff_eq A h.negS_eq

theorem plain_alike (hs : Alike C a b) (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y)
    (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C A {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C A {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C A {a, b} compt t = {b}) :=
  last_decides (iff_of_true hs.pass.1 hs.pass.2)
    (iff_of_true (freedomTest_of_free C hfa) (freedomTest_of_free C hfb)) hR

theorem plain_spares (hs : Spares C a b) (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) :=
  first_ahead (fun _ => OrdinalSuffering.suff_pass_pref hs.superior.1) (fun _ => freedomTest_of_free C hfa) hR.2
    (Or.inl ⟨OrdinalSuffering.suff_pass_pref hs.superior.1, OrdinalSuffering.suff_fail_sup hs.superior hx⟩)

theorem curb_alike (hs : Alike C a b) (hfb : ∀ x y, C.free b x y)
    (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) :
    ((¬ FreedomTest C compt a ∨ FreeingKeeps C a) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C A {a, b} compt t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C A {a, b} compt t = {a, b})) ∧
    ((FreedomTest C compt a ∨ FreeingLowers C compt a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C A {a, b} compt t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C A {a, b} compt t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C A {a, b} compt t = {b})) := by
  have fb : FreedomTest C compt b := freedomTest_of_free C hfb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact second_ahead (fun _ => hs.pass.2) (fun _ => fb) hR.1 (Or.inr ⟨fb, h.elim id fails⟩)
  · exact last_decides (iff_of_true hs.pass.1 hs.pass.2) (iff_of_true (h.elim id passes) fb) hR

theorem curb_spares (hs : Spares C a b) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a) ∨ ∀ᶠ T in atTop, C.value T id b < C.value T id a) :
    ((¬ FreedomTest C compt a ∨ FreeingKeeps C a) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
    ((FreedomTest C compt a ∨ FreeingLowers C compt a) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b})) := by
  have fb : FreedomTest C compt b := freedomTest_of_free C hfb
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_pref hs.superior.1
  have sb : ¬ SufferingTest C id {a, b} b :=
    OrdinalSuffering.suff_fail_sup hs.superior (hx.elim id PairModels.not_excused_of_util)
  exact ⟨fun h => opposed sa sb fb (h.elim id fails),
    fun h => first_ahead (fun _ => sa) (fun _ => h.elim id passes) hR.2 (Or.inl ⟨sa, sb⟩)⟩

theorem curb_freer_spares (hs : Spares C b a) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  rw [Set.pair_comm]; exact plain_spares hs hfb hR.symm hx

theorem curb_passes {p : W.Being} {x : W.Liberty} (hc : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hF : FreedomTest C compt a ∨ FreeingLowers C compt a) :
    (SuperiorP C (negS C a) (negS C b) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b})) ∧
    (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b})) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {b})) := by
  have fa : FreedomTest C compt a := hF.elim id passes
  obtain ⟨h1, h2, h3⟩ := CrossingLottery.curb_freedom_passes (t := t) fa hfb hR
  exact ⟨fun h => h1 h (not_excused_of_passes fa hc hl hf), h2, h3⟩

theorem floors_iff : (∀ t, Floor C t b → Floor C t a) ↔
    ∀ s x, ∀ k, C.welfare a s x < k → ∃ s' x', C.welfare b s' x' < k := by
  constructor
  · intro h s x k hk
    by_contra hn
    push Not at hn
    exact absurd (h k hn s x) (not_le.2 hk)
  · intro h t hb s x
    by_contra hn
    obtain ⟨s', x', h'⟩ := h s x t (not_le.1 hn)
    exact absurd (hb s' x') (not_le.2 h')

theorem plain_spares_alone_iff (hs : Spares C a b) (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    OrderOfDecision C id {a, b} compt t = {a} ↔ (Floor C t b → Floor C t a) := by
  obtain ⟨h1, h2⟩ := plain_spares (compt := compt) (t := t) hs hfa hR hx
  constructor
  · intro h hb
    by_contra ha
    have hm : b ∈ OrderOfDecision C id {a, b} compt t := by rw [h2 hb ha]; exact Or.inr rfl
    rw [h, Set.mem_singleton_iff] at hm
    rw [hm] at hb; exact ha hb
  · intro h
    by_cases hb : Floor C t b
    · exact h1 (Or.inl (h hb))
    · exact h1 (Or.inr hb)

theorem plain_spares_every_floor_iff (hs : Spares C a b) (hfa : ∀ x y, C.free a x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    (∀ t, OrderOfDecision C id {a, b} compt t = {a}) ↔
      ∀ s x, ∀ k, C.welfare a s x < k → ∃ s' x', C.welfare b s' x' < k := by
  rw [← floors_iff]
  exact forall_congr' fun t => plain_spares_alone_iff hs hfa hR hx

theorem alike_at_guarantee (hs : Alike C a b) (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y)
    (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) {ma mb : ℝ}
    (ha : ∀ t, Floor C t a ↔ t ≤ ma) (hb : ∀ t, Floor C t b ↔ t ≤ mb) :
    (ma < mb → OrderOfDecision C A {a, b} compt mb = {b}) ∧
      (ma = mb → OrderOfDecision C A {a, b} compt mb = {a, b}) := by
  obtain ⟨h1, -, h3⟩ := plain_alike (compt := compt) (t := mb) hs hfa hfb hR
  exact ⟨fun h => h3 ((hb mb).2 le_rfl) fun h' => absurd ((ha mb).1 h') (not_le.2 h),
    fun h => h1 (iff_of_true ((ha mb).2 h.ge) ((hb mb).2 le_rfl))⟩

theorem spares_at_guarantee (hs : Spares C a b) (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) {ma mb : ℝ}
    (ha : ∀ t, Floor C t a ↔ t ≤ ma) (hb : ∀ t, Floor C t b ↔ t ≤ mb) :
    (mb ≤ ma → OrderOfDecision C id {a, b} compt ma = {a}) ∧
      (ma < mb → OrderOfDecision C id {a, b} compt mb = {a, b}) :=
  ⟨fun _ => (plain_spares hs hfa hR hx).1 (Or.inl ((ha ma).2 le_rfl)),
    fun h => (plain_spares hs hfa hR hx).2 ((hb mb).2 le_rfl) fun h' => absurd ((ha mb).1 h') (not_le.2 h)⟩

theorem ban_two_readings (hF : FreedomTest C compt a ∨ FreeingLowers C compt a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hna : ¬ Floor C t a) :
    (Alike C a b → (Floor C t b → OrderOfDecision C id {a, b} compt t = {b}) ∧
        (¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b})) ∧
      (Spares C a b → (¬ PrefersP C (C.welfare b) (C.welfare a) ∨ ∀ᶠ T in atTop, C.value T id b < C.value T id a) →
        (Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
        (¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a})) := by
  refine ⟨fun hs => ?_, fun hs hx => ?_⟩
  · obtain ⟨h1, -, h3⟩ := (curb_alike (A := id) (t := t) hs hfb hR).2 hF
    exact ⟨fun h => h3 h hna, fun h => h1 (iff_of_false hna h)⟩
  · obtain ⟨h1, h2⟩ := (curb_spares (t := t) hs hfb hR hx).2 hF
    exact ⟨fun h => h2 h hna, fun h => h1 (Or.inr h)⟩

end Shapes

section Struck

open StruckLift

theorem struck_passes
    (h : ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, LiftS C a p x l →
      (∀ s, compt s p → C.welfare a s p ≤ C.welfare l s p) ∧ ∀ᶠ T in atTop, C.value T id l < C.value T id a) :
    FreedomTestS C compt a ∧ FreedomTest C compt a := by
  have key : FreedomTestS C compt a := fun p x hx l hl he => by
    rw [GroupLift.judged_eq (h p x hx l hl he).1]; exact (h p x hx l hl he).2
  exact ⟨key, freedomTest_of_S key⟩

theorem struck_iff
    (hh : ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, LiftS C a p x l →
      ∀ s, compt s p → C.welfare a s p ≤ C.welfare l s p) :
    FreedomTestS C compt a ↔ ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, LiftS C a p x l →
      ∀ᶠ T in atTop, C.value T id l < C.value T id a :=
  ⟨fun h p x hx l hl he => by
      have := h p x hx l hl he
      rwa [GroupLift.judged_eq (hh p x hx l hl he)] at this,
    fun h => (struck_passes fun p x hx l hl he => ⟨hh p x hx l hl he, h p x hx l hl he⟩).1⟩

theorem struck_kept {t : ℝ} (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    let K := undom [SufferingTest C id {a, b}, FreedomTestS C compt, RightsTest C, Floor C t] {a, b}
    (Alike C a b → (¬ FreedomTestS C compt a →
        ((Floor C t b ∨ ¬ Floor C t a) → K = {b}) ∧ (Floor C t a → ¬ Floor C t b → K = {a, b})) ∧
      (FreedomTestS C compt a → ((Floor C t a ↔ Floor C t b) → K = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → K = {a}) ∧ (Floor C t b → ¬ Floor C t a → K = {b}))) ∧
    (Spares C a b → (¬ PrefersP C (C.welfare b) (C.welfare a) ∨ ∀ᶠ T in atTop, C.value T id b < C.value T id a) →
      (¬ FreedomTestS C compt a → K = {a, b}) ∧
      (FreedomTestS C compt a →
        ((Floor C t a ∨ ¬ Floor C t b) → K = {a}) ∧ (Floor C t b → ¬ Floor C t a → K = {a, b}))) ∧
    (Spares C b a → ¬ PrefersP C (C.welfare a) (C.welfare b) →
      ((Floor C t b ∨ ¬ Floor C t a) → K = {b}) ∧ (Floor C t a → ¬ Floor C t b → K = {a, b})) := by
  have fb : FreedomTestS C compt b := freedomTestS_of_free hfb
  refine ⟨fun hs => ⟨fun h => ?_, fun h => ?_⟩, fun hs hx' => ?_, fun hs hx => ?_⟩
  · exact second_ahead (fun _ => (hs.pass (A := id)).2) (fun _ => fb) hR.1 (Or.inr ⟨fb, h⟩)
  · exact last_decides (iff_of_true (hs.pass (A := id)).1 (hs.pass (A := id)).2) (iff_of_true h fb) hR
  · have hx := hx'.elim id PairModels.not_excused_of_util
    exact ⟨fun h => opposed (OrdinalSuffering.suff_pass_pref hs.superior.1)
        (OrdinalSuffering.suff_fail_sup hs.superior hx) fb h,
      fun h => first_ahead (fun _ => OrdinalSuffering.suff_pass_pref hs.superior.1) (fun _ => h) hR.2
        (Or.inl ⟨OrdinalSuffering.suff_pass_pref hs.superior.1, OrdinalSuffering.suff_fail_sup hs.superior hx⟩)⟩
  · have sb : SufferingTest C id {a, b} b := by
      rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_pref hs.superior.1
    have sa : ¬ SufferingTest C id {a, b} a := by
      rw [Set.pair_comm]; exact OrdinalSuffering.suff_fail_sup hs.superior hx
    exact second_ahead (fun _ => sb) (fun _ => fb) hR.1 (Or.inl ⟨sb, sa⟩)

end Struck

section Several

open GroupLift

variable {lF : C.Law} {ι : Type*} {I : Finset ι} {p : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law}
  {K : ι → Set W.Being}

theorem separate_iff (hs : Separate C I a lF L K) (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free a (p i) (x i))
    (hl : ∀ i ∈ I, ExactLift C a (p i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible) {δ : ℕ → ℝ}
    (hone : ∀ c y, ¬ C.free a c y → ∀ l ∈ C.feasible, ExactLift C a c y l →
      (∀ s, compt s c → C.welfare a s c ≤ C.welfare l s c) ∧ ∀ᶠ T in atTop, change C T a l = δ T) :
    FreedomTest C compt a ↔ ∀ᶠ T in atTop, C.value T id lF < C.value T id a := by
  have hsum : ∀ᶠ T in atTop, change C T a lF = I.card * δ T := by
    have : ∀ᶠ T in atTop, ∀ i ∈ I, change C T a (L i) = δ T :=
      (Filter.eventually_all_finset I).2 fun i hi => (hone _ _ (hx i hi) _ (hf i hi) (hl i hi)).2
    filter_upwards [this] with T hT
    rw [← separate_sum hs T, Finset.sum_congr rfl hT, Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < I.card := Nat.cast_pos.2 hI.card_pos
  rw [freedomTest_iff_of_holder_gains fun c y hc l hlf he => (hone c y hc l hlf he).1]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hI
    filter_upwards [h _ _ (hx i hi) _ (hf i hi) (hl i hi), (hone _ _ (hx i hi) _ (hf i hi) (hl i hi)).2, hsum]
      with T h1 h2 h3
    have hd : δ T < 0 := by rw [← h2]; unfold change; linarith
    have := mul_neg_of_pos_of_neg hc hd
    rw [← h3] at this; unfold change at this; linarith
  · intro h c y hcy l hlf he
    filter_upwards [h, (hone c y hcy l hlf he).2, hsum] with T h1 h2 h3
    have hd : (I.card : ℝ) * δ T < 0 := by rw [← h3]; unfold change; linarith
    have : δ T < 0 := by
      by_contra hn
      exact absurd hd (not_lt.2 (mul_nonneg hc.le (not_lt.1 hn)))
    rw [← h2] at this; unfold change at this; linarith

end Several

end Lex.BareStepOne
