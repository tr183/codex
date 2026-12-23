import Lex.StepsMin
import Lex.CoreAPGBridge
import Lex.ArchitectureAxioms
import Lex.AdmittedPriors

open Filter

namespace Lex.CoreOD

open Contract MinCascade

section Generic

variable {W : World} {C : Contract W}

theorem superiorP_irrefl (w : C.State → W.Being → ℝ) : ¬ SuperiorP C w w := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem superiorP_trans {w₁ w₂ w₃ : C.State → W.Being → ℝ} (h₁ : SuperiorP C w₁ w₂) (h₂ : SuperiorP C w₂ w₃) :
    SuperiorP C w₁ w₃ := by
  obtain ⟨p₁, φ, hφ, s₁⟩ := h₁
  obtain ⟨p₂, -⟩ := h₂
  refine ⟨(p₁.and p₂).mono fun T hT ψ hψ => (hT.2 ψ hψ).trans (hT.1 ψ hψ), φ, hφ, ?_⟩
  exact (s₁.and p₂).mono fun T hT => lt_of_le_of_lt (hT.2 φ hφ) hT.1

theorem prefersP_of_eq {w w' : C.State → W.Being → ℝ} (h : w = w') : PrefersP C w w' := by
  subst h
  exact Eventually.of_forall fun _ _ _ => le_rfl

theorem sufferingTest_of_const {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {l : C.Law}
    (h : ∀ l' ∈ S, negS C l' = negS C l) : SufferingTest C A S l := fun l' hl' hs => by
  rw [h l' hl'] at hs
  exact (superiorP_irrefl _ hs).elim

theorem exists_sufferingTest (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {S : Set C.Law}
    (hfin : S.Finite) (hne : S.Nonempty) : ∃ l ∈ S, SufferingTest C A S l := by
  have : Finite S := hfin.to_subtype
  let r : S → S → Prop := fun a b => SuperiorP C (A (negS C a.1)) (A (negS C b.1))
  have hirr : Std.Irrefl r := ⟨fun a => superiorP_irrefl _⟩
  have htr : IsTrans S r := ⟨fun a b c hab hbc => superiorP_trans hab hbc⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨l₀, hl₀⟩, trivial⟩
  exact ⟨m.1, m.2, fun l' hl' hs => (hm ⟨l', hl'⟩ trivial hs).elim⟩

theorem excuse_only_ties {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l l' : C.Law}
    (hj : ¬ SuperiorP C (A (C.welfare l)) (A (C.welfare l'))) (he : ExcusedV C A l l') :
    ¬ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueP C T φ (A (C.welfare l')) < valueP C T φ (A (C.welfare l)) :=
  fun h => hj ⟨he, h⟩

end Generic

section APG

variable {W : World} (C : Contract W)

abbrev JG (cap : W.Being → Prop) : Set C.Law := {l | C.JustifiedAPG cap l}

abbrev sufferingG (cap : W.Being → Prop) (S : Set C.Law) : C.Law → Prop := SufferingTest C (C.apgProfile cap) S

noncomputable abbrev orderG (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) : Set C.Law :=
  OrderOfDecision C (C.apgProfile cap) (JG C cap) compt t

variable {C}

theorem excusedV_apg_iff {cap : W.Being → Prop} {l l' : C.Law} :
    ExcusedV C (C.apgProfile cap) l l' ↔ C.PrefersAPG cap l l' := Iff.rfl

theorem excusedV_apg_iff_excusedF {cap : W.Being → Prop} {l l' : C.Law} :
    ExcusedV C (C.apgProfile cap) l l' ↔ APCommonFactor.ExcusedF C cap (APCommonFactor.kG C) l l' :=
  excusedV_apg_iff.trans CoreAPGBridge.prefersAPG_iff_prefersFL

theorem superiorP_apg_iff_superiorF {cap : W.Being → Prop} {w w' : C.State → W.Being → ℝ} :
    SuperiorP C (C.apgProfile cap w) (C.apgProfile cap w') ↔
      APCommonFactor.SuperiorF C cap (APCommonFactor.kG C) w w' := by
  unfold APCommonFactor.SuperiorF APCommonFactor.PrefersF SuperiorP PrefersP
  simp only [APCommonFactor.valueF_eq_flat]
  exact Iff.rfl

theorem sufferingG_iff_veiledProtectsF_in {cap : W.Being → Prop} {S : Set C.Law} {l : C.Law} :
    sufferingG C cap S l ↔ ∀ l' ∈ S,
      APCommonFactor.SuperiorF C cap (APCommonFactor.kG C) (negS C l') (negS C l) →
        APCommonFactor.ExcusedF C cap (APCommonFactor.kG C) l l' :=
  forall₂_congr fun _ _ => imp_congr superiorP_apg_iff_superiorF excusedV_apg_iff_excusedF

theorem sufferingG_of_veiledProtectsF {cap : W.Being → Prop} {S : Set C.Law} (hS : S ⊆ C.feasible) {l : C.Law}
    (h : APCommonFactor.VeiledProtectsF C cap (APCommonFactor.kG C) l) : sufferingG C cap S l :=
  sufferingG_iff_veiledProtectsF_in.2 fun l' hl' hs => h l' (hS hl') hs

theorem excusedV_of_validChoice (hP : ∑ s ∈ C.states, C.prob s = 1) {cap : W.Being → Prop} {lC lL : C.Law}
    {b : W.Being} (hb : cap b) (D : HybridRisk.ValidChoice C lC lL b)
    (hi : ∀ s, HybridRisk.cmean C (APCommonFactor.kG C) (C.welfare lL) s b = HybridRisk.ex C (C.welfare lL) b)
    (hi' : ∀ s, HybridRisk.cmean C (APCommonFactor.kG C) (C.welfare lC) s b = HybridRisk.ex C (C.welfare lC) b) :
    ExcusedV C (C.apgProfile cap) lL lC :=
  excusedV_apg_iff_excusedF.2 (APCommonFactor.excusedG_of_valid hP hb D hi hi')

theorem sufferingG_of_valid (hP : ∑ s ∈ C.states, C.prob s = 1) {cap : W.Being → Prop} {S : Set C.Law} {l : C.Law}
    (h : ∀ l' ∈ S, SuperiorP C (C.apgProfile cap (negS C l')) (C.apgProfile cap (negS C l)) →
      ∃ b, cap b ∧ Nonempty (HybridRisk.ValidChoice C l' l b) ∧
        (∀ s, HybridRisk.cmean C (APCommonFactor.kG C) (C.welfare l) s b = HybridRisk.ex C (C.welfare l) b) ∧
        (∀ s, HybridRisk.cmean C (APCommonFactor.kG C) (C.welfare l') s b = HybridRisk.ex C (C.welfare l') b)) :
    sufferingG C cap S l := by
  intro l' hl' hs
  obtain ⟨b, hb, ⟨D⟩, hi, hi'⟩ := h l' hl' hs
  exact excusedV_of_validChoice hP hb D hi hi'

theorem not_excusedV_of_own_lt (hP : ∑ s ∈ C.states, C.prob s = 1) {cap : W.Being → Prop} {b : W.Being} (hb : cap b)
    {l l' : C.Law} (h : HybridRisk.OwnPair C b (C.welfare l) (C.welfare l'))
    (hi : ∀ s, HybridRisk.cmean C (APCommonFactor.kG C) (C.welfare l) s b = HybridRisk.ex C (C.welfare l) b)
    (hi' : ∀ s, HybridRisk.cmean C (APCommonFactor.kG C) (C.welfare l') s b = HybridRisk.ex C (C.welfare l') b)
    (hlt : HybridRisk.ex C (C.welfare l) b < HybridRisk.ex C (C.welfare l') b) :
    ¬ ExcusedV C (C.apgProfile cap) l l' := fun he =>
  APCommonFactor.not_excusedG_of_own_lt hP hb h hi hi' hlt (excusedV_apg_iff_excusedF.1 he)

theorem excuse_only_ties_G {cap : W.Being → Prop} {l l' : C.Law} (hl : l ∈ C.feasible) (hj : C.JustifiedAPG cap l')
    (he : ExcusedV C (C.apgProfile cap) l l') :
    ¬ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.valueAPG cap T φ l' < C.valueAPG cap T φ l :=
  fun h => hj.2 l hl ⟨he, h⟩

theorem apgProfile_bot (w : C.State → W.Being → ℝ) : C.apgProfile (fun _ => False) w = w := by
  funext s b
  simp [Contract.apgProfile]

theorem apgProfile_of_sep (hs : C.Separating) (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) :
    C.apgProfile cap w = w := by
  funext s b
  unfold Contract.apgProfile
  split_ifs
  · exact Contract.conductPart_of_const (C := C) (fun s s' h => by rw [hs s s' h]) s
  · rfl

theorem JG_bot : JG C (fun _ => False) = StepOrder.J C :=
  Set.ext fun _ => Contract.justifiedAPG_bot_iff (C := C)

theorem JG_of_sep (hs : C.Separating) (cap : W.Being → Prop) : JG C cap = StepOrder.J C :=
  Set.ext fun _ => Contract.justifiedAPG_iff_of_sep (C := C) hs cap

theorem orderG_bot (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C (fun _ => False) compt lift t = OrderOfDecision C id (StepOrder.J C) compt t := by
  have e : C.apgProfile (fun _ => False) = id := funext apgProfile_bot
  show OrderOfDecision C (C.apgProfile (fun _ => False)) (JG C (fun _ => False)) compt t = _
  rw [e, JG_bot]

theorem orderG_of_sep (hs : C.Separating) (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt t := by
  have e : C.apgProfile cap = id := funext (apgProfile_of_sep hs cap)
  show OrderOfDecision C (C.apgProfile cap) (JG C cap) compt t = _
  rw [e, JG_of_sep hs cap]

theorem sufferingG_of_sep (hs : C.Separating) (cap : W.Being → Prop) (S : Set C.Law) :
    sufferingG C cap S = SufferingTest C id S := by
  have e : C.apgProfile cap = id := funext (apgProfile_of_sep hs cap)
  show SufferingTest C (C.apgProfile cap) S = _
  rw [e]

end APG

section Bridge

theorem undom_ofFn_eq_undominated {α : Type*} {n : ℕ} (t : Fin n → α → Prop) (S : Set α) :
    undom (List.ofFn t) S = ArchitectureAxioms.undominated (Characterization.prof t) S := by
  have hmem : ∀ i, t i ∈ List.ofFn t := fun i => by simp [List.mem_ofFn]
  have hcases : ∀ P ∈ List.ofFn t, ∃ i, t i = P := fun P hP => by
    simpa [List.mem_ofFn, Set.mem_range] using hP
  have key : ∀ a b, Dom (List.ofFn t) a b ↔ Characterization.prof t a ⊂ Characterization.prof t b := by
    intro a b
    constructor
    · rintro ⟨h1, P, hP, hPb, hPa⟩
      obtain ⟨i, rfl⟩ := hcases P hP
      refine ssubset_of_subset_not_subset (fun k hk => ?_) (fun h => ?_)
      · rw [Characterization.mem_prof] at hk ⊢
        exact h1 (t k) (hmem k) hk
      · exact hPa (Characterization.mem_prof.1 (h (Characterization.mem_prof.2 hPb)))
    · intro h
      refine ⟨fun P hP hPa => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := hcases P hP
        exact Characterization.mem_prof.1 (h.subset (Characterization.mem_prof.2 hPa))
      · obtain ⟨i, hib, hia⟩ := Finset.not_subset.1 h.not_subset
        exact ⟨t i, hmem i, Characterization.mem_prof.1 hib, fun h' => hia (Characterization.mem_prof.2 h')⟩
  ext a
  exact ⟨fun ⟨ha, hd⟩ => ⟨ha, fun b hb h => hd b hb ((key a b).2 h)⟩,
    fun ⟨ha, hd⟩ => ⟨ha, fun b hb h => hd b hb ((key a b).1 h)⟩⟩

variable {W : World} (C : Contract W)

def odT (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop)
    (t : ℝ) : Fin 4 → C.Law → Prop :=
  ![SufferingTest C A S, FreedomTest C compt, RightsTestR C A, Floor C t]

theorem odTests_eq_ofFn (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ) :
    odTests C A S compt t = List.ofFn (odT C A S compt t) := by
  simp [odTests, odT, List.ofFn_succ]

theorem orderOfDecision_eq_iUnion_run (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C A S compt t =
      ⋃ σ : Equiv.Perm (Fin 4), Characterization.runG S (List.ofFn (odT C A S compt t ∘ σ)) := by
  rw [OrderOfDecision, odTests_eq_ofFn, undom_ofFn_eq_undominated, ArchitectureAxioms.undominated_eq_iUnion_perm]

theorem orderG_eq_iUnion_run (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = ⋃ σ : Equiv.Perm (Fin 4),
      Characterization.runG (JG C cap) (List.ofFn (odT C (C.apgProfile cap) (JG C cap) compt t ∘ σ)) :=
  orderOfDecision_eq_iUnion_run C _ _ compt t

end Bridge

section Deletion

variable {W : World} (C : Contract W)

def JBy (Rej : C.Law → C.Law → Prop) : Set C.Law := {l | l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ Rej l' l}

def WorthOfficeBy (Rej : C.Law → C.Law → Prop) (holder : C.Office → W.Being) (K : Control C) (o : C.Office) : Prop :=
  ∀ l ∈ C.feasible, (¬ ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) → ∃ l' ∈ C.feasible, Rej l' l

def WorthActBy (Rej : C.Law → C.Law → Prop) (holder : C.Office → W.Being) (K : Control C) (a : C.Act) : Prop :=
  C.coercive a → ∀ l ∈ C.feasible,
    (¬ ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) → ∃ l' ∈ C.feasible, Rej l' l

def CheckedBy (Rej : C.Law → C.Law → Prop) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, WorthOfficeBy C Rej holder K o → ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
  (∀ a, WorthActBy C Rej holder K a → C.coercive a →
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a)

variable {C}

theorem checkedBy_of_mem {Rej : C.Law → C.Law → Prop} {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : l ∈ JBy C Rej) : CheckedBy C Rej holder K l := by
  refine ⟨fun o ho => ?_, fun a ha hc => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', hr⟩ := ho l h.1 hn
    exact h.2 l' hl' hr
  · by_contra hn
    obtain ⟨l', hl', hr⟩ := ha hc l h.1 hn
    exact h.2 l' hl' hr

variable (C)

theorem deletion_eq (Rej : C.Law → C.Law → Prop) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (holder : C.Office → W.Being)
    (K : Control C) (t : ℝ) :
    undom [SufferingTest C A (JBy C Rej), FreedomTest C compt, CheckedBy C Rej holder K, RightsTestR C A,
      Floor C t] (JBy C Rej) = OrderOfDecision C A (JBy C Rej) compt t :=
  StepsMin.undom_erase_const [SufferingTest C A (JBy C Rej), FreedomTest C compt]
    [RightsTestR C A, Floor C t] (CheckedBy C Rej holder K)
    fun _ ha _ hb => iff_of_true (checkedBy_of_mem ha) (checkedBy_of_mem hb)

theorem JBy_superior : JBy C C.Superior = StepOrder.J C := rfl

theorem JBy_apg (cap : W.Being → Prop) : JBy C (C.SuperiorAPG cap) = JG C cap := rfl

theorem JBy_across {Θ : Type*} (M : Finset Θ) (p : Θ → C.State → ℝ) :
    JBy C (AdmittedPriors.Beats C M p) = {l | AdmittedPriors.JustifiedAcross C M p l} := rfl

variable {C}

theorem worthOfficeBy_of_worthOffice {holder : C.Office → W.Being} {K : Control C} {o : C.Office}
    (h : MinCascade.WorthOffice C holder K o) : WorthOfficeBy C C.Superior holder K o := by
  intro l hl hn
  obtain ⟨l', hl', R, -, -, hw, hp⟩ := h l hl hn
  exact ⟨l', hl', R.superior hp hw⟩

def WorthOfficeG (C : Contract W) (cap : W.Being → Prop) (holder : C.Office → W.Being) (K : Control C)
    (o : C.Office) : Prop :=
  ∀ l ∈ C.feasible, (¬ ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Checks.Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive ∧ C.NoMoreNature cap l' l

theorem worthOfficeBy_apg {cap : W.Being → Prop} {holder : C.Office → W.Being} {K : Control C} {o : C.Office}
    (h : WorthOfficeG C cap holder K o) : WorthOfficeBy C (C.SuperiorAPG cap) holder K o := by
  intro l hl hn
  obtain ⟨l', hl', R, -, -, hw, hp, hg⟩ := h l hl hn
  exact ⟨l', hl', Contract.superiorAPG_of_superior_gap (R.superior hp hw) hg⟩

variable (C)

theorem deletionG (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (holder : C.Office → W.Being) (K : Control C) (t : ℝ) :
    undom [sufferingG C cap (JG C cap), FreedomTest C compt, CheckedBy C (C.SuperiorAPG cap) holder K,
      RightsTestR C (C.apgProfile cap), Floor C t] (JG C cap) = orderG C cap compt lift t :=
  deletion_eq C (C.SuperiorAPG cap) (C.apgProfile cap) compt holder K t

theorem deletionAcross {Θ : Type*} (M : Finset Θ) (p : Θ → C.State → ℝ)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (holder : C.Office → W.Being) (K : Control C) (t : ℝ) :
    undom [SufferingTest C A (JBy C (AdmittedPriors.Beats C M p)), FreedomTest C compt,
      CheckedBy C (AdmittedPriors.Beats C M p) holder K, RightsTestR C A, Floor C t] (JBy C (AdmittedPriors.Beats C M p)) =
      OrderOfDecision C A (JBy C (AdmittedPriors.Beats C M p)) compt t :=
  deletion_eq C _ A compt holder K t

end Deletion

theorem small_sep {B : Type} [Fintype B] (S : Suffering.Spec B) : (Suffering.contract S).Separating := by
  intro s s' h
  have h0 := congrFun h (Sum.inl s)
  simp only [Contract.conduct, decide_eq_decide] at h0
  have h1 : (Suffering.contract S).bad s (Sum.inl s) := ⟨by simp [Suffering.kindX], rfl⟩
  exact (h0.1 h1).2

namespace Three

open Suffering

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Fin 3
  goods l _ x := if l ≠ 1 ∧ x = 0 then 2 else 0
  suffering l _ x := if l = 0 ∧ x = 0 then 2 else if l = 2 ∧ x = 1 then 1 else 0
  animalChance := 1 / 2
  cap := 2
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by fin_cases l <;> norm_num [Fin.sum_univ_two]

local notation "TC" => contract spec

theorem val_eq (φ : ℝ → ℝ) (l : Fin 3) : val spec φ l = if l = 2 then 2 * (φ 2 + φ (-1)) else 4 * φ 0 := by
  fin_cases l <;> simp [val, Fin.sum_univ_two] <;> ring

theorem sval_eq (φ : ℝ → ℝ) (l : Fin 3) :
    sval spec φ l = if l = 0 then 2 * (φ (-2) + φ 0) else if l = 2 then 2 * (φ 0 + φ (-1)) else 4 * φ 0 := by
  fin_cases l <;> simp [sval, Fin.sum_univ_two] <;> ring

theorem welfare_01 : (TC).welfare 0 = (TC).welfare 1 := by
  funext s b
  rcases b with i | x
  · simp
  · rw [welfare_inr, welfare_inr]
    fin_cases x <;> simp

theorem justified_all (l : Fin 3) : (TC).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  obtain ⟨h1, φ, -, h2⟩ := (superior_iff_val spec).1 hs
  have hid := h1 id chooser_id
  have hmin := h1 _ (chooser_min 0)
  rw [val_eq, val_eq] at hid hmin h2
  fin_cases l <;> fin_cases l' <;>
    first
    | (norm_num [min_def] at hid; done)
    | (norm_num [min_def] at hmin; done)
    | (norm_num [min_def] at h2; done)

theorem J_eq : StepOrder.J TC = Set.univ := Set.eq_univ_of_forall justified_all

theorem vSup20 : VSuperior TC 2 0 := by
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [sval_eq, sval_eq]
    norm_num
    linarith [hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)]
  · rw [sval_eq, sval_eq]
    norm_num

theorem vSup12 : VSuperior TC 1 2 := by
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [sval_eq, sval_eq]
    norm_num
    linarith [hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)]
  · rw [sval_eq, sval_eq]
    norm_num

theorem vSup10 : VSuperior TC 1 0 := by
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [sval_eq, sval_eq]
    norm_num
    linarith [hφ.1 (show (-2 : ℝ) ≤ 0 by norm_num)]
  · rw [sval_eq, sval_eq]
    norm_num

theorem not_vSup_1 (l : Fin 3) : ¬ VSuperior TC l 1 :=
  not_vSuperior_of_le fun s b => by
    rcases b with i | x
    · simp
    · rw [suffering_inr, suffering_inr]
      have : spec.suffering 1 s x = 0 := by fin_cases x <;> simp
      rw [this]
      exact spec.suffering_nonneg l s x

theorem not_excused_02 : ¬ ExcusedV TC id 0 2 := by
  intro h
  obtain ⟨T, hT⟩ := h.exists
  have := hT id chooser_id
  change (TC).value T id 2 ≤ (TC).value T id 0 at this
  rw [Suffering.value_eq, Suffering.value_eq, val_eq, val_eq] at this
  norm_num at this

theorem not_excused_21 : ¬ ExcusedV TC id 2 1 := by
  intro h
  obtain ⟨T, hT⟩ := h.exists
  have := hT _ (chooser_min 0)
  change (TC).value T (fun x => min x 0) 1 ≤ (TC).value T (fun x => min x 0) 2 at this
  rw [Suffering.value_eq, Suffering.value_eq, val_eq, val_eq] at this
  norm_num [min_def] at this

theorem excused_01 : ExcusedV TC id 0 1 := by
  show PrefersP TC ((TC).welfare 0) ((TC).welfare 1)
  exact prefersP_of_eq welfare_01

theorem passes_iff (l : Fin 3) : SufferingTest TC id Set.univ l ↔ l = 1 := by
  constructor
  · intro h
    by_contra hl
    fin_cases l
    · exact not_excused_02 (h 2 trivial vSup20)
    · exact hl rfl
    · exact not_excused_21 (h 1 trivial vSup12)
  · rintro rfl l' _ hs
    exact (not_vSup_1 l' hs).elim

theorem pair_both : ∀ l ∈ ({0, 1} : Set (Fin 3)), SufferingTest TC id {0, 1} l := by
  intro l hl l' hl' hs
  rcases hl with rfl | hl
  · rcases hl' with rfl | hl'
    · exact (superiorP_irrefl _ hs).elim
    · obtain rfl := Set.mem_singleton_iff.1 hl'
      exact excused_01
  · obtain rfl := Set.mem_singleton_iff.1 hl
    exact (not_vSup_1 l' hs).elim

theorem not_profileBased (cap : (world spec.kind).Being → Prop) :
    ¬ ProfileBased TC (fun S => {l | l ∈ S ∧ sufferingG TC cap S l}) := by
  intro h
  have e := sufferingG_of_sep (small_sep spec) cap (Set.univ : Set (Fin 3))
  have e1 : ∀ l, sufferingG TC cap Set.univ l ↔ SufferingTest TC id Set.univ l := fun l => by rw [e]
  have h1 : (1 : Fin 3) ∈ {l | l ∈ Set.univ ∧ sufferingG TC cap Set.univ l} :=
    ⟨trivial, (e1 1).2 ((passes_iff 1).2 rfl)⟩
  have h0 := (h Set.univ 0 1 trivial trivial welfare_01).2 h1
  exact absurd ((passes_iff 0).1 ((e1 0).1 h0.2)) (by decide)

theorem drops_justified : (TC).Justified 0 ∧ ¬ SufferingTest TC id (StepOrder.J TC) 0 := by
  refine ⟨justified_all 0, fun h => ?_⟩
  rw [J_eq] at h
  exact absurd ((passes_iff 0).1 h) (by decide)

theorem floor_all (l : Fin 3) : Floor TC (-1) l := by
  intro s b
  rcases b with i | x
  · simp
  · rw [welfare_inr]
    fin_cases l <;> fin_cases x <;> norm_num

theorem free_all (compt : (TC).State → (world spec.kind).Being → Prop) (l : Fin 3) :
    FreedomTest TC compt l :=
  freedomTest_of_free _ fun _ _ => trivial

theorem rights_all (l : Fin 3) : RightsTest TC l :=
  rightsTest_of_same_holds _ fun _ _ _ _ _ => iff_of_true trivial trivial

theorem step1_needed (compt : (TC).State → (world spec.kind).Being → Prop) :
    OrderOfDecision TC id (StepOrder.J TC) compt (-1) = {1} ∧
      (0 : Fin 3) ∈ undom [FreedomTest TC compt, RightsTest TC, Floor TC (-1)] (StepOrder.J TC) := by
  have hall : ∀ l, ∀ P ∈ [FreedomTest TC compt, RightsTest TC, Floor TC (-1)], P l := by
    intro l P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact free_all compt l
    · exact rights_all l
    · exact floor_all l
  refine ⟨Set.Subset.antisymm (fun l hl => ?_) fun l hl => ?_, ⟨justified_all 0, fun b _ =>
    StepsMin.not_dom_of_all fun P hP _ => hall 0 P hP⟩⟩
  · by_contra hne
    have hne' : l ≠ 1 := hne
    refine hl.2 1 (justified_all 1) ⟨fun P hP _ => ?_, SufferingTest TC id (StepOrder.J TC), List.mem_cons_self .., ?_, ?_⟩
    · simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · rw [J_eq]; exact (passes_iff 1).2 rfl
      · exact free_all compt 1
      · exact rights_all 1
      · exact floor_all 1
    · rw [J_eq]; exact (passes_iff 1).2 rfl
    · rw [J_eq]; exact fun h => hne' ((passes_iff l).1 h)
  · rw [Set.mem_singleton_iff.1 hl]
    refine ⟨justified_all 1, fun b _ => StepsMin.not_dom_of_all fun P hP _ => ?_⟩
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · rw [J_eq]; exact (passes_iff 1).2 rfl
    · exact free_all compt 1
    · exact rights_all 1
    · exact floor_all 1

theorem step1_needed_G (cap : (world spec.kind).Being → Prop) (compt : (TC).State → (world spec.kind).Being → Prop)
    (lift : (TC).Law → (world spec.kind).Being → (world spec.kind).Liberty → (TC).Law) :
    orderG TC cap compt lift (-1) = {1} := by
  rw [orderG_of_sep (small_sep spec)]
  exact (step1_needed compt).1

end Three

namespace Twin1

open MinCascadeModels.Twin1 Suffering

theorem both_pass (l : Bool) : SufferingTest (contract spec) id (StepOrder.J (contract spec)) l := by
  intro l' _ hs
  show PrefersP (contract spec) ((contract spec).welfare l) ((contract spec).welfare l')
  cases l <;> cases l'
  · exact prefersP_of_eq rfl
  · exact prefersP_of_eq welfare_eq.symm
  · exact prefersP_of_eq welfare_eq
  · exact prefersP_of_eq rfl

end Twin1

namespace Ind

open EqualRights.Worlds

local notation "IC" => Indivisible.C

theorem su_all (A : ((IC).State → (world Indivisible.cap).Being → ℝ) → (IC).State → (world Indivisible.cap).Being → ℝ)
    (S : Set Indivisible.Law) (l : Indivisible.Law) : SufferingTest IC A S l :=
  sufferingTest_of_const fun _ _ => rfl

def mir : Indivisible.Law → Indivisible.Law
  | .u => .u'
  | .u' => .u
  | .n => .n
  | .lot => .lot

theorem mir_mir (l : Indivisible.Law) : mir (mir l) = l := by cases l <;> rfl

open Classical in

def swap01 : SwapOf IC 0 1 where
  act := Function.Involutive.toPerm mir mir_mir
  τ := Equiv.swap 0 1
  prob_τ _ := rfl
  capable_σ r := by show (r = 0 ∧ ((0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1)) ↔ (r = 0 ∧ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1)); simp
  feasible_act _ := Iff.rfl
  welfare_act l s c := by
    show Indivisible.w (mir l) _ c - 0 = Indivisible.w l s _ - 0
    cases l <;> fin_cases s <;> fin_cases c <;> simp [mir, Indivisible.w, Equiv.swap_apply_def]
  suffering_act _ _ _ := rfl
  holds_act l c r := by
    show Indivisible.H (mir l) c r ↔ Indivisible.H l _ r
    cases l <;> fin_cases c <;> simp [mir, Indivisible.H, Equiv.swap_apply_def]
  power_act _ _ _ _ := rfl

theorem alike01 : AlikeV IC 0 1 := alikeV_of_swapOf (by show chanceW 0 = chanceW 1; simp [chanceW]) swap01

theorem tfV (compt : (IC).State → (world Indivisible.cap).Being → Prop) (l : Indivisible.Law) :
    FreedomTest IC compt l :=
  freedomTest_of_free _ fun _ _ => trivial

theorem rights_lotV : RightsTest IC .lot := fun _ _ _ hb hb' _ => iff_of_true hb.2 hb'.2

theorem not_rights_uV : ¬ RightsTest IC .u :=
  not_rightsTest_of_alike IC (r := 0) (AlikeReading.AlikeR.alikeAt alike01 Indivisible.justified_u.1) ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩ rfl
    (by show ¬ ((1 : Fin 4) = 0); decide)

theorem step4_needed_of
    (A : ((IC).State → (world Indivisible.cap).Being → ℝ) → (IC).State → (world Indivisible.cap).Being → ℝ)
    (hal : AlikeR IC A 0 1) (compt : (IC).State → (world Indivisible.cap).Being → Prop)
    (t : ℝ) :
    Indivisible.Law.u ∈ undom [SufferingTest IC A (StepOrder.J IC), FreedomTest IC compt, Floor IC t] (StepOrder.J IC) ∧
      Indivisible.Law.u ∉ OrderOfDecision IC A (StepOrder.J IC) compt t := by
  refine ⟨⟨Indivisible.justified_u, fun b _ => StepsMin.not_dom_of_all fun P hP hPb => ?_⟩, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact su_all A _ _
    · exact tfV compt _
    · exact (StepsMin.Ind.floor_iff t _).2 ((StepsMin.Ind.floor_iff t b).1 hPb)
  · refine h.2 .lot Indivisible.justified_lot ⟨fun P hP hPu => ?_, RightsTestR IC A,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rights_lotV.toR,
      AlikeReading.not_rightsTestR_of_alike (r := 0) (hal.alikeAt Indivisible.justified_u.1)
        ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩ rfl (by show ¬ ((1 : Fin 4) = 0); decide)⟩
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact su_all A _ _
    · exact tfV compt _
    · exact rights_lotV.toR
    · exact (StepsMin.Ind.floor_iff t _).2 ((StepsMin.Ind.floor_iff t _).1 hPu)

theorem step4_needed_bot (compt : (IC).State → (world Indivisible.cap).Being → Prop)
    (lift : (IC).Law → (world Indivisible.cap).Being → (world Indivisible.cap).Liberty → (IC).Law) (t : ℝ) :
    Indivisible.Law.u ∈ undom [sufferingG IC (fun _ => False) (JG IC (fun _ => False)),
        FreedomTest IC compt, Floor IC t] (JG IC (fun _ => False)) ∧
      Indivisible.Law.u ∉ orderG IC (fun _ => False) compt lift t := by
  have h := step4_needed_of ((IC).apgProfile (fun _ => False))
    (by rw [show (IC).apgProfile (fun _ => False) = id from funext apgProfile_bot]; exact alike01) compt t
  rw [← JG_bot] at h
  exact h

theorem sep : (IC).Separating := by
  intro s s' h
  have h0 := congrFun h 0
  simp only [Contract.conduct, decide_eq_decide] at h0
  have hb : ∀ x : Fin 2, badW x 0 ↔ x = 0 := fun x => by
    unfold badW
    fin_cases x <;> simp
  rw [hb, hb] at h0
  fin_cases s <;> fin_cases s' <;> simp_all

theorem step4_needed_sep (cap : (world Indivisible.cap).Being → Prop)
    (compt : (IC).State → (world Indivisible.cap).Being → Prop)
    (lift : (IC).Law → (world Indivisible.cap).Being → (world Indivisible.cap).Liberty → (IC).Law) (t : ℝ) :
    Indivisible.Law.u ∈ undom [sufferingG IC cap (JG IC cap), FreedomTest IC compt, Floor IC t]
        (JG IC cap) ∧
      Indivisible.Law.u ∉ orderG IC cap compt lift t := by
  have h := step4_needed_of ((IC).apgProfile cap)
    (by rw [show (IC).apgProfile cap = id from funext (apgProfile_of_sep sep cap)]; exact alike01) compt t
  rw [← JG_of_sep sep cap] at h
  exact h

end Ind

end Lex.CoreOD

#print axioms Lex.CoreOD.exists_sufferingTest
#print axioms Lex.CoreOD.excuse_only_ties
#print axioms Lex.CoreOD.excusedV_apg_iff_excusedF
#print axioms Lex.CoreOD.sufferingG_iff_veiledProtectsF_in
#print axioms Lex.CoreOD.excusedV_of_validChoice
#print axioms Lex.CoreOD.sufferingG_of_valid
#print axioms Lex.CoreOD.not_excusedV_of_own_lt
#print axioms Lex.CoreOD.excuse_only_ties_G
#print axioms Lex.CoreOD.orderG_bot
#print axioms Lex.CoreOD.orderG_of_sep
#print axioms Lex.CoreOD.undom_ofFn_eq_undominated
#print axioms Lex.CoreOD.orderOfDecision_eq_iUnion_run
#print axioms Lex.CoreOD.orderG_eq_iUnion_run
#print axioms Lex.CoreOD.deletion_eq
#print axioms Lex.CoreOD.worthOfficeBy_of_worthOffice
#print axioms Lex.CoreOD.worthOfficeBy_apg
#print axioms Lex.CoreOD.deletionG
#print axioms Lex.CoreOD.deletionAcross
#print axioms Lex.CoreOD.small_sep
#print axioms Lex.CoreOD.Three.justified_all
#print axioms Lex.CoreOD.Three.passes_iff
#print axioms Lex.CoreOD.Three.pair_both
#print axioms Lex.CoreOD.Three.not_profileBased
#print axioms Lex.CoreOD.Three.drops_justified
#print axioms Lex.CoreOD.Three.step1_needed
#print axioms Lex.CoreOD.Three.step1_needed_G
#print axioms Lex.CoreOD.Twin1.both_pass
#print axioms Lex.CoreOD.Ind.step4_needed_of
#print axioms Lex.CoreOD.Ind.step4_needed_bot
#print axioms Lex.CoreOD.Ind.sep
#print axioms Lex.CoreOD.Ind.step4_needed_sep
