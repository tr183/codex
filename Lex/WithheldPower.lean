import Lex.SmallTable
import Lex.SettledReadings
import Lex.MenuModels
import Lex.ConstRangesPairs

open Filter

namespace Lex.WithheldPower

open Contract MinCascade SettledReadings

variable {W : World}

def AddsNoProhibition (p q : Provision W) : Prop := ∀ b x, q.forbids b x → p.forbids b x

def withhold (p : Provision W) (who : W.Being → Prop) : Provision W :=
  { p with withholdsPower := fun b => p.withholdsPower b ∨ who b }

def voidAgreement (p : Provision W) (a b : W.Being) : Provision W := withhold p fun c => c = a ∨ c = b

def withDamages (p : Provision W) (k : W.Being → W.Liberty → ℝ) : Provision W :=
  { p with price := fun b x => p.price b x + k b x }

section Provisions

variable {C : Contract W} {prov : C.Law → Provision W}

theorem curtails_nothing_more (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l l' : C.Law}
    (h : AddsNoProhibition (prov l) (prov l')) {b : W.Being} {x : W.Liberty} (hf : C.free l b x) : C.free l' b x :=
  (hR l' b x).2 fun hq => (hR l b x).1 hf (h b x hq)

theorem free_iff_of_forbids (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l l' : C.Law}
    (h : (prov l').forbids = (prov l).forbids) (b : W.Being) (x : W.Liberty) : C.free l' b x ↔ C.free l b x :=
  by
  rw [hR l' b x, hR l b x]; show ¬ (prov l').forbids b x ↔ ¬ (prov l).forbids b x; rw [h]

theorem free_iff_withhold (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l l' : C.Law}
    {who : W.Being → Prop} (h : prov l' = withhold (prov l) who) (b : W.Being) (x : W.Liberty) :
    C.free l' b x ↔ C.free l b x := free_iff_of_forbids hR (by rw [h]; rfl) b x

theorem free_iff_voidAgreement (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l l' : C.Law}
    {a c : W.Being} (h : prov l' = voidAgreement (prov l) a c) (b : W.Being) (x : W.Liberty) :
    C.free l' b x ↔ C.free l b x := free_iff_of_forbids hR (by rw [h]; rfl) b x

theorem free_iff_withDamages (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l l' : C.Law}
    {k : W.Being → W.Liberty → ℝ} (h : prov l' = withDamages (prov l) k) (b : W.Being) (x : W.Liberty) :
    C.free l' b x ↔ C.free l b x := free_iff_of_forbids hR (by rw [h]; rfl) b x

theorem never_weighed {l l' : C.Law} (h : ∀ b x, C.free l' b x ↔ C.free l b x) {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) : ¬ ExactLift C l b x l' := fun he => hx ((h b x).1 he.frees)

theorem both_pass_freedom {l l' : C.Law} (h : ∀ b x, C.free l' b x ↔ C.free l b x) (hl : ∀ b x, C.free l b x)
    (compt : C.State → W.Being → Prop) : FreedomTest C compt l ∧ FreedomTest C compt l' :=
  ⟨freedomTest_of_free C hl, freedomTest_of_free C fun b x => (h b x).2 (hl b x)⟩

end Provisions

section Pair

theorem outdone_iff (s f r g s' f' r' g' : Prop) :
    ¬ (((s → s') ∧ (f → f') ∧ (r → r') ∧ (g → g')) ∧ (s' ∧ ¬ s ∨ f' ∧ ¬ f ∨ r' ∧ ¬ r ∨ g' ∧ ¬ g)) ↔
      (s ∧ ¬ s' ∨ f ∧ ¬ f' ∨ r ∧ ¬ r' ∨ g ∧ ¬ g') ∨ ((s' → s) ∧ (f' → f) ∧ (r' → r) ∧ (g' → g)) := by
  by_cases s <;> by_cases f <;> by_cases r <;> by_cases g <;> by_cases s' <;> by_cases f' <;> by_cases r' <;>
    by_cases g' <;> simp_all

theorem tie_iff {s f r g s' f' r' g' : Prop} (hF : f ↔ f') (hR : r ↔ r') :
    (s ∧ ¬ s' ∨ f ∧ ¬ f' ∨ r ∧ ¬ r' ∨ g ∧ ¬ g') ∨ ((s' → s) ∧ (f' → f) ∧ (r' → r) ∧ (g' → g)) ↔
      s ∧ ¬ s' ∨ g ∧ ¬ g' ∨ ((s' → s) ∧ (g' → g)) := by
  rw [propext hF, propext hR]
  by_cases s <;> by_cases s' <;> by_cases g <;> by_cases g' <;> simp_all

theorem pair_table {p q f g : Prop} (h : p → ¬ q) :
    ((((¬ q ∧ ¬ ¬ p) ∨ f ∧ ¬ g ∨ ((¬ p → ¬ q) ∧ (g → f))) ∧ ¬ ((¬ p ∧ ¬ ¬ q) ∨ g ∧ ¬ f ∨ ((¬ q → ¬ p) ∧ (f → g)))) ↔
      (p ∧ (g → f)) ∨ (¬ p ∧ ¬ q ∧ f ∧ ¬ g)) ∧
    ((((¬ q ∧ ¬ ¬ p) ∨ f ∧ ¬ g ∨ ((¬ p → ¬ q) ∧ (g → f))) ∧ ((¬ p ∧ ¬ ¬ q) ∨ g ∧ ¬ f ∨ ((¬ q → ¬ p) ∧ (f → g)))) ↔
      (p ∧ g ∧ ¬ f) ∨ (q ∧ f ∧ ¬ g) ∨ (¬ p ∧ ¬ q ∧ (f ↔ g))) := by
  by_cases p <;> by_cases q <;> by_cases f <;> by_cases g <;> simp_all

variable {C : Contract W} {prov : C.Law → Provision W}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop} {t : ℝ}
  {a b : C.Law}

theorem mem_od_pair_four :
    a ∈ OrderOfDecision C A {a, b} compt t ↔
      (SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b ∨ FreedomTest C compt a ∧ ¬ FreedomTest C compt b ∨
        RightsTestR C A a ∧ ¬ RightsTestR C A b ∨ Floor C t a ∧ ¬ Floor C t b) ∨
      ((SufferingTest C A {a, b} b → SufferingTest C A {a, b} a) ∧ (FreedomTest C compt b → FreedomTest C compt a) ∧
        (RightsTestR C A b → RightsTestR C A a) ∧ (Floor C t b → Floor C t a)) := by
  rw [MenuModels.od_eq_of_results (SufferingTest C A {a, b}) (FreedomTest C compt) (RightsTestR C A) (Floor C t)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl), ← outdone_iff]
  constructor
  · exact fun h => h.2 b (Or.inr rfl)
  · intro h
    refine ⟨Or.inl rfl, fun c hc => ?_⟩
    rcases hc with e | e
    · rw [e]
      rintro ⟨-, h | h | h | h⟩ <;> exact h.2 h.1
    · rw [Set.mem_singleton_iff.1 e]; exact h

theorem mem_od_pair_four' :
    b ∈ OrderOfDecision C A {a, b} compt t ↔
      (SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a ∨ FreedomTest C compt b ∧ ¬ FreedomTest C compt a ∨
        RightsTestR C A b ∧ ¬ RightsTestR C A a ∨ Floor C t b ∧ ¬ Floor C t a) ∨
      ((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧ (FreedomTest C compt a → FreedomTest C compt b) ∧
        (RightsTestR C A a → RightsTestR C A b) ∧ (Floor C t a → Floor C t b)) := by
  have h := mem_od_pair_four (A := A) (compt := compt) (t := t) (a := b) (b := a)
  rwa [Set.pair_comm b a] at h

theorem mem_od_pair (hF : FreedomTest C compt a ↔ FreedomTest C compt b) (hR : RightsTestR C A a ↔ RightsTestR C A b) :
    a ∈ OrderOfDecision C A {a, b} compt t ↔
      (SufferingTest C A {a, b} a ∧ ¬ SufferingTest C A {a, b} b) ∨ (Floor C t a ∧ ¬ Floor C t b) ∨
        ((SufferingTest C A {a, b} b → SufferingTest C A {a, b} a) ∧ (Floor C t b → Floor C t a)) := by
  rw [mem_od_pair_four]; exact tie_iff hF hR

theorem mem_od_pair' (hF : FreedomTest C compt a ↔ FreedomTest C compt b) (hR : RightsTestR C A a ↔ RightsTestR C A b) :
    b ∈ OrderOfDecision C A {a, b} compt t ↔
      (SufferingTest C A {a, b} b ∧ ¬ SufferingTest C A {a, b} a) ∨ (Floor C t b ∧ ¬ Floor C t a) ∨
        ((SufferingTest C A {a, b} a → SufferingTest C A {a, b} b) ∧ (Floor C t a → Floor C t b)) := by
  rw [mem_od_pair_four']; exact tie_iff hF.symm hR.symm

theorem od_pair_eq (hne : a ≠ b) :
    (OrderOfDecision C A {a, b} compt t = {a} ↔
      a ∈ OrderOfDecision C A {a, b} compt t ∧ b ∉ OrderOfDecision C A {a, b} compt t) ∧
    (OrderOfDecision C A {a, b} compt t = {b} ↔
      b ∈ OrderOfDecision C A {a, b} compt t ∧ a ∉ OrderOfDecision C A {a, b} compt t) ∧
    (OrderOfDecision C A {a, b} compt t = {a, b} ↔
      a ∈ OrderOfDecision C A {a, b} compt t ∧ b ∈ OrderOfDecision C A {a, b} compt t) := by
  have hsub : ∀ l ∈ OrderOfDecision C A {a, b} compt t, l = a ∨ l = b := fun l hl => by simpa using hl.1
  generalize OrderOfDecision C A {a, b} compt t = K at hsub ⊢
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h]; exact ⟨rfl, fun e => hne (Set.mem_singleton_iff.1 e).symm⟩
  · ext l
    refine ⟨fun hl => (hsub l hl).resolve_right fun e => h.2 (e ▸ hl), fun hl => ?_⟩
    rw [Set.mem_singleton_iff.1 hl]; exact h.1
  · rw [h]; exact ⟨rfl, fun e => hne (Set.mem_singleton_iff.1 e)⟩
  · ext l
    refine ⟨fun hl => (hsub l hl).resolve_left fun e => h.2 (e ▸ hl), fun hl => ?_⟩
    rw [Set.mem_singleton_iff.1 hl]; exact h.1
  · rw [h]; exact ⟨Or.inl rfl, Or.inr rfl⟩
  · ext l
    refine ⟨fun hl => hsub l hl, fun hl => ?_⟩
    rcases hl with e | e
    · rw [e]; exact h.1
    · rw [Set.mem_singleton_iff.1 e]; exact h.2

theorem suffering_pair :
    SufferingTest C A {a, b} a ↔
      (SuperiorP C (A (negS C b)) (A (negS C a)) → PrefersP C (A (C.welfare a)) (A (C.welfare b))) := by
  unfold SufferingTest ExcusedV
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, and_iff_right_iff_imp]
  exact fun _ h => absurd h (ConstRangesPairs.superiorP_irrefl _)

def Split (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (a b : C.Law) : Prop :=
  ¬ PrefersP C (A (C.welfare a)) (A (C.welfare b)) ∧ ¬ PrefersP C (A (C.welfare b)) (A (C.welfare a))

def SparesMore (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (a b : C.Law) : Prop :=
  SuperiorP C (A (negS C a)) (A (negS C b))

theorem SparesMore.not_symm (h : SparesMore C A a b) : ¬ SparesMore C A b a := ConstRangesPairs.superiorP_asymm h

theorem verdict (hne : a ≠ b) (hF : FreedomTest C compt a ↔ FreedomTest C compt b)
    (hR : RightsTestR C A a ↔ RightsTestR C A b) (hs : Split C A a b) :
    (OrderOfDecision C A {a, b} compt t = {a} ↔
      (SparesMore C A a b ∧ (Floor C t b → Floor C t a)) ∨
        (¬ SparesMore C A a b ∧ ¬ SparesMore C A b a ∧ Floor C t a ∧ ¬ Floor C t b)) ∧
    (OrderOfDecision C A {a, b} compt t = {b} ↔
      (SparesMore C A b a ∧ (Floor C t a → Floor C t b)) ∨
        (¬ SparesMore C A a b ∧ ¬ SparesMore C A b a ∧ Floor C t b ∧ ¬ Floor C t a)) ∧
    (OrderOfDecision C A {a, b} compt t = {a, b} ↔
      (SparesMore C A a b ∧ Floor C t b ∧ ¬ Floor C t a) ∨ (SparesMore C A b a ∧ Floor C t a ∧ ¬ Floor C t b) ∨
        (¬ SparesMore C A a b ∧ ¬ SparesMore C A b a ∧ (Floor C t a ↔ Floor C t b))) := by
  have sa : SufferingTest C A {a, b} a ↔ ¬ SparesMore C A b a := by
    rw [suffering_pair]; exact ⟨fun h h' => hs.1 (h h'), fun h h' => absurd h' h⟩
  have sb : SufferingTest C A {a, b} b ↔ ¬ SparesMore C A a b := by
    rw [Set.pair_comm a b, suffering_pair]; exact ⟨fun h h' => hs.2 (h h'), fun h h' => absurd h' h⟩
  have has : SparesMore C A a b → ¬ SparesMore C A b a := SparesMore.not_symm
  obtain ⟨e1, e2, e3⟩ := od_pair_eq (A := A) (compt := compt) (t := t) hne
  rw [e1, e2, e3, mem_od_pair hF hR, mem_od_pair' hF hR, sa, sb]
  have k1 := pair_table (f := Floor C t a) (g := Floor C t b) has
  have k2 := pair_table (f := Floor C t b) (g := Floor C t a) fun h : SparesMore C A b a => SparesMore.not_symm h
  refine ⟨k1.1, k2.1.trans ?_, k1.2⟩
  exact or_congr Iff.rfl ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem verdict_ex_post (hne : a ≠ b) (ha : ∀ x y, C.free a x y) (hb : ∀ x y, C.free b x y)
    (hh : ∀ x r, C.holds a x r ↔ C.holds b x r) (hT : AlikeReading.TiedAlike C id a b)
    (h1 : ¬ PrefersP C (C.welfare a) (C.welfare b))
    (h2 : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    (OrderOfDecision C id {a, b} compt t = {a} ↔
      (SuperiorP C (negS C a) (negS C b) ∧ (Floor C t b → Floor C t a)) ∨
        (¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a) ∧ Floor C t a ∧
          ¬ Floor C t b)) ∧
    (OrderOfDecision C id {a, b} compt t = {b} ↔
      (SuperiorP C (negS C b) (negS C a) ∧ (Floor C t a → Floor C t b)) ∨
        (¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a) ∧ Floor C t b ∧
          ¬ Floor C t a)) ∧
    (OrderOfDecision C id {a, b} compt t = {a, b} ↔
      (SuperiorP C (negS C a) (negS C b) ∧ Floor C t b ∧ ¬ Floor C t a) ∨
        (SuperiorP C (negS C b) (negS C a) ∧ Floor C t a ∧ ¬ Floor C t b) ∨
        (¬ SuperiorP C (negS C a) (negS C b) ∧ ¬ SuperiorP C (negS C b) (negS C a) ∧
          (Floor C t a ↔ Floor C t b))) :=
  verdict hne (iff_of_true (freedomTest_of_free C ha) (freedomTest_of_free C hb)) (AlikeReading.rightsTestR_congr hh hT)
    ⟨h1, h2⟩

theorem verdict_sustainable {ma mb : ℝ} (hne : a ≠ b) (hF : FreedomTest C compt a ↔ FreedomTest C compt b)
    (hR : RightsTestR C A a ↔ RightsTestR C A b) (hs : Split C A a b) (hma : ∀ u : ℝ, Floor C u a ↔ u ≤ ma)
    (hmb : ∀ u : ℝ, Floor C u b ↔ u ≤ mb) :
    (¬ SparesMore C A a b → ¬ SparesMore C A b a →
      (OrderOfDecision C A {a, b} compt (max ma mb) = {a} ↔ mb < ma) ∧
        (OrderOfDecision C A {a, b} compt (max ma mb) = {a, b} ↔ ma = mb)) ∧
    (SparesMore C A a b →
      (OrderOfDecision C A {a, b} compt (max ma mb) = {a} ↔ mb ≤ ma) ∧
        (OrderOfDecision C A {a, b} compt (max ma mb) = {a, b} ↔ ma < mb)) := by
  obtain ⟨v1, -, v3⟩ := verdict (A := A) (compt := compt) (t := max ma mb) hne hF hR hs
  have fa : Floor C (max ma mb) a ↔ mb ≤ ma := by rw [hma, max_le_iff]; simp
  have fb : Floor C (max ma mb) b ↔ ma ≤ mb := by rw [hmb, max_le_iff]; simp
  rw [v1, v3, fa, fb]
  refine ⟨fun h1 h2 => ⟨?_, ?_⟩, fun h => ?_⟩
  · simp only [h1, h2, false_and, not_false_eq_true, true_and, false_or, not_le]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  · simp only [h1, h2, false_and, not_false_eq_true, true_and, false_or]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rcases le_total ma mb with e | e
    · exact le_antisymm e (h.2 e)
    · exact le_antisymm (h.1 e) e
  · have h' := h.not_symm
    simp only [h, h', false_and, not_true_eq_false, true_and, or_false, not_le]
    refine ⟨⟨fun k => ?_, fun k _ => k⟩, ⟨fun k => k.2, fun k => ⟨k.le, k⟩⟩⟩
    rcases le_total ma mb with e | e
    · exact k e
    · exact e

theorem withheld_verdict {who : W.Being → Prop} (hne : a ≠ b)
    (hRead : K56Liberty.ForbidReading C fun l => (prov l).forbids) (hb : ∀ x y, ¬ (prov b).forbids x y)
    (hw : prov a = withhold (prov b) who) (hR : RightsTestR C A a ↔ RightsTestR C A b) (hs : Split C A a b) :
    (OrderOfDecision C A {a, b} compt t = {a} ↔
      (SparesMore C A a b ∧ (Floor C t b → Floor C t a)) ∨
        (¬ SparesMore C A a b ∧ ¬ SparesMore C A b a ∧ Floor C t a ∧ ¬ Floor C t b)) ∧
    (OrderOfDecision C A {a, b} compt t = {b} ↔
      (SparesMore C A b a ∧ (Floor C t a → Floor C t b)) ∨
        (¬ SparesMore C A a b ∧ ¬ SparesMore C A b a ∧ Floor C t b ∧ ¬ Floor C t a)) ∧
    (OrderOfDecision C A {a, b} compt t = {a, b} ↔
      (SparesMore C A a b ∧ Floor C t b ∧ ¬ Floor C t a) ∨ (SparesMore C A b a ∧ Floor C t a ∧ ¬ Floor C t b) ∨
        (¬ SparesMore C A a b ∧ ¬ SparesMore C A b a ∧ (Floor C t a ↔ Floor C t b))) := by
  have h := both_pass_freedom (free_iff_withhold hRead hw) (curtails_nothing_of prov hRead hb) compt
  exact verdict hne (iff_of_true h.2 h.1) hR hs

end Pair

namespace Example

open Lex.Checks.TwoOffices (world)
open SmallTable (mk value_eq valueP_eq rights negS_eq)

noncomputable def w (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l then 0 else if b = 0 then 3 else if b = 1 then -1 else 0

noncomputable abbrev cW : Contract world := mk w

def prov (l : Bool) : Provision world := if l then withhold noProvision fun b => b = (0 : Fin 5) else noProvision

theorem reading : K56Liberty.ForbidReading cW fun l => (prov l).forbids := by
  intro l b x
  cases l <;> exact iff_of_true trivial fun h => h

theorem split : Split cW id true false := by
  constructor
  · refine not_prefersP_of_util (Eventually.of_forall fun T => ?_)
    show valueP cW T id (w true) < valueP cW T id (w false)
    rw [valueP_eq, valueP_eq]
    simp [w, Fin.sum_univ_five]
  · intro h
    obtain ⟨T, hT⟩ := h.exists
    have h1 := hT _ (chooser_min 0)
    change valueP cW T _ (w true) ≤ valueP cW T _ (w false) at h1
    rw [valueP_eq, valueP_eq] at h1
    simp [w, Fin.sum_univ_five] at h1; norm_num at h1

theorem spares : SparesMore cW id true false := by
  show SuperiorP cW (negS cW true) (negS cW false)
  rw [negS_eq, negS_eq]
  refine superiorP_of_le (fun s b => ?_) ⟨(0 : Fin 3), (1 : Fin 5), ?_⟩
  · simp only [w, ite_true, min_self]
    exact min_le_right _ _
  · simp [w]

theorem kept (compt : cW.State → world.Being → Prop) (t : ℝ) :
    OrderOfDecision cW id {true, false} compt t = {true} := by
  refine (withheld_verdict (prov := prov) (who := fun b => b = (0 : Fin 5)) (by decide) reading (fun _ _ h => h) rfl
    (iff_of_true (rights _) (rights _)) split).1.2 (Or.inl ⟨spares, fun h s b => ?_⟩)
  have h1 : t ≤ w false 0 1 := h (0 : Fin 3) (1 : Fin 5)
  show t ≤ w true s b
  simp [w] at h1 ⊢; linarith

end Example

end Lex.WithheldPower
