import Lex.Clauses.Criminal_1

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section Totals

open Step1Veiled Suffering

def ListedByTotals (nP nV a b : ℝ) (c : Bool) : Prop := c = true ↔ nP * a < nV * b

def ListedByTotalsFix (nP nV a b : ℝ) (c : Bool) : Prop := c = true ↔ nP * a < nV * b ∨ (nP * a = nV * b ∧ a < b)

theorem listedByTotalsFix_iff (M : TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x) (c : Bool) :
    ListedByTotalsFix M.n M.m M.y M.x c ↔
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {!c} := by
  obtain ⟨h1, h2⟩ := M.order_veiled ht0 htx hyx
  unfold ListedByTotalsFix
  rcases lt_or_ge ((M.m : ℝ) * M.x) (M.n * M.y) with h | h
  · rw [h1 h, Set.singleton_eq_singleton_iff]
    have hn : ¬ ((M.n : ℝ) * M.y < M.m * M.x ∨ ((M.n : ℝ) * M.y = M.m * M.x ∧ M.y < M.x)) := by
      rintro (h' | ⟨h', -⟩) <;> linarith
    cases c <;> simp [hn]
  · rw [h2 h, Set.singleton_eq_singleton_iff]
    have hy : (M.n : ℝ) * M.y < M.m * M.x ∨ ((M.n : ℝ) * M.y = M.m * M.x ∧ M.y < M.x) := by
      rcases h.lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', hyx⟩
    cases c <;> simp [hy]

theorem listedByTotals_gap (nP nV a b : ℝ) (heq : nP * a = nV * b) (hab : a < b) :
    ¬ ListedByTotals nP nV a b true ∧ ListedByTotalsFix nP nV a b true := by
  refine ⟨fun h => absurd (h.1 rfl) (by rw [heq]; exact lt_irrefl _), ?_⟩
  exact ⟨fun _ => Or.inr ⟨heq, hab⟩, fun _ => rfl⟩

theorem tg_listed_set (M : TGData) (hyx : M.y < M.x) :
    (M.n * M.y ≤ M.m * M.x → {c : Bool | (contract M.spec).Justified (!c)} = {true}) ∧
      (M.m * M.x < M.n * M.y → {c : Bool | (contract M.spec).Justified (!c)} = Set.univ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext c
    have e := Set.ext_iff.1 ((tg_justified_set M hyx).1 h) (!c)
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff] at e
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, e]
    cases c <;> simp
  · ext c
    rw [Set.mem_ofPred_eq]
    exact iff_of_true ((M.split h hyx).1 _) (Set.mem_univ _)

end Totals

section R8

variable {W : World} {C : Contract W}

open CriminalGeneral

def R8_1 (lD c : C.Law) : Prop := c = lD

theorem R8_1_iff {lN lD : C.Law} {x y : W.Being} (h : EasyRescue C lN lD x y) (hm : C.feasible = {lD, lN})
    (c : C.Law) : R8_1 lD c ↔ C.Justified c :=
  (pick2 hm (h.noDuty_not_justified (by rw [hm]; simp)) c).symm

def R8_3 (Ec EH : ℝ) : Prop := EH ≤ Ec

theorem R8_3_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b y : W.Being} {x : W.Liberty} (hby : b ≠ y) (hch : C.chance b = C.chance y) (c H : C.State → ℝ)
    (hc : ∀ s, 0 ≤ c s) (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a) :
    R8_3 (∑ s ∈ C.states, C.prob s * c s) (∑ s ∈ C.states, C.prob s * H s) ↔
      ∀ᶠ T in atTop, C.value T id l ≤ Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) := by
  have hw := duty_weighing (compt := compt) hby hch c H hc hb hy hrest
  have hχ := C.chance_pos b
  constructor
  · intro h
    refine hw.mono fun T hT => ?_
    have : 0 ≤ C.chance b * (∑ s ∈ C.states, C.prob s * c s - ∑ s ∈ C.states, C.prob s * H s) :=
      mul_nonneg hχ.le (by unfold R8_3 at h; linarith)
    linarith
  · intro h
    by_contra hn
    unfold R8_3 at hn
    push Not at hn
    obtain ⟨T, h1, h2⟩ := (h.and hw).exists
    have : C.chance b * (∑ s ∈ C.states, C.prob s * c s - ∑ s ∈ C.states, C.prob s * H s) < 0 :=
      mul_neg_of_pos_of_neg hχ (by linarith)
    linarith

def R8_4 (c p F : ℝ) : Prop := F = c / p

theorem R8_4_iff {c p : ℝ} (hp : 0 < p) (F : ℝ) : R8_4 c p F ↔ IsLeast {S | Rescues c p S} F := by
  have e : {S | Rescues c p S} = Set.Ici (c / p) := by
    ext S; simp [rescues_iff hp]
  rw [e, R8_4]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

end R8

section R9

open CriminalGeneral

def R9_1 (a : Act) (x : ℝ) : Prop := x = a.g / (a.p * a.π)

theorem R9_1_iff (a : Act) (x : ℝ) : R9_1 a x ↔ IsLeast {y | a.Deters y} x := by
  have e : {y | a.Deters y} = Set.Ici a.least := by
    ext y; simp [a.deters_iff]
  rw [e, R9_1, ← Act.least]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

def R9_2 (a : Act) : Prop := a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g

theorem R9_2_iff (a : Act) (hneg : a.g ≤ a.π * a.h) : R9_2 a ↔ a.Listed False := by
  rw [a.listed_iff, R9_2]
  exact ⟨fun h => ⟨Or.inr hneg, h⟩, fun h => h.2⟩

variable {W : World} {C : Contract W}

def R9_3 (l c : C.Law) : Prop := c = l

theorem R9_3_iff (L : Contract.Ledger C) {l l' : C.Law} (hact : C.act l = C.act l')
    (hb : ∀ s b, L.burden l s b = L.burden l' s b) (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.receipt l' s b < L.receipt l s b) (hm : C.feasible = {l, l'}) (c : C.Law) :
    R9_3 l c ↔ C.Justified c :=
  (pick2_sup hm (L.transfer_superior hact hb hr hlt) c).symm

def R9_4 (L : Mind → ℝ) : Prop :=
  L .none < L .negligence ∧ L .negligence < L .recklessness ∧ L .recklessness < L .knowledge ∧
    L .recklessness < L .purpose

theorem R9_4_iff (eh L : Mind → ℝ) (h1 : eh .none < eh .negligence) (h2 : eh .negligence < eh .recklessness)
    (h3 : eh .recklessness < eh .knowledge) (h4 : eh .knowledge = eh .purpose) :
    R9_4 L ↔ Proportionality.MarginalDeterrence eh L := by
  rw [grading_iff]
  unfold Proportionality.IncreasingInHarm R9_4
  constructor
  · rintro ⟨a1, a2, a3, a4⟩ a a' h
    cases a <;> cases a' <;> linarith
  · intro h
    exact ⟨h _ _ h1, h _ _ h2, h _ _ h3, h _ _ (by linarith)⟩

end R9

section R10_13

variable {W : World} {C : Contract W}

open CriminalGeneral

def R10_1 (lC c : C.Law) : Prop := c = lC

theorem R10_1_iff (L : Contract.Ledger C) {lC lU : C.Law} (hm : C.feasible = {lC, lU}) (hact : C.act lC = C.act lU)
    (hb : ∀ s b, L.burden lC s b ≤ L.burden lU s b) (hr : ∀ s b, L.receipt lU s b ≤ L.receipt lC s b)
    (hlt : ∃ s b, L.burden lC s b < L.burden lU s b) (c : C.Law) : R10_1 lC c ↔ C.Justified c :=
  (pick2 hm (causation_required L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R11_1 (S Sa : ℝ) : Prop := Sa < S

theorem R11_1_iff (S Sa : ℝ) : R11_1 S Sa ↔ StrictMono (fun ψ => expSanction ψ S Sa) :=
  (attempt_marginal_iff S Sa).symm

def R11_2 (lD c : C.Law) : Prop := c = lD

theorem R11_2_iff {L : Contract.Ledger C} {lN lD : C.Law} {att : C.State → W.Being} (h : SameStarts L lN lD att)
    (hm : C.feasible = {lD, lN}) (c : C.Law) : R11_2 lD c ↔ C.Justified c :=
  (pick2 hm (h.noDefence_not_justified (by rw [hm]; simp)) c).symm

def R11_3_before (nP nV a b : ℝ) (c : Bool) : Prop := ListedByTotals nP nV a b c

def R11_3 (nP nV a b : ℝ) (P : Set Bool) : Prop :=
  (a < b → nP * a < nV * b → P = {true}) ∧
  (b ≤ a → nV * b < nP * a → P = {false}) ∧
  ((a < b ∧ nV * b < nP * a) ∨ (b < a ∧ nP * a < nV * b) → P = Set.univ) ∧
  (nP * a = nV * b → (a < b → P = {true}) ∧ (b < a → P = {false}) ∧ (a = b → P = Set.univ))

theorem R11_3_iff (M : Step1Veiled.TGData) (hyx : M.y < M.x) (P : Set Bool) :
    R11_3 M.n M.m M.y M.x P ↔ P = {c : Bool | (Suffering.contract M.spec).Justified (!c)} := by
  obtain ⟨h1, h2⟩ := tg_listed_set M hyx
  unfold R11_3
  constructor
  · rintro ⟨ha, -, hb, hc⟩
    rcases le_or_gt ((M.n : ℝ) * M.y) (M.m * M.x) with h | h
    · rw [h1 h]
      rcases h.lt_or_eq with h' | h'
      · exact ha hyx h'
      · exact (hc h').1 hyx
    · rw [h2 h]
      exact hb (Or.inl ⟨hyx, h⟩)
  · intro hP
    refine ⟨fun _ h => hP.trans (h1 h.le), fun h' _ => absurd h' (not_le.2 hyx), fun h => ?_,
      fun h => ⟨fun _ => hP.trans (h1 h.le), fun h' => absurd h' (not_lt.2 hyx.le), fun h' => absurd h' hyx.ne⟩⟩
    rcases h with ⟨-, h⟩ | ⟨h', -⟩
    · exact hP.trans (h2 h)
    · exact absurd h' (not_lt.2 hyx.le)

def R11_3_fix (nP nV a b : ℝ) (c : Bool) : Prop := ListedByTotalsFix nP nV a b c

theorem R11_3_fix_iff (M : Step1Veiled.TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x)
    (c : Bool) :
    R11_3_fix M.n M.m M.y M.x c ↔
      Step1Veiled.step6 (Suffering.contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (Step1Veiled.CascadeV (Suffering.contract M.spec) (StepOrder.instOf M.spec) t) = {!c} :=
  listedByTotalsFix_iff M ht0 htx hyx c

theorem R11_3_gap (nP nV a b : ℝ) (heq : nP * a = nV * b) (hab : a < b) :
    ¬ R11_3_before nP nV a b true ∧ R11_3_fix nP nV a b true :=
  listedByTotals_gap nP nV a b heq hab

def R12_1_before (nP nV a b : ℝ) (c : Bool) : Prop := ListedByTotals nP nV a b c

def R12_1 (nP nV a b : ℝ) (P : Set Bool) : Prop :=
  (a < b → nP * a < nV * b → P = {true}) ∧
  (b ≤ a → nV * b < nP * a → P = {false}) ∧
  (nP * a = nV * b → (a < b → P = {true}) ∧ (b < a → P = {false}) ∧ (a = b → P = Set.univ)) ∧
  (¬ (a < b ∧ nP * a < nV * b) → ¬ (b ≤ a ∧ nV * b < nP * a) → nP * a ≠ nV * b → P = Set.univ)

theorem R12_1_iff (M : Step1Veiled.TGData) (hyx : M.y < M.x) (P : Set Bool) :
    R12_1 M.n M.m M.y M.x P ↔ P = {c : Bool | (Suffering.contract M.spec).Justified (!c)} := by
  obtain ⟨h1, h2⟩ := tg_listed_set M hyx
  unfold R12_1
  constructor
  · rintro ⟨ha, -, hc, hd⟩
    rcases le_or_gt ((M.n : ℝ) * M.y) (M.m * M.x) with h | h
    · rw [h1 h]
      rcases h.lt_or_eq with h' | h'
      · exact ha hyx h'
      · exact (hc h').1 hyx
    · rw [h2 h]
      exact hd (fun h' => absurd h'.2 (not_lt.2 h.le)) (fun h' => absurd h'.1 (not_le.2 hyx)) h.ne'
  · intro hP
    refine ⟨fun _ h => hP.trans (h1 h.le), fun h' _ => absurd h' (not_le.2 hyx),
      fun h => ⟨fun _ => hP.trans (h1 h.le), fun h' => absurd h' (not_lt.2 hyx.le), fun h' => absurd h' hyx.ne⟩,
      fun hn _ hne => ?_⟩
    rcases le_or_gt ((M.n : ℝ) * M.y) (M.m * M.x) with h | h
    · rcases h.lt_or_eq with h' | h'
      · exact absurd ⟨hyx, h'⟩ hn
      · exact absurd h' hne
    · exact hP.trans (h2 h)

def R12_1_fix (nP nV a b : ℝ) (c : Bool) : Prop := ListedByTotalsFix nP nV a b c

theorem R12_1_fix_iff (M : Step1Veiled.TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x)
    (c : Bool) :
    R12_1_fix M.n M.m M.y M.x c ↔
      Step1Veiled.step6 (Suffering.contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (Step1Veiled.CascadeV (Suffering.contract M.spec) (StepOrder.instOf M.spec) t) = {!c} :=
  listedByTotalsFix_iff M ht0 htx hyx c

theorem R12_1_gap (nP nV a b : ℝ) (heq : nP * a = nV * b) (hab : a < b) :
    ¬ R12_1_before nP nV a b true ∧ R12_1_fix nP nV a b true :=
  listedByTotals_gap nP nV a b heq hab

def R12_2 (lS c : C.Law) : Prop := c = lS

theorem R12_2_iff (L : Contract.Ledger C) {lS lA : C.Law} (hm : C.feasible = {lS, lA}) (hact : C.act lS = C.act lA)
    (hb : ∀ s b, L.burden lS s b ≤ L.burden lA s b) (hr : ∀ s b, L.receipt lA s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lA s b) (c : C.Law) : R12_2 lS c ↔ C.Justified c :=
  (pick2 hm (association_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R12_3 (nP nV a b : ℝ) (c : Bool) : Prop := ListedByTotals nP nV a b c

def R12_3_fix (nP nV a b : ℝ) (c : Bool) : Prop := ListedByTotalsFix nP nV a b c

theorem R12_3_fix_iff (M : Step1Veiled.TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x)
    (c : Bool) :
    R12_3_fix M.n M.m M.y M.x c ↔
      Step1Veiled.step6 (Suffering.contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (Step1Veiled.CascadeV (Suffering.contract M.spec) (StepOrder.instOf M.spec) t) = {!c} :=
  listedByTotalsFix_iff M ht0 htx hyx c

theorem R12_3_gap (nP nV a b : ℝ) (heq : nP * a = nV * b) (hab : a < b) :
    ¬ R12_3 nP nV a b true ∧ R12_3_fix nP nV a b true :=
  listedByTotals_gap nP nV a b heq hab

def R13_2 (L : Role → ℝ) : Prop := L .aider < L .principal

theorem R13_2_iff (eh L : Role → ℝ) (h1 : eh .none < eh .aider) (h2 : eh .aider < eh .principal)
    (h0 : L .none < L .aider) : R13_2 L ↔ Proportionality.MarginalDeterrence eh L := by
  rw [aider_grading_iff eh L h1 h2, R13_2]
  exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩

def R13_3 (l c : C.Law) : Prop := c = l

theorem R13_3_iff (L : Contract.Ledger C) {l lT : C.Law} (hm : C.feasible = {l, lT}) (hact : C.act l = C.act lT)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lT s b) (hr : ∀ s b, L.receipt lT s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lT s b) (c : C.Law) : R13_3 l c ↔ C.Justified c :=
  (pick2 hm (tool_sanction_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

end R10_13

end Criminal
end Clauses
end Lex
