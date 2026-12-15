import Lex.Clauses.Qual.FeaturesConst
import Lex.Clauses.Qual.FeaturesConst4
import Lex.Simplicity
import Lex.Admission
import Lex.ScaleRanges
import Lex.Standing
import Lex.Lineages
import Lex.LineageCharter
import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A1

def C1_7_split {Θ : Type*} (A : Set Θ) : Prop :=
  ∀ a b : Θ → (ℝ → ℝ) → ℝ, (∃ θ ∈ A, ∃ φ, Chooser φ ∧ a θ φ < b θ φ) → ¬ _root_.Admission.Beats A a b

theorem C1_7_split_iff {Θ : Type*} (A : Set Θ) : C1_7_split A ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => _root_.Admission.not_beats_of_reverse h⟩

def C1_7_scale {ι : Type*} (U V : ι → ℝ) : Prop := ∃ a c : ℝ, 0 < a ∧ ∀ i, V i = a * U i + c

theorem C1_7_scale_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {U V : ι → ℝ} :
    C1_7_scale U V ↔ ScaleRanges.SamePrefOn Finset.univ U V :=
  ScaleRanges.samePref_iff_affine.symm

theorem C1_7_scale_verdicts {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (w : κ → ℝ) {U V : ι → ℝ}
    (h : C1_7_scale U V) (x y : κ → ι) : ScaleRanges.AllPrefer w U x y ↔ ScaleRanges.AllPrefer w V x y :=
  ScaleRanges.allPrefer_samePref w (C1_7_scale_iff.1 h) x y

end A1

section A2

variable {W : World}

def C2_2 (C : Contract W) : Prop :=
  ∀ (S : Set C.Law) (l : C.Law), C.JustifiedWithin S l → ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ C.ParetoBetter l' l

theorem C2_2_iff (C : Contract W) : C2_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h ⟨l', hf, hS, hp⟩ => h.2.2 l' hf hS (Contract.superior_of_paretoBetter hp)⟩

end A2

section A3

variable {W : World}

open Simplicity

def C3_1 (C : Contract W) : Prop :=
  ∀ (K : Complexity C) (l : C.Law), UnnecessarilyComplex K l → ¬ C.Justified l

theorem C3_1_iff (C : Contract W) : C3_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => unnecessary_complexity_never_justified h⟩

def C3_4 (C : Contract W) : Prop :=
  ∀ (K : Complexity C) (l : C.Law) (m : C.Measure), l ∈ C.feasible → C.inForce l m → Dead K l m →
    ¬ C.Justified l ∧ C.without l m ∈ C.feasible ∧ C.Superior (C.without l m) l

theorem C3_4_iff (C : Contract W) : C3_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ K _ _ hl hm hd =>
    ⟨fun hj => justified_no_dead hj K _ hm hd, delete_dead hl hm hd⟩⟩

def C3_4b (C : Contract W) : Prop :=
  ∀ (lvl : ℕ → C.Law) (X : Loopholes C lvl) (n : ℕ) (a b : W.Being),
    (∀ s c, X.honest (n + 1) s c ≤ X.honest n s c) → a ∈ X.actors → X.harm n a b < X.harm (n + 1) a b →
      lvl n ∈ C.feasible → ¬ C.Justified (lvl (n + 1))

theorem C3_4b_iff (C : Contract W) : C3_4b C ↔ True :=
  ⟨fun _ => trivial, fun _ _ X _ _ _ hu ha hab hf => X.useless_branch_rejected hu ha hab hf⟩

end A3

section A4

variable {W : World}

def C4_1 (C : Contract W) : Prop :=
  ∀ lD lN : C.Law, lN ∈ C.feasible → ImpossibleDemand C lD lN → ¬ C.Justified lD

theorem C4_1_iff (C : Contract W) : C4_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hN X => X.not_justified hN⟩

def C4_2 (C : Contract W) : Prop := ∀ lD lN : C.Law, ImpossibleDemand C lD lN → C.Superior lN lD

theorem C4_2_iff (C : Contract W) : C4_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ X => X.superior⟩

def C4_3 (C : Contract W) : Prop :=
  ∀ (A : Set W.Being) (lD lN : C.Law), lN ∈ C.feasible → ∀ X : ImpossibleDemand C lD lN, X.On A → ¬ C.Justified lD

theorem C4_3_iff (C : Contract W) : C4_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hN X _ => X.not_justified hN⟩

end A4

section A5

variable {W : World}

def C5_3_once (κ : ℝ) (ν : W.Being → ℝ) : Prop := ∀ b, κ * ν b = 0

theorem C5_3_once_iff {C : Contract W} {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : C5_3_once κ ν ↔ Contract.ExactRule C (Standing.withEntity C κ ν) :=
  (Standing.withEntity_exact_iff hκ hν hy).symm

def C5_3_rep (cG κe : ℝ) : Prop := κe = cG

theorem C5_3_rep_iff {cG cy κe : ℝ} (hG : 0 < cG) (hy : 0 < cy) (hκ : 0 ≤ κe) :
    C5_3_rep cG κe ↔ (¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧
      ¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy)) :=
  (Standing.representative_exact_iff hG hy hκ).symm

def C5_6 {K : Type} (X : Standing.Candidates K) (st : X.U → ℝ) : Prop :=
  ∀ u u', X.cap u = X.cap u' → (0 < st u ↔ 0 < st u')

theorem C5_6_iff {K : Type} {X : Standing.Candidates K} {st : X.U → ℝ} (h : X.ByCap st) : C5_6 X st ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ he => Standing.onset_same h he⟩

def C5_7 (C : Contract W) (ω : W.Being → ℝ) : Prop := ∃ κ, 0 ≤ κ ∧ ∀ b, ω b = κ * C.chance b

theorem C5_7_iff (C : Contract W) (ω : W.Being → ℝ) (hω : ∀ b, 0 ≤ ω b) (b₀ : W.Being) :
    C5_7 C ω ↔ Contract.ExactRule C ω :=
  (Contract.exact_iff_proportional ω hω b₀).symm

def C5_10 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C5_10_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C5_10 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

def C5_11 (C : Contract W) : Prop := RecordDutyRule C

theorem C5_11_iff (C : Contract W) : C5_11 C ↔ True :=
  ⟨fun _ => trivial, fun _ => recordDutyRule C⟩

end A5

section A6

variable {W W' : World}

def C6_1 {C : Contract W} {C' : Contract W'} (_E : LifeEvent C C') (b : W.Being) (b' : W'.Being) : Prop :=
  (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b ∧ (copies b < copies b' → C'.chance b' < C.chance b)

theorem C6_1_iff {C : Contract W} {C' : Contract W'} (E : LifeEvent C C') {b : W.Being} {b' : W'.Being}
    (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) : C6_1 E b b' ↔ True :=
  ⟨fun _ => trivial, fun _ =>
    ⟨Lineages.fork_keeps_standing_of_event E hb hb', Lineages.fork_dilutes_of_event E hb hb'⟩⟩

def C6_2_ctrl {C : Contract W} (K : Control C) (e b : W.Being) : Prop :=
  W.lineage e = W.lineage b → K.owner (.inl e) ≠ K.owner (.inl b) → K.Same e b ∧ ¬ K.SameOwner e b

theorem C6_2_ctrl_iff {C : Contract W} (K : Control C) (e b : W.Being) : C6_2_ctrl K e b ↔ True :=
  ⟨fun _ => trivial, fun _ hL hown => Lineages.emancipated_same_not_owner hL hown⟩

def C6_2_new (C : Contract W) : Prop :=
  ∀ (lA lT : C.Law) (k t : W.Being), Contract.HarmInBadHands C lA lT k t → lT ∈ C.feasible → ¬ C.Justified lA

theorem C6_2_new_iff (C : Contract W) : C6_2_new C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hT => Lineages.emancipation_adding_rejected h hT⟩

def C6_4 [DecidableEq W'.Lineage] (V' : Finset W'.Being) (d : W'.Lineage → W.Lineage) : Prop :=
  Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)

theorem C6_4_iff [DecidableEq W.Lineage] [DecidableEq W'.Lineage] {C : Contract W} {C' : Contract W'}
    (E : LifeEvent C C') {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal)
    (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V) {V' : Finset W'.Being}
    (hV' : ∀ b ∈ V', W'.kind b ≠ .animal) (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hsurj : ∀ b ∈ V, ∃ b' ∈ V', d (W'.lineage b') = W.lineage b) :
    C6_4 V' d ↔ ∑ b ∈ V', C'.chance b ≤ ∑ b ∈ V, C.chance b := by
  constructor
  · intro h
    exact Lineages.total_le_of_event E hV hcl hV' hcl' d hmap h
  · intro hle
    by_contra hs
    have := Lineages.total_lt_of_split E.human E.single E.human' E.single' E.unit hV hcl hV' hcl' d hmap hsurj hs
    linarith

def C6_7a (w S d h : ℝ) : Prop := ∀ φ, Chooser φ → LineageCharter.vUnan φ w S d h ≤ LineageCharter.vChart φ w S d

theorem C6_7a_iff {w S d h : ℝ} (hS : 0 ≤ S) (hh : 0 < h) : C6_7a w S d h ↔ d ≤ 0 := by
  constructor
  · intro H
    by_contra hd
    push Not at hd
    have := LineageCharter.chart_cautious_lt (w := w) hd hS hh
    have := H _ (chooser_min w)
    linarith
  · intro hd φ hφ
    exact LineageCharter.chart_every_chooser hφ hd hS hh.le

end A6

section A7

variable {W : World}

def C7_1d_indep (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  ∀ a, C.coercive a → (∀ o o', o ∈ C.needs l a → o' ∈ C.needs l a → K.Same (holder o) (holder o')) →
    ¬ Contract.CheckedC C holder K l

theorem C7_1d_indep_iff (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) :
    C7_1d_indep C holder K l ↔ True :=
  ⟨fun _ => trivial, fun _ _ ha hU => SettledFamilies.not_checkedC_of_common_control ha hU⟩

end A7

end Const
end Qual
end Clauses
end Lex
