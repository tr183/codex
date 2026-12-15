import Lex.Clauses.Qual.FeaturesMarket
import Lex.Accountability
import Lex.Education
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section Step2

variable {W : World} {C : Contract W}

theorem freedom_keeps_lift {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) (hP : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) :
    KeptAlone I t lF :=
  (SettledFamilies.freedom_settles hJ hx hlift hfeas hu hF).2 hP

end Step2

section M100

variable {W : World} {C : Contract W}

def M100_1 (C : Contract W) (o d : W.Being) (E : C.State → Prop) : Prop :=
  abuseMass C o d E ≤ abuseMass C o o E

theorem M100_1_iff (o d : W.Being) (E : C.State → Prop) : M100_1 C o d E ↔ True := by
  refine iff_true_intro ?_
  unfold M100_1
  rw [abuseMass_of_together (BadTogether.refl o)]
  exact abuseMass_le o d E

def M100_2s (A K : ℝ) : Prop := ∀ D, Accountability.emValue A K D ≤ Accountability.emValue A K (A / K)

theorem M100_2s_iff {A K : ℝ} (hK : 0 < K) : M100_2s A K ↔ True :=
  iff_true_intro (Accountability.sunset_optimal hK)

def M100_2r (p H c : ℝ) : Prop := Accountability.renewLoss p H c 1 < Accountability.renewLoss p H c 0

theorem M100_2r_iff (p H c : ℝ) : M100_2r p H c ↔ c < p * (1 - p) * H :=
  Accountability.renew_by_other_iff p H c

end M100

section Education

variable {W : World} {C : Contract W}

def M116_2 (lF : C.Law) : Prop := Void lF

theorem M116_2_iff {lI lF : C.Law} {m : ℝ} (hlI : lI ∈ C.feasible) (hR : Regressive C lF lI m)
    (hloss : ∃ s b, C.welfare lF s b < C.welfare lI s b) (hnet : ∀ᶠ T in atTop, netGain C lF lI T ≤ 0) :
    M116_2 lF ↔ True :=
  iff_true_intro (Education.freeTuition_not_justified hlI hR hloss hnet)

def M117_1 (lF lE : C.Law) : Prop := C.Superior lE lF ∧ Void lF

theorem M117_1_iff {k t : W.Being} {lF lE : C.Law} (h : Contract.GuardianCheck C k t lF lE) (hk : W.actor k)
    (hlE : lE ∈ C.feasible) : M117_1 lF lE ↔ True :=
  iff_true_intro ⟨Education.compulsory_superior h hk, Education.parentalAbsolute_not_justified h hk hlE⟩

def M117_4 (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ¬ Contract.ExAnteFreedom C compt lift l

theorem M117_4_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : M117_4 compt lift l ↔ True :=
  iff_true_intro (Education.compulsion_ends_with_capacity hb hx hf hothers hgain)

end Education

section M118

variable {W : World} {C : Contract W}

def M118_1 (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := KeptAlone I t lF

theorem M118_1_iff {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) (hP : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) :
    M118_1 I t lF ↔ True :=
  iff_true_intro (freedom_keeps_lift hJ hx hlift hfeas hu hF hP)

open Classical in

def M118_2 (lP : C.Law) (r : W.Being) (Sstar Rgood Rbad m : ℝ) : Prop :=
  C.Justified lP →
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤ (∑ s ∈ C.states, C.prob s) * (Sstar - m)

theorem M118_2_iff {G : Finset W.Being} {lV lP : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
    (hR : Contract.Regulation C G lV lP base m y) (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being}
    {Sstar Rgood Rbad : ℝ} (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood)
    (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) : M118_2 lP r Sstar Rgood Rbad m ↔ True :=
  iff_true_intro fun h => Education.provision_capture_test hR h hlV hG hgood hbadr

def M118_3 (lS : C.Law) : Prop := Void lS

theorem M118_3_iff {lO lS : C.Law} {m : ℝ} (hlO : lO ∈ C.feasible) (hR : Regressive C lS lO m)
    (hloss : ∃ s b, C.welfare lS s b < C.welfare lO s b) (hnet : ∀ᶠ T in atTop, netGain C lS lO T ≤ 0) :
    M118_3 lS ↔ True :=
  iff_true_intro (Education.selection_not_justified hlO hR hloss hnet)

def M118_4s (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := KeptAlone I t lF

theorem M118_4s_iff {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF) (hP : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) :
    M118_4s I t lF ↔ True :=
  iff_true_intro (freedom_keeps_lift hJ hx hlift hfeas hu hF hP)

def M118_4a (I : Institutions C) (t : ℝ) (lE : C.Law) : Prop := KeptAlone I t lE

theorem M118_4a_iff {I : Institutions C} {t : ℝ} {lE lU : C.Law}
    (h3 : stepChecks C I {l | C.Justified l} = {lE, lU}) (hE : EqualRightsAmong C (Alike C lE) lE)
    (hU : ¬ EqualRightsAmong C (Alike C lU) lU) : M118_4a I t lE ↔ True :=
  iff_true_intro (SettledFamilies.rights_settles h3 hE hU)

end M118

end Market
end Qual
end Clauses
end Lex
