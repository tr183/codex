import Lex.Clauses.Qual.FeaturesMarket
import Lex.Securities
import Lex.SecuritiesII
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M126

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

def M126_2 (lP : C.Law) : Prop := Void lP

theorem M126_2_iff {v : C.State → ι → ℝ} {lP lT : C.Law} {Rich Able : ι → Prop}
    (hP : Contract.Alloc C G lP I base v fun _ i => Rich i) (hTt : Contract.Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hable : ∀ s, ∀ i ∈ I, Able i → 0 ≤ v s i) (hunable : ∀ s, ∀ i ∈ I, ¬ Able i → v s i ≤ 0)
    (herr : ∃ s, ∃ i ∈ I, (Rich i ∧ ¬ Able i ∧ v s i < 0) ∨ (Able i ∧ ¬ Rich i ∧ 0 < v s i))
    (hS : Contract.SharesGain C G lP lT) : M126_2 lP ↔ True :=
  iff_true_intro (SecuritiesII.proxy_not_justified_of_sharesGain hP hTt hout hable hunable herr hS)

def M126_4 (V₁ V₂ e₁ e₂ : ℝ) : Prop := ¬ V₁ - e₁ < V₂ - e₂

theorem M126_4_iff {V₁ V₂ e₁ e₂ : ℝ} : M126_4 V₁ V₂ e₁ e₂ ↔ e₁ - e₂ ≤ V₁ - V₂ := by
  unfold M126_4
  rw [SecuritiesII.issuer_choice_errs_iff, not_lt]

theorem M126_4_floor {V₁ V₂ e : ℝ} (h : V₂ ≤ V₁) : M126_4 V₁ V₂ e e := by
  rw [M126_4_iff]
  linarith

def M126_5 (l : C.Law) (s : C.State) (b : W.Being) (a' : C.Action) : Prop := C.act l s b ≠ a'

theorem M126_5_iff {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p k : ℝ}
    (h : Choice C l s b a a' p k) (hb : W.actor b) (hs : C.selfish s b) (hk : 0 < k) : M126_5 l s b a' ↔ True :=
  iff_true_intro (Securities.selfish_relabels h hb hs hk)

end M126

section M127

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

def M127_1 (lK : C.Law) : Prop := Void lK

theorem M127_1_iff {v : C.State → ι → ℝ} {lK lI : C.Law} {Made Missed : C.State → ι → Prop}
    (hK : Contract.Alloc C G lK I base v fun s i => Made s i)
    (hI : Contract.Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b) (hv : ∀ s, ∀ i ∈ I, v s i ≤ 0)
    (hcatch : ∃ s, ∃ i ∈ I, Made s i ∧ ¬ Missed s i ∧ v s i < 0) (hS : Contract.SharesGain C G lK lI) :
    M127_1 lK ↔ True :=
  iff_true_intro (SecuritiesII.captured_audit_not_justified_of_sharesGain hK hI hout hv hcatch hS)

def M127_2 (I : Institutions C) (t : ℝ) (lA : C.Law) : Prop := KeptAlone I t lA

theorem M127_2_iff {I : Institutions C} {t : ℝ} {lA lN : C.Law} {a : C.Act}
    (h2 : stepFreedom C I {l | C.Justified l} = {lA, lN}) (hA : Independent I lA) (ha : C.coercive a)
    (hN : ∀ o o', o ∈ C.needs lN a → o' ∈ C.needs lN a → I.toControl.Same (I.holder o) (I.holder o')) :
    M127_2 I t lA ↔ True :=
  iff_true_intro (SettledFamilies.checks_settle_unilateral h2 hA ha hN)

end M127

section M130

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

def M130_1 (lV : C.Law) : Prop := Void lV

theorem M130_1_iff {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : Contract.Alloc C G lV I base (fun s i => priv s i + ext s i - cost s i) fun s i => cost s i < priv s i)
    (hM : Contract.Alloc C G lM I base (fun s i => priv s i + ext s i - cost s i)
      fun s i => 0 < priv s i + ext s i - cost s i)
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lM s b)
    (herr : ∃ s, ∃ i ∈ I, priv s i ≤ cost s i ∧ cost s i < priv s i + ext s i)
    (hS : Contract.SharesGain C G lV lM) : M130_1 lV ↔ True :=
  iff_true_intro (SecuritiesII.voluntary_clearing_not_justified_of_sharesGain hV hM hout herr hS)

def M130_1o (lB : C.Law) : Prop := Void lB

theorem M130_1o_iff {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : Contract.Alloc C G lB I base v fun _ _ => True) (hM : Contract.Alloc C G lM I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lM s b) (herr : ∃ s, ∃ i ∈ I, v s i < 0)
    (hS : Contract.SharesGain C G lB lM) : M130_1o lB ↔ True :=
  iff_true_intro (SecuritiesII.blanket_mandate_not_justified_of_sharesGain hB hM hout herr hS)

end M130

end Market
end Qual
end Clauses
end Lex
