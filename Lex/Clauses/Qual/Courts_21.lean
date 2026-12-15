import Lex.Clauses.Qual.FeaturesCourts
import Lex.Litigation
import Lex.Profession
import Lex.SettledFamilies
import Lex.CourtsItems

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K61

def K61_1 (lN : C.Law) : Prop := ¬ C.Justified lN

theorem K61_1_imp {x y : W.Being} {cr co : ℝ} {lN lP : C.Law} (h : Contract.Abuse C x y cr co lN lP)
    (hx : W.actor x) (hcr : 0 ≤ cr) (hco : 0 < co) (hf : lP ∈ C.feasible) : K61_1 lN :=
  Litigation.discovery_not_justified h hx hcr hco hf

def K61_1keep (v cr co τ : ℝ) : Prop := cr + Litigation.shifted co τ < v

theorem K61_1keep_imp {v cr co τ : ℝ} (hτ : 0 ≤ τ) (hco : 0 ≤ co) (hv : cr + co < v) : K61_1keep v cr co τ :=
  Litigation.threshold_keeps hτ hco hv

def K61_3 (cr co τ m : ℝ) : Prop := cr + Litigation.shifted co τ < m → cr < τ

theorem K61_3_imp {cr co τ m : ℝ} (hm : m ≤ co) : K61_3 cr co τ m :=
  fun h => Litigation.worthless_needs hm h

end K61

section K62

def K62_1 (lI : C.Law) : Prop := ¬ C.Justified lI

theorem K62_1_imp {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ}
    {κ : C.State → ℝ} {lI lA : C.Law} [Nonempty C.State] (hI : Contract.Selects C G I w v κ lI fun _ => false)
    (hA : Contract.Selects C G I w v κ lA (Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hS : Contract.SharesGain C G lI lA) : K62_1 lI :=
  Litigation.collective_required_of_sharesGain hI hA hw hout hi hw₀ hv hS

def K62_2 (φ q h cj : ℝ) : Prop := (1 - φ) * q * h - cj < 0

theorem K62_2_iff (φ q h cj : ℝ) : K62_2 φ q h cj ↔ (1 - φ) * q * h < cj :=
  ⟨fun h' => by unfold K62_2 at h'; linarith, Litigation.opt_in_fails⟩

def K62_3 (φ R S δ : ℝ) : Prop := (1 - φ) * R - (1 - φ) * S ≤ (1 - φ) * δ

theorem K62_3_iff {φ R S δ : ℝ} (hφ : φ < 1) : K62_3 φ R S δ ↔ R - δ ≤ S := by
  have hp : 0 < 1 - φ := by linarith
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (1 - φ) * δ < (1 - φ) * (R - S) := mul_lt_mul_of_pos_left (by linarith) hp
    unfold K62_3 at h
    nlinarith
  · exact Litigation.approval_bound hφ.le

def K62_4 (φ S S' : ℝ) : Prop := φ * S < φ * S'

theorem K62_4_iff {φ S S' : ℝ} (hφ : 0 < φ) : K62_4 φ S S' ↔ S < S' := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    unfold K62_4 at h
    nlinarith [mul_le_mul_of_nonneg_left hc hφ.le]
  · exact Litigation.share_fee_monotone hφ

end K62

section K63

def K63_1 (q x c f : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → q * φ (x - c) + (1 - q) * φ (-c) ≤ q * φ ((1 - f) * x) + (1 - q) * φ 0

theorem K63_1_imp {q x c f : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ c) (hqx : c ≤ q * x)
    (hf : f * (q * x) = c) : K63_1 q x c f :=
  fun _ hφ => Litigation.contingency_insures hφ hq0 hq1 hc hqx hf

def K63_1all (q x c f : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, Chooser φ ∧ q * φ (x - c) + (1 - q) * φ (-c) < q * φ ((1 - f) * x) + (1 - q) * φ 0

theorem K63_1all_imp {q x c f : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hqx : c ≤ q * x)
    (hf : f * (q * x) = c) : K63_1all q x c f :=
  Profession.contingency_strict hq0 hq1 hc hqx hf

def K63_1ban (lB : C.Law) : Prop := ¬ C.Justified lB

theorem K63_1ban_imp {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ}
    {κ : C.State → ℝ} {lB lC : C.Law} [Nonempty C.State] (hB : Contract.Selects C G I w v κ lB fun _ => false)
    (hC : Contract.Selects C G I w v κ lC (Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hS : Contract.SharesGain C G lB lC) : K63_1ban lB :=
  Litigation.ban_not_justified_of_sharesGain hB hC hw hout hi hw₀ hv hS

def K63_2 (l : C.Law) (s : C.State) (f : W.Being) (pursue : C.Action) : Prop := C.act l s f ≠ pursue

theorem K63_2_imp {l : C.Law} {s : C.State} {f : W.Being} (hf : W.actor f) (hs : C.selfish s f)
    {pursue drop : C.Action} {a B : ℝ} (hp : C.payoffIf l s f pursue = a) (hd : C.payoffIf l s f drop = B)
    (hB : a < B) : K63_2 l s f pursue :=
  Litigation.selfish_funder_drops hf hs hp hd hB

def K63_3 (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := C.Cascade I t = {lF}

theorem K63_3_imp {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in Filter.atTop, C.value T id lK ≤ C.value T id lF)
    (hF : Contract.WeighedFreedomStrict C I.competent I.lift lF) (hP : Contract.VeiledProtects C lK ↔ Contract.VeiledProtects C lF) :
    K63_3 I t lF :=
  SettledFamilies.freedom_settles_alike hJ hx hlift hfeas hu hF hP

end K63

section K64

def K64_1 (cf ce : ℝ) : Prop := ¬ ∃ S, S ≤ ce ∧ cf < S

theorem K64_1_imp {cf ce : ℝ} (h : ce ≤ cf) : K64_1 cf ce := Litigation.early_dismissal h

def K64_2 (cf cr e : ℝ) : Prop := ¬ ∃ S, S ≤ cr ∧ cf + e < S

theorem K64_2_iff (cf cr e : ℝ) : K64_2 cf cr e ↔ cr ≤ cf + e := by
  unfold K64_2; rw [Litigation.sanction_deters_iff]; exact not_lt

def K64_2v (lN : C.Law) : Prop := ¬ C.Justified lN

theorem K64_2v_imp {x y : W.Being} {cf S : ℝ} {lN lR : C.Law} (h : Contract.Abuse C x y cf S lN lR)
    (hx : W.actor x) (hcf : 0 ≤ cf) (hS : 0 < S) (hf : lR ∈ C.feasible) : K64_2v lN :=
  Litigation.nuisance_not_justified h hx hcf hS hf

def K64_3 (w πf D H : ℝ) : Prop :=
  ¬ (∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w πf H ≤ VeilRanked.valConf φ w ((1 - πf) * D)) ∧
    VeilRanked.valConf id w ((1 - πf) * D) < VeilRanked.valFines id w πf H

theorem K64_3_imp {w πf D H : ℝ} (hq0 : 0 ≤ πf) (hH : 0 < H) (hHD : H ≤ D) (hPF : πf < 1 / 2) :
    K64_3 w πf D H :=
  CourtsItems.K64_3 hq0 hH hHD hPF

end K64

section K65

def K65_1 (D ko : ℝ) : Prop := 0 < D - ko

theorem K65_1_iff (D ko : ℝ) : K65_1 D ko ↔ ko < D := (Litigation.objects_iff D ko).1

def K65_2 (lT : C.Law) : Prop := ¬ C.Justified lT

theorem K65_2_imp {lT lS : C.Law} {base J cT cS : C.State → W.Being → ℝ}
    (hT : ∀ s b, C.welfare lT s b = base s b + J s b - cT s b)
    (hS : ∀ s b, C.welfare lS s b = base s b + J s b - cS s b) (hle : ∀ s b, cS s b ≤ cT s b)
    (hlt : ∃ s b, cS s b < cT s b) (hf : lS ∈ C.feasible) : K65_2 lT :=
  Litigation.summary_not_justified hT hS hle hlt hf

end K65

end Courts
end Qual
end Clauses
end Lex
