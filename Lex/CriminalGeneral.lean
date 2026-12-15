import Lex.Criminal
import Lex.Proportionality
import Lex.Simplicity
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.CriminalGeneral

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger)
open Worlds (fin3_succ_ne badJ card_badJ mk3 mk3_value mk3_badMinority mk3_justified_iff)
open DueProcess (Sanctions Announced CostOnly)

variable {W : World} {C : Contract W}

section Legality

variable {S : Sanctions C}

def Analogy (S : Sanctions C) (l : C.Law) (s : C.State) (b : W.Being) : Prop :=
  S.prescribed l s b = 0 ∧ 0 < S.sanction l s b

theorem Analogy.retroactive {l : C.Law} {s : C.State} {b : W.Being} (h : Analogy S l s b) : S.Retroactive l :=
  ⟨s, b, by rw [h.1]; exact h.2⟩

theorem no_analogy (hA : Announced S) (hC : CostOnly S) {l : C.Law} (h : C.Justified l) (s : C.State)
    (b : W.Being) : ¬ Analogy S l s b := fun ha => by
  have := DueProcess.nulla_poena hA hC h s b
  linarith [ha.1, ha.2]

theorem analogy_superior (hA : Announced S) (hC : CostOnly S) {l : C.Law} {s : C.State} {b : W.Being}
    (ha : Analogy S l s b) : C.Superior (S.prosp l) l :=
  DueProcess.prosp_superior hA hC ha.retroactive

structure Readings (S : Sanctions C) where
  narrow : C.Law → C.Law
  wide : C.Law → C.Law
  narrow_feasible : ∀ l, wide l ∈ C.feasible → narrow l ∈ C.feasible
  same_text : ∀ l, S.ann (narrow l) = S.ann (wide l)
  narrow_le : ∀ l s b, S.sanction (narrow l) s b ≤ S.sanction (wide l) s b

theorem lenity_superior (hA : Announced S) (hC : CostOnly S) (R : Readings S) {l : C.Law}
    (hlt : ∃ s b, S.sanction (R.narrow l) s b < S.sanction (R.wide l) s b) :
    C.Superior (R.narrow l) (R.wide l) := by
  refine (Contract.Ledger.ofCostOnly hC).superior_of_same_conduct (hA.conduct _ _ (R.same_text l))
    (fun s b => R.narrow_le l s b) (fun _ _ => le_rfl) ?_
  obtain ⟨s, b, h⟩ := hlt
  exact ⟨s, b, Or.inl h⟩

theorem wide_not_justified (hA : Announced S) (hC : CostOnly S) (R : Readings S) {l : C.Law}
    (hf : R.wide l ∈ C.feasible) (hlt : ∃ s b, S.sanction (R.narrow l) s b < S.sanction (R.wide l) s b) :
    ¬ C.Justified (R.wide l) :=
  fun hj => hj.2 _ (R.narrow_feasible l hf) (lenity_superior hA hC R hlt)

end Legality

section Certainty

noncomputable def lawfulValue (v q S : ℝ) : ℝ := max (v - q * S) 0

noncomputable def chill (v q S : ℝ) : ℝ := v - lawfulValue v q S

theorem chill_eq (v q S : ℝ) : chill v q S = min v (q * S) := by
  unfold chill lawfulValue
  rcases le_total (q * S) v with h | h
  · rw [max_eq_left (by linarith), min_eq_right h]; ring
  · rw [max_eq_right (by linarith), min_eq_left h]; ring

theorem forgoes_iff (v q S : ℝ) : lawfulValue v q S = 0 ↔ v ≤ q * S := by
  unfold lawfulValue
  rw [max_eq_right_iff]
  constructor <;> intro h <;> linarith

theorem chill_certain {v : ℝ} (hv : 0 ≤ v) (S : ℝ) : chill v 0 S = 0 := by
  rw [chill_eq, zero_mul, min_eq_right hv]

theorem chill_pos {v q S : ℝ} (hv : 0 < v) (hq : 0 < q) (hS : 0 < S) : 0 < chill v q S := by
  rw [chill_eq]
  exact lt_min hv (mul_pos hq hS)

theorem chill_mono_sanction {v q S S' : ℝ} (hq : 0 ≤ q) (h : S ≤ S') : chill v q S ≤ chill v q S' := by
  rw [chill_eq, chill_eq]
  exact min_le_min_left v (mul_le_mul_of_nonneg_left h hq)

theorem chill_strictMono_sanction {v q S S' : ℝ} (hq : 0 < q) (h : S < S') (hv : q * S < v) :
    chill v q S < chill v q S' := by
  rw [chill_eq, chill_eq, min_eq_right hv.le]
  exact lt_min hv (mul_lt_mul_of_pos_left h hq)

theorem chill_mono_vague {v q q' S : ℝ} (hS : 0 ≤ S) (h : q ≤ q') : chill v q S ≤ chill v q' S := by
  rw [chill_eq, chill_eq]
  exact min_le_min_left v (mul_le_mul_of_nonneg_right h hS)

theorem chill_sum_mono {ι : Type*} (I : Finset ι) (v : ι → ℝ) {q S S' : ℝ} (hq : 0 ≤ q) (h : S ≤ S') :
    ∑ i ∈ I, chill (v i) q S ≤ ∑ i ∈ I, chill (v i) q S' :=
  Finset.sum_le_sum fun _ _ => chill_mono_sanction hq h

theorem vague_underdeters {r S : ℝ} (hr : 0 < r) (hS : 0 < S) : ∃ g, g ≤ S ∧ (1 - r) * S < g :=
  ⟨S, le_rfl, by nlinarith⟩

end Certainty

section Precision

noncomputable def wsum (C : Contract W) (G : Finset W.Being) (f : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * f s b

theorem wsum_le (G : Finset W.Being) {f g : C.State → W.Being → ℝ} (h : ∀ s b, b ∈ G → f s b ≤ g s b) :
    wsum C G f ≤ wsum C G g :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (h s b hb) (Contract.weight_pos s b).le

structure Precision (C : Contract W) (lP lV : C.Law) (G : Finset W.Being) where
  spared : C.State → W.Being → ℝ
  cost : C.State → W.Being → ℝ
  outside : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lV s b
  inside : ∀ s b, b ∈ G → C.welfare lP s b = C.welfare lV s b + spared s b - cost s b

namespace Precision

variable {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)

theorem delta_id : Contract.delta C G id lP lV = wsum C G P.spared - wsum C G P.cost := by
  unfold Contract.delta wsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [P.inside s b hb]
  simp only [id]
  ring

theorem eventually_sub :
    ∀ᶠ T in atTop, C.value T id lP - C.value T id lV = wsum C G P.spared - wsum C G P.cost :=
  (Contract.eventually_value_sub G P.outside id).mono fun _ h => h.trans P.delta_id

theorem util_iff :
    (∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP) ↔ wsum C G P.cost ≤ wsum C G P.spared :=
  General.eventually_le_iff_of_sub P.eventually_sub

theorem util_lt_iff :
    (∀ᶠ T in atTop, C.value T id lV < C.value T id lP) ↔ wsum C G P.cost < wsum C G P.spared :=
  General.eventually_lt_iff_of_sub P.eventually_sub

theorem superior_of_le (h : ∀ s b, b ∈ G → P.cost s b ≤ P.spared s b)
    (hlt : ∃ s b, b ∈ G ∧ P.cost s b < P.spared s b) : C.Superior lP lV := by
  obtain ⟨s₁, b₁, hb₁, hlt⟩ := hlt
  exact superior_of_paretoBetter (General.paretoBetter_of_group (G := G)
    (fun s b hb => by rw [P.inside s b hb]; linarith [h s b hb]) (fun s b hb => by rw [P.outside s b hb])
    ⟨s₁, b₁, hb₁, by rw [P.inside s₁ b₁ hb₁]; linarith⟩)

theorem vague_not_justified (hf : lP ∈ C.feasible) (h : ∀ s b, b ∈ G → P.cost s b ≤ P.spared s b)
    (hlt : ∃ s b, b ∈ G ∧ P.cost s b < P.spared s b) : ¬ C.Justified lV :=
  fun hj => hj.2 lP hf (P.superior_of_le h hlt)

theorem crime_of_tort {lP' lV' : C.Law} (P' : Precision C lP' lV' G)
    (hs : ∀ s b, b ∈ G → P.spared s b ≤ P'.spared s b) (hc : ∀ s b, b ∈ G → P'.cost s b ≤ P.cost s b)
    (h : ∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP) :
    ∀ᶠ T in atTop, C.value T id lV' ≤ C.value T id lP' := by
  rw [P'.util_iff]
  have := P.util_iff.1 h
  linarith [wsum_le G hs, wsum_le G hc]

end Precision

end Precision

theorem wsum_eq_uval (G : Finset W.Being) (f : C.State → W.Being → ℝ) : wsum C G f = Simplicity.uval C G f := rfl

open Classical in

noncomputable def Precision.toDetail {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) : Simplicity.Detail C lV lP where
  affected := G
  gain s b := if b ∈ G then P.spared s b else 0
  cost s b := if b ∈ G then P.cost s b else 0
  gain_nonneg s b := by by_cases hb : b ∈ G <;> simp [hb, hs s b]
  cost_nonneg s b := by by_cases hb : b ∈ G <;> simp [hb, hc s b]
  gain_out s b hb := by simp [hb]
  cost_out s b hb := by simp [hb]
  welfare_eq s b := by
    by_cases hb : b ∈ G
    · simp only [hb, ite_true]
      exact P.inside s b hb
    · simp only [hb, ite_false]
      rw [P.outside s b hb]
      ring

theorem Precision.toDetail_accuracy {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) :
    (P.toDetail hs hc).accuracy = wsum C G P.spared := by
  unfold Simplicity.Detail.accuracy Simplicity.uval wsum
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
  simp [Precision.toDetail, hb]

theorem Precision.toDetail_burden {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) :
    (P.toDetail hs hc).burden = wsum C G P.cost := by
  unfold Simplicity.Detail.burden Simplicity.uval wsum
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
  simp [Precision.toDetail, hb]

theorem Precision.util_iff_detail {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) :
    (∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP) ↔ wsum C G P.cost ≤ wsum C G P.spared := by
  rw [(P.toDetail hs hc).util_prefers_iff, P.toDetail_accuracy hs hc, P.toDetail_burden hs hc]

section OmissionClean

def Rescues (c p S : ℝ) : Prop := c ≤ p * S

theorem rescues_iff {c p S : ℝ} (hp : 0 < p) : Rescues c p S ↔ c / p ≤ S := by
  unfold Rescues
  rw [div_le_iff₀ hp, mul_comm]

theorem least_rescue_mono {c c' p : ℝ} (hp : 0 < p) (h : c ≤ c') : c / p ≤ c' / p := by
  gcongr

theorem duty_pays_iff (σ ρ c H : ℝ) : 0 < σ * (H - c) - ρ * c ↔ (σ + ρ) * c < σ * H := by
  have e : σ * (H - c) - ρ * c = σ * H - (σ + ρ) * c := by ring
  rw [e]
  constructor <;> intro h <;> linarith

noncomputable def creatorBest (u c H : ℝ) : ℝ := max (max 0 (u - c)) (u - H)

theorem creator_duty_efficient {u c H : ℝ} (hcH : c ≤ H) : max 0 (u - c) = creatorBest u c H := by
  unfold creatorBest
  rw [max_eq_left (le_max_of_le_right (by linarith))]

theorem creator_no_duty_loss {u c H : ℝ} (hcH : c < H) : u - H < creatorBest u c H := by
  unfold creatorBest
  exact lt_of_lt_of_le (by linarith : u - H < u - c) ((le_max_right _ _).trans (le_max_left _ _))

end OmissionClean

section Rescue

def RescueAt (C : Contract W) (lN lD : C.Law) (s : C.State) (r v : W.Being) : Prop :=
  C.welfare lN s v ≤ C.welfare lD s r ∧ C.welfare lN s v ≤ C.welfare lD s v ∧
    C.welfare lN s r + C.welfare lN s v ≤ C.welfare lD s r + C.welfare lD s v

structure EasyRescue (C : Contract W) (lN lD : C.Law) (x y : W.Being) : Prop where
  ne : x ≠ y
  chance_eq : C.chance x = C.chance y
  others : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lD s b
  each : ∀ s, (C.welfare lN s x ≤ C.welfare lD s x ∧ C.welfare lN s y ≤ C.welfare lD s y) ∨
    RescueAt C lN lD s x y ∨ RescueAt C lN lD s y x
  gain : ∃ s, C.welfare lN s x + C.welfare lN s y < C.welfare lD s x + C.welfare lD s y

namespace EasyRescue

variable {lN lD : C.Law} {x y : W.Being}

theorem pairNoBetter (h : EasyRescue C lN lD x y) (s : C.State) : Contract.PairNoBetter C lN lD x y s := by
  rcases h.each s with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, h3⟩
  · exact Or.inr ⟨Or.inr ⟨h2, h1⟩, by linarith⟩

theorem superior (h : EasyRescue C lN lD x y) : C.Superior lD lN :=
  Contract.superior_of_pair h.ne h.chance_eq h.pairNoBetter h.others h.gain

theorem noDuty_not_justified (h : EasyRescue C lN lD x y) (hD : lD ∈ C.feasible) : ¬ C.Justified lN :=
  fun hj => hj.2 lD hD h.superior

end EasyRescue

theorem duty_weighing {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b y : W.Being} {x : W.Liberty} (hby : b ≠ y) (hch : C.chance b = C.chance y)
    (c H : C.State → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a) :
    ∀ᶠ T in atTop, Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) - C.value T id l =
      C.chance b * (∑ s ∈ C.states, C.prob s * c s - ∑ s ∈ C.states, C.prob s * H s) := by
  classical
  have hj : Contract.judged C compt l (lift l b x) b = C.welfare (lift l b x) := by
    funext s a
    unfold Contract.judged
    split_ifs with h
    · rw [h.1, max_eq_left (by rw [hb s]; linarith [hc s])]
    · rfl
  have hout : ∀ s a, a ∉ ({b, y} : Finset W.Being) → C.welfare (lift l b x) s a = C.welfare l s a := by
    intro s a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hrest s a ha.1 ha.2
  refine (Contract.eventually_value_sub ({b, y} : Finset W.Being) hout id).mono fun T hT => ?_
  rw [hj]
  change C.value T id (lift l b x) - C.value T id l = _
  rw [hT]
  unfold Contract.delta
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_pair hby, hb s, hy s, ← hch]
  simp only [id]
  ring

theorem costly_duty_not_strict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b y : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hby : b ≠ y) (hch : C.chance b = C.chance y) (c H : C.State → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a)
    (hcost : ∑ s ∈ C.states, C.prob s * H s ≤ ∑ s ∈ C.states, C.prob s * c s) :
    ¬ Contract.WeighedFreedomStrict C compt lift l := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((h b x hx hf).and (duty_weighing (compt := compt) hby hch c H hc hb hy hrest)).exists
  have := mul_nonneg (C.chance_pos b).le (sub_nonneg.2 hcost)
  linarith

theorem easy_duty_weighs {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b y : W.Being} {x : W.Liberty}
    (hby : b ≠ y) (hch : C.chance b = C.chance y) (c H : C.State → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a)
    (heasy : ∑ s ∈ C.states, C.prob s * c s < ∑ s ∈ C.states, C.prob s * H s) :
    ∀ᶠ T in atTop, Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) < C.value T id l := by
  refine (duty_weighing (compt := compt) hby hch c H hc hb hy hrest).mono fun T hT => ?_
  have := mul_pos (C.chance_pos b) (sub_pos.2 heasy)
  linarith

end Rescue

section Boundary

structure Act where
  g : ℝ
  h : ℝ
  π : ℝ
  p : ℝ
  A : ℝ
  g_nonneg : 0 ≤ g
  h_pos : 0 < h
  π_pos : 0 < π
  π_le : π ≤ 1
  p_pos : 0 < p
  p_le : p ≤ 1
  A_nonneg : 0 ≤ A

namespace Act

variable (a : Act)

theorem pπ_pos : 0 < a.p * a.π := mul_pos a.p_pos a.π_pos

def Deters (x : ℝ) : Prop := a.g ≤ a.p * a.π * x

noncomputable def least : ℝ := a.g / (a.p * a.π)

theorem deters_iff (x : ℝ) : a.Deters x ↔ a.least ≤ x := by
  unfold Deters least
  rw [div_le_iff₀ a.pπ_pos, mul_comm]

theorem least_mono_gain {a b : Act} (hg : a.g ≤ b.g) (hp : a.p = b.p) (hπ : a.π = b.π) : a.least ≤ b.least := by
  unfold least
  rw [hp, hπ]
  exact div_le_div_of_nonneg_right hg b.pπ_pos.le

def TortSuffices : Prop := a.Deters (min a.h a.A)

theorem tortSuffices_iff : a.TortSuffices ↔ a.g ≤ a.p * a.π * a.h ∧ a.g ≤ a.p * a.π * a.A := by
  unfold TortSuffices Deters
  rw [mul_min_of_nonneg _ _ a.pπ_pos.le, le_min_iff]

theorem not_tortSuffices_iff : ¬ a.TortSuffices ↔ a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g := by
  unfold TortSuffices Deters
  rw [mul_min_of_nonneg _ _ a.pπ_pos.le, not_le, min_lt_iff]

theorem fine_deters_iff : (∃ F, 0 ≤ F ∧ F ≤ a.A ∧ a.Deters F) ↔ a.g ≤ a.p * a.π * a.A := by
  constructor
  · rintro ⟨F, -, hF, hd⟩
    exact hd.trans (mul_le_mul_of_nonneg_left hF a.pπ_pos.le)
  · intro h
    exact ⟨a.A, a.A_nonneg, le_rfl, h⟩

theorem nonmonetary_needed_iff : (¬ ∃ F, 0 ≤ F ∧ F ≤ a.A ∧ a.Deters F) ↔ a.p * a.π * a.A < a.g := by
  rw [fine_deters_iff, not_le]

theorem tort_exact (hp : a.p = 1) (hA : a.h ≤ a.A) : a.TortSuffices ↔ a.g ≤ a.π * a.h := by
  unfold TortSuffices Deters
  rw [min_eq_left hA, hp, one_mul]

theorem intent_large_gain (hπ : a.π = 1) (hg : a.h < a.g) : ¬ a.TortSuffices ∧ a.h < a.least := by
  have hph : a.p * a.h ≤ a.h := mul_le_of_le_one_left a.h_pos.le a.p_le
  refine ⟨(a.not_tortSuffices_iff).2 (Or.inl ?_), ?_⟩
  · rw [hπ, mul_one]
    linarith
  · unfold least
    rw [hπ, mul_one, lt_div_iff₀ a.p_pos, mul_comm]
    linarith

def Listed (malice : Prop) : Prop := (malice ∨ a.g ≤ a.π * a.h) ∧ ¬ a.TortSuffices

theorem listed_iff (malice : Prop) :
    a.Listed malice ↔ (malice ∨ a.g ≤ a.π * a.h) ∧ (a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g) := by
  unfold Listed
  rw [not_tortSuffices_iff]

theorem listed_legit {malice : Prop} (hl : a.Listed malice) (hw : a.g ≤ a.π * a.h) :
    a.p < 1 ∨ a.p * a.π * a.A < a.g := by
  rcases ((a.listed_iff malice).1 hl).2 with h | h
  · left
    by_contra hp
    have hp1 : a.p = 1 := le_antisymm a.p_le (not_lt.1 hp)
    rw [hp1, one_mul] at h
    linarith
  · exact Or.inr h

theorem listed_solvent {malice : Prop} (hl : a.Listed malice) (hp : a.p = 1) (hA : a.h ≤ a.A) :
    malice ∧ a.π * a.h < a.g := by
  have ht : ¬ a.TortSuffices := hl.2
  rw [a.tort_exact hp hA, not_le] at ht
  rcases hl.1 with hm | hw
  · exact ⟨hm, ht⟩
  · exact absurd hw (not_le.2 ht)

end Act

theorem best_unchanged {X : Type*} (u : X → ℝ) (e : ℝ) (x : X) :
    (∀ y, u y - e ≤ u x - e) ↔ ∀ y, u y ≤ u x := by
  constructor <;> intro h y <;> linarith [h y]

theorem strict_chill (v e : ℝ) : chill v 1 e = min v e ∧ (lawfulValue v 1 e = 0 ↔ v ≤ e) := by
  refine ⟨by rw [chill_eq, one_mul], ?_⟩
  rw [forgoes_iff, one_mul]

theorem strict_fine_efficient {v π h p : ℝ} (hp : 0 < p) : 0 ≤ v - p * π * (h / p) ↔ π * h ≤ v := by
  have e : p * π * (h / p) = π * h := by field_simp
  rw [e, sub_nonneg]

inductive Mind
  | none
  | negligence
  | recklessness
  | knowledge
  | purpose

theorem grading_iff (eh L : Mind → ℝ) :
    Proportionality.MarginalDeterrence eh L ↔ Proportionality.IncreasingInHarm eh L :=
  Proportionality.marginalDeterrence_iff eh L

theorem mpc_grading (eh L : Mind → ℝ) (h1 : eh .none < eh .negligence) (h2 : eh .negligence < eh .recklessness)
    (h3 : eh .recklessness < eh .knowledge) (h4 : eh .knowledge = eh .purpose)
    (l1 : L .none < L .negligence) (l2 : L .negligence < L .recklessness) (l3 : L .recklessness < L .knowledge)
    (l4 : L .knowledge ≤ L .purpose) : Proportionality.MarginalDeterrence eh L := by
  rw [grading_iff]
  intro m m' h
  cases m <;> cases m' <;> linarith

theorem flat_grading_fails (eh L : Mind → ℝ) {m m' : Mind} (h : eh m < eh m') (hL : L m' ≤ L m) :
    ¬ Proportionality.MarginalDeterrence eh L := by
  rw [grading_iff]
  intro hi
  linarith [hi m m' h]

end Boundary

section ActHarm

theorem act_based_reaches {π ph Ah pa Aa : ℝ} (hn : 0 ≤ π * ph) (h : π * ph * Ah < pa * Aa) :
    ∃ g, g ≤ pa * Aa ∧ ∀ x, x ≤ Ah → π * ph * x < g :=
  ⟨pa * Aa, le_rfl, fun _ hx => lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hn) h⟩

theorem harm_based_calibrates (g π h : ℝ) : 0 ≤ g - π * h ↔ π * h ≤ g := sub_nonneg

theorem act_based_needs_risk (x π h : ℝ) : (∀ g, x ≤ g ↔ π * h ≤ g) ↔ x = π * h := by
  constructor
  · intro H
    exact le_antisymm ((H (π * h)).2 le_rfl) ((H x).1 le_rfl)
  · rintro rfl g
    exact Iff.rfl

theorem causation_required (L : Ledger C) {lC lU : C.Law} (hl : lC ∈ C.feasible) (hact : C.act lC = C.act lU)
    (hb : ∀ s b, L.burden lC s b ≤ L.burden lU s b) (hr : ∀ s b, L.receipt lU s b ≤ L.receipt lC s b)
    (hlt : ∃ s b, L.burden lC s b < L.burden lU s b) : ¬ C.Justified lU :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end ActHarm

section Attempt

noncomputable def tryValue (ψ g p S Sa : ℝ) : ℝ := ψ * (g - p * S) - (1 - ψ) * (p * Sa)

theorem try_deterred_iff (ψ g p S Sa : ℝ) :
    tryValue ψ g p S Sa ≤ 0 ↔ ψ * g ≤ p * (ψ * S + (1 - ψ) * Sa) := by
  unfold tryValue
  constructor <;> intro h <;> linarith

theorem attempt_lowers_try {ψ g p S Sa : ℝ} (hψ : ψ < 1) (hp : 0 < p) (hSa : 0 < Sa) :
    tryValue ψ g p S Sa < tryValue ψ g p S 0 := by
  unfold tryValue
  have := mul_pos (sub_pos.2 hψ) (mul_pos hp hSa)
  linarith

theorem attempt_deters_more {ψ p A Sa : ℝ} (hψ0 : 0 < ψ) (hψ : ψ < 1) (hp : 0 < p) (hSa : 0 < Sa) :
    ∃ g, 0 < tryValue ψ g p A 0 ∧ tryValue ψ g p A Sa ≤ 0 := by
  have e : ψ * (p * A + (1 - ψ) * (p * Sa) / ψ - p * A) = (1 - ψ) * (p * Sa) := by
    field_simp
    ring
  refine ⟨p * A + (1 - ψ) * (p * Sa) / ψ, ?_, ?_⟩
  · unfold tryValue
    rw [e]
    have := mul_pos (sub_pos.2 hψ) (mul_pos hp hSa)
    simp only [mul_zero, sub_zero]
    exact this
  · unfold tryValue
    rw [e, sub_self]

def expSanction (ψ S Sa : ℝ) : ℝ := ψ * S + (1 - ψ) * Sa

theorem attempt_marginal_iff (S Sa : ℝ) : StrictMono (fun ψ => expSanction ψ S Sa) ↔ Sa < S := by
  constructor
  · intro h
    have := h (zero_lt_one' ℝ)
    simp only [expSanction] at this
    linarith
  · intro h ψ ψ' hψ
    simp only [expSanction]
    nlinarith [mul_pos (sub_pos.2 hψ) (sub_pos.2 h)]

theorem stop_margin_iff (S Sa : ℝ) :
    (∃ g : Bool → ℝ, g false < g true ∧ Proportionality.net g (fun c => if c then S else Sa) true <
      Proportionality.net g (fun c => if c then S else Sa) false) ↔ Sa < S := by
  have := Proportionality.marginal_step_iff (fun c : Bool => if c then S else Sa) false true
  simpa using this

theorem defence_completes_le {g' p S Sa : ℝ} (hSa : 0 ≤ p * Sa) (h : 0 ≤ g' - p * S) : -(p * Sa) ≤ g' - p * S := by
  linarith

theorem defence_some_desist {p S Sa : ℝ} (hSa : 0 < p * Sa) :
    ∃ g', -(p * Sa) ≤ g' - p * S ∧ g' - p * S < 0 :=
  ⟨p * S - p * Sa / 2, by linarith, by linarith⟩

theorem defence_raises_start {x pSa : ℝ} (h : 0 ≤ pSa) : max x (-pSa) ≤ max x 0 :=
  max_le_max le_rfl (by linarith)

theorem preparation_pays_iff {u h S : ℝ} (hu : u < 1) : 0 < (1 - u) * h - u * S ↔ u * S / (1 - u) < h := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem preparation_threshold_mono {u u' S : ℝ} (hS : 0 ≤ S) (huu : u ≤ u') (hu' : u' < 1) :
    u * S / (1 - u) ≤ u' * S / (1 - u') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right huu hS]

structure SameStarts (L : Ledger C) (lN lD : C.Law) (att : C.State → W.Being) : Prop where
  spares : ∀ s b, b ≠ att s → C.welfare lN s b ≤ C.welfare lD s b
  malice : ∀ s, L.out s (C.act lD s) (att s) = L.out s (C.act lN s) (att s)
  lighter : ∀ s, L.burden lD s (att s) ≤ L.burden lN s (att s)
  receipt : ∀ s, L.receipt lN s (att s) ≤ L.receipt lD s (att s)
  some : ∃ s b, C.welfare lN s b < C.welfare lD s b

theorem SameStarts.superior {L : Ledger C} {lN lD : C.Law} {att : C.State → W.Being}
    (h : SameStarts L lN lD att) : C.Superior lD lN := by
  apply superior_of_paretoBetter
  refine ⟨fun s b => ?_, h.some⟩
  by_cases hb : b = att s
  · subst hb
    rw [L.welfare_eq, L.welfare_eq, h.malice s]
    linarith [h.lighter s, h.receipt s]
  · exact h.spares s b hb

theorem SameStarts.noDefence_not_justified {L : Ledger C} {lN lD : C.Law} {att : C.State → W.Being}
    (h : SameStarts L lN lD att) (hD : lD ∈ C.feasible) : ¬ C.Justified lN :=
  fun hj => hj.2 lD hD h.superior

end Attempt

section Conspiracy

theorem conspiracy_threshold_le {u u' S : ℝ} (hS : 0 ≤ S) (huu : u' ≤ u) (hu : u < 1) :
    u' * S / (1 - u') ≤ u * S / (1 - u) :=
  preparation_threshold_mono hS huu hu

theorem member_good_somewhere (member : W.Being → Prop) {b : W.Being} (hb : W.actor b) (hm : member b) :
    ∃ s, member b ∧ ¬ C.bad s b := by
  obtain ⟨s, hs⟩ := Contract.exists_good (C := C) hb
  exact ⟨s, hm, hs⟩

theorem association_not_justified (L : Ledger C) {lS lA : C.Law} (hl : lS ∈ C.feasible) (hact : C.act lS = C.act lA)
    (hb : ∀ s b, L.burden lS s b ≤ L.burden lA s b) (hr : ∀ s b, L.receipt lA s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lA s b) : ¬ C.Justified lA :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Conspiracy

section Complicity

theorem shared_needs_total {ι : Type*} (I : Finset ι) (g θ : ι → ℝ) (p S : ℝ) (hθ : ∑ i ∈ I, θ i = 1)
    (hd : ∀ i ∈ I, g i ≤ p * (θ i * S)) : ∑ i ∈ I, g i ≤ p * S := by
  calc ∑ i ∈ I, g i ≤ ∑ i ∈ I, p * (θ i * S) := Finset.sum_le_sum hd
    _ = p * S := by rw [← Finset.mul_sum, ← Finset.sum_mul, hθ, one_mul]

theorem own_sanction_deters {ι : Type*} (g : ι → ℝ) {p : ℝ} (hp : 0 < p) (i : ι) : g i ≤ p * (g i / p) := by
  have hp' : p ≠ 0 := hp.ne'
  field_simp
  exact le_rfl

inductive Role
  | none
  | aider
  | principal

theorem aider_grading_iff (eh L : Role → ℝ) (h1 : eh .none < eh .aider) (h2 : eh .aider < eh .principal) :
    Proportionality.MarginalDeterrence eh L ↔ L .none < L .aider ∧ L .aider < L .principal := by
  rw [Proportionality.marginalDeterrence_iff]
  constructor
  · intro h
    exact ⟨h _ _ h1, h _ _ h2⟩
  · rintro ⟨l1, l2⟩ r r' hr
    cases r <;> cases r' <;> linarith

def Committed (responsive : Prop) (gu su ga sa p : ℝ) : Prop := p * su < gu ∧ (¬ responsive ∨ p * sa < ga)

theorem tool_user_principal {r : Prop} (hr : ¬ r) (gu su ga sa p : ℝ) :
    ¬ Committed r gu su ga sa p ↔ gu ≤ p * su := by
  unfold Committed
  simp [hr]

theorem tool_sanction_idle {r : Prop} (hr : ¬ r) (gu su ga sa sa' p : ℝ) :
    Committed r gu su ga sa p ↔ Committed r gu su ga sa' p := by
  unfold Committed
  simp [hr]

theorem agent_answers {r : Prop} (hr : r) {gu su p : ℝ} (hu : p * su < gu) (ga sa : ℝ) :
    ¬ Committed r gu su ga sa p ↔ ga ≤ p * sa := by
  unfold Committed
  simp [hr, hu]

theorem tool_sanction_not_justified (L : Ledger C) {l lT : C.Law} (hl : l ∈ C.feasible) (hact : C.act l = C.act lT)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lT s b) (hr : ∀ s b, L.receipt lT s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lT s b) : ¬ C.Justified lT :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Complicity

section BoundaryVeil

theorem nonmonetary_not_justified (L : Ledger C) {lT lP : C.Law} (hl : lT ∈ C.feasible) (hact : C.act lT = C.act lP)
    (hb : ∀ s b, L.burden lT s b ≤ L.burden lP s b) (hr : ∀ s b, L.receipt lP s b ≤ L.receipt lT s b)
    (hlt : ∃ s b, L.burden lT s b < L.burden lP s b) : ¬ C.Justified lP :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

theorem becker_prison_listed {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} (P : Criminal.Becker)
    (hrep : P.rep = 0) {L : P.San} (hj : (P.contract kd hna).Justified L) (hp : 0 < L.1.2) : P.wealth < P.gain :=
  (P.prison_only_judgmentProof kd hna hrep hj hp).2.2

end BoundaryVeil

section Models

noncomputable def wR0 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![3, 3, 4] else ![4, 0, 4]

theorem rescue_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law), BadMinority C ∧ EasyRescue C lN lD 0 1 ∧
      C.Justified lD ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wR0 (fun _ _ _ => ()) (fun _ _ => True)
  have hR : EasyRescue C false true 0 1 := by
    refine ⟨show (0 : Fin 3) ≠ 1 by decide, rfl, fun s b h0 h1 => ?_, fun s => Or.inr (Or.inl ?_),
      ⟨((0 : Fin 3), ()), ?_⟩⟩
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wR0 false s 2 ≤ wR0 true s 2
        simp [wR0]
    · show wR0 false s 1 ≤ wR0 true s 0 ∧ wR0 false s 1 ≤ wR0 true s 1 ∧
        wR0 false s 0 + wR0 false s 1 ≤ wR0 true s 0 + wR0 true s 1
      norm_num [wR0]
    · show wR0 false ((0 : Fin 3), ()) 0 + wR0 false ((0 : Fin 3), ()) 1 <
        wR0 true ((0 : Fin 3), ()) 0 + wR0 true ((0 : Fin 3), ()) 1
      norm_num [wR0]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hR,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hR.superior),
    hR.noDuty_not_justified (Set.mem_univ _)⟩

noncomputable def wR1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 3, 4] else ![4, 0, 4]

theorem cost_le_harm_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law), BadMinority C ∧
      (∀ s, C.welfare lN s 1 ≤ C.welfare lD s 0 ∧ C.welfare lN s 1 ≤ C.welfare lD s 1) ∧
      (∀ s, C.welfare lN s 2 ≤ C.welfare lD s 2) ∧
      (∀ s, C.welfare lD s 0 + C.welfare lD s 1 < C.welfare lN s 0 + C.welfare lN s 1) ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wR1 (fun _ _ _ => ()) (fun _ _ => True)
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · show wR1 false s 1 ≤ wR1 true s 0 ∧ wR1 false s 1 ≤ wR1 true s 1
    norm_num [wR1]
  · show wR1 false s 2 ≤ wR1 true s 2
    norm_num [wR1]
  · show wR1 true s 0 + wR1 true s 1 < wR1 false s 0 + wR1 false s 1
    norm_num [wR1]
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wR1]

noncomputable def wR2 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 8, 1] else ![1, 5, 1]

theorem victim_worse_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law), BadMinority C ∧
      (∀ s, C.welfare lN s 0 + C.welfare lN s 1 < C.welfare lD s 0 + C.welfare lD s 1) ∧
      (∀ s, C.welfare lN s 2 = C.welfare lD s 2) ∧
      (∀ T, C.value T id lN < C.value T id lD) ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wR2 (fun _ _ _ => ()) (fun _ _ => True)
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, fun s => ?_, fun T => ?_, ?_⟩
  · show wR2 false s 0 + wR2 false s 1 < wR2 true s 0 + wR2 true s 1
    norm_num [wR2]
  · show wR2 false s 2 = wR2 true s 2
    norm_num [wR2]
  · rw [mk3_value, mk3_value]
    norm_num [wR2]
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 1)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wR2]

noncomputable def wD1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![6, 3, 10] else ![10, 0, 10]

def frD1 (l : Bool) (b : Fin 3) : Prop := l = false ∨ b ≠ 0

theorem costly_duty_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (compt : C.State → (Worlds.pers 3 kd hna).Being → Prop)
      (lift : C.Law → (Worlds.pers 3 kd hna).Being → (Worlds.pers 3 kd hna).Liberty → C.Law),
      BadMinority C ∧ C.Justified lD ∧ C.Justified lN ∧ ¬ Contract.WeighedFreedomStrict C compt lift lD ∧
        Contract.WeighedFreedomStrict C compt lift lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wD1 (fun _ _ _ => ()) frD1
  refine ⟨C, false, true, fun _ _ => True, fun _ _ _ => false, mk3_badMinority _ _ _, ?_, ?_, ?_, ?_⟩
  · refine (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min 3)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wD1]
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wD1]
  · refine costly_duty_not_strict (C := C) (b := 0) (y := 1) (x := ()) ?_ (Set.mem_univ _)
      (show (0 : Fin 3) ≠ 1 by decide) rfl (fun _ => 4) (fun _ => 3) (fun _ => by norm_num)
      (fun s => ?_) (fun s => ?_) (fun s a h0 h1 => ?_) ?_
    · show ¬ frD1 true 0
      simp [frD1]
    · show wD1 false s 0 = wD1 true s 0 + 4
      norm_num [wD1]
    · show wD1 false s 1 = wD1 true s 1 - 3
      norm_num [wD1]
    · fin_cases a
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wD1 false s 2 = wD1 true s 2
        norm_num [wD1]
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by norm_num) (C.prob_pos s).le
  · exact Contract.weighedFreedomStrict_of_free fun b _ => Or.inl rfl

def completesA0 (l z : Bool) : Bool := !l || z

def completesA1 (l z : Bool) : Bool := l && z

theorem A0_incentives :
    0 < (1 / 2 : ℝ) * max (6 - 3) (-2) + 1 / 2 * max (3 / 2 - 3) (-2) ∧ (-2 : ℝ) ≤ 3 / 2 - 3 ∧
      0 < (1 / 2 : ℝ) * max (6 - 3) 0 + 1 / 2 * max (3 / 2 - 3) 0 ∧ (3 / 2 - 3 : ℝ) < 0 := by
  norm_num

theorem A1_incentives :
    (1 / 2 : ℝ) * max (4 - 3) (-2) + 1 / 2 * max (3 / 2 - 3) (-2) < 0 ∧
      0 < (1 / 2 : ℝ) * max (4 - 3) 0 + 1 / 2 * max (3 / 2 - 3) 0 := by
  norm_num

def actA (c : Bool → Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : Bool := decide (b = s.1) && c l s.2

noncomputable def outA (s : Fin 3 × Bool) (v : Fin 3 → Bool) (b : Fin 3) : ℝ :=
  if b = s.1 + 1 ∧ v s.1 = true then -4 else 0

noncomputable def burdenA (c : Bool → Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = s.1 ∧ c l s.2 = true then 3 else 0

noncomputable def wA (c : Bool → Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  outA s (actA c l s) b - burdenA c l s b

noncomputable abbrev cA (c : Bool → Bool → Bool) : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Bool Bool Bool (wA c) (actA c) (fun _ _ => True)

noncomputable def ledgerA (c : Bool → Bool → Bool) : Ledger (cA (kd := kd) (hna := hna) c) where
  out := outA
  burden := burdenA c
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by
    show wA c _ _ _ = _
    rw [add_zero]
    rfl

theorem outA_self (s : Fin 3 × Bool) (v : Fin 3 → Bool) : outA s v s.1 = 0 := by
  unfold outA
  split_ifs with h
  · exact absurd h.1.symm (fin3_succ_ne s.1)
  · rfl

theorem sameStarts_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lN lD : C.Law) (att : C.State → Fin 3),
      BadMinority C ∧ SameStarts L lN lD att ∧ C.Justified lD ∧ ¬ C.Justified lN := by
  have hS : SameStarts (ledgerA (kd := kd) (hna := hna) completesA0) false true (fun s : Fin 3 × Bool => s.1) := by
    refine ⟨fun s b hb => ?_, fun s => ?_, fun s => ?_, fun _ => le_rfl, ⟨((0 : Fin 3), false), 1, ?_⟩⟩
    · show wA completesA0 false s b ≤ wA completesA0 true s b
      obtain ⟨j, z⟩ := s
      fin_cases j <;> cases z <;> fin_cases b <;>
        simp [wA, outA, burdenA, actA, completesA0] at hb ⊢
    · show outA s (actA completesA0 true s) s.1 = outA s (actA completesA0 false s) s.1
      rw [outA_self, outA_self]
    · show burdenA completesA0 true s s.1 ≤ burdenA completesA0 false s s.1
      obtain ⟨j, z⟩ := s
      cases z <;> simp [burdenA, completesA0]
    · show wA completesA0 false ((0 : Fin 3), false) 1 < wA completesA0 true ((0 : Fin 3), false) 1
      simp [wA, outA, burdenA, actA, completesA0]
  exact ⟨cA (kd := kd) (hna := hna) completesA0, ledgerA completesA0, false, true, fun s : Fin 3 × Bool => s.1,
    mk3_badMinority _ _ _, hS,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hS.superior),
    hS.noDefence_not_justified (Set.mem_univ _)⟩

theorem sameStarts_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lN lD : C.Law) (att : C.State → Fin 3),
      BadMinority C ∧ (∀ s, L.out s (C.act lD s) (att s) = L.out s (C.act lN s) (att s)) ∧
      (∀ s, L.receipt lN s (att s) ≤ L.receipt lD s (att s)) ∧
      (∃ s b, b ≠ att s ∧ C.welfare lD s b < C.welfare lN s b) ∧ C.Justified lN ∧ ¬ C.Justified lD := by
  have hle : ∀ s b, wA completesA1 true s b ≤ wA completesA1 false s b := by
    intro s b
    obtain ⟨j, z⟩ := s
    fin_cases j <;> cases z <;> fin_cases b <;> simp [wA, outA, burdenA, actA, completesA1]
  have hlt : wA completesA1 true ((0 : Fin 3), true) 1 < wA completesA1 false ((0 : Fin 3), true) 1 := by
    simp [wA, outA, burdenA, actA, completesA1]
  have hsup : (cA (kd := kd) (hna := hna) completesA1).Superior false true :=
    superior_of_paretoBetter ⟨hle, ⟨((0 : Fin 3), true), 1, hlt⟩⟩
  refine ⟨cA (kd := kd) (hna := hna) completesA1, ledgerA completesA1, false, true, fun s : Fin 3 × Bool => s.1,
    mk3_badMinority _ _ _, fun s => ?_, fun _ => le_rfl,
    ⟨((0 : Fin 3), true), 1, show (1 : Fin 3) ≠ 0 by decide, hlt⟩,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 false (Set.mem_univ _) hsup⟩
  show outA s (actA completesA1 true s) s.1 = outA s (actA completesA1 false s) s.1
  rw [outA_self, outA_self]

noncomputable def wP1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![3, 1, 0] else ![1, 1, 1]

theorem precision_pareto_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lV : C.Law) (G : Finset (Fin 3)) (P : Precision C lP lV G),
      BadMinority C ∧ (∀ T, C.value T id lV < C.value T id lP) ∧ (∃ s b, b ∈ G ∧ P.spared s b < P.cost s b) ∧
        C.Justified lV := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wP1 (fun _ _ _ => ()) (fun _ _ => True)
  let P : Precision C true false {0, 2} :=
    { spared := fun _ b => ![2, 0, 0] b
      cost := fun _ b => ![0, 0, 1] b
      outside := fun s b hb => by
        fin_cases b
        · exact absurd (by simp) hb
        · show wP1 true s 1 = wP1 false s 1
          norm_num [wP1]
        · exact absurd (by simp) hb
      inside := fun s b hb => by
        fin_cases b
        · show wP1 true s 0 = wP1 false s 0 + ![(2 : ℝ), 0, 0] 0 - ![(0 : ℝ), 0, 1] 0
          norm_num [wP1]
        · exact absurd hb (by simp)
        · show wP1 true s 2 = wP1 false s 2 + ![(2 : ℝ), 0, 0] 2 - ![(0 : ℝ), 0, 1] 2
          norm_num [wP1] }
  refine ⟨C, true, false, {0, 2}, P, mk3_badMinority _ _ _, fun T => ?_, ⟨((0 : Fin 3), ()), 2, by simp, ?_⟩, ?_⟩
  · rw [mk3_value, mk3_value]
    norm_num [wP1]
  · show ![(2 : ℝ), 0, 0] 2 < ![(0 : ℝ), 0, 1] 2
    norm_num
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 1)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wP1]

noncomputable def sanL0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = s.1 then 1 else if l = true ∧ b = s.1 + 1 then 1 else 0

theorem sanL0_le (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : sanL0 false s b ≤ sanL0 l s b := by
  unfold sanL0
  split_ifs <;> simp_all

noncomputable def wL0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := - sanL0 l s b

theorem lenity_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (S : Sanctions C) (R : Readings S) (l : C.Law),
      BadMinority C ∧ Announced S ∧ CostOnly S ∧ C.Justified (R.narrow l) ∧ ¬ C.Justified (R.wide l) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wL0 (fun _ _ _ => ()) (fun _ _ => True)
  let S : Sanctions C :=
    { Ann := Unit
      ann := fun _ => ()
      sanction := sanL0
      prescribed := fun _ => sanL0 false
      prescribed_ann := fun _ _ _ _ _ _ => rfl
      prosp := fun _ => false
      prosp_feasible := fun _ _ => Set.mem_univ _
      ann_prosp := fun _ => rfl
      sanction_prosp := fun l s b => (min_eq_right (sanL0_le l s b)).symm }
  have hA : Announced S := ⟨fun _ _ _ => rfl⟩
  have hC : CostOnly S := ⟨⟨fun _ _ _ => 0, fun l s b => by
    show wL0 l s b = 0 - sanL0 l s b
    rw [wL0, zero_sub]⟩⟩
  let R : Readings S :=
    { narrow := fun _ => false
      wide := fun _ => true
      narrow_feasible := fun _ _ => Set.mem_univ _
      same_text := fun _ => rfl
      narrow_le := fun _ s b => sanL0_le true s b }
  have hlt : ∃ s b, S.sanction (R.narrow false) s b < S.sanction (R.wide false) s b :=
    ⟨((0 : Fin 3), ()), 1, by norm_num [S, R, sanL0]⟩
  exact ⟨C, S, R, false, mk3_badMinority _ _ _, hA, hC,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm (lenity_superior hA hC R hlt)),
    wide_not_justified hA hC R (Set.mem_univ _) hlt⟩

end Models

section Selection

variable (a : Act)

def AwardDeters (d : ℝ) : Prop := a.Deters (min d a.A)

theorem awardDeters_iff (d : ℝ) : AwardDeters a d ↔ a.g ≤ a.p * a.π * d ∧ a.g ≤ a.p * a.π * a.A := by
  unfold AwardDeters Act.Deters
  rw [mul_min_of_nonneg _ _ a.pπ_pos.le, le_min_iff]

theorem awardDeters_harm : AwardDeters a a.h ↔ a.TortSuffices := Iff.rfl

theorem awardDeters_mono {d d' : ℝ} (h : d ≤ d') (hd : AwardDeters a d) : AwardDeters a d' := by
  unfold AwardDeters Act.Deters at *
  exact hd.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ h) a.pπ_pos.le)

theorem no_claimant (hg : 0 < a.g) : ¬ AwardDeters a 0 := by
  unfold AwardDeters Act.Deters
  rw [min_eq_left a.A_nonneg, mul_zero]
  exact not_le.2 hg

def ListedA (malice : Prop) (d : ℝ) : Prop := (malice ∨ a.g ≤ a.π * a.h) ∧ ¬ AwardDeters a d

theorem listedA_of_listed {malice : Prop} {d : ℝ} (hl : a.Listed malice) (hd : d ≤ a.h) : ListedA a malice d :=
  ⟨hl.1, fun h => hl.2 (awardDeters_mono a hd h)⟩

theorem listedA_no_claimant {malice : Prop} (hm : malice) (hg : 0 < a.g) : ListedA a malice 0 :=
  ⟨Or.inl hm, no_claimant a hg⟩

theorem listed_of_untraced {malice : Prop} (hw : malice ∨ a.g ≤ a.π * a.h) (h : a.p * a.π * a.h < a.g) :
    a.Listed malice :=
  (a.listed_iff malice).2 ⟨hw, Or.inl h⟩

theorem listed_of_judgmentProof {malice : Prop} (hw : malice ∨ a.g ≤ a.π * a.h) (h : a.p * a.π * a.A < a.g) :
    a.Listed malice :=
  (a.listed_iff malice).2 ⟨hw, Or.inr h⟩

theorem listedA_no_claimant_wanted (hw : a.g ≤ a.π * a.h) (hg : 0 < a.g) : ListedA a False 0 :=
  ⟨Or.inr hw, no_claimant a hg⟩

theorem band_iff : (∃ S, a.Deters S ∧ S ≤ a.h) ↔ a.g ≤ a.p * a.π * a.h := by
  constructor
  · rintro ⟨S, hS, hSh⟩
    exact hS.trans (mul_le_mul_of_nonneg_left hSh a.pπ_pos.le)
  · intro h
    exact ⟨a.h, h, le_rfl⟩

theorem least_le_harm_iff : a.least ≤ a.h ↔ a.g ≤ a.p * a.π * a.h :=
  (a.deters_iff a.h).symm

theorem band_prob_iff {g π h p : ℝ} (hπh : 0 < π * h) : g / (π * h) ≤ p ↔ g ≤ p * π * h := by
  rw [div_le_iff₀ hπh, mul_assoc]

end Selection

section DeterBuilder

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def deterTable {X : Type} (pen harm : ℝ) (commits conv : Bool → Fin 3 × X → Bool) (l : Bool)
    (s : Fin 3 × X) (b : Fin 3) : ℝ :=
  if b = 0 then 0 - (if conv l s = true then pen else 0)
  else if b = 1 then 0 - (if commits l s = true then harm else 0) else 0

noncomputable abbrev mkDeter (X : Type) [Fintype X] [Nonempty X] (pen harm : ℝ)
    (commits conv : Bool → Fin 3 × X → Bool) : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) X Bool Unit (deterTable pen harm commits conv) (fun _ _ _ => ())
    (fun _ _ => True)

noncomputable def deterCase (X : Type) [Fintype X] [Nonempty X] {pen harm : ℝ} (hpen : 0 < pen) (hharm : 0 < harm)
    (commits conv : Bool → Fin 3 × X → Bool) (hnever : ∀ s, conv false s = false) :
    Criminal.DeterCase (mkDeter (kd := kd) (hna := hna) X pen harm commits conv) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law := id
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := pen
  harm := harm
  pen_pos := hpen
  harm_pos := hharm
  commits l s := commits l s = true
  convicted l s := conv l s = true
  never_convicts s := by simp [hnever s]
  welfare_offender l s := by
    show deterTable pen harm commits conv l s 0 = _
    by_cases h : conv l s = true <;> simp [deterTable, h]
  welfare_victim l s := by
    show deterTable pen harm commits conv l s 1 = _
    by_cases h : commits l s = true <;> simp [deterTable, h]
  welfare_other l s b h0 h1 := by
    show deterTable pen harm commits conv l s b = deterTable pen harm commits conv false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [deterTable]

theorem mkDeter_badMinority (X : Type) [Fintype X] [Nonempty X] (pen harm : ℝ)
    (commits conv : Bool → Fin 3 × X → Bool) : BadMinority (mkDeter (kd := kd) (hna := hna) X pen harm commits conv) :=
  Worlds.mk3_badMinority _ _ _

end DeterBuilder

@[deprecated (since := "2026-12-11")] alias Ledger := Contract.Ledger
@[deprecated (since := "2026-12-11")] alias Ledger.trivial := Contract.Ledger.trivial
@[deprecated (since := "2026-12-11")] alias Ledger.ofCostOnly := Contract.Ledger.ofCostOnly
@[deprecated (since := "2026-12-11")] alias Ledger.welfare_sub := Contract.Ledger.welfare_sub
@[deprecated (since := "2026-12-11")] alias Ledger.superior_of_same_conduct := Contract.Ledger.superior_of_same_conduct
@[deprecated (since := "2026-12-11")] alias Ledger.not_justified_of_same_conduct :=
  Contract.Ledger.not_justified_of_same_conduct
@[deprecated (since := "2026-12-11")] alias Ledger.transfer_superior := Contract.Ledger.transfer_superior
@[deprecated (since := "2026-12-11")] alias fin3_succ_ne := Worlds.fin3_succ_ne
@[deprecated (since := "2026-12-11")] alias badJ := Worlds.badJ
@[deprecated (since := "2026-12-11")] alias card_badJ := Worlds.card_badJ
@[deprecated (since := "2026-12-11")] alias mk3 := Worlds.mk3
@[deprecated (since := "2026-12-11")] alias mk3_value := Worlds.mk3_value
@[deprecated (since := "2026-12-11")] alias mk3_badMinority := Worlds.mk3_badMinority
@[deprecated (since := "2026-12-11")] alias mk3_justified_iff := Worlds.mk3_justified_iff

end Lex.CriminalGeneral
