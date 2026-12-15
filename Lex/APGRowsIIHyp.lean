import Lex.APGRowsII
import Lex.DueProcess
import Lex.Tax
import Lex.Subsidiarity
import Lex.IP
import Lex.ThreeActors
import Lex.Derived
import Lex.Environment
import Lex.WeightedSupermajority
import Lex.Markets
import Lex.International
import Lex.EqualRights
import Lex.Proportionality
import Lex.Suffering
import Lex.Concentration
import Lex.Evidence
import Lex.PropertyII
import Lex.Speech
import Lex.CriminalGeneral
import Lex.Education
import Lex.TaxBases

open Finset Filter

set_option autoImplicit false

namespace Lex
namespace APGRowsIIHyp

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

section Tools

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem efficient_of_justifiedF {l : C.Law} (h : JustifiedF C cap (kG C) l) : C.Efficient l :=
  fun ⟨l', hl', hb⟩ => h.2 l' hl' (superiorG_of_paretoBetter cap hb)

def Carry (C : Contract W) (cap : W.Being → Prop) (l' l : C.Law) : Prop :=
  ∀ b, cap b → OnFactor C (kG C) (C.welfare l) b ∨ ∀ s, C.welfare l' s b = C.welfare l s b

theorem posF_col {φ : ℝ → ℝ} {w v : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w s b = v s b) :
    posF C cap (kG C) φ w b = posF C cap (kG C) φ v b := by
  unfold posF
  simp only [cmean_col (κ := kG C) h, h]

theorem gap_of_carry {l' l : C.Law} (hc : Carry C cap l' l) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    C.value T φ l' - C.value T φ l ≤
      valueF C cap (kG C) T φ (C.welfare l') - valueF C cap (kG C) T φ (C.welfare l) := by
  rw [Contract.value_by_being, Contract.value_by_being]
  unfold valueF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  by_cases hb : cap b
  · rcases hc b hb with h | h
    · rw [posF_of_onFactor (fun _ => h)]
      linarith [post_le_posF (cap := cap) (κ := kG C) hφ (C.welfare l') b]
    · rw [posF_col h]
      simp only [h, sub_self]
      exact le_rfl
  · simp only [posF, hb, ite_false]
    exact le_rfl

theorem superiorFL_of_carry {l' l : C.Law} (hc : Carry C cap l' l) (h : C.Superior l' l) :
    SuperiorFL C cap (kG C) l' l := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨h1.mono fun T hT ψ hψ => ?_, φ, hφ, h2.mono fun T hT => ?_⟩
  · have e := gap_of_carry hc hψ T
    have := hT ψ hψ
    linarith
  · have e := gap_of_carry hc hφ T
    linarith

theorem justified_of_justifiedF_carry {l : C.Law} (hc : ∀ l' ∈ C.feasible, Carry C cap l' l)
    (h : JustifiedF C cap (kG C) l) : C.Justified l :=
  ⟨h.1, fun l' hl' hs => h.2 l' hl' (superiorFL_of_carry (hc l' hl') hs)⟩

theorem carry_of_co {l' l : C.Law} (h : CO C cap l) : Carry C cap l' l :=
  fun b hb => Or.inl (onFactorG_of_conduct (h b hb))

theorem carry_of_sure {l' l : C.Law} (h : ∀ b, cap b → ∀ s s', C.welfare l s b = C.welfare l s' b) :
    Carry C cap l' l :=
  fun b hb => Or.inl (onFactor_of_sure (h b hb))

theorem carry_of_hidden {G : Finset W.Being} {Θ A : Type*} {ty : W.Being → Θ} {u : Θ → A → ℝ} {Adm : Set A}
    {alloc : C.Law → A} (P : HiddenAbility C G ty u Adm alloc) (l' l : C.Law) : Carry C cap l' l := fun b _ => by
  by_cases hb : b ∈ G
  · exact Or.inl fun s s' _ => by rw [P.inside l s b hb, P.inside l s' b hb]
  · exact Or.inr fun s => P.outside l' l s b hb

theorem justified_of_justifiedF_hidden {G : Finset W.Being} {Θ A : Type*} {ty : W.Being → Θ} {u : Θ → A → ℝ}
    {Adm : Set A} {alloc : C.Law → A} (P : HiddenAbility C G ty u Adm alloc) {l : C.Law}
    (h : JustifiedF C cap (kG C) l) : C.Justified l :=
  justified_of_justifiedF_carry (fun l' _ => carry_of_hidden P l' l) h

theorem justified_of_justifiedF_sure (hs : ∀ (l : C.Law) b s s', C.welfare l s b = C.welfare l s' b) {l : C.Law}
    (h : JustifiedF C cap (kG C) l) : C.Justified l :=
  justified_of_justifiedF_carry (fun _ _ => carry_of_sure fun b _ => hs l b) h

theorem sum_cmean (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * cmean C (kG C) w s b = ∑ s ∈ C.states, C.prob s * w s b := by
  simp only [cmean_eq_cls]
  exact tower (kG C) b (fun x => w x b)

theorem sum_le_lin {φ : ℝ → ℝ} {t k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) (x : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (x s) ≤
      ∑ s ∈ C.states, C.prob s * φ t + k * (∑ s ∈ C.states, C.prob s * x s - ∑ s ∈ C.states, C.prob s * t) := by
  calc ∑ s ∈ C.states, C.prob s * φ (x s) ≤ ∑ s ∈ C.states, C.prob s * (φ t + k * (x s - t)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hk (x s)) (C.prob_pos s).le
    _ = _ := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring

theorem posF_le_lin {φ : ℝ → ℝ} {t k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) (w : C.State → W.Being → ℝ)
    (b : W.Being) :
    posF C cap (kG C) φ w b ≤
      ∑ s ∈ C.states, C.prob s * φ t + k * (∑ s ∈ C.states, C.prob s * w s b - ∑ s ∈ C.states, C.prob s * t) := by
  unfold posF
  split_ifs
  · have := sum_le_lin (C := C) hk (fun s => cmean C (kG C) w s b)
    rwa [sum_cmean] at this
  · exact sum_le_lin hk (fun s => w s b)

theorem superiorFL_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in atTop,
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    SuperiorFL C cap (kG C) l' l := by
  refine ⟨hsh.mono fun T hT φ hφ => ?_, id, chooser_id, hsh.mono fun T hT => ?_⟩
  · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
    have hsw : ∑ b ∈ W.upto T, C.chance b *
        (∑ s ∈ C.states, C.prob s * C.welfare l s b - ∑ s ∈ C.states, C.prob s * t) =
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h1 : valueF C cap (kG C) T φ (C.welfare l) ≤
        ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ t +
          k * ∑ b ∈ W.upto T, C.chance b *
            (∑ s ∈ C.states, C.prob s * C.welfare l s b - ∑ s ∈ C.states, C.prob s * t) := by
      unfold valueF
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      have := mul_le_mul_of_nonneg_left (posF_le_lin (cap := cap) hk (C.welfare l) b) (C.chance_pos b).le
      linarith
    have h2 : ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ t ≤
        valueF C cap (kG C) T φ (C.welfare l') := by
      refine le_trans ?_ (post_le_valueF hφ T (C.welfare l'))
      rw [VeilRobust.valueP_eq_beings]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hφ.1 (hfl s b)) (C.prob_pos s).le) (C.chance_pos b).le
    rw [hsw] at h1
    have h3 := mul_le_mul_of_nonneg_left hT.le hk0
    rw [mul_zero] at h3
    linarith
  · rw [valueG_id, valueG_id]
    exact Contract.value_id_lt_of_floor hfl hT

theorem sum_le_of_mean {φ : ℝ → ℝ} (hφ : Chooser φ) {t : ℝ} (x : C.State → ℝ)
    (hm : ∑ s ∈ C.states, C.prob s * x s ≤ (∑ s ∈ C.states, C.prob s) * t) :
    ∑ s ∈ C.states, C.prob s * φ (x s) ≤ ∑ s ∈ C.states, C.prob s * φ t := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  have h1 := sum_le_lin (C := C) hk x
  have e : ∑ s ∈ C.states, C.prob s * t = (∑ s ∈ C.states, C.prob s) * t := (Finset.sum_mul _ _ _).symm
  have h2 := mul_le_mul_of_nonneg_left (sub_nonpos.2 (e ▸ hm)) hk0
  rw [mul_zero] at h2
  linarith

theorem beingDom_of_floor {w w' : C.State → W.Being → ℝ} {b : W.Being} {t : ℝ} (hfl : ∀ s, t ≤ w s b)
    (hm : ∑ s ∈ C.states, C.prob s * w' s b ≤ (∑ s ∈ C.states, C.prob s) * t) : BeingDom C w w' b := fun φ hφ => by
  have hw : ∑ s ∈ C.states, C.prob s * φ t ≤ ∑ s ∈ C.states, C.prob s * φ (w s b) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s)) (C.prob_pos s).le
  refine ⟨(sum_le_of_mean hφ (fun s => w' s b) hm).trans hw, ?_⟩
  have hm' : ∑ s ∈ C.states, C.prob s * cmean C (kG C) w' s b ≤ (∑ s ∈ C.states, C.prob s) * t := by
    rw [sum_cmean]; exact hm
  exact (sum_le_of_mean hφ (fun s => cmean C (kG C) w' s b) hm').trans (hw.trans (post_le_cmean hφ w b))

end Tools

section Pareto

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem Contract.Justified.efficient_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) : C.Efficient l :=
  efficient_of_justifiedF h

theorem Contract.Justified.necessary_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) :
    ¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l :=
  efficient_of_justifiedF h

theorem Derived.p6_efficiency_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) : C.Efficient l :=
  efficient_of_justifiedF h

theorem DueProcess.nulla_poena_G2 {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} (h : JustifiedF C cap (kG C) l) :
    ∀ s b, S.sanction l s b ≤ S.prescribed l s b := by
  intro s b
  by_contra hlt
  push Not at hlt
  obtain ⟨out, hout⟩ := hC.outcome
  have hw : ∀ s b, C.welfare (S.prosp l) s b =
      C.welfare l s b + (S.sanction l s b - S.sanction (S.prosp l) s b) := by
    intro s b
    rw [hout, hout, DueProcess.deters_nothing hA l]
    ring
  refine h.2 _ (S.prosp_feasible l h.1) (superiorG_of_le_lt cap (fun s b => ?_) ⟨s, b, ?_⟩)
  · rw [hw, S.sanction_prosp]
    have := min_le_left (S.sanction l s b) (S.prescribed l s b)
    linarith
  · rw [hw, S.sanction_prosp, min_eq_right hlt.le]
    linarith

theorem CriminalGeneral.no_analogy_G2 {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} (h : JustifiedF C cap (kG C) l) (s : C.State) (b : W.Being) :
    ¬ CriminalGeneral.Analogy S l s b := fun ha => by
  have := DueProcess.nulla_poena_G2 hA hC h s b
  linarith [ha.1, ha.2]

theorem International.Justified.restriction_protects_G2 {l l' : C.Law} (hl : JustifiedF C cap (kG C) l)
    (hf : l' ∈ C.feasible) {b : W.Being} (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ∃ s c, c ≠ b ∧ C.welfare l' s c < C.welfare l s c := by
  by_contra hno
  push Not at hno
  refine efficient_of_justifiedF hl ⟨l', hf, fun s c => ?_, hgain.imp fun s h => ⟨b, h⟩⟩
  by_cases hc : c = b
  · subst hc; exact hself s
  · exact hno s c hc

theorem EqualRights.holds_of_nonRival_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) {r : W.Right}
    (hr : EqualRights.NonRival C r) {b : W.Being} (hb : W.capable b r) : C.holds l b r := by
  by_contra hn
  obtain ⟨l', hl', hothers, hself, s, hs⟩ := hr.grant l h.1 b hb hn
  refine efficient_of_justifiedF h ⟨l', hl', fun s' c => ?_, s, b, hs⟩
  by_cases hc : c = b
  · subst hc; exact hself s'
  · exact hothers s' c hc

theorem EqualRights.equalRights_of_nonRival_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hp : ∀ r, EqualRights.NonRival C r) : C.EqualRights l :=
  fun r _ _ hb hb' => iff_of_true (EqualRights.holds_of_nonRival_G2 h (hp r) hb)
    (EqualRights.holds_of_nonRival_G2 h (hp r) hb')

theorem Suffering.justified_weakProtects_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) :
    Suffering.WeakProtects C l :=
  fun l' hl' _ _ hs => h.2 l' hl' (superiorG_of_paretoBetter cap hs.paretoBetter)

theorem Derived.p5_weak_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) : Suffering.WeakProtects C l :=
  Suffering.justified_weakProtects_G2 h

theorem Suffering.justified_relief_costs_G2 {l l' : C.Law} (h : JustifiedF C cap (kG C) l) (hl' : l' ∈ C.feasible)
    {s : C.State} {b : W.Being} (hlt : C.suffering l' s b < C.suffering l s b)
    (hg : Suffering.goods C l s b ≤ Suffering.goods C l' s b) :
    ∃ s' c, C.welfare l' s' c < C.welfare l s' c := by
  by_contra hne
  push Not at hne
  exact Suffering.justified_weakProtects_G2 h l' hl' s b ⟨hlt, hg, hne⟩

theorem Suffering.justified_no_free_relief_G2 {l l' : C.Law} (h : JustifiedF C cap (kG C) l)
    (hl' : l' ∈ C.feasible) (hg : ∀ s c, Suffering.goods C l s c ≤ Suffering.goods C l' s c)
    (hs : ∀ s c, C.suffering l' s c ≤ C.suffering l s c) :
    ∀ s c, C.suffering l' s c = C.suffering l s c := by
  intro s c
  by_contra hne
  refine Suffering.justified_weakProtects_G2 h l' hl' s c ⟨lt_of_le_of_ne (hs s c) hne, hg s c, fun s' c' => ?_⟩
  rw [Suffering.welfare_eq_goods, Suffering.welfare_eq_goods]
  linarith [hg s' c', hs s' c']

theorem Proportionality.suitable_of_justified_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hp : Proportionality.MeasuresMatter C) {m : C.Measure} (hm : C.inForce l m) :
    Contract.Suitable C l m := by
  by_contra hs
  refine hp.not_idle l m hm ?_
  have hle : ∀ s b, C.welfare l s b ≤ C.welfare (C.without l m) s b :=
    fun s b => not_lt.1 fun hlt => hs ⟨s, b, hlt⟩
  by_contra hi
  have hst : ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b := by
    by_contra hn
    exact hi fun s b => le_antisymm (not_lt.1 fun hlt => hn ⟨s, b, hlt⟩) (hle s b)
  exact efficient_of_justifiedF h ⟨_, C.without_feasible l m h.1 hm, hle, hst⟩

theorem Proportionality.proportionateV_of_justified_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hp : Proportionality.MeasuresMatter C) :
    ∀ m, C.inForce l m → Contract.Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧
      ¬ SuperiorFL C cap (kG C) (C.without l m) l :=
  fun _ hm => ⟨Proportionality.suitable_of_justified_G2 h hp hm, efficient_of_justifiedF h,
    h.2 _ (C.without_feasible l _ h.1 hm)⟩

theorem Derived.p2_proportionality_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hp : Proportionality.MeasuresMatter C) :
    ∀ m, C.inForce l m → Contract.Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧
      ¬ SuperiorFL C cap (kG C) (C.without l m) l :=
  Proportionality.proportionateV_of_justified_G2 h hp

end Pareto

section TaxHidden

open _root_.Lex.Tax _root_.Lex.Contract

variable {W : World} {C : Contract W} {cap : W.Being → Prop}
variable {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ} {alloc : C.Law → Alloc}

theorem Tax.TwoTypes.unbeaten_G2 [Nonempty C.State] (hT : TwoTypes C G ty vL vH E alloc) {l : C.Law}
    (h : JustifiedF C cap (kG C) l) {A' : Alloc} (hA' : Admissible vL vH (wt C G ty false) (wt C G ty true) E A')
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) A')
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) A') : False :=
  hT.unbeaten (justified_of_justifiedF_hidden hT.toHidden h) hA' hle hlt

theorem Tax.Justified.mirrlees_G2 [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l)) :
    (alloc l).yH = yHs ∧ UH vH (alloc l) - UL vL (alloc l) = D vL vH (alloc l).yL ∧
      wt C G ty false * ((alloc l).cL - (alloc l).yL) + wt C G ty true * ((alloc l).cH - (alloc l).yH) + E = 0 ∧
      (yLs ≠ yHs → (alloc l).yL ≠ yHs) :=
  Tax.Justified.mirrlees hT hS (justified_of_justifiedF_hidden hT.toHidden h) hA

theorem Tax.Justified.redistributes_G2 [Nonempty C.State] {yLs yHs : ℝ} {alloc : C.Law → Alloc}
    (hT : TwoTypes C G ty vL vH 0 alloc) (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {l : C.Law}
    (h : JustifiedF C cap (kG C) l) (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) 0 (alloc l)) :
    (alloc l).yL < (alloc l).cL ∧ (alloc l).cH < (alloc l).yH ∧ (alloc l).yH = yHs :=
  Tax.Justified.redistributes hT hS hne (justified_of_justifiedF_hidden hT.toHidden h) hA

theorem Tax.Justified.not_laissezFaire_G2 [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {l : C.Law} (h : JustifiedF C cap (kG C) l) :
    alloc l ≠ lf (wt C G ty false) (wt C G ty true) E yLs yHs :=
  Tax.Justified.not_laissezFaire hT hS hne (justified_of_justifiedF_hidden hT.toHidden h)

theorem Tax.Justified.bottom_band_G2 [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l)) :
    (alloc l).yL ≤ yLs ∧ ∀ y', 0 ≤ y' → y' ≤ yHs → D vL vH (alloc l).yL ≤ D vL vH y' →
      wt C G ty false * (y' - vL y') - wt C G ty true * D vL vH y' ≤
        wt C G ty false * ((alloc l).yL - vL (alloc l).yL) - wt C G ty true * D vL vH (alloc l).yL :=
  Tax.Justified.bottom_band hT hS (justified_of_justifiedF_hidden hT.toHidden h) hA

theorem Tax.Justified.saving_undistorted_G2 [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {h : ℝ → ℝ} {p E bs : ℝ} {alloc : C.Law → SAlloc} (hT : TwoTypesS C G ty vL vH h h p E alloc) (hbs0 : 0 ≤ bs)
    (hbs : ∀ b, b ≠ bs → h b - p * b < h bs - p * bs) {l : C.Law} (hl : JustifiedF C cap (kG C) l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = bs ∧ (alloc l).bH = bs :=
  Tax.Justified.saving_undistorted hT hbs0 hbs (justified_of_justifiedF_hidden hT.toHidden hl) hA

theorem TaxBases.Justified.charge_exact_G2 [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {h : ℝ → ℝ} {p e E : ℝ} {alloc : C.Law → SAlloc} (P : TaxBases.TwoTypesX C G ty vL vH h p e E alloc) {xo : ℝ}
    (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (wt C G ty false + wt C G ty true)) * x <
      h xo - (p + e * (wt C G ty false + wt C G ty true)) * xo)
    {l : C.Law} (hl : JustifiedF C cap (kG C) l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = xo ∧ (alloc l).bH = xo :=
  TaxBases.Justified.charge_exact P hxo0 hxo (justified_of_justifiedF_hidden P.toHidden hl) hA

theorem TaxBases.Justified.uniform_goods_G2 [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {h : ℝ → ℝ} {p E : ℝ} {alloc : C.Law → SAlloc} (P : TaxBases.TwoTypesX C G ty vL vH h p 0 E alloc) {xo : ℝ}
    (hxo0 : 0 ≤ xo) (hxo : ∀ x, x ≠ xo → h x - p * x < h xo - p * xo) {l : C.Law} (hl : JustifiedF C cap (kG C) l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = xo ∧ (alloc l).bH = xo :=
  TaxBases.Justified.uniform_goods P hxo0 hxo (justified_of_justifiedF_hidden P.toHidden hl) hA

theorem TaxBases.Justified.top_not_below_G2 [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → ℕ}
    {v : ℕ → ℝ → ℝ} {n : ℕ} {w : ℕ → ℝ} {E : ℝ} {sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)}
    (P : TaxBases.NTypes C G ty v n w E sched) (hG : G.Nonempty) (hsc : TaxBases.SingleCrossing v) {ys : ℝ}
    (htop : ∀ y, y ≠ ys → y - v n y < ys - v n ys) {l : C.Law} (hl : JustifiedF C cap (kG C) l)
    (hIC : TaxBases.ICn v n (sched l).1 (sched l).2) (hB : TaxBases.Budn w n E (sched l).1 (sched l).2)
    (hy0 : 0 ≤ (sched l).2 n) : ¬ (sched l).2 n < ys :=
  TaxBases.Justified.top_not_below P hG hsc htop (justified_of_justifiedF_hidden P.toHidden hl) hIC hB hy0

theorem ThreeActors.Tax3.mir_band_G2 {cap : Worlds.Gen3.world.Being → Prop} {A : Alloc}
    (h : JustifiedF ThreeActors.Tax3.mirC cap (kG ThreeActors.Tax3.mirC) A) :
    2 / 3 ≤ A.yL ∧ A.yL ≤ 1 ∧ A.yH = 2 :=
  ThreeActors.Tax3.mir_band (justified_of_justifiedF_sure (fun _ _ _ _ => rfl) h)

theorem ThreeActors.Tax3.as_result_G2 {cap : Worlds.Gen3.world.Being → Prop} {A : SAlloc}
    (h : JustifiedF ThreeActors.Tax3.asC cap (kG ThreeActors.Tax3.asC) A)
    (hA : SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A) :
    A.bL = 1 ∧ A.bH = 1 :=
  ThreeActors.Tax3.as_result (justified_of_justifiedF_sure (fun _ _ _ _ => rfl) h) hA

theorem Tax.Justified.inheritance_full_G2 [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ}
    {A : W.Being → ℝ} {τ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) (hfeas : inh 1 ∈ C.feasible)
    (h : JustifiedF C cap (kG C) (inh τ)) : τ = 1 := by
  by_contra hτ
  have hc : Carry C cap (inh 1) (inh τ) := fun b _ => by
    by_cases hb : b ∈ G
    · exact Or.inl fun s s' _ => by rw [hin τ s b hb, hin τ s' b hb]
    · exact Or.inr fun s => hout 1 τ s b hb
  exact h.2 _ hfeas (superiorFL_of_carry hc (inheritance_equalize_superior hin hout hτ hne))

theorem Tax.Justified.inheritance_over_income_G2 [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {xL xH AL AH : ℝ} {law : ℝ → ℝ → C.Law} (hT : Heirs C G ty xL xH AL AH law) (hA : AL < AH)
    (hX : 0 < wmean (wt C G ty false) (wt C G ty true) xL xH) {t τ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hJ : JustifiedF C cap (kG C) (law t τ)) : τ = 1 ∧ t ≤ 1 / 2 := by
  have hc : ∀ t' τ', Carry C cap (law t' τ') (law t τ) := fun t' τ' b _ => by
    by_cases hb : b ∈ G
    · exact Or.inl fun s s' _ => by rw [hT.inside t τ s b hb, hT.inside t τ s' b hb]
    · exact Or.inr fun s => hT.outside t' τ' t τ s b hb
  have h2 : ∀ t' τ', law t' τ' ∈ C.feasible → ¬ C.Superior (law t' τ') (law t τ) :=
    fun t' τ' hf hs => hJ.2 _ hf (superiorFL_of_carry (hc t' τ') hs)
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  set p := wt C G ty false
  set q := wt C G ty true
  set X := wmean p q xL xH
  set Ab := wmean p q AL AH
  have hgv : ∀ (φ : ℝ → ℝ) (t τ : ℝ) (s : C.State), ∑ b ∈ G, C.chance b * φ (C.welfare (law t τ) s b) =
      p * φ (heir X Ab xL AL t τ) + q * φ (heir X Ab xH AH t τ) := by
    intro φ t τ s
    have e : ∀ b ∈ G, C.chance b * φ (C.welfare (law t τ) s b) =
        C.chance b * (fun i => φ (heir X Ab (if i then xH else xL) (if i then AH else AL) t τ)) (ty b) := by
      intro b hb; rw [hT.inside t τ s b hb]
    rw [Finset.sum_congr rfl e,
      sum_by_type G ty (fun i => φ (heir X Ab (if i then xH else xL) (if i then AH else AL) t τ))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : τ < 1 := lt_of_le_of_ne hτ1 hne
    obtain ⟨hc, hord, hstrict⟩ := inheritance_contraction (t := t) hwL hwH hT.x_le hT.A_le hlt.le le_rfl
    refine h2 t 1 (hT.feasible t 1 ht0 ht1 zero_le_one le_rfl) (superior_of_groupState (G := G)
      (fun s b hb => hT.outside t 1 t τ s b hb) (fun φ hφ s => ?_) ?_)
    · rw [hgv, hgv]; exact hc φ hφ
    · refine ⟨fun z => min z (heir X Ab xL AL t 1), chooser_min _, s0, ?_⟩
      rw [hgv (fun z => min z (heir X Ab xL AL t 1)), hgv (fun z => min z (heir X Ab xL AL t 1))]
      have hs := hstrict hA hlt
      rw [min_self, min_eq_right hord, min_eq_left hs.le]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (heir X Ab xH AH t τ) (heir X Ab xL AL t 1)) hwH.le]
  · by_contra hgt
    push Not at hgt
    obtain ⟨b0, hb0⟩ : ∃ b, b ∈ G.filter (fun b => ty b = false) := by
      have := hwL
      simp only [p, wt] at this
      by_contra hn; push Not at hn
      rw [Finset.filter_eq_empty_iff.2 fun b hb hb' => hn b (Finset.mem_filter.2 ⟨hb, hb'⟩)] at this
      simp at this
    obtain ⟨hb0G, -⟩ := Finset.mem_filter.1 hb0
    have hlt : ∀ s b, b ∈ G → C.welfare (law t τ) s b < C.welfare (law (1 / 2) τ) s b := by
      intro s b hb
      rw [hT.inside t τ s b hb, hT.inside (1 / 2) τ s b hb]
      exact earned_laffer (by split_ifs <;> linarith [hT.x_nonneg, hT.x_le]) hX hgt ht1
    refine efficient_of_justifiedF hJ ⟨law (1 / 2) τ, hT.feasible _ _ (by norm_num) (by norm_num) hτ0 hτ1,
      fun s b => ?_, s0, b0, hlt s0 b0 hb0G⟩
    by_cases hb : b ∈ G
    · exact (hlt s b hb).le
    · exact (hT.outside t τ (1 / 2) τ s b hb).le

end TaxHidden

section IPFamily

open _root_.Lex.IP

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {G : Finset W.Being} {base : C.State → ℝ}

theorem IP.not_justifiedF_of_total_lt (hS : Contract.Shareable C G) {l l' : C.Law} (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∀ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare l' s b) : ¬ JustifiedF C cap (kG C) l := by
  intro h
  obtain ⟨l'', h'', hp⟩ := hS l hl l' hl' hout hlt
  exact efficient_of_justifiedF h ⟨l'', h'', hp⟩

variable {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law} {policy : C.Law → Θ} {S : Θ → ℝ}

theorem IP.PolicyFamily.justified_max_G2 (hF : PolicyFamily C G ΘF pol policy S base)
    (hS : Contract.Shareable C G) {l : C.Law} (h : JustifiedF C cap (kG C) l) {θ : Θ} (hθ : θ ∈ ΘF) :
    S θ ≤ S (policy l) := by
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  refine IP.not_justifiedF_of_total_lt hS h.1 (hF.pol_feasible θ hθ)
    (fun s b hb => (hF.outside _ h.1 _ (hF.pol_feasible θ hθ) s b hb).le) (fun s => ?_) h
  calc ∑ b ∈ G, C.welfare l s b ≤ base s + S (policy l) := hF.total_le l h.1 s
    _ < base s + S θ := by linarith
    _ = ∑ b ∈ G, C.welfare (pol θ) s b := (hF.total_pol θ hθ s).symm

theorem IP.PolicyFamily.justified_unique_G2 (hF : PolicyFamily C G ΘF pol policy S base)
    (hS : Contract.Shareable C G) {l : C.Law} (h : JustifiedF C cap (kG C) l) {θs : Θ} (hθs : θs ∈ ΘF)
    (huniq : ∀ θ ∈ ΘF, θ ≠ θs → S θ < S θs) : policy l = θs := by
  by_contra hne
  exact absurd (IP.PolicyFamily.justified_max_G2 hF hS h hθs) (not_le.2 (huniq _ (hF.policy_mem l h.1) hne))

theorem IP.PolicyFamily.justified_least_G2 {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base)
    (hS : Contract.Shareable C G) {l : C.Law} (h : JustifiedF C cap (kG C) l) (hu : wk.UniqueOpt) :
    policy l = wk.least :=
  IP.PolicyFamily.justified_unique_G2 hF hS h ⟨Work.least_nonneg, Work.least_le_one hu.prof_pos hu.le_one⟩
    fun _ hx hne => Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx.1 hne

theorem IP.PolicyFamily.justified_later_shortens_G2 {pol : ℝ → C.Law} {policy : C.Law → ℝ} {Sp Sl : ℝ → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (fun x => Sp x + Sl x) base) (hS : Contract.Shareable C G)
    {l : C.Law} (h : JustifiedF C cap (kG C) l) (hl : StrictAntiOn Sl (Set.Icc 0 1)) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc 0 1) (hmax : ∀ x ∈ Set.Icc 0 1, Sp x ≤ Sp x₁) : policy l ≤ x₁ :=
  argmax_le hl hx₁ (hF.policy_mem l h.1) hmax fun _ hx => IP.PolicyFamily.justified_max_G2 hF hS h hx

theorem IP.PolicyFamily.justified_need_G2 {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law}
    {policy : C.Law → ι → ℝ}
    (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base)
    (hS : Contract.Shareable C G) {l : C.Law} (h : JustifiedF C cap (kG C) l) (hu : ∀ i, (wk i).UniqueOpt) :
    policy l = fun i => (wk i).least :=
  IP.PolicyFamily.justified_unique_G2 hF hS h
    (fun i => ⟨Work.least_nonneg, Work.least_le_one (hu i).prof_pos (hu i).le_one⟩)
    fun _ hτ hne => Work.need_rule_unique wk hu (fun i => (hτ i).1) hne

theorem IP.PolicyFamily.justified_kind_blind_G2 {ι : Type*} [Fintype ι] {wk : ι → Work}
    {pol : (ι → ℝ) → C.Law} {policy : C.Law → ι → ℝ}
    (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base)
    (hS : Contract.Shareable C G) {l : C.Law} (h : JustifiedF C cap (kG C) l) (hu : ∀ i, (wk i).UniqueOpt)
    {i j : ι} (hij : wk i = wk j) : policy l i = policy l j := by
  rw [IP.PolicyFamily.justified_need_G2 hF hS h hu]
  simp only [hij]

theorem IP.PolicyFamily.justified_anyway_G2 {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) (hS : Contract.Shareable C G) {l : C.Law}
    (h : JustifiedF C cap (kG C) l) (hπ : 0 < wk.prof) (hd : 0 < wk.dwl) (hanyway : wk.cost ≤ wk.own)
    (hv : wk.cost < wk.val + wk.own) : policy l = 0 := by
  have h0 := Work.least_eq_zero hπ hanyway
  rw [IP.PolicyFamily.justified_least_G2 hF hS h ⟨hπ, hd, by rw [h0]; linarith, by linarith⟩, h0]

end IPFamily

section IPModels

open _root_.Lex.IP _root_.Lex.IP.Models _root_.Lex.IP.Work

variable {cap : world.Being → Prop}

theorem IP.Models.m2_justified_term_G2 {l : C2.Law} (h : JustifiedF C2 cap (kG C2) l) : l.1 = 1 / 4 :=
  IP.PolicyFamily.justified_unique_G2 m2_family (shareableT hg3) h ⟨by norm_num, by norm_num⟩
    fun x hx hne => m2_unique x hx hne

theorem IP.Models.m3_terms_G2 {wh wa : Work} (hh : Small wh) (ha : Small wa) (uh : wh.UniqueOpt)
    (ua : wa.UniqueOpt) {l : (C3 wh wa).Law} (h : JustifiedF (C3 wh wa) cap (kG (C3 wh wa)) l) :
    l.1 0 = wh.least ∧ l.1 1 = wa.least := by
  have e := IP.PolicyFamily.justified_need_G2 (m3_family hh ha) (shareableT (g4_bounded hh ha)) h fun i => by
    fin_cases i
    exacts [uh, ua]
  exact ⟨congrFun e 0, congrFun e 1⟩

theorem IP.Models.m3_ai_anyway_G2 {l : (C3 wNeed wAnyway).Law}
    (h : JustifiedF (C3 wNeed wAnyway) cap (kG (C3 wNeed wAnyway)) l) : l.1 0 = 1 / 2 ∧ l.1 1 = 0 := by
  have := IP.Models.m3_terms_G2 wNeed_small wAnyway_small wNeed_unique wAnyway_unique h
  rw [wNeed_least, wAnyway_least] at this
  exact this

theorem IP.Models.m3_swapped_G2 {l : (C3 wAnyway wNeed).Law}
    (h : JustifiedF (C3 wAnyway wNeed) cap (kG (C3 wAnyway wNeed)) l) : l.1 0 = 0 ∧ l.1 1 = 1 / 2 := by
  have := IP.Models.m3_terms_G2 wAnyway_small wNeed_small wAnyway_unique wNeed_unique h
  rw [wNeed_least, wAnyway_least] at this
  exact this

theorem IP.Models.m3_same_G2 {w : Work} (hw : Small w) (hu : w.UniqueOpt) {l : (C3 w w).Law}
    (h : JustifiedF (C3 w w) cap (kG (C3 w w)) l) : l.1 0 = l.1 1 := by
  have := IP.Models.m3_terms_G2 hw hw hu hu h
  rw [this.1, this.2]

theorem IP.Models.m4_instrument_G2 {w : Work} {ex : ℝ} (hw : Small w) (hex0 : 0 ≤ ex) (hex1 : ex ≤ 1)
    (hu : w.own < w.cost) (h1 : w.cost - w.own ≤ w.prof) (hne : ex * w.prof ≠ w.dwl) {l : (C4 w ex).Law}
    (h : JustifiedF (C4 w ex) cap (kG (C4 w ex)) l) : l.1 = false ↔ ex * w.prof < w.dwl := by
  have hg := g5_bounded hw hex0 hex1 hu.le h1
  have hF : PolicyFamily (C4 w ex) Finset.univ Set.univ (ipL hg) Prod.fst (S5 w ex) (fun _ => 0) :=
    familyT hg fun θ _ => g5_sum θ
  have hS := shareableT (ΘF := Set.univ) (cr := 0) (ret := fun _ => 0) (cost := 0) (fr := fun _ _ => True) hg
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : S5 w ex true < S5 w ex false := by
      show w.surplus w.least < w.prizeSurplus ex 0 (w.leastPrize 0)
      exact (prize_better_iff hw.prof_pos zero_lt_one hu).2 (by rw [sub_zero, mul_one]; exact hlt)
    have e := IP.PolicyFamily.justified_unique_G2 hF hS h (θs := false) trivial fun θ _ hθ => by
      cases θ
      · exact absurd rfl hθ
      · exact hp
    exact ⟨fun _ => hlt, fun _ => e⟩
  · have hr : S5 w ex false < S5 w ex true := by
      show w.prizeSurplus ex 0 (w.leastPrize 0) < w.surplus w.least
      exact (right_better_iff hw.prof_pos zero_lt_one hu).2 (by rw [sub_zero, mul_one]; exact hgt)
    have e := IP.PolicyFamily.justified_unique_G2 hF hS h (θs := true) trivial fun θ _ hθ => by
      cases θ
      · exact hr
      · exact absurd rfl hθ
    rw [e]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (not_lt.2 hgt.le)⟩

theorem IP.Models.m4_prize_G2 {l : (C4 wNeed (1 / 4)).Law}
    (h : JustifiedF (C4 wNeed (1 / 4)) cap (kG (C4 wNeed (1 / 4))) l) : l.1 = false :=
  (IP.Models.m4_instrument_G2 wNeed_small (by norm_num) (by norm_num) (by norm_num [wNeed]) (by norm_num [wNeed])
    (by norm_num [wNeed]) h).2 (by norm_num [wNeed])

theorem IP.Models.m4_right_G2 {l : (C4 wNeed 1).Law} (h : JustifiedF (C4 wNeed 1) cap (kG (C4 wNeed 1)) l) :
    l.1 = true := by
  have := IP.Models.m4_instrument_G2 wNeed_small (by norm_num) (by norm_num) (by norm_num [wNeed])
    (by norm_num [wNeed]) (by norm_num [wNeed]) h
  cases hl : l.1
  · exact absurd (this.1 hl) (by norm_num [wNeed])
  · rfl

end IPModels

section Regulation

variable {W : World} {C : Contract W} {cap : W.Being → Prop}
variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Contract.Regulation.test_G2 (hR : Contract.Regulation C G lf lr base m y)
    (h : JustifiedF C cap (kG C) lr) (hlf : lf ∈ C.feasible) (hG : G.Nonempty) :
    (∑ s ∈ C.states, C.prob s) * m ≤ ∑ s ∈ C.states, C.prob s * y s := by
  by_contra hlt
  push Not at hlt
  refine h.2 lf hlf (superiorFL_of_beingDom (fun b => ?_) ?_)
  · by_cases hb : b ∈ G
    · refine beingDom_of_floor (t := base b + m) (fun s => (hR.market s b hb).ge) ?_
      have e2 : ∀ s, C.welfare lr s b = base b + y s := fun s => hR.regulated s b hb
      simp only [e2]
      rw [Contract.sum_prob_add (base b) y, mul_add]
      linarith [mul_comm (base b) (∑ s ∈ C.states, C.prob s)]
    · exact beingDom_of_eq fun s => hR.outside s b hb
  · obtain ⟨b0, hb0⟩ := hG
    refine Filter.eventually_atTop.2 ⟨W.gen b0, fun T hT => ?_⟩
    rw [Contract.value_by_being, Contract.value_by_being]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (hR.being_le chooser_id hlt.le b) (C.chance_pos b).le) ⟨b0, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)
    have e1 : ∀ s, C.welfare lf s b0 = base b0 + m := fun s => hR.market s b0 hb0
    have e2 : ∀ s, C.welfare lr s b0 = base b0 + y s := fun s => hR.regulated s b0 hb0
    simp only [e1, e2, id]
    rw [Contract.sum_prob_add (base b0) y, Contract.sum_prob_add (base b0) (fun _ => m), ← Finset.sum_mul]
    linarith

theorem Contract.Regulation.needs_failure_G2 (hR : Contract.Regulation C G lf lr base m y)
    (h : JustifiedF C cap (kG C) lr) (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} (hr : W.actor r)
    {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) : m < Sstar := by
  have htest := Contract.Regulation.test_G2 hR h hlf hG
  obtain ⟨⟨s1, hs1⟩, -⟩ := C.bad_possible r hr
  have hlt : ∑ s ∈ C.states, C.prob s * y s < ∑ s ∈ C.states, C.prob s * Sstar :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s1, C.mem_states s1, mul_lt_mul_of_pos_left (hcap s1 hs1) (C.prob_pos s1)⟩
  rw [← Finset.sum_mul] at hlt
  have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s1, C.mem_states s1⟩
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_left hc hP.le
  linarith

theorem Contract.Regulation.capture_test_G2 (hR : Contract.Regulation C G lf lr base m y)
    (h : JustifiedF C cap (kG C) lr) (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being}
    {Sstar Rgood Rbad : ℝ} (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood)
    (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) := by
  have htest := Contract.Regulation.test_G2 hR h hlf hG
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) (fun s => C.prob s * y s)
  have hb : ∑ s ∈ C.states.filter (C.bad · r), C.prob s * y s =
      (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * (Sstar - Rbad) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hbadr s (Finset.mem_filter.1 hs).2]
  have hg : ∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s * y s =
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * (Sstar - Rgood) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hgood s (Finset.mem_filter.1 hs).2]
  have hP := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) C.prob
  have hPS := congrArg (· * Sstar) hP
  nlinarith

theorem Education.provision_capture_test_G2 {lV lP : C.Law} (hR : Contract.Regulation C G lV lP base m y)
    (h : JustifiedF C cap (kG C) lP) (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being}
    {Sstar Rgood Rbad : ℝ} (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood)
    (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) :=
  Contract.Regulation.capture_test_G2 hR h hlV hG hgood hbadr

theorem Education.provision_needs_failure_G2 {lV lP : C.Law} (hR : Contract.Regulation C G lV lP base m y)
    (h : JustifiedF C cap (kG C) lP) (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} (hr : W.actor r)
    {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) : m < Sstar :=
  Contract.Regulation.needs_failure_G2 hR h hlV hG hr hle hcap

theorem PropertyII.zoning_capture_test_G2 {lz : C.Law} (hR : Contract.Regulation C G lf lz base m y)
    (h : JustifiedF C cap (kG C) lz) (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being}
    {Sstar Rgood Rbad : ℝ} (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood)
    (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) :=
  Contract.Regulation.capture_test_G2 hR h hlf hG hgood hbadr

end Regulation

section Environment

open _root_.Lex.Environment

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem Environment.no_waste_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hF : Frugal C) {p : Place}
    (hG : LaterGain C p) (s : C.State) (n : ℕ) : C.use l s p n = Contract.taken C l s p n := by
  by_contra hne
  have hlt : Contract.taken C l s p n < C.use l s p n :=
    lt_of_le_of_ne (Contract.taken_le_use l s p n) (Ne.symm hne)
  obtain ⟨l', hl', hsh, hsu, h0, hu⟩ := hF l h.1
  have henv : ∀ s q m, C.env l s q m ≤ C.env l' s q m := fun s q =>
    env_le_of_use_le (h0 s q).ge fun m => (hu s q m).1
  have hwel : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b]
    exact sub_le_sub_right (C.good_mono_env b _ (henv s _ _)) _
  obtain ⟨b, hbp, hbg, hbs⟩ := hG n
  have hstrict : C.env l s p (n + 1) < C.env l' s p (n + 1) := by
    rw [C.env_step, C.env_step]
    have h1 := C.regen_mono p (henv s p n)
    have h2 := (hu s p n).2 hlt
    linarith
  refine h.2 l' hl' (superiorG_of_le_lt cap hwel ⟨s, b, ?_⟩)
  rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b, hbp, hbg]
  exact sub_lt_sub_right (hbs _ hstrict) _

theorem Environment.justified_protectsEnvForGood_genM_G2 (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnoughGen C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : JustifiedF C cap (kG C) l) :
    Contract.ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  have hR : RunsDown C l e0 := runsDown_of_below_gen hE hδ fun s => (hev s).mono fun n hn => by rwa [hpres] at hn
  exact h.2 lS hSf (superiorFL_of_floor hS (shortfall_neg_of_runsDown_genM hE hM hR))

theorem Environment.justified_protectsEnvForGood_G2 (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : JustifiedF C cap (kG C) l) :
    Contract.ProtectsEnvForGood C l :=
  Environment.justified_protectsEnvForGood_genM_G2 hE.toGen hpres hM.toGen hSf hS h

end Environment

section Markets

open _root_.Lex.Markets

variable {W : World} [Fintype W.Being] {G : Type} [Fintype G] {C : Contract W} {cap : W.Being → Prop}
  {E : C.State → Economy W.Being G} {alloc : C.Law → C.State → W.Being → G → ℝ}

omit [Fintype G] in
theorem Markets.Justified.allocation_efficient_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc) (h4 : Rich C E alloc) (s : C.State) :
    (E s).ParetoEfficient (alloc l s) := by
  classical
  refine ⟨h2 l h.1 s, fun y hy ⟨hle, b, hlt⟩ => ?_⟩
  obtain ⟨l', hl', hl'Y⟩ := h4 (fun s' => if s' = s then y else alloc l s') fun s' => by
    by_cases hs : s' = s
    · simp only [ite_eq_left hs]; exact hs ▸ hy
    · simp only [ite_eq_right hs]; exact h2 l h.1 s'
  have hY : ∀ s', alloc l' s' = if s' = s then y else alloc l s' := hl'Y
  refine efficient_of_justifiedF h ⟨l', hl', fun s' b' => ?_, s, b, ?_⟩
  · rw [h1, h1, hY]
    by_cases hs : s' = s
    · subst hs; simp only [ite_true]; exact hle b'
    · simp only [ite_eq_right hs]; exact le_rfl
  · rw [h1, h1, hY]
    simp only [ite_true]
    exact hlt

theorem Markets.Justified.marketAfterRedistribution_G2 [Nonempty W.Being] {l : C.Law}
    (h : JustifiedF C cap (kG C) l) (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc) (h3 : Nonsatiated C E)
    (h4 : Rich C E alloc) (hc : ∀ s b, ConvexPrefs ((E s).u b)) (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y})
    (hint : ∀ s b g, 0 < alloc l s b g) : MarketAfterRedistribution C E alloc l :=
  fun s => (Markets.Justified.allocation_efficient_G2 h h1 h2 h4 s).equilibrium_after_redistribution (h3 s) (hc s)
    (hcont s) (hint s)

theorem Derived.regulation_limited_to_market_failures_G2 [Nonempty W.Being] {G : Type} [Fintype G]
    {E : C.State → Markets.Economy W.Being G} {alloc : C.Law → C.State → W.Being → G → ℝ} {l : C.Law}
    (h : JustifiedF C cap (kG C) l) (h1 : Markets.OwnBundle C E alloc) (h2 : Markets.Scarce C E alloc)
    (h3 : Markets.Nonsatiated C E) (h4 : Markets.Rich C E alloc) (hc : ∀ s b, Markets.ConvexPrefs ((E s).u b))
    (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y}) (hint : ∀ s b g, 0 < alloc l s b g)
    {Gr : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
    (hR : Contract.Regulation C Gr lf lr base m y) (hJ : JustifiedF C cap (kG C) lr) (hlf : lf ∈ C.feasible)
    (hG : Gr.Nonempty) {r : W.Being} (hr : W.actor r) {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar)
    (hcap : ∀ s, C.bad s r → y s < Sstar) :
    Markets.MarketAfterRedistribution C E alloc l ∧ m < Sstar :=
  ⟨Markets.Justified.marketAfterRedistribution_G2 h h1 h2 h3 h4 hc hcont hint,
    Contract.Regulation.needs_failure_G2 hR hJ hlf hG hr hle hcap⟩

end Markets

section Verdicts

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem DueProcess.Verdicts.not_superior_of_U_G2 {l l' : C.Law} (V : DueProcess.Verdicts C l l') (hU : V.U < 0) :
    SuperiorFL C cap (kG C) l' l → False := by
  refine not_superiorFL_of_id ?_
  refine (Contract.eventually_value_sub {V.accused, V.victim} (fun s b hb => (V.outside hb).symm) id).mono
    fun T hT => ?_
  rw [Contract.delta_swap, DueProcess.Verdicts.delta_eq, DueProcess.Verdicts.D_id] at hT
  linarith

end Verdicts

section Subsidiarity

variable {W : World} {C : Contract W} {cap : W.Being → Prop}
  {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

def AsWellG (C : Contract W) (cap : W.Being → Prop) (move : C.Law → C.Task → C.Level → C.Law) (l : C.Law)
    (t : C.Task) (j k : C.Level) : Prop :=
  PrefersFL C cap (kG C) (move l t j) (move l t k)

def CapableG (C : Contract W) (cap : W.Being → Prop) (move : C.Law → C.Task → C.Level → C.Law)
    (can : C.Level → C.Task → Prop) (j : C.Level) (t : C.Task) : Prop :=
  C.affected t ⊆ C.scope j ∧ can j t ∧
    ∀ l ∈ C.feasible, ∀ k, C.smaller j k → can k t → AsWellG C cap move l t j k

def SubsidiaryCapableG (C : Contract W) (cap : W.Being → Prop) (move : C.Law → C.Task → C.Level → C.Law)
    (can : C.Level → C.Task → Prop) (l : C.Law) : Prop :=
  ∀ t, CapableG C cap move can (C.assigned l t) t ∧
    ∀ j, C.smaller j (C.assigned l t) → ¬ CapableG C cap move can j t

structure DevolutionG (C : Contract W) (cap : W.Being → Prop) (move : C.Law → C.Task → C.Level → C.Law)
    (can : C.Level → C.Task → Prop) : Prop where
  gain : ∀ l ∈ C.feasible, ∀ t j k, C.smaller j k → CapableG C cap move can j t → can k t →
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop,
      valueF C cap (kG C) T φ (C.welfare (move l t k)) < valueF C cap (kG C) T φ (C.welfare (move l t j))

structure UnableG (C : Contract W) (cap : W.Being → Prop) (move : C.Law → C.Task → C.Level → C.Law)
    (can : C.Level → C.Task → Prop) : Prop where
  costly : ∀ l ∈ C.feasible, ∀ t, ¬ CapableG C cap move can (C.assigned l t) t →
    ∃ l' ∈ C.feasible, SuperiorFL C cap (kG C) l' l

theorem Subsidiarity.Justified.subsidiaryCapable_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l)
    (hR : Subsidiarity.Reassign C move can) (hH : DevolutionG C cap move can) (hU : UnableG C cap move can) :
    SubsidiaryCapableG C cap move can l := by
  intro t
  have h1 : CapableG C cap move can (C.assigned l t) t := by
    by_contra hn
    obtain ⟨l', hl', hs⟩ := hU.costly l h.1 t hn
    exact h.2 l' hl' hs
  refine ⟨h1, fun j hj hjc => ?_⟩
  obtain ⟨φ, hφ, hev⟩ := hH.gain l h.1 t j _ hj hjc h1.2.1
  have hsup : SuperiorFL C cap (kG C) (move l t j) (move l t (C.assigned l t)) :=
    ⟨hjc.2.2 l h.1 _ hj h1.2.1, φ, hφ, hev⟩
  exact h.2 _ (hR.feasible l h.1 t j hjc.2.1)
    (superiorFL_of_superiorFL_of_prefersFL hsup (prefersG_of_le cap fun s b => (hR.self l t s b).ge))

theorem Derived.p4_subsidiarity_G2 {l : C.Law} (I : Institutions C) (h : JustifiedF C cap (kG C) l)
    (hR : Subsidiarity.Reassign C I.move I.can) (hH : DevolutionG C cap I.move I.can)
    (hU : UnableG C cap I.move I.can) : SubsidiaryCapableG C cap I.move I.can l :=
  Subsidiarity.Justified.subsidiaryCapable_G2 h hR hH hU

end Subsidiarity

section Trials

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem sameBad_of_kG {b : W.Being} {s s' : C.State} (h : kG C b s = kG C b s') (a : W.Being) :
    C.bad s a ↔ C.bad s' a := by
  have := congrFun h a
  simpa [kG] using this

variable {E : Type} {law : Finset E → C.Law} {l₀ : C.Law} {net : (ℝ → ℝ) → E → ℝ} {N : ℕ}

theorem DueProcess.gain_floor_G2 [DecidableEq E]
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) {r : Finset E}
    (hj : JustifiedF C cap (kG C) (law r)) {e : E} (he : e ∈ r) (hf : law (r.erase e) ∈ C.feasible)
    (hc : Carry C cap (law (r.erase e)) (law r))
    (hall : net id e < 0 → ∀ φ, Chooser φ → net φ e ≤ 0) : 0 ≤ net id e := by
  by_contra hneg
  rw [not_le] at hneg
  have hsplit : ∀ φ, ∑ x ∈ r, net φ x = ∑ x ∈ r.erase e, net φ x + net φ e := fun φ =>
    (Finset.sum_erase_add r _ he).symm
  refine hj.2 _ hf (superiorFL_of_carry hc ((DueProcess.gain_superior_iff hv _ _).2 ⟨fun φ hφ => ?_, id,
    chooser_id, ?_⟩))
  · rw [hsplit φ]
    linarith [hall hneg φ hφ]
  · rw [hsplit id]
    linarith

theorem DueProcess.gain_ceiling_G2 [DecidableEq E]
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) {r : Finset E}
    (hj : JustifiedF C cap (kG C) (law r)) {e : E} (hf : law (insert e r) ∈ C.feasible)
    (hc : Carry C cap (law (insert e r)) (law r))
    (hall : 0 < net id e → ∀ φ, Chooser φ → 0 ≤ net φ e) (hpos : 0 < net id e) : e ∈ r := by
  by_contra he
  have hsplit : ∀ φ, ∑ x ∈ insert e r, net φ x = ∑ x ∈ r, net φ x + net φ e := fun φ => by
    rw [Finset.sum_insert he, add_comm]
  refine hj.2 _ hf (superiorFL_of_carry hc ((DueProcess.gain_superior_iff hv _ _).2 ⟨fun φ hφ => ?_, id,
    chooser_id, ?_⟩))
  · rw [hsplit φ]
    linarith [hall hpos φ hφ]
  · rw [hsplit id]
    linarith

theorem DueProcess.Trial.carry [DecidableEq E] (T : DueProcess.Trial C E)
    (hev : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → T.ev s = T.ev s') (r r' : Finset E) :
    Carry C cap (T.law r') (T.law r) := fun b _ => by
  by_cases hA : b = T.accused
  · subst hA
    refine Or.inl fun s s' hk => ?_
    rw [T.welfare_accused, T.welfare_accused, hev s s' (sameBad_of_kG hk)]
  by_cases hV : b = T.victim
  · subst hV
    refine Or.inl fun s s' hk => ?_
    rw [T.welfare_victim, T.welfare_victim, hev s s' (sameBad_of_kG hk),
      propext (sameBad_of_kG hk T.accused)]
  exact Or.inr fun s => by rw [T.welfare_other r' s b hA hV, T.welfare_other r s b hA hV]

theorem DueProcess.Trial.floor_G2 [DecidableEq E] (T : DueProcess.Trial C E) (hS : T.Severe)
    (hev : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → T.ev s = T.ev s') {r : Finset E}
    (hj : JustifiedF C cap (kG C) (T.law r)) {e : E} (he : e ∈ r) : 0 ≤ T.net id e :=
  DueProcess.gain_floor_G2 T.value_eq_max hj he (T.law_feasible _) (DueProcess.Trial.carry T hev _ _) fun hneg φ hφ => by
    have h1 := T.severe_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hneg.le
    nlinarith [T.pen_pos]

theorem Evidence.CivilTrial.carry [DecidableEq E] (T : Evidence.CivilTrial C E)
    (hev : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → T.ev s = T.ev s')
    (hval : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → (T.valid s ↔ T.valid s')) (r r' : Finset E) :
    Carry C cap (T.law r') (T.law r) := fun b _ => by
  by_cases hA : b = T.claimant
  · subst hA
    refine Or.inl fun s s' hk => ?_
    rw [T.welfare_claimant, T.welfare_claimant, hev s s' (sameBad_of_kG hk),
      propext (hval s s' (sameBad_of_kG hk))]
  by_cases hV : b = T.defendant
  · subst hV
    refine Or.inl fun s s' hk => ?_
    rw [T.welfare_defendant, T.welfare_defendant, hev s s' (sameBad_of_kG hk),
      propext (hval s s' (sameBad_of_kG hk))]
  exact Or.inr fun s => by rw [T.welfare_other r' s b hA hV, T.welfare_other r s b hA hV]

theorem Evidence.CivilTrial.floor_G2 [DecidableEq E] (T : Evidence.CivilTrial C E) (hS : T.DefSevere)
    (hev : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → T.ev s = T.ev s')
    (hval : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → (T.valid s ↔ T.valid s')) {r : Finset E}
    (hj : JustifiedF C cap (kG C) (T.law r)) {e : E} (he : e ∈ r) : 0 ≤ T.net id e :=
  DueProcess.gain_floor_G2 T.value_eq_max hj he (T.law_feasible _) (Evidence.CivilTrial.carry T hev hval _ _) fun hneg φ hφ => by
    have h1 := T.defSevere_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossD_nonneg hφ) hneg.le
    nlinarith [T.lossD_pos]

theorem Evidence.CivilTrial.ceiling_G2 [DecidableEq E] (T : Evidence.CivilTrial C E) (hS : T.ClaimSevere)
    (hev : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → T.ev s = T.ev s')
    (hval : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → (T.valid s ↔ T.valid s')) {r : Finset E}
    (hj : JustifiedF C cap (kG C) (T.law r)) {e : E} (hpos : 0 < T.net id e) : e ∈ r :=
  DueProcess.gain_ceiling_G2 T.value_eq_max hj (T.law_feasible _) (Evidence.CivilTrial.carry T hev hval _ _) (fun hpos φ hφ => by
    have h1 := T.claimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossD_nonneg hφ) hpos.le
    nlinarith [T.lossD_pos]) hpos

end Trials

section SufferingTriage

open _root_.Lex.Suffering

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem cmean_add_const {w w' : C.State → W.Being → ℝ} {b : W.Being} {c : ℝ} (h : ∀ s, w' s b = w s b + c)
    (s : C.State) : cmean C (kG C) w' s b = cmean C (kG C) w s b + c := by
  have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => kG C b s' = kG C b s), C.prob s' :=
    Finset.sum_pos (fun x _ => C.prob_pos x) ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩⟩
  unfold cmean
  simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  field_simp

theorem cmean_le_cross {w w' : C.State → W.Being → ℝ} {b v : W.Being} (h : ∀ s, w s b ≤ w' s v) (s : C.State) :
    cmean C (kG C) w s b ≤ cmean C (kG C) w' s v := by
  unfold cmean
  change (∑ s' ∈ C.states.filter (fun s' => kG C v s' = kG C v s), C.prob s' * w s' b) /
      (∑ s' ∈ C.states.filter (fun s' => kG C v s' = kG C v s), C.prob s') ≤ _
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le)
    (Finset.sum_nonneg fun x _ => (C.prob_pos x).le)

theorem sum_two_point {φ : ℝ → ℝ} (hφ : Chooser φ) {σ σ' : ℝ} (h0 : 0 ≤ σ') (hσ : σ' ≤ σ)
    (x y : C.State → ℝ) (hxy : ∀ s, x s ≤ y s) :
    ∑ s ∈ C.states, C.prob s * φ (y s + σ') - ∑ s ∈ C.states, C.prob s * φ (y s) ≤
      ∑ s ∈ C.states, C.prob s * φ (x s + σ) - ∑ s ∈ C.states, C.prob s * φ (x s) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun s _ => by
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (two_point hφ (hxy s) h0 hσ) (C.prob_pos s).le

theorem posF_transfer {φ : ℝ → ℝ} (hφ : Chooser φ) {l l' : C.Law} {b v : W.Being} {σ σ' : ℝ}
    (hcap : cap b ↔ cap v) (hWb : ∀ s, C.welfare l' s b = C.welfare l s b + σ)
    (hWv : ∀ s, C.welfare l s v = C.welfare l' s v + σ') (hbv : ∀ s, C.welfare l s b ≤ C.welfare l' s v)
    (h0 : 0 ≤ σ') (hσ : σ' ≤ σ) :
    posF C cap (kG C) φ (C.welfare l) v - posF C cap (kG C) φ (C.welfare l') v ≤
      posF C cap (kG C) φ (C.welfare l') b - posF C cap (kG C) φ (C.welfare l) b := by
  by_cases hb : cap b
  · have hv := hcap.1 hb
    simp only [posF, hb, hv, ite_true]
    have e1 : ∀ s, cmean C (kG C) (C.welfare l') s b = cmean C (kG C) (C.welfare l) s b + σ :=
      cmean_add_const hWb
    have e2 : ∀ s, cmean C (kG C) (C.welfare l) s v = cmean C (kG C) (C.welfare l') s v + σ' :=
      cmean_add_const hWv
    simp only [e1, e2]
    exact sum_two_point hφ h0 hσ _ _ fun s => cmean_le_cross hbv s
  · have hv : ¬ cap v := fun h => hb (hcap.2 h)
    simp only [posF, hb, hv, ite_false, hWb, hWv]
    exact sum_two_point hφ h0 hσ _ _ hbv

theorem superiorFL_of_transfer {l l' : C.Law} {b v : W.Being} {σ σ' : ℝ} (hvb : v ≠ b) (hcap : cap b ↔ cap v)
    (hch : C.chance b = C.chance v) (hWo : ∀ s c, c ≠ b → c ≠ v → C.welfare l' s c = C.welfare l s c)
    (hWb : ∀ s, C.welfare l' s b = C.welfare l s b + σ) (hWv : ∀ s, C.welfare l s v = C.welfare l' s v + σ')
    (hbv : ∀ s, C.welfare l s b ≤ C.welfare l' s v) (h0 : 0 ≤ σ') (hlt : σ' < σ) (s₀ : C.State) :
    SuperiorFL C cap (kG C) l' l := by
  have hev : ∀ᶠ T in Filter.atTop, b ∈ W.upto T ∧ v ∈ W.upto T :=
    Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen v), fun T hT =>
      ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
  have key : ∀ φ T, b ∈ W.upto T → v ∈ W.upto T →
      valueF C cap (kG C) T φ (C.welfare l') - valueF C cap (kG C) T φ (C.welfare l) =
        C.chance b * ((posF C cap (kG C) φ (C.welfare l') b - posF C cap (kG C) φ (C.welfare l) b) -
          (posF C cap (kG C) φ (C.welfare l) v - posF C cap (kG C) φ (C.welfare l') v)) := by
    intro φ T hb hv
    unfold valueF
    rw [Suffering.sum_two hb hv (Ne.symm hvb) _ _ fun c hcb hcv => by
      rw [posF_col (C := C) (cap := cap) (φ := φ) (fun s => hWo s c hcb hcv)]]
    rw [← hch]
    ring
  refine ⟨hev.mono fun T hT φ hφ => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
  · have e := key φ T hT.1 hT.2
    have hk := posF_transfer hφ hcap hWb hWv hbv h0 hlt.le
    have := mul_nonneg (C.chance_pos b).le (sub_nonneg.2 hk)
    linarith
  · have e := key id T hT.1 hT.2
    rw [posF_id, posF_id, posF_id, posF_id] at e
    have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
    have eb : ∑ s ∈ C.states, C.prob s * C.welfare l' s b - ∑ s ∈ C.states, C.prob s * C.welfare l s b =
        (∑ s ∈ C.states, C.prob s) * σ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [hWb]; ring
    have ev : ∑ s ∈ C.states, C.prob s * C.welfare l s v - ∑ s ∈ C.states, C.prob s * C.welfare l' s v =
        (∑ s ∈ C.states, C.prob s) * σ' := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [hWv]; ring
    rw [eb, ev] at e
    have := mul_pos (C.chance_pos b) (mul_pos hP (sub_pos.2 hlt))
    nlinarith

theorem sentient_of_pos {l : C.Law} {s : C.State} {b : W.Being} (h : 0 < C.suffering l s b) : W.sentient b := by
  by_contra hn
  rw [C.suffering_sentient l s b hn] at h
  exact lt_irrefl _ h

theorem Suffering.protects_of_triage_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hp : Triage C)
    (hcap : ∀ b v, W.sentient b → W.sentient v → (cap b ↔ cap v)) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  have hl := h.1
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless l hl s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim l hl s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := fun s' c =>
    (hp.goods_fixed l hl l' hl' s' c).symm
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless l' hl' s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim l' hl' s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hσ'lt : C.suffering l' s v < C.suffering l s b := hall v (by rw [hlz s v hvb]; exact hvpos)
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l hl l' hl' s' b s' v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hch : C.chance b = C.chance v := hp.victims_equal l hl l' hl' s b v hσpos hvpos
    exact h.2 l' hl' (superiorFL_of_transfer hvb (hcap _ _ (sentient_of_pos hσpos) (sentient_of_pos hvpos))
      hch hWo hWb hWv
      (fun s' => (hbv s').le) (C.suffering_nonneg l' s v) hσ'lt s)
  · push Not at hv
    refine h.2 l' hl' (superiorG_of_paretoBetter cap ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless l' hl' s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless l' hl' s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

theorem Suffering.protects_of_triageAt_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hp : TriageAt C l)
    (hcap : ∀ b v, W.sentient b → W.sentient v → (cap b ↔ cap v)) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  have hsp : Spares C l' l := ⟨hl', s, b, hlt⟩
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := hp.goods_fixed l' hsp
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless_sparing l' hsp s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim_sparing l' hsp s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hσ'lt : C.suffering l' s v < C.suffering l s b := hall v (by rw [hlz s v hvb]; exact hvpos)
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l' hsp s' b v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hch : C.chance b = C.chance v := hp.victims_equal l' hsp s b v hσpos hvpos
    exact h.2 l' hl' (superiorFL_of_transfer hvb (hcap _ _ (sentient_of_pos hσpos) (sentient_of_pos hvpos))
      hch hWo hWb hWv
      (fun s' => (hbv s').le) (C.suffering_nonneg l' s v) hσ'lt s)
  · push Not at hv
    refine h.2 l' hl' (superiorG_of_paretoBetter cap ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless_sparing l' hsp s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless_sparing l' hsp s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

theorem Suffering.protectsExAnte_of_triage_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hp : Triage C)
    (hcap : ∀ b v, W.sentient b → W.sentient v → (cap b ↔ cap v)) : Contract.ProtectsExAnte C l :=
  (protects_iff_exAnte hp.stateless h.1).1 (Suffering.protects_of_triage_G2 h hp hcap)

theorem Suffering.protectsExAnte_of_triageAt_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hp : TriageAt C l)
    (hcap : ∀ b v, W.sentient b → W.sentient v → (cap b ↔ cap v)) : Contract.ProtectsExAnte C l :=
  (protects_iff_exAnteAt hp.stateless hp.stateless_sparing).1 (Suffering.protects_of_triageAt_G2 h hp hcap)

theorem Derived.p5_triage_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hp : Triage C)
    (hcap : ∀ b v, W.sentient b → W.sentient v → (cap b ↔ cap v)) : Contract.ProtectsExAnte C l :=
  Suffering.protectsExAnte_of_triage_G2 h hp hcap

theorem Derived.p5_triageAt_G2 {l : C.Law} (h : JustifiedF C cap (kG C) l) (hp : TriageAt C l)
    (hcap : ∀ b v, W.sentient b → W.sentient v → (cap b ↔ cap v)) : Contract.ProtectsExAnte C l :=
  Suffering.protectsExAnte_of_triageAt_G2 h hp hcap

end SufferingTriage

section Privacy

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem Speech.privacy_boundary_G2 {l l' : C.Law} {a d : W.Being} {D : Set W.Being}
    (h : JustifiedF C cap (kG C) l) (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d)
    (hD : ∀ c, c ≠ d → c ∉ D → BeingDom C (C.welfare l') (C.welfare l) c) :
    ∃ c ∈ D, c ≠ d ∧ ¬ BeingDom C (C.welfare l') (C.welfare l) c := by
  by_contra hn
  push Not at hn
  have hall : ∀ c, BeingDom C (C.welfare l') (C.welfare l) c := fun c => by
    by_cases hcd : c = d
    · subst hcd; exact beingDom_of_le he.subject_never_worse
    · by_cases hcD : c ∈ D
      · exact hn c hcD hcd
      · exact hD c hcd hcD
  refine h.2 l' hf (superiorFL_of_beingDom hall ?_)
  refine Filter.eventually_atTop.2 ⟨W.gen d, fun T hT => ?_⟩
  rw [Contract.value_by_being, Contract.value_by_being]
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hall c id chooser_id).1 (C.chance_pos c).le)
    ⟨d, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos d)⟩
  have := Speech.exposure_costs he
  simpa [Contract.expWelfare] using this

end Privacy

end APGRowsIIHyp
end Lex
