import Lex.DoubleDistortion
import Lex.SettledFamilies
import Lex.TraitThreshold
import Lex.Property
import Lex.FoundationsThree
import Lex.CivilExactConditions
import Lex.CivilGapsII
import Lex.Resources
import Lex.CostBenefit
import Lex.Cyberspace
import Lex.PropertyII

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V1

open DoubleDistortion

variable {W : World} {C : Contract W} {Θ : Type*} [Fintype Θ] {G : Finset W.Being} {ty : W.Being → Θ}
  {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {E : ℝ} {Rules : Set (ℝ → ℝ)}

def V1_1 (P : TaxRule C G ty v Y w E Rules) : Prop :=
  ∀ l, C.Justified l → SelfSelects v Y (P.regime l) → Budget w E (P.regime l) →
    ∀ bₑ ∈ Rules, ¬ burden w bₑ (P.regime l).y < burden w (P.regime l).b (P.regime l).y

theorem V1_1_iff [Nonempty C.State] (P : TaxRule C G ty v Y w E Rules) (hG : G.Nonempty) : V1_1 P ↔ True :=
  iff_true_intro fun _ h hS hB _ hb => not_lt.2 (Justified.efficient_rule P hG h hS hB hb)

def V1_2 (P : TaxRule C G ty v Y w E Rules) : Prop :=
  ∀ l, SelfSelects v Y (P.regime l) → Budget w E (P.regime l) →
    ∀ bₑ ∈ Rules, burden w bₑ (P.regime l).y < burden w (P.regime l).b (P.regime l).y → ¬ C.Justified l

theorem V1_2_iff [Nonempty C.State] (P : TaxRule C G ty v Y w E Rules) (hG : G.Nonempty) : V1_2 P ↔ True :=
  iff_true_intro fun _ hS hB _ hb hΔ => not_justified_of_costlier_rule P hG hS hB hb hΔ

theorem V1_2_eq_V1_1 (P : TaxRule C G ty v Y w E Rules) : V1_2 P ↔ V1_1 P :=
  ⟨fun h l hj hS hB bₑ hb hlt => h l hS hB bₑ hb hlt hj, fun h l hS hB bₑ hb hlt hj => h l hj hS hB bₑ hb hlt⟩

def V1_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being), G.Nonempty → ∀ c : ℝ, (∀ b ∈ G, C.chance b = c) → ∀ lS lW : C.Law,
    (∀ s, ∀ b ∈ G, C.welfare lS s b = (∑ b' ∈ G, C.welfare lW s b') / G.card) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lW s b) → C.Prefers lS lW

theorem V1_3_iff (C : Contract W) : V1_3 C ↔ True :=
  iff_true_intro fun G hG _ hc _ _ hmean hout => SettledFamilies.equalize_prefers G hG hc hmean hout

end V1

section V2

open TraitThreshold

def V2_1 : Prop :=
  ∀ P : Population, P.T.p ≤ 1 / 2 → P.T.H ≤ P.T.c → ∀ φ : ℝ → ℝ, Chooser φ → P.targeting φ ≤ P.blindNone φ

theorem V2_1_iff : V2_1 ↔ True :=
  iff_true_intro fun P hp hHc => P.profiling_rule_G3 hp hHc

end V2

section V3

variable {W : World} {C : Contract W}

open Property

def V3_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ)
    (κ : C.State → W.Being → ℝ), Commons C G lo lq A c Xs d e κ → lq ∈ C.feasible → ¬ C.Justified lo

theorem V3_1_iff (C : Contract W) : V3_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hC hq => openAccess_not_justified hC hq

def V3_2 (A : ℝ → ℝ) (c Xs : ℝ) : Prop := 0 ≤ Xs ∧ ∀ X, 0 ≤ X → X * (A X - c) ≤ Xs * (A Xs - c)

theorem V3_2_iff (A : ℝ → ℝ) (c Xs : ℝ) : V3_2 A c Xs ↔ IsEfficient A c Xs := Iff.rfl

def V3_2q : Prop :=
  ∀ (A : ℝ → ℝ) (c Xs qi Y y : ℝ), AntitoneOn A (Ici 0) → MonotoneOn (surplus A c) (Icc 0 Xs) → 0 ≤ Y →
    qi + Y = Xs → 0 ≤ y → y ≤ qi → y * (A (y + Y) - c) ≤ qi * (A (qi + Y) - c)

theorem V3_2q_iff : V3_2q ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hA hS hY hsum hy0 hyq => quota_best hA hS hY hsum hy0 hyq

def V3_3 (k : ℕ) (x q : ℝ) : Prop := q = x / k

theorem V3_3_iff {k : ℕ} (hk : 0 < k) (x q : ℝ) : V3_3 k x q ↔ (k : ℝ) * q = x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw := FoundationsThree.founding_lineage_weight (1 / x) hk
  unfold V3_3
  constructor
  · rintro rfl; field_simp
  · intro h; rw [← h]; field_simp

def V3_4 : Prop :=
  ∀ (A : ℝ → ℝ) (c Xs E ei : ℝ), 0 < E → 0 ≤ ei → surplus A c E ≤ surplus A c Xs →
    ei * (A E - c) ≤ ei * Xs / E * (A Xs - c)

theorem V3_4_iff : V3_4 ↔ True :=
  iff_true_intro fun _ _ _ _ _ hE hei hS => proportional_quota_ge hE hei hS

def V3_5 : Prop :=
  ∀ {ι : Type} (A : ℝ → ℝ) (c : ℝ) (e : ι → ℝ) (i : ι), IsNash {i} A c e →
    ∀ X, 0 ≤ X → surplus A c X ≤ surplus A c (e i)

theorem V3_5_iff : V3_5 ↔ True :=
  iff_true_intro fun _ _ _ _ hN => one_user_efficient hN

end V3

section V4

open Property

def V4_1 (g h : ℝ) : Prop := h < g

theorem V4_1_iff {g h τ : ℝ} (hτ : 0 < τ) (hne : g ≠ h) : V4_1 g h ↔ toNeighbour g h τ < toDoer g h τ := by
  obtain ⟨h1, h2⟩ := right_to_higher_value (g := g) (h := h) hτ
  constructor
  · exact h1
  · intro hlt
    rcases lt_or_gt_of_ne hne with hgh | hgh
    · exact absurd (h2 hgh) (not_lt.2 hlt.le)
    · exact hgh

def costOnDoer (h a b τ : ℝ) : ℝ := min (min h a) (min h (min a b) + τ)

def costOnNeighbour (h a b τ : ℝ) : ℝ := min (min h b) (min h (min a b) + τ)

def V4_2 (a b : ℝ) : Prop := a < b

theorem V4_2_iff {h a b τ : ℝ} (hτ : 0 < τ) (hab : a ≠ b) (hh : min a b < h) :
    V4_2 a b ↔ costOnDoer h a b τ < costOnNeighbour h a b τ := by
  unfold V4_2 costOnDoer costOnNeighbour
  constructor
  · intro hlt
    obtain ⟨e, hl⟩ := cheaper_avoider (h := h) hτ hlt (by rwa [min_eq_left hlt.le] at hh)
    rw [e]; exact hl
  · intro hlt
    by_contra hn
    have hba : b < a := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hab)
    obtain ⟨e, hl⟩ := cheaper_avoider (h := h) (a := b) (b := a) hτ hba (by rwa [min_eq_right hba.le] at hh)
    rw [min_comm b a] at e hl
    linarith

def V4_3 (g h : ℝ) : Prop := toDoer g h 0 = toNeighbour g h 0

theorem V4_3_iff (g h : ℝ) : V4_3 g h ↔ True := by
  refine iff_true_intro ?_
  unfold V4_3 toDoer toNeighbour
  rw [reached_zero (le_max_left (g - h) 0), reached_zero (le_max_right (g - h) 0)]

def V4_4 : Prop := ∀ S d τ : ℝ, S - d ≤ τ → reached S d τ = d

theorem V4_4_iff : V4_4 ↔ True := iff_true_intro fun _ _ _ h => reached_absent h

open CivilExactConditions

def V4_5 (vA D t : ℝ) : Prop := 0 < t ∧ vA ≤ D ∧ D - vA ≤ t

theorem V4_5_iff {vA D t : ℝ} (ht : 0 < t) :
    V4_5 vA D t ↔ ∀ vB, lossAward vA vB D ≤ lossProp vA vB t := by
  rw [liability_le_all_iff ht.le]
  unfold V4_5
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨ht, h1, by linarith⟩

def V4_5i (vA D t : ℝ) : Prop := t < D - vA

theorem V4_5i_iff {vA D t : ℝ} (ht : 0 ≤ t) (hD : vA ≤ D) :
    V4_5i vA D t ↔ ∃ vB, lossProp vA vB t < lossAward vA vB D := by
  unfold V4_5i
  constructor
  · intro h
    refine ⟨vA + t + (D - vA - t) / 2, ?_⟩
    have hε : 0 ≤ D - vA := by linarith
    have e := lossAward_over (vA := vA) (vB := vA + t + (D - vA - t) / 2) hε
    rw [show vA + (D - vA) = D by ring] at e
    rw [e]
    have := CivilGapsII.property_lt_of_err_gt (vA := vA) (vB := vA + t + (D - vA - t) / 2) (t := t) (ε := D - vA)
      ht (by linarith) (by linarith)
    unfold CivilGapsII.lossProperty CivilGapsII.lossLiability at this
    rw [show vA + (D - vA) = D by ring] at this
    unfold lossProp
    exact this
  · rintro ⟨vB, hvB⟩
    by_contra hn
    have hle := (liability_le_all_iff ht).2 ⟨hD, by linarith [not_lt.1 hn]⟩ vB
    linarith

end V4

section V5

variable {W : World} {C : Contract W}

open Property

def V5_1 (C : Contract W) : Prop :=
  ∀ (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ) (lvl : C.Action → ℝ),
    PresentOwnership C lp lt owner later u p R lvl → lt ∈ C.feasible → ¬ C.Justified lp

theorem V5_1_iff (C : Contract W) : V5_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hP ht => presentOwnership_not_justified hP ht

def V5_3 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → ¬ Contract.CheckedC C I.holder I.toControl lU →
    C.Cascade I t = {lC}

theorem V5_3_iff (C : Contract W) : V5_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h2 hC hU => SettledFamilies.checks_settles h2 hC hU

end V5

section V6

variable {W : World} {C : Contract W}

def V6_1 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lp lt : C.Law) (w0 x R : ℝ), 0 < R →
    (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card) →
    (∀ s b, b ∈ L → C.welfare lp s b = x) → (∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card) →
    (∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) → C.Superior lt lp

theorem V6_1_iff (C : Contract W) [DecidableEq W.Being] [Nonempty C.State] : V6_1 C ↔ True :=
  iff_true_intro fun _ _ hd hP hL _ _ _ _ _ hR hch hp hl ht hout =>
    Contract.superior_of_trust hd hP hL hR hch hp hl ht hout

open Resources

def V6_2 : Prop :=
  ∀ {ι : Type} (s : Finset ι) (a x xs : ι → ℝ) (μ : ℝ), (∀ i ∈ s, a i - xs i = μ) →
    ∑ i ∈ s, x i = ∑ i ∈ s, xs i → (∃ i ∈ s, x i ≠ xs i) → ∑ i ∈ s, wv (a i) (x i) < ∑ i ∈ s, wv (a i) (xs i)

theorem V6_2_iff : V6_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ hμ hsum hne => water_market_strict hμ hsum hne

def V6_3 : Prop :=
  ∀ {ι : Type} (s : Finset ι) (a x : ι → ℝ) (p : ℝ), ∑ i ∈ s, x i = ∑ i ∈ s, (a i - p) →
    ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) (a i - p)

theorem V6_3_iff : V6_3 ↔ True :=
  iff_true_intro fun _ _ _ _ hsum => market_allocation_efficient hsum

end V6

section V7

open Resources

def V7_1 (h t : ℝ) : Prop := t = h

theorem V7_1_iff (h t : ℝ) :
    V7_1 h t ↔ ∀ vb vs t', transferOutcome vb vs h t' ≤ transferOutcome vb vs h t := by
  unfold V7_1
  constructor
  · intro e vb vs t'; rw [e]; exact harm_charge_best vb vs h t'
  · intro hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·
      have := hb ((t + h) / 2) 0 h
      unfold transferOutcome at this
      rw [if_neg (by linarith), if_pos (by linarith)] at this
      linarith
    ·
      have := hb ((t + h) / 2) 0 h
      unfold transferOutcome at this
      rw [if_pos (by linarith), if_neg (by linarith)] at this
      linarith

def V7_2 : Prop := ∀ vb vs h : ℝ, noInjuryOutcome vb vs h ≤ transferOutcome vb vs h h

theorem V7_2_iff : V7_2 ↔ True := iff_true_intro noInjury_le

end V7

section V8

variable {W : World} {C : Contract W}

def V8_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being)
    (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Space.Race C G lr base V c win t e → ∀ la ∈ C.feasible,
    (∀ s b, b ∈ G → base b < C.welfare la s b) → (∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) →
    ¬ C.Justified lr

theorem V8_1_iff (C : Contract W) [Nonempty C.State] : V8_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hR _ hla hgain hout =>
    Resources.appropriation_race_not_justified hR hla hgain hout

end V8

section V9

open CostBenefit

def V9 (n : ℕ) (h t : ℝ) : Prop := t = ((n : ℝ) - 1) * h

theorem V9_iff (n : ℕ) (a h t : ℝ) :
    V9 n h t ↔ ∀ t', commonsW n a h (a - t') ≤ commonsW n a h (a - t) := by
  unfold V9
  constructor
  · rintro rfl t'
    have := commons_gain n a h t'
    nlinarith [sq_nonneg (t' - ((n : ℝ) - 1) * h)]
  · intro hb
    have h1 := hb (((n : ℝ) - 1) * h)
    have h2 := commons_gain n a h t
    have : (t - ((n : ℝ) - 1) * h) ^ 2 = 0 := by nlinarith [sq_nonneg (t - ((n : ℝ) - 1) * h)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

end V9

section V10

open CostBenefit Resources

def V10_1 (m p : ℝ) : Prop := m ≤ p

def V10_1_fix (m p : ℝ) : Prop := p = m

theorem V10_1_fix_iff (a m p : ℝ) :
    V10_1_fix m p ↔ ∀ p', userW a m (a - p') ≤ userW a m (a - p) := by
  unfold V10_1_fix
  constructor
  · intro e p'
    rw [e]
    have := CostBenefit.misprice_loss a m p'
    nlinarith [sq_nonneg (p' - m)]
  · intro hb
    by_contra hne
    have h1 := hb m
    have h2 := CostBenefit.misprice_loss a m p
    have h3 := CostBenefit.misprice_loss_pos hne
    linarith

theorem V10_1_gap (a m p : ℝ) :
    (V10_1 m p ↔ ∀ p', userW a m (a - p') ≤ userW a m (a - p)) ↔ p ≤ m := by
  rw [← V10_1_fix_iff a m p, V10_1, V10_1_fix]
  constructor
  · intro h
    by_contra hp
    push Not at hp
    have := h.1 hp.le
    linarith
  · intro hpm
    constructor
    · intro hmp; linarith
    · intro e; rw [e]

def V10_2 (a p q0 : ℝ) : Prop := q0 ≤ a - p

theorem V10_2_iff {a p : ℝ} (hp : 0 < p) (q0 : ℝ) :
    V10_2 a p q0 ↔ ∀ x, blockW a p q0 x ≤ blockW a p q0 (a - p) := by
  unfold V10_2
  constructor
  · intro hq x; exact freeBlock_best hp.le hq x
  · intro hb
    by_contra hq
    push Not at hq
    set δ := min (q0 - (a - p)) p with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) hp
    have hδ1 : δ ≤ q0 - (a - p) := min_le_left _ _
    have hδ2 : δ ≤ p := min_le_right _ _
    have h := hb (a - p + δ)
    unfold blockW at h
    rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h
    nlinarith

end V10

section V11

def V11_1 (κbar mv x A : ℝ) : Prop := κbar * mv + x ≤ A

theorem V11_1_iff (κbar mv x A : ℝ) : V11_1 κbar mv x A ↔ ∀ v, v ≤ κbar * mv + x → v ≤ A := by
  unfold V11_1
  constructor
  · intro h v hv; exact hv.trans h
  · intro h; exact h _ le_rfl

def V11_1o (mv x A : ℝ) : Prop := mv + x ≤ A

theorem V11_1o_iff (mv x A : ℝ) : V11_1o mv x A ↔ ∀ v, v ≤ 1 * mv + x → v ≤ A := by
  rw [← V11_1_iff]; unfold V11_1o V11_1; rw [one_mul]

def V11_2 (k v : ℝ) : Prop := k = v

theorem V11_2_iff (k v : ℝ) : V11_2 k v ↔ ∀ V : ℝ, k < V ↔ v < V :=
  Property.compensation_efficient_iff.symm

variable {W : World} {C : Contract W}

def V11_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (K : Control C) (l : C.Law), C.Justified l → Checks.CheckPremiseC C holder K →
    C.CheckedC holder K l

theorem V11_3_iff (C : Contract W) : V11_3 C ↔ True :=
  iff_true_intro fun _ _ _ h P => Checks.justified_checkedC h P

end V11

section V12

variable {W : World} {C : Contract W}

def V12_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ {ι : Type} (G : Finset W.Being) (lx lo : C.Law) (U : Finset ι) (θ : ι → ℝ) (p : ℝ) (κ : C.State → ℝ),
    Contract.SharesGain C G lx lo → (∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b) →
    (∀ s, Contract.total C G lx s = κ s + Property.excluded θ U p) →
    (∀ s, Contract.total C G lo s = κ s + ∑ i ∈ U, θ i) → (∀ i ∈ U, 0 ≤ θ i) → (∃ i ∈ U, 0 < θ i ∧ θ i < p) →
    ¬ C.Justified lx

theorem V12_1_iff (C : Contract W) [Nonempty C.State] : V12_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hout hx ho hθ hloss =>
    Property.exclusion_not_justified_of_sharesGain hS hout hx ho hθ hloss

end V12

section V13

variable {W : World} {C : Contract W}

def V13_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ)
    (κ : C.State → W.Being → ℝ), Property.Commons C G lo lq A c Xs d e κ → lq ∈ C.feasible → ¬ C.Justified lo

theorem V13_1_iff (C : Contract W) : V13_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hC hq => Cyberspace.rival_open_access_rejected hC hq

def V13_2 : Prop :=
  ∀ w : IP.Work, 0 < w.prof → 0 < w.dwl → w.cost - w.own < w.prof →
    0 < w.val + w.own - w.cost - w.dwl * w.least → w.surplus 1 < w.surplus w.least

theorem V13_2_iff : V13_2 ↔ True :=
  iff_true_intro fun _ hπ hd hlt hv => Cyberspace.weights_finite_term hπ hd hlt hv

def V13_3 (C : Contract W) : Prop :=
  ∀ {K : Type} [DecidableEq K] (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law)
    (s : C.State) (κ : ℝ), (∀ c, Contract.ctrlPower C ctrl H l s .computational c ≤ κ) →
    ∀ h ∈ H, C.power l s .computational h ≤ κ

theorem V13_3_iff (C : Contract W) : V13_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hcap => Cyberspace.compute_cap_binds hcap

end V13

section V14

open Cyberspace

def V14_1 (m n : ℝ) : Prop := m ≤ n

theorem V14_1_iff {D μ m : ℝ} (hμD : μ < D) (n : ℝ) : V14_1 m n ↔ endLoss D μ m n = μ :=
  (least_notice hμD n).symm

def V14_1h : Prop := ∀ D μ m N n : ℝ, N < m → n ≤ N → endLoss D μ m n = D

theorem V14_1h_iff : V14_1h ↔ True :=
  iff_true_intro fun _ _ _ _ _ hm hn => notice_needs_portability hm hn

variable {W : World} {C : Contract W}

def V14_1c (C : Contract W) : Prop :=
  ∀ (lA lN : C.Law) (host b : W.Being), Contract.Tenancy C lA lN host b → lN ∈ C.feasible → ¬ C.Justified lA

theorem V14_1c_iff (C : Contract W) : V14_1c C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => h.not_justified hf

def V14_3 (C : Contract W) : Prop :=
  ∀ (lP lB : C.Law) (k b : W.Being) (dmg : C.State → Prop), PersonalRights.RunsOn C lP lB k b dmg →
    lB ∈ C.feasible → ¬ C.Justified lP

theorem V14_3_iff (C : Contract W) : V14_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hB => host_damage_rejected h hB

def V14_4 (C : Contract W) : Prop :=
  ∀ (lA lS : C.Law) (ll tn : W.Being), PropertyII.TenureGain C lA lS ll tn → Contract.Tenancy C lA lS ll tn

theorem V14_4_iff (C : Contract W) : V14_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h => h.toTenancy

end V14

end Civil
end Clauses
end Lex
