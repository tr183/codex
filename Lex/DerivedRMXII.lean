import Lex.Tax
import Lex.BequestFinite
import Lex.MarketGapsII
import Lex.TaxAdmin
import Lex.Administration
import Lex.Finance
import Lex.AIGovernance

namespace Lex
namespace DerivedRMXII

open Finset Filter

section Maximin

open Tax Tax.Models

theorem astar_of_min {wL wH : ℝ} (hL : 0 < wL) (hH : 0 < wH) {A : Alloc} (hA : Admissible vLq vHq 1 1 0 A)
    (h : wL * min (UL vLq Astar) (2 / 3) + wH * min (UH vHq Astar) (2 / 3) ≤
      wL * min (UL vLq A) (2 / 3) + wH * min (UH vHq A) (2 / 3)) : A = Astar := by
  have hUL : UL vLq Astar = 2 / 3 := by norm_num [UL, Astar, vLq]
  have hUH : UH vHq Astar = 7 / 9 := by norm_num [UH, Astar, vHq]
  rw [hUL, hUH, min_self, min_eq_right (by norm_num : (2 : ℝ) / 3 ≤ 7 / 9)] at h
  have h1 := min_le_right (UL vLq A) (2 / 3)
  have h2 := min_le_right (UH vHq A) (2 / 3)
  have h3 : wH * min (UH vHq A) (2 / 3) ≤ wH * (2 / 3) := mul_le_mul_of_nonneg_left h2 hH.le
  have h4 : wL * (2 / 3) ≤ wL * min (UL vLq A) (2 / 3) := by linarith
  have h5 : 2 / 3 ≤ min (UL vLq A) (2 / 3) := le_of_mul_le_mul_left h4 hL
  exact (maximin_bound hA).2 (le_antisymm (maximin_bound hA).1 (le_min_iff.1 h5).1)

theorem astar_justified_any_weights {W : World} {C : Contract W} (law : Alloc → C.Law)
    (hfeas : ∀ l ∈ C.feasible, ∃ A, Admissible vLq vHq 1 1 0 A ∧ l = law A) (hAf : law Astar ∈ C.feasible)
    {wL wH : ℝ} (hL : 0 < wL) (hH : 0 < wH)
    (hval : ∀ᶠ T in atTop, ∃ K : ℝ, 0 < K ∧ ∃ R : (ℝ → ℝ) → ℝ, ∀ φ A,
      C.value T φ (law A) = K * (wL * φ (UL vLq A) + wH * φ (UH vHq A)) + R φ) :
    C.Justified (law Astar) := by
  refine ⟨hAf, fun l hl hsup => ?_⟩
  obtain ⟨A, hA, rfl⟩ := hfeas l hl
  obtain ⟨hpref, φ, -, hlt⟩ := hsup
  obtain ⟨T, hT, K, hK, R, hR⟩ := ((hpref.apply _ (chooser_min (2 / 3))).and hval).exists
  rw [hR, hR] at hT
  have hle : wL * min (UL vLq Astar) (2 / 3) + wH * min (UH vHq Astar) (2 / 3) ≤
      wL * min (UL vLq A) (2 / 3) + wH * min (UH vHq A) (2 / 3) := by
    have : K * (wL * min (UL vLq Astar) (2 / 3) + wH * min (UH vHq Astar) (2 / 3)) ≤
        K * (wL * min (UL vLq A) (2 / 3) + wH * min (UH vHq A) (2 / 3)) := by linarith
    exact le_of_mul_le_mul_left this hK
  obtain rfl := astar_of_min hL hH hA hle
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

theorem mirC_value_form : ∀ᶠ T in atTop, ∃ K : ℝ, 0 < K ∧ ∃ R : (ℝ → ℝ) → ℝ, ∀ φ (A : Alloc),
    mirC.value T φ A = K * (1 * φ (UL vLq A) + 1 * φ (UH vHq A)) + R φ :=
  eventually_atTop.2 ⟨1, fun T hT => ⟨2, two_pos, fun φ => 2 * φ 0, fun φ A => by rw [mir_value hT]; ring⟩⟩

end Maximin

section Levy

open Tax

def levy (L : ℝ) (A : Alloc) : Alloc := ⟨A.cL - L, A.yL, A.cH - L, A.yH⟩

theorem levy_absorbed (vL vH : ℝ → ℝ) (wL wH E L : ℝ) (A : Alloc) :
    (IC vL vH (levy L A) ↔ IC vL vH A) ∧
      (Budget wL wH E (levy L A) ↔ Budget wL wH (E - (wL + wH) * L) A) ∧
      UL vL (levy L A) = UL vL A - L ∧ UH vH (levy L A) = UH vH A - L := by
  simp only [levy, IC, UL, UH, Budget]
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, by ring, by ring⟩

theorem levy_admissible_iff (vL vH : ℝ → ℝ) (wL wH E L : ℝ) (A : Alloc) :
    Admissible vL vH wL wH E (levy L A) ↔ Admissible vL vH wL wH (E - (wL + wH) * L) A := by
  obtain ⟨h1, h2, -, -⟩ := levy_absorbed vL vH wL wH E L A
  simp only [Admissible]
  rw [h1, h2]
  simp [levy]

theorem levy_adds_nothing (vL vH : ℝ → ℝ) (wL wH E : ℝ) :
    {B : Alloc | ∃ L A, B = levy L A ∧ Admissible vL vH wL wH E B} = {B | Admissible vL vH wL wH E B} := by
  ext B
  constructor
  · rintro ⟨L, A, -, hB⟩
    exact hB
  · intro hB
    refine ⟨0, B, ?_, hB⟩
    obtain ⟨cL, yL, cH, yH⟩ := B
    simp [levy]

end Levy

section OfficeData

variable {W : World} {C : Contract W}

theorem reform_exposure {lS lD : C.Law} (R : Courts.Reform C lS lD) {a d : W.Being} (hd : d ∈ R.payers)
    (ha : W.actor a) (hbad : ∀ s, C.bad s a → 0 < R.cost s d) : Speech.Exposure C lD lS a d where
  holder_actor := ha
  subject_never_worse s := by rw [R.payer_l' s d hd]; linarith [R.cost_nonneg s d]
  bad_holder_harms s hs := by rw [R.payer_l' s d hd]; linarith [hbad s hs]

open Classical in

noncomputable def exposureReform {lS lD : C.Law} {d : W.Being} (hle : ∀ s, C.welfare lD s d ≤ C.welfare lS s d)
    (hother : ∀ s b, b ≠ d → C.welfare lD s b = C.welfare lS s b) : Courts.Reform C lS lD where
  parties := ∅
  payers := {d}
  disjoint := Finset.disjoint_empty_left _
  t := 0
  w _ := 0
  L _ := 0
  w_le := by simp
  L_nonneg := by simp
  wrong _ _ := False
  wrong' _ _ := False
  party_l := by simp
  party_l' := by simp
  cost s b := if b = d then C.welfare lS s d - C.welfare lD s d else 0
  cost_nonneg s b := by
    by_cases h : b = d
    · simp only [h, ↓reduceIte]; linarith [hle s]
    · simp [h]
  payer_l' s j hj := by
    rw [Finset.mem_singleton] at hj
    subst hj
    simp
  other s b _ hb := by
    rw [Finset.mem_singleton] at hb
    exact hother s b hb

theorem disclosure_not_superior {lS lD : C.Law} {a d : W.Being} (he : Speech.Exposure C lD lS a d)
    (hother : ∀ s b, b ≠ d → C.welfare lD s b = C.welfare lS s b) :
    ¬ C.Superior lD lS ∧ C.Superior lS lD := by
  classical
  constructor
  · refine Administration.privacy_exception (exposureReform he.subject_never_worse hother) ?_
    obtain ⟨s0, hs0⟩ := (C.bad_possible a he.holder_actor).1
    have hgain : (exposureReform he.subject_never_worse hother).gain = 0 := by
      simp [Courts.Reform.gain, exposureReform]
    have hburden : 0 < (exposureReform he.subject_never_worse hother).burden := by
      simp only [Courts.Reform.burden, exposureReform, Finset.sum_singleton, ↓reduceIte]
      refine mul_pos (C.chance_pos d) (Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le
        (by linarith [he.subject_never_worse s])) ⟨s0, C.mem_states s0, mul_pos (C.prob_pos s0) ?_⟩)
      linarith [he.bad_holder_harms s0 hs0]
    rw [hgain]
    exact hburden
  · refine Speech.privacy_superior he fun φ hφ c hcd _ => le_of_eq ?_
    unfold Contract.expect
    exact Finset.sum_congr rfl fun s _ => by rw [hother s c hcd]

theorem exposure_not_justified {lS lD : C.Law} {a d : W.Being} (hf : lS ∈ C.feasible)
    (he : Speech.Exposure C lD lS a d) (hother : ∀ s b, b ≠ d → C.welfare lD s b = C.welfare lS s b) :
    ¬ C.Justified lD :=
  fun h => h.2 lS hf (disclosure_not_superior he hother).2

end OfficeData

section Monopoly

noncomputable def qm (a t : ℝ) : ℝ := (a - t) / 2

noncomputable def surplusM (a h q : ℝ) : ℝ := a * q - q ^ 2 / 2 - h * q

def tStar (a h : ℝ) : ℝ := 2 * h - a

theorem qm_best (a t q : ℝ) : (a - q - t) * q ≤ (a - qm a t - t) * qm a t := by
  unfold qm
  nlinarith [sq_nonneg (q - (a - t) / 2)]

theorem surplus_le (a h q : ℝ) : surplusM a h q ≤ (a - h) ^ 2 / 2 ∧ (q ≠ a - h → surplusM a h q < (a - h) ^ 2 / 2) := by
  unfold surplusM
  refine ⟨by nlinarith [sq_nonneg (q - (a - h))], fun hq => ?_⟩
  have : 0 < (q - (a - h)) ^ 2 := by have := sub_ne_zero.2 hq; positivity
  nlinarith

theorem qm_tStar (a h : ℝ) : qm a (tStar a h) = a - h ∧ ∀ t, qm a t = a - h → t = tStar a h := by
  unfold qm tStar
  exact ⟨by ring, fun t ht => by linarith⟩

structure ExternalityMP {W : World} (C : Contract W) (G : Finset W.Being) where
  law : ℝ → C.Law
  a : ℝ
  h : ℝ
  total_eq : ∀ t s, Contract.total C G (law t) s = surplusM a h (qm a t)
  out_eq : ∀ t t' s b, b ∉ G → C.welfare (law t) s b = C.welfare (law t') s b

variable {W : World} {C : Contract W} {G : Finset W.Being}

theorem charge_not_justified (X : ExternalityMP C G) [Nonempty C.State] (hTU : Contract.TU C G)
    (hf : X.law (tStar X.a X.h) ∈ C.feasible) {t : ℝ} (ht : t ≠ tStar X.a X.h) : ¬ C.Justified (X.law t) := by
  have hq : qm X.a t ≠ X.a - X.h := fun h => ht ((qm_tStar X.a X.h).2 t h)
  have hlt : ∀ s, Contract.total C G (X.law t) s < Contract.total C G (X.law (tStar X.a X.h)) s := fun s => by
    rw [X.total_eq, X.total_eq, (qm_tStar X.a X.h).1]
    have := (surplus_le X.a X.h (qm X.a t)).2 hq
    unfold surplusM at this ⊢
    nlinarith
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  exact MarketFailures.not_justified_of_total_lt hTU hf (fun s b hb => (X.out_eq t _ s b hb).le)
    (fun s => (hlt s).le) ⟨s0, hlt s0⟩

theorem pigou_charge_not_justified (X : ExternalityMP C G) [Nonempty C.State] (hTU : Contract.TU C G)
    (hf : X.law (tStar X.a X.h) ∈ C.feasible) (hha : X.h ≠ X.a) : ¬ C.Justified (X.law X.h) :=
  charge_not_justified X hTU hf fun h => hha (by unfold tStar at h; linarith)

theorem efficient_split_justified {a h w0 : ℝ} (hG : G.Nonempty) {l : C.Law} (hl : l ∈ C.feasible)
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l s b = (a - h) ^ 2 / 2 / G.card)
    (hsurplus : ∀ l' ∈ C.feasible, ∀ s, ∃ q, Contract.total C G l' s = surplusM a h q)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b) : C.Justified l := by
  have hc : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  refine MarketGapsII.justified_of_equal_split hl hch heq (fun l' hl' s => ?_) hout
  obtain ⟨q, hq⟩ := hsurplus l' hl' s
  have h1 : ∑ b ∈ G, C.welfare l' s b = surplusM a h q := hq
  rw [h1, mul_div_cancel₀ _ hc]
  exact (surplus_le a h q).1

theorem efficient_split_exists (X : ExternalityMP C G) (hT : Contract.Transfers C G) (hG : G.Nonempty) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (hf : X.law (tStar X.a X.h) ∈ C.feasible)
    (hsurplus : ∀ l' ∈ C.feasible, ∀ s, ∃ q, Contract.total C G l' s = surplusM X.a X.h q)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (X.law (tStar X.a X.h)) s b) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = (X.a - X.h) ^ 2 / 2 / G.card) ∧ C.Justified l := by
  have htot : ∀ s, Contract.total C G (X.law (tStar X.a X.h)) s = (X.a - X.h) ^ 2 / 2 := fun s => by
    rw [X.total_eq, (qm_tStar X.a X.h).1]
    unfold surplusM
    ring
  obtain ⟨l, hl, hsplit, -, hj⟩ := MarketGapsII.equal_split_of_largest_justified hT hG hch hf
    (fun l' hl' s => by
      obtain ⟨q, hq⟩ := hsurplus l' hl' s
      rw [hq, htot]
      exact (surplus_le _ _ q).1) hout
  exact ⟨l, hl, fun s b hb => by rw [hsplit s b hb, htot], hj⟩

end Monopoly

section Delegation

variable {W : World} {C : Contract W}

theorem delegation_ge_fixed {M : Type*} (fixed : M → C.Law) {lD : C.Law} {auth : W.Being}
    (mandate : C.State → C.Action) (best : C.State → M) (ha : W.actor auth) (hsel : ∀ s, C.selfish s auth)
    (hins : ∀ s a, a ≠ mandate s → C.payoffIf lD s auth a < C.payoffIf lD s auth (mandate s))
    (hD : ∀ s b, C.act lD s auth = mandate s → C.welfare lD s b = C.welfare (fixed (best s)) s b)
    (hbest : ∀ s m b, C.welfare (fixed m) s b ≤ C.welfare (fixed (best s)) s b) :
    ∀ m s b, C.welfare (fixed m) s b ≤ C.welfare lD s b := fun m s b => by
  rw [hD s b (Finance.follows_mandate ha (hsel s) (hins s))]
  exact hbest s m b

theorem delegation_justified {M : Type*} (fixed : M → C.Law) {lD : C.Law} {auth : W.Being}
    (mandate : C.State → C.Action) (best : C.State → M) (ha : W.actor auth) (hsel : ∀ s, C.selfish s auth)
    (hins : ∀ s a, a ≠ mandate s → C.payoffIf lD s auth a < C.payoffIf lD s auth (mandate s))
    (hD : ∀ s b, C.act lD s auth = mandate s → C.welfare lD s b = C.welfare (fixed (best s)) s b)
    (hbest : ∀ s m b, C.welfare (fixed m) s b ≤ C.welfare (fixed (best s)) s b) (hDf : lD ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l = lD ∨ ∃ m, l = fixed m) :
    C.Justified lD ∧ ∀ m, (∃ s b, C.welfare (fixed m) s b < C.welfare lD s b) → C.Superior lD (fixed m) := by
  have hge := delegation_ge_fixed fixed mandate best ha hsel hins hD hbest
  refine ⟨⟨hDf, fun l hl hsup => ?_⟩, fun m hlt => Contract.superior_of_paretoBetter ⟨hge m, hlt⟩⟩
  rcases hmenu l hl with rfl | ⟨m, rfl⟩
  · exact Contract.superior_irrefl _ hsup
  · exact Contract.not_superior_of_le (hge m) hsup

end Delegation

section WholeEstates

open BequestFinite

noncomputable def capW (θ Ab kb β : ℝ) : ℝ := (Ab + β * kb) / (2 * θ * β * kb)

theorem whole_above_cap {θ A k Ab kb β τ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hkb : 0 < kb) (hAb : 0 ≤ Ab)
    (hA : 0 ≤ A) (hk : 0 ≤ k) (h1 : capW θ Ab kb β < τ) (h2 : τ ≤ 1) :
    heirE θ A k Ab kb β τ τ < heirE θ A k Ab kb β (capW θ Ab kb β) (capW θ Ab kb β) ∧
      giverE θ A k Ab kb β τ τ < giverE θ A k Ab kb β (capW θ Ab kb β) (capW θ Ab kb β) := by
  set u := capW θ Ab kb β with hu_def
  have hden : 0 < 2 * θ * β * kb := by positivity
  have hu : 2 * θ * β * kb * u = Ab + β * kb := by
    rw [hu_def, capW]; field_simp
  have hu0 : 0 < u := by rw [hu_def, capW]; exact div_pos (by positivity) hden
  set s := u + τ with hs
  have hgap : 0 < τ - u := by linarith
  have hs2 : s < 2 := by linarith
  have hs0 : 0 < s := by linarith

  have hcore : 0 < -Ab + β * (θ * s * kb - kb) := by
    have : 2 * θ * β * kb * u < θ * β * kb * s := by
      have := mul_lt_mul_of_pos_left (by linarith : 2 * u < s) (by positivity : 0 < θ * β * kb)
      linarith
    nlinarith
  have hcoefH : 0 ≤ 1 + θ - θ * s := by nlinarith
  have hcoefG : 0 ≤ 1 - θ * s + θ ^ 2 * s / 2 := by nlinarith [sq_nonneg (1 - θ), mul_pos hθ hs0]
  set B := A - Ab + β * (θ * s * kb - kb + k * (1 + θ - θ * s)) with hB
  have hBpos : 0 < B := by
    have := mul_nonneg hk hcoefH
    have := mul_nonneg hβ.le this
    nlinarith
  set BG := A - Ab + β * (θ * s * kb - kb + k * (1 - θ * s + θ ^ 2 * s / 2)) with hBG
  have hBGpos : 0 < BG := by
    have := mul_nonneg hk hcoefG
    have := mul_nonneg hβ.le this
    nlinarith
  constructor
  · have e : heirE θ A k Ab kb β u u - heirE θ A k Ab kb β τ τ = (τ - u) * B := by
      simp only [heirE, hB, hs]; ring
    nlinarith [mul_pos hgap hBpos]
  · have e : giverE θ A k Ab kb β u u - giverE θ A k Ab kb β τ τ = β * (τ - u) * BG := by
      simp only [giverE, heirE, hBG, hs]; ring
    nlinarith [mul_pos (mul_pos hβ hgap) hBGpos]

end WholeEstates

section Treaty

variable {W : World} {C : Contract W}

theorem lottery_treaty {φ : ℝ → ℝ} (hφ : Chooser φ) {p p' b D c : ℝ} (hp' : p' ≤ 1) (hD : 0 < D) (hc0 : 0 ≤ c)
    (hcD : c ≤ D) (hm : (1 - p') * c ≤ (p - p') * D) :
    Concentration.lv φ p b (b - D) ≤ Concentration.lv φ p' (b - c) (b - D) := by
  unfold Concentration.lv
  have hch := Contract.chord_le hφ.2 (show b - D < b by linarith) (show b - D ≤ b - c by linarith)
    (show b - c ≤ b by linarith)
  set Δ := φ b - φ (b - D) with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (hφ.1 (by linarith))
  have e : (φ b - φ (b - D)) / (b - (b - D)) * (b - c - (b - D)) = Δ * (D - c) / D := by
    rw [show b - (b - D) = D by ring, show b - c - (b - D) = D - c by ring, hΔ]
    ring
  rw [e] at hch
  set X := Δ * (D - c) / D with hX
  have hXD : X * D = Δ * (D - c) := by rw [hX]; field_simp
  have h3 : (1 - p) * Δ ≤ (1 - p') * X := by
    have hm' : (1 - p) * D ≤ (1 - p') * (D - c) := by linarith
    have : (1 - p) * Δ * D ≤ (1 - p') * X * D := by
      rw [mul_assoc (1 - p') X D, hXD]
      nlinarith [mul_le_mul_of_nonneg_left hm' hΔ0]
    exact le_of_mul_le_mul_right this hD
  have h4 : (1 - p') * X ≤ (1 - p') * (φ (b - c) - φ (b - D)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : (1 - p) * φ b + p * φ (b - D) = φ (b - D) + (1 - p) * Δ := by rw [hΔ]; ring
  rw [e2]
  nlinarith

theorem treaty_bad_parties (E E' : Concentration.Exposure C) {lR lT : C.Law} {b D c : ℝ}
    (hR : E.Gives lR b (b - D)) (hT : E'.Gives lT (b - c) (b - D)) (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D)
    (hm : (1 - E'.p) * c ≤ (E.p - E'.p) * D) : C.Prefers lT lR :=
  Contract.Prefers.of_forall fun T φ hφ => by
    rw [E.value_eq hR, E'.value_eq hT]
    exact mul_le_mul_of_nonneg_left (lottery_treaty hφ E'.p_mem.2 hD hc0 hcD hm) (Concentration.weight_nonneg C T)

end Treaty

end DerivedRMXII
end Lex
