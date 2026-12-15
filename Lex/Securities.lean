import Lex.Insolvency
import Lex.MarketFailures
import Lex.Sanctions
import Lex.SharesGain

open Finset Filter

namespace Lex.Securities

open Contract (gated gated_le Alloc Waste Choice)

section Disclosure

variable {ι : Type*}

noncomputable def poolPrice (q : ι → ℝ) (P : Finset ι) : ℝ := (∑ i ∈ P, q i) / P.card

theorem sum_sub_poolPrice {q : ι → ℝ} {P : Finset ι} (hP : P.Nonempty) :
    ∑ i ∈ P, (poolPrice q P - q i) = 0 := by
  have hc : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, poolPrice]
  field_simp
  ring

theorem unravel {q : ι → ℝ} {P : Finset ι} (hP : P.Nonempty) (hstay : ∀ i ∈ P, q i ≤ poolPrice q P) :
    ∀ i ∈ P, q i = poolPrice q P := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hstay i hi)).1 (sum_sub_poolPrice hP)
  intro i hi
  linarith [hz i hi]

theorem unravel_discloses {q : ι → ℝ} {P : Finset ι} {i j : ι} (hi : i ∈ P) (hj : j ∈ P) (hne : q i ≠ q j) :
    ∃ k ∈ P, poolPrice q P < q k := by
  by_contra h
  push Not at h
  have hu := unravel ⟨i, hi⟩ h
  exact hne ((hu i hi).trans (hu j hj).symm)

theorem costly_pool_stable {q : ι → ℝ} {P : Finset ι} {c : ℝ} :
    (∀ i ∈ P, q i - c ≤ poolPrice q P) ↔ ∀ i ∈ P, q i ≤ poolPrice q P + c :=
  forall₂_congr fun _ _ => sub_le_iff_le_add

theorem costly_example :
    poolPrice (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ = 1 / 2 ∧
      (∀ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℝ) else 0) - 1 ≤
        poolPrice (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ) ∧
      (if true then (1 : ℝ) else 0) ≠ (if false then (1 : ℝ) else 0) := by
  have hp : poolPrice (fun b : Bool => if b then (1 : ℝ) else 0) Finset.univ = 1 / 2 := by
    simp [poolPrice]
  refine ⟨hp, fun b _ => ?_, by norm_num⟩
  rw [hp]
  cases b <;> norm_num

theorem naive_silence {θ μ q₀ : ℝ} (hθ : 0 < θ) (hq : q₀ < μ) :
    θ * μ + (1 - θ) * q₀ - q₀ = θ * (μ - q₀) ∧ 0 < θ * μ + (1 - θ) * q₀ - q₀ := by
  refine ⟨by ring, ?_⟩
  nlinarith [mul_pos hθ (sub_pos.2 hq)]

theorem merit_le_disclosure (I A : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ I, gated (i ∈ A ∧ 0 < v i) (v i) ≤ ∑ i ∈ I, gated (0 < v i) (v i) :=
  Finset.sum_le_sum fun _ _ => gated_le (fun h h' => absurd h.2 h') (fun h _ => h.le)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lM lD : C.Law} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

theorem merit_not_justified_of_sharesGain {lM lD : C.Law} {v : C.State → ι → ℝ} {A : Finset ι}
    (hM : Contract.Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i) (hD : Contract.Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b)
    (hstop : ∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) (hS : Contract.SharesGain C G lM lD) : ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_of_sharesGain hM hD hout ?_ hS
  obtain ⟨s, i, hi, hA, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => hA h.1, hv⟩⟩

theorem merit_not_justified {A : Finset ι} (hM : Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i)
    (hD : Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b)
    (hstop : ∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lD ∈ C.feasible) :
    ¬ C.Justified lM := by
  refine merit_not_justified_of_sharesGain hM hD hout hstop (hT.sharesGain hf (Contract.Alloc.waste hM hD hout ?_).le)
  obtain ⟨s, i, hi, hA, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => hA h.1, hv⟩⟩

theorem voluntary_not_justified_of_sharesGain {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ} [Nonempty C.State]
    (hS : Contract.SharesGain C G ln ld)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  refine hS.not_justified hout ⟨s, ?_⟩
  rw [hno s, hdis s]
  have : 0 < N * (lam * (bG - sG)) := mul_pos hN (mul_pos hlam (by linarith))
  nlinarith

theorem voluntary_not_justified {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ} [Nonempty C.State]
    (hT : Contract.Transfers C G) (hld : ld ∈ C.feasible)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln :=
  voluntary_not_justified_of_sharesGain (hT.sharesGain hld fun s => by
    rw [hno s, hdis s]; nlinarith [mul_pos hN (mul_pos hlam (sub_pos.2 hG))]) hno hdis hout hN hlam hG

end Disclosure

section GrossmanStiglitz

def GSEq (g : ℝ → ℝ) (c x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ (0 < x → c ≤ g x) ∧ (x < 1 → g x ≤ c)

theorem gs_paradox {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hrev : ∀ x, 0 < x → g x = 0) (h0 : c < g 0) :
    ¬ ∃ x, GSEq g c x := by
  rintro ⟨x, h0x, hx1, hpos, hlt⟩
  rcases h0x.lt_or_eq with hx | hx
  · have := hpos hx
    rw [hrev x hx] at this
    linarith
  · subst hx
    have := hlt (by norm_num)
    linarith

theorem gs_interior {g : ℝ → ℝ} {c : ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) (h0 : c < g 0) (h1 : g 1 < c) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, g x = c ∧ GSEq g c x := by
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' zero_le_one hg ⟨h1.le, h0.le⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith
  have hx1 : x ≠ 1 := by
    rintro rfl
    linarith
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩, hgx, hx.1, hx.2, fun _ => hgx.ge,
    fun _ => hgx.le⟩

theorem research_rewarded {g : ℝ → ℝ} {c x : ℝ} (hc : 0 < c) (h : GSEq g c x) (hx : 0 < x) : 0 < g x :=
  hc.trans_le (h.2.2.1 hx)

theorem parity_no_research {c x : ℝ} (hc : 0 < c) (h : GSEq (fun _ => 0) c x) : x = 0 := by
  rcases h.1.lt_or_eq with hx | hx
  · have := h.2.2.1 hx
    linarith
  · exact hx.symm

end GrossmanStiglitz

section Insider

noncomputable def gmAsk (vL vH μ : ℝ) : ℝ := vL + (vH - vL) * (1 + μ) / 2

noncomputable def gmBid (vL vH μ : ℝ) : ℝ := vL + (vH - vL) * (1 - μ) / 2

theorem gmAsk_breakeven (vL vH μ : ℝ) :
    (μ + (1 - μ) / 2) * (gmAsk vL vH μ - vH) + ((1 - μ) / 2) * (gmAsk vL vH μ - vL) = 0 := by
  unfold gmAsk
  ring

theorem gmAsk_unique {vL vH μ a : ℝ} (h : (μ + (1 - μ) / 2) * (a - vH) + ((1 - μ) / 2) * (a - vL) = 0) :
    a = gmAsk vL vH μ := by
  unfold gmAsk
  linear_combination h

theorem gmBid_breakeven (vL vH μ : ℝ) :
    (μ + (1 - μ) / 2) * (vL - gmBid vL vH μ) + ((1 - μ) / 2) * (vH - gmBid vL vH μ) = 0 := by
  unfold gmBid
  ring

theorem gm_spread (vL vH μ : ℝ) : gmAsk vL vH μ - gmBid vL vH μ = μ * (vH - vL) := by
  unfold gmAsk gmBid
  ring

theorem spread_strictMono {vL vH : ℝ} (hv : vL < vH) : StrictMono fun μ => gmAsk vL vH μ - gmBid vL vH μ := by
  intro a b hab
  simp only [gm_spread]
  exact mul_lt_mul_of_pos_right hab (sub_pos.2 hv)

theorem spread_zero_iff {vL vH μ : ℝ} (hv : vL < vH) : gmAsk vL vH μ - gmBid vL vH μ = 0 ↔ μ = 0 := by
  rw [gm_spread, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (sub_pos.2 hv).ne'
  · intro h
    exact Or.inl h

theorem outsider_loss (vL vH μ : ℝ) : gmAsk vL vH μ - (vL + vH) / 2 = μ * (vH - vL) / 2 := by
  unfold gmAsk
  ring

theorem insider_gain (vL vH μ : ℝ) : vH - gmAsk vL vH μ = (1 - μ) * (vH - vL) / 2 := by
  unfold gmAsk
  ring

theorem gm_zero_sum (vL vH μ : ℝ) :
    μ * (vH - gmAsk vL vH μ) = (1 - μ) * (gmAsk vL vH μ - (vL + vH) / 2) := by
  unfold gmAsk
  ring

theorem participation_anti {vL vH μ μ' x : ℝ} (hv : vL ≤ vH) (hμ : μ ≤ μ') (h : μ' * (vH - vL) / 2 ≤ x) :
    μ * (vH - vL) / 2 ≤ x := by
  have : μ * (vH - vL) ≤ μ' * (vH - vL) := mul_le_mul_of_nonneg_right hμ (sub_nonneg.2 hv)
  linarith

theorem trade_lost {vL vH μ : ℝ} (hv : vL < vH) (hμ : 0 < μ) :
    (0 : ℝ) * (vH - vL) / 2 ≤ μ * (vH - vL) / 4 ∧ μ * (vH - vL) / 4 < μ * (vH - vL) / 2 := by
  have h := mul_pos hμ (sub_pos.2 hv)
  constructor <;> linarith

theorem ban_deters_iff {p g F : ℝ} : g ≤ p * (g + F) ↔ (1 - p) * g ≤ p * F :=
  Sanctions.confiscation_deters_iff

variable {W : World} {C : Contract W}

theorem selfish_creates_bad_news {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) : C.act l s b ≠ a' :=
  h.takes hb hs hg

end Insider

section Manipulation

theorem toward_value {p p' v : ℝ} (h : min p v ≤ p' ∧ p' ≤ max p v) : |p' - v| ≤ |p - v| := by
  rcases le_total p v with hpv | hpv
  · rw [min_eq_left hpv, max_eq_right hpv] at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hpv, max_eq_left hpv] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem false_signal_away {p p' v : ℝ} (hv : v ≤ p) (hp : p < p') : |p - v| < |p' - v| := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

theorem manipulation_zero_sum (q p' v : ℝ) : q * (p' - v) + q * (v - p') = 0 := by ring

variable {W : World} {C : Contract W}

theorem selfish_manipulates {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) : C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem sanctioned_refrains {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) : C.act l s b ≠ a :=
  h.declines hb hs hg

end Manipulation

section Ratings

theorem inflate_pays_iff {f p L : ℝ} : 0 < f - p * L ↔ p * L < f := sub_pos

theorem liability_deters {f p L : ℝ} (hp : 0 < p) (hL : f / p ≤ L) : f - p * L ≤ 0 := by
  rw [div_le_iff₀ hp] at hL
  linarith [mul_comm L p]

theorem shopping_bias (a b : ℝ) : max a b - (a + b) / 2 = |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

theorem shopping_bias_pos {a b : ℝ} (h : a ≠ b) : (a + b) / 2 < max a b := by
  have h1 := shopping_bias a b
  have h2 : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 h)
  linarith

theorem conflict_disclosure_insufficient {θ d Q : ℝ} (hθ : 0 < θ) (hd : 0 < d) (hQ : 0 < Q) :
    0 < θ * d * Q := by positivity

end Ratings

section Takeovers

theorem gh_no_profit {vPost p c : ℝ} (htender : vPost ≤ p) (hc : 0 < c) : vPost - p - c < 0 := by linarith

theorem gh_bid_fails {vPost c : ℝ} (hc : 0 < c) : ¬ ∃ p, vPost ≤ p ∧ 0 ≤ vPost - p - c := by
  rintro ⟨p, hp, hpr⟩
  linarith

theorem dilution_band {vPre vPost c φ : ℝ} (hc : c ≤ φ) (hφ : φ ≤ vPost - vPre) :
    0 ≤ vPost - (vPost - φ) - c ∧ vPre ≤ vPost - φ := by
  constructor <;> linarith

theorem dilution_exists_iff {vPre vPost c : ℝ} : (∃ φ, c ≤ φ ∧ φ ≤ vPost - vPre) ↔ c ≤ vPost - vPre := by
  constructor
  · rintro ⟨φ, h1, h2⟩
    linarith
  · intro h
    exact ⟨c, le_rfl, h⟩

def EffGo (vI bI vB bB : ℝ) : Prop := vI + bI ≤ vB + bB

def MRGo (α vI bI vB bB : ℝ) : Prop := α * vI + bI ≤ α * vB + bB

def EORGo (α vI bI vB bB : ℝ) : Prop := vI + bI / α ≤ vB + bB

def FXGo (α vI bI vB bB : ℝ) : Prop := α * vI + bI + (1 - α) * max (vI - vB) 0 ≤ α * vB + bB

theorem fx_iff {α vI bI vB bB : ℝ} (h1 : α ≤ 1) :
    FXGo α vI bI vB bB ↔ MRGo α vI bI vB bB ∧ EffGo vI bI vB bB := by
  unfold FXGo MRGo EffGo
  rcases le_total vI vB with h | h
  · rw [max_eq_right (by linarith)]
    have : 0 ≤ (1 - α) * (vB - vI) := mul_nonneg (by linarith) (by linarith)
    constructor
    · intro hx
      constructor <;> nlinarith
    · rintro ⟨hx, -⟩
      linarith
  · rw [max_eq_left (by linarith)]
    have : 0 ≤ (1 - α) * (vI - vB) := mul_nonneg (by linarith) (by linarith)
    constructor
    · intro hx
      constructor <;> nlinarith
    · rintro ⟨-, hx⟩
      nlinarith

theorem fx_efficient {α vI bI vB bB : ℝ} (h1 : α ≤ 1) (h : FXGo α vI bI vB bB) :
    EffGo vI bI vB bB :=
  ((fx_iff h1).1 h).2

theorem fx_minority (vI vB : ℝ) : vI ≤ max vB vI := le_max_right _ _

theorem eor_efficient {α vI bI vB bB : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hbI : 0 ≤ bI)
    (h : EORGo α vI bI vB bB) : EffGo vI bI vB bB := by
  unfold EORGo at h
  unfold EffGo
  have : bI ≤ bI / α := by
    rw [le_div_iff₀ h0]
    nlinarith
  linarith

theorem eor_fx {α vI bI vB bB : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hbI : 0 ≤ bI) (hbB : 0 ≤ bB)
    (h : EORGo α vI bI vB bB) : FXGo α vI bI vB bB := by
  refine (fx_iff h1).2 ⟨?_, eor_efficient h0 h1 hbI h⟩
  unfold EORGo at h
  unfold MRGo
  have h2 : α * (vI + bI / α) ≤ α * (vB + bB) := mul_le_mul_of_nonneg_left h h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at h2
  nlinarith

theorem mr_inefficient : MRGo (1 / 2) 10 0 8 (3 / 2) ∧ ¬ EffGo 10 0 8 (3 / 2) := by
  unfold MRGo EffGo
  norm_num

theorem mr_minority_loss {vI vB : ℝ} (h : vB < vI) : vB - vI < 0 := by linarith

theorem eor_blocks_efficient :
    EffGo 10 2 10 3 ∧ FXGo (1 / 2) 10 2 10 3 ∧ ¬ EORGo (1 / 2) 10 2 10 3 := by
  unfold EffGo FXGo EORGo
  norm_num

variable {W : World} {C : Contract W}

theorem selfish_defends {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) : C.act l s b ≠ a' :=
  h.takes hb hs hg

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

theorem defence_not_justified_of_sharesGain {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : Contract.Alloc C G lD I base v fun s i => allow s i ∧ 0 < v s i) (hN : Contract.Alloc C G lN I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b)
    (hstop : ∃ s, ∃ i ∈ I, ¬ allow s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lD lN) : ¬ C.Justified lD := by
  refine Contract.Alloc.not_justified_of_sharesGain hD hN hout ?_ hS
  obtain ⟨s, i, hi, ha, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => ha h.1, hv⟩⟩

theorem defence_not_justified {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : Alloc C G lD I base v fun s i => allow s i ∧ 0 < v s i) (hN : Alloc C G lN I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b)
    (hstop : ∃ s, ∃ i ∈ I, ¬ allow s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lN ∈ C.feasible) :
    ¬ C.Justified lD := by
  refine defence_not_justified_of_sharesGain hD hN hout hstop
    (hT.sharesGain hf (Contract.Alloc.waste hD hN hout ?_).le)
  obtain ⟨s, i, hi, ha, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => ha h.1, hv⟩⟩

theorem freeRider_not_justified_of_sharesGain {lF lR : C.Law} {v : C.State → ι → ℝ}
    (hF : Alloc C G lF I base v fun _ _ => False) (hR : Alloc C G lR I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b)
    (hgain : ∃ s, ∃ i ∈ I, 0 < v s i) (hS : Contract.SharesGain C G lF lR) : ¬ C.Justified lF := by
  refine Contract.Alloc.not_justified_of_sharesGain hF hR hout ?_ hS
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

theorem freeRider_not_justified {lF lR : C.Law} {v : C.State → ι → ℝ}
    (hF : Alloc C G lF I base v fun _ _ => False) (hR : Alloc C G lR I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b)
    (hgain : ∃ s, ∃ i ∈ I, 0 < v s i) (hT : Contract.Transfers C G) (hf : lR ∈ C.feasible) :
    ¬ C.Justified lF := by
  refine freeRider_not_justified_of_sharesGain hF hR hout hgain
    (hT.sharesGain hf (Contract.Alloc.waste hF hR hout ?_).le)
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

structure Deal where
  α : ℝ
  vI : ℝ
  bI : ℝ
  vB : ℝ
  bB : ℝ

def Deal.gain (d : Deal) : ℝ := d.vB + d.bB - d.vI - d.bI

def Deal.Proper (d : Deal) : Prop := 0 < d.α ∧ d.α ≤ 1 ∧ 0 ≤ d.bI ∧ 0 ≤ d.bB

theorem Deal.effGo_iff (d : Deal) : EffGo d.vI d.bI d.vB d.bB ↔ 0 ≤ d.gain := by
  unfold EffGo Deal.gain
  constructor <;> intro h <;> linarith

theorem mr_not_justified_of_sharesGain {lM lX : C.Law} {deal : C.State → ι → Deal}
    (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hM : Contract.Alloc C G lM I base (fun s i => (deal s i).gain)
      fun s i => MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b)
    (hloot : ∃ s, ∃ i ∈ I, MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      (deal s i).gain < 0)
    (hS : Contract.SharesGain C G lM lX) : ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_of_corrects_sharesGain hM hX hout (fun s i hi hm hx => ?_)
    (fun s i hi hx hm => ?_) ?_ hS
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    have : ¬ EffGo (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB := fun he =>
      hx ((fx_iff h1).2 ⟨hm, he⟩)
    rw [Deal.effGo_iff] at this
    linarith
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact absurd ((fx_iff h1).1 hx).1 hm
  · obtain ⟨s, i, hi, hm, hg⟩ := hloot
    obtain ⟨-, h1, -, -⟩ := hp s i hi
    refine ⟨s, i, hi, Or.inl ⟨hm, fun hx => ?_, hg⟩⟩
    have := (Deal.effGo_iff _).1 (fx_efficient h1 hx)
    linarith

theorem mr_not_justified {lM lX : C.Law} {deal : C.State → ι → Deal} (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hM : Alloc C G lM I base (fun s i => (deal s i).gain)
      fun s i => MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b)
    (hloot : ∃ s, ∃ i ∈ I, MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      (deal s i).gain < 0)
    (hT : Contract.Transfers C G) (hf : lX ∈ C.feasible) : ¬ C.Justified lM := by
  refine mr_not_justified_of_sharesGain hp hM hX hout hloot (hT.sharesGain hf
    (Contract.Alloc.waste_of hM hX hout (fun s i hi hm hx => ?_) (fun s i hi hx hm => ?_) ?_).le)
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    have : ¬ EffGo (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB := fun he =>
      hx ((fx_iff h1).2 ⟨hm, he⟩)
    rw [Deal.effGo_iff] at this
    linarith
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact absurd ((fx_iff h1).1 hx).1 hm
  · obtain ⟨s, i, hi, hm, hg⟩ := hloot
    obtain ⟨-, h1, -, -⟩ := hp s i hi
    refine ⟨s, i, hi, Or.inl ⟨hm, fun hx => ?_, hg⟩⟩
    have := (Deal.effGo_iff _).1 (fx_efficient h1 hx)
    linarith

theorem eor_not_justified_of_sharesGain {lE lX : C.Law} {deal : C.State → ι → Deal}
    (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hE : Contract.Alloc C G lE I base (fun s i => (deal s i).gain)
      fun s i => EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b ≤ C.welfare lX s b)
    (hblock : ∃ s, ∃ i ∈ I, FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      ¬ EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧ 0 < (deal s i).gain)
    (hS : Contract.SharesGain C G lE lX) : ¬ C.Justified lE := by
  refine Contract.Alloc.not_justified_of_corrects_sharesGain hE hX hout (fun s i hi he hx => ?_)
    (fun s i hi hx _ => ?_) ?_ hS
  · obtain ⟨h0, h1, hbI, hbB⟩ := hp s i hi
    exact absurd (eor_fx h0 h1 hbI hbB he) hx
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact (Deal.effGo_iff _).1 (fx_efficient h1 hx)
  · obtain ⟨s, i, hi, hx, he, hg⟩ := hblock
    exact ⟨s, i, hi, Or.inr ⟨hx, he, hg⟩⟩

theorem eor_not_justified {lE lX : C.Law} {deal : C.State → ι → Deal} (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hE : Alloc C G lE I base (fun s i => (deal s i).gain)
      fun s i => EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b ≤ C.welfare lX s b)
    (hblock : ∃ s, ∃ i ∈ I, FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      ¬ EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧ 0 < (deal s i).gain)
    (hT : Contract.Transfers C G) (hf : lX ∈ C.feasible) : ¬ C.Justified lE := by
  refine eor_not_justified_of_sharesGain hp hE hX hout hblock (hT.sharesGain hf
    (Contract.Alloc.waste_of hE hX hout (fun s i hi he hx => ?_) (fun s i hi hx _ => ?_) ?_).le)
  · obtain ⟨h0, h1, hbI, hbB⟩ := hp s i hi
    exact absurd (eor_fx h0 h1 hbI hbB he) hx
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact (Deal.effGo_iff _).1 (fx_efficient h1 hx)
  · obtain ⟨s, i, hi, hx, he, hg⟩ := hblock
    exact ⟨s, i, hi, Or.inr ⟨hx, he, hg⟩⟩

end Takeovers

section RunProne

inductive IssuerKind
  | bank
  | moneyFund
  | stablecoin
  | other

structure Issuer where
  kind : IssuerKind
  N : ℝ
  lam : ℝ
  R : ℝ

def Issuer.RunEq (I : Issuer) : Prop :=
  Finance.late I.N I.R (1 / I.lam) (I.N - 1) < Finance.early I.N (1 / I.lam) I.N

theorem run_of_illiquid (I : Issuer) (hN : 1 < I.N) (hl : 0 < I.lam) (h : I.lam * I.N < I.N - 1) : I.RunEq := by
  refine Finance.run_best hN ?_
  rw [mul_one_div, lt_div_iff₀ hl]
  linarith [mul_comm I.lam I.N]

theorem no_run_of_backed (I : Issuer) (hl : 1 ≤ I.lam) (hR : 1 < I.R) {k : ℝ} (hk : 0 ≤ k) (hkN : k + 1 ≤ I.N) :
    Finance.early I.N (1 / I.lam) (k + 1) < Finance.late I.N I.R (1 / I.lam) k :=
  Finance.wait_dominant (by positivity) ((div_le_one (by linarith)).2 hl) hR hk hkN

theorem runEq_kind_blind (I J : Issuer) (hN : I.N = J.N) (hl : I.lam = J.lam) (hR : I.R = J.R) :
    I.RunEq ↔ J.RunEq := by
  unfold Issuer.RunEq
  rw [hN, hl, hR]

variable {W : World} {C : Contract W}

theorem selfish_relabels {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p k : ℝ}
    (h : Choice C l s b a a' p k) (hb : W.actor b) (hs : C.selfish s b) (hk : 0 < k) : C.act l s b ≠ a' :=
  h.takes hb hs hk

theorem formRule_not_justified {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop}
    {lu lg : C.Law} {u : ℝ → ℝ} {c₁ c₂ : ℝ} (h : Finance.RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u)
    (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) :
    ¬ C.Justified lu :=
  h.uninsured_not_justified hu h1 h12 hrun hG hlg

end RunProne

section CrossBorder

variable {W : World} {C : Contract W}

theorem national_not_able {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t) (hnot : b ∉ C.scope j) :
    ¬ C.able j t :=
  fun h => hnot (C.able_scope j t h hb)

theorem subsidiary_reaches {l : C.Law} (h : C.Subsidiary l) (t : C.Task) : C.affected t ⊆ C.scope (C.assigned l t) :=
  C.able_scope _ _ (h t).1

theorem share_exists_iff {V aH aF : ℝ} (hV : 0 < V) :
    (∃ σ, aF ≤ σ * V ∧ aH ≤ (1 - σ) * V) ↔ aH + aF ≤ V := by
  constructor
  · rintro ⟨σ, h1, h2⟩
    linarith
  · intro h
    refine ⟨aF / V, by rw [div_mul_cancel₀ _ hV.ne'], ?_⟩
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hV.ne']
    linarith

theorem ringfence_under_G {π aF x : ℝ} (hπ : 0 < π) (hx : x < aF) : (1 - π) * aF + π * x < aF := by
  nlinarith

theorem cooperate_enforced {π σ V aF : ℝ} (h : aF ≤ σ * V) : aF ≤ (1 - π) * (σ * V) + π * (σ * V) := by
  linarith

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

theorem single_procedure_not_justified_of_sharesGain {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : Contract.Alloc C G lT I base v fun _ _ => False)
    (hS : Contract.Alloc C G lS I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) (hgain : ∃ s, ∃ i ∈ I, 0 < v s i)
    (hSG : Contract.SharesGain C G lT lS) : ¬ C.Justified lT := by
  refine Contract.Alloc.not_justified_of_sharesGain hTr hS hout ?_ hSG
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

theorem single_procedure_not_justified {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : Alloc C G lT I base v fun _ _ => False) (hS : Alloc C G lS I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) (hgain : ∃ s, ∃ i ∈ I, 0 < v s i)
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lT := by
  refine single_procedure_not_justified_of_sharesGain hTr hS hout hgain
    (hT.sharesGain hf (Contract.Alloc.waste hTr hS hout ?_).le)
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

end CrossBorder

namespace Models

open Insolvency.Models (B mk3u mkT mkT_transfers mkT_zero_feasible mk3u_badMinority TLaw)

theorem gated_pos {p : Prop} {x : ℝ} (h : p) : gated p x = x := by
  simp [gated, h]

theorem gated_neg {p : Prop} {x : ℝ} (h : ¬ p) : gated p x = 0 := by
  simp [gated, h]

noncomputable def vA : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 3 else if s = 1 then -3 else 0

noncomputable def baseA : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 13 else 10
  | false, s, b => if s = 1 ∧ b = 0 then 7 else 10

theorem alloc_consistent :
    Alloc (mkT baseA) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA (fun s _ => s = 1) ∧
    Alloc (mkT baseA) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA
      (fun s i => 0 < vA s i) ∧
    Contract.Transfers (mkT baseA) Finset.univ ∧ ¬ (mkT baseA).Justified (false, 0) ∧ BadMinority (mkT baseA) := by
  have hX : Alloc (mkT baseA) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA
      (fun s _ => s = 1) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseA false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (s = 1) (vA s i)
    fin_cases s <;> simp +decide [baseA, vA, gated, Fin.sum_univ_three] <;> norm_num
  have hE : Alloc (mkT baseA) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vA
      (fun s i => 0 < vA s i) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseA true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (0 < vA s i) (vA s i)
    fin_cases s <;> simp +decide [baseA, vA, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨hX, hE, mkT_transfers baseA, ?_, mk3u_badMinority⟩
  exact Contract.Alloc.not_justified hX hE (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨1, (), Finset.mem_univ _, Or.inl ⟨rfl, by norm_num [vA]⟩⟩ (mkT_transfers baseA) (mkT_zero_feasible baseA true)

noncomputable def baseA0 : Bool → Fin 3 → B → ℝ := fun _ _ _ => 10

theorem alloc_needed :
    Alloc (mkT baseA0) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) (fun _ _ => 0)
      (fun s _ => s = 1) ∧
    Contract.Transfers (mkT baseA0) Finset.univ ∧ (mkT baseA0).Justified (false, 0) ∧ BadMinority (mkT baseA0) := by
  have hX : Alloc (mkT baseA0) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) (fun _ _ => 0)
      (fun s _ => s = 1) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseA0 false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (s = 1) ((fun _ _ => (0 : ℝ)) s i)
    simp only [baseA0, gated]
    simp
    norm_num
  refine ⟨hX, mkT_transfers baseA0, ⟨mkT_zero_feasible baseA0 false, fun l' hl' => ?_⟩, mk3u_badMinority⟩
  by_cases hneg : ∃ s b, l'.2 s b < 0
  · obtain ⟨s, b, hsb⟩ := hneg
    refine Contract.not_superior_of_floor (t := 10) (fun s b => ?_) ⟨s, b, ?_⟩
    · show (10 : ℝ) ≤ baseA0 false s b + (0 : Fin 3 → B → ℝ) s b
      simp [baseA0]
    · show baseA0 l'.1 s b + l'.2 s b < 10
      simp only [baseA0]
      linarith
  · push Not at hneg
    have hz : ∀ s b, l'.2 s b = 0 := fun s b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hneg s b).1 (hl' s) b (Finset.mem_univ b)
    refine Contract.not_superior_of_le fun s b => ?_
    show baseA0 l'.1 s b + l'.2 s b ≤ baseA0 false s b + (0 : Fin 3 → B → ℝ) s b
    simp [baseA0, hz s b]

noncomputable def wIT : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 6 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 8 else if b = 1 then 2 else 5)
      else (if b = 0 then 6 else if b = 1 then 4 else 5)

noncomputable abbrev cIT : Contract Finance.Models.world := mk3u Bool Set.univ wIT

theorem insider_consistent : Contract.RegressiveTransfer cIT Finset.univ false true 5 ∧ ¬ cIT.Justified false ∧
    cIT.Justified true ∧ BadMinority cIT := by
  have hIT : Contract.RegressiveTransfer cIT Finset.univ false true 5 := by
    refine ⟨fun s b => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, 1, ?_⟩⟩
    · show Contract.Sorted 5 (wIT false s b) (wIT true s b)
      unfold Contract.Sorted
      fin_cases s <;> fin_cases b <;> norm_num [wIT]
    · show ∑ b, (1 : ℝ) * (wIT false s b - wIT true s b) ≤ 0
      fin_cases s <;> norm_num [wIT, Fin.sum_univ_three]
    · show wIT false 0 1 < wIT true 0 1
      norm_num [wIT]
  refine ⟨hIT, hIT.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hIT.superior
  · exact Contract.superior_irrefl _

noncomputable def wIT0 : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 6 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 8 else if b = 1 then 3 else 5)
      else (if b = 0 then 6 else if b = 1 then 4 else 5)

noncomputable abbrev cIT0 : Contract Finance.Models.world := mk3u Bool Set.univ wIT0

theorem insider_split : Contract.Regressive cIT0 false true 5 ∧
    (∑ b, cIT0.chance b * (cIT0.welfare false 0 b - cIT0.welfare true 0 b)) = 1 ∧
    cIT0.Justified false ∧ cIT0.Justified true ∧ BadMinority cIT0 := by
  have hW : Waste cIT0 Finset.univ true false := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, wIT0 true s b ≤ ∑ b, wIT0 false s b
      fin_cases s <;> norm_num [wIT0, Fin.sum_univ_three]
    · show ∑ b, wIT0 true 0 b < ∑ b, wIT0 false 0 b
      simp [wIT0, Fin.sum_univ_three]
      norm_num
  refine ⟨fun s b => ?_, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3u_badMinority⟩
  · show Contract.Sorted 5 (wIT0 false s b) (wIT0 true s b)
    unfold Contract.Sorted
    fin_cases s <;> fin_cases b <;> norm_num [wIT0]
  · show ∑ b, (1 : ℝ) * (wIT0 false 0 b - wIT0 true 0 b) = 1
    simp [wIT0, Fin.sum_univ_three]
    norm_num
  · cases l'
    · exact Contract.superior_irrefl _
    · exact hW.not_superior (w0 := 1) fun _ _ => rfl
  · cases l'
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (4 : ℝ) ≤ wIT0 true s b
        fin_cases b <;> norm_num [wIT0]
      · show wIT0 false 0 1 < 4
        norm_num [wIT0]
    · exact Contract.superior_irrefl _

noncomputable def dLoot : Deal := ⟨1 / 2, 10, 0, 8, 3 / 2⟩

noncomputable def dBlock : Deal := ⟨1 / 2, 10, 2, 10, 3⟩

noncomputable def baseMB : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, _, b => if b = 1 then 21 / 2 else if b = 2 then 9 else 10

theorem mb_consistent :
    Alloc (mkT baseMB) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) ∧
    Alloc (mkT baseMB) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) ∧
    dLoot.Proper ∧ ¬ (mkT baseMB).Justified (false, 0) ∧ BadMinority (mkT baseMB) := by
  have hm : MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB := mr_inefficient.1
  have hx : ¬ FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB := fun h =>
    mr_inefficient.2 (fx_efficient (by norm_num [dLoot]) h)
  have hg : dLoot.gain = -1 / 2 := by norm_num [Deal.gain, dLoot]
  have hp : dLoot.Proper := by norm_num [Deal.Proper, dLoot]
  have hM : Alloc (mkT baseMB) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseMB false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (MRGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) dLoot.gain
    rw [gated_pos hm, hg]
    simp [baseMB, Fin.sum_univ_three]
    norm_num
  have hX : Alloc (mkT baseMB) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dLoot.gain) (fun _ _ => FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseMB true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (FXGo dLoot.α dLoot.vI dLoot.bI dLoot.vB dLoot.bB) dLoot.gain
    rw [gated_neg hx]
    simp [baseMB]
    norm_num
  refine ⟨hM, hX, hp, ?_, mk3u_badMinority⟩
  exact mr_not_justified (deal := fun _ _ => dLoot) (fun _ _ _ => hp) hM hX
    (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, (), Finset.mem_univ _, hm, by rw [hg]; norm_num⟩
    (mkT_transfers baseMB) (mkT_zero_feasible baseMB true)

noncomputable def baseEO : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 1 then 11 else 10
  | false, _, _ => 10

theorem eo_consistent :
    Alloc (mkT baseEO) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) ∧
    Alloc (mkT baseEO) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) ∧
    dBlock.Proper ∧ ¬ (mkT baseEO).Justified (false, 0) ∧ BadMinority (mkT baseEO) := by
  have he : ¬ EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB := eor_blocks_efficient.2.2
  have hx : FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB := eor_blocks_efficient.2.1
  have hg : dBlock.gain = 1 := by norm_num [Deal.gain, dBlock]
  have hp : dBlock.Proper := by norm_num [Deal.Proper, dBlock]
  have hE : Alloc (mkT baseEO) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseEO false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit),
        gated (EORGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) dBlock.gain
    rw [gated_neg he]
    simp [baseEO]
    norm_num
  have hX : Alloc (mkT baseEO) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun _ _ => dBlock.gain) (fun _ _ => FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseEO true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit),
        gated (FXGo dBlock.α dBlock.vI dBlock.bI dBlock.vB dBlock.bB) dBlock.gain
    rw [gated_pos hx, hg]
    simp [baseEO, Fin.sum_univ_three]
    norm_num
  refine ⟨hE, hX, hp, ?_, mk3u_badMinority⟩
  exact eor_not_justified (deal := fun _ _ => dBlock) (fun _ _ _ => hp) hE hX
    (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, (), Finset.mem_univ _, hx, he, by rw [hg]; norm_num⟩
    (mkT_transfers baseEO) (mkT_zero_feasible baseEO true)

theorem stablecoin_runs :
    (Issuer.mk .stablecoin 10 (4 / 5) (3 / 2)).RunEq ∧ (Issuer.mk .bank 10 (4 / 5) (3 / 2)).RunEq := by
  have h := run_of_illiquid (Issuer.mk .stablecoin 10 (4 / 5) (3 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, (runEq_kind_blind _ _ rfl rfl rfl).1 h⟩

theorem backed_no_run {k : ℝ} (hk : 0 ≤ k) (hkN : k + 1 ≤ 10) :
    Finance.early 10 (1 / 1) (k + 1) < Finance.late 10 (3 / 2) (1 / 1) k :=
  no_run_of_backed (Issuer.mk .stablecoin 10 1 (3 / 2)) le_rfl (by norm_num) hk hkN

end Models

@[deprecated (since := "2026-12-11")] alias gated := Contract.gated
@[deprecated (since := "2026-12-11")] alias gated_le := Contract.gated_le
@[deprecated (since := "2026-12-11")] alias gated_lt := Contract.gated_lt
@[deprecated (since := "2026-12-11")] alias Alloc := Contract.Alloc
@[deprecated (since := "2026-12-11")] alias Alloc.waste_of := Contract.Alloc.waste_of
@[deprecated (since := "2026-12-11")] alias Alloc.not_justified_of := Contract.Alloc.not_justified_of
@[deprecated (since := "2026-12-11")] alias Alloc.not_superior_of := Contract.Alloc.not_superior_of
@[deprecated (since := "2026-12-11")] alias Alloc.waste := Contract.Alloc.waste
@[deprecated (since := "2026-12-11")] alias Alloc.not_justified := Contract.Alloc.not_justified
@[deprecated (since := "2026-12-11")] alias Alloc.total_eq_of_agree := Contract.Alloc.total_eq_of_agree
@[deprecated (since := "2026-12-11")] alias netGain_nonpos := Contract.netGain_nonpos
@[deprecated (since := "2026-12-11")] alias InsiderTrades := Contract.RegressiveTransfer
@[deprecated (since := "2026-12-11")] alias InsiderTrades.superior := Contract.RegressiveTransfer.superior
@[deprecated (since := "2026-12-11")] alias InsiderTrades.not_justified := Contract.RegressiveTransfer.not_justified

end Lex.Securities
