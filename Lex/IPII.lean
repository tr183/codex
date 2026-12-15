import Lex.IP
import Lex.Speech
import Lex.Antitrust
import Lex.International
import Lex.Property
import Lex.CriminalGeneral
import Lex.Majority
import Lex.SharesGain

open Finset Filter

namespace Lex.IPII

section Breadth

structure Design where

  prof : ℝ → ℝ

  dwl : ℝ → ℝ

namespace Design

variable (D : Design)

noncomputable def ratio (b : ℝ) : ℝ := D.dwl b / D.prof b

theorem cost_eq {b x R : ℝ} (hp : D.prof b ≠ 0) (hR : D.prof b * x = R) : D.dwl b * x = R * D.ratio b := by
  rw [ratio, ← hR]
  field_simp

theorem cheaper_iff {b₁ b₂ x₁ x₂ R : ℝ} (h1 : D.prof b₁ ≠ 0) (h2 : D.prof b₂ ≠ 0) (hR : 0 < R)
    (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R) :
    D.dwl b₁ * x₁ < D.dwl b₂ * x₂ ↔ D.ratio b₁ < D.ratio b₂ := by
  rw [D.cost_eq h1 e1, D.cost_eq h2 e2]
  constructor
  · intro h
    by_contra hc
    nlinarith [not_lt.1 hc]
  · intro h
    nlinarith

end Design

noncomputable def gs : Design := ⟨fun b => b * (1 - b), fun b => b ^ 2 / 2⟩

theorem gs_ratio {b : ℝ} (h0 : 0 < b) (h1 : b < 1) : gs.ratio b = b / (2 * (1 - b)) := by
  unfold Design.ratio gs
  have : (1 : ℝ) - b ≠ 0 := by linarith
  field_simp

theorem gs_ratio_lt {b₁ b₂ : ℝ} (h0 : 0 < b₁) (h12 : b₁ < b₂) (h1 : b₂ < 1) : gs.ratio b₁ < gs.ratio b₂ := by
  rw [gs_ratio h0 (by linarith), gs_ratio (by linarith) h1, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem gs_narrow_long {b₁ b₂ x₁ x₂ R : ℝ} (h0 : 0 < b₁) (h12 : b₁ < b₂) (h1 : b₂ < 1) (hR : 0 < R)
    (e1 : gs.prof b₁ * x₁ = R) (e2 : gs.prof b₂ * x₂ = R) : gs.dwl b₁ * x₁ < gs.dwl b₂ * x₂ :=
  (gs.cheaper_iff (by simp only [gs]; nlinarith) (by simp only [gs]; nlinarith) hR e1 e2).2
    (gs_ratio_lt h0 h12 h1)

noncomputable def kl (v : ℝ) : Design := ⟨fun b => v * (1 - v / b), fun b => v ^ 2 / (2 * b)⟩

theorem kl_ratio {v b : ℝ} (hv : 0 < v) (hb : v < b) : (kl v).ratio b = v / (2 * (b - v)) := by
  unfold Design.ratio kl
  have h1 : b ≠ 0 := by linarith
  have h2 : b - v ≠ 0 := by linarith
  have h3 : v * (1 - v / b) = v * (b - v) / b := by field_simp
  simp only
  rw [h3]
  field_simp

theorem kl_ratio_lt {v b₁ b₂ : ℝ} (hv : 0 < v) (h1 : v < b₁) (h12 : b₁ < b₂) : (kl v).ratio b₂ < (kl v).ratio b₁ := by
  rw [kl_ratio hv (by linarith), kl_ratio hv h1, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem kl_broad_short {v b₁ b₂ x₁ x₂ R : ℝ} (hv : 0 < v) (h1 : v < b₁) (h12 : b₁ < b₂) (hR : 0 < R)
    (e1 : (kl v).prof b₁ * x₁ = R) (e2 : (kl v).prof b₂ * x₂ = R) : (kl v).dwl b₂ * x₂ < (kl v).dwl b₁ * x₁ := by
  have p : ∀ b, v < b → (kl v).prof b ≠ 0 := fun b hb => by
    simp only [kl]
    have : v / b < 1 := (div_lt_one (by linarith)).2 hb
    nlinarith
  exact ((kl v).cheaper_iff (p b₂ (by linarith)) (p b₁ h1) hR e2 e1).2 (kl_ratio_lt hv h1 h12)

variable {W : World} {C : Contract W}

theorem design_not_justified_of_sharesGain [Nonempty C.State] (D : Design) {G : Finset W.Being} {l₁ l₂ : C.Law}
    {κ : C.State → ℝ} {b₁ b₂ x₁ x₂ R : ℝ} (hS : Contract.SharesGain C G l₁ l₂)
    (hout : ∀ s b, b ∉ G → C.welfare l₁ s b ≤ C.welfare l₂ s b)
    (h₁ : ∀ s, Contract.total C G l₁ s = κ s + -(D.dwl b₁ * x₁))
    (h₂ : ∀ s, Contract.total C G l₂ s = κ s + -(D.dwl b₂ * x₂))
    (hp1 : D.prof b₁ ≠ 0) (hp2 : D.prof b₂ ≠ 0) (hR : 0 < R) (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R)
    (hr : D.ratio b₂ < D.ratio b₁) : ¬ C.Justified l₁ :=
  hS.not_justified_of_total hout h₁ h₂ (by linarith [(D.cheaper_iff hp2 hp1 hR e2 e1).2 hr])

theorem design_not_justified [Nonempty C.State] (D : Design) {G : Finset W.Being} {l₁ l₂ : C.Law} {κ : C.State → ℝ}
    {b₁ b₂ x₁ x₂ R : ℝ} (hT : Contract.Transfers C G) (hl₂ : l₂ ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l₁ s b ≤ C.welfare l₂ s b)
    (h₁ : ∀ s, Contract.total C G l₁ s = κ s + -(D.dwl b₁ * x₁))
    (h₂ : ∀ s, Contract.total C G l₂ s = κ s + -(D.dwl b₂ * x₂))
    (hp1 : D.prof b₁ ≠ 0) (hp2 : D.prof b₂ ≠ 0) (hR : 0 < R) (e1 : D.prof b₁ * x₁ = R) (e2 : D.prof b₂ * x₂ = R)
    (hr : D.ratio b₂ < D.ratio b₁) : ¬ C.Justified l₁ :=
  design_not_justified_of_sharesGain D
    (hT.sharesGain hl₂ fun s => by rw [h₁ s, h₂ s]; linarith [(D.cheaper_iff hp2 hp1 hR e2 e1).2 hr])
    hout h₁ h₂ hp1 hp2 hR e1 e2 hr

end Breadth

section Cumulative

def BothMade (c₁ c₂ r₁ r₂ : ℝ) : Prop := c₁ ≤ r₁ ∧ c₂ ≤ r₂

theorem split_exists_iff {v₁ v₂ c₁ c₂ : ℝ} :
    (∃ r₁ r₂, r₁ + r₂ = v₁ + v₂ ∧ BothMade c₁ c₂ r₁ r₂) ↔ c₁ + c₂ ≤ v₁ + v₂ := by
  constructor
  · rintro ⟨r₁, r₂, h, h1, h2⟩
    linarith
  · intro h
    exact ⟨v₁ + v₂ - c₂, c₂, by ring, by linarith, le_rfl⟩

theorem narrow_loses_both {v₁ c₁ c₂ r₂ : ℝ} (h : v₁ < c₁) : ¬ BothMade c₁ c₂ v₁ r₂ := fun hb => by
  have := hb.1
  linarith

theorem holdup_loses_followon {v₂ c₂ β c₁ r₁ : ℝ} (h : β * v₂ < c₂) : ¬ BothMade c₁ c₂ r₁ (β * v₂) := fun hb => by
  have := hb.2
  linarith

theorem royalty_band_iff {v₁ v₂ c₁ c₂ ρ : ℝ} :
    BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ) ↔ c₁ - v₁ ≤ ρ ∧ ρ ≤ v₂ - c₂ := by
  unfold BothMade
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem royalty_band_nonempty_iff {v₁ v₂ c₁ c₂ : ℝ} :
    (∃ ρ, BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ)) ↔ c₁ + c₂ ≤ v₁ + v₂ := by
  constructor
  · rintro ⟨ρ, h⟩
    have := royalty_band_iff.1 h
    linarith [this.1, this.2]
  · intro h
    exact ⟨v₂ - c₂, royalty_band_iff.2 ⟨by linarith, le_rfl⟩⟩

variable {W : World} {C : Contract W}

theorem lost_pair_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lL lB : C.Law}
    {κ : C.State → ℝ} {v₁ v₂ c₁ c₂ : ℝ} (hS : Contract.SharesGain C G lL lB)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b) (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hB : ∀ s, Contract.total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hw : c₁ + c₂ < v₁ + v₂) :
    ¬ C.Justified lL :=
  hS.not_justified_of_total hout hL hB (by linarith)

theorem lost_pair_not_justified [Nonempty C.State] {G : Finset W.Being} {lL lB : C.Law} {κ : C.State → ℝ}
    {v₁ v₂ c₁ c₂ : ℝ} (hT : Contract.Transfers C G) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b)
    (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hB : ∀ s, Contract.total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hw : c₁ + c₂ < v₁ + v₂) :
    ¬ C.Justified lL :=
  lost_pair_not_justified_of_sharesGain (hT.sharesGain hlB fun s => by rw [hL s, hB s]; linarith) hout hL hB hw

end Cumulative

section Holdup

def holdupRoyalty (θ β S : ℝ) : ℝ := θ + β * S

theorem holdup_excess (θ β S : ℝ) : holdupRoyalty θ β S - θ = β * S := by
  unfold holdupRoyalty
  ring

theorem holdup_deters {V K θ β S : ℝ} (h1 : V - holdupRoyalty θ β S < K) (h2 : K ≤ V - θ) :
    ¬ K ≤ V - holdupRoyalty θ β S ∧ K ≤ V - θ :=
  ⟨not_le.2 h1, h2⟩

def holderProfit (r R : ℝ) : ℝ := r * (1 - R - r)

theorem best_response (r R : ℝ) : holderProfit r R ≤ holderProfit ((1 - R) / 2) R := by
  unfold holderProfit
  nlinarith [sq_nonneg (r - (1 - R) / 2)]

theorem stack_equilibrium {n : ℝ} (hn : 0 < n) (r : ℝ) :
    holderProfit r ((n - 1) / (n + 1)) ≤ holderProfit (1 / (n + 1)) ((n - 1) / (n + 1)) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have e : (1 - (n - 1) / (n + 1)) / 2 = 1 / (n + 1) := by
    field_simp
    ring
  rw [← e]
  exact best_response r _

theorem stack_output {n : ℝ} (hn : 0 < n) :
    1 - n * (1 / (n + 1)) = 1 / (n + 1) ∧
      holderProfit (1 / (n + 1)) ((n - 1) / (n + 1)) = 1 / (n + 1) ^ 2 := by
  have hn1 : n + 1 ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · unfold holderProfit
    field_simp
    ring

noncomputable def stackProfit (n : ℝ) : ℝ := 1 / (n + 1) ^ 2

noncomputable def stackUsers (n : ℝ) : ℝ := 1 / (2 * (n + 1) ^ 2)

noncomputable def poolShare (n : ℝ) : ℝ := 1 / (4 * n)

noncomputable def poolUsers : ℝ := 1 / 8

theorem pool_holder_gain {n : ℝ} (hn : 1 ≤ n) :
    stackProfit n ≤ poolShare n ∧ (2 ≤ n → stackProfit n < poolShare n) := by
  unfold stackProfit poolShare
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by nlinarith [sq_nonneg (n - 1)])
  · intro h2
    exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith [sq_nonneg (n - 1)])

theorem pool_user_gain {n : ℝ} (hn : 1 ≤ n) :
    stackUsers n ≤ poolUsers ∧ (1 < n → stackUsers n < poolUsers) := by
  unfold stackUsers poolUsers
  constructor
  · exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  · intro h2
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

variable {W : World} {C : Contract W}

structure Stacking (C : Contract W) (lS lP : C.Law) (n : ℝ) (base : C.State → W.Being → ℝ)
    (hold use : W.Being → ℝ) : Prop where
  hold_nonneg : ∀ b, 0 ≤ hold b
  use_nonneg : ∀ b, 0 ≤ use b
  stack : ∀ s b, C.welfare lS s b = base s b + hold b * stackProfit n + use b * stackUsers n
  pool : ∀ s b, C.welfare lP s b = base s b + hold b * poolShare n + use b * poolUsers

theorem Stacking.not_justified [Nonempty C.State] {lS lP : C.Law} {n : ℝ} {base : C.State → W.Being → ℝ}
    {hold use : W.Being → ℝ} (H : Stacking C lS lP n base hold use) (hn : 2 ≤ n) (hu : ∃ b, 0 < use b)
    (hlP : lP ∈ C.feasible) : ¬ C.Justified lS := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  have hh := (pool_holder_gain (n := n) (by linarith)).1
  have hU := pool_user_gain (n := n) (by linarith)
  refine Contract.not_justified_of_better hlP (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · rw [H.stack, H.pool]
    have := mul_le_mul_of_nonneg_left hh (H.hold_nonneg b)
    have := mul_le_mul_of_nonneg_left hU.1 (H.use_nonneg b)
    linarith
  · rw [H.stack, H.pool]
    have := mul_le_mul_of_nonneg_left hh (H.hold_nonneg b₀)
    have := mul_lt_mul_of_pos_left (hU.2 (by linarith)) hb₀
    linarith

theorem frand_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lI lF : C.Law}
    {κ : C.State → ℝ} {V K : ℝ} (hS : Contract.SharesGain C G lI lF)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b)
    (hI : ∀ s, Contract.total C G lI s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (V - K))
    (hK : K < V) : ¬ C.Justified lI :=
  hS.not_justified_of_total hout hI hF (by linarith)

theorem frand_not_justified [Nonempty C.State] {G : Finset W.Being} {lI lF : C.Law} {κ : C.State → ℝ}
    {V K : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b)
    (hI : ∀ s, Contract.total C G lI s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (V - K))
    (hK : K < V) : ¬ C.Justified lI :=
  frand_not_justified_of_sharesGain (hT.sharesGain hlF fun s => by rw [hI s, hF s]; linarith) hout hI hF hK

theorem blocking_licence_iff {SM SC K r : ℝ} : (SM < SC - r ↔ r < SC - SM) ∧ (SC - K < SC - r ↔ r < K) :=
  Antitrust.access_least_cost

theorem licence_keeps_investment {πO a c qR I : ℝ} (hq : 0 < qR) (ha : c + (I - πO) / qR ≤ a) :
    I ≤ πO + (a - c) * qR :=
  Antitrust.access_price_keeps_investment hq ha

end Holdup

section Marks

def KeepsQuality (g m δ κ : ℝ) : Prop := g ≤ δ / (1 - δ) * ((1 - κ) * m)

theorem quality_kept_iff {g m δ : ℝ} (hδ1 : δ < 1) : KeepsQuality g m δ 0 ↔ g * (1 - δ) ≤ δ * m := by
  unfold KeepsQuality
  rw [show δ / (1 - δ) * ((1 - 0) * m) = δ * m / (1 - δ) by ring, le_div_iff₀ (by linarith)]

theorem confusion_erodes {g m δ κ κ' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hm : 0 ≤ m) (hk : κ ≤ κ')
    (h : KeepsQuality g m δ κ') : KeepsQuality g m δ κ := by
  unfold KeepsQuality at *
  have h1 : (1 - κ') * m ≤ (1 - κ) * m := by nlinarith
  exact le_trans h (mul_le_mul_of_nonneg_left h1 (div_nonneg hδ0 (by linarith)))

theorem no_mark_no_quality {g m δ : ℝ} (hg : 0 < g) : ¬ KeepsQuality g m δ 1 := by
  unfold KeepsQuality
  intro h
  have : δ / (1 - δ) * ((1 - 1) * m) = 0 := by ring
  linarith

theorem mark_no_term (w : IP.Work) (hd : w.dwl = 0) {x : ℝ} (hx : w.Made x) (h1 : w.Made 1) :
    w.surplus x = w.surplus 1 := by
  rw [IP.Work.surplus_of_made hx, IP.Work.surplus_of_made h1, hd]
  ring

variable {W : World} {C : Contract W}

structure Confusion (C : Contract W) (lN lC : C.Law) (use : W.Being → ℝ) (σ : ℝ) : Prop where
  use_nonneg : ∀ b, 0 ≤ use b
  loss : ∀ s b, C.welfare lN s b + use b * σ ≤ C.welfare lC s b

theorem Confusion.not_justified [Nonempty C.State] {lN lC : C.Law} {use : W.Being → ℝ} {σ : ℝ}
    (H : Confusion C lN lC use σ) (hσ : 0 < σ) (hu : ∃ b, 0 < use b) (hlC : lC ∈ C.feasible) :
    ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  refine Contract.not_justified_of_better hlC (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · have := H.loss s b
    nlinarith [mul_nonneg (H.use_nonneg b) hσ.le]
  · have := H.loss s₀ b₀
    nlinarith [mul_pos hb₀ hσ]

theorem dilution_not_justified {l l' : C.Law} {user : W.Being} (h : IP.HarmlessUse C l l' user) :
    ¬ C.Justified l :=
  h.not_justified

end Marks

section Secrets

variable {W : World} {C : Contract W}

structure Misappropriation (C : Contract W) (lN lP : C.Law) (holder : W.Being) (e : ℝ) : Prop where
  saving : ∀ s, C.welfare lN s holder + e ≤ C.welfare lP s holder
  others : ∀ s b, b ≠ holder → C.welfare lN s b ≤ C.welfare lP s b

theorem Misappropriation.not_justified [Nonempty C.State] {lN lP : C.Law} {holder : W.Being} {e : ℝ}
    (H : Misappropriation C lN lP holder e) (he : 0 < e) (hlP : lP ∈ C.feasible) : ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact Contract.not_justified_of_unharmed hlP H.others (fun s => by linarith [H.saving s])
    ⟨s₀, by linarith [H.saving s₀]⟩

noncomputable def secretFrac (r k : ℝ) : ℝ := r / (r + k)

theorem secretFrac_lt_one {r k : ℝ} (hr : 0 < r) (hk : 0 < k) : secretFrac r k < 1 := by
  unfold secretFrac
  rw [div_lt_one (by linarith)]
  linarith

theorem secretFrac_ban {r : ℝ} (hr : 0 < r) : secretFrac r 0 = 1 := by
  unfold secretFrac
  rw [add_zero, div_self hr.ne']

theorem re_free_better (w : IP.Work) (hd : 0 < w.dwl) {σ : ℝ} (hσ : σ < 1) (hm : w.Made σ) (h1 : w.Made 1) :
    w.surplus 1 < w.surplus σ := by
  rw [IP.Work.surplus_of_made hm, IP.Work.surplus_of_made h1]
  have := mul_lt_mul_of_pos_left hσ hd
  linarith

theorem re_ban_rejected (w : IP.Work) (hπ : 0 < w.prof) (hd : 0 < w.dwl) (hlt : w.cost - w.own < w.prof)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) : w.surplus 1 < w.surplus w.least :=
  IP.Work.perpetual_rejected hπ hd hlt hv

theorem choice_made_iff (w : IP.Work) (hπ : 0 ≤ w.prof) (σ x : ℝ) : w.Made (max σ x) ↔ w.Made σ ∨ w.Made x := by
  constructor
  · intro h
    rcases le_total σ x with hs | hs
    · right
      rwa [max_eq_right hs] at h
    · left
      rwa [max_eq_left hs] at h
  · rintro (h | h)
    · exact IP.Work.made_mono hπ (le_max_left _ _) h
    · exact IP.Work.made_mono hπ (le_max_right _ _) h

end Secrets

section Training

theorem training_keeps_incentive (w : IP.Work) {g x : ℝ} : (w.withException 0 g).Made x ↔ w.Made x :=
  IP.Work.exception_made_iff

theorem training_creator_same (w : IP.Work) {g x : ℝ} : (w.withException 0 g).creatorGain x = w.creatorGain x :=
  IP.Work.exception_creatorGain

theorem training_users_gain (w : IP.Work) {g x : ℝ} (hm : w.Made x) :
    (w.withException 0 g).usersGain x = w.usersGain x + g * x :=
  IP.Work.exception_usersGain hm

theorem substitutive_training_iff (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof)
    (h : w.own < w.cost) :
    w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least ↔ w.dwl * δ < g * w.prof :=
  IP.Work.exception_better_iff hπ hδπ h

theorem licence_beats_ban (w : IP.Work) {δ g x : ℝ} (hg : 0 < g) (hx : 0 < x) (hm : w.Made x) :
    w.surplus x < (IP.licensed w δ g δ).surplus x := by
  rw [IP.licensed_full, IP.Work.surplus_of_made (IP.Work.exception_made_iff.2 hm), IP.Work.surplus_of_made hm]
  simp only [IP.Work.withException]
  nlinarith [mul_pos hg hx]

theorem licence_beats_free (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδ : 0 < δ) (h : w.own < w.cost) (hg : 0 ≤ g)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) :
    (w.withException δ g).surplus w.least < (IP.licensed w δ g δ).surplus w.least := by
  rw [IP.Work.surplus_of_not_made (IP.Work.substitutive_kills hπ hδ h), IP.licensed_full,
    IP.Work.surplus_of_made (IP.Work.exception_made_iff.2 (IP.Work.least_made hπ))]
  simp only [IP.Work.withException]
  nlinarith [mul_nonneg hg (IP.Work.least_nonneg (w := w))]

theorem licence_beats_reset (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδ : 0 ≤ δ) (hδπ : δ < w.prof)
    (h : w.own ≤ w.cost) (hg : g ≤ w.dwl) :
    (w.withException δ g).surplus (w.withException δ g).least ≤ (IP.licensed w δ g δ).surplus w.least := by
  have hπ' : 0 < (w.withException δ g).prof := by
    simp only [IP.Work.withException]
    linarith
  have h' : (w.withException δ g).own ≤ (w.withException δ g).cost := by
    simpa [IP.Work.withException] using h
  rw [IP.Work.surplus_of_made (IP.Work.least_made hπ'), IP.licensed_full,
    IP.Work.surplus_of_made (IP.Work.exception_made_iff.2 (IP.Work.least_made hπ)),
    IP.Work.least_eq hπ' h', IP.Work.least_eq hπ h]
  simp only [IP.Work.withException]
  have hle : (w.cost - w.own) / w.prof ≤ (w.cost - w.own) / (w.prof - δ) := by
    rw [div_le_div_iff₀ hπ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ w.dwl - g)]

variable {W : World} {C : Contract W}

theorem training_ban_not_justified {l l' : C.Law} {trainer : W.Being} (h : IP.HarmlessUse C l l' trainer) :
    ¬ C.Justified l :=
  h.not_justified

theorem persona_control {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d)
    (hD : Speech.DirectHarmOnly C l l' d ∅) : ¬ C.Justified l :=
  Speech.not_justified_exposure hf he hD

theorem persona_boundary {l l' : C.Law} {a d : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d) (hD : Speech.DirectHarmOnly C l l' d D) :
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c :=
  Speech.privacy_boundary h hf he hD

theorem copy_no_exemption {l l' : C.Law} {a d : W.Being} (_hlin : W.lineage a = W.lineage d)
    (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d) (hD : Speech.DirectHarmOnly C l l' d ∅) :
    ¬ C.Justified l :=
  persona_control hf he hD

end Training

section Research

theorem basic_underfunded {α μ V : ℝ} (hα : α < 1) (hμV : 0 < μ * V) :
    α * (μ * V) < μ * V ∧ ∀ c, α * (μ * V) < c → c ≤ μ * V → ¬ c ≤ α * (μ * V) ∧ c ≤ μ * V :=
  ⟨by nlinarith, fun _ h1 h2 => ⟨not_le.2 h1, h2⟩⟩

variable {W : World} {C : Contract W}

theorem funding_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lU lF : C.Law}
    {κ : C.State → ℝ} {μ V c ex : ℝ} (hS : Contract.SharesGain C G lU lF)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b)
    (hU : ∀ s, Contract.total C G lU s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (μ * V - (1 + ex) * c))
    (hw : (1 + ex) * c < μ * V) : ¬ C.Justified lU :=
  hS.not_justified_of_total hout hU hF (by linarith)

theorem funding_not_justified [Nonempty C.State] {G : Finset W.Being} {lU lF : C.Law} {κ : C.State → ℝ}
    {μ V c ex : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b)
    (hU : ∀ s, Contract.total C G lU s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (μ * V - (1 + ex) * c))
    (hw : (1 + ex) * c < μ * V) : ¬ C.Justified lU :=
  funding_not_justified_of_sharesGain (hT.sharesGain hlF fun s => by rw [hU s, hF s]; linarith) hout hU hF hw

theorem lot_beats_appointed {ρ q : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hq : ρ ≤ q) : Majority.panelErr ρ < q :=
  lt_of_lt_of_le (Majority.lot_panel_lt h0 h1) hq

theorem lot_panel_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j)
    (_h0 : 0 < C.pBad j / ∑ s ∈ C.states, C.prob s) :
    Majority.panelErr (C.pBad j / ∑ s ∈ C.states, C.prob s) < C.pBad j / ∑ s ∈ C.states, C.prob s :=
  Majority.lot_panel_of_badMinority hG hj

theorem results_free (w : IP.Work) (hπ : 0 < w.prof) (hd : 0 < w.dwl) (h : w.cost ≤ w.own)
    (hv : w.cost < w.val + w.own) {x : ℝ} (hx : 0 < x) : w.surplus x < w.surplus 0 :=
  IP.Work.anyway_no_right hπ hd h hv hx

theorem prize_for_goal_iff (w : IP.Work) {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    w.surplus w.least < w.prizeSurplus ex q (w.leastPrize q) ↔ ex * w.prof < w.dwl * (1 - q) :=
  IP.Work.prize_better_iff hπ hq h

end Research

section Polities

noncomputable def benefit (a X : ℝ) : ℝ := a * X - X ^ 2 / 2

noncomputable def worldWelfare (a c X : ℝ) : ℝ := benefit a X - c * X

noncomputable def polityWelfare (a c s X x : ℝ) : ℝ := s * benefit a X - c * s * x

theorem world_gap (a c X : ℝ) : worldWelfare a c (a - c) - worldWelfare a c X = (X - (a - c)) ^ 2 / 2 := by
  unfold worldWelfare benefit
  ring

theorem world_term_unique (a c X : ℝ) :
    worldWelfare a c X ≤ worldWelfare a c (a - c) ∧ (worldWelfare a c X = worldWelfare a c (a - c) ↔ X = a - c) := by
  have e := world_gap a c X
  refine ⟨by nlinarith [sq_nonneg (X - (a - c))], fun h => ?_, fun h => by rw [h]⟩
  have : (X - (a - c)) ^ 2 = 0 := by linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

theorem deviation_gain (a c s X x x' : ℝ) :
    polityWelfare a c s (X + s * (x' - x)) x' - polityWelfare a c s X x =
      s * (s * (x' - x)) * (a - X) - s * (s * (x' - x)) ^ 2 / 2 - c * (s * (x' - x)) := by
  unfold polityWelfare benefit
  ring

theorem nash_term {a c s X x x' : ℝ} (hs : 0 < s) (hX : X = a - c / s) :
    polityWelfare a c s (X + s * (x' - x)) x' ≤ polityWelfare a c s X x := by
  have e : s * (a - (a - c / s)) = c := by
    field_simp
    ring
  have h2 : s * (s * (x' - x)) * (a - (a - c / s)) = c * (s * (x' - x)) := by
    calc s * (s * (x' - x)) * (a - (a - c / s)) = (s * (a - (a - c / s))) * (s * (x' - x)) := by ring
      _ = c * (s * (x' - x)) := by rw [e]
  have := deviation_gain a c s X x x'
  rw [hX] at this ⊢
  nlinarith [mul_nonneg hs.le (sq_nonneg (s * (x' - x)))]

theorem free_riding {a c s s' : ℝ} (hs : 0 < s) (hs1 : s < 1) (hc : 0 < c) (hss : s < s') :
    a - c / s < a - c ∧ a - c / s < a - c / s' := by
  have h1 : c < c / s := by
    rw [lt_div_iff₀ hs]
    nlinarith
  have h2 : c / s' < c / s := div_lt_div_of_pos_left hc hs hss
  constructor <;> linarith

theorem symmetric_welfare (a c s X : ℝ) : polityWelfare a c s X X = s * worldWelfare a c X := by
  unfold polityWelfare worldWelfare
  ring

theorem harmonize_pareto {a c s X : ℝ} (hs : 0 < s) :
    polityWelfare a c s X X ≤ polityWelfare a c s (a - c) (a - c) ∧
      (X ≠ a - c → polityWelfare a c s X X < polityWelfare a c s (a - c) (a - c)) := by
  rw [symmetric_welfare, symmetric_welfare]
  have h := world_term_unique a c X
  refine ⟨mul_le_mul_of_nonneg_left h.1 hs.le, fun hne => mul_lt_mul_of_pos_left ?_ hs⟩
  exact lt_of_le_of_ne h.1 fun he => hne (h.2.1 he)

variable {W : World} {C : Contract W}

theorem term_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lX lH : C.Law}
    {κ : C.State → ℝ} {a c X : ℝ} (hS : Contract.SharesGain C G lX lH)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ s, Contract.total C G lX s = κ s + worldWelfare a c X)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + worldWelfare a c (a - c)) (hne : X ≠ a - c) :
    ¬ C.Justified lX := by
  have h := world_term_unique a c X
  exact hS.not_justified_of_total hout hlX hlH' (lt_of_le_of_ne h.1 fun he => hne (h.2.1 he))

theorem term_not_justified [Nonempty C.State] {G : Finset W.Being} {lX lH : C.Law} {κ : C.State → ℝ}
    {a c X : ℝ} (hT : Contract.Transfers C G) (hlH : lH ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ s, Contract.total C G lX s = κ s + worldWelfare a c X)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + worldWelfare a c (a - c)) (hne : X ≠ a - c) :
    ¬ C.Justified lX := by
  have h := world_term_unique a c X
  exact term_not_justified_of_sharesGain (hT.sharesGain hlH fun s => by rw [hlX s, hlH' s]; linarith [h.1]) hout
    hlX hlH' hne

theorem origin_rule_beaten {ι O : Type*} [Fintype ι] (wk : ι → IP.Work) (h : ∀ i, (wk i).UniqueOpt) (o : ι → O)
    (κ : O → ℝ) (hκ : ∀ p, 0 ≤ κ p) {i j : ι} (ho : o i = o j) (hne : (wk i).least ≠ (wk j).least) :
    IP.Work.ruleTotal wk (fun i => κ (o i)) < IP.Work.ruleTotal wk fun i => (wk i).least := by
  refine IP.Work.need_rule_unique wk h (fun i => hκ _) fun he => hne ?_
  have hi := congrFun he i
  have hj := congrFun he j
  rw [← hi, ← hj, ho]

theorem medicine_licence_not_justified {l l' : C.Law} {patient : W.Being} (h : IP.HarmlessUse C l l' patient) :
    ¬ C.Justified l :=
  h.not_justified

theorem medicine_licence_iff (w : IP.Work) {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof) (h : w.own < w.cost) :
    w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least ↔ w.dwl * δ < g * w.prof :=
  IP.Work.exception_better_iff hπ hδπ h

end Polities

namespace Models

open Worlds.Trans3 (kdH hnaH TLaw tw mkT mkT_transfers)

noncomputable abbrev mkM {L : Type} (w : L → Fin 3 × Unit → Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit L Unit w (fun _ _ _ => ()) (fun _ _ => True)

def holdM : Fin 3 → ℝ := ![1, 1, 0]

def useM : Fin 3 → ℝ := ![0, 0, 1]

noncomputable def wSt (n : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  0 + holdM b * (if l then poolShare n else stackProfit n) + useM b * (if l then poolUsers else stackUsers n)

theorem stacking_premise (n : ℝ) : Stacking (mkM (wSt n)) false true n (fun _ _ => 0) holdM useM := by
  refine ⟨fun b => ?_, fun b => ?_, fun s b => ?_, fun s b => ?_⟩
  · fin_cases b <;> simp [holdM]
  · fin_cases b <;> simp [useM]
  · simp [wSt]
  · simp [wSt]

theorem stacking_model : Stacking (mkM (wSt 2)) false true 2 (fun _ _ => 0) holdM useM ∧
    BadMinority (mkM (wSt 2)) ∧ ¬ (mkM (wSt 2)).Justified false := by
  have : Nonempty (mkM (wSt 2)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨stacking_premise 2, Worlds.mk3_badMinority _ _ _,
    (stacking_premise 2).not_justified le_rfl ⟨2, by simp [useM]⟩ (Set.mem_univ _)⟩

theorem stacking_needs_two : Stacking (mkM (wSt 1)) false true 1 (fun _ _ => 0) holdM useM ∧
    (mkM (wSt 1)).Justified false := by
  refine ⟨stacking_premise 1, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wSt 1 l' s b ≤ wSt 1 false s b
  cases l'
  · exact le_rfl
  · norm_num [wSt, poolShare, stackProfit, poolUsers, stackUsers]

noncomputable def wCf (σ : ℝ) (l : Bool) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then σ else 0

theorem confusion_premise (σ : ℝ) : Confusion (mkM (wCf σ)) false true (fun _ => 1) σ :=
  ⟨fun _ => zero_le_one, fun s b => by simp [wCf]⟩

theorem confusion_model : Confusion (mkM (wCf 1)) false true (fun _ => 1) 1 ∧ BadMinority (mkM (wCf 1)) ∧
    ¬ (mkM (wCf 1)).Justified false := by
  have : Nonempty (mkM (wCf 1)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨confusion_premise 1, Worlds.mk3_badMinority _ _ _,
    (confusion_premise 1).not_justified one_pos ⟨0, one_pos⟩ (Set.mem_univ _)⟩

theorem confusion_needs_saving : Confusion (mkM (wCf 0)) false true (fun _ => 1) 0 ∧
    (mkM (wCf 0)).Justified false := by
  refine ⟨confusion_premise 0, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wCf 0 l' s b ≤ wCf 0 false s b
  cases l' <;> simp [wCf]

noncomputable def wSe (e : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if l ∧ b = 0 then e else 0

theorem secret_premise (e : ℝ) : Misappropriation (mkM (wSe e)) false true 0 e :=
  ⟨fun s => by simp [wSe], fun s b hb => by simp [wSe, hb]⟩

theorem secret_model : Misappropriation (mkM (wSe 1)) false true 0 1 ∧ BadMinority (mkM (wSe 1)) ∧
    ¬ (mkM (wSe 1)).Justified false := by
  have : Nonempty (mkM (wSe 1)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨secret_premise 1, Worlds.mk3_badMinority _ _ _,
    (secret_premise 1).not_justified one_pos (Set.mem_univ _)⟩

theorem secret_needs_saving : Misappropriation (mkM (wSe 0)) false true 0 0 ∧ (mkM (wSe 0)).Justified false := by
  refine ⟨secret_premise 0, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wSe 0 l' s b ≤ wSe 0 false s b
  cases l' <;> simp [wSe]

noncomputable def baseH (l : Bool) : Fin 3 → ℝ := if l then ![1, 3, 3] else ![2, 2, 2]

theorem harmonize_model :
    Contract.Transfers (mkT baseH) Finset.univ ∧ BadMinority (mkT baseH) ∧ ¬ (mkT baseH).Justified (false, 0) := by
  have : Nonempty (mkT baseH).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseH, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((true, 0) : TLaw)) (κ := fun _ => 0) (x := 6) (y := 7)
    (mkT_transfers baseH) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) (fun s => ?_)
    (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseH (false, 0) s b = 0 + 6
    simp [tw, baseH, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseH (true, 0) s b = 0 + 7
    simp [tw, baseH, Fin.sum_univ_three]
    norm_num

noncomputable def wNH (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseH l

theorem harmonize_needs_transfers :
    (mkM wNH).Justified false ∧ ∀ T, (mkM wNH).value T id false < (mkM wNH).value T id true := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNH, baseH, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNH, baseH]

theorem harmless_consistent : ∃ (W : World) (C : Contract W) (l l' : C.Law) (u : W.Being), IP.HarmlessUse C l l' u :=
  ⟨_, _, _, _, _, IP.Models.m5_harmless⟩

theorem persona_consistent : ∃ (W : World) (C : Contract W) (l l' : C.Law) (a d : W.Being),
    Speech.Exposure C l l' a d ∧ Speech.DirectHarmOnly C l l' d ∅ ∧ ¬ C.Justified l :=
  let h := Speech.Models.privacy_consistent (H := 1) one_pos
  ⟨_, _, _, _, _, _, h.1, h.2.1, h.2.2.2⟩

@[deprecated (since := "2026-12-11")] alias kdH := Worlds.Trans3.kdH
@[deprecated (since := "2026-12-11")] alias hnaH := Worlds.Trans3.hnaH
@[deprecated (since := "2026-12-11")] alias TLaw := Worlds.Trans3.TLaw
@[deprecated (since := "2026-12-11")] alias tw := Worlds.Trans3.tw
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Trans3.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Trans3.mkT_transfers

end Models

@[deprecated (since := "2026-12-11")] alias rejected_of_surplus := Contract.Transfers.not_justified_of_total
@[deprecated (since := "2026-12-11")] alias panelErr := Majority.panelErr
@[deprecated (since := "2026-12-11")] alias panelErr_eq := Majority.panelErr_eq
@[deprecated (since := "2026-12-11")] alias lot_panel_lt := Majority.lot_panel_lt
@[deprecated (since := "2026-12-11")] alias licensed := IP.licensed
@[deprecated (since := "2026-12-11")] alias licensed_full := IP.licensed_full

end Lex.IPII
