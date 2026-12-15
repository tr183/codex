import Lex.Regulation
import Lex.Antitrust
import Lex.Space
import Lex.SharesGain

open Finset Filter

namespace Lex.Intermediaries

section Liability

def immW (q v H : ℝ) : ℝ := (1 - q) * v - q * H

def ntW (q v H ν φ κ c : ℝ) : ℝ := (1 - q) * v * (1 - φ * (1 - κ)) - q * H * (1 - ν) - c

noncomputable def strictW (α q v H : ℝ) : ℝ := if q * H ≤ α * ((1 - q) * v) then immW q v H else 0

def monW (q v H d f m : ℝ) : ℝ := (1 - q) * v * (1 - f) - q * H * (1 - d) - m

theorem nt_sub_imm (q v H ν φ κ c : ℝ) :
    ntW q v H ν φ κ c - immW q v H = q * H * ν - (1 - q) * v * φ * (1 - κ) - c := by
  unfold ntW immW; ring

theorem nt_beats_immunity_iff (q v H ν φ κ c : ℝ) :
    immW q v H < ntW q v H ν φ κ c ↔ (1 - q) * v * φ * (1 - κ) + c < q * H * ν := by
  have h := nt_sub_imm q v H ν φ κ c
  constructor <;> intro h' <;> linarith

theorem nt_full_counter (q v H ν φ c : ℝ) : ntW q v H ν φ 1 c = (1 - q) * v - q * H * (1 - ν) - c := by
  unfold ntW; ring

theorem nt_mono_counter {q v H ν φ κ κ' c : ℝ} (h0 : 0 ≤ (1 - q) * v * φ) (hκ : κ ≤ κ') :
    ntW q v H ν φ κ c ≤ ntW q v H ν φ κ' c := by
  have e : ntW q v H ν φ κ' c - ntW q v H ν φ κ c = (1 - q) * v * φ * (κ' - κ) := by unfold ntW; ring
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hκ)]

theorem nt_anti_false {q v H ν φ φ' κ c : ℝ} (h0 : 0 ≤ (1 - q) * v) (hκ : κ ≤ 1) (hφ : φ ≤ φ') :
    ntW q v H ν φ' κ c ≤ ntW q v H ν φ κ c := by
  have e : ntW q v H ν φ κ c - ntW q v H ν φ' κ c = (1 - q) * v * ((φ' - φ) * (1 - κ)) := by unfold ntW; ring
  have : 0 ≤ (φ' - φ) * (1 - κ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg h0 this]

theorem immunity_underremoves {q v H : ℝ} (h : (1 - q) * v < q * H) : immW q v H < 0 := by
  unfold immW; linarith

theorem strict_removes {α q v H : ℝ} (h : α * ((1 - q) * v) < q * H) : strictW α q v H = 0 := by
  unfold strictW; simp only [not_le.2 h, ↓reduceIte]

theorem collateral_censorship {α q v H : ℝ} (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) :
    strictW α q v H < immW q v H := by
  rw [strict_removes h1]; unfold immW; linarith

theorem collateral_band_nonempty {α q v : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : 0 < q) (hv : 0 < (1 - q) * v) :
    ∃ H, α * ((1 - q) * v) < q * H ∧ q * H < (1 - q) * v := by
  have e : q * ((1 + α) * ((1 - q) * v) / (2 * q)) = (1 + α) * ((1 - q) * v) / 2 := by
    field_simp
  refine ⟨(1 + α) * ((1 - q) * v) / (2 * q), ?_, ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem strict_no_collateral (q v H : ℝ) :
    (strictW 1 q v H = immW q v H ∧ 0 ≤ immW q v H) ∨ (strictW 1 q v H = 0 ∧ immW q v H < 0) := by
  unfold strictW immW
  by_cases h : q * H ≤ 1 * ((1 - q) * v)
  · left; simp only [h, ↓reduceIte]; exact ⟨trivial, by linarith⟩
  · right; simp only [h, ↓reduceIte]; exact ⟨trivial, by linarith⟩

variable {W : World} {C : Contract W}

theorem strict_host_removes {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {carry remove : C.Action} {κ : ℝ} (hκ : 0 < κ)
    (h : C.payoffIf l s o remove = C.payoffIf l s o carry + κ) : C.act l s o ≠ carry :=
  Contract.act_ne_of_lt ho hs (a' := remove) (by linarith)

theorem monitoring_worth_iff (q v H d f m : ℝ) :
    immW q v H < monW q v H d f m ↔ m + (1 - q) * v * f < q * H * d := by
  have e : monW q v H d f m - immW q v H = q * H * d - (1 - q) * v * f - m := by unfold monW immW; ring
  constructor <;> intro h <;> linarith

theorem monitoring_not_worth_of_rare {q v H d f m : ℝ} (hr : q * H * d ≤ m) (hf : 0 ≤ (1 - q) * v * f) :
    monW q v H d f m ≤ immW q v H := by
  have e : monW q v H d f m - immW q v H = q * H * d - (1 - q) * v * f - m := by unfold monW immW; ring
  linarith

theorem monitoring_of_known (v H d f m : ℝ) : immW 1 v H < monW 1 v H d f m ↔ m < H * d := by
  rw [monitoring_worth_iff]; constructor <;> intro h <;> nlinarith

def Deters (g π S A : ℝ) : Prop := g ≤ π * min S A

theorem anonymous_undeterred {g S A : ℝ} (hg : 0 < g) : ¬ Deters g 0 S A := by
  unfold Deters; simp; linarith

theorem judgmentProof_undeterred {g π S A : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hA0 : 0 ≤ A) (hA : A < g) :
    ¬ Deters g π S A := by
  unfold Deters
  have h1 : min S A ≤ A := min_le_right _ _
  intro h
  rcases le_total 0 (min S A) with h0 | h0
  · nlinarith [mul_le_mul_of_nonneg_left h1 hπ0, mul_le_of_le_one_left hA0 hπ1]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hπ0 h0]

theorem disclosure_deters {g S A : ℝ} (hS : g ≤ S) (hA : g ≤ A) : Deters g 1 S A := by
  unfold Deters; rw [one_mul]; exact le_min hS hA

theorem one_rule_for_all_labels (a b : ℝ) : a + b ≤ 2 * max a b := by
  have := le_max_left a b; have := le_max_right a b; linarith

theorem immunity_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lI lN : C.Law} {x n q v H ν φ κ c : ℝ} (hS : Contract.SharesGain C G lI lN)
    (hI : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) (hn : 0 < n)
    (hlt : (1 - q) * v * φ * (1 - κ) + c < q * H * ν) : ¬ C.Justified lI :=
  hS.not_justified_of_per_item hI hNS hout hn ((nt_beats_immunity_iff _ _ _ _ _ _ _).2 hlt)

theorem immunity_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c : ℝ} (hT : Contract.Transfers C G) (hN : lN ∈ C.feasible)
    (hI : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) (hn : 0 < n)
    (hlt : (1 - q) * v * φ * (1 - κ) + c < q * H * ν) : ¬ C.Justified lI := by
  have hw := (nt_beats_immunity_iff _ _ _ _ _ _ _).2 hlt
  exact immunity_not_justified_of_sharesGain
    (hT.sharesGain hN (Contract.Surplus.toWaste hI hNS hout (by nlinarith)).le) hI hNS hout hn hlt

theorem nt_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lI lN : C.Law} {x n q v H ν φ κ c : ℝ} (hS : Contract.SharesGain C G lN lI)
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lI s b) (hn : 0 < n)
    (hlt : q * H * ν < (1 - q) * v * φ * (1 - κ) + c) : ¬ C.Justified lN := by
  refine hS.not_justified_of_per_item hNS hIS hout hn ?_
  have h := nt_sub_imm q v H ν φ κ c
  linarith

theorem nt_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c : ℝ} (hT : Contract.Transfers C G) (hI : lI ∈ C.feasible)
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lI s b) (hn : 0 < n)
    (hlt : q * H * ν < (1 - q) * v * φ * (1 - κ) + c) : ¬ C.Justified lN := by
  have h := nt_sub_imm q v H ν φ κ c
  have hw : ntW q v H ν φ κ c < immW q v H := by linarith
  exact nt_not_justified_of_sharesGain
    (hT.sharesGain hI (Contract.Surplus.toWaste hNS hIS hout (by nlinarith)).le) hNS hIS hout hn hlt

theorem strict_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lI : C.Law} {x n α q v H : ℝ} (hS : Contract.SharesGain C G lS lI)
    (hSS : Contract.Surplus C G k0 lS (x + n * strictW α q v H))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) (hn : 0 < n)
    (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) : ¬ C.Justified lS :=
  hS.not_justified_of_per_item hSS hIS hout hn (collateral_censorship h1 h2)

theorem strict_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lI : C.Law}
    {x n α q v H : ℝ} (hT : Contract.Transfers C G) (hI : lI ∈ C.feasible)
    (hSS : Contract.Surplus C G k0 lS (x + n * strictW α q v H))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) (hn : 0 < n)
    (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) : ¬ C.Justified lS := by
  have hw := collateral_censorship h1 h2
  exact strict_not_justified_of_sharesGain
    (hT.sharesGain hI (Contract.Surplus.toWaste hSS hIS hout (by nlinarith)).le) hSS hIS hout hn h1 h2

end Liability

section Moderation

def removalLoss (vOn vOut : ℝ) : ℝ := vOn - vOut

theorem removal_loss_le_switch {vOn vOut s : ℝ} (h : vOn - s ≤ vOut) : removalLoss vOn vOut ≤ s := by
  unfold removalLoss; linarith

theorem interop_lowers_loss {vOn vOut vOut' : ℝ} (h : vOut ≤ vOut') :
    removalLoss vOn vOut' ≤ removalLoss vOn vOut := by
  unfold removalLoss; linarith

theorem appeal_owed_iff (e₀ e₁ vOn vOut h : ℝ) :
    Courts.mathewsLoss e₁ (removalLoss vOn vOut) h < Courts.mathewsLoss e₀ (removalLoss vOn vOut) 0 ↔
      h < (e₀ - e₁) * removalLoss vOn vOut :=
  Courts.mathews_iff e₀ e₁ _ h

theorem appeal_owed_mono {e₀ e₁ L L' h : ℝ} (he : e₁ ≤ e₀) (hL : L ≤ L') (hh : h < (e₀ - e₁) * L) :
    h < (e₀ - e₁) * L' :=
  Courts.mathews_mono_stake he hL hh

theorem appeal_not_owed_of_competition {e₀ e₁ L s h : ℝ} (he : e₁ ≤ e₀) (hL : L ≤ s) (hh : (e₀ - e₁) * s ≤ h) :
    ¬ h < (e₀ - e₁) * L := by
  have := mul_le_mul_of_nonneg_left hL (sub_nonneg.2 he)
  intro h'; linarith

theorem reasons_raise_appeal {e r e' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) :
    Courts.drop (Courts.errAfter e 0 e') 0 < Courts.drop (Courts.errAfter e r e') 0 :=
  Regulation.record_raises_review he0 he1 hr

theorem independent_appeal_better {p ε r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hε : ε < 1) :
    Regulation.indepRate p ε r < Regulation.sameRate p ε r :=
  Regulation.indep_lt_same hp0 hp1 hr hε

variable {W : World} {C : Contract W}

theorem appeal_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hlt : R.burden < (e₀ - e₁) * R.stake case) : C.Superior l' l :=
  Regulation.hearing_superior R hp hc h he hlt

theorem mustcarry_rejected_of_competition {L s u : ℝ} (hL : L ≤ s) (hs : s < u) : L < u := by linarith

theorem interop_beats_mustcarry {sI s k u : ℝ} (hs : sI ≤ s) (h : s + k < u) : sI + k < u := by linarith

theorem mustcarry_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lMC lF : C.Law} {x u L : ℝ} (hS : Contract.SharesGain C G lMC lF)
    (hMC : Contract.Surplus C G k0 lMC (x - u)) (hFS : Contract.Surplus C G k0 lF (x - L))
    (hout : ∀ s b, b ∉ G → C.welfare lMC s b ≤ C.welfare lF s b) (hlt : L < u) : ¬ C.Justified lMC :=
  hS.not_justified_of_loss hMC hFS hout hlt

theorem mustcarry_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lMC lF : C.Law}
    {x u L : ℝ} (hT : Contract.Transfers C G) (hF : lF ∈ C.feasible)
    (hMC : Contract.Surplus C G k0 lMC (x - u)) (hFS : Contract.Surplus C G k0 lF (x - L))
    (hout : ∀ s b, b ∉ G → C.welfare lMC s b ≤ C.welfare lF s b) (hlt : L < u) : ¬ C.Justified lMC :=
  mustcarry_not_justified_of_sharesGain (hT.sharesGain hF (Contract.Surplus.toWaste hMC hFS hout (by linarith)).le)
    hMC hFS hout hlt

theorem moderation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lMC : C.Law} {x u L : ℝ} (hS : Contract.SharesGain C G lF lMC)
    (hFS : Contract.Surplus C G k0 lF (x - L)) (hMC : Contract.Surplus C G k0 lMC (x - u))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lMC s b) (hlt : u < L) : ¬ C.Justified lF :=
  hS.not_justified_of_loss hFS hMC hout hlt

theorem moderation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lMC : C.Law}
    {x u L : ℝ} (hT : Contract.Transfers C G) (hMCf : lMC ∈ C.feasible)
    (hFS : Contract.Surplus C G k0 lF (x - L)) (hMC : Contract.Surplus C G k0 lMC (x - u))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lMC s b) (hlt : u < L) : ¬ C.Justified lF :=
  moderation_not_justified_of_sharesGain (hT.sharesGain hMCf (Contract.Surplus.toWaste hFS hMC hout (by linarith)).le)
    hFS hMC hout hlt

theorem choice_of_feed (a b : ℝ) : a ≤ max a b := le_max_left a b

theorem choice_of_feed_strict {a b : ℝ} (h : a < b) : a < max a b := lt_of_lt_of_le h (le_max_right a b)

end Moderation

section Spectrum

theorem lottery_le_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) :
    (∑ i ∈ s, v i) / s.card ≤ s.sup' hs v := by
  have h := Finset.sum_le_card_nsmul s v (s.sup' hs v) (fun i hi => Finset.le_sup' v hi)
  rw [nsmul_eq_mul] at h
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ hc]; linarith

theorem lottery_lt_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ)
    (h : ∃ i ∈ s, v i < s.sup' hs v) : (∑ i ∈ s, v i) / s.card < s.sup' hs v := by
  have hlt : ∑ i ∈ s, v i < ∑ _i ∈ s, s.sup' hs v :=
    Finset.sum_lt_sum (fun i hi => Finset.le_sup' v hi) h
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_lt_iff₀ hc]; linarith

noncomputable def resaleLoss (vmax vw t : ℝ) : ℝ := min (vmax - vw) t

theorem resale_loss_nonneg {vmax vw t : ℝ} (hv : vw ≤ vmax) (ht : 0 ≤ t) : 0 ≤ resaleLoss vmax vw t :=
  le_min (by linarith) ht

theorem resale_loss_zero_of_free {vmax vw : ℝ} (hv : vw ≤ vmax) : resaleLoss vmax vw 0 = 0 :=
  min_eq_right (by linarith)

theorem resale_loss_pos {vmax vw t : ℝ} (hv : vw < vmax) (ht : 0 < t) : 0 < resaleLoss vmax vw t :=
  lt_min (by linarith) ht

def congestion (γ : ℝ) (n : ℕ) : ℝ := γ * n * (n - 1)

theorem commons_better_iff (b γ K : ℝ) (n : ℕ) :
    (n : ℝ) * b - K < n * b - congestion γ n ↔ congestion γ n < K := by
  constructor <;> intro h <;> linarith

theorem commons_of_light_use {γ K : ℝ} {n : ℕ} (hn : n ≤ 1) (hK : 0 < K) : congestion γ n < K := by
  unfold congestion
  interval_cases n <;> simp <;> linarith

theorem licence_eventually {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K < congestion γ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K / γ + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hKγ : K / γ * γ = K := div_mul_cancel₀ K hγ.ne'
  have h0 : 0 ≤ K / γ := div_nonneg hK hγ.le
  have h1 : K / γ < (n : ℝ) - 1 := by linarith
  unfold congestion
  have h2 : (n : ℝ) - 1 ≤ n * (n - 1) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h1 hγ, mul_le_mul_of_nonneg_left h2 hγ.le]

variable {W : World} {C : Contract W}

theorem lottery_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lL lA : C.Law} {x mean vmax e : ℝ} (hS : Contract.SharesGain C G lL lA)
    (hLS : Contract.Surplus C G k0 lL (x + mean)) (hAS : Contract.Surplus C G k0 lA (x + (vmax - e)))
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b) (hlt : e < vmax - mean) : ¬ C.Justified lL :=
  hS.not_justified_of_surplus hLS hAS hout (by linarith)

theorem lottery_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lL lA : C.Law}
    {x mean vmax e : ℝ} (hT : Contract.Transfers C G) (hA : lA ∈ C.feasible)
    (hLS : Contract.Surplus C G k0 lL (x + mean)) (hAS : Contract.Surplus C G k0 lA (x + (vmax - e)))
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b) (hlt : e < vmax - mean) : ¬ C.Justified lL :=
  lottery_not_justified_of_sharesGain (hT.sharesGain hA (Contract.Surplus.toWaste hLS hAS hout (by linarith)).le)
    hLS hAS hout hlt

end Spectrum

section Neutrality

noncomputable def fifoCost (c₁ c₂ : ℝ) : ℝ := (c₁ + 2 * c₂) / 2 + (c₂ + 2 * c₁) / 2

def prioCost (c₁ c₂ : ℝ) : ℝ := c₁ + 2 * c₂

theorem priority_saves (c₁ c₂ : ℝ) : fifoCost c₁ c₂ - prioCost c₁ c₂ = (c₁ - c₂) / 2 := by
  unfold fifoCost prioCost; ring

theorem priority_strict {c₁ c₂ : ℝ} (h : c₂ < c₁) : prioCost c₁ c₂ < fifoCost c₁ c₂ := by
  have := priority_saves c₁ c₂; linarith

theorem priority_needed (c : ℝ) : prioCost c c = fifoCost c c := by
  unfold fifoCost prioCost; ring

def prioPrice (c d₀ d₁ : ℝ) : ℝ := c * (d₀ - d₁)

theorem degrade_pays {c d₀ d₀' d₁ : ℝ} (hc : 0 < c) (hd : d₀ < d₀') : prioPrice c d₀ d₁ < prioPrice c d₀' d₁ := by
  unfold prioPrice; nlinarith

theorem degrade_harms {c' d₀ d₀' : ℝ} (hc : 0 < c') (hd : d₀ < d₀') : c' * d₀ < c' * d₀' :=
  mul_lt_mul_of_pos_left hd hc

theorem floor_caps_price {c d₀ d₁ dF : ℝ} (hc : 0 ≤ c) (hd : d₀ ≤ dF) : prioPrice c d₀ d₁ ≤ prioPrice c dF d₁ := by
  unfold prioPrice; nlinarith

noncomputable def ispPay (block : Bool) (M m Δ s : ℝ) : ℝ :=
  if block then (if Δ ≤ s then M + m else m) else M

theorem block_pays_of_lockin {M m Δ s : ℝ} (hΔ : Δ ≤ s) (hm : 0 < m) : ispPay false M m Δ s < ispPay true M m Δ s := by
  unfold ispPay; simp [hΔ]; linarith

theorem no_block_of_competition {M m Δ s : ℝ} (hs : s < Δ) (hm : m < M) :
    ispPay true M m Δ s < ispPay false M m Δ s := by
  unfold ispPay; simp [not_le.2 hs]; exact hm

variable {W : World} {C : Contract W}

theorem blocking_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lB lN : C.Law} {x Δ e : ℝ} (hS : Contract.SharesGain C G lB lN)
    (hB : Contract.Surplus C G k0 lB (x - Δ)) (hNS : Contract.Surplus C G k0 lN (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lN s b) (hlt : e < Δ) : ¬ C.Justified lB :=
  hS.not_justified_of_loss hB hNS hout hlt

theorem blocking_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lN : C.Law}
    {x Δ e : ℝ} (hT : Contract.Transfers C G) (hN : lN ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB (x - Δ)) (hNS : Contract.Surplus C G k0 lN (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lN s b) (hlt : e < Δ) : ¬ C.Justified lB :=
  blocking_not_justified_of_sharesGain (hT.sharesGain hN (Contract.Surplus.toWaste hB hNS hout (by linarith)).le)
    hB hNS hout hlt

theorem priority_ban_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lP : C.Law} {x n c₁ c₂ e : ℝ} (hS : Contract.SharesGain C G lBan lP)
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hPS : Contract.Surplus C G k0 lP (x - (n * prioCost c₁ c₂ + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lP s b) (hlt : e < n * ((c₁ - c₂) / 2)) :
    ¬ C.Justified lBan := by
  refine hS.not_justified_of_loss hBan hPS hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

theorem priority_ban_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lP : C.Law}
    {x n c₁ c₂ e : ℝ} (hT : Contract.Transfers C G) (hP : lP ∈ C.feasible)
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hPS : Contract.Surplus C G k0 lP (x - (n * prioCost c₁ c₂ + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lP s b) (hlt : e < n * ((c₁ - c₂) / 2)) :
    ¬ C.Justified lBan := by
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  exact priority_ban_not_justified_of_sharesGain
    (hT.sharesGain hP (Contract.Surplus.toWaste hBan hPS hout (by linarith)).le) hBan hPS hout hlt

theorem priority_without_floor_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lU lBan : C.Law} {x n c₁ c₂ D : ℝ} (hS : Contract.SharesGain C G lU lBan)
    (hU : Contract.Surplus C G k0 lU (x - (n * prioCost c₁ c₂ + D)))
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lBan s b) (hlt : n * ((c₁ - c₂) / 2) < D) :
    ¬ C.Justified lU := by
  refine hS.not_justified_of_loss hU hBan hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

theorem priority_without_floor_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lBan : C.Law} {x n c₁ c₂ D : ℝ} (hT : Contract.Transfers C G) (hBanf : lBan ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x - (n * prioCost c₁ c₂ + D)))
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lBan s b) (hlt : n * ((c₁ - c₂) / 2) < D) :
    ¬ C.Justified lU := by
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  exact priority_without_floor_not_justified_of_sharesGain
    (hT.sharesGain hBanf (Contract.Surplus.toWaste hU hBan hout (by linarith)).le) hU hBan hout hlt

end Neutrality

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)
open ThreeActors.Courts3

noncomputable def lImm : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

noncomputable def lNT : Fin 3 → B3 → ℝ := fun _ => ![3 / 2, 0, 0]

theorem immunity_consistent : ¬ (allocC fun _ => 2).Justified lImm ∧ BadMinority (allocC fun _ => 2) := by
  have : Nonempty (allocC fun _ => 2).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine immunity_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lN := lNT) (x := 0) (n := 1) (q := 1 / 2)
    (v := 4) (H := 4) (ν := 1) (φ := 1 / 2) (κ := 1) (c := 1 / 2) (allocC_transfers _)
    (fun s => ⟨by norm_num [lNT], by norm_num [lNT]⟩) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) one_pos
    (by norm_num)
  · norm_num [Contract.total, lImm, immW]
  · norm_num [Contract.total, lNT, ntW]
  · fin_cases b <;> simp_all [lImm, lNT]

noncomputable def lNTc : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

theorem nt_needed : ¬ (allocC fun _ => 0).Justified lNTc ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine nt_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lI := lImm) (x := 0) (n := 1) (q := 1 / 2)
    (v := 4) (H := 4) (ν := 1) (φ := 1 / 2) (κ := 1) (c := 3) (allocC_transfers _)
    (fun s => ⟨by norm_num [lImm], by norm_num [lImm]⟩) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) one_pos
    (by norm_num)
  · norm_num [Contract.total, lNTc, ntW]
  · norm_num [Contract.total, lImm, immW]
  · fin_cases b <;> simp_all [lImm, lNTc]

noncomputable def lStrict : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

noncomputable def lImm2 : Fin 3 → B3 → ℝ := fun _ => ![1 / 2, 0, 0]

theorem strict_consistent : ¬ (allocC fun _ => 1).Justified lStrict ∧ BadMinority (allocC fun _ => 1) := by
  have : Nonempty (allocC fun _ => 1).State := ⟨(0 : Fin 3)⟩
  have hS : strictW (1 / 2) (1 / 2) 4 3 = 0 := strict_removes (by norm_num)
  refine ⟨?_, econS_badMinority⟩
  refine strict_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lI := lImm2) (x := 0) (n := 1) (α := 1 / 2)
    (q := 1 / 2) (v := 4) (H := 3) (allocC_transfers _)
    (fun s => ⟨by norm_num [lImm2], by norm_num [lImm2]⟩) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) one_pos
    (by norm_num) (by norm_num)
  · rw [hS]; norm_num [Contract.total, lStrict]
  · norm_num [Contract.total, lImm2, immW]
  · fin_cases b <;> simp_all [lStrict, lImm2]

noncomputable def lMC : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

noncomputable def lFree : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

theorem mustcarry_model : ¬ (allocC fun _ => 0).Justified lMC ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine mustcarry_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lF := lFree) (x := 0) (u := 2) (L := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lFree], by norm_num [lFree]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lMC]
  · norm_num [Contract.total, lFree]
  · fin_cases b <;> simp_all [lMC, lFree]

noncomputable def lFreeDom : Fin 3 → B3 → ℝ := fun _ => ![0, -3, 0]

theorem moderation_model : ¬ (allocC fun _ => 0).Justified lFreeDom ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine moderation_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lMC := lMC) (x := 0) (u := 2) (L := 3)
    (allocC_transfers _) (fun s => ⟨by norm_num [lMC], by norm_num [lMC]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lFreeDom]
  · norm_num [Contract.total, lMC]
  · fin_cases b <;> simp_all [lMC, lFreeDom]

noncomputable def lBan : Fin 3 → B3 → ℝ := fun _ => ![-6, 0, 0]

noncomputable def lPrio : Fin 3 → B3 → ℝ := fun _ => ![-11 / 2, 0, 0]

theorem priority_model : ¬ (allocC fun _ => 0).Justified lBan ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine priority_ban_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lP := lPrio) (x := 0) (n := 1) (c₁ := 3)
    (c₂ := 1) (e := 1 / 2) (allocC_transfers _) (fun s => ⟨by norm_num [lPrio], by norm_num [lPrio]⟩)
    (fun s => ?_) (fun s => ?_) (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lBan, fifoCost]
  · norm_num [Contract.total, lPrio, prioCost]
  · fin_cases b <;> simp_all [lBan, lPrio]

theorem appeal_model : BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧
    (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine appeal_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 2) (e₁ := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

theorem appeal_band : BadMinority (CD (1 / 2) (by norm_num) {0, 1}) ∧
    (CD (1 / 2) (by norm_num) {0, 1}).Justified 0 ∧ (CD (1 / 2) (by norm_num) {0, 1}).Justified 1 :=
  Regulation.Models.hearing_band_model

theorem lottery_example :
    (∑ i ∈ (Finset.univ : Finset (Fin 2)), ![(1 : ℝ), 3] i) / (Finset.univ : Finset (Fin 2)).card < 3 := by
  simp [Fin.sum_univ_two]; norm_num

theorem nt_example : immW (1 / 2) 4 4 < ntW (1 / 2) 4 4 1 (1 / 2) 1 (1 / 2) ∧
    ntW (1 / 2) 4 4 1 (1 / 2) 1 3 < immW (1 / 2) 4 4 := by
  norm_num [immW, ntW]

end Models

@[deprecated (since := "2026-12-11")] alias higher_loss_not_justified := Contract.Transfers.not_justified_of_loss
@[deprecated (since := "2026-12-11")] alias per_item_not_justified := Contract.Transfers.not_justified_of_per_item

end Lex.Intermediaries
