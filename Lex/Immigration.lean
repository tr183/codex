import Lex.Regulation
import Lex.Employment
import Lex.CriminalProcedure
import Lex.Space
import Lex.SharesGain

open Finset Filter

namespace Lex.Immigration

section Proof

def grantGain (π H k : ℝ) : ℝ := π * H - k

theorem grantGain_cases (π H k : ℝ) : π * (H - k) + (1 - π) * (-k) = grantGain π H k := by
  unfold grantGain; ring

theorem grant_iff {π H k : ℝ} (hH : 0 < H) : 0 < grantGain π H k ↔ k / H < π := by
  rw [div_lt_iff₀ hH, grantGain]
  constructor <;> intro h <;> linarith

theorem grantThr_lt_half {H k : ℝ} (hH : 0 < H) (hk : 2 * k < H) : k / H < 1 / 2 := by
  rw [div_lt_iff₀ hH]; linarith

theorem grantThr_anti {H H' k : ℝ} (hH : 0 < H) (hHH : H ≤ H') (hk : 0 ≤ k) : k / H' ≤ k / H := by
  rw [div_le_div_iff₀ (by linarith) hH]
  nlinarith [mul_le_mul_of_nonneg_left hHH hk]

theorem balance_refuses {π H k : ℝ} (hH : 0 < H) (h1 : k / H < π) (h2 : π ≤ 1 / 2) :
    0 < grantGain π H k ∧ ¬ (1 / 2 < π) :=
  ⟨(grant_iff hH).2 h1, not_lt.2 h2⟩

theorem grant_of_no_restriction {π H k : ℝ} (hπ : 0 < π) (hH : 0 < H) (hk : k ≤ 0) : 0 < grantGain π H k := by
  unfold grantGain; nlinarith [mul_pos hπ hH]

theorem removal_iff {π k g : ℝ} (hgk : 0 < g + k) :
    0 < CriminalProcedure.detainGain π k g ↔ g / (g + k) < π := by
  unfold Lex.CriminalProcedure.detainGain
  rw [← Chooser.two_error_lt_iff hgk]
  constructor <;> intro h <;> linarith

theorem removalThr_gt_half {k g : ℝ} (hk : 0 < k) (hkg : k < g) : 1 / 2 < g / (g + k) :=
  (Chooser.half_lt_ratio_iff (by linarith)).2 hkg

theorem screen_safe_iff {θ t : ℝ} : (∀ π : ℝ, t < π → θ < π) ↔ θ ≤ t := by
  constructor
  · intro h
    by_contra hlt
    have hlt' := not_le.1 hlt
    have := h ((t + θ) / 2) (by linarith)
    linarith
  · intro h π hπ
    linarith

end Proof

section ProofVeil

variable {W : World} {C : Contract W}

alias asylum_standard_superior := Courts.Reform.superior_of_rates

end ProofVeil

section Hearings

theorem expedited_iff (e₀ e₁ L h : ℝ) :
    Courts.mathewsLoss e₁ L h < Courts.mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L :=
  Courts.mathews_iff e₀ e₁ L h

theorem refugee_hearing_of_ordinary {e₀ e₁ g π H h : ℝ} (he : e₁ ≤ e₀) (hπ : 0 ≤ π) (hH : 0 ≤ H)
    (hh : h < (e₀ - e₁) * g) : h < (e₀ - e₁) * (g + π * H) :=
  Courts.mathews_mono_stake he (by nlinarith [mul_nonneg hπ hH]) hh

def removedLoss (e L : ℝ) : ℝ := e * L

def stayLoss (e r L d : ℝ) : ℝ := e * (1 - r) * L + d

theorem stay_better_iff (e r L d : ℝ) : stayLoss e r L d < removedLoss e L ↔ d < e * r * L := by
  have h : stayLoss e r L d - removedLoss e L = d - e * r * L := by unfold stayLoss removedLoss; ring
  constructor <;> intro h' <;> linarith

variable {W : World} {C : Contract W}

theorem removal_hearing_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hlt : R.burden < (e₀ - e₁) * R.stake case) : C.Superior l' l :=
  Regulation.hearing_superior R hp hc h he hlt

end Hearings

section Detention

def holdGain (q f k D : ℝ) : ℝ := q * f * k - D

theorem hold_iff (q f k D : ℝ) : 0 < holdGain q f k D ↔ D < q * f * k := by
  unfold holdGain; constructor <;> intro h <;> linarith

theorem hold_no_prospect {f k D : ℝ} (hD : 0 < D) : ¬ 0 < holdGain 0 f k D := by
  unfold holdGain; simp; linarith

theorem hold_ends {q : ℕ → ℝ} {f k D : ℝ} (hq : Tendsto q atTop (nhds 0)) (hD : 0 < D) :
    ∀ᶠ t in atTop, holdGain (q t) f k D < 0 := by
  have h : Tendsto (fun t => q t * f * k - D) atTop (nhds (0 * f * k - D)) :=
    ((hq.mul_const f).mul_const k).sub_const D
  rw [zero_mul, zero_mul, zero_sub] at h
  exact (h.eventually (gt_mem_nhds (show -D < 0 by linarith))).mono fun t ht => by unfold holdGain; exact ht

theorem hold_limit {q : ℕ → ℝ} {f k D : ℝ} (hq : Tendsto q atTop (nhds 0)) (hD : 0 < D) :
    ∃ T, ∀ t ≥ T, ¬ 0 < holdGain (q t) f k D := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hold_ends hq hD)
  exact ⟨T, fun t ht => not_lt.2 (hT t ht).le⟩

theorem hold_initial {q : ℕ → ℝ} {f k D : ℝ} (hq : Antitone q) (hfk : 0 ≤ f * k) {t t' : ℕ} (htt : t' ≤ t)
    (h : 0 < holdGain (q t) f k D) : 0 < holdGain (q t') f k D := by
  have h2 : q t * (f * k) ≤ q t' * (f * k) := mul_le_mul_of_nonneg_right (hq htt) hfk
  have e1 : q t * f * k = q t * (f * k) := by ring
  have e2 : q t' * f * k = q t' * (f * k) := by ring
  unfold holdGain at *
  linarith

def reportLoss (q f' k c : ℝ) : ℝ := q * f' * k + c

theorem detain_over_report_iff (q f' k c D : ℝ) : D < reportLoss q f' k c ↔ D - c < q * f' * k := by
  unfold reportLoss; constructor <;> intro h <;> linarith

theorem report_first {q k c D : ℝ} (hc : c < D) : reportLoss q 0 k c < D := by
  unfold reportLoss; simp; exact hc

end Detention

section Crime

def removalValue (δ ρ H g : ℝ) : ℝ := δ * ρ * H - g

theorem removal_value_pos_iff (δ ρ H g : ℝ) : 0 < removalValue δ ρ H g ↔ g < δ * ρ * H := by
  unfold removalValue; constructor <;> intro h <;> linarith

theorem removal_displaces {ρ H g : ℝ} (hg : 0 < g) : removalValue 0 ρ H g < 0 := by
  unfold removalValue; simp; linarith

variable {W : World} {C : Contract W}

theorem crimmigration_not_justified (L : Contract.Ledger C) {lS lR : C.Law} (hl : lS ∈ C.feasible)
    (hact : C.act lS = C.act lR) (hb : ∀ s b, L.burden lS s b ≤ L.burden lR s b)
    (hr : ∀ s b, L.receipt lR s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lR s b) : ¬ C.Justified lR :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Crime

section Ration

variable {ι : Type*}

def admitSurplus (S : Finset ι) (v e : ι → ℝ) : ℝ := ∑ i ∈ S, (v i - e i)

noncomputable def chargeSurplus (N : Finset ι) (v e : ι → ℝ) : ℝ := ∑ i ∈ N, max (v i - e i) 0

theorem admit_le_charge {N S : Finset ι} (hS : S ⊆ N) (v e : ι → ℝ) :
    admitSurplus S v e ≤ chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  calc ∑ i ∈ S, (v i - e i) ≤ ∑ i ∈ S, max (v i - e i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ N, max (v i - e i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => le_max_right _ _

open Classical in

theorem charge_attains (N : Finset ι) (v e : ι → ℝ) :
    admitSurplus (N.filter fun i => e i < v i) v e = chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_lt.1 h])).symm

theorem admit_lt_charge_of_excluded {N S : Finset ι} (hS : S ⊆ N) {v e : ι → ℝ} {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : admitSurplus S v e < chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  calc ∑ j ∈ S, (v j - e j) ≤ ∑ j ∈ S, max (v j - e j) 0 := Finset.sum_le_sum fun j _ => le_max_left _ _
    _ < ∑ j ∈ N, max (v j - e j) 0 :=
      Finset.sum_lt_sum_of_subset hS hi hiS (lt_max_of_lt_left (by linarith)) fun j _ _ => le_max_right _ _

theorem admit_lt_charge_of_admitted {N S : Finset ι} (hS : S ⊆ N) {v e : ι → ℝ} {i : ι} (hiS : i ∈ S)
    (hv : v i < e i) : admitSurplus S v e < chargeSurplus N v e := by
  unfold admitSurplus chargeSurplus
  calc ∑ j ∈ S, (v j - e j) < ∑ j ∈ S, max (v j - e j) 0 :=
        Finset.sum_lt_sum (fun j _ => le_max_left _ _) ⟨i, hiS, by rw [max_eq_right (by linarith)]; linarith⟩
    _ ≤ ∑ j ∈ N, max (v j - e j) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ => le_max_right _ _

theorem charge_free {N : Finset ι} {v e : ι → ℝ} (he : ∀ i ∈ N, e i ≤ 0) (hv : ∀ i ∈ N, 0 ≤ v i) :
    chargeSurplus N v e = admitSurplus N v e := by
  unfold admitSurplus chargeSurplus
  exact Finset.sum_congr rfl fun i hi => max_eq_left (by linarith [he i hi, hv i hi])

def EntersUpfront (A v c : ℝ) : Prop := c ≤ A ∧ c < v

def EntersDeferred (v c : ℝ) : Prop := c < v

theorem upfront_excludes_poor {A v c : ℝ} (hA : A < c) (hv : c < v) :
    ¬ EntersUpfront A v c ∧ EntersDeferred v c :=
  ⟨fun h => absurd h.1 (not_le.2 hA), hv⟩

theorem deferred_of_upfront {A v c : ℝ} (h : EntersUpfront A v c) : EntersDeferred v c := h.2

theorem queue_dissipates {V w T t : ℝ} (h : Space.NoPreempt V (fun x => w * (T - x)) t) :
    V - w * (T - t) ≤ 0 :=
  Space.race_dissipates (c := fun x => w * (T - x)) (t := t) (by fun_prop : Continuous fun x : ℝ => w * (T - x)).continuousWithinAt h

end Ration

section RationVeil

variable {W : World} {C : Contract W}

theorem queue_not_justified [Nonempty C.State] {G : Finset W.Being} {lq : C.Law} {base : W.Being → ℝ} {V : ℝ}
    {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ}
    (hR : Space.Race C G lq base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lq s b ≤ C.welfare la s b) : ¬ C.Justified lq :=
  hR.not_justified hla hgain hout

theorem quota_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} {G : Finset W.Being}
    {k0 : C.State → ℝ} {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} (hSG : Contract.SharesGain C G lQ lC)
    (hQ : Contract.Surplus C G k0 lQ (admitSurplus S v e)) (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hS : S ⊆ N) {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : ¬ C.Justified lQ :=
  hSG.not_justified_of_surplus hQ hC hout (admit_lt_charge_of_excluded hS hi hiS hv)

theorem quota_not_justified [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (admitSurplus S v e))
    (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hS : S ⊆ N) {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : ¬ C.Justified lQ :=
  quota_not_justified_of_sharesGain
    (hT.sharesGain hlC fun s => by rw [hQ s, hC s]; linarith [admit_lt_charge_of_excluded hS hi hiS hv]) hQ hC hout
    hS hi hiS hv

theorem free_entry_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} {G : Finset W.Being}
    {k0 : C.State → ℝ} {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} (hS : Contract.SharesGain C G lF lC)
    (hF : Contract.Surplus C G k0 lF (admitSurplus N v e)) (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) {i : ι} (hi : i ∈ N) (hv : v i < e i) :
    ¬ C.Justified lF :=
  hS.not_justified_of_surplus hF hC hout (admit_lt_charge_of_admitted subset_rfl hi hv)

theorem free_entry_not_justified [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lF (admitSurplus N v e))
    (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) {i : ι} (hi : i ∈ N) (hv : v i < e i) :
    ¬ C.Justified lF :=
  free_entry_not_justified_of_sharesGain
    (hT.sharesGain hlC fun s => by rw [hF s, hC s]; linarith [admit_lt_charge_of_admitted subset_rfl hi hv]) hF hC
    hout hi hv

end RationVeil

section Tied

theorem tied_weighing {m₁ m₂ wr wage : ℝ} (h1 : m₁ ≤ wage) (h2 : wage ≤ m₂) :
    m₁ - wr ≤ wage - wr ∧ 0 ≤ m₂ - wage ∧ (wage - wr) + (m₂ - wage) - (m₁ - wr) = m₂ - m₁ :=
  ⟨by linarith, by linarith, by ring⟩

variable {W : World} {C : Contract W}

theorem tied_not_justified {o a : W.Being} {lT lP : C.Law} (hne : o ≠ a) (hch : C.chance o = C.chance a)
    (hlP : lP ∈ C.feasible)
    (hlow : ∀ s, C.welfare lT s a ≤ C.welfare lP s o ∧ C.welfare lT s a ≤ C.welfare lP s a)
    (htot : ∀ s, C.welfare lT s o + C.welfare lT s a ≤ C.welfare lP s o + C.welfare lP s a)
    (hrest : ∀ s b, b ≠ o → b ≠ a → C.welfare lT s b ≤ C.welfare lP s b)
    (hlt : ∃ s, C.welfare lT s o + C.welfare lT s a < C.welfare lP s o + C.welfare lP s a) :
    ¬ C.Justified lT :=
  Contract.not_justified_of_superior hlP (Employment.paid_superior hne hch hlow htot hrest hlt)

end Tied

section Settle

theorem settle_after {g : ℕ → ℝ} {P : ℝ} (hg : Monotone g) {t₀ : ℕ} (h0 : P ≤ g t₀) : ∀ t ≥ t₀, ¬ g t < P :=
  fun _ ht => not_lt.2 (h0.trans (hg ht))

theorem settle_eventually {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) (P : ℝ) : ∀ᶠ t in atTop, P < g t :=
  hg.eventually_gt_atTop P

end Settle

namespace Models

theorem grant_example : (1 : ℝ) / 10 < 1 / 5 ∧ 0 < grantGain (1 / 5) 10 1 ∧ ¬ (1 / 2 < (1 : ℝ) / 5) := by
  norm_num [grantGain]

theorem removal_example : ¬ 0 < CriminalProcedure.detainGain (2 / 3) 1 3 ∧
    0 < CriminalProcedure.detainGain (4 / 5) 1 3 := by
  norm_num [CriminalProcedure.detainGain]

theorem hold_example : (∀ t : ℕ, t ≤ 2 → 0 < holdGain (1 / ((t : ℝ) + 1)) 1 4 1) ∧
    ∀ t : ℕ, 3 ≤ t → ¬ 0 < holdGain (1 / ((t : ℝ) + 1)) 1 4 1 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h0 : (t : ℝ) ≤ 2 := by exact_mod_cast ht
    have hp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    unfold holdGain
    rw [mul_one, div_mul_eq_mul_div, one_mul, sub_pos, lt_div_iff₀ hp]
    linarith
  · have h0 : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have hp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    unfold holdGain
    rw [mul_one, div_mul_eq_mul_div, one_mul, sub_pos, lt_div_iff₀ hp, not_lt]
    linarith

theorem charge_example :
    chargeSurplus Finset.univ ![(3 : ℝ), 1, 2] (fun _ => 2) = 1 ∧
      admitSurplus ({1, 2} : Finset (Fin 3)) ![(3 : ℝ), 1, 2] (fun _ => 2) = -1 := by
  refine ⟨?_, ?_⟩
  · simp [chargeSurplus, Fin.sum_univ_three]
    norm_num
  · rw [admitSurplus, Finset.sum_pair (by decide)]
    norm_num

open ThreeActors.Courts3

theorem removal_hearing_model :
    BadMinority (CD (1 / 5) (by norm_num) Set.univ) ∧ (CD (1 / 5) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 5) (by norm_num) (by norm_num) Set.univ
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine removal_hearing_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 2) (e₁ := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

theorem asylum_standard_model :
    BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine asylum_standard_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (E := 1 / 2) (E' := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

open ThreeActors.Tax3
open Worlds.Gen3 (B3)

def wTied (l : Bool) (b : B3) : ℝ :=
  if l then (if b = 0 then 1 else 2) else (if b = 0 then 2 else if b = 1 then 0 else 1)

theorem tied_model : BadMinority (econU3 Bool Set.univ wTied) ∧ ¬ (econU3 Bool Set.univ wTied).Justified false := by
  refine ⟨econU3_badMinority, ?_⟩
  refine tied_not_justified (o := (0 : B3)) (a := (1 : B3)) (lP := true) (by decide) rfl (Set.mem_univ _)
    (fun s => ?_) (fun s => ?_) (fun s b h0 h1 => ?_) ⟨(0 : Fin 3), ?_⟩
  · show wTied false 1 ≤ wTied true 0 ∧ wTied false 1 ≤ wTied true 1
    norm_num [wTied]
  · show wTied false 0 + wTied false 1 ≤ wTied true 0 + wTied true 1
    norm_num [wTied]
  · show wTied false b ≤ wTied true b
    fin_cases b <;> simp_all [wTied]
  · show wTied false 0 + wTied false 1 < wTied true 0 + wTied true 1
    norm_num [wTied]

def wCrim (l : Bool) (b : B3) : ℝ := if b = 0 then (if l then -1 else -2) else 0

theorem crimmigration_model :
    BadMinority (econU3 Bool Set.univ wCrim) ∧ ¬ (econU3 Bool Set.univ wCrim).Justified false := by
  refine ⟨econU3_badMinority, ?_⟩
  refine crimmigration_not_justified (Contract.Ledger.trivial _) (lS := true) (Set.mem_univ _) rfl
    (fun s b => ?_) (fun s b => le_rfl) ⟨(0 : Fin 3), (0 : B3), ?_⟩
  · show -wCrim true b ≤ -wCrim false b
    unfold wCrim; split_ifs <;> norm_num at *
  · show -wCrim true 0 < -wCrim false 0
    norm_num [wCrim]

end Models

end Lex.Immigration
