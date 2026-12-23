import Lex.CostBenefit
import Lex.Assemble
import Lex.International
import Lex.Standing
import Lex.Catastrophe
import Lex.GeneralTheorems

open Finset Filter Topology

namespace Lex.Space

open Contract
open Worlds.Space4 (B4 placeS genS sw scopeS affectedS spaceC spaceC_badMinority upto_sw spaceC_value)
open Environment (NotBelowForGoodAt TangentsAt MattersEnoughAt)
open Environment.Line (line_use_nonneg bad3 bad3_self not_bad3_succ bad3_mod not_bad3_mod_succ bad3_sum lineC lineC_value
  lineC_badMinority)
open International (RoundTrip)

section Race

def NoPreempt (V : ℝ) (c : ℝ → ℝ) (t : ℝ) : Prop := ∀ t' < t, V - c t' ≤ 0

theorem race_dissipates {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : ContinuousWithinAt c (Set.Iio t) t)
    (h : NoPreempt V c t) : V - c t ≤ 0 := by
  have hlim : Tendsto (fun t' => V - c t') (𝓝[<] t) (𝓝 (V - c t)) := tendsto_const_nhds.sub hc
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t' ht' => h t' ht')

theorem exists_preempt {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : ContinuousWithinAt c (Set.Iio t) t)
    (hpos : 0 < V - c t) : ∃ t' < t, 0 < V - c t' := by
  by_contra hne
  push Not at hne
  exact absurd (race_dissipates hc hne) (not_le.2 hpos)

theorem sole_claimant_keeps {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hpos : c t < V) : 0 < V - c t := by linarith

variable {W : World} {C : Contract W}

structure Race (C : Contract W) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ)
    (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ) : Prop where
  cont : Continuous c
  win_mem : ∀ s, win s ∈ G
  eqm : ∀ s, NoPreempt V c (t s)
  spend : ∀ s b, 0 ≤ e s b
  welfare_win : ∀ s, C.welfare lr s (win s) = base (win s) + (V - c (t s))
  welfare_lose : ∀ s b, b ∈ G → b ≠ win s → C.welfare lr s b = base b - e s b

theorem Race.welfare_le {G : Finset W.Being} {lr : C.Law} {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ}
    {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ} (hR : Race C G lr base V c win t e) :
    ∀ s b, b ∈ G → C.welfare lr s b ≤ base b := by
  intro s b hb
  by_cases hw : b = win s
  · subst hw
    rw [hR.welfare_win]
    have := race_dissipates hR.cont.continuousWithinAt (hR.eqm s)
    linarith
  · rw [hR.welfare_lose s b hb hw]
    linarith [hR.spend s b]

theorem Race.not_justified [Nonempty C.State] {G : Finset W.Being} {lr : C.Law} {base : W.Being → ℝ} {V : ℝ}
    {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ}
    (hR : Race C G lr base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) : ¬ C.Justified lr := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact General.not_justified_of_group hla (fun s b hb => (hR.welfare_le s b hb).trans (hgain s b hb).le) hout
    ⟨s₀, win s₀, hR.win_mem s₀, (hR.welfare_le s₀ _ (hR.win_mem s₀)).trans_lt (hgain s₀ _ (hR.win_mem s₀))⟩

end Race

section Auction

noncomputable def vickrey (v b m : ℝ) : ℝ := if m < b then v - m else 0

theorem vickrey_truthful (v b m : ℝ) : vickrey v b m ≤ vickrey v v m := by
  unfold vickrey
  split_ifs <;> linarith

theorem vickrey_winner_le {v m R : ℝ} (hm : R ≤ m) : vickrey v v m ≤ max (v - R) 0 := by
  unfold vickrey
  split_ifs with h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

theorem charge_neutral {X : Type*} (f : X → ℝ) (R : ℝ) (x : X) :
    (∀ y, f y - R ≤ f x - R) ↔ ∀ y, f y ≤ f x :=
  forall_congr' fun _ => sub_le_sub_iff_right R

variable {W : World} {C : Contract W}

end Auction

section Zones

variable {ι : Type*} [DecidableEq ι]

def opPay (R : ℝ) (h : ι → ℝ) (S Z : Finset ι) : ℝ := R - ∑ k ∈ S \ Z, h k

def userPay (v : ι → ℝ) (S Z : Finset ι) : ℝ := ∑ k ∈ S \ Z, v k

noncomputable def crowd (Z : Finset ι) (h : ι → ℝ) : Finset ι := Z.filter fun k => h k ≠ 0

theorem opPay_crowd (R : ℝ) (h : ι → ℝ) (S Z : Finset ι) : opPay R h S (crowd Z h) = opPay R h S Z := by
  unfold opPay
  congr 1
  rw [Finset.sdiff_eq_filter, Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : k ∈ Z <;> by_cases hk : h k = 0 <;> simp [crowd, hz, hk]

theorem userPay_le_crowd {v : ι → ℝ} (hv : ∀ k, 0 ≤ v k) (h : ι → ℝ) (S Z : Finset ι) :
    userPay v S Z ≤ userPay v S (crowd Z h) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff subset_rfl (Finset.filter_subset _ _))
    fun k _ _ => hv k

theorem userPay_lt_crowd {v : ι → ℝ} (hv : ∀ k, 0 ≤ v k) {h : ι → ℝ} {S Z : Finset ι} {k : ι} (hkS : k ∈ S)
    (hkZ : k ∈ Z) (hk0 : h k = 0) (hvk : 0 < v k) : userPay v S Z < userPay v S (crowd Z h) := by
  unfold userPay
  refine Finset.sum_lt_sum_of_subset (Finset.sdiff_subset_sdiff subset_rfl (Finset.filter_subset _ _))
    (i := k) ?_ ?_ hvk fun j _ _ => hv j
  · simp [crowd, hkS, hk0]
  · simp [hkZ]

omit [DecidableEq ι] in

theorem crowd_eq_empty_of_harmless (Z : Finset ι) {h : ι → ℝ} (h0 : ∀ k, h k = 0) : crowd Z h = ∅ := by
  ext k
  simp [crowd, h0 k]

variable {W : World} {C : Contract W}

theorem zone_not_justified [Nonempty C.State] {lz lc : C.Law} {op : W.Being} {U : Finset W.Being} {R : ℝ}
    {h v : ι → ℝ} {S Z : Finset ι} (hv : ∀ k, 0 ≤ v k) (hlc : lc ∈ C.feasible)
    (hzO : ∀ s, C.welfare lz s op = opPay R h S Z) (hcO : ∀ s, C.welfare lc s op = opPay R h S (crowd Z h))
    (hzU : ∀ s u, u ∈ U → C.welfare lz s u = userPay v S Z)
    (hcU : ∀ s u, u ∈ U → C.welfare lc s u = userPay v S (crowd Z h))
    (hout : ∀ s b, b ≠ op → b ∉ U → C.welfare lz s b ≤ C.welfare lc s b)
    {u₀ : W.Being} (hu₀ : u₀ ∈ U) {k : ι} (hkS : k ∈ S) (hkZ : k ∈ Z) (hk0 : h k = 0) (hvk : 0 < v k) :
    ¬ C.Justified lz := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine General.not_justified_of_group hlc (fun s b hbU => ?_) (fun s b hbU => ?_) ⟨s₀, u₀, hu₀, ?_⟩
  · rw [hzU s b hbU, hcU s b hbU]
    exact userPay_le_crowd hv h S Z
  · by_cases hb : b = op
    · subst hb
      rw [hzO, hcO, opPay_crowd]
    · exact hout s b hb hbU
  · rw [hzU s₀ u₀ hu₀, hcU s₀ u₀ hu₀]
    exact userPay_lt_crowd hv hkS hkZ hk0 hvk

end Zones

namespace Models

noncomputable def wRace (l : Bool) (_ : Fin 4) (_ : B4) : ℝ := if l then 1 else 0

def winR (s : Fin 4) : B4 := if s.val % 2 = 0 then 0 else 1

theorem race_consistent :
    Race (spaceC Bool Set.univ wRace fun _ _ => 2) {0, 1} false (fun _ => 0) 3 (fun _ => 3) winR (fun _ => 0)
        (fun _ _ => 0) ∧
      ¬ (spaceC Bool Set.univ wRace fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wRace fun _ _ => 2) := by
  have hR : Race (spaceC Bool Set.univ wRace fun _ _ => 2) {0, 1} false (fun _ => 0) 3 (fun _ => 3) winR
      (fun _ => 0) (fun _ _ => 0) :=
    { cont := continuous_const
      win_mem := fun s => by unfold winR; split_ifs <;> simp
      eqm := fun _ _ _ => by norm_num
      spend := fun _ _ => le_rfl
      welfare_win := fun _ => by simp [wRace]
      welfare_lose := fun _ _ _ _ => by simp [wRace] }
  have : Nonempty (spaceC Bool Set.univ wRace fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨hR, hR.not_justified (la := true) (Set.mem_univ _) (fun s b _ => ?_) (fun s b _ => ?_),
    spaceC_badMinority⟩
  · show (0 : ℝ) < wRace true s b
    simp [wRace]
  · show wRace false s b ≤ wRace true s b
    simp [wRace]

noncomputable def wSole (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 1 else if b = 0 then 9 / 2 else 0

theorem race_needed : (spaceC Bool Set.univ wSole fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wSole fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wSole, Fin.sum_univ_four]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by simp [wSole]) ⟨0, 1, by simp [wSole]⟩
    · exact superior_irrefl _

def hZ : Fin 2 → ℝ := ![1, 0]

def vZ : Fin 2 → ℝ := ![1, 1]

noncomputable def wZone (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then opPay 3 hZ univ (if l then crowd univ hZ else univ)
  else if b = 1 then userPay vZ univ (if l then crowd univ hZ else univ) else 0

theorem zone_consistent : ¬ (spaceC Bool Set.univ wZone fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wZone fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wZone fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨zone_not_justified (lc := true) (op := 0) (U := {1}) (R := 3) (h := hZ) (v := vZ) (S := univ)
    (Z := univ) (fun k => by fin_cases k <;> simp [vZ]) (Set.mem_univ _)
    (fun s => by simp [wZone]) (fun s => by simp [wZone]) (fun s u hu => ?_) (fun s u hu => ?_)
    (fun s b hb hbU => ?_) (Finset.mem_singleton_self 1) (k := 1) (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp [hZ]) (by simp [vZ]), spaceC_badMinority⟩
  · rw [Finset.mem_singleton] at hu; subst hu; simp [wZone]
  · rw [Finset.mem_singleton] at hu; subst hu; simp [wZone]
  · rw [Finset.mem_singleton] at hbU
    show wZone false s b ≤ wZone true s b
    simp [wZone, hb, hbU]

noncomputable def wZone2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 1 else 3) else if b = 1 then (if l then 1 else 0) else 1

theorem zone_needed : (spaceC Bool Set.univ wZone2 fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wZone2 fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wZone2, Fin.sum_univ_four]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by simp [wZone2]) ⟨0, 1, by simp [wZone2]⟩
    · exact superior_irrefl _

end Models

section Liability

variable {X Y : Type*}

theorem surface_efficient [LinearOrder Y] [OrderBot Y] {c : X → ℝ} {d : Y → ℝ} {π₀ : X → ℝ} {h : ℝ}
    (hd : Monotone d) {xs : X} (hxs : Torts.EfficientCare c π₀ h xs) :
    Torts.Efficient2 c d (fun x _ => π₀ x) h xs ⊥ := by
  intro x y
  have h1 : Torts.socialCost c π₀ h xs ≤ Torts.socialCost c π₀ h x := hxs x
  have h2 := hd (bot_le : (⊥ : Y) ≤ y)
  simp only [Torts.socialCost] at h1
  simp only [Torts.socialCost2]
  linarith

theorem residual_antitone {p h : ℝ} (hp : 0 ≤ p) : Antitone fun A : ℝ => p * max (h - A) 0 :=
  fun _ _ hAA' => mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hp

theorem residual_eq_zero_iff {p h A : ℝ} (hp : 0 < p) : p * max (h - A) 0 = 0 ↔ h ≤ A := by
  constructor
  · intro h0
    have hm : max (h - A) 0 = 0 := (mul_eq_zero.1 h0).resolve_left hp.ne'
    have := le_max_left (h - A) 0
    linarith
  · intro hle
    rw [max_eq_right (by linarith), mul_zero]

end Liability

section Orbit

noncomputable def opOwn (a κ t Y x : ℝ) : ℝ := a * x - x ^ 2 / 2 - κ * x * Y - t * x

theorem opOwn_best (a κ t Y x : ℝ) : opOwn a κ t Y x ≤ opOwn a κ t Y (a - t - κ * Y) := by
  unfold opOwn
  nlinarith [sq_nonneg (x - (a - t - κ * Y))]

noncomputable def orbitW (m a x : ℝ) : ℝ := a * x - x ^ 2 / 2 - m * x ^ 2

theorem orbit_symmetric (n : ℕ) (a κ t x : ℝ) :
    opOwn a κ t (((n : ℝ) - 1) * x) x + t * x = orbitW (κ * ((n : ℝ) - 1)) a x := by
  unfold opOwn orbitW
  ring

theorem orbit_equilibrium {m a t x : ℝ} (h : x = a - t - m * x) : (1 + m) * x = a - t := by linarith

theorem orbitW_gap {m : ℝ} (hm : 0 ≤ m) (a x : ℝ) :
    orbitW m a (a / (1 + 2 * m)) - orbitW m a x = (1 / 2 + m) * (x - a / (1 + 2 * m)) ^ 2 := by
  have h1 : (1 + 2 * m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * m).ne'
  unfold orbitW
  field_simp
  ring

theorem orbit_overuse {m a : ℝ} (hm : 0 < m) (ha : 0 < a) : a / (1 + 2 * m) < a / (1 + m) :=
  div_lt_div_of_pos_left ha (by linarith) (by linarith)

theorem orbit_fee_exact {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    (1 + m) * (a / (1 + 2 * m)) = a - m * (a / (1 + 2 * m)) := by
  have h1 : (1 + 2 * m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * m).ne'
  field_simp
  ring

theorem orbit_fee_mono {a : ℝ} (ha : 0 ≤ a) {m m' : ℝ} (hm : 0 ≤ m) (hmm' : m ≤ m') :
    m * (a / (1 + 2 * m)) ≤ m' * (a / (1 + 2 * m')) := by
  have h1 : (0 : ℝ) < 1 + 2 * m := by linarith
  have h2 : (0 : ℝ) < 1 + 2 * m' := by linarith
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h1 h2]
  nlinarith

theorem orbit_no_crowding (a : ℝ) : (a - 0) / (1 + 0) = a / (1 + 2 * 0) := by norm_num

variable {W : World} {C : Contract W}

theorem orbitFee_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lF : C.Law} {m a t : ℝ} (hm : 0 ≤ m)
    (hF : lF ∈ C.feasible) (ht : t ≠ m * (a / (1 + 2 * m))) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = orbitW m a ((a - t) / (1 + m)))
    (hFw : ∀ s b, b ∈ G → C.welfare lF s b = orbitW m a (a / (1 + 2 * m)))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lF s b) : ¬ C.Justified lO := by
  have h1 : (1 + m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + m).ne'
  have h2 : (1 + 2 * m) ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * m).ne'
  have hx : (a - t) / (1 + m) ≠ a / (1 + 2 * m) := by
    intro he
    apply ht
    rw [div_eq_div_iff h1 h2] at he
    field_simp
    linear_combination (-1 : ℝ) * he
  have hgain : orbitW m a ((a - t) / (1 + m)) < orbitW m a (a / (1 + 2 * m)) := by
    have e := orbitW_gap hm a ((a - t) / (1 + m))
    have hsq : 0 < ((a - t) / (1 + m) - a / (1 + 2 * m)) ^ 2 := by
      have := sub_ne_zero.2 hx
      positivity
    have : 0 < (1 / 2 + m) * ((a - t) / (1 + m) - a / (1 + 2 * m)) ^ 2 := mul_pos (by linarith) hsq
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact General.not_justified_of_group_const hO hFw hgain hout hb₀ s₀ hF

end Orbit

section Kessler

def debris (γ K D0 : ℝ) (inflow : ℕ → ℝ) : ℕ → ℝ
  | 0 => D0
  | n + 1 => debris γ K D0 inflow n + γ * debris γ K D0 inflow n * (debris γ K D0 inflow n - K) + inflow n

theorem debris_ge_of_above {γ K D0 : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hD : K < D0)
    (hin : ∀ n, 0 ≤ inflow n) (n : ℕ) : D0 + n * (γ * D0 * (D0 - K)) ≤ debris γ K D0 inflow n := by
  have hδ : 0 < γ * D0 * (D0 - K) := mul_pos (mul_pos hγ (by linarith)) (by linarith)
  induction n with
  | zero => simp [debris]
  | succ n ih =>
    have hge : D0 ≤ debris γ K D0 inflow n := by
      have : (0 : ℝ) ≤ n * (γ * D0 * (D0 - K)) := mul_nonneg (Nat.cast_nonneg n) hδ.le
      linarith
    have hprod : D0 * (D0 - K) ≤ debris γ K D0 inflow n * (debris γ K D0 inflow n - K) :=
      mul_le_mul hge (by linarith) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hprod hγ.le
    simp only [debris]
    push_cast
    nlinarith [hin n]

theorem debris_tendsto {γ K D0 : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hD : K < D0)
    (hin : ∀ n, 0 ≤ inflow n) : Tendsto (debris γ K D0 inflow) atTop atTop := by
  have hδ : 0 < γ * D0 * (D0 - K) := mul_pos (mul_pos hγ (by linarith)) (by linarith)
  refine tendsto_atTop_mono (debris_ge_of_above hγ hK hD hin) ?_
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)

theorem debris_irreversible {γ K D0 : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hin : ∀ n, 0 ≤ inflow n)
    {N : ℕ} (hN : K < debris γ K D0 inflow N) (k : ℕ) : K < debris γ K D0 inflow (N + k) := by
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    rw [show N + (k + 1) = (N + k) + 1 by ring]
    simp only [debris]
    have h1 : 0 ≤ γ * debris γ K D0 inflow (N + k) * (debris γ K D0 inflow (N + k) - K) :=
      mul_nonneg (mul_nonneg hγ.le (by linarith)) (by linarith)
    linarith [hin (N + k)]

theorem debris_stays_below {γ K D0 Dbar : ℝ} {inflow : ℕ → ℝ} (hγ : 0 < γ) (hγK : γ * K ≤ 1) (hD : 0 < Dbar)
    (h0 : 0 ≤ D0) (h0' : D0 ≤ Dbar) (hin : ∀ n, 0 ≤ inflow n)
    (hcap : ∀ n, inflow n ≤ γ * Dbar * (K - Dbar)) (n : ℕ) :
    0 ≤ debris γ K D0 inflow n ∧ debris γ K D0 inflow n ≤ Dbar := by
  induction n with
  | zero => exact ⟨h0, h0'⟩
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih
    set x := debris γ K D0 inflow n with hx
    simp only [debris]
    rw [← hx]
    have hf0 : 0 ≤ x + γ * x * (x - K) := by
      have : γ * (K - x) ≤ 1 := by nlinarith
      nlinarith
    have hfD : 0 ≤ Dbar + γ * Dbar * (Dbar - K) := by
      have : γ * (K - Dbar) ≤ 1 := by nlinarith
      nlinarith
    have hcmp : Dbar * (x + γ * x * (x - K)) ≤ x * (Dbar + γ * Dbar * (Dbar - K)) := by
      have : Dbar * (x + γ * x * (x - K)) - x * (Dbar + γ * Dbar * (Dbar - K)) = Dbar * x * γ * (x - Dbar) := by
        ring
      have : Dbar * x * γ * (x - Dbar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hD.le hlo) hγ.le) (by linarith)
      linarith
    have hle : x + γ * x * (x - K) ≤ Dbar + γ * Dbar * (Dbar - K) := by
      have h3 : x * (Dbar + γ * Dbar * (Dbar - K)) ≤ Dbar * (Dbar + γ * Dbar * (Dbar - K)) :=
        mul_le_mul_of_nonneg_right hhi hfD
      have h4 : Dbar * (x + γ * x * (x - K)) ≤ Dbar * (Dbar + γ * Dbar * (Dbar - K)) := hcmp.trans h3
      exact le_of_mul_le_mul_left h4 hD
    constructor
    · linarith [hin n]
    · nlinarith [hcap n]

variable {W : World} {C : Contract W}

theorem superior_of_tipping {lc lu : C.Law} {t g L : ℝ} {N : ℕ} (hL : 0 < L) (hF : Contract.Continues C)
    (hfl : ∀ s b, t ≤ C.welfare lc s b)
    (hearly : ∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g)
    (hlate : ∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) :
    C.Superior lc lu := by
  classical
  refine superior_of_floor hfl ?_
  set M : ℕ → ℝ := fun T => ∑ b ∈ W.upto T, C.chance b with hM
  have key : ∀ T, N ≤ T → ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lu s b - t) ≤
      g * M N - L * (M T - M N) := by
    intro T hT
    have e1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lu s b - t) =
        ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1]
    have hsub : W.upto N ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
    rw [← Finset.sum_sdiff hsub]
    have h1 : ∑ b ∈ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g * M N := by
      rw [hM]
      simp only
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [mul_comm g]
      exact mul_le_mul_of_nonneg_left (hearly b (W.mem_upto.1 hb)) (C.chance_pos b).le
    have hd : M T - M N = ∑ b ∈ W.upto T \ W.upto N, C.chance b := by
      rw [hM]
      simp only
      rw [← Finset.sum_sdiff hsub]
      ring
    have h2 : ∑ b ∈ W.upto T \ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤
        -L * (M T - M N) := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hgen : N < W.gen b := by
        rw [Finset.mem_sdiff, W.mem_upto, W.mem_upto] at hb
        omega
      rw [mul_comm (-L)]
      exact mul_le_mul_of_nonneg_left (hlate b hgen) (C.chance_pos b).le
    linarith
  have hev : ∀ᶠ T in atTop, (g * M N + L * M N) / L < M T := hF.eventually_gt_atTop _
  filter_upwards [hev, eventually_ge_atTop N] with T hT hTN
  have h1 := key T hTN
  have h2 := (div_lt_iff₀ hL).1 hT
  nlinarith

theorem tipping_not_justified {lc lu : C.Law} {t g L : ℝ} {N : ℕ} (hL : 0 < L) (hF : Contract.Continues C)
    (hlc : lc ∈ C.feasible) (hfl : ∀ s b, t ≤ C.welfare lc s b)
    (hearly : ∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g)
    (hlate : ∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) :
    ¬ C.Justified lu :=
  fun h => h.2 lc hlc (superior_of_tipping hL hF hfl hearly hlate)

end Kessler

namespace Models

noncomputable def wOrbit (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 3 then 0 else if l then orbitW 1 3 (3 / (1 + 2 * 1)) else orbitW 1 3 ((3 - 0) / (1 + 1))

theorem orbit_consistent : ¬ (spaceC Bool Set.univ wOrbit fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wOrbit fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wOrbit fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨orbitFee_not_justified (G := {0, 1, 2}) (lF := true) (m := 1) (a := 3) (t := 0) zero_le_one
    (Set.mem_univ _) (by norm_num) (b₀ := 0) (by simp) (fun s b hb => ?_) (fun s b hb => ?_)
    (fun s b hb => ?_), spaceC_badMinority⟩
  · have : b ≠ 3 := by rintro rfl; simp at hb
    simp [wOrbit, this]
  · have : b ≠ 3 := by rintro rfl; simp at hb
    simp [wOrbit, this]
  · have : b = 3 := by fin_cases b <;> simp_all
    subst this
    simp [wOrbit]

theorem lineC_continues {L : Type} {F : Set L} {w : L → Fin 3 → ℕ → ℝ} {B : ℝ} {hw : ∀ l s n, |w l s n| ≤ B} :
    Contract.Continues (lineC L F w B hw) :=
  Catastrophe.continues_of_humans _ fun n => ⟨n, rfl, rfl, fun _ h => h⟩

noncomputable def wTip (l : Bool) (_ : Fin 3) (n : ℕ) : ℝ := if l then 1 else if n = 0 then 2 else 0

theorem wTip_bound (l : Bool) (s : Fin 3) (n : ℕ) : |wTip l s n| ≤ 2 := by
  unfold wTip
  split_ifs <;> norm_num

theorem tipping_consistent :
    (lineC Bool Set.univ wTip 2 wTip_bound).Superior true false ∧
      ¬ (lineC Bool Set.univ wTip 2 wTip_bound).Justified false ∧
      BadMinority (lineC Bool Set.univ wTip 2 wTip_bound) ∧
      Contract.Continues (lineC Bool Set.univ wTip 2 wTip_bound) := by
  have hsup : (lineC Bool Set.univ wTip 2 wTip_bound).Superior true false := by
    refine superior_of_tipping (t := 1) (g := 3) (L := 3) (N := 0) (by norm_num) lineC_continues
      (fun s b => by show (1 : ℝ) ≤ wTip true s b; simp [wTip]) (fun b hb => ?_) (fun b hb => ?_)
    · have h0 : (b : ℕ) = 0 := Nat.le_zero.1 hb
      show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * (wTip false s b - 1) ≤ 3
      norm_num [wTip, h0]
    · have h0 : (b : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.1 hb
      show ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ) * (wTip false s b - 1) ≤ -3
      norm_num [wTip, h0]
  exact ⟨hsup, fun h => h.2 true (Set.mem_univ _) hsup, lineC_badMinority, lineC_continues⟩

noncomputable def wTipF (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 1 else if genS b = 0 then 3 else 0

theorem tipping_needs_future : (spaceC Bool Set.univ wTipF fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wTipF fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wTipF, Fin.sum_univ_four, genS]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by simp [wTipF]) ⟨0, 2, by simp [wTipF, genS]⟩
    · exact superior_irrefl _

noncomputable def wRev (l : Bool) (_ : Fin 3) (n : ℕ) : ℝ := if l then 1 else if n = 0 then 3 else if n = 1 then 0 else 1

theorem wRev_bound (l : Bool) (s : Fin 3) (n : ℕ) : |wRev l s n| ≤ 3 := by
  unfold wRev
  split_ifs <;> norm_num

theorem tipping_needs_irreversible : (lineC Bool Set.univ wRev 3 wRev_bound).Justified false ∧
    (lineC Bool Set.univ wRev 3 wRev_bound).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [lineC_value, lineC_value]
      obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
      refine Finset.sum_lt_sum_of_nonempty univ_nonempty fun s _ => ?_
      simp only [Finset.sum_range_succ']
      norm_num [wRev]
      linarith
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by show (1 : ℝ) ≤ wRev true s b; simp [wRev])
        ⟨0, 1, by show wRev false 0 1 < 1; simp [wRev]⟩
    · exact superior_irrefl _

end Models

section Protection

variable {W : World} {C : Contract W}

structure Contamination (C : Contract W) (G : Finset W.Being) (o : W.Being) (lc lp : C.Law) (g : ℝ)
    (ℓ : C.State → ℝ) (m : ℝ) : Prop where
  o_not_mem : o ∉ G
  g_nonneg : 0 ≤ g
  ℓ_nonneg : ∀ s, 0 ≤ ℓ s
  gain : ∀ s b, b ∈ G → C.welfare lc s b = C.welfare lp s b + g
  harm : ∀ s, C.welfare lc s o = C.welfare lp s o - ℓ s
  rest : ∀ s b, b ∉ G → b ≠ o → C.welfare lc s b = C.welfare lp s b
  above : ∀ s b, b ∈ G → m ≤ C.welfare lp s b
  below : ∀ s, C.welfare lp s o ≤ m

theorem Contamination.regressive {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ} {ℓ : C.State → ℝ}
    {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) : Regressive C lc lp m :=
  General.regressive_of_group_one hC.g_nonneg hC.ℓ_nonneg hC.gain hC.harm hC.rest hC.above hC.below

theorem Contamination.superior_iff {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ} {ℓ : C.State → ℝ}
    {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s) :
    C.Superior lp lc ↔ g * mass C * ∑ b ∈ G, C.chance b ≤ C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s :=
  General.group_one_superior_iff_state hC.o_not_mem hloss hC.rest hC.gain hC.harm hC.regressive

theorem Contamination.not_justified {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ}
    {ℓ : C.State → ℝ} {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s)
    (hlp : lp ∈ C.feasible)
    (hle : g * mass C * ∑ b ∈ G, C.chance b ≤ C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s) :
    ¬ C.Justified lc :=
  fun h => h.2 lp hlp ((hC.superior_iff hloss).2 hle)

theorem Contamination.protection_not_beaten {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ}
    {ℓ : C.State → ℝ} {m : ℝ} (hC : Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s) :
    ¬ C.Superior lc lp := by
  obtain ⟨s, hs⟩ := hloss
  exact Contract.not_superior_of_regressive hC.regressive ⟨s, o, by rw [hC.harm s]; linarith⟩

end Protection

section OpenWorld

variable {α β : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hβ0 : 0 < β} {hβ1 : β < 1}

noncomputable def ppVeil (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (g L : ℝ) : OpenVeil (Standing.etWorld α β hα0 hα1 hβ0 hβ1) where
  Law := Bool
  feasible := Set.univ
  State := Bool
  states := univ
  mem_states := mem_univ
  prob s := if s then q else 1 - q
  prob_pos s := by cases s <;> simp <;> linarith
  welfare l s b := if l then (if b = 0 then g else if b = 3 ∧ s = true then -L else 0) else 0

theorem pp_value_sub (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (g L : ℝ) (φ : ℝ → ℝ) (T : ℕ) :
    (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).value T φ true -
        (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).value T φ false =
      (φ g - φ 0) - q * β * (φ 0 - φ (-L)) := by
  unfold OpenVeil.value
  rw [Standing.et_upto]
  simp [ppVeil, Standing.etWorld, Standing.etChance, Fin.sum_univ_four]
  ring

theorem et_precaution {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g L : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (hgL : g ≤ q * β * L) : (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Prefers false true := by
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L φ T
  have hmono : 0 ≤ φ 0 - φ (-L) := sub_nonneg.2 (hφ.1 (by linarith))
  have key : φ g - φ 0 ≤ q * β * (φ 0 - φ (-L)) := by
    rcases hg.eq_or_lt with h0 | hgpos
    · rw [← h0, sub_self]
      exact mul_nonneg (mul_nonneg hq0.le hβ0.le) hmono
    · have hs := hφ.2.slope_anti_adjacent (Set.mem_univ (-L)) (Set.mem_univ g) (by linarith : -L < 0) hgpos
      rw [sub_zero, zero_sub, neg_neg, div_le_div_iff₀ hgpos hL] at hs
      have h1 : (φ g - φ 0) * L ≤ q * β * (φ 0 - φ (-L)) * L := by nlinarith
      exact le_of_mul_le_mul_right h1 hL
  linarith

theorem et_contamination_not_justified {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g L : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (hgL : g < q * β * L) : (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Superior false true ∧
      ¬ (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Justified true := by
  have hsup : (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Superior false true := by
    refine ⟨et_precaution hg hL hgL.le, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L id T
    simp only [id] at e
    linarith
  exact ⟨hsup, fun h => h.2 false (Set.mem_univ _) hsup⟩

theorem et_band {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g L : ℝ} (hL : 0 < L) (hgL : q * β * L < g) :
    (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Justified true ∧
      (ppVeil α β hα0 hα1 hβ0 hβ1 q hq0 hq1 g L).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · rintro ⟨hp, -⟩
      obtain ⟨T, hT⟩ := (hp.apply id chooser_id).exists
      have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L id T
      simp only [id] at e
      linarith
    · rintro ⟨-, φ, -, h⟩
      obtain ⟨T, hT⟩ := h.exists
      exact lt_irrefl _ hT
  · cases l'
    · rintro ⟨-, φ, -, h⟩
      obtain ⟨T, hT⟩ := h.exists
      exact lt_irrefl _ hT
    · rintro ⟨hp, -⟩
      obtain ⟨T, hT⟩ := (hp.apply (fun x => min x 0) (chooser_min 0)).exists
      have e := pp_value_sub (hα0 := hα0) (hα1 := hα1) (hβ0 := hβ0) (hβ1 := hβ1) q hq0 hq1 g L
        (fun x => min x 0) T
      have h1 : min g 0 = 0 := min_eq_right (by nlinarith [mul_pos (mul_pos hq0 hβ0) hL])
      have h2 : min (-L) 0 = -L := min_eq_left (by linarith)
      simp only [h1, h2, min_self] at e
      nlinarith [mul_pos (mul_pos hq0 hβ0) hL]

end OpenWorld

section ColonyFloor

variable {W : World} {C : Contract W}

theorem colony_step {p : Place} {ê t a c ρ : ℝ} (hT : TangentsAt C p ê t a c ρ) {b : W.Being} {n : ℕ}
    (hb : W.place b = p) (hg : W.gen b = n) (l : C.Law) (s : C.State) :
    C.welfare l s b - t ≤ (a * ρ + c) * (C.env l s p n - ê) - a * (C.env l s p (n + 1) - ê) := by
  have hw := C.welfare_eq l s b
  rw [hb, hg] at hw
  have hgood := hT.good_le b hb (C.share l s b) (C.env l s p n) (C.share_nonneg l s b) (C.env_nonneg l s p n)
  have hsuf := C.suffering_nonneg l s b
  have hbud : C.share l s b ≤ C.use l s p n := by
    have := C.budget l s p n {b} fun b' hb' => by
      rw [Finset.mem_singleton] at hb'
      subst hb'
      exact ⟨hb, hg⟩
    simpa using this
  have hstep := C.env_step l s p n
  have hreg := hT.regen_le (C.env l s p n) (C.env_nonneg l s p n)
  have h1 : C.share l s b - (C.regen p ê - ê) ≤ ρ * (C.env l s p n - ê) - (C.env l s p (n + 1) - ê) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hT.a_nonneg
  nlinarith

theorem colony_sum_bound {p : Place} {ê t a c ρ : ℝ} (hT : TangentsAt C p ê t a c ρ) {rep : ℕ → W.Being} {n0 : ℕ}
    (hrep : ∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n) (l : C.Law) (s : C.State) (K : ℕ) :
    ∑ k ∈ range (K + 1), (C.welfare l s (rep (n0 + k)) - t) ≤
      a * C.env l s p n0 - a * C.env l s p (n0 + K + 1) -
        (a * (ρ - 1) + c) * ∑ k ∈ range (K + 1), (ê - C.env l s p (n0 + k)) := by
  induction K with
  | zero =>
    have := colony_step hT (hrep n0 le_rfl).1 (hrep n0 le_rfl).2 l s
    simp only [zero_add, Finset.sum_range_one, add_zero]
    nlinarith
  | succ K ih =>
    rw [Finset.sum_range_succ (fun k => C.welfare l s (rep (n0 + k)) - t) (K + 1),
      Finset.sum_range_succ (fun k => ê - C.env l s p (n0 + k)) (K + 1)]
    have := colony_step hT (hrep (n0 + (K + 1)) (by omega)).1 (hrep (n0 + (K + 1)) (by omega)).2 l s
    rw [show n0 + K + 1 = n0 + (K + 1) by ring] at ih
    rw [show n0 + (K + 1) + 1 = n0 + (K + 1) + 1 by ring]
    nlinarith

def RunsDownAt (C : Contract W) (p : Place) (n0 : ℕ) (ê : ℝ) (l : C.Law) : Prop :=
  Tendsto (fun K => ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (K + 1), (ê - C.env l s p (n0 + k))) atTop atTop

theorem colony_not_runsDown {p : Place} {ê t a c ρ : ℝ} (hM : MattersEnoughAt C p ê t a c ρ) {rep : ℕ → W.Being}
    {n0 : ℕ} {κ : ℝ} (hrep : ∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n)
    (huniq : ∀ b, W.place b = p → n0 ≤ W.gen b → b = rep (W.gen b))
    (hch : ∀ n, n0 ≤ n → C.chance (rep n) = κ) {l lS : C.Law} (hSf : lS ∈ C.feasible)
    (hout : ∀ s b, ¬ (W.place b = p ∧ n0 ≤ W.gen b) → C.welfare lS s b = C.welfare l s b)
    (hS : ∀ s b, W.place b = p → n0 ≤ W.gen b → t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDownAt C p n0 ê l := by
  classical
  intro hR
  have hκ : 0 < κ := hch n0 le_rfl ▸ C.chance_pos _
  set μ := a * (ρ - 1) + c with hμ
  set E0 := ∑ s ∈ C.states, C.prob s * C.env l s p n0 with hE0
  have hset : ∀ T, n0 ≤ T → (W.upto T).filter (fun b => W.place b = p ∧ n0 ≤ W.gen b) =
      (range (T - n0 + 1)).image (fun k => rep (n0 + k)) := by
    intro T hT
    ext b
    simp only [Finset.mem_filter, World.mem_upto, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hbT, hbp, hbn⟩
      refine ⟨W.gen b - n0, by omega, ?_⟩
      rw [show n0 + (W.gen b - n0) = W.gen b by omega]
      exact (huniq b hbp hbn).symm
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨h1, h2⟩ := hrep (n0 + k) (by omega)
      exact ⟨by rw [h2]; omega, h1, by rw [h2]; omega⟩
  have hshort : ∀ T, n0 ≤ T →
      ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter (fun b => W.place b = p ∧ n0 ≤ W.gen b),
          C.prob s * C.chance b * (C.welfare l s b - t) ≤
        κ * (a * E0 - μ * ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) := by
    intro T hT
    rw [hset T hT]
    have hinj : ∀ k ∈ range (T - n0 + 1), ∀ k' ∈ range (T - n0 + 1), rep (n0 + k) = rep (n0 + k') → k = k' := by
      intro k _ k' _ he
      have := congrArg W.gen he
      rw [(hrep _ (by omega)).2, (hrep _ (by omega)).2] at this
      omega
    have e1 : ∀ s, ∑ b ∈ (range (T - n0 + 1)).image (fun k => rep (n0 + k)),
        C.prob s * C.chance b * (C.welfare l s b - t) =
          C.prob s * κ * ∑ k ∈ range (T - n0 + 1), (C.welfare l s (rep (n0 + k)) - t) := by
      intro s
      rw [Finset.sum_image hinj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hch (n0 + k) (by omega)]
    rw [Finset.sum_congr rfl fun s _ => e1 s]
    calc ∑ s ∈ C.states, C.prob s * κ * ∑ k ∈ range (T - n0 + 1), (C.welfare l s (rep (n0 + k)) - t)
        ≤ ∑ s ∈ C.states, C.prob s * κ * (a * C.env l s p n0 -
            μ * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hb := colony_sum_bound hM.tangents hrep l s (T - n0)
          have hpos : 0 ≤ a * C.env l s p (n0 + (T - n0) + 1) :=
            mul_nonneg hM.tangents.a_nonneg (C.env_nonneg l s p _)
          have hw : 0 ≤ C.prob s * κ := mul_nonneg (C.prob_pos s).le hκ.le
          exact mul_le_mul_of_nonneg_left (by linarith) hw
      _ = κ * (a * E0 - μ * ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) := by
          rw [Finset.sum_congr rfl fun s _ => (show C.prob s * κ * (a * C.env l s p n0 -
              μ * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) =
              κ * a * (C.prob s * C.env l s p n0) -
                κ * μ * (C.prob s * ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k))) by ring),
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hE0]
          ring
  have hev : ∀ᶠ T in atTop, a * E0 / μ < ∑ s ∈ C.states, C.prob s *
      ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k)) :=
    (hR.comp (tendsto_sub_atTop_nat n0)).eventually_gt_atTop _
  have hsup : C.Superior lS l := by
    refine superior_of_floorWhere (P := fun b => W.place b = p ∧ n0 ≤ W.gen b) hout
      (fun s b hb => hS s b hb.1 hb.2) ?_
    filter_upwards [hev, eventually_ge_atTop n0] with T hT hTn
    have h1 := hshort T hTn
    have h2 := (div_lt_iff₀ hM.margin).1 hT
    have h3 : a * E0 - μ * ∑ s ∈ C.states, C.prob s *
        ∑ k ∈ range (T - n0 + 1), (ê - C.env l s p (n0 + k)) < 0 := by nlinarith
    nlinarith
  exact h.2 lS hSf hsup

theorem runsDownAt_of_below [Nonempty C.State] {p : Place} {n0 : ℕ} {ê δ : ℝ} {l : C.Law} (hδ : 0 < δ)
    (h : ∀ s, ∀ᶠ n in atTop, C.env l s p n ≤ ê - δ) : RunsDownAt C p n0 ê l := by
  have h' : ∀ᶠ n in atTop, ∀ s ∈ C.states, C.env l s p n ≤ ê - δ :=
    (Filter.eventually_all_finset _).2 fun s _ => h s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  have hP : 0 < ∑ s ∈ C.states, C.prob s := by
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  set D : ℕ → ℝ := fun K => ∑ s ∈ C.states, C.prob s * ∑ k ∈ range (K + 1), (ê - C.env l s p (n0 + k)) with hD
  have hgrow : ∀ m : ℕ, D N + m * δ * ∑ s ∈ C.states, C.prob s ≤ D (N + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : D (N + (m + 1)) = D (N + m) + ∑ s ∈ C.states, C.prob s * (ê - C.env l s p (n0 + (N + m + 1))) := by
        rw [hD]
        simp only
        rw [show N + (m + 1) + 1 = (N + m + 1) + 1 by ring, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_range_succ]; ring
      have hlow : δ * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * (ê - C.env l s p (n0 + (N + m + 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have := hN (n0 + (N + m + 1)) (by omega) s hs
        nlinarith [C.prob_pos s]
      rw [hstep]
      push_cast
      nlinarith
  unfold RunsDownAt
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - D N) / (δ * ∑ s ∈ C.states, C.prob s))
  refine ⟨N + m, fun T hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hk := hgrow (m + k)
  rw [div_lt_iff₀ (mul_pos hδ hP)] at hm
  rw [show N + (m + k) = N + m + k by ring] at hk
  have : (0 : ℝ) ≤ k * δ * ∑ s ∈ C.states, C.prob s := by positivity
  push_cast at hk
  show B ≤ D (N + m + k)
  nlinarith

theorem colony_protectsEnvForGood [Nonempty C.State] {p : Place} {e0 t a c ρ : ℝ}
    (hM : MattersEnoughAt C p e0 t a c ρ) {rep : ℕ → W.Being} {n0 : ℕ} {κ : ℝ}
    (hrep : ∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n)
    (huniq : ∀ b, W.place b = p → n0 ≤ W.gen b → b = rep (W.gen b))
    (hch : ∀ n, n0 ≤ n → C.chance (rep n) = κ) {l lS : C.Law} (hSf : lS ∈ C.feasible)
    (hout : ∀ s b, ¬ (W.place b = p ∧ n0 ≤ W.gen b) → C.welfare lS s b = C.welfare l s b)
    (hS : ∀ s b, W.place b = p → n0 ≤ W.gen b → t ≤ C.welfare lS s b) (h : C.Justified l) :
    NotBelowForGoodAt C p e0 l :=
  fun ⟨_, hδ, hb⟩ => colony_not_runsDown hM hrep huniq hch hSf hout hS h (runsDownAt_of_below (n0 := n0) hδ hb)

end ColonyFloor

namespace Models

def cplace (n : ℕ) : Place := if n = 0 then .earth else .colony 0

abbrev cw : World where
  Being := ℕ
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place := cplace
  gen b := b
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_singleton 0⟩
  animal_sentient _ h := by cases h
  animal_not_party _ h := by cases h
  earth_now b hb := by
    show cplace b = .earth
    have : b = 0 := hb
    simp [cplace, this]
  finite_upto T := Set.finite_le_nat T
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

noncomputable def cshare (E : Environment.Economy) (l : E.Law) (n : ℕ) : ℝ := if n = 0 then 0 else E.share l n

noncomputable def cenv (E : Environment.Economy) (l : E.Law) (p : Place) (n : ℕ) : ℝ :=
  if p = .colony 0 then Environment.envPath E.R E.e0 (E.use l) n else E.e0

noncomputable def cuse (E : Environment.Economy) (l : E.Law) (p : Place) (n : ℕ) : ℝ :=
  if p = .colony 0 then E.use l n else 0

theorem cshare_nonneg (E : Environment.Economy) (l : E.Law) (n : ℕ) : 0 ≤ cshare E l n := by
  unfold cshare
  split_ifs
  exacts [le_rfl, E.share_nonneg l n]

theorem cuse_nonneg (E : Environment.Economy) (l : E.Law) (p : Place) (n : ℕ) : 0 ≤ cuse E l p n := by
  unfold cuse
  split_ifs
  exacts [(E.share_nonneg l n).trans (E.share_le_use l n), le_rfl]

noncomputable abbrev colC (E : Environment.Economy) : Contract cw :=
  Assemble.assemble E.Law E.feasible
    { State := Fin 3, states := univ, bad := bad3, some_bad := fun s => ⟨s.val, bad3_self s⟩
      some_good := fun s => ⟨s.val + 1, trivial, not_bad3_succ s⟩
      bad_possible := fun b _ => ⟨⟨_, bad3_mod b⟩, ⟨_, not_bad3_mod_succ b⟩⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    { welfare := fun l _ n => E.G (cshare E l n) (cenv E l (cplace n) n) - 0, suffering := fun _ _ _ => 0
      share := fun l _ n => cshare E l n, good := fun _ x e => E.G x e, env := fun l _ p n => cenv E l p n
      use := fun l _ p n => cuse E l p n, regen := fun p => if p = .colony 0 then E.R else id
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ e => E.G_mono_share e
      good_mono_env := fun _ x => E.G_mono_env x
      use_nonneg := fun l _ p n => by
        unfold cuse
        split_ifs
        exacts [(E.share_nonneg l n).trans (E.share_le_use l n), le_rfl]
      env_nonneg := fun l _ p n => by
        unfold cenv
        split_ifs
        exacts [E.env_nonneg l n, E.e0_nonneg]
      env_step := fun l _ p n => by
        unfold cenv cuse
        split_ifs <;> simp [Environment.envPath]
      regen_mono := fun p => by
        split_ifs
        exacts [E.R_mono, monotone_id]
      share_nonneg := fun l _ n => by
        unfold cshare
        split_ifs
        exacts [le_rfl, E.share_nonneg l n]
      budget := fun l _ p n g hg => by
        by_cases hng : n ∈ g
        · have hsub : g ⊆ {n} := fun b hb => Finset.mem_singleton.2 (hg b hb).2
          have hle : ∑ b ∈ g, cshare E l b ≤ cshare E l n := by
            calc ∑ b ∈ g, cshare E l b ≤ ∑ b ∈ ({n} : Finset ℕ), cshare E l b :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => cshare_nonneg E l b
              _ = cshare E l n := Finset.sum_singleton _ _
          refine hle.trans ?_
          by_cases hn : n = 0
          · rw [show cshare E l n = 0 by simp [cshare, hn]]
            exact cuse_nonneg E l p n
          · have hp : p = .colony 0 := by rw [← (hg n hng).1]; simp [cplace, hn]
            simp only [cshare, cuse, hn, hp, ite_true, ite_false]
            exact E.share_le_use l n
        · have h0 : ∑ b ∈ g, cshare E l b = 0 :=
            Finset.sum_eq_zero fun b hb => absurd ((show b = n from (hg b hb).2) ▸ hb) hng
          rw [h0]
          exact cuse_nonneg E l p n }

theorem colC_badMinority (E : Environment.Economy) : BadMinority (colC E) := by
  refine ⟨fun b _ => ?_⟩
  have h1 : Contract.pBad (colC E) b = 1 := bad3_sum b
  rw [h1]
  show (2 : ℝ) * 1 < ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  norm_num

theorem colC_mattersEnough : MattersEnoughAt (colC Environment.dipE) (.colony 0) 2 3 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b _ x e _ _ => by
        show x + e ≤ 3 + 1 * (x - ((if Place.colony 0 = Place.colony 0 then (fun e : ℝ => e + 1) else id) 2 - 2)) +
          1 * (e - 2)
        simp
        linarith
      regen_le := fun e _ => by
        show (if Place.colony 0 = Place.colony 0 then (fun e : ℝ => e + 1) else id) e ≤
          (if Place.colony 0 = Place.colony 0 then (fun e : ℝ => e + 1) else id) 2 + 1 * (e - 2)
        simp
        linarith }
  margin := by norm_num

theorem colC_sustain (s : Fin 3) {n : ℕ} (hn : n ≠ 0) : (colC Environment.dipE).welfare true s n = 3 := by
  show Environment.dipE.G (cshare Environment.dipE true n) (cenv Environment.dipE true (cplace n) n) - 0 = 3
  have hp : cplace n = .colony 0 := by simp [cplace, hn]
  rw [hp]
  simp only [cshare, cenv, hn, ite_false, ite_true]
  rw [Environment.envDip_true]
  norm_num [Environment.useDip]

theorem colony_floor_consistent :
    MattersEnoughAt (colC Environment.dipE) (.colony 0) 2 3 1 1 1 ∧ BadMinority (colC Environment.dipE) ∧
      ∀ l, (colC Environment.dipE).Justified l → NotBelowForGoodAt (colC Environment.dipE) (.colony 0) 2 l := by
  refine ⟨colC_mattersEnough, colC_badMinority _, fun l hl => ?_⟩
  have : Nonempty (colC Environment.dipE).State := ⟨(0 : Fin 3)⟩
  refine colony_protectsEnvForGood colC_mattersEnough (rep := id) (n0 := 1) (κ := 1)
    (fun n hn => ⟨by show cplace n = _; simp [cplace]; omega, rfl⟩) (fun b _ _ => rfl) (fun _ _ => rfl)
    (lS := true) (Set.mem_univ _) (fun s b hb => ?_) (fun s b _ hb => ?_) hl
  · have hb0 : b = 0 := by
      by_contra hne
      exact hb ⟨by show cplace b = _; simp [cplace, hne], Nat.one_le_iff_ne_zero.2 hne⟩
    subst hb0
    show Environment.dipE.G (cshare Environment.dipE true 0) (cenv Environment.dipE true (cplace 0) 0) - 0 =
      Environment.dipE.G (cshare Environment.dipE l 0) (cenv Environment.dipE l (cplace 0) 0) - 0
    simp [cshare, cenv, cplace]
  · rw [colC_sustain s (Nat.one_le_iff_ne_zero.1 hb)]

end Models

section Bodies

variable {W : World} {C : Contract W}

theorem fast_parts_split (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : International.LightDelay C V delay site response)
    (hU : International.UnableBeaten C V) {l : C.Law} (hl : C.Justified l) {t₁ t₂ : C.Task}
    (h₁ : International.Fast delay site response t₁) (h₂ : International.Fast delay site response t₂)
    (hne : site t₁ ≠ site t₂) :
    V.seat (C.assigned l t₁) = site t₁ ∧ V.seat (C.assigned l t₂) = site t₂ ∧
      C.assigned l t₁ ≠ C.assigned l t₂ := by
  have e₁ := International.Justified.decides_at_site V hD hU hl h₁
  have e₂ := International.Justified.decides_at_site V hD hU hl h₂
  refine ⟨e₁, e₂, fun he => hne ?_⟩
  rw [← e₁, ← e₂, he]

theorem no_level_spans {L : Type*} {can : L → Prop} {seat : L → Place} {delay : Place → Place → ℝ}
    {p₁ p₂ : Place} {r : ℝ} (hne : p₁ ≠ p₂) (hcan : ∀ j, can j → delay (seat j) p₁ ≤ r ∧ delay (seat j) p₂ ≤ r)
    (hfar : ∀ q q', q ≠ q' → r < delay q q') : ∀ j, ¬ can j := by
  intro j hj
  obtain ⟨h1, h2⟩ := hcan j hj
  by_cases hs : seat j = p₁
  · have := hfar (seat j) p₂ (by rw [hs]; exact hne)
    linarith
  · have := hfar (seat j) p₁ hs
    linarith

theorem shared_reaches_both (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task}
    {b₁ b₂ : W.Being} (h₁ : b₁ ∈ C.affected t) (h₂ : b₂ ∈ C.affected t) :
    b₁ ∈ C.scope (C.assigned l t) ∧ b₂ ∈ C.scope (C.assigned l t) :=
  ⟨(hP4 t).1.1 h₁, (hP4 t).1.1 h₂⟩

theorem independence_iff {li lu : C.Law} (hi : li ∈ C.feasible) (hu : lu ∈ C.feasible)
    (h : ∀ s b, C.welfare li s b = C.welfare lu s b) : C.Justified li ↔ C.Justified lu :=
  General.justified_iff_congr hi hu fun s b => (h s b).symm

theorem union_not_justified {li lu : C.Law} (hi : li ∈ C.feasible) (hle : ∀ s b, C.welfare lu s b ≤ C.welfare li s b)
    {s₀ : C.State} {b₀ : W.Being} (hlt : C.welfare lu s₀ b₀ < C.welfare li s₀ b₀) : ¬ C.Justified lu :=
  not_justified_of_better hi hle ⟨s₀, b₀, hlt⟩

theorem trade_pays_iff (p₁ p₂ τ : ℝ) : (∃ π, 0 < π - p₁ - τ ∧ 0 < p₂ - π) ↔ τ < p₂ - p₁ := by
  constructor
  · rintro ⟨π, h1, h2⟩
    linarith
  · intro h
    exact ⟨(p₁ + τ + p₂) / 2, by linarith, by linarith⟩

end Bodies

section Transfers

variable {W : World} {C : Contract W}

theorem overshoot_superior {l l' : C.Law} {gv rc : W.Being} (hne : gv ≠ rc) (hch : C.chance gv = C.chance rc)
    {d g : ℝ} (hg : 0 ≤ g) (hgd : g < d) (hgv : ∀ s, C.welfare l s gv = C.welfare l' s gv - d)
    (hrc : ∀ s, C.welfare l s rc = C.welfare l' s rc + g)
    (hover : ∀ s, C.welfare l' s gv - d ≤ C.welfare l' s rc)
    (hrest : ∀ s b, b ≠ gv → b ≠ rc → C.welfare l s b = C.welfare l' s b) [Nonempty C.State] :
    C.Superior l' l := by
  classical
  refine superior_of_groupState (G := {gv, rc}) (fun s b hb => ?_) (fun φ hφ s => ?_) ⟨id, chooser_id, ?_⟩
  · have h1 : b ≠ gv := fun e => hb (by simp [e])
    have h2 : b ≠ rc := fun e => hb (by simp [e])
    exact (hrest s b h1 h2).symm
  · rw [Finset.sum_pair hne, Finset.sum_pair hne, hgv s, hrc s, hch]
    have := lossy_transfer_le hφ hg hgd.le (hover s)
    nlinarith [C.chance_pos rc]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    refine ⟨s, ?_⟩
    rw [Finset.sum_pair hne, Finset.sum_pair hne, hgv s, hrc s, hch]
    simp only [id]
    nlinarith [C.chance_pos rc]

end Transfers

section Review

variable {W : World} {C : Contract W}

theorem Justified.review_at_site (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : RoundTrip C V delay site response) (hU : International.UnableBeaten C V)
    {l : C.Law} (hl : C.Justified l) {t : C.Task}
    (hfast : ∀ q, q ≠ site t → response t < delay (site t) q + delay q (site t)) :
    V.seat (C.assigned l t) = site t := by
  have hcan : V.can (C.assigned l t) t := by
    by_contra hc
    obtain ⟨l', hl', hs⟩ := hU.beaten l t hl.1 hc
    exact hl.2 l' hl' hs
  by_contra hne
  exact absurd (hD.can_rt _ t hcan) (not_le.2 (hfast _ hne))

theorem stay_util_iff {le ls : C.Law} {L Wn : W.Being} (hne : L ≠ Wn) {hw dw : C.State → ℝ}
    (hL : ∀ s, C.welfare le s L = C.welfare ls s L - hw s) (hW : ∀ s, C.welfare le s Wn = C.welfare ls s Wn + dw s)
    (hrest : ∀ s b, b ≠ L → b ≠ Wn → C.welfare le s b = C.welfare ls s b) :
    (∀ᶠ T in atTop, C.value T id le < C.value T id ls) ↔
      C.chance Wn * ∑ s ∈ C.states, C.prob s * dw s < C.chance L * ∑ s ∈ C.states, C.prob s * hw s := by
  classical
  have hS : ∀ s b, b ∉ ({L, Wn} : Finset W.Being) → C.welfare ls s b = C.welfare le s b := fun s b hb =>
    (hrest s b (fun e => hb (by simp [e])) (fun e => hb (by simp [e]))).symm
  have hdelta : delta C {L, Wn} id ls le =
      C.chance L * ∑ s ∈ C.states, C.prob s * hw s - C.chance Wn * ∑ s ∈ C.states, C.prob s * dw s := by
    unfold delta
    simp only [id]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair hne, hL s, hW s]
    ring
  have hev := eventually_value_sub {L, Wn} hS id
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    rw [hdelta] at h2
    linarith
  · intro h
    exact hev.mono fun T hT => by rw [hdelta] at hT; linarith

end Review

namespace Models

def seatS : Fin 3 → Place := ![.colony 0, .earth, .earth]

noncomputable def delayS (p q : Place) : ℝ := if p = q then 0 else 200

def responseS : Fin 3 → ℝ := ![100, 100, 10000]

noncomputable abbrev spanC : Contract sw :=
  spaceC (Fin 3 → Fin 3) Set.univ (fun l _ _ => ((univ.filter fun t => l t = t).card : ℝ)) fun l => l

noncomputable def spanV : Levels spanC where
  move l t j := Function.update l t j
  move_assigned l t j := by simp
  can j t := j = t
  seat := seatS

theorem span_consistent :
    International.LightDelay spanC spanV delayS seatS responseS ∧ RoundTrip spanC spanV delayS seatS responseS ∧
      International.UnableBeaten spanC spanV ∧ BadMinority spanC ∧
      ∀ l, spanC.Justified l → spanV.seat (spanC.assigned l 0) = .colony 0 ∧
        spanV.seat (spanC.assigned l 1) = .earth := by
  have hD : International.LightDelay spanC spanV delayS seatS responseS :=
    ⟨fun j t (h : j = t) => by subst h; fin_cases j <;> simp [spanV, delayS, seatS, responseS]⟩
  have hU : International.UnableBeaten spanC spanV := by
    refine ⟨fun l t _ hc => ⟨Function.update l t t, Set.mem_univ _, superior_of_paretoBetter ⟨?_, ?_⟩⟩⟩
    · have hsub : (univ.filter fun t' => l t' = t') ⊆ (univ.filter fun t' => Function.update l t t t' = t') := by
        intro t' ht'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
        by_cases h : t' = t
        · subst h; simp
        · rw [Function.update_of_ne h]; exact ht'
      intro s b
      show ((univ.filter fun t' => l t' = t').card : ℝ) ≤ ((univ.filter fun t' => Function.update l t t t' = t').card : ℝ)
      exact_mod_cast Finset.card_le_card hsub
    · refine ⟨0, 0, ?_⟩
      have hss : (univ.filter fun t' => l t' = t') ⊂ (univ.filter fun t' => Function.update l t t t' = t') := by
        rw [Finset.ssubset_iff_of_subset]
        · have hc' : ¬ l t = t := hc
          exact ⟨t, by simp, by simpa using hc'⟩
        · intro t' ht'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
          by_cases h : t' = t
          · subst h; simp
          · rw [Function.update_of_ne h]; exact ht'
      show ((univ.filter fun t' => l t' = t').card : ℝ) < ((univ.filter fun t' => Function.update l t t t' = t').card : ℝ)
      exact_mod_cast Finset.card_lt_card hss
  refine ⟨hD, ⟨fun j t (h : j = t) => by subst h; fin_cases j <;> simp [spanV, delayS, seatS, responseS]⟩, hU,
    spaceC_badMinority, fun l hl => ?_⟩
  have hf0 : International.Fast (C := spanC) delayS seatS responseS 0 := fun q hq => by
    simp [delayS, hq, responseS]; norm_num
  have hf1 : International.Fast (C := spanC) delayS seatS responseS 1 := fun q hq => by
    simp [delayS, hq, responseS]; norm_num
  obtain ⟨e0, e1, -⟩ := fast_parts_split spanV hD hU hl hf0 hf1 (by simp [seatS])
  exact ⟨by rw [e0]; simp [seatS], by rw [e1]; simp [seatS]⟩

noncomputable def wTr (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 2 else 4) else if b = 3 then (if l then 1 else 0) else 1

theorem transfer_band : (spaceC Bool Set.univ wTr fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wTr fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      norm_num [wTr, Fin.sum_univ_four]
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by fin_cases b <;> simp [wTr])
        ⟨0, 3, by simp [wTr]⟩
    · exact superior_irrefl _

noncomputable def wOver (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 0 else 4) else if b = 3 then (if l then 2 else 0) else 1

theorem overshoot_consistent : (spaceC Bool Set.univ wOver fun _ _ => 2).Superior false true ∧
    BadMinority (spaceC Bool Set.univ wOver fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wOver fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨overshoot_superior (gv := 0) (rc := 3) (d := 4) (g := 2) (by decide) rfl (by norm_num) (by norm_num)
    (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s b h0 h3 => ?_), spaceC_badMinority⟩
  · show wOver true s 0 = wOver false s 0 - 4
    norm_num [wOver]
  · show wOver true s 3 = wOver false s 3 + 2
    norm_num [wOver]
  · show wOver false s 0 - 4 ≤ wOver false s 3
    norm_num [wOver]
  · show wOver true s b = wOver false s b
    simp [wOver, h0, h3]

noncomputable def wInd (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 1 else if b = 3 then 2 else 0

theorem independence_needs_treaty : (spaceC Bool Set.univ wInd fun _ _ => 2).Superior true false ∧
    ¬ (spaceC Bool Set.univ wInd fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wInd fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wInd fun _ _ => 2).Superior true false := by
    refine superior_of_equalize (G := univ) (m := fun _ => 1) (w0 := 1) (fun _ _ => rfl)
      (fun s b _ => by simp [wInd]) (fun s => ?_) (fun s b hb => absurd (mem_univ b) hb)
      ⟨0, 0, mem_univ _, by simp [wInd]⟩
    show ∑ b : B4, wInd false s b ≤ (univ : Finset B4).card * 1
    norm_num [wInd, Fin.sum_univ_four]
  exact ⟨hsup, fun h => h.2 true (Set.mem_univ _) hsup, spaceC_badMinority⟩

end Models

namespace Models

noncomputable def wTrust (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if l then 1 / 2 else if genS b = 0 then 1 else 0

theorem trust_consistent : (spaceC Bool Set.univ wTrust fun _ _ => 2).Superior true false ∧
    BadMinority (spaceC Bool Set.univ wTrust fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ wTrust fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨superior_of_trust (P := {0, 1}) (L := {2, 3}) (x := 0) (R := 2) (w0 := 1) (by decide) (by simp) (by simp)
    (by norm_num) (fun _ _ => rfl) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_),
    spaceC_badMinority⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [wTrust, genS]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [wTrust, genS]
  · show wTrust true s b = 0 + 2 / (({0, 1} ∪ {2, 3} : Finset B4).card : ℝ)
    rw [show ({0, 1} ∪ {2, 3} : Finset B4).card = 4 from by decide]
    norm_num [wTrust]
  · exact absurd (by fin_cases b <;> simp) hb

noncomputable def wCont (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 3 then (if l ∧ s = 0 then -1 else 0) else if b = 0 then (if l then 1 + 1 / 8 else 1) else 1

theorem contamination_consistent :
    Contamination (spaceC Bool Set.univ wCont fun _ _ => 2) {0} 3 true false (1 / 8)
        (fun s => if s = 0 then 1 else 0) 0 ∧
      ¬ (spaceC Bool Set.univ wCont fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wCont fun _ _ => 2) := by
  have hC : Contamination (spaceC Bool Set.univ wCont fun _ _ => 2) {0} 3 true false (1 / 8)
      (fun s => if s = 0 then 1 else 0) 0 :=
    { o_not_mem := by decide
      g_nonneg := by norm_num
      ℓ_nonneg := fun s => by split_ifs <;> norm_num
      gain := fun s b hb => by
        rw [Finset.mem_singleton] at hb
        subst hb
        show wCont true s 0 = wCont false s 0 + 1 / 8
        norm_num [wCont]
      harm := fun s => by
        show wCont true s 3 = wCont false s 3 - (if s = 0 then 1 else 0)
        by_cases h : s = 0 <;> simp [wCont, h]
      rest := fun s b hb h3 => by
        rw [Finset.mem_singleton] at hb
        show wCont true s b = wCont false s b
        simp [wCont, hb, h3]
      above := fun s b hb => by
        rw [Finset.mem_singleton] at hb
        subst hb
        show (0 : ℝ) ≤ wCont false s 0
        norm_num [wCont]
      below := fun s => by
        show wCont false s 3 ≤ 0
        norm_num [wCont] }
  refine ⟨hC, hC.not_justified ⟨0, by norm_num⟩ (Set.mem_univ _) ?_, spaceC_badMinority⟩
  simp only [Contract.mass]
  norm_num [Fin.sum_univ_four]

@[deprecated (since := "2026-12-11")] alias line_use_nonneg := Environment.Line.line_use_nonneg
@[deprecated (since := "2026-12-11")] alias bad3 := Environment.Line.bad3
@[deprecated (since := "2026-12-11")] alias bad3_self := Environment.Line.bad3_self
@[deprecated (since := "2026-12-11")] alias not_bad3_succ := Environment.Line.not_bad3_succ
@[deprecated (since := "2026-12-11")] alias bad3_mod := Environment.Line.bad3_mod
@[deprecated (since := "2026-12-11")] alias not_bad3_mod_succ := Environment.Line.not_bad3_mod_succ
@[deprecated (since := "2026-12-11")] alias bad3_sum := Environment.Line.bad3_sum
@[deprecated (since := "2026-12-11")] alias lineC := Environment.Line.lineC
@[deprecated (since := "2026-12-11")] alias lineC_value := Environment.Line.lineC_value
@[deprecated (since := "2026-12-11")] alias lineC_badMinority := Environment.Line.lineC_badMinority
@[deprecated (since := "2026-12-11")] alias B4 := Worlds.Space4.B4
@[deprecated (since := "2026-12-11")] alias placeS := Worlds.Space4.placeS
@[deprecated (since := "2026-12-11")] alias genS := Worlds.Space4.genS
@[deprecated (since := "2026-12-11")] alias sw := Worlds.Space4.sw
@[deprecated (since := "2026-12-11")] alias scopeS := Worlds.Space4.scopeS
@[deprecated (since := "2026-12-11")] alias affectedS := Worlds.Space4.affectedS
@[deprecated (since := "2026-12-11")] alias spaceC := Worlds.Space4.spaceC
@[deprecated (since := "2026-12-11")] alias spaceC_badMinority := Worlds.Space4.spaceC_badMinority
@[deprecated (since := "2026-12-11")] alias upto_sw := Worlds.Space4.upto_sw
@[deprecated (since := "2026-12-11")] alias spaceC_value := Worlds.Space4.spaceC_value

end Models

@[deprecated (since := "2026-12-11")] alias trust_superior := Contract.superior_of_trust
@[deprecated (since := "2026-12-11")] alias superior_of_floorWhere := Contract.superior_of_floorWhere
@[deprecated (since := "2026-12-11")] alias incr_anti := Contract.incr_anti_add
@[deprecated (since := "2026-12-11")] alias lossy_transfer_le := Contract.lossy_transfer_le
@[deprecated (since := "2026-12-11")] alias RoundTrip := International.RoundTrip
@[deprecated (since := "2026-12-11")] alias NotBelowForGoodAt := Environment.NotBelowForGoodAt
@[deprecated (since := "2026-12-11")] alias TangentsAt := Environment.TangentsAt
@[deprecated (since := "2026-12-11")] alias MattersEnoughAt := Environment.MattersEnoughAt
@[deprecated (since := "2026-12-11")] alias MattersEnoughAt.ofEarth := Environment.MattersEnoughAt.ofEarth

end Lex.Space
