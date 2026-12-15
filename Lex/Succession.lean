import Lex.PropertyII
import Lex.TaxBases
import Lex.Family
import Lex.Obligations
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.Succession

open Contract

section Intestacy

variable {ι α : Type*} [DecidableEq α]

noncomputable def defaultCost (D : Finset ι) (wish : ι → α) (k : ℝ) (d : α) : ℝ :=
  k * ((D.filter fun i => ¬ wish i = d).card : ℝ)

def followers (D : Finset ι) (wish : ι → α) (d : α) : ℕ :=
  (D.filter fun i => wish i = d).card

theorem defaultCost_eq (D : Finset ι) (wish : ι → α) (k : ℝ) (d : α) :
    defaultCost D wish k d = k * ((D.card : ℝ) - followers D wish d) := by
  have h := Finset.card_filter_add_card_filter_not (s := D) (fun i => wish i = d)
  have h' : ((D.filter fun i => ¬ wish i = d).card : ℝ) = (D.card : ℝ) - (followers D wish d : ℝ) := by
    unfold followers
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  unfold defaultCost
  rw [h']

theorem defaultCost_le_iff {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d d' : α} :
    defaultCost D wish k d ≤ defaultCost D wish k d' ↔ followers D wish d' ≤ followers D wish d := by
  rw [defaultCost_eq, defaultCost_eq]
  constructor
  · intro h
    have h1 := le_of_mul_le_mul_left h hk
    have : (followers D wish d' : ℝ) ≤ followers D wish d := by linarith
    exact_mod_cast this
  · intro h
    have : (followers D wish d' : ℝ) ≤ followers D wish d := by exact_mod_cast h
    nlinarith

theorem defaultCost_lt_iff {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d d' : α} :
    defaultCost D wish k d < defaultCost D wish k d' ↔ followers D wish d' < followers D wish d := by
  rw [← not_le, ← not_le, defaultCost_le_iff hk]

theorem mode_minimizes {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d : α}
    (hmode : ∀ d', followers D wish d' ≤ followers D wish d) (d' : α) :
    defaultCost D wish k d ≤ defaultCost D wish k d' :=
  (defaultCost_le_iff hk).2 (hmode d')

variable {W : World} {C : Contract W}

theorem minority_default_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {lDef : α → C.Law} {d d' : α}
    (hS : Contract.SharesGain C G (lDef d') (lDef d))
    {κ : C.State → ℝ} (htot : ∀ x s, total C G (lDef x) s = κ s - defaultCost D wish k x)
    (hout : ∀ s b, b ∉ G → C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b)
    (hfew : followers D wish d' < followers D wish d) : ¬ C.Justified (lDef d') :=
  hS.costlier_not_justified hout (htot d') (htot d) ((defaultCost_lt_iff hk).2 hfew)

theorem minority_default_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : Transfers C G)
    {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {lDef : α → C.Law} {d d' : α} (hd : lDef d ∈ C.feasible)
    {κ : C.State → ℝ} (htot : ∀ x s, total C G (lDef x) s = κ s - defaultCost D wish k x)
    (hout : ∀ s b, b ∉ G → C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b)
    (hfew : followers D wish d' < followers D wish d) : ¬ C.Justified (lDef d') :=
  minority_default_not_justified_of_sharesGain hk
    (hT.sharesGain hd fun s => by rw [htot d' s, htot d s]; linarith [(defaultCost_lt_iff hk).2 hfew]) htot hout
    hfew

end Intestacy

section Freedom

theorem avoids_iff {f E a : ℝ} : (1 - f) * E < E - a ↔ a < f * E := by
  constructor <;> intro h <;> linarith

theorem forced_share_waste {f E a : ℝ} (ha : 0 < a) :
    (a < f * E → (1 - f) * E < E - a ∧ 0 < a) ∧ (f * E ≤ a → E - a ≤ (1 - f) * E) := by
  refine ⟨fun h => ⟨by linarith, ha⟩, fun h => by linarith⟩

theorem forced_share_lowers_saving {f β β' : ℝ} (hf : 0 < f) (hβ : β' < β) : (1 - f) * β + f * β' < β := by
  nlinarith

variable {W : World} {C : Contract W}

structure ForcedShare (C : Contract W) (G : Finset W.Being) (lN lF : C.Law) (κ : C.State → ℝ) (d : ℝ) : Prop where
  free_total : ∀ s, total C G lN s = κ s
  forced_total : ∀ s, total C G lF s = κ s - d
  outside : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lN s b
  cost_pos : 0 < d

theorem ForcedShare.not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lN lF : C.Law}
    {κ : C.State → ℝ} {d : ℝ} (h : ForcedShare C G lN lF κ d) (hS : Contract.SharesGain C G lF lN) :
    ¬ C.Justified lF :=
  hS.costlier_not_justified h.outside (x := d) (y := 0) h.forced_total (fun s => by rw [h.free_total]; ring)
    h.cost_pos

theorem ForcedShare.not_justified [Nonempty C.State] {G : Finset W.Being} {lN lF : C.Law} {κ : C.State → ℝ} {d : ℝ}
    (h : ForcedShare C G lN lF κ d) (hT : Transfers C G) (hN : lN ∈ C.feasible) : ¬ C.Justified lF :=
  h.not_justified_of_sharesGain
    (hT.sharesGain hN fun s => by rw [h.forced_total s, h.free_total s]; linarith [h.cost_pos])

theorem maintenance_superior {lN lS : C.Law} {p c : W.Being} {t : C.State → ℝ} (hpc : p ≠ c)
    (hch : C.chance p = C.chance c)
    (hp : ∀ s, C.welfare lS s p = C.welfare lN s p - t s) (hc : ∀ s, C.welfare lS s c = C.welfare lN s c + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b)
    (hneed : ∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) : C.Superior lS lN :=
  Family.child_support hpc hch hp hc ht hmeans hrest hneed

theorem maintenance_beyond_need (m n : ℝ) : m = min m n + (m - min m n) ∧ 0 ≤ m - min m n :=
  ⟨by ring, sub_nonneg.2 (min_le_left m n)⟩

end Freedom

section Formalities

theorem formality_pays_iff {k q D π F : ℝ} : k < q * D + π * F ↔ 0 < q * D + π * F - k := by
  constructor <;> intro h <;> linarith

theorem dispensing_beats_voiding {e v : ℝ} (he : e < 1) (hv : 0 < v) : e * v < v := by
  nlinarith

end Formalities

section Trusts

theorem trust_pays_iff {rM rB φ : ℝ} : 1 + rB < 1 + rM - φ ↔ φ < rM - rB := by
  constructor <;> intro h <;> linarith

theorem trustee_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ x, 0 ≤ x → x ≤ D → Corporations.divert g q f x ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Obligations.fiduciary_deterred_iff hD

variable {W : World} {C : Contract W}

theorem trustee_check_superior {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC)
    (hk : W.actor k) : C.Superior lC lU :=
  h.superior hk

end Trusts

section DeadHand

variable {W : World} {C : Contract W}

theorem lapsed_condition_not_justified (D : Disapproval C) {lP lM : C.Law} {h : W.Being} (hM : lM ∈ C.feasible)
    (hO : D.Only lP lM h) (hle : ∀ s, C.welfare lP s h ≤ C.welfare lM s h)
    (hlt : ∃ s, C.welfare lP s h < C.welfare lM s h) : ¬ C.Justified lP :=
  PropertyII.perpetual_not_justified D hM hO hle hlt

theorem fading_interest_bound {v c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ t, c₀ ≤ c t)
    (hv : Tendsto v atTop (𝓝 0)) :
    ∃ T0 : ℕ, ∀ N, T0 < N → ∑ t ∈ range N, (v t - c t) < ∑ t ∈ range (min T0 N), (v t - c t) := by
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 (hv.eventually (gt_mem_nhds hc₀))
  refine ⟨T0, fun N hN => ?_⟩
  have hlapse : ∀ t, T0 ≤ t → v t ≤ c t := fun t ht => ((hT0 t ht).trans_le (hc t)).le
  exact PropertyII.terminate_at_lapse_gt hlapse le_rfl hN ((hT0 T0 le_rfl).trans_le (hc T0))

theorem protective_restriction_kept {v c : ℕ → ℝ} {T0 : ℕ} (hkeep : ∀ t, T0 ≤ t → c t ≤ v t) (N : ℕ) :
    ∑ t ∈ range (min T0 N), (v t - c t) ≤ ∑ t ∈ range N, (v t - c t) :=
  General.sum_range_min_le_sum_range (f := fun t => v t - c t) (fun t ht => by linarith [hkeep t ht]) N

theorem lives_in_being_unbounded (p : ℕ) : (⊤ : WithTop ℕ) + (p : WithTop ℕ) = ⊤ :=
  WithTop.top_add _

theorem fixed_period_bounded (t₀ P : ℕ) : ((t₀ + P : ℕ) : WithTop ℕ) < ⊤ :=
  WithTop.coe_lt_top _

end DeadHand

section Spendthrift

noncomputable def pricedRate (r p ρ : ℝ) : ℝ := (1 + r) / ((1 - p) + p * ρ) - 1

theorem priced_return {r p ρ : ℝ} (hpos : 0 < (1 - p) + p * ρ) :
    (1 + pricedRate r p ρ) * ((1 - p) + p * ρ) = 1 + r := by
  have hne := hpos.ne'
  unfold pricedRate
  field_simp
  ring

theorem priced_rate_anti {r p ρ ρ' : ℝ} (hr : 0 < 1 + r) (hp : 0 ≤ p) (hρ : ρ' ≤ ρ) (hpos : 0 < (1 - p) + p * ρ') :
    pricedRate r p ρ ≤ pricedRate r p ρ' := by
  unfold pricedRate
  have h2 : (1 - p) + p * ρ' ≤ (1 - p) + p * ρ := by nlinarith
  have := div_le_div_of_nonneg_left hr.le hpos h2
  linarith

theorem shield_transfer {H A S : ℝ} (hS : 0 ≤ S) : min H A ≤ min H (A + S) :=
  min_le_min le_rfl (by linarith)

theorem shield_no_care {x π : ℝ} (hx : 0 < x) : ¬ x ≤ π * 0 := by
  simp only [mul_zero, not_le]
  exact hx

variable {W : World} {C : Contract W}

structure ShieldHarm (C : Contract W) (k t : W.Being) (lS lV : C.Law) : Prop where
  victim_le : ∀ s, C.welfare lS s t ≤ C.welfare lV s t
  victim_lt : ∀ s, C.bad s k → C.welfare lS s t < C.welfare lV s t
  others : ∀ s c, c ≠ t → C.welfare lS s c ≤ C.welfare lV s c

theorem ShieldHarm.superior {k t : W.Being} {lS lV : C.Law} (h : ShieldHarm C k t lS lV) (hk : W.actor k) :
    C.Superior lV lS := by
  refine Contract.superior_of_bad_harm hk h.victim_le h.victim_lt fun φ hφ c hc => ?_
  unfold Contract.expect
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others s c hc)) (C.prob_pos s).le

theorem ShieldHarm.not_justified {k t : W.Being} {lS lV : C.Law} (h : ShieldHarm C k t lS lV) (hk : W.actor k)
    (hV : lV ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lV hV (h.superior hk)

end Spendthrift

section Lineages

theorem lineage_default {ι α : Type*} [DecidableEq α] {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {d : α}
    (hmode : ∀ d', followers D wish d' ≤ followers D wish d) (d' : α) :
    defaultCost D wish k d ≤ defaultCost D wish k d' :=
  mode_minimizes hk hmode d'

alias copies_equal_shares := Lineages.fork_equal_shares

alias last_copy_as_death := Lineages.deletion_last

alias suspended_in_trust := Lineages.trust_prefers

alias absence_period := Lineages.absence_period_mono

theorem no_death_no_base {τ : ℝ} {w : ℕ → ℝ} {deaths : Finset ℕ} (h : deaths = ∅) :
    ∑ t ∈ deaths, τ * w t = 0 := by
  simp [h]

alias immortal_annual_equiv := TaxBases.immortal_equiv

theorem split_invariant {κ : Type*} (s : Finset κ) (τ : ℝ) (w : κ → ℝ) :
    ∑ i ∈ s, τ * w i = τ * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum]

theorem per_copy_exemption_gain (τ e S : ℝ) (k : ℕ) :
    τ * (S - e) - τ * (S - k * e) = τ * ((k : ℝ) - 1) * e := by
  ring

theorem per_copy_exemption_pos {τ e : ℝ} (hτ : 0 < τ) (he : 0 < e) {k : ℕ} (hk : 2 ≤ k) :
    0 < τ * ((k : ℝ) - 1) * e := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - 1 := by linarith
  exact mul_pos (mul_pos hτ h1) he

end Lineages

namespace Models

open Worlds.Space4

abbrev LT := Bool × (Fin 4 → B4 → ℝ)

noncomputable def wT (base : Bool → B4 → ℝ) (l : LT) (s : Fin 4) (b : B4) : ℝ := base l.1 b + l.2 s b

def FT : Set LT := {l | ∀ s, ∑ b, l.2 s b = 0}

theorem transfersT (base : Bool → B4 → ℝ) :
    Transfers (spaceC LT FT (wT base) fun _ _ => 2) Finset.univ := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), fun s => ?_, fun s b => ?_⟩
  · show ∑ b, (l'.2 s b + τ s b) = 0
    rw [Finset.sum_add_distrib, hl' s, zero_add]
    exact hτ s
  · show wT base _ s b = wT base l' s b + _
    simp only [Finset.mem_univ, ↓reduceIte, wT]
    ring

theorem rule_mem (r : Bool) : ((r, fun _ _ => 0) : LT) ∈ FT := fun s => by simp

def wishI (b : B4) : Bool := decide (b ≠ 0)

noncomputable def baseI (x : Bool) (b : B4) : ℝ := if wishI b = x then 0 else -1

theorem intestacy_consistent :
    ¬ (spaceC LT FT (wT baseI) fun _ _ => 2).Justified (false, fun _ _ => 0) ∧
      BadMinority (spaceC LT FT (wT baseI) fun _ _ => 2) := by
  have : Nonempty (spaceC LT FT (wT baseI) fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  have hf : followers (Finset.univ : Finset B4) wishI false = 1 := by decide
  have ht : followers (Finset.univ : Finset B4) wishI true = 3 := by decide
  refine ⟨minority_default_not_justified (transfersT baseI) (D := Finset.univ) (wish := wishI) (k := 1) one_pos
    (lDef := fun x => ((x, fun _ _ => 0) : LT)) (d := true) (d' := false) (rule_mem true) (κ := fun _ => 0)
    (fun x s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb) (by rw [hf, ht]; norm_num), spaceC_badMinority⟩
  rw [defaultCost_eq]
  show ∑ b, wT baseI (x, fun _ _ => 0) s b = 0 - 1 * (((Finset.univ : Finset B4).card : ℝ) - followers _ wishI x)
  cases x
  · rw [hf]; simp [wT, baseI, wishI]; rw [Fin.sum_univ_four]; norm_num
  · rw [ht]; simp [wT, baseI, wishI]; norm_num

noncomputable def baseF (x : Bool) (b : B4) : ℝ :=
  if b = 1 then (if x then 2 else 4) else if b = 2 then (if x then 1 else 0) else 0

theorem forcedShare_consistent :
    ForcedShare (spaceC LT FT (wT baseF) fun _ _ => 2) Finset.univ (false, fun _ _ => 0) (true, fun _ _ => 0)
        (fun _ => 4) 1 ∧
      ¬ (spaceC LT FT (wT baseF) fun _ _ => 2).Justified (true, fun _ _ => 0) ∧
      BadMinority (spaceC LT FT (wT baseF) fun _ _ => 2) := by
  have : Nonempty (spaceC LT FT (wT baseF) fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  have hF : ForcedShare (spaceC LT FT (wT baseF) fun _ _ => 2) Finset.univ (false, fun _ _ => 0)
      (true, fun _ _ => 0) (fun _ => 4) 1 := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb => absurd (Finset.mem_univ b) hb, one_pos⟩
    · show ∑ b, wT baseF (false, fun _ _ => 0) s b = 4
      simp [wT, baseF]
    · show ∑ b, wT baseF (true, fun _ _ => 0) s b = 4 - 1
      simp [wT, baseF]; rw [Fin.sum_univ_four]; norm_num
  exact ⟨hF, hF.not_justified (transfersT baseF) (rule_mem false), spaceC_badMinority⟩

noncomputable def wF2 (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if x then 1 else 4) else if b = 2 then (if x then 1 else 0) else 1

theorem forcedShare_needs_transfers : (spaceC Bool Set.univ wF2 fun _ _ => 2).Justified true ∧
    ¬ (spaceC Bool Set.univ wF2 fun _ _ => 2).Superior true false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_⟩
  · cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by
        show (1 : ℝ) ≤ wF2 true s b
        by_cases h1 : b = 1 <;> by_cases h2 : b = 2 <;> simp [wF2, h1, h2]) ⟨0, 2, by show wF2 false 0 2 < 1; norm_num [wF2]⟩
    · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    norm_num [wF2, Fin.sum_univ_four]

noncomputable def wM (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if x then 3 else 4) else if b = 2 then (if x then 1 else 0) else 1

theorem maintenance_consistent : (spaceC Bool Set.univ wM fun _ _ => 2).Superior true false ∧
    BadMinority (spaceC Bool Set.univ wM fun _ _ => 2) := by
  refine ⟨maintenance_superior (p := (1 : B4)) (c := (2 : B4)) (t := fun _ => 1) (by decide) rfl
    (fun s => ?_) (fun s => ?_) (fun _ => zero_le_one) (fun s => ?_) (fun s b h1 h2 => ?_) ⟨0, one_pos, ?_⟩,
    spaceC_badMinority⟩
  · show wM true s 1 = wM false s 1 - 1
    norm_num [wM]
  · show wM true s 2 = wM false s 2 + 1
    norm_num [wM]
  · show wM false s 2 ≤ wM false s 1 - 1
    norm_num [wM]
  · show wM false s b ≤ wM true s b
    simp [wM, h1, h2]
  · show wM false 0 2 + 1 ≤ wM false 0 1 - 1
    norm_num [wM]

noncomputable def wCy (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 1 else if b = 3 then (if x then 2 else 0) else 0

noncomputable def dCy : Disapproval (spaceC Bool Set.univ wCy fun _ _ => 2) where
  felt x s b := if x = true ∧ b = 0 then 0 else wCy x s b
  disapproval x _ b := if x = true ∧ b = 0 then 1 else 0
  disapproval_nonneg := fun x _ b => by split_ifs <;> norm_num
  welfare_eq := fun x s b => by
    show wCy x s b = _ + _
    by_cases h : x = true ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [wCy]
    · simp only [h, ↓reduceIte, add_zero]

theorem cyPres_consistent : dCy.Only false true 3 ∧
    ¬ (spaceC Bool Set.univ wCy fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wCy fun _ _ => 2) := by
  have hO : dCy.Only false true 3 := by
    intro s c hc3
    show (if false = true ∧ c = 0 then 0 else wCy false s c) - (if true = true ∧ c = 0 then 0 else wCy true s c)
      ≤ (if true = true ∧ c = 0 then 1 else 0) - (if false = true ∧ c = 0 then 1 else 0)
    by_cases hc : c = 0
    · subst hc; norm_num [wCy]
    · simp [hc, hc3, wCy]
  refine ⟨hO, lapsed_condition_not_justified dCy (lM := true) (Set.mem_univ _) hO (fun s => ?_) ⟨0, ?_⟩,
    spaceC_badMinority⟩
  · show wCy false s 3 ≤ wCy true s 3
    norm_num [wCy]
  · show wCy false 0 3 < wCy true 0 3
    norm_num [wCy]

noncomputable def wCy2 (x : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if x then 0 else 3) else if b = 3 then (if x then 2 else 0) else 0

theorem cyPres_needed : (spaceC Bool Set.univ wCy2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    norm_num [wCy2, Fin.sum_univ_four]

theorem fading_consistent : ∃ T0 : ℕ, ∀ N, T0 < N →
    ∑ t ∈ range N, (1 / ((t : ℝ) + 1) - 1 / 2) < ∑ t ∈ range (min T0 N), (1 / ((t : ℝ) + 1) - 1 / 2) :=
  fading_interest_bound (c := fun _ => 1 / 2) (by norm_num) (fun _ => le_rfl)
    tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def wSp (x : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 2 ∧ s = 1 ∧ x = false then -2 else 0

theorem shield_consistent :
    ShieldHarm (spaceC Bool Set.univ wSp fun _ _ => 2) 1 2 false true ∧
      ¬ (spaceC Bool Set.univ wSp fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wSp fun _ _ => 2) := by
  have hS : ShieldHarm (spaceC Bool Set.univ wSp fun _ _ => 2) 1 2 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · show wSp false s 2 ≤ wSp true s 2
      by_cases hs : s = 1 <;> simp [wSp, hs]
    · have hs1 : s = 1 := (show (1 : Fin 4) = s from hs).symm
      subst hs1
      show wSp false 1 2 < wSp true 1 2
      norm_num [wSp]
    · show wSp false s c ≤ wSp true s c
      simp [wSp, hc]
  exact ⟨hS, hS.not_justified trivial (Set.mem_univ _), spaceC_badMinority⟩

theorem shield_needed : ¬ (spaceC Bool Set.univ (fun _ _ _ => (0 : ℝ)) fun _ _ => 2).Superior true false :=
  not_superior_of_le fun _ _ => le_rfl

end Models

end Lex.Succession
