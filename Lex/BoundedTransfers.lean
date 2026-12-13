/-
Lex.BoundedTransfers: the transfers premise bounded by what the eligible laws can give.

**Why.** The core's transfers premise `Contract.Transfers C G` asks that every eligible (feasible) law, combined with
any budget-balanced scheme of lump-sum transfers among the members of `G`, be eligible: each member's welfare moves by
its transfer, whatever its size. Under the core's premises welfare on Earth is bounded under every law (E1–E4 with the
present environment given), so a scheme that moves more than the bound to one member is realised by no law, and the
premise holds for no group of two or more (`Lex.JointAllBound.premisesV3_not_transfers`; `Lex.SharesGain` showed the
same for a group with a member of the present generation). Every result "given transfers" was then vacuous in a society
meeting the core's premises.

**The bounded premise** (`Contract.BoundedTransfers C G`). A scheme is realised only where it asks for no welfare the
eligible laws do not already give: an eligible law combined with a budget-balanced scheme within `G` is eligible
whenever each member's resulting welfare, in each state, lies within what the eligible laws give that member in that
state (`Contract.WithinReach`: at least what some eligible law gives it there, and at most what some eligible law
gives it there). It asks for no welfare beyond the bounds the economy itself sets, so the argument that defeats the
global premise does not touch it, and `Lex.BoundedTransfersModel` shows it beside every premise of the core
(`premisesV3_boundedTransfers_consistent`).

**What it gives.**
- Sharing a gain (`BoundedTransfers.sharesGain`, unconditional). Where a feasible law `l'` gives `G` at least the total
  a feasible law `l` gives it, in every state, the gain can be shared so that no member is worse off than under `l`:
  each member is moved from its welfare under `l` towards the larger of its welfares under `l` and `l'`, by the same
  fraction of that headroom in a state, the fraction chosen so that the total is `l'`'s. Every member then ends between
  two welfares eligible laws give it, so the scheme is within reach. This is `Lex.SharesGain`'s local premise for every
  pair (`BoundedTransfers.sharesGains`), and with it every rejection "given transfers" that rests on a Pareto
  improvement holds unchanged (the twins below, and `Lex.Bounded.*`).
- `Shareable` (`BoundedTransfers.shareable`, unconditional).
- `TU`, `Compensable`, premise R and the sure-payment form hold for the schemes whose results lie within reach
  (`BoundedTransfers.compensates`, `.compensable`, `.withTransfers`, `.sharesSure`): an equal share of a gain,
  `w_l(b) + gain/n`, may exceed what every eligible law gives `b`, so for those exact schemes the reach is a hypothesis
  about the result, stated in each theorem.
-/
import Lex.SharesGain

open Finset

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

/-! ## The bounded premise -/

/-- **Within reach**: the welfare `x` lies, for the being `b` in the state `s`, within what the eligible laws give it
there: some eligible law gives it at most `x`, and some eligible law gives it at least `x`. -/
def WithinReach (C : Contract W) (s : C.State) (b : W.Being) (x : ℝ) : Prop :=
  (∃ l ∈ C.feasible, C.welfare l s b ≤ x) ∧ ∃ l ∈ C.feasible, x ≤ C.welfare l s b

/-- **Premise: transfers within reach** (the bounded transfers premise). Within the finite group `G`, an eligible law
combined with a budget-balanced scheme of lump-sum transfers among the members of `G` (summing to zero in every state)
is an eligible law, each member's welfare moved by its transfer and everyone else's unchanged, **whenever every
member's resulting welfare lies within reach** in every state (`WithinReach`: between what eligible laws give it
there). The global premise `Transfers` drops the last condition (`Transfers.boundedTransfers`). -/
def BoundedTransfers (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l' ∈ C.feasible, ∀ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) →
    (∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) → ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

variable {G : Finset W.Being} {l l' l'' : C.Law}

/-- The global transfers premise gives the bounded one: the bounded premise asks for less. -/
theorem Transfers.boundedTransfers (h : Transfers C G) : BoundedTransfers C G :=
  fun l' hl' τ hτ _ => h l' hl' τ hτ

/-- **Premise R within reach** (the bounded premise for one law): every budget-balanced scheme within `G` whose
results lie within reach can be added to `l'`. -/
theorem BoundedTransfers.withTransfers (hB : BoundedTransfers C G) (hl' : l' ∈ C.feasible)
    (τ : C.State → W.Being → ℝ) (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ :=
  hB l' hl' τ hτ hreach

/-- A welfare between what two eligible laws give is within reach. -/
theorem withinReach_of_between {s : C.State} {b : W.Being} {x : ℝ} {l₁ l₂ : C.Law} (h₁ : l₁ ∈ C.feasible)
    (h₂ : l₂ ∈ C.feasible) (hlo : C.welfare l₁ s b ≤ x) (hhi : x ≤ C.welfare l₂ s b) : WithinReach C s b x :=
  ⟨⟨l₁, h₁, hlo⟩, ⟨l₂, h₂, hhi⟩⟩

/-! ## Sharing a gain within reach -/

/-- **The bounded premise shares every gain** (unconditional). If `l` and `l'` are eligible and `l'` gives `G` at least
`l`'s total in every state, the gain of `l'` over `l` can be shared within `G` so that every member is at least as well
off as under `l` (`SharesGain`). The scheme: in each state each member moves from its welfare under `l` towards the
larger of its welfares under `l` and `l'`, all by the same fraction of that headroom, the fraction set so that `G`'s
total is `l'`'s. Every member ends between its welfare under `l` and the larger of the two, so within reach. -/
theorem BoundedTransfers.sharesGain (hB : BoundedTransfers C G) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  classical
  let m : C.State → W.Being → ℝ := fun s b => max (C.welfare l s b) (C.welfare l' s b)
  let H : C.State → ℝ := fun s => ∑ b ∈ G, (m s b - C.welfare l s b)
  let D : C.State → ℝ := fun s => total C G l' s - total C G l s
  let θ : C.State → ℝ := fun s => D s / H s
  have hH0 : ∀ s, 0 ≤ H s := fun s =>
    Finset.sum_nonneg fun b _ => sub_nonneg.2 (le_max_left (C.welfare l s b) (C.welfare l' s b))
  have hD0 : ∀ s, 0 ≤ D s := fun s => sub_nonneg.2 (hge s)
  have hDH : ∀ s, D s ≤ H s := by
    intro s
    have h1 : ∑ b ∈ G, C.welfare l' s b ≤ ∑ b ∈ G, m s b :=
      Finset.sum_le_sum fun b _ => le_max_right (C.welfare l s b) (C.welfare l' s b)
    have h2 : H s = ∑ b ∈ G, m s b - total C G l s := by
      show ∑ b ∈ G, (m s b - C.welfare l s b) = _
      rw [Finset.sum_sub_distrib]; rfl
    have h3 : D s = ∑ b ∈ G, C.welfare l' s b - total C G l s := rfl
    linarith
  have hθ0 : ∀ s, 0 ≤ θ s := fun s => div_nonneg (hD0 s) (hH0 s)
  have hθ1 : ∀ s, θ s ≤ 1 := fun s => div_le_one_of_le₀ (hDH s) (hH0 s)
  have hθH : ∀ s, θ s * H s = D s := by
    intro s
    rcases (hH0 s).eq_or_lt with h0 | hpos
    · have hD : D s = 0 := le_antisymm (h0 ▸ hDH s) (hD0 s)
      rw [← h0, mul_zero, hD]
    · exact div_mul_cancel₀ _ hpos.ne'
  let t : C.State → W.Being → ℝ := fun s b => C.welfare l s b + θ s * (m s b - C.welfare l s b)
  let τ : C.State → W.Being → ℝ := fun s b => t s b - C.welfare l' s b
  have hτ : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    have e : ∑ b ∈ G, τ s b = total C G l s + θ s * H s - total C G l' s := by
      show ∑ b ∈ G, (C.welfare l s b + θ s * (m s b - C.welfare l s b) - C.welfare l' s b) = _
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [e, hθH s]
    show total C G l s + (total C G l' s - total C G l s) - total C G l' s = 0
    ring
  have hlo : ∀ s b, C.welfare l s b ≤ t s b := fun s b =>
    le_add_of_nonneg_right (mul_nonneg (hθ0 s) (sub_nonneg.2 (le_max_left _ _)))
  have hhi : ∀ s b, t s b ≤ m s b := by
    intro s b
    have h1 := hθ1 s
    have h2 : 0 ≤ m s b - C.welfare l s b := sub_nonneg.2 (le_max_left _ _)
    have h3 : θ s * (m s b - C.welfare l s b) ≤ 1 * (m s b - C.welfare l s b) :=
      mul_le_mul_of_nonneg_right h1 h2
    show C.welfare l s b + θ s * (m s b - C.welfare l s b) ≤ m s b
    linarith
  have hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b) := by
    intro s b _
    have e : C.welfare l' s b + τ s b = t s b := by show _ + (t s b - _) = _; ring
    rw [e]
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · exact withinReach_of_between hl hl' (hlo s b) ((hhi s b).trans (max_eq_right h).le)
    · exact withinReach_of_between hl hl (hlo s b) ((hhi s b).trans (max_eq_left h).le)
  obtain ⟨l'', hl'', hw⟩ := hB l' hl' τ hτ hreach
  refine ⟨l'', hl'', τ, hτ, hw, fun s b hb => ?_⟩
  rw [hw s b, ite_eq_left hb]
  have e : C.welfare l' s b + τ s b = t s b := by show _ + (t s b - _) = _; ring
  rw [e]
  exact hlo s b

/-- **The bounded premise gives `Lex.SharesGain`'s local premise for every pair of eligible laws.** -/
theorem BoundedTransfers.sharesGains (hB : BoundedTransfers C G) : SharesGains C G :=
  fun _ hl _ hl' hge => hB.sharesGain hl hl' hge

/-- **The bounded premise gives `Shareable`** (`Lex.IP`'s premise), where there is a state: unconditional. -/
theorem BoundedTransfers.shareable [Nonempty C.State] (hB : BoundedTransfers C G) : Shareable C G := by
  intro l hl l' hl' hout hlt
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  exact (hB.sharesGain hl hl' fun s => (hlt s).le).paretoBetter hout ⟨s, hlt s⟩

/-- **The veil rejects a law whose group total an eligible law beats, given transfers within reach (every
chooser).** The bounded form of the core's `not_justified_of_redistribution`: if `l'` is eligible, gives `G` at least
`l`'s total in every state and more in some, and leaves every other being no worse off, `l` is not justified. -/
theorem BoundedTransfers.not_justified_of_redistribution (hB : BoundedTransfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l := fun hj =>
  (hB.sharesGain hj.1 hl' hge).not_justified hout hgt hj

/-! ## The exact schemes: TU, Compensable, the sure payment

These share a gain in a fixed proportion. The result for a member may exceed what every eligible law gives it (an
equal share `w_l(b) + gain/n` can lie above both `w_l(b)` and `w_{l'}(b)`), so under the bounded premise they hold
where the result is within reach, which each theorem below takes as a hypothesis. -/

/-- **TU within reach.** If `l` and `l'` are eligible, `l'` gives `G` at least `l`'s total in every state, and each
member's welfare under `l` plus an equal share of the gain is at most what some eligible law gives it there, some
eligible law gives each member exactly that and every other being its welfare under `l'` (`Compensates`). -/
theorem BoundedTransfers.compensates (hB : BoundedTransfers C G) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hreach : ∀ s, ∀ b ∈ G, ∃ l₂ ∈ C.feasible,
      C.welfare l s b + (total C G l' s - total C G l s) / G.card ≤ C.welfare l₂ s b) :
    ∃ l'' ∈ C.feasible, Compensates C G l'' l' l := by
  classical
  rcases G.eq_empty_or_nonempty with hG | hG
  · exact ⟨l', hl', fun s b => by simp [hG]⟩
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  obtain ⟨l'', hl'', hw⟩ := hB l' hl'
    (fun s b => C.welfare l s b + (total C G l' s - total C G l s) / G.card - C.welfare l' s b) (by
      intro s
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hn]
      simp only [total]
      ring) (by
      intro s b hb
      have e : C.welfare l' s b + (C.welfare l s b + (total C G l' s - total C G l s) / G.card -
          C.welfare l' s b) = C.welfare l s b + (total C G l' s - total C G l s) / G.card := by ring
      rw [e]
      obtain ⟨l₂, hl₂, h₂⟩ := hreach s b hb
      have : 0 ≤ (total C G l' s - total C G l s) / G.card :=
        div_nonneg (sub_nonneg.2 (hge s)) (Nat.cast_nonneg _)
      exact withinReach_of_between hl hl₂ (by linarith) h₂)
  refine ⟨l'', hl'', fun s b => ?_⟩
  rw [hw s b]
  split_ifs <;> ring

open Classical in
/-- **Compensable within reach.** For distinct `bu` and `se`, the pair's gain under `lE` over `lX` can be split in half,
every other being keeping its welfare under `lE`, where each half-split welfare is within reach in every state. -/
theorem BoundedTransfers.compensable {bu se : W.Being} (hB : BoundedTransfers C {bu, se}) (hne : bu ≠ se)
    {lX lE : C.Law} (hlE : lE ∈ C.feasible)
    (hreach : ∀ s,
      WithinReach C s bu (C.welfare lX s bu + (C.welfare lE s bu + C.welfare lE s se -
        (C.welfare lX s bu + C.welfare lX s se)) / 2) ∧
      WithinReach C s se (C.welfare lX s se + (C.welfare lE s bu + C.welfare lE s se -
        (C.welfare lX s bu + C.welfare lX s se)) / 2)) :
    ∃ lC, Compensable C bu se lX lE lC := by
  let g : C.State → ℝ := fun s => (C.welfare lE s bu + C.welfare lE s se -
    (C.welfare lX s bu + C.welfare lX s se)) / 2
  have hbu : bu ∈ ({bu, se} : Finset W.Being) := by simp
  have hse : se ∈ ({bu, se} : Finset W.Being) := by simp
  obtain ⟨lC, hlC, hw⟩ := hB lE hlE
    (fun s b => if b = bu then C.welfare lX s bu + g s - C.welfare lE s bu
      else C.welfare lX s se + g s - C.welfare lE s se) (by
      intro s
      rw [Finset.sum_pair hne]
      simp only [Ne.symm hne, ite_true, ite_false, g]
      ring) (by
      intro s b hb
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · simp only [ite_true]
        have e : C.welfare lE s b + (C.welfare lX s b + g s - C.welfare lE s b) = C.welfare lX s b + g s := by
          ring
        rw [e]; exact (hreach s).1
      · rw [Finset.mem_singleton.1 hb']
        simp only [Ne.symm hne, ite_false]
        have e : C.welfare lE s se + (C.welfare lX s se + g s - C.welfare lE s se) = C.welfare lX s se + g s := by
          ring
        rw [e]; exact (hreach s).2)
  refine ⟨lC, hlC, fun s => ⟨?_, ?_, fun b hb hb' => ?_⟩⟩
  · rw [hw s bu]; simp only [hbu, ite_true, g]; ring
  · rw [hw s se]; simp only [hse, Ne.symm hne, ite_true, ite_false, g]; ring
  · have hb'' : b ∉ ({bu, se} : Finset W.Being) := by simp [hb, hb']
    rw [hw s b]; simp only [hb'', ite_false]; ring

/-- **The sure share** of a member `b` of `G` when the gain of a law with the sure group total `τ0` over `l` is paid
for sure: its mean welfare under `l` plus an equal share of what `τ0` adds to the group's mean total. -/
noncomputable def sureShare (C : Contract W) (G : Finset W.Being) (l : C.Law) (τ0 : ℝ) (b : W.Being) : ℝ :=
  (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C +
    (τ0 - ∑ c ∈ G, (∑ s ∈ C.states, C.prob s * C.welfare l s c) / mass C) / G.card

/-- **The sure-payment form within reach.** If `l'` is eligible and gives `G` the sure total `τ0`, the mean of `G`'s
total under `l` is at most `τ0`, and every member's sure share is within reach in every state, the gain can be shared
as a sure payment (`SharesSure`). -/
theorem BoundedTransfers.sharesSure [Nonempty C.State] {τ0 : ℝ} (hB : BoundedTransfers C G) (hl' : l' ∈ C.feasible)
    (hsure : ∀ s, total C G l' s = τ0) (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ0)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (sureShare C G l τ0 b)) : SharesSure C G l l' := by
  classical
  rcases G.eq_empty_or_nonempty with hG | hG
  · obtain ⟨l'', hl'', hw⟩ := hB l' hl' (fun _ _ => 0) (fun s => by simp) (fun s b hb => by simp [hG] at hb)
    exact ⟨l'', hl'', fun _ _ => 0, fun s => by simp, hw, fun _ => 0, fun b hb => by simp [hG] at hb⟩
  have hP : 0 < mass C := by
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  let M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b ≤ τ0 := by
    have : (∑ b ∈ G, M b) * mass C ≤ τ0 * mass C := by rw [hsumM]; linarith
    exact le_of_mul_le_mul_right this hP
  let δ : ℝ := (τ0 - ∑ b ∈ G, M b) / G.card
  have hδnn : 0 ≤ δ := div_nonneg (by linarith) hn.le
  have hcardδ : (G.card : ℝ) * δ = τ0 - ∑ b ∈ G, M b := by
    show (G.card : ℝ) * ((τ0 - ∑ b ∈ G, M b) / G.card) = _
    field_simp
  have hss : ∀ b, sureShare C G l τ0 b = M b + δ := fun b => rfl
  have hτ : ∀ s, ∑ b ∈ G, (M b + δ - C.welfare l' s b) = 0 := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have := hsure s
    simp only [total] at this
    rw [this]
    ring
  obtain ⟨l'', hl'', hw⟩ := hB l' hl' _ hτ (fun s b hb => by
    have e : C.welfare l' s b + (M b + δ - C.welfare l' s b) = sureShare C G l τ0 b := by rw [hss]; ring
    rw [e]; exact hreach s b hb)
  refine ⟨l'', hl'', _, hτ, hw, fun b => M b + δ, fun b hb => ⟨fun s => ?_, ?_⟩⟩
  · rw [hw s b, ite_eq_left hb]; ring
  · rw [← hMm b]; nlinarith

/-- **A sure total beats a risky one with a lower mean, given transfers within reach and the sure shares within reach
(every chooser).** The core's `not_justified_of_sure` with premise R for `l'` replaced by the bounded premise, plus the
hypothesis that each member's sure share (`sureShare`: its mean under `l` plus an equal share of the gain) lies within
reach in every state. -/
theorem BoundedTransfers.not_justified_of_sure {τ : ℝ} (hB : BoundedTransfers C G)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hsure : ∀ s, total C G l' s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G l s < mass C * τ)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (sureShare C G l τ b)) : ¬ C.Justified l := by
  haveI : Nonempty C.State := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : C.states = ∅ := by ext s; exact isEmptyElim s
    simp [h0, mass] at hmean
  exact (hB.sharesSure hl' hsure hmean.le hreach).not_justified hout hsure hmean

/-- **Insurance through prices, given transfers within reach and the sure shares within reach (every chooser weakly,
the cautious chooser strictly).** The core's `not_justified_of_insurable` with premise R for `l'` replaced by the
bounded premise, plus the hypothesis that each member's sure share lies within reach in every state. -/
theorem BoundedTransfers.not_justified_of_insurable {τ : ℝ} (hB : BoundedTransfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (sureShare C G l τ b)) : ¬ C.Justified l :=
  haveI : Nonempty C.State := ⟨s₁⟩
  (hB.sharesSure hl' hsure hmean hreach).not_justified_of_risk hout hb₀ hrisk

/-! ## The core's rejections "given transfers", given transfers within reach

Each theorem below is the core theorem of the same name (with `_bt` where the name is not under `Transfers`), with
`Transfers C G` replaced by `BoundedTransfers C G` and every other hypothesis unchanged. -/

/-- `Waste.not_justified`, given transfers within reach (every chooser). -/
theorem Waste.not_justified_bt (h : Waste C G l l') (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  hT.not_justified_of_redistribution hf h.out h.le h.lt

/-- `Transfers.not_justified_of_surplus`, given transfers within reach (every chooser). -/
theorem BoundedTransfers.not_justified_of_surplus [Nonempty C.State] {k0 : C.State → ℝ} {x y : ℝ}
    (hT : BoundedTransfers C G) (hl' : l' ∈ C.feasible) (hx : Surplus C G k0 l x) (hy : Surplus C G k0 l' y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) : ¬ C.Justified l :=
  (Surplus.toWaste hx hy hout hxy).not_justified_bt hT hl'

/-- `Transfers.not_justified_of_total`, given transfers within reach (every chooser). -/
theorem BoundedTransfers.not_justified_of_total [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hT : BoundedTransfers C G) (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact hT.not_justified_of_redistribution hl' hout (fun s => by rw [hl, hl'']; linarith)
    ⟨s₀, by rw [hl, hl'']; linarith⟩

/-- `Transfers.not_justified_of_loss`, given transfers within reach (every chooser). -/
theorem BoundedTransfers.not_justified_of_loss [Nonempty C.State] {k0 : C.State → ℝ} {x L L' : ℝ}
    (hT : BoundedTransfers C G) (hl' : l' ∈ C.feasible) (hl : Surplus C G k0 l (x - L))
    (hlS : Surplus C G k0 l' (x - L')) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hLL : L' < L) :
    ¬ C.Justified l :=
  hT.not_justified_of_surplus hl' hl hlS hout (by linarith)

/-- `Transfers.not_justified_of_per_item`, given transfers within reach (every chooser). -/
theorem BoundedTransfers.not_justified_of_per_item [Nonempty C.State] {k0 : C.State → ℝ} {x n w w' : ℝ}
    (hT : BoundedTransfers C G) (hl' : l' ∈ C.feasible) (hl : Surplus C G k0 l (x + n * w))
    (hlS : Surplus C G k0 l' (x + n * w')) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hn : 0 < n) (hw : w < w') : ¬ C.Justified l :=
  hT.not_justified_of_surplus hl' hl hlS hout (by nlinarith)

/-- `SocialCost.not_justified`, given transfers within reach (every chooser). -/
theorem SocialCost.not_justified_bt [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) (hxy : y < x) :
    ¬ C.Justified l :=
  (h.toWaste hxy).not_justified_bt hT hf

/-- `costlier_not_justified`, given transfers within reach (every chooser). -/
theorem costlier_not_justified_bt [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hT : BoundedTransfers C G) (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s - x) (hlc : ∀ s, total C G l' s = κ s - y) (hxy : y < x) :
    ¬ C.Justified l :=
  hT.not_justified_of_total (x := -x) (y := -y) hl' hout (fun s => by rw [hl s]; ring)
    (fun s => by rw [hlc s]; ring) (neg_lt_neg hxy)

/-- `Costlier.not_justified`, given transfers within reach (every chooser). -/
theorem Costlier.not_justified_bt {κ : C.State → ℝ} (h : Costlier C G l l' κ) (hT : BoundedTransfers C G)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  h.waste.not_justified_bt hT hf

/-- `Burns.not_justified`, given transfers within reach (every chooser). -/
theorem Burns.not_justified_bt {L : C.State → ℝ} (h : Burns C G l l' L) (hT : BoundedTransfers C G)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  h.waste.not_justified_bt hT hf

open Selection in
/-- `Selects.not_justified`, given transfers within reach (every chooser). -/
theorem Selects.not_justified_bt {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d) (h' : Selects C G I w v κ l' (best v))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀) (hm : Mismatch v d i₀) (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  (h.waste h' hw hout hi hw₀ hm).not_justified_bt hT hf

section Allocations

variable {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX goE ok : C.State → ι → Prop}

/-- `Alloc.not_justified_of`, given transfers within reach (every chooser). -/
theorem Alloc.not_justified_of_bt (hX : Alloc C G l I base v goX) (hE : Alloc C G l' I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  (Alloc.waste_of hX hE hout hXE hEX herr).not_justified_bt hT hf

/-- `Alloc.not_justified`, given transfers within reach (every chooser). -/
theorem Alloc.not_justified_bt (hX : Alloc C G l I base v goX) (hE : Alloc C G l' I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i))
    (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  (Alloc.waste hX hE hout herr).not_justified_bt hT hf

/-- `Sorting.not_justified`, given transfers within reach (every chooser). -/
theorem Sorting.not_justified_bt (hS : Sorting v ok) (hX : Alloc C G l I base v goX) (hE : Alloc C G l' I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  (hS.waste hX hE hout herr).not_justified_bt hT hf

/-- `Sorting.all_not_justified`, given transfers within reach (every chooser). -/
theorem Sorting.all_not_justified_bt (hS : Sorting v ok) (hX : Alloc C G l I base v fun _ _ => True)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ ok s i ∧ v s i < 0) (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.not_justified_bt hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩ hT hf

/-- `Sorting.none_not_justified`, given transfers within reach (every chooser). -/
theorem Sorting.none_not_justified_bt (hS : Sorting v ok) (hX : Alloc C G l I base v fun _ _ => False)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hT : BoundedTransfers C G) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.not_justified_bt hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩ hT hf

end Allocations

section Pairs

variable [DecidableEq W.Being] {x y : W.Being}

/-- `not_justified_of_pairTotal`, given transfers within reach for the pair (every chooser). -/
theorem not_justified_of_pairTotal_bt (hxy : x ≠ y) (hT : BoundedTransfers C {x, y}) (hl' : l' ∈ C.feasible)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    ¬ C.Justified l := by
  have ht : ∀ (k : C.Law) s, total C {x, y} k s = C.welfare k s x + C.welfare k s y :=
    fun k s => by unfold total; rw [Finset.sum_pair hxy]
  refine hT.not_justified_of_redistribution hl' (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hrest s b hb.1 hb.2
  · rw [ht, ht]; exact hge s
  · obtain ⟨s, hs⟩ := hgt
    exact ⟨s, by rw [ht, ht]; exact hs⟩

/-- `JointCost.not_justified`, given transfers within reach for the pair (every chooser). -/
theorem JointCost.not_justified_bt {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : BoundedTransfers C {x, y}) (hf : l' ∈ C.feasible) (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) :
    ¬ C.Justified l := by
  refine not_justified_of_pairTotal_bt hxy hT hf h.rest (fun s => ?_) ?_
  · rw [h.pair, h.pair']; linarith [hle s]
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

/-- `JointCost.not_justified_of_mean`, given transfers within reach for the pair and **the parties' sure shares
within reach** (every chooser). The sure payment that insures the pair against a risky cost is an exact scheme, so the
bounded premise gives it only where each party's sure share lies within what eligible laws give it. -/
theorem JointCost.not_justified_of_mean_bt [Nonempty C.State] {κ c c' : C.State → ℝ}
    (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (hT : BoundedTransfers C {x, y}) (hf : l' ∈ C.feasible)
    {k f : ℝ} (hk : ∀ s, κ s = k) (hsure : ∀ s, c' s = f)
    (hmean : mass C * f < ∑ s ∈ C.states, C.prob s * c s)
    (hreach : ∀ s, ∀ b ∈ ({x, y} : Finset W.Being), WithinReach C s b (sureShare C {x, y} l (k - f) b)) :
    ¬ C.Justified l := by
  have ht : ∀ (m : C.Law) s, total C {x, y} m s = C.welfare m s x + C.welfare m s y :=
    fun m s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  have hs' : ∀ s, total C {x, y} l' s = k - f := fun s => by rw [ht, h.pair', hk, hsure]
  have e : ∑ s ∈ C.states, C.prob s * total C {x, y} l s = mass C * k - ∑ s ∈ C.states, C.prob s * c s := by
    rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [ht, h.pair, hk]; ring
  have hm : ∑ s ∈ C.states, C.prob s * total C {x, y} l s ≤ mass C * (k - f) := by
    rw [e, mul_sub]; linarith
  exact h.not_justified_of_mean_sharesSure hxy (hT.sharesSure hf hs' hm hreach) hk hsure hmean

end Pairs

end Contract

end Lex
