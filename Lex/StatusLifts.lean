/-
Lex.StatusLifts: theorems for four statuses weakened in a revision of 13 December 2026: Volume 13 entries 03.44, 07.21
and 06.119 (the monopsony case), and Market Article M94(1). Every rejection here is for every chooser, given transfers
within reach (`Contract.BoundedTransfers`), through the core's redistribution and social-cost results; nothing here
mentions `Contract.Prefers`, so every result holds under either order of horizons and choosers.

1. **03.44, a settlement releasing a third party's claim** (`ReleaseAny`, `release_not_justified_bt`). The release is
   a transfer from the third party to the injurer plus the deterrence lost. Without the premise that the released
   party is the weaker (`Litigation.Release.weaker`, shown needed without transfers by
   `Litigation.Models.release_weaker_needed`), given transfers within reach between the two, the law letting
   settlements release non-parties' claims is not justified wherever the lost deterrence costs something.
2. **07.21, polities that differ** (`kH`, `VH`, `VH_shift`, `total_shift_gain`, `race_not_justified_bt`,
   `owner_polity_loses`). Polities differ in the immobile factor (`β i`, their size), in the capital their residents
   own (`κ i`) and in the value of public funds (`ν i > 1`). Capital moves until its net return is equal everywhere.
   Raising every rate by the same `d` moves no capital, and changes the residents' total welfare by
   `d · ∑ (ν i - 1) · kH t i > 0`, from any profile of rates, the race's included. Given transfers within reach among
   the residents, every profile of local rates is rejected in favour of a common rise; without transfers a polity
   whose residents own more capital than its public funds are worth on what it hosts loses (`owner_polity_loses`), so
   the transfers are needed.
3. **06.119, a sellers' cartel facing a monopsony buyer** (`surplus`, `exemption_short_of_efficient`,
   `exemption_beats_monopsony`, `exemption_rejected_bt`, `monopsony_rejected_bt`). The buyer's marginal revenue
   product is `p`, the producers' supply price `a + b q`. A joint seller holding the price at `w` in the band sells
   `(w - a)/b`: more than the monopsony buys, less than the efficient quantity unless `w = p`. Given transfers within
   reach, the exemption is rejected wherever the competition articles can bring the buyer to the efficient quantity
   (`exemption_rejected_bt`); where they cannot, the uncorrected monopsony is rejected in favour of the exemption
   (`monopsony_rejected_bt`), so the premise that the monopsony is corrected is needed.
4. **M94(1), liability for insecure products** (`no_liability_rejected_bt`). Without liability the seller takes the
   cheapest security (`Torts.none_minimal`); where some security is worth its cost, the regime without liability has a
   higher social cost than negligence liability at the efficient level, and given transfers within reach it is not
   justified.

Imports Lex.BoundedTransfers and Lex.Torts.
-/
import Lex.BoundedTransfers
import Lex.Torts

open Finset

namespace Lex.StatusLifts

variable {W : World} {C : Contract W}

/-! ## 1. (03.44) Release of a third party's claim, given transfers within reach -/

/-- **Premise shape: a settlement that releases a third party's claim, with no condition on who is better off.** Under
`lB` a settlement between the injurer `x` and others extinguishes the claim `k` of the third party `t` without its
consent: `x` keeps `k`, `t` loses it and bears the further harm `dmg ≥ 0` from the deterrence lost. Under `lP` a
settlement binds its parties only. No other being gains under `lB`. (`Litigation.Release` without its clause
`weaker`.) -/
structure ReleaseAny (C : Contract W) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law) : Prop where
  injurer : ∀ s, C.welfare lB s x = C.welfare lP s x + k
  third : ∀ s, C.welfare lB s t = C.welfare lP s t - k - dmg s
  dmg_nonneg : ∀ s, 0 ≤ dmg s
  rest : ∀ s b, b ≠ x → b ≠ t → C.welfare lB s b ≤ C.welfare lP s b

/-- **03.44: a settlement binds its parties only (every chooser, given transfers within reach).** Whoever is the better
off, if transfers within reach between the injurer and the third party are feasible and the lost deterrence costs
something in some state, the law letting a settlement release a non-party's claim without its consent is not
justified where the law binding the parties only is feasible. -/
theorem release_not_justified_bt [DecidableEq W.Being] {x t : W.Being} {k : ℝ} {dmg : C.State → ℝ}
    {lB lP : C.Law} (h : ReleaseAny C x t k dmg lB lP) (hxt : x ≠ t)
    (hT : Contract.BoundedTransfers C {x, t}) (hd : ∃ s, 0 < dmg s) (hf : lP ∈ C.feasible) :
    ¬ C.Justified lB := by
  have htot : ∀ s, Contract.total C {x, t} lB s = Contract.total C {x, t} lP s - dmg s := fun s => by
    unfold Contract.total
    rw [Finset.sum_pair hxt, Finset.sum_pair hxt, h.injurer s, h.third s]
    ring
  refine hT.not_justified_of_redistribution hf (fun s b hb => ?_) (fun s => ?_) ?_
  · have hb' : b ≠ x ∧ b ≠ t := by simpa [not_or] using hb
    exact h.rest s b hb'.1 hb'.2
  · rw [htot s]; linarith [h.dmg_nonneg s]
  · obtain ⟨s, hs⟩ := hd
    exact ⟨s, by rw [htot s]; linarith⟩

/-! ## 2. (07.21) Taxing mobile capital where polities differ -/

section Polities

variable {J : Type*} [Fintype J]

/-- Capital's return net of tax when polity `i` has the immobile factor `β i > 0` (production `a k - k²/(2 β i)`), the
residents of the polities own `κ` in all, and the rates are `t`: `ρ = a - (∑ β i t i + ∑ κ i)/∑ β i`. -/
noncomputable def rhoH (β κ : J → ℝ) (a : ℝ) (t : J → ℝ) : ℝ := a - (∑ i, β i * t i + ∑ i, κ i) / ∑ i, β i

/-- The capital polity `i` hosts: its marginal product less tax equals the net return, `kH = β i (a - t i - ρ)`. -/
noncomputable def kH (β κ : J → ℝ) (a : ℝ) (t : J → ℝ) (i : J) : ℝ := β i * (a - t i - rhoH β κ a t)

/-- The welfare of polity `i`'s residents, in all: the immobile factor's income `kH²/(2 β i)`, the net return on the
capital they own, and the revenue `t i · kH` worth `ν i` per unit. -/
noncomputable def VH (β κ ν : J → ℝ) (a : ℝ) (t : J → ℝ) (i : J) : ℝ :=
  kH β κ a t i ^ 2 / (2 * β i) + rhoH β κ a t * κ i + ν i * (t i * kH β κ a t i)

/-- **The capital market clears**: the polities host all the capital their residents own. -/
theorem sum_kH {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a : ℝ) (t : J → ℝ) :
    ∑ i, kH β κ a t i = ∑ i, κ i := by
  unfold kH rhoH
  have hB : (∑ i, β i) ≠ 0 := hβ.ne'
  have e : ∀ i, β i * (a - t i - (a - (∑ j, β j * t j + ∑ j, κ j) / ∑ j, β j)) =
      β i * ((∑ j, β j * t j + ∑ j, κ j) / ∑ j, β j) - β i * t i := fun i => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring

/-- **A common rise moves no capital**: raising every rate by `d` lowers the net return by `d` and leaves every
polity's capital where it was. -/
theorem rhoH_shift {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a d : ℝ) (t : J → ℝ) :
    rhoH β κ a (fun i => t i + d) = rhoH β κ a t - d := by
  unfold rhoH
  have hB : (∑ i, β i) ≠ 0 := hβ.ne'
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  field_simp
  ring

theorem kH_shift {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a d : ℝ) (t : J → ℝ) (i : J) :
    kH β κ a (fun j => t j + d) i = kH β κ a t i := by
  unfold kH
  rw [rhoH_shift hβ]
  ring

/-- **What a common rise does to one polity**: its residents gain `d (ν i kH t i - κ i)`: the revenue on what it
hosts, less the net return lost on what they own. -/
theorem VH_shift {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a d : ℝ) (t : J → ℝ) (i : J) :
    VH β κ ν a (fun j => t j + d) i - VH β κ ν a t i = d * (ν i * kH β κ a t i - κ i) := by
  unfold VH
  rw [kH_shift hβ, rhoH_shift hβ]
  ring

/-- **What a common rise does to the residents of all polities together**: `d · ∑ (ν i - 1) · kH t i`. -/
theorem total_shift_gain {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a d : ℝ) (t : J → ℝ) :
    ∑ i, VH β κ ν a (fun j => t j + d) i - ∑ i, VH β κ ν a t i =
      d * ∑ i, (ν i - 1) * kH β κ a t i := by
  rw [← Finset.sum_sub_distrib]
  simp only [VH_shift hβ]
  rw [← Finset.mul_sum]
  congr 1
  have := sum_kH hβ κ a t
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_comm (ν _)] at this ⊢
  rw [this]

/-- **Every profile of local rates is beaten in total by a common rise** where public funds are worth more than private
income in every polity (`ν i > 1`, the polities differing in it, in size and in ownership as they may), every polity
hosts no negative capital and some polity hosts some. -/
theorem total_shift_pos {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a : ℝ) {d : ℝ} (hd : 0 < d)
    (t : J → ℝ) (hν : ∀ i, 1 < ν i) (hk : ∀ i, 0 ≤ kH β κ a t i) (hk' : ∃ i, 0 < kH β κ a t i) :
    ∑ i, VH β κ ν a t i < ∑ i, VH β κ ν a (fun j => t j + d) i := by
  have e := total_shift_gain hβ κ ν a d t
  obtain ⟨i₀, hi₀⟩ := hk'
  have hpos : 0 < ∑ i, (ν i - 1) * kH β κ a t i :=
    lt_of_lt_of_le (mul_pos (sub_pos.2 (hν i₀)) hi₀)
      (Finset.single_le_sum (f := fun i => (ν i - 1) * kH β κ a t i)
        (fun i _ => mul_nonneg (sub_pos.2 (hν i)).le (hk i)) (Finset.mem_univ i₀))
  nlinarith [mul_pos hd hpos]

/-- **07.21 where polities differ: the race is rejected (every chooser, given transfers within reach).** `G` is the
residents of the polities; under `lloc` each polity sets its own rate (the profile `t`, the race's equilibrium or any
other) and the group's total welfare is the polities' `VH` plus a remainder `κ₀`; under `lco` a level reaching every
polity sets every rate `d > 0` higher. If every `ν i > 1`, capital hosted is never negative and somewhere positive,
the beings outside `G` are no worse off under `lco`, transfers within reach are feasible for `G` and `lco` is
feasible, then `lloc` is not justified. -/
theorem race_not_justified_bt [Nonempty C.State] {G : Finset W.Being} (hT : Contract.BoundedTransfers C G)
    {β κ ν : J → ℝ} (hβ : 0 < ∑ i, β i) {a d : ℝ} (hd : 0 < d) {t : J → ℝ} {κ₀ : C.State → ℝ}
    {lloc lco : C.Law} (hloc : ∀ s, Contract.total C G lloc s = κ₀ s + ∑ i, VH β κ ν a t i)
    (hco : ∀ s, Contract.total C G lco s = κ₀ s + ∑ i, VH β κ ν a (fun j => t j + d) i)
    (hout : ∀ s b, b ∉ G → C.welfare lloc s b ≤ C.welfare lco s b) (hf : lco ∈ C.feasible)
    (hν : ∀ i, 1 < ν i) (hk : ∀ i, 0 ≤ kH β κ a t i) (hk' : ∃ i, 0 < kH β κ a t i) : ¬ C.Justified lloc :=
  hT.not_justified_of_total hf hout hloc hco (total_shift_pos hβ κ ν a hd t hν hk hk')

/-- **Without transfers a polity can lose from the common rise.** Two polities of equal size (`β = 1`); the residents
of the first own all the capital (`κ = (2, 0)`); each hosts `1` at equal rates; public funds are worth `3/2`. A common
rise by `d > 0` lowers the first polity's residents' welfare by `d/2`: the rejection of the race where polities differ
needs the transfers. -/
theorem owner_polity_loses (a : ℝ) {d : ℝ} (hd : 0 < d) :
    VH (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] (fun _ => 3 / 2) a (fun _ => d) 0 <
      VH (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] (fun _ => 3 / 2) a (fun _ => 0) 0 := by
  have hβ : (0 : ℝ) < ∑ _i : Fin 2, (1 : ℝ) := by norm_num
  have e := VH_shift hβ ![2, 0] (fun _ => (3 / 2 : ℝ)) a d (fun _ => 0) 0
  have hk : kH (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] a (fun _ => 0) 0 = 1 := by
    unfold kH rhoH
    norm_num [Fin.sum_univ_two]
  rw [hk] at e
  norm_num at e
  linarith

end Polities

/-! ## 3. (06.119) A sellers' cartel facing a monopsony buyer -/

section Monopsony

/-- The total surplus of selling `q` to a buyer whose marginal revenue product is `p`, the producers' supply price
being `a + b q`: `(p - a) q - b q²/2`. -/
noncomputable def surplus (a b p q : ℝ) : ℝ := (p - a) * q - b * q ^ 2 / 2

/-- **A joint seller in the band falls short of the efficient quantity unless it asks the marginal revenue product.**
Selling `qw = (w - a)/b` at a price `w < p` gives a strictly lower surplus than the efficient `qC = (p - a)/b`. -/
theorem exemption_short_of_efficient {a b p w qw qC : ℝ} (hb : 0 < b) (hqw : b * qw = w - a) (hqC : b * qC = p - a)
    (hwp : w < p) : surplus a b p qw < surplus a b p qC := by
  unfold surplus
  have hlt : qw < qC := by nlinarith
  have hp : p - a = b * qC := hqC.symm
  rw [hp]
  nlinarith [mul_pos hb (mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt))]

/-- **A joint seller in the band beats the uncorrected monopsony** (as a union does, `Employment.union_bilateral`). The
monopsony buys `qM` with `2 b qM = p - a`; a joint seller asking `w` above the monopsony price and at most `p` sells
`qw`, strictly more, with a strictly higher surplus. -/
theorem exemption_beats_monopsony {a b p w qw qM : ℝ} (hb : 0 < b) (hqw : b * qw = w - a)
    (hqM : 2 * b * qM = p - a) (hwM : a + p < 2 * w) (hwp : w ≤ p) : surplus a b p qM < surplus a b p qw := by
  unfold surplus
  have h1 : qM < qw := by nlinarith
  have h2 : qw ≤ 2 * qM := by nlinarith
  have hp : p - a = 2 * b * qM := hqM.symm
  rw [hp]
  have h3 : 0 < 3 * qM - qw + (2 * qM - qw) := by nlinarith
  nlinarith [mul_pos hb (mul_pos (sub_pos.2 h1) h3), mul_nonneg hb.le (mul_nonneg (sub_pos.2 h1).le
    (sub_nonneg.2 h2))]

/-- **06.119: the exemption is rejected where the monopsony is corrected (every chooser, given transfers within
reach).** `G` is the producers, the buyer and those it sells to. Under `lE` the producers sell jointly at `w < p`
(the group's total is the surplus at `qw` plus a remainder `κ₀`); under `lR` the competition articles bring the buyer
to the efficient quantity `qC`. If the beings outside `G` are no worse off under `lR`, transfers within reach are
feasible for `G` and `lR` is feasible, `lE` is not justified. -/
theorem exemption_rejected_bt [Nonempty C.State] {G : Finset W.Being} (hT : Contract.BoundedTransfers C G)
    {a b p w qw qC : ℝ} (hb : 0 < b) (hqw : b * qw = w - a) (hqC : b * qC = p - a) (hwp : w < p)
    {κ₀ : C.State → ℝ} {lE lR : C.Law} (hE : ∀ s, Contract.total C G lE s = κ₀ s + surplus a b p qw)
    (hR : ∀ s, Contract.total C G lR s = κ₀ s + surplus a b p qC)
    (hout : ∀ s c, c ∉ G → C.welfare lE s c ≤ C.welfare lR s c) (hf : lR ∈ C.feasible) : ¬ C.Justified lE :=
  hT.not_justified_of_total hf hout hE hR (exemption_short_of_efficient hb hqw hqC hwp)

/-- **The premise is needed: against an uncorrected monopsony the exemption wins (every chooser, given transfers
within reach).** Under `lM` the monopsony buys `qM`; under `lE` the producers sell jointly at `w` in the band. Given
transfers within reach for `G`, `lM` is not justified where `lE` is feasible: the exemption's refusal is derived only
where the competition articles can correct the buyer. -/
theorem monopsony_rejected_bt [Nonempty C.State] {G : Finset W.Being} (hT : Contract.BoundedTransfers C G)
    {a b p w qw qM : ℝ} (hb : 0 < b) (hqw : b * qw = w - a) (hqM : 2 * b * qM = p - a) (hwM : a + p < 2 * w)
    (hwp : w ≤ p) {κ₀ : C.State → ℝ} {lM lE : C.Law}
    (hM : ∀ s, Contract.total C G lM s = κ₀ s + surplus a b p qM)
    (hE : ∀ s, Contract.total C G lE s = κ₀ s + surplus a b p qw)
    (hout : ∀ s c, c ∉ G → C.welfare lM s c ≤ C.welfare lE s c) (hf : lE ∈ C.feasible) : ¬ C.Justified lM :=
  hT.not_justified_of_total hf hout hM hE (exemption_beats_monopsony hb hqw hqM hwM hwp)

end Monopsony

/-! ## 4. (M94(1)) Liability for insecure products -/

section Security

variable {X : Type*}

/-- **M94(1): the law without liability for insecure products is rejected (every chooser, given transfers within
reach).** Without liability the seller takes the security `x` that minimizes its own cost (I1), the cheapest
(`Torts.none_minimal`); some security is worth its cost (`hpays`). Under negligence liability with due security at an
efficient level `xs` (a best response, every best response efficient: `Torts.negligence_efficient`) the regime's
social cost is that at `xs`. If the regimes differ only in that (premise S, `Contract.SocialCost`), transfers within
reach are feasible for the group and the negligence law is feasible, the law without liability is not justified. -/
theorem no_liability_rejected_bt [Nonempty C.State] [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} {x xs : X}
    (hc : StrictMono c) (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥)
    (hx : Lex.Minimizes c x) (hs : Torts.EfficientCare c π H xs) {G : Finset W.Being} {lN lL : C.Law}
    {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lN lL κ (Torts.socialCost c π H x) (Torts.socialCost c π H xs))
    (hT : Contract.BoundedTransfers C G) (hf : lL ∈ C.feasible) : ¬ C.Justified lN := by
  refine h.not_justified_bt hT hf ?_
  have hne := Torts.none_inefficient hc hpays hx
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact lt_of_le_of_lt (hs y) (not_le.1 hy)

end Security

end Lex.StatusLifts
