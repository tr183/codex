/-
Lex.TermsEmergencies: term limits, emergency powers, the renewal of emergency powers and the frequency of elections,
for every chooser.

`Lex.Accountability` derived the term limit of Const. Art. 98 (`limit_best`, `no_limit_best`, `termTake_eq`) and the
sunset of Const. Art. 102(2) (`sunset_optimal`) for the utilitarian chooser only, in clean models of expected value;
`Lex.NationalSecurity` derived the renewal of emergency economic powers by the legislature (Const. Art. 110(1), Chapter
5 Art. M134(1); `renewal_pays_iff`) in expected value too. This module restates each model in the contract, with a
welfare for every governed being in every state of the world, and asks what every chooser (every increasing concave
valuation, from the utilitarian to the maximin) admits. "Admissible" means justified: feasible and not rejected by a superior
feasible law (`Contract.Justified`).

**The tool** (`two_state`, `TwoState`). A law whose welfare for the governed depends only on whether the office-holder
is bad (premise G) gives each governed being a two-point lottery. One law is weakly preferred to another by every
chooser when it raises the low (bad-state) outcome, keeps it no higher than its own high outcome, and does not lower the
mean (`TwoState.prefers`); with a strict rise of the low outcome it is superior, the chooser `min (·) c` being strict
(`TwoState.superior`). A law with a strictly higher low outcome is never rejected by one with a lower
(`TwoState.not_superior_low`), and a law with a strictly higher mean never by one with a lower
(`TwoState.not_superior_mean`). Every governed being `b` may have its own base welfare and its own scale of loss
(`base b + scale b · outcome`), so the governed need not be alike.

**(a) Term limits, Const. Art. 98** (`TermLimits`). The renewal model of `Lex.Accountability`, per state: a disciplined
term costs the governed the base, a last term (the last-period problem) or an entrenched bad holder's term costs the
excess. Under a limit of `n` terms the excess per term is `1/n` when the holder is good, and `1/n` (for `n ≤ m + 1`)
or `(n - m)/n` (beyond) when it is bad, `m ≥ 1` being the terms entrenchment takes. The utilitarian mean is
`Accountability.excess` (`TermLimits.mean_eq`). For every chooser:
- a limit shorter than `m + 1` terms is rejected: `m + 1` is better in every state (`TermLimits.short_rejected`);
- where `p (m + 1) ≥ 1` (in the contract's weights, `pG ≤ m pB`), `m + 1` is superior to every longer tenure
  (`TermLimits.limit_superior`): a sure outcome with a mean no lower beats a lottery (here the equality case is
  included, which the utilitarian result could not settle);
- a longer tenure never rejects a shorter one of at least `m + 1` terms (`TermLimits.longer_not_superior`: the
  maximin chooser prefers the shorter), and where `p (m + 1) < 1` a shorter tenure never rejects a longer one
  (`TermLimits.shorter_not_superior`: the utilitarian prefers the longer).
- Hence the admissible set (`TermLimits.justified_iff`, with the limits `1 … N` feasible, `N ≥ m + 1` the natural
  tenure): where `p (m + 1) ≥ 1`, exactly the limit `m + 1`; otherwise every limit from `m + 1` to `N` terms. The
  utilitarian's "no limit" (`N`) is then one admissible choice among several, not every chooser's optimum.

**(b) The sunset of emergency powers, Const. Art. 102(1)–(3)** (`Sunset`). `Lex.Accountability`'s model per state:
powers held for `D` are worth `B D - β D²/2` with a good holder and `-(a D + α D²/2)` with a bad one (`β, α > 0`,
`a, B ≥ 0`). The utilitarian mean is `emValue` with `A = pG B - pB a`, `K = pG β + pB α`, and the optimal period
`Dstar = A/K` is `Accountability`'s `D* = emA/emK` (`Sunset.dstar_eq`). For every chooser:
- every period longer than `D*` is rejected: `D*` is superior to it (`Sunset.sunset_superior`);
- no period in `[0, D*]` is rejected by another (`Sunset.longer_not_superior`, the maximin prefers the shorter;
  `Sunset.shorter_not_superior`, the utilitarian prefers the longer);
- hence the admissible periods are exactly `[0, D*]` (`Sunset.justified_iff`); where `p a ≥ (1 - p) B` the period
  `0` (no powers) is superior to every positive one (`Sunset.none_superior`), Art. 102(3) for every chooser.
So "at most `D*`" is every chooser's rule; "exactly `D*`" is the utilitarian's choice within it.

**(c) Renewal by another office, Const. Art. 102(4), 110(1), Chapter 5 Art. M134(1)** (`Renewal`).
`Lex.NationalSecurity`'s model per state: the executive alone gives `G` (good) or `-H` (a pretext, bad); with renewal
by an independently chosen legislature after a fraction `θ < 1` of the course, a good legislature renews a genuine
emergency and ends a pretext, a bad one does the opposite. The legislature need not be independent of the executive;
it suffices that it is sometimes good when the executive is bad (`split`), and G2 then makes the two mixed states
equally likely (`Renewal.q_eq`). For every chooser: renewal is superior to the executive's own iff `G ≤ H`
(`Renewal.superior_iff`), the equality case included (the maximin chooser is strict there); the executive's own renewal is
never superior to renewal by the legislature (`Renewal.solo_not_superior`); where `G > H` both are admissible
(`Renewal.renewed_not_superior`), the utilitarian preferring the executive alone.

**(d) How often elections are held, Const. Art. 91** (`Frequency`, a clean model new to this module). A term of length
`t`: each election costs `c`, per unit of time `c/t`; a bad holder's abuse grows at rate `α` from its last election and
an election ends it (it is removed, or must start afresh), per unit of time `α t/2`. For every chooser the admissible
terms are exactly `[tB, tU]` (`Frequency.justified_iff`), `tB = √(2c/α)` (shorter terms are worse in every state,
`Frequency.short_rejected`) and `tU = √(2c/(p α))` (the utilitarian's optimum; longer terms are rejected,
`Frequency.long_rejected`).

**What is not derived.** The numbers (`m`, `p`, `B`, `β`, `a`, `α`, `G`, `H`, `θ`, `c`) are empirical. Which point of an
admissible set to choose is not settled by the veil: it is the utilitarian tie-break (the module's results show where
that tie-break is needed and where it is not). The models leave the office-holder's own welfare unchanged across the
laws compared (`welfare_out`): its gain from taking is a transfer, and counting it would need the holder's standing
relative to the governed (`Lex.Accountability`'s premise A2). The premise of (d), that an election ends a bad holder's
accumulated abuse, is a modelling premise, not a theorem.
-/
import Lex.Accountability
import Lex.NationalSecurity

open Finset

namespace Lex.TermsEmergencies

open Classical

open Contract (delta prefers_of_delta eventually_value_sub not_superior_of_lt superior_irrefl not_superior_of_delta)

variable {W : World} {C : Contract W}

/-! ## 1. Two-point lotteries -/

/-- **Every chooser prefers a lottery whose low outcome rises.** Two outcomes, low (`x`, weight `P₁`) and high (`y`,
weight `P₂`), become `x'` and `y'`. If the low outcome rises (`x ≤ x'`), stays no higher than the new high one
(`x' ≤ y'`), and the mean does not fall, every increasing concave chooser weakly prefers the new lottery. -/
theorem two_state {φ : ℝ → ℝ} (hφ : Chooser φ) {P₁ P₂ x x' y y' : ℝ} (h1 : 0 ≤ P₁) (h2 : 0 ≤ P₂)
    (hx : x ≤ x') (hxy : x' ≤ y') (hmean : P₁ * x + P₂ * y ≤ P₁ * x' + P₂ * y') :
    P₁ * φ x + P₂ * φ y ≤ P₁ * φ x' + P₂ * φ y' := by
  have hX : φ x ≤ φ x' := hφ.1 hx
  rcases le_or_gt y y' with hy | hy
  · have hY := hφ.1 hy
    nlinarith [mul_le_mul_of_nonneg_left hX h1, mul_le_mul_of_nonneg_left hY h2]
  · have k := Contract.gain_loss hφ (x := x) (g := x' - x) (y := y) (d := y - y') (by linarith) (by linarith)
      (by linarith) (by linarith)
    have e1 : y - (y - y') = y' := by ring
    have e2 : x + (x' - x) = x' := by ring
    rw [e1, e2] at k
    have hB : 0 ≤ φ x' - φ x := sub_nonneg.2 hX
    have hmean' : P₂ * (y - y') ≤ P₁ * (x' - x) := by linarith
    rcases (sub_nonneg.2 hx).eq_or_lt with hg | hg
    · have hxx : x' = x := by linarith
      have hP : P₂ * (y - y') ≤ 0 := by rw [hxx, sub_self, mul_zero] at hmean'; exact hmean'
      have hP2 : P₂ = 0 := le_antisymm (by
        by_contra h
        push Not at h
        nlinarith [mul_pos h (sub_pos.2 hy)]) h2
      subst hP2
      rw [hxx]
      simp
    · have k2 : P₂ * ((φ y - φ y') * (x' - x)) ≤ P₂ * ((φ x' - φ x) * (y - y')) := mul_le_mul_of_nonneg_left k h2
      have k3 : (φ x' - φ x) * (P₂ * (y - y')) ≤ (φ x' - φ x) * (P₁ * (x' - x)) :=
        mul_le_mul_of_nonneg_left hmean' hB
      have k4 : (x' - x) * (P₂ * (φ y - φ y')) ≤ (x' - x) * (P₁ * (φ x' - φ x)) := by nlinarith
      have := le_of_mul_le_mul_left k4 hg
      nlinarith

/-- The chooser `min (·) c` gains strictly when the low outcome rises from below `c` to `c` and the high outcome stays
at or above `c`. -/
theorem min_gain {P₁ P₂ x y y' c : ℝ} (h1 : 0 < P₁) (h2 : 0 ≤ P₂) (hx : x < c) (hy' : c ≤ y') :
    P₁ * min x c + P₂ * min y c < P₁ * min c c + P₂ * min y' c := by
  rw [min_self, min_eq_left hx.le, min_eq_right hy']
  have := min_le_right y c
  nlinarith [mul_le_mul_of_nonneg_left this h2]

/-! ## 2. Laws whose outcome depends on whether the holder is bad -/

/-- **A family of laws whose welfare for the governed depends only on whether one office-holder is bad** (premise G,
in an arbitrary contract). Under `law i` each governed being `b ∈ S` gets `base b + scale b · vG i` when the holder is
good and `base b + scale b · vB i` when it is bad; beings outside `S` (the holder included, when it is not governed)
fare alike under every law of the family. -/
structure TwoState (C : Contract W) (ι : Type*) where
  holder : W.Being
  actor : W.actor holder
  S : Finset W.Being
  nonempty : S.Nonempty
  law : ι → C.Law
  base : W.Being → ℝ
  scale : W.Being → ℝ
  scale_pos : ∀ b ∈ S, 0 < scale b
  vG : ι → ℝ
  vB : ι → ℝ
  welfare_in : ∀ i s b, b ∈ S →
    C.welfare (law i) s b = base b + scale b * (if C.bad s holder then vB i else vG i)
  welfare_out : ∀ i j s b, b ∉ S → C.welfare (law i) s b = C.welfare (law j) s b

namespace TwoState

variable {ι : Type*} (M : TwoState C ι)

/-- The weight of the states in which the holder is bad. -/
noncomputable def pB : ℝ := ∑ s ∈ C.states, if C.bad s M.holder then C.prob s else 0

/-- The weight of the states in which the holder is good. -/
noncomputable def pG : ℝ := ∑ s ∈ C.states, if C.bad s M.holder then 0 else C.prob s

theorem pB_pos : 0 < M.pB := by
  obtain ⟨⟨s, hs⟩, -⟩ := C.bad_possible M.holder M.actor
  refine Finset.sum_pos' (fun s _ => ?_) ⟨s, C.mem_states s, by rw [ite_eq_left hs]; exact C.prob_pos s⟩
  split_ifs
  · exact (C.prob_pos s).le
  · exact le_rfl

theorem pG_pos : 0 < M.pG := by
  obtain ⟨-, ⟨s, hs⟩⟩ := C.bad_possible M.holder M.actor
  refine Finset.sum_pos' (fun s _ => ?_) ⟨s, C.mem_states s, by rw [ite_eq_right hs]; exact C.prob_pos s⟩
  split_ifs
  · exact le_rfl
  · exact (C.prob_pos s).le

/-- The outcome of being `b` under `law i` in the good and the bad state. -/
noncomputable def oG (b : W.Being) (i : ι) : ℝ := M.base b + M.scale b * M.vG i

noncomputable def oB (b : W.Being) (i : ι) : ℝ := M.base b + M.scale b * M.vB i

/-- A chooser's gain from `law j` to `law i`, over the governed. -/
theorem delta_eq (φ : ℝ → ℝ) (i j : ι) :
    delta C M.S φ (M.law i) (M.law j) = ∑ b ∈ M.S, C.chance b *
      ((M.pB * φ (M.oB b i) + M.pG * φ (M.oG b i)) - (M.pB * φ (M.oB b j) + M.pG * φ (M.oG b j))) := by
  unfold Contract.delta pB pG oB oG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [M.welfare_in i s b hb, M.welfare_in j s b hb]
  split_ifs <;> ring

theorem same_outside (i j : ι) : ∀ s b, b ∉ M.S → C.welfare (M.law i) s b = C.welfare (M.law j) s b :=
  fun s b hb => M.welfare_out i j s b hb

/-- **Every chooser weakly prefers `law i` to `law j`** when, from `j` to `i`, the bad-state outcome rises, stays no
higher than the good-state one, and the mean (in the contract's weights) does not fall. -/
theorem prefers {i j : ι} (hx : M.vB j ≤ M.vB i) (hxy : M.vB i ≤ M.vG i)
    (hmean : M.pB * M.vB j + M.pG * M.vG j ≤ M.pB * M.vB i + M.pG * M.vG i) :
    C.Prefers (M.law i) (M.law j) :=
  prefers_of_delta M.S (M.same_outside i j) fun φ hφ => by
    rw [M.delta_eq]
    refine Finset.sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le ?_
    have hs := M.scale_pos b hb
    have := two_state hφ M.pB_pos.le M.pG_pos.le (x := M.oB b j) (x' := M.oB b i) (y := M.oG b j)
      (y' := M.oG b i) (by unfold oB; nlinarith) (by unfold oB oG; nlinarith)
      (by unfold oB oG; nlinarith [mul_le_mul_of_nonneg_left hmean hs.le])
    linarith

/-- **The maximin witness.** If the bad-state outcome is strictly higher under `law i` than under `law j`, and no
higher than `law i`'s good-state outcome, the chooser `min (·) c`, with `c` the lowest bad-state outcome of the
governed under `law i`, strictly prefers `law i`. -/
theorem min_strict {i j : ι} (hx : M.vB j < M.vB i) (hxy : M.vB i ≤ M.vG i) :
    ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, C.value T φ (M.law j) < C.value T φ (M.law i) := by
  obtain ⟨b₀, hb₀, hmin⟩ := M.S.exists_min_image (fun b => M.oB b i) M.nonempty
  set c := M.oB b₀ i
  refine ⟨fun x => min x c, chooser_min c, (eventually_value_sub M.S (M.same_outside i j) (fun x => min x c)).mono fun T hT => ?_⟩
  suffices h : 0 < delta C M.S (fun x => min x c) (M.law i) (M.law j) by linarith
  rw [M.delta_eq]
  have term : ∀ b ∈ M.S, 0 ≤ (M.pB * min (M.oB b i) c + M.pG * min (M.oG b i) c) -
      (M.pB * min (M.oB b j) c + M.pG * min (M.oG b j) c) := by
    intro b hb
    have hs := M.scale_pos b hb
    have h1 : c ≤ M.oB b i := hmin b hb
    have h2 : c ≤ M.oG b i := h1.trans (by unfold oB oG; nlinarith)
    rw [min_eq_right h1, min_eq_right h2]
    have := min_le_right (M.oB b j) c
    have := min_le_right (M.oG b j) c
    nlinarith [M.pB_pos, M.pG_pos]
  refine Finset.sum_pos' (fun b hb => mul_nonneg (C.chance_pos b).le (term b hb))
    ⟨b₀, hb₀, mul_pos (C.chance_pos b₀) ?_⟩
  have hs := M.scale_pos b₀ hb₀
  have hlt : M.oB b₀ j < c := by show M.oB b₀ j < M.oB b₀ i; unfold oB; nlinarith
  have h2 : c ≤ M.oG b₀ i := by show M.oB b₀ i ≤ M.oG b₀ i; unfold oB oG; nlinarith
  have := min_gain (y := M.oG b₀ j) M.pB_pos M.pG_pos.le hlt h2
  have e : min c c = min (M.oB b₀ i) c := rfl
  rw [e] at this
  linarith

/-- **`law i` is superior to `law j`** when the bad-state outcome rises strictly, stays no higher than the good-state
one, and the mean does not fall: every chooser weakly prefers it, the maximin strictly. -/
theorem superior {i j : ι} (hx : M.vB j < M.vB i) (hxy : M.vB i ≤ M.vG i)
    (hmean : M.pB * M.vB j + M.pG * M.vG j ≤ M.pB * M.vB i + M.pG * M.vG i) :
    C.Superior (M.law i) (M.law j) :=
  ⟨M.prefers hx.le hxy hmean, M.min_strict hx hxy⟩

/-- **A law with a strictly higher bad-state outcome is not rejected by one with a lower** (the maximin prefers it),
provided its own bad-state outcome is no higher than its good-state one. -/
theorem not_superior_low {i j : ι} (hx : M.vB i < M.vB j) (hxy : M.vB j ≤ M.vG j) :
    ¬ C.Superior (M.law i) (M.law j) := by
  obtain ⟨φ, hφ, h⟩ := M.min_strict hx hxy
  exact not_superior_of_lt hφ h

/-- **A law with a strictly higher mean is not rejected by one with a lower** (the utilitarian prefers it). -/
theorem not_superior_mean {i j : ι}
    (hmean : M.pB * M.vB i + M.pG * M.vG i < M.pB * M.vB j + M.pG * M.vG j) :
    ¬ C.Superior (M.law i) (M.law j) := by
  refine not_superior_of_delta M.S (M.same_outside j i) chooser_id ?_
  rw [M.delta_eq]
  obtain ⟨b₀, hb₀⟩ := M.nonempty
  refine Finset.sum_pos (fun b hb => mul_pos (C.chance_pos b) ?_) ⟨b₀, hb₀⟩
  have hs := M.scale_pos b hb
  simp only [id, oB, oG]
  nlinarith [mul_lt_mul_of_pos_left hmean hs]

end TwoState

/-! ## 3. (a) Term limits, Const. Art. 98 -/

/-- The excess take per term when the holder is bad, under a limit of `n` terms, `m` being the terms a bad holder
needs to entrench: `1/n` (only the last term) up to `m + 1` terms, `(n - m)/n` beyond. -/
noncomputable def eBad (m n : ℕ) : ℝ := if n ≤ m + 1 then 1 / (n : ℝ) else ((n : ℝ) - m) / n

/-- **Term limits in the contract** (`Lex.Accountability`'s renewal model, per state). `law n` limits the office to `n`
terms. A governed being loses, per term, its share of what the holder takes beyond the disciplined take: the excess
`1/n` (the last term) when the holder is good and `eBad m n` when it is bad, scaled by `scale b` (its share of
`X - ρ`). -/
structure TermLimits (C : Contract W) extends TwoState C ℕ where
  m : ℕ
  one_le_m : 1 ≤ m
  vG_eq : ∀ n, vG n = - (1 / (n : ℝ))
  vB_eq : ∀ n, vB n = - eBad m n

namespace TermLimits

variable (M : TermLimits C)

/-- The chance that the holder is bad, normalized. -/
noncomputable def p : ℝ := M.pB / (M.pB + M.pG)

theorem sum_pos : 0 < M.pB + M.pG := add_pos M.pB_pos M.pG_pos

/-- **The utilitarian mean is `Lex.Accountability`'s excess take per term** (with a minus sign, in the contract's
weights). -/
theorem mean_eq {n : ℕ} (hn : 1 ≤ n) :
    M.pB * M.vB n + M.pG * M.vG n = -(M.pB + M.pG) * Accountability.excess M.p M.m n := by
  have hS := M.sum_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [M.vB_eq, M.vG_eq]
  unfold eBad Accountability.excess p
  split_ifs
  · field_simp; ring
  · field_simp; ring

/-- `p (m + 1) ≥ 1` in the contract's weights. -/
theorem one_le_p_iff : 1 ≤ M.p * ((M.m : ℝ) + 1) ↔ M.pG ≤ M.m * M.pB := by
  have hS := M.sum_pos
  unfold p
  rw [div_mul_eq_mul_div, one_le_div hS]
  constructor <;> intro h <;> linarith

theorem p_lt_iff : M.p * ((M.m : ℝ) + 1) < 1 ↔ M.m * M.pB < M.pG := by
  rw [← not_le, M.one_le_p_iff, not_le]

theorem vB_le_vG {n : ℕ} (hn : M.m + 1 ≤ n) : M.vB n ≤ M.vG n := by
  rw [M.vB_eq, M.vG_eq]
  unfold eBad
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  split_ifs
  · exact le_rfl
  · rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hn0]
    have : ((M.m : ℝ) + 1) ≤ n := by exact_mod_cast hn
    linarith

theorem vB_short {n : ℕ} (hn : n ≤ M.m + 1) : M.vB n = - (1 / (n : ℝ)) := by
  rw [M.vB_eq]; unfold eBad; rw [ite_eq_left hn]

theorem vB_long {n : ℕ} (hn : M.m + 1 < n) : M.vB n = - (((n : ℝ) - M.m) / n) := by
  rw [M.vB_eq]; unfold eBad; rw [ite_eq_right (by omega)]

/-- The bad-state outcome falls strictly with the tenure beyond `m + 1` terms. -/
theorem vB_anti {n n' : ℕ} (hn : M.m + 1 ≤ n) (hnn : n < n') : M.vB n' < M.vB n := by
  have hm : (1 : ℝ) ≤ M.m := by exact_mod_cast M.one_le_m
  have hn1 : ((M.m : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hnn' : (n : ℝ) < n' := by exact_mod_cast hnn
  rw [M.vB_long (by omega)]
  have hpos : (0 : ℝ) < n := by linarith
  have hpos' : (0 : ℝ) < n' := by linarith
  have key : ((n : ℝ) - M.m) / n < ((n' : ℝ) - M.m) / n' := by
    rw [div_lt_div_iff₀ hpos hpos']
    nlinarith
  rcases hn.eq_or_lt with h | h
  · rw [M.vB_short h.ge, ← h]
    have e : (1 : ℝ) / ((M.m + 1 : ℕ) : ℝ) = (((M.m + 1 : ℕ) : ℝ) - M.m) / ((M.m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [← h] at key
    linarith
  · rw [M.vB_long h]
    linarith

/-- **A limit shorter than `m + 1` terms is rejected, for every chooser**: the limit `m + 1` gives every governed
being more in every state (fewer last periods, and no bad holder entrenches within `m + 1` terms). -/
theorem short_rejected {n : ℕ} (hn : 1 ≤ n) (hnm : n < M.m + 1) :
    C.Superior (M.law (M.m + 1)) (M.law n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt : (1 : ℝ) / ((M.m + 1 : ℕ) : ℝ) < 1 / (n : ℝ) :=
    one_div_lt_one_div_of_lt hn0 (by exact_mod_cast hnm)
  refine M.superior ?_ (M.vB_le_vG le_rfl) ?_
  · rw [M.vB_short hnm.le, M.vB_short le_rfl]; linarith
  · rw [M.vB_short hnm.le, M.vB_short le_rfl, M.vG_eq, M.vG_eq]
    nlinarith [M.pB_pos, M.pG_pos]

/-- **Where `p (m + 1) ≥ 1`, the limit `m + 1` is superior to every longer tenure, for every chooser.** Under the limit
`m + 1` the governed's outcome is the same whether the holder is good or bad; a longer tenure is a lottery, better when
the holder is good and worse when it is bad, with a mean no higher (`Accountability.limit_best`). -/
theorem limit_superior (hq : M.pG ≤ M.m * M.pB) {n : ℕ} (hn : M.m + 1 < n) :
    C.Superior (M.law (M.m + 1)) (M.law n) := by
  refine M.superior (M.vB_anti le_rfl hn) (M.vB_le_vG le_rfl) ?_
  rw [M.mean_eq (by omega), M.mean_eq (by omega)]
  have := Accountability.limit_best ((M.one_le_p_iff).2 hq) (show 1 ≤ n by omega)
  nlinarith [M.sum_pos]

/-- **A longer tenure never rejects a shorter one of at least `m + 1` terms**: the maximin chooser prefers the
shorter, under which a bad holder takes less. -/
theorem longer_not_superior {n n' : ℕ} (hn : M.m + 1 ≤ n) (hnn : n < n') :
    ¬ C.Superior (M.law n') (M.law n) :=
  M.not_superior_low (M.vB_anti hn hnn) (M.vB_le_vG hn)

/-- **Where `p (m + 1) < 1`, a shorter tenure never rejects a longer one of at least `m + 1` terms**: the utilitarian
prefers the longer (`Accountability.no_limit_strict`). -/
theorem shorter_not_superior (hq : M.m * M.pB < M.pG) {k n : ℕ} (hk : 1 ≤ k) (hn : M.m + 1 ≤ n) (hkn : k < n) :
    ¬ C.Superior (M.law k) (M.law n) := by
  refine M.not_superior_mean ?_
  rw [M.mean_eq hk, M.mean_eq (by omega)]
  have := Accountability.no_limit_strict ((M.p_lt_iff).2 hq) hn hk hkn
  nlinarith [M.sum_pos]

/-- **The admissible term limits, for every chooser.** With the limits `1, …, N` feasible (`N ≥ m + 1` the natural
tenure), the limit `n` is justified iff `n ≥ m + 1` and, where `p (m + 1) ≥ 1`, `n = m + 1`. So: where bad holders are
common enough, exactly `m + 1` terms (Art. 98 for every chooser); otherwise any limit of at least `m + 1` terms, the
utilitarian's "no limit" among them but not imposed by the veil. -/
theorem justified_iff {N : ℕ} (hfeas : C.feasible = M.law '' {n | 1 ≤ n ∧ n ≤ N}) (hN : M.m + 1 ≤ N) {n : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    C.Justified (M.law n) ↔ M.m + 1 ≤ n ∧ (M.pG ≤ M.m * M.pB → n = M.m + 1) := by
  have mem : ∀ k, 1 ≤ k → k ≤ N → M.law k ∈ C.feasible := fun k h1 h2 => by
    rw [hfeas]; exact ⟨k, ⟨h1, h2⟩, rfl⟩
  constructor
  · intro hj
    have h1 : M.m + 1 ≤ n := by
      by_contra h
      exact hj.2 _ (mem _ (by omega) hN) (M.short_rejected hn (by omega))
    refine ⟨h1, fun hq => ?_⟩
    by_contra h
    exact hj.2 _ (mem _ (by omega) hN) (M.limit_superior hq (by omega))
  · rintro ⟨h1, h2⟩
    refine ⟨mem n hn hnN, ?_⟩
    intro l' hl'
    rw [hfeas] at hl'
    obtain ⟨k, ⟨hk1, -⟩, rfl⟩ := hl'
    rcases lt_trichotomy k n with h | h | h
    · by_cases hq : M.pG ≤ M.m * M.pB
      · have e := h2 hq
        subst e
        refine M.not_superior_mean ?_
        rw [M.vB_short h.le, M.vB_short le_rfl, M.vG_eq, M.vG_eq]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hlt : (1 : ℝ) / ((M.m + 1 : ℕ) : ℝ) < 1 / (k : ℝ) :=
          one_div_lt_one_div_of_lt hk0 (by exact_mod_cast h)
        nlinarith [M.pB_pos, M.pG_pos]
      · exact M.shorter_not_superior (not_le.1 hq) hk1 h1 h
    · subst h; exact superior_irrefl _
    · exact M.longer_not_superior h1 h

end TermLimits

/-! ## 4. (b) The sunset of emergency powers, Const. Art. 102(1)–(3) -/

/-- **The sunset in the contract** (`Lex.Accountability`'s model, per state). `law D` grants emergency powers for the
period `D`. A governed being gets `B D - β D²/2` (scaled by `scale b`) when the holder is good (the emergency met,
the benefit decaying at `β`) and `-(a D + α D²/2)` when it is bad (abuse from `a`, growing at `α`). -/
structure Sunset (C : Contract W) extends TwoState C ℝ where
  B : ℝ
  β : ℝ
  a : ℝ
  α : ℝ
  hB : 0 ≤ B
  hβ : 0 < β
  ha : 0 ≤ a
  hα : 0 < α
  vG_eq : ∀ D, vG D = B * D - β * D ^ 2 / 2
  vB_eq : ∀ D, vB D = -(a * D + α * D ^ 2 / 2)

namespace Sunset

variable (M : Sunset C)

/-- The initial net rate, in the contract's weights: `Accountability.emA` times the total weight. -/
noncomputable def A : ℝ := M.pG * M.B - M.pB * M.a

/-- The rate at which it falls: `Accountability.emK` times the total weight. -/
noncomputable def K : ℝ := M.pG * M.β + M.pB * M.α

/-- The utilitarian's period, `D* = A/K`. -/
noncomputable def Dstar : ℝ := M.A / M.K

theorem K_pos : 0 < M.K := add_pos (mul_pos M.pG_pos M.hβ) (mul_pos M.pB_pos M.hα)

/-- The utilitarian mean is `Accountability.emValue`. -/
theorem mean_eq (D : ℝ) : M.pB * M.vB D + M.pG * M.vG D = Accountability.emValue M.A M.K D := by
  rw [M.vB_eq, M.vG_eq]; unfold Accountability.emValue A K; ring

/-- **`D*` is `Lex.Accountability`'s optimal sunset** `emA/emK`, with `p` the normalized chance that the holder is
bad. -/
theorem dstar_eq : M.Dstar = Accountability.emA (M.pB / (M.pB + M.pG)) M.B M.a /
    Accountability.emK (M.pB / (M.pB + M.pG)) M.β M.α := by
  have hS : M.pB + M.pG ≠ 0 := (add_pos M.pB_pos M.pG_pos).ne'
  have e1 : Accountability.emA (M.pB / (M.pB + M.pG)) M.B M.a = M.A / (M.pB + M.pG) := by
    unfold Accountability.emA A; field_simp; ring
  have e2 : Accountability.emK (M.pB / (M.pB + M.pG)) M.β M.α = M.K / (M.pB + M.pG) := by
    unfold Accountability.emK K; field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ hS]
  rfl

theorem dstar_nonneg (hA : 0 ≤ M.A) : 0 ≤ M.Dstar := div_nonneg hA M.K_pos.le

/-- `D*` is at most `B/β`, the end of the emergency's usefulness with a good holder. -/
theorem beta_dstar_le : M.β * M.Dstar ≤ M.B := by
  unfold Dstar
  rw [mul_div_assoc', div_le_iff₀ M.K_pos]
  unfold A K
  nlinarith [mul_nonneg (mul_nonneg M.pB_pos.le M.ha) M.hβ.le, mul_nonneg (mul_nonneg M.pB_pos.le M.hα.le) M.hB]

/-- With a bad holder, longer powers are strictly worse. -/
theorem vB_anti {D D' : ℝ} (hD : 0 ≤ D) (h : D < D') : M.vB D' < M.vB D := by
  rw [M.vB_eq, M.vB_eq]
  have h1 : 0 < D' - D := by linarith
  have h2 : 0 < D' + D := by linarith
  nlinarith [mul_nonneg M.ha h1.le, mul_pos M.hα (mul_pos h1 h2)]

/-- Up to `D*`, the bad-state outcome is no higher than the good-state one. -/
theorem vB_le_vG {D : ℝ} (hD : 0 ≤ D) (hDs : D ≤ M.Dstar) : M.vB D ≤ M.vG D := by
  have hb := M.beta_dstar_le
  have hb' : M.β * D ≤ M.β * M.Dstar := mul_le_mul_of_nonneg_left hDs M.hβ.le
  rw [M.vB_eq, M.vG_eq]
  have : 0 ≤ M.B - M.β * D / 2 := by nlinarith [M.hB]
  nlinarith [mul_nonneg hD this, mul_nonneg M.ha hD, mul_nonneg M.hα.le (sq_nonneg D)]

/-- **Every period longer than `D*` is rejected, for every chooser** (where powers pay at all, `A ≥ 0`): `D*` is
superior to it. Shortening the period to `D*` raises the bad-state outcome and does not lower the mean
(`Accountability.sunset_optimal`). Art. 102(1)–(2) as a ceiling, for every chooser. -/
theorem sunset_superior (hA : 0 ≤ M.A) {D : ℝ} (h : M.Dstar < D) : C.Superior (M.law M.Dstar) (M.law D) := by
  refine M.superior (M.vB_anti (M.dstar_nonneg hA) h) (M.vB_le_vG (M.dstar_nonneg hA) le_rfl) ?_
  rw [M.mean_eq, M.mean_eq]
  exact Accountability.sunset_optimal M.K_pos D

/-- **A shorter period never rejects a longer one up to `D*`**: the utilitarian prefers the longer. -/
theorem shorter_not_superior {D' D : ℝ} (h : D' < D) (hD : D ≤ M.Dstar) : ¬ C.Superior (M.law D') (M.law D) := by
  refine M.not_superior_mean ?_
  rw [M.mean_eq, M.mean_eq, Accountability.emValue_eq M.K_pos.ne' D', Accountability.emValue_eq M.K_pos.ne' D]
  have hK := M.K_pos
  have hD' : D ≤ M.A / M.K := hD
  have h1 : 0 ≤ M.A / M.K - D := by linarith
  have h2 := mul_self_lt_mul_self h1 (show M.A / M.K - D < M.A / M.K - D' by linarith)
  have h3 : (D - M.A / M.K) ^ 2 < (D' - M.A / M.K) ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h3 hK]

/-- **A longer period never rejects a shorter one within `[0, D*]`**: the maximin prefers the shorter. -/
theorem longer_not_superior {D D' : ℝ} (hD : 0 ≤ D) (hDs : D ≤ M.Dstar) (h : D < D') :
    ¬ C.Superior (M.law D') (M.law D) :=
  M.not_superior_low (M.vB_anti hD h) (M.vB_le_vG hD hDs)

/-- **The admissible periods, for every chooser, are exactly `[0, D*]`** (the periods `D ≥ 0` feasible, powers paying
at all). The utilitarian chooses `D*`, the maximin `0`; no chooser admits more than `D*`. -/
theorem justified_iff (hfeas : C.feasible = M.law '' Set.Ici 0) (hA : 0 ≤ M.A) {D : ℝ} (hD : 0 ≤ D) :
    C.Justified (M.law D) ↔ D ≤ M.Dstar := by
  have mem : ∀ x, 0 ≤ x → M.law x ∈ C.feasible := fun x hx => by rw [hfeas]; exact ⟨x, hx, rfl⟩
  constructor
  · intro hj
    by_contra h
    exact hj.2 _ (mem _ (M.dstar_nonneg hA)) (M.sunset_superior hA (not_le.1 h))
  · intro hDs
    refine ⟨mem D hD, ?_⟩
    intro l' hl'
    rw [hfeas] at hl'
    obtain ⟨D', -, rfl⟩ := hl'
    rcases lt_trichotomy D' D with h | h | h
    · exact M.shorter_not_superior h hDs
    · subst h; exact superior_irrefl _
    · exact M.longer_not_superior hD hDs h

/-- **No emergency powers where `p a ≥ (1 - p) B`, for every chooser** (Art. 102(3); `A ≤ 0` is
`Accountability.sunset_pos_iff`'s condition in the contract's weights): the period `0` is superior to every positive
one. -/
theorem none_superior (hA : M.A ≤ 0) {D : ℝ} (hD : 0 < D) : C.Superior (M.law 0) (M.law D) := by
  refine M.superior (M.vB_anti le_rfl hD) (by rw [M.vB_eq, M.vG_eq]; simp) ?_
  rw [M.mean_eq, M.mean_eq]
  unfold Accountability.emValue
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hA hD.le, mul_pos M.K_pos (mul_pos hD hD)]

end Sunset

/-! ## 5. (c) Renewal by another office, Const. Art. 102(4), 110(1), Chapter 5 Art. M134(1) -/

/-- **Renewal of emergency powers in the contract** (`Lex.NationalSecurity`'s model, per state). `solo`: the executive
(`exec`) holds the powers and renews them itself; a governed being gets `G` (scaled by `scale b`) when the executive
is good (a genuine emergency) and `-H` when it is bad (a pretext). `renewed`: after a fraction `θ < 1` of the course
only the legislature (`leg`) renews; a good legislature renews a genuine emergency and ends a pretext, a bad one does
the opposite. `split`: in some state the executive is bad and the legislature good (it is not always bad together
with the executive). -/
structure Renewal (C : Contract W) where
  exec : W.Being
  leg : W.Being
  exec_actor : W.actor exec
  leg_actor : W.actor leg
  split : ∃ s, C.bad s exec ∧ ¬ C.bad s leg
  S : Finset W.Being
  nonempty : S.Nonempty
  solo : C.Law
  renewed : C.Law
  base : W.Being → ℝ
  scale : W.Being → ℝ
  scale_pos : ∀ b ∈ S, 0 < scale b
  G : ℝ
  H : ℝ
  θ : ℝ
  hG : 0 ≤ G
  hH : 0 < H
  hθ0 : 0 ≤ θ
  hθ1 : θ < 1
  welfare_solo : ∀ s b, b ∈ S → C.welfare solo s b = base b + scale b * (if C.bad s exec then -H else G)
  welfare_renewed : ∀ s b, b ∈ S → C.welfare renewed s b = base b + scale b *
    (if C.bad s exec then (if C.bad s leg then -H else -(θ * H)) else (if C.bad s leg then θ * G else G))
  welfare_out : ∀ s b, b ∉ S → C.welfare renewed s b = C.welfare solo s b

namespace Renewal

variable (R : Renewal C)

/-- The weight of the states in which the executive is bad and the legislature good. -/
noncomputable def q : ℝ := ∑ s ∈ C.states, if C.bad s R.exec ∧ ¬ C.bad s R.leg then C.prob s else 0

/-- The weight of the states in which the executive is good and the legislature bad. -/
noncomputable def q' : ℝ := ∑ s ∈ C.states, if ¬ C.bad s R.exec ∧ C.bad s R.leg then C.prob s else 0

/-- **The two mixed states are equally likely** (G2: every actor is bad with the same chance). -/
theorem q_eq : R.q' = R.q := by
  have h := C.bad_chance_eq R.exec R.leg R.exec_actor R.leg_actor
  rw [Finset.sum_filter, Finset.sum_filter] at h
  have e : R.q - R.q' = (∑ s ∈ C.states, if C.bad s R.exec then C.prob s else 0) -
      ∑ s ∈ C.states, if C.bad s R.leg then C.prob s else 0 := by
    unfold q q'
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : C.bad s R.exec <;> by_cases h2 : C.bad s R.leg <;> simp [h1, h2]
  linarith

theorem q_pos : 0 < R.q := by
  obtain ⟨s, h1, h2⟩ := R.split
  refine Finset.sum_pos' (fun s _ => ?_) ⟨s, C.mem_states s, by rw [ite_eq_left ⟨h1, h2⟩]; exact C.prob_pos s⟩
  split_ifs
  · exact (C.prob_pos s).le
  · exact le_rfl

/-- The outcomes: `xs` the pretext under the executive's own renewal, `xr` the pretext ended by a good legislature,
`ys` the genuine emergency carried through, `yr` the genuine emergency ended by a bad legislature. -/
noncomputable def xs (b : W.Being) : ℝ := R.base b + R.scale b * -R.H
noncomputable def xr (b : W.Being) : ℝ := R.base b + R.scale b * -(R.θ * R.H)
noncomputable def ys (b : W.Being) : ℝ := R.base b + R.scale b * R.G
noncomputable def yr (b : W.Being) : ℝ := R.base b + R.scale b * (R.θ * R.G)

/-- A chooser's gain from the executive's own renewal to renewal by the legislature: only the two mixed states
differ. -/
theorem delta_eq (φ : ℝ → ℝ) : delta C R.S φ R.renewed R.solo = ∑ b ∈ R.S, C.chance b *
    (R.q * (φ (R.xr b) - φ (R.xs b)) - R.q * (φ (R.ys b) - φ (R.yr b))) := by
  unfold Contract.delta
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have e : R.q * (φ (R.xr b) - φ (R.xs b)) - R.q * (φ (R.ys b) - φ (R.yr b)) =
      R.q * (φ (R.xr b) - φ (R.xs b)) - R.q' * (φ (R.ys b) - φ (R.yr b)) := by rw [R.q_eq]
  rw [e]
  unfold q q' xr xs ys yr
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.welfare_renewed s b hb, R.welfare_solo s b hb]
  by_cases h1 : C.bad s R.exec <;> by_cases h2 : C.bad s R.leg <;> simp [h1, h2] <;> ring

/-- The utilitarian's gain: `q (1 - θ)(H - G)` per unit of scale, `Lex.NationalSecurity`'s `renewed_sub_solo` with
the weight `q` of each mixed state in place of `p (1 - p)`. -/
theorem delta_id : delta C R.S id R.renewed R.solo =
    (∑ b ∈ R.S, C.chance b * R.scale b) * R.q * (1 - R.θ) * (R.H - R.G) := by
  rw [R.delta_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id, xr, xs, ys, yr]
  ring

/-- **Every chooser weakly prefers renewal by the legislature where `G ≤ H`.** It raises the low outcome (a pretext
ended early) at the cost of a high one (a genuine emergency ended early), equally likely, and by no more. -/
theorem prefers (hGH : R.G ≤ R.H) : C.Prefers R.renewed R.solo :=
  prefers_of_delta R.S R.welfare_out fun φ hφ => by
    rw [R.delta_eq]
    refine Finset.sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le ?_
    have hs := R.scale_pos b hb
    have hθH : R.θ * R.H ≤ R.H := by nlinarith [R.hH, R.hθ1]
    have hsum : R.xs b + R.ys b ≤ R.xr b + R.yr b := by
      unfold xs xr ys yr
      nlinarith [mul_nonneg (mul_nonneg hs.le (sub_nonneg.2 R.hθ1.le)) (sub_nonneg.2 hGH)]
    have := two_state hφ R.q_pos.le R.q_pos.le (x := R.xs b) (x' := R.xr b) (y := R.ys b) (y' := R.yr b)
      (by unfold xs xr; nlinarith [mul_le_mul_of_nonneg_left hθH hs.le])
      (by unfold xr yr; nlinarith [mul_nonneg hs.le (mul_nonneg R.hθ0 R.hH.le), mul_nonneg hs.le (mul_nonneg R.hθ0 R.hG)])
      (by nlinarith [mul_le_mul_of_nonneg_left hsum R.q_pos.le])
    linarith

/-- **The maximin witness**: the chooser `min (·) c`, `c` the lowest outcome of a pretext ended by the legislature,
strictly prefers renewal by the legislature, whatever `G` and `H`. -/
theorem min_strict :
    ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, C.value T φ R.solo < C.value T φ R.renewed := by
  obtain ⟨b₀, hb₀, hmin⟩ := R.S.exists_min_image R.xr R.nonempty
  set c := R.xr b₀
  refine ⟨fun x => min x c, chooser_min c,
    (eventually_value_sub R.S R.welfare_out (fun x => min x c)).mono fun T hT => ?_⟩
  suffices h : 0 < delta C R.S (fun x => min x c) R.renewed R.solo by linarith
  rw [R.delta_eq]
  have key : ∀ b ∈ R.S, min (R.ys b) c = c ∧ min (R.yr b) c = c ∧ min (R.xr b) c = c := by
    intro b hb
    have hs := R.scale_pos b hb
    have h1 : c ≤ R.xr b := hmin b hb
    have h2 : R.xr b ≤ R.yr b := by
      unfold xr yr; nlinarith [mul_nonneg hs.le (mul_nonneg R.hθ0 R.hH.le), mul_nonneg hs.le (mul_nonneg R.hθ0 R.hG)]
    have h3 : R.yr b ≤ R.ys b := by
      unfold yr ys; nlinarith [mul_nonneg hs.le (mul_nonneg (sub_nonneg.2 R.hθ1.le) R.hG)]
    exact ⟨min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h1⟩
  refine Finset.sum_pos' (fun b hb => mul_nonneg (C.chance_pos b).le ?_) ⟨b₀, hb₀, mul_pos (C.chance_pos b₀) ?_⟩
  · obtain ⟨e1, e2, e3⟩ := key b hb
    rw [e1, e2, e3, sub_self, mul_zero, sub_zero]
    exact mul_nonneg R.q_pos.le (sub_nonneg.2 (min_le_right _ _))
  · obtain ⟨e1, e2, e3⟩ := key b₀ hb₀
    rw [e1, e2, e3, sub_self, mul_zero, sub_zero]
    have hs := R.scale_pos b₀ hb₀
    have hlt : R.xs b₀ < c := by
      show R.xs b₀ < R.xr b₀
      unfold xs xr; nlinarith [mul_pos hs (mul_pos (sub_pos.2 R.hθ1) R.hH)]
    rw [min_eq_left hlt.le]
    exact mul_pos R.q_pos (by linarith)

/-- **Renewal by the legislature is superior to the executive's own where `G ≤ H`, for every chooser** (the equality
case included: there the utilitarian is indifferent and the maximin strict). -/
theorem superior (hGH : R.G ≤ R.H) : C.Superior R.renewed R.solo := ⟨R.prefers hGH, R.min_strict⟩

/-- **The executive's own renewal is never superior to renewal by the legislature**, whatever `G` and `H`. -/
theorem solo_not_superior : ¬ C.Superior R.solo R.renewed := by
  obtain ⟨φ, hφ, h⟩ := R.min_strict
  exact not_superior_of_lt hφ h

/-- **Where `G > H`, renewal by the legislature is not superior either**: the utilitarian prefers the executive alone.
Both are then admissible. -/
theorem renewed_not_superior (hHG : R.H < R.G) : ¬ C.Superior R.renewed R.solo := by
  refine not_superior_of_delta R.S (fun s b hb => (R.welfare_out s b hb).symm) chooser_id ?_
  rw [Contract.delta_swap, R.delta_id]
  have hχ : 0 < ∑ b ∈ R.S, C.chance b * R.scale b :=
    Finset.sum_pos (fun b hb => mul_pos (C.chance_pos b) (R.scale_pos b hb)) R.nonempty
  have := mul_pos (mul_pos (mul_pos hχ R.q_pos) (sub_pos.2 R.hθ1)) (sub_pos.2 hHG)
  nlinarith

/-- **Renewal by the legislature is superior to the executive's own, for every chooser, iff `G ≤ H`**: a pretext
harms at least as much as a genuine emergency gains. (`Lex.NationalSecurity.renewal_pays_iff` is the utilitarian's
strict form, `G < H`.) -/
theorem superior_iff : C.Superior R.renewed R.solo ↔ R.G ≤ R.H :=
  ⟨fun h => by by_contra h'; exact R.renewed_not_superior (not_le.1 h') h, R.superior⟩

end Renewal

/-! ## 6. (d) How often elections are held, Const. Art. 91 -/

/-- **The length of a term in the contract** (a clean model, new here). `law t` holds elections every `t > 0`. Each
election costs the governed `c`, per unit of time `c/t`. A bad holder's abuse grows at rate `α` from its last election,
and an election ends it (the holder is removed, or must start afresh): per unit of time `α t/2`. A good holder abuses
nothing. Per state, scaled by `scale b`: `-c/t` with a good holder, `-(c/t + α t/2)` with a bad one. -/
structure Frequency (C : Contract W) extends TwoState C ℝ where
  c : ℝ
  α : ℝ
  hc : 0 < c
  hα : 0 < α
  vG_eq : ∀ t, 0 < t → vG t = -(c / t)
  vB_eq : ∀ t, 0 < t → vB t = -(c / t + α * t / 2)

namespace Frequency

variable (M : Frequency C)

/-- The shortest admissible term, `√(2c/α)`: the best term were the holder surely bad. -/
noncomputable def tB : ℝ := Real.sqrt (2 * M.c / M.α)

/-- The longest admissible term, `√(2c/(p α))`: the utilitarian's optimum. -/
noncomputable def tU : ℝ := Real.sqrt (2 * M.c * (M.pB + M.pG) / (M.pB * M.α))

theorem tB_pos : 0 < M.tB := Real.sqrt_pos.2 (div_pos (mul_pos two_pos M.hc) M.hα)

theorem tB_sq : M.α * (M.tB * M.tB) = 2 * M.c := by
  unfold tB
  rw [Real.mul_self_sqrt (div_pos (mul_pos two_pos M.hc) M.hα).le]
  have := M.hα.ne'
  field_simp

theorem tU_sq : M.pB * M.α * (M.tU * M.tU) = 2 * M.c * (M.pB + M.pG) := by
  unfold tU
  have h := mul_pos M.pB_pos M.hα
  rw [Real.mul_self_sqrt (div_pos (mul_pos (mul_pos two_pos M.hc) (add_pos M.pB_pos M.pG_pos)) h).le]
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h.ne', mul_one]

theorem tB_le_tU : M.tB ≤ M.tU := by
  unfold tB tU
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ M.hα (mul_pos M.pB_pos M.hα)]
  nlinarith [mul_pos (mul_pos M.hc M.pG_pos) M.hα]

theorem tU_pos : 0 < M.tU := M.tB_pos.trans_le M.tB_le_tU

/-- The bad-state outcome from `t` to `t'`. -/
theorem vB_sub {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    M.vB t' - M.vB t = (t' - t) * (2 * M.c - M.α * (t * t')) / (2 * (t * t')) := by
  rw [M.vB_eq t' ht', M.vB_eq t ht]
  field_simp
  ring

/-- The utilitarian mean from `t` to `t'`. -/
theorem mean_sub {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    (M.pB * M.vB t' + M.pG * M.vG t') - (M.pB * M.vB t + M.pG * M.vG t) =
      (t' - t) * (2 * M.c * (M.pB + M.pG) - M.pB * M.α * (t * t')) / (2 * (t * t')) := by
  rw [M.vB_eq t' ht', M.vB_eq t ht, M.vG_eq t' ht', M.vG_eq t ht]
  field_simp
  ring

theorem vB_le_vG {t : ℝ} (ht : 0 < t) : M.vB t ≤ M.vG t := by
  rw [M.vB_eq t ht, M.vG_eq t ht]
  nlinarith [mul_pos M.hα ht]

/-- **Terms longer than `tU` are rejected, for every chooser**: `tU` is superior. Shortening the term to `tU` ends a
bad holder's abuse sooner, at an election cost the mean bears (the utilitarian optimum). -/
theorem long_rejected {t : ℝ} (h : M.tU < t) : C.Superior (M.law M.tU) (M.law t) := by
  have hU := M.tU_pos
  have ht : 0 < t := hU.trans h
  have hd : 0 < 2 * (M.tU * t) := by positivity
  have hBU := M.tB_le_tU
  have hB := M.tB_pos
  have k1 : M.α * (M.tB * M.tB) < M.α * (M.tU * t) :=
    mul_lt_mul_of_pos_left (mul_lt_mul' hBU (hBU.trans_lt h) hB.le hU) M.hα
  refine M.superior ?_ (M.vB_le_vG hU) ?_
  · have e := M.vB_sub hU ht
    have : (t - M.tU) * (2 * M.c - M.α * (M.tU * t)) / (2 * (M.tU * t)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith [M.tB_sq])) hd
    linarith
  · have e := M.mean_sub hU ht
    have k2 : M.pB * M.α * (M.tU * M.tU) ≤ M.pB * M.α * (M.tU * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le hU.le) (mul_pos M.pB_pos M.hα).le
    have : (t - M.tU) * (2 * M.c * (M.pB + M.pG) - M.pB * M.α * (M.tU * t)) / (2 * (M.tU * t)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [M.tU_sq]))
        hd.le
    linarith

/-- **Terms shorter than `tB` are rejected, for every chooser**: `tB` is better in every state (elections that cost
more than even a surely bad holder's abuse they end). -/
theorem short_rejected {t : ℝ} (ht : 0 < t) (h : t < M.tB) : C.Superior (M.law M.tB) (M.law t) := by
  have hB := M.tB_pos
  have hd : 0 < 2 * (t * M.tB) := by positivity
  have k1 : M.α * (t * M.tB) < M.α * (M.tB * M.tB) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h hB) M.hα
  have hvB : M.vB t < M.vB M.tB := by
    have e := M.vB_sub ht hB
    have : 0 < (M.tB - t) * (2 * M.c - M.α * (t * M.tB)) / (2 * (t * M.tB)) :=
      div_pos (mul_pos (by linarith) (by linarith [M.tB_sq])) hd
    linarith
  refine M.superior hvB (M.vB_le_vG hB) ?_
  have hvG : M.vG t ≤ M.vG M.tB := by
    rw [M.vG_eq t ht, M.vG_eq _ hB, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left M.hc.le ht h.le
  nlinarith [mul_le_mul_of_nonneg_left hvB.le M.pB_pos.le, mul_le_mul_of_nonneg_left hvG M.pG_pos.le]

/-- **A longer term never rejects a shorter one of at least `tB`**: the maximin prefers the shorter. -/
theorem longer_not_superior {t t' : ℝ} (h : M.tB ≤ t) (htt : t < t') : ¬ C.Superior (M.law t') (M.law t) := by
  have hB := M.tB_pos
  have ht : 0 < t := hB.trans_le h
  have ht' : 0 < t' := ht.trans htt
  have k1 : M.α * (M.tB * M.tB) < M.α * (t * t') :=
    mul_lt_mul_of_pos_left (mul_lt_mul' h (h.trans_lt htt) hB.le ht) M.hα
  refine M.not_superior_low ?_ (M.vB_le_vG ht)
  have e := M.vB_sub ht ht'
  have : (t' - t) * (2 * M.c - M.α * (t * t')) / (2 * (t * t')) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith [M.tB_sq])) (by positivity)
  linarith

/-- **A shorter term never rejects a longer one of at most `tU`**: the utilitarian prefers the longer. -/
theorem shorter_not_superior {t' t : ℝ} (ht' : 0 < t') (htt : t' < t) (h : t ≤ M.tU) :
    ¬ C.Superior (M.law t') (M.law t) := by
  have ht : 0 < t := ht'.trans htt
  have hU := M.tU_pos
  have k1 : M.pB * M.α * (t' * t) < M.pB * M.α * (M.tU * M.tU) :=
    mul_lt_mul_of_pos_left (mul_lt_mul (htt.trans_le h) h ht hU.le) (mul_pos M.pB_pos M.hα)
  refine M.not_superior_mean ?_
  have e := M.mean_sub ht' ht
  have : 0 < (t - t') * (2 * M.c * (M.pB + M.pG) - M.pB * M.α * (t' * t)) / (2 * (t' * t)) :=
    div_pos (mul_pos (by linarith) (by linarith [M.tU_sq])) (by positivity)
  linarith

/-- **The admissible terms, for every chooser, are exactly `[tB, tU]`** (every term `t > 0` feasible). The
utilitarian chooses `tU`; a chooser that weighs the bad state more chooses a shorter term, never below `tB`. -/
theorem justified_iff (hfeas : C.feasible = M.law '' Set.Ioi 0) {t : ℝ} (ht : 0 < t) :
    C.Justified (M.law t) ↔ M.tB ≤ t ∧ t ≤ M.tU := by
  have mem : ∀ x, 0 < x → M.law x ∈ C.feasible := fun x hx => by rw [hfeas]; exact ⟨x, hx, rfl⟩
  constructor
  · intro hj
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hj.2 _ (mem _ M.tB_pos) (M.short_rejected ht (not_le.1 h))
    · by_contra h
      exact hj.2 _ (mem _ M.tU_pos) (M.long_rejected (not_le.1 h))
  · rintro ⟨h1, h2⟩
    refine ⟨mem t ht, ?_⟩
    intro l' hl'
    rw [hfeas] at hl'
    obtain ⟨t', ht', rfl⟩ := hl'
    rcases lt_trichotomy t' t with h | h | h
    · exact M.shorter_not_superior ht' h h2
    · subst h; exact superior_irrefl _
    · exact M.longer_not_superior h1 h

end Frequency

/-! ## 7. Models: the premises are consistent

Each model is `Worlds.OneBad.mk 3`: three individuals, one bad per state (so bad actors are a minority, G3), every axiom
of `Lex.Axioms` holding. The office-holder is individual `0`, bad with weight 1 of 3; the governed being is individual
`1` (`2` for renewal). -/

namespace Models

open Worlds

/-- In the three-individual builder, the states in which individual `o` is bad weigh 1 and the others 2. -/
theorem sums {L : Type} {σ : L → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} (o : Fin 3) :
    (∑ s ∈ (OneBad.mk 3 (by norm_num) L σ hσ).states,
        if (OneBad.mk 3 (by norm_num) L σ hσ).bad s o then (OneBad.mk 3 (by norm_num) L σ hσ).prob s else 0) = 1 ∧
    (∑ s ∈ (OneBad.mk 3 (by norm_num) L σ hσ).states,
        if (OneBad.mk 3 (by norm_num) L σ hσ).bad s o then 0 else (OneBad.mk 3 (by norm_num) L σ hσ).prob s) = 2 := by
  change (∑ s : Fin 3, if oneBad 3 s o then (1 : ℝ) else 0) = 1 ∧ (∑ s : Fin 3, if oneBad 3 s o then (0 : ℝ) else 1) = 2
  fin_cases o <;> simp [Fin.sum_univ_three, oneBad] <;> norm_num

theorem eBad_nonneg (m n : ℕ) : 0 ≤ eBad m n := by
  unfold eBad
  split_ifs with h
  · positivity
  · have : (m : ℝ) + 1 < n := by exact_mod_cast not_le.1 h
    exact div_nonneg (by linarith) (by linarith)

/-- The loss of the governed individual `1` under a limit of `n` terms, `m` terms entrenching a bad holder. -/
noncomputable def σT (m : ℕ) (n : ℕ) (s b : Fin 3) : ℝ :=
  if b = 1 then (if oneBad 3 s 0 then eBad m n else 1 / (n : ℝ)) else 0

theorem σT_nonneg (m : ℕ) (n : ℕ) (s b : Fin 3) : 0 ≤ σT m n s b := by
  unfold σT
  split_ifs
  · exact eBad_nonneg m n
  · positivity
  · exact le_rfl

/-- **The term-limit model**: limits of any number of terms, the holder (individual `0`) entrenching in `m` terms. -/
noncomputable def terms (m : ℕ) (hm : 1 ≤ m) : TermLimits (OneBad.mk 3 (by norm_num) ℕ (σT m) (σT_nonneg m)) where
  holder := 0
  actor := trivial
  S := {1}
  nonempty := Finset.singleton_nonempty _
  law n := n
  base _ := 0
  scale _ := 1
  scale_pos _ _ := one_pos
  vG n := -(1 / (n : ℝ))
  vB n := -eBad m n
  welfare_in n s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    change -σT m n s 1 = _
    unfold σT
    change _ = 0 + 1 * (if oneBad 3 s 0 then -eBad m n else -(1 / (n : ℝ)))
    rw [ite_eq_left rfl]
    by_cases hs : oneBad 3 s 0 <;> simp [hs]
  welfare_out n n' s b hb := by
    rw [Finset.mem_singleton] at hb
    change -σT m n s b = -σT m n' s b
    simp [σT, hb]
  m := m
  one_le_m := hm
  vG_eq _ := rfl
  vB_eq _ := rfl

/-- **(a) consistent, the split** (`m = 1`, `p = 1/3`, so `p (m + 1) < 1`): the limits of two and of five terms are both
admissible against each other, and a limit of one term is rejected. -/
theorem terms_split : ¬ (OneBad.mk 3 (by norm_num) ℕ (σT 1) (σT_nonneg 1)).Superior 5 2 ∧
    ¬ (OneBad.mk 3 (by norm_num) ℕ (σT 1) (σT_nonneg 1)).Superior 2 5 ∧
    (OneBad.mk 3 (by norm_num) ℕ (σT 1) (σT_nonneg 1)).Superior 2 1 := by
  have h := sums (L := ℕ) (σ := σT 1) (hσ := σT_nonneg 1) 0
  have hB : (terms 1 le_rfl).pB = 1 := h.1
  have hG : (terms 1 le_rfl).pG = 2 := h.2
  have hq : (terms 1 le_rfl).m * (terms 1 le_rfl).pB < (terms 1 le_rfl).pG := by
    rw [hB, hG]
    change ((1 : ℕ) : ℝ) * 1 < 2
    norm_num
  exact ⟨(terms 1 le_rfl).longer_not_superior (n := 2) (n' := 5) (by decide) (by decide),
    (terms 1 le_rfl).shorter_not_superior hq (k := 2) (n := 5) (by decide) (by decide) (by decide),
    (terms 1 le_rfl).short_rejected (n := 1) le_rfl (by decide)⟩

/-- **(a) consistent, the limit** (`m = 2`, `p = 1/3`, so `p (m + 1) = 1`): the limit of three terms is superior to
every longer tenure, for every chooser (the equality case, where the utilitarian is indifferent). -/
theorem terms_limit {n : ℕ} (hn : 3 < n) : (OneBad.mk 3 (by norm_num) ℕ (σT 2) (σT_nonneg 2)).Superior 3 n := by
  have h := sums (L := ℕ) (σ := σT 2) (hσ := σT_nonneg 2) 0
  have hB : (terms 2 (by norm_num)).pB = 1 := h.1
  have hG : (terms 2 (by norm_num)).pG = 2 := h.2
  have hq : (terms 2 (by norm_num)).pG ≤ (terms 2 (by norm_num)).m * (terms 2 (by norm_num)).pB := by
    rw [hB, hG]
    change (2 : ℝ) ≤ ((2 : ℕ) : ℝ) * 1
    norm_num
  exact (terms 2 (by norm_num)).limit_superior hq hn

/-- The loss of the governed individual `1` under emergency powers for `D` (`B = 2`, `β = 1`, `a = 0`, `α = 1`, base
`-2`). -/
noncomputable def σS (D : ℝ) (s b : Fin 3) : ℝ :=
  if b = 1 then (if oneBad 3 s 0 then 2 + D ^ 2 / 2 else (D - 2) ^ 2 / 2) else 0

theorem σS_nonneg (D : ℝ) (s b : Fin 3) : 0 ≤ σS D s b := by
  unfold σS
  split_ifs <;> positivity

/-- **The sunset model.** -/
noncomputable def sunset : Sunset (OneBad.mk 3 (by norm_num) ℝ σS σS_nonneg) where
  holder := 0
  actor := trivial
  S := {1}
  nonempty := Finset.singleton_nonempty _
  law D := D
  base _ := -2
  scale _ := 1
  scale_pos _ _ := one_pos
  vG D := 2 * D - 1 * D ^ 2 / 2
  vB D := -(0 * D + 1 * D ^ 2 / 2)
  welfare_in D s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    change -σS D s 1 = _
    unfold σS
    change _ = -2 + 1 * (if oneBad 3 s 0 then -(0 * D + 1 * D ^ 2 / 2) else 2 * D - 1 * D ^ 2 / 2)
    rw [ite_eq_left rfl]
    by_cases hs : oneBad 3 s 0 <;> simp [hs] <;> ring
  welfare_out D D' s b hb := by
    rw [Finset.mem_singleton] at hb
    change -σS D s b = -σS D' s b
    simp [σS, hb]
  B := 2
  β := 1
  a := 0
  α := 1
  hB := by norm_num
  hβ := one_pos
  ha := le_rfl
  hα := one_pos
  vG_eq _ := rfl
  vB_eq _ := rfl

/-- **(b) consistent**: `D* = 4/3`, and `D*` is superior to the period `2`, for every chooser. -/
theorem sunset_consistent : sunset.Dstar = 4 / 3 ∧
    (OneBad.mk 3 (by norm_num) ℝ σS σS_nonneg).Superior (4 / 3 : ℝ) 2 := by
  have h := sums (L := ℝ) (σ := σS) (hσ := σS_nonneg) 0
  have hB : sunset.pB = 1 := h.1
  have hG : sunset.pG = 2 := h.2
  have hD : sunset.Dstar = 4 / 3 := by
    unfold Sunset.Dstar Sunset.A Sunset.K
    rw [hB, hG]
    change (2 * 2 - 1 * 0) / (2 * 1 + 1 * 1) = (4 / 3 : ℝ)
    norm_num
  have hA : 0 ≤ sunset.A := by
    unfold Sunset.A; rw [hB, hG]; change (0 : ℝ) ≤ 2 * 2 - 1 * 0; norm_num
  refine ⟨hD, ?_⟩
  have := sunset.sunset_superior hA (D := 2) (by rw [hD]; norm_num)
  rw [hD] at this
  exact this

/-- The governed individual `2`'s outcome, solo (`false`) or renewed by the legislature (`true`): the executive is
individual `0`, the legislature individual `1`; `H = 2`, `θ = 1/2`. -/
noncomputable def outR (G : ℝ) (l : Bool) (s : Fin 3) : ℝ :=
  if l then (if oneBad 3 s 0 then (if oneBad 3 s 1 then -2 else -(1 / 2 * 2)) else
    (if oneBad 3 s 1 then 1 / 2 * G else G))
  else (if oneBad 3 s 0 then -2 else G)

theorem outR_le {G : ℝ} (hG : 0 ≤ G) (l : Bool) (s : Fin 3) : outR G l s ≤ G := by
  unfold outR
  split_ifs <;> linarith

noncomputable def σR (G : ℝ) (l : Bool) (s b : Fin 3) : ℝ := if b = 2 then G - outR G l s else 0

theorem σR_nonneg {G : ℝ} (hG : 0 ≤ G) (l : Bool) (s b : Fin 3) : 0 ≤ σR G l s b := by
  unfold σR
  split_ifs
  · linarith [outR_le hG l s]
  · exact le_rfl

/-- **The renewal model**, with a genuine emergency worth `G ≥ 0`. -/
noncomputable def renewal (G : ℝ) (hG : 0 ≤ G) : Renewal (OneBad.mk 3 (by norm_num) Bool (σR G) (σR_nonneg hG)) where
  exec := 0
  leg := 1
  exec_actor := trivial
  leg_actor := trivial
  split := ⟨0, rfl, by simp [oneBad]⟩
  S := {2}
  nonempty := Finset.singleton_nonempty _
  solo := false
  renewed := true
  base _ := -G
  scale _ := 1
  scale_pos _ _ := one_pos
  G := G
  H := 2
  θ := 1 / 2
  hG := hG
  hH := two_pos
  hθ0 := by norm_num
  hθ1 := by norm_num
  welfare_solo s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    change -σR G false s 2 = -G + 1 * (if oneBad 3 s 0 then -2 else G)
    unfold σR outR
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  welfare_renewed s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    change -σR G true s 2 = -G + 1 * (if oneBad 3 s 0 then (if oneBad 3 s 1 then -2 else -(1 / 2 * 2)) else
      (if oneBad 3 s 1 then 1 / 2 * G else G))
    unfold σR outR
    simp only [ite_true]
    ring
  welfare_out s b hb := by
    rw [Finset.mem_singleton] at hb
    change -σR G true s b = -σR G false s b
    simp [σR, hb]

/-- **(c) consistent, both ways**: renewal by the legislature is superior to the executive's own iff `G ≤ 2 = H`. -/
theorem renewal_iff {G : ℝ} (hG : 0 ≤ G) :
    (OneBad.mk 3 (by norm_num) Bool (σR G) (σR_nonneg hG)).Superior true false ↔ G ≤ 2 :=
  (renewal G hG).superior_iff

/-- The governed individual `1`'s loss with elections every `t` (`c = 1`, `α = 2`). -/
noncomputable def σF (t : ℝ) (s b : Fin 3) : ℝ :=
  if b = 1 ∧ 0 < t then (if oneBad 3 s 0 then 1 / t + t else 1 / t) else 0

theorem σF_nonneg (t : ℝ) (s b : Fin 3) : 0 ≤ σF t s b := by
  unfold σF
  split_ifs with h
  · have := h.2; positivity
  · have := h.2; positivity
  · exact le_rfl

/-- **The election-frequency model.** -/
noncomputable def frequency : Frequency (OneBad.mk 3 (by norm_num) ℝ σF σF_nonneg) where
  holder := 0
  actor := trivial
  S := {1}
  nonempty := Finset.singleton_nonempty _
  law t := t
  base _ := 0
  scale _ := 1
  scale_pos _ _ := one_pos
  vG t := if 0 < t then -(1 / t) else 0
  vB t := if 0 < t then -(1 / t + 2 * t / 2) else 0
  welfare_in t s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    change -σF t s 1 = _
    unfold σF
    change _ = 0 + 1 * (if oneBad 3 s 0 then (if 0 < t then -(1 / t + 2 * t / 2) else 0) else
      (if 0 < t then -(1 / t) else 0))
    by_cases ht : 0 < t <;> by_cases hs : oneBad 3 s 0 <;> simp [ht, hs]
  welfare_out t t' s b hb := by
    rw [Finset.mem_singleton] at hb
    change -σF t s b = -σF t' s b
    simp [σF, hb]
  c := 1
  α := 2
  hc := one_pos
  hα := two_pos
  vG_eq t ht := by simp [ht]
  vB_eq t ht := by simp [ht]

/-- **(d) consistent**: `tB = 1`, and the term `1` is superior to the term `1/2`, for every chooser. -/
theorem frequency_consistent : frequency.tB = 1 ∧
    (OneBad.mk 3 (by norm_num) ℝ σF σF_nonneg).Superior (1 : ℝ) (1 / 2) := by
  have hB : frequency.tB = 1 := by
    unfold Frequency.tB
    change Real.sqrt (2 * 1 / 2) = 1
    norm_num
  refine ⟨hB, ?_⟩
  have := frequency.short_rejected (t := 1 / 2) (by norm_num) (by rw [hB]; norm_num)
  rw [hB] at this
  exact this

theorem models_badMinority : BadMinority (OneBad.mk 3 (by norm_num) ℕ (σT 1) (σT_nonneg 1)) :=
  OneBad.mk_badMinority (by norm_num) le_rfl

end Models

end Lex.TermsEmergencies
