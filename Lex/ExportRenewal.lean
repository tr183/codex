/-
Lex.ExportRenewal: the charge on exports in a general linear market (Trade X33(2)(a)), and the renewal of emergency
powers when concurrence by another office has a cost (Const. Art. 102(4)).

Every chooser means every increasing concave `φ` (`Chooser`). "Clean" means a model without the veil.

**(A) The charge on exports, X33(2)(a)** (section `Export`). `TradeII.mWorld` is a market abroad in which demand,
home supply and foreign supply all have slope one; there `QuickWins.export_charge_best` finds the best charge on home
exports to be `(h + f)/2`, `h` the harm per unit (the same wherever produced) and `f` the charge the market abroad lays
on its own producers. Here the market is general and linear: inverse demand `A - b Q`, home marginal cost `c x`,
foreign marginal cost `a z` (`a, b, c > 0`), home exports charged `g`, foreign producers `f`. In its interior
equilibrium (`lPrice`, `lHome`, `lForeign`, `l_clears`):
- the world surplus is `((a + c)(A - h)² - Q)/(2D)` with `Q = (a + b)(g - h)² - 2b(g - h)(f - h) + (b + c)(f - h)²` and
  `D = bc + ab + ac` (`lWorld_eq`); `TradeII.mWorld` is the case `a = b = c = 1` (`lWorld_one`);
- the best charge on exports is `(a h + b f)/(a + b)` (`exportCharge`): every other charge loses exactly
  `(a + b)(g - g*)²/(2D)` (`lWorld_sub`), so it is the unique best (`export_charge_best`, `export_charge_unique`). It
  depends on the slope of demand abroad and the slope of foreign marginal cost, and on neither the size of the market
  nor the home producers' slope;
- it lies between `f` and `h` (`exportCharge_between`), and is the arithmetic mean `(h + f)/2` exactly when `a = b` or
  `f = h` (`exportCharge_eq_mean_iff`);
- given transfers, a law laying any other charge on exports is not justified where the law laying the best one is
  feasible (`charge_not_justified`, every chooser);
- a worked market (demand `100 - Q`, home cost `x`, foreign cost `3z`, `h = 10`, `f = 0`): the best charge is
  `7.5` (`review_export_charge`), not `5`, and gains `25/14` over `5` (`review_export_gain`), both quantities positive.
So "(h + f)/2" is exact only where demand abroad and foreign supply respond with equal slopes; the general rule
weights the home harm by the foreign cost slope and the foreign charge by the demand slope.

**(B) Renewal with a cost of concurrence, Const. Art. 102(4)** (section `RenewalCost`). `TermsEmergencies.Renewal`
compares the executive's own renewal (`solo`) with costless renewal by the legislature (`renewed`). Here `concur` is
renewal by the legislature costing each governed being `b` the amount `cost b ≥ 0` in every state (its share of the
cost of the concurring office). `P` is the total weight of the states (`totalW`), `q` the weight of the states in which
the executive is bad and the legislature good (`Renewal.q`; G2 makes the opposite mixed state equally likely).
- **The utilitarian** (`delta_id_cost`): the gain from requiring concurrence is
  `Σ_b chance b · (scale b · q (1 - θ)(H - G) - P · cost b)`. Requiring concurrence is every chooser's rule only if
  this is `≥ 0` (`net_of_superior`); where it is negative, it is not (`not_superior_of_net_neg`); where it is positive,
  the executive's own renewal does not reject concurrence (`concur_not_rejected`).
- **Where the executive and the legislature can be bad together** (some state has both bad), any positive cost borne
  by every governed being makes requiring concurrence never every chooser's rule, whatever `G` and `H`
  (`not_superior_of_joint`): a chooser near the floor loses the cost in the state where concurrence prevents nothing.
  With the cost in proportion to the stake (`cost b = κ · scale b`), requiring concurrence is every chooser's rule iff
  `κ = 0` and `G ≤ H` (`superior_iff_of_joint`).
- **Where they are never bad together**, it suffices that each governed being's cost is at most its share
  `scale b · q (1 - θ)(H - G)/P` (`superior_of_no_joint`); with the cost in proportion to the stake, requiring
  concurrence is every chooser's rule iff `P κ ≤ q (1 - θ)(H - G)` (`superior_iff_of_no_joint`), the utilitarian's
  condition.
- **A worked example** (`H = G`, any positive cost): requiring concurrence is not every chooser's rule
  (`not_superior_of_H_le_G`), though `p (1 - p) H = 75/4` exceeds the cost `1` (`review_renewal_numbers`).
-/
import Lex.QuickWins
import Lex.TermsEmergencies

open Finset Filter

namespace Lex.ExportRenewal

open Contract

variable {W : World} {C : Contract W}

/-! ## 1. (A) The charge on exports in a general linear market -/

section Export

/-- The denominator of the linear market: `b c + a b + a c`. -/
def mD (b c a : ℝ) : ℝ := b * c + a * b + a * c

theorem mD_pos {b c a : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) : 0 < mD b c a := by
  unfold mD; positivity

/-- The price of the market abroad: inverse demand `A - b Q`, home producers with marginal cost `c x` charged `g` per
unit, foreign producers with marginal cost `a z` charged `f`. -/
noncomputable def lPrice (A b c a g f : ℝ) : ℝ := (a * c * A + a * b * g + b * c * f) / mD b c a

/-- The home producers' exports: price less charge equals marginal cost. -/
noncomputable def lHome (A b c a g f : ℝ) : ℝ := (lPrice A b c a g f - g) / c

/-- The foreign producers' output. -/
noncomputable def lForeign (A b c a g f : ℝ) : ℝ := (lPrice A b c a g f - f) / a

/-- The world surplus of the market when every unit, wherever produced, does the harm `h`: the buyers' gross gain less
the costs of production and the harm. The charges are transfers and do not count. -/
noncomputable def lWorld (A b c a h g f : ℝ) : ℝ :=
  (A - h) * (lHome A b c a g f + lForeign A b c a g f) - b * (lHome A b c a g f + lForeign A b c a g f) ^ 2 / 2 -
    c * lHome A b c a g f ^ 2 / 2 - a * lForeign A b c a g f ^ 2 / 2

/-- **The market clears** (clean): each source's price net of its charge is its marginal cost, and demand at the price
is the two sources' output. -/
theorem l_clears {A b c a g f : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) :
    c * lHome A b c a g f + g = lPrice A b c a g f ∧ a * lForeign A b c a g f + f = lPrice A b c a g f ∧
      A - b * (lHome A b c a g f + lForeign A b c a g f) = lPrice A b c a g f := by
  have hD := (mD_pos hb hc ha).ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold lHome; field_simp; ring
  · unfold lForeign; field_simp; ring
  · unfold lHome lForeign lPrice
    unfold mD at hD ⊢
    field_simp
    ring

/-- **The world surplus under any two charges** (clean): `((a + c)(A - h)² - Q)/(2D)`, where
`Q = (a + b)(g - h)² - 2b(g - h)(f - h) + (b + c)(f - h)²` and `D = bc + ab + ac`. -/
theorem lWorld_eq {A b c a h g f : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) :
    lWorld A b c a h g f = ((a + c) * (A - h) ^ 2 - ((a + b) * (g - h) ^ 2 - 2 * b * (g - h) * (f - h) +
      (b + c) * (f - h) ^ 2)) / (2 * mD b c a) := by
  have hD := (mD_pos hb hc ha).ne'
  unfold lWorld lHome lForeign lPrice
  unfold mD at hD ⊢
  field_simp
  ring

/-- **The unit-slope market is `TradeII.mWorld`** (clean): with `a = b = c = 1` and `A = c₀`. -/
theorem lWorld_one (c₀ h g f : ℝ) : lWorld c₀ 1 1 1 h g f = TradeII.mWorld c₀ h g f := by
  rw [lWorld_eq one_pos one_pos one_pos, TradeII.mWorld_eq]
  unfold mD
  ring

/-- The best charge on exports: `(a h + b f)/(a + b)`, `a` the slope of foreign marginal cost and `b` the slope of
demand abroad. -/
noncomputable def exportCharge (a b h f : ℝ) : ℝ := (a * h + b * f) / (a + b)

/-- **What any other charge loses** (clean): exactly `(a + b)(g - g*)²/(2D)`, `g*` the best charge. -/
theorem lWorld_sub {A b c a h g f : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) :
    lWorld A b c a h (exportCharge a b h f) f - lWorld A b c a h g f =
      (a + b) * (g - exportCharge a b h f) ^ 2 / (2 * mD b c a) := by
  have hD := (mD_pos hb hc ha).ne'
  have hab : a + b ≠ 0 := by positivity
  rw [lWorld_eq hb hc ha, lWorld_eq hb hc ha]
  unfold exportCharge
  field_simp
  ring

/-- **The best charge on exports** (clean; X33(2)(a)): in the linear market abroad, the world surplus is greatest
when exports bear `(a h + b f)/(a + b)`, whatever the size of the market `A` and the home producers' slope `c`. -/
theorem export_charge_best {A b c a h f : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (g : ℝ) :
    lWorld A b c a h g f ≤ lWorld A b c a h (exportCharge a b h f) f := by
  have e := lWorld_sub (A := A) (h := h) (g := g) (f := f) hb hc ha
  have : 0 ≤ (a + b) * (g - exportCharge a b h f) ^ 2 / (2 * mD b c a) := by
    have := mD_pos hb hc ha
    positivity
  linarith

/-- **And it is the only best charge** (clean): any other charge gives the world strictly less. -/
theorem export_charge_unique {A b c a h f g : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (hg : g ≠ exportCharge a b h f) : lWorld A b c a h g f < lWorld A b c a h (exportCharge a b h f) f := by
  have e := lWorld_sub (A := A) (h := h) (g := g) (f := f) hb hc ha
  have : 0 < (a + b) * (g - exportCharge a b h f) ^ 2 / (2 * mD b c a) := by
    have := mD_pos hb hc ha
    have : 0 < (g - exportCharge a b h f) ^ 2 := by
      have : g - exportCharge a b h f ≠ 0 := sub_ne_zero.2 hg
      positivity
    positivity
  linarith

/-- **The best charge lies between the foreign charge and the harm** (clean): for `f ≤ h`, `f ≤ g* ≤ h`; the full harm
`h` is best only where `f = h`. -/
theorem exportCharge_between {a b h f : ℝ} (ha : 0 < a) (hb : 0 < b) (hfh : f ≤ h) :
    f ≤ exportCharge a b h f ∧ exportCharge a b h f ≤ h := by
  unfold exportCharge
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **The arithmetic mean is the case of equal slopes** (clean): `(a h + b f)/(a + b) = (h + f)/2` iff `a = b` or
`f = h`. -/
theorem exportCharge_eq_mean_iff {a b h f : ℝ} (ha : 0 < a) (hb : 0 < b) :
    exportCharge a b h f = (h + f) / 2 ↔ a = b ∨ f = h := by
  unfold exportCharge
  have hab : a + b ≠ 0 := by positivity
  rw [div_eq_div_iff hab two_ne_zero]
  constructor
  · intro hE
    have : (a - b) * (h - f) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- **Only the best charge is justified, given transfers** (every chooser; X33(2)(a)). Where a law charging exports
`g` and a feasible law charging `(a h + b f)/(a + b)` differ, for the group concerned, only in the world surplus of the
linear market abroad, and no one outside the group is worse off under the second, the first is not justified unless
`g` is the best charge. -/
theorem charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lg lB : C.Law} {κ : C.State → ℝ}
    {A b c a h f g : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (hT : Contract.Transfers C G)
    (hlB : lB ∈ C.feasible) (hout : ∀ s x, x ∉ G → C.welfare lg s x ≤ C.welfare lB s x)
    (hg : ∀ s, total C G lg s = κ s + lWorld A b c a h g f)
    (hB : ∀ s, total C G lB s = κ s + lWorld A b c a h (exportCharge a b h f) f)
    (hne : g ≠ exportCharge a b h f) : ¬ C.Justified lg :=
  Transfers.not_justified_of_total hT hlB hout hg hB (export_charge_unique hb hc ha hne)

/-- **A worked market** (clean): demand `100 - Q`, home cost `x`, foreign cost `3z`, harm `10`, no foreign charge.
The best charge on exports is `7.5`. -/
theorem review_export_charge : exportCharge 3 1 10 0 = 15 / 2 := by
  unfold exportCharge; norm_num

/-- **The worked market: the gain of `7.5` over the mean `5`** is `25/14`, and at both charges both sources produce
a positive amount (the equilibrium is interior). -/
theorem review_export_gain :
    lWorld 100 1 1 3 10 (15 / 2) 0 - lWorld 100 1 1 3 10 5 0 = 25 / 14 ∧
      0 < lHome 100 1 1 3 5 0 ∧ 0 < lForeign 100 1 1 3 5 0 ∧
      0 < lHome 100 1 1 3 (15 / 2) 0 ∧ 0 < lForeign 100 1 1 3 (15 / 2) 0 := by
  rw [lWorld_eq one_pos one_pos (by norm_num), lWorld_eq one_pos one_pos (by norm_num)]
  unfold lHome lForeign lPrice mD
  norm_num

end Export

/-! ## 2. (B) Renewal with a cost of concurrence, Const. Art. 102(4) -/

section RenewalCostSec

open TermsEmergencies Classical

/-- **Renewal by the legislature at a cost** (`TermsEmergencies.Renewal`, with a cost). `concur` is renewal by the
legislature, as in `renewed`, with each governed being `b ∈ S` bearing `cost b ≥ 0` in every state: its share of what
the concurring office costs, paid whether or not the office prevents anything. The costless `renewed` is the reference
point only (it need not be feasible). Outside `S` no one is affected. -/
structure RenewalCost (C : Contract W) extends TermsEmergencies.Renewal C where
  concur : C.Law
  cost : W.Being → ℝ
  cost_nonneg : ∀ b ∈ S, 0 ≤ cost b
  welfare_concur : ∀ s b, b ∈ S → C.welfare concur s b = C.welfare renewed s b - cost b
  concur_out : ∀ s b, b ∉ S → C.welfare concur s b = C.welfare solo s b

namespace RenewalCost

variable (R : RenewalCost C)

/-- The total weight of the states. -/
noncomputable def totalW (C : Contract W) : ℝ := ∑ s ∈ C.states, C.prob s

theorem totalW_pos (R : RenewalCost C) : 0 < totalW C := by
  obtain ⟨s, -⟩ := (C.bad_possible R.exec R.exec_actor).1
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

/-- The executive is good in some state, so the weight `q` of the states in which it is bad and the legislature good
is less than the whole. -/
theorem q_lt (R : RenewalCost C) : R.q < totalW C := by
  obtain ⟨s₁, hs₁⟩ := (C.bad_possible R.exec R.exec_actor).2
  unfold Renewal.q totalW
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₁, C.mem_states s₁, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact (C.prob_pos s).le
  · rw [ite_eq_right (fun h => hs₁ h.1)]
    exact C.prob_pos s₁

/-- **One governed being's expected gain from requiring concurrence** (clean): `scale b · q (1 - θ)(H - G)` from the
two mixed states, less the cost `P · cost b` paid in every state. -/
theorem lin (b : W.Being) (hb : b ∈ R.S) :
    ∑ s ∈ C.states, C.prob s * (C.welfare R.concur s b - C.welfare R.solo s b) =
      R.scale b * R.q * (1 - R.θ) * (R.H - R.G) - totalW C * R.cost b := by
  have e1 : ∀ s ∈ C.states, C.prob s * (C.welfare R.concur s b - C.welfare R.solo s b) =
      R.scale b * (1 - R.θ) * R.H * (if C.bad s R.exec ∧ ¬ C.bad s R.leg then C.prob s else 0) -
      R.scale b * (1 - R.θ) * R.G * (if ¬ C.bad s R.exec ∧ C.bad s R.leg then C.prob s else 0) -
      R.cost b * C.prob s := by
    intro s _
    rw [R.welfare_concur s b hb, R.welfare_renewed s b hb, R.welfare_solo s b hb]
    by_cases h1 : C.bad s R.exec <;> by_cases h2 : C.bad s R.leg <;> simp [h1, h2] <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hq : R.q = ∑ s ∈ C.states, if C.bad s R.exec ∧ ¬ C.bad s R.leg then C.prob s else 0 := rfl
  have hq' : R.q' = ∑ s ∈ C.states, if ¬ C.bad s R.exec ∧ C.bad s R.leg then C.prob s else 0 := rfl
  rw [← hq, ← hq', R.q_eq]
  unfold totalW
  ring

/-- The utilitarian's net gain from requiring concurrence. -/
noncomputable def net : ℝ :=
  ∑ b ∈ R.S, C.chance b * (R.scale b * R.q * (1 - R.θ) * (R.H - R.G) - totalW C * R.cost b)

/-- **The utilitarian's gain from requiring concurrence** (Const. Art. 102(4)): `net`, that is
`Σ_b chance b · (scale b · q (1 - θ)(H - G) - P · cost b)`. -/
theorem delta_id_cost : delta C R.S id R.concur R.solo = R.net := by
  unfold Contract.delta net
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← R.lin b hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [id]
  ring

/-- **Requiring concurrence is every chooser's rule only if the utilitarian's net gain is not negative.** -/
theorem net_of_superior (h : C.Superior R.concur R.solo) : 0 ≤ R.net := by
  by_contra hn
  push Not at hn
  refine not_superior_of_delta R.S (fun s b hb => (R.concur_out s b hb).symm) chooser_id ?_ h
  rw [delta_swap, R.delta_id_cost]
  linarith

/-- **Where the net gain is negative, requiring concurrence is not every chooser's rule** (the utilitarian prefers
the executive's own renewal). -/
theorem not_superior_of_net_neg (h : R.net < 0) : ¬ C.Superior R.concur R.solo :=
  fun hS => absurd (R.net_of_superior hS) (not_le.2 h)

/-- **Where the net gain is positive, the executive's own renewal does not reject concurrence** (the utilitarian
prefers concurrence). -/
theorem concur_not_rejected (h : 0 < R.net) : ¬ C.Superior R.solo R.concur :=
  not_superior_of_delta R.S R.concur_out chooser_id (by rw [R.delta_id_cost]; exact h)

/-- **Where the executive and the legislature can be bad together, a positive cost borne by every governed being
makes requiring concurrence never every chooser's rule**, whatever `G` and `H`. In the state where both are bad,
concurrence prevents nothing and still costs; the chooser `min (·) m`, `m` the lowest outcome of a pretext under the
executive's own renewal, loses there and gains nowhere. -/
theorem not_superior_of_joint (hj : ∃ s, C.bad s R.exec ∧ C.bad s R.leg) (hc : ∀ b ∈ R.S, 0 < R.cost b) :
    ¬ C.Superior R.concur R.solo := by
  obtain ⟨b₀, hb₀, hmin⟩ := R.S.exists_min_image R.xs R.nonempty
  have hsolo : ∀ s, ∀ b ∈ R.S, R.xs b₀ ≤ C.welfare R.solo s b := by
    intro s b hb
    have h1 := hmin b hb
    have hs := R.scale_pos b hb
    unfold Renewal.xs at h1 ⊢
    rw [R.welfare_solo s b hb]
    split_ifs
    · exact h1
    · nlinarith [mul_pos hs R.hH, mul_nonneg hs.le R.hG]
  refine not_superior_of_delta R.S (fun s b hb => (R.concur_out s b hb).symm) (chooser_min (R.xs b₀)) ?_
  unfold Contract.delta
  obtain ⟨s₀, h1, h2⟩ := hj
  have hnn : ∀ s, ∀ b ∈ R.S, 0 ≤ C.prob s * C.chance b *
      (min (C.welfare R.solo s b) (R.xs b₀) - min (C.welfare R.concur s b) (R.xs b₀)) := by
    intro s b hb
    rw [min_eq_right (hsolo s b hb)]
    exact mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos b)).le (sub_nonneg.2 (min_le_right _ _))
  refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b hb => hnn s b hb)
    ⟨s₀, C.mem_states s₀, Finset.sum_pos' (fun b hb => hnn s₀ b hb) ⟨b₀, hb₀, ?_⟩⟩
  have hw : C.welfare R.concur s₀ b₀ = R.xs b₀ - R.cost b₀ := by
    rw [R.welfare_concur _ _ hb₀, R.welfare_renewed _ _ hb₀, ite_eq_left h1, ite_eq_left h2]
    rfl
  have hcb := hc b₀ hb₀
  beta_reduce
  rw [min_eq_right (hsolo s₀ b₀ hb₀), hw, min_eq_left (by linarith)]
  exact mul_pos (mul_pos (C.prob_pos s₀) (C.chance_pos b₀)) (by linarith)

/-- The chord of a concave function lies below it. -/
theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) {a u Y : ℝ} (hau : a ≤ u) (huY : u ≤ Y) :
    φ a * (Y - u) + φ Y * (u - a) ≤ φ u * (Y - a) := by
  rcases eq_or_lt_of_le (hau.trans huY) with hEq | hlt
  · obtain rfl : u = a := by linarith
    obtain rfl : Y = u := by linarith
    simp
  · have hYa : 0 < Y - a := sub_pos.2 hlt
    have hne := hYa.ne'
    have key := hφ.2.2 (Set.mem_univ a) (Set.mem_univ Y) (div_nonneg (sub_nonneg.2 huY) hYa.le)
      (div_nonneg (sub_nonneg.2 hau) hYa.le) (by rw [← add_div]; exact (div_eq_one_iff_eq hne).2 (by ring))
    have hu : ((Y - u) / (Y - a)) • a + ((u - a) / (Y - a)) • Y = u := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hu, smul_eq_mul, smul_eq_mul] at key
    have e : φ a * (Y - u) + φ Y * (u - a) = (Y - a) * ((Y - u) / (Y - a) * φ a + (u - a) / (Y - a) * φ Y) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hYa.le]

/-- Moving from an endpoint `v ∈ {a, Y}` to a point `u` of `[a, Y]`: a concave chooser gains at least the chord's
slope times the change. -/
theorem chord_diff {φ : ℝ → ℝ} (hφ : Chooser φ) {a u v Y : ℝ} (hau : a ≤ u) (huY : u ≤ Y)
    (hv : v = a ∨ v = Y) : (φ Y - φ a) * (u - v) ≤ (Y - a) * (φ u - φ v) := by
  have k := chord hφ hau huY
  rcases hv with rfl | rfl <;> nlinarith [k]

/-- **Where the executive and the legislature are never bad together, requiring concurrence is every chooser's rule
when each governed being's cost is at most its share of the prevented harm net of the lost benefit**:
`P · cost b ≤ scale b · q (1 - θ)(H - G)` for every `b`. Each being's lottery under concurrence lies within the
range of its lottery under the executive's own renewal and has a mean no lower, so every concave chooser weakly
prefers it; the chooser `min (·) m`, `m` the lowest outcome of a pretext ended by the legislature, strictly. -/
theorem superior_of_no_joint (hnj : ∀ s, C.bad s R.exec → ¬ C.bad s R.leg)
    (hc : ∀ b ∈ R.S, totalW C * R.cost b ≤ R.scale b * R.q * (1 - R.θ) * (R.H - R.G)) :
    C.Superior R.concur R.solo := by
  have hP := R.totalW_pos
  have hqP := R.q_lt
  have hθ := sub_pos.2 R.hθ1
  have hcb : ∀ b ∈ R.S, R.cost b < R.scale b * (1 - R.θ) * R.H := by
    intro b hb
    have hs := R.scale_pos b hb
    have h1 := hc b hb
    have hk : 0 < R.scale b * (1 - R.θ) * R.H := by have := R.hH; positivity
    have h2 : R.scale b * R.q * (1 - R.θ) * (R.H - R.G) ≤ R.q * (R.scale b * (1 - R.θ) * R.H) := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hs.le R.q_pos.le) hθ.le) R.hG]
    have h3 : R.q * (R.scale b * (1 - R.θ) * R.H) < totalW C * (R.scale b * (1 - R.θ) * R.H) :=
      mul_lt_mul_of_pos_right hqP hk
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hP.le]
  have hsolo : ∀ s, ∀ b ∈ R.S, C.welfare R.solo s b = R.xs b ∨ C.welfare R.solo s b = R.ys b := by
    intro s b hb
    rw [R.welfare_solo s b hb]
    by_cases h : C.bad s R.exec
    · left; rw [ite_eq_left h]; rfl
    · right; rw [ite_eq_right h]; rfl
  have hbounds : ∀ s, ∀ b ∈ R.S, R.xr b - R.cost b ≤ C.welfare R.concur s b ∧
      C.welfare R.concur s b ≤ R.ys b := by
    intro s b hb
    have hs := R.scale_pos b hb
    have hc0 := R.cost_nonneg b hb
    have k1 := mul_nonneg hs.le (mul_nonneg R.hθ0 R.hH.le)
    have k2 := mul_nonneg hs.le (mul_nonneg R.hθ0 R.hG)
    have k3 := mul_nonneg hs.le (mul_nonneg hθ.le R.hG)
    have k4 := mul_nonneg hs.le R.hG
    rw [R.welfare_concur s b hb, R.welfare_renewed s b hb]
    unfold Renewal.xr Renewal.ys
    by_cases h1 : C.bad s R.exec
    · rw [ite_eq_left h1, ite_eq_right (hnj s h1)]
      constructor <;> nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : C.bad s R.leg
      · rw [ite_eq_left h2]; constructor <;> nlinarith
      · rw [ite_eq_right h2]; constructor <;> nlinarith
  have hxs : ∀ b ∈ R.S, R.xs b < R.xr b - R.cost b := by
    intro b hb
    have := hcb b hb
    unfold Renewal.xs Renewal.xr
    nlinarith
  refine ⟨prefers_of_delta R.S R.concur_out fun φ hφ => ?_, ?_⟩
  · unfold Contract.delta
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun b hb => ?_
    have hs := R.scale_pos b hb
    have hYa : 0 < R.ys b - R.xs b := by
      unfold Renewal.ys Renewal.xs
      nlinarith [mul_pos hs R.hH, mul_nonneg hs.le R.hG]
    have hper : ∀ s ∈ C.states, (φ (R.ys b) - φ (R.xs b)) *
        (C.prob s * (C.welfare R.concur s b - C.welfare R.solo s b)) ≤
        (R.ys b - R.xs b) * (C.prob s * (φ (C.welfare R.concur s b) - φ (C.welfare R.solo s b))) := by
      intro s _
      have k := chord_diff hφ (le_trans (hxs b hb).le (hbounds s b hb).1) (hbounds s b hb).2 (hsolo s b hb)
      have hp := (C.prob_pos s).le
      nlinarith [mul_le_mul_of_nonneg_left k hp]
    have hsum := Finset.sum_le_sum hper
    rw [← Finset.mul_sum, ← Finset.mul_sum, R.lin b hb] at hsum
    have hφYa : 0 ≤ φ (R.ys b) - φ (R.xs b) := sub_nonneg.2 (hφ.1 (sub_nonneg.1 hYa.le))
    have hlin : 0 ≤ R.scale b * R.q * (1 - R.θ) * (R.H - R.G) - totalW C * R.cost b := by linarith [hc b hb]
    have h0 := le_trans (mul_nonneg hφYa hlin) hsum
    have h1 := (mul_nonneg_iff_of_pos_left hYa).1 h0
    have e : ∑ s ∈ C.states, C.prob s * C.chance b *
        (φ (C.welfare R.concur s b) - φ (C.welfare R.solo s b)) = C.chance b *
        ∑ s ∈ C.states, C.prob s * (φ (C.welfare R.concur s b) - φ (C.welfare R.solo s b)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    exact mul_nonneg (C.chance_pos b).le h1
  · obtain ⟨b₀, hb₀, hmin⟩ := R.S.exists_min_image (fun b => R.xr b - R.cost b) R.nonempty
    refine ⟨fun x => min x (R.xr b₀ - R.cost b₀), chooser_min _,
      (eventually_value_sub R.S R.concur_out (fun x => min x (R.xr b₀ - R.cost b₀))).mono fun T hT => ?_⟩
    suffices h : 0 < delta C R.S (fun x => min x (R.xr b₀ - R.cost b₀)) R.concur R.solo by linarith
    unfold Contract.delta
    obtain ⟨s₀, hs₀⟩ := (C.bad_possible R.exec R.exec_actor).1
    have hge : ∀ s, ∀ b ∈ R.S, R.xr b₀ - R.cost b₀ ≤ C.welfare R.concur s b :=
      fun s b hb => (hmin b hb).trans (hbounds s b hb).1
    have hnn : ∀ s, ∀ b ∈ R.S, 0 ≤ C.prob s * C.chance b * (min (C.welfare R.concur s b) (R.xr b₀ - R.cost b₀) -
        min (C.welfare R.solo s b) (R.xr b₀ - R.cost b₀)) := by
      intro s b hb
      rw [min_eq_right (hge s b hb)]
      exact mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos b)).le (sub_nonneg.2 (min_le_right _ _))
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b hb => hnn s b hb)
      ⟨s₀, C.mem_states s₀, Finset.sum_pos' (fun b hb => hnn s₀ b hb) ⟨b₀, hb₀, ?_⟩⟩
    have hw : C.welfare R.solo s₀ b₀ = R.xs b₀ := by rw [R.welfare_solo _ _ hb₀, ite_eq_left hs₀]; rfl
    have hlt := hxs b₀ hb₀
    beta_reduce
    rw [min_eq_right (hge s₀ b₀ hb₀), hw, min_eq_left hlt.le]
    exact mul_pos (mul_pos (C.prob_pos s₀) (C.chance_pos b₀)) (by linarith)

/-- With the cost in proportion to the stake (`cost b = κ · scale b`; equal shares where the scales are equal), the
utilitarian's net gain is `(Σ_b chance b · scale b)(q (1 - θ)(H - G) - P κ)`. -/
theorem net_prop {κ : ℝ} (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    R.net = (∑ b ∈ R.S, C.chance b * R.scale b) * (R.q * (1 - R.θ) * (R.H - R.G) - totalW C * κ) := by
  unfold net
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b hb => by rw [hκ b hb]; ring

/-- **Never bad together, cost in proportion to the stake: the exact rule** (every chooser; Const. Art. 102(4)).
Requiring concurrence is every chooser's rule iff `P κ ≤ q (1 - θ)(H - G)`: the cost per unit of stake is at most the
chance of a mixed state times the harm prevented net of the benefit lost. -/
theorem superior_iff_of_no_joint (hnj : ∀ s, C.bad s R.exec → ¬ C.bad s R.leg) {κ : ℝ}
    (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    C.Superior R.concur R.solo ↔ totalW C * κ ≤ R.q * (1 - R.θ) * (R.H - R.G) := by
  constructor
  · intro h
    have h0 := R.net_of_superior h
    rw [R.net_prop hκ] at h0
    have hχ : 0 < ∑ b ∈ R.S, C.chance b * R.scale b :=
      Finset.sum_pos (fun b hb => mul_pos (C.chance_pos b) (R.scale_pos b hb)) R.nonempty
    linarith [(mul_nonneg_iff_of_pos_left hχ).1 h0]
  · intro h
    refine R.superior_of_no_joint hnj fun b hb => ?_
    rw [hκ b hb]
    nlinarith [mul_le_mul_of_nonneg_left h (R.scale_pos b hb).le]

/-- With no cost, requiring concurrence is the costless renewal of `TermsEmergencies.Renewal`. -/
theorem welfare_eq_of_zero (h0 : ∀ b ∈ R.S, R.cost b = 0) (s : C.State) (b : W.Being) :
    C.welfare R.concur s b = C.welfare R.renewed s b := by
  by_cases hb : b ∈ R.S
  · rw [R.welfare_concur s b hb, h0 b hb, sub_zero]
  · rw [R.concur_out s b hb, R.welfare_out s b hb]

theorem superior_iff_renewed (h0 : ∀ b ∈ R.S, R.cost b = 0) :
    C.Superior R.concur R.solo ↔ C.Superior R.renewed R.solo := by
  have hv : ∀ T φ, C.value T φ R.concur = C.value T φ R.renewed := by
    intro T φ
    unfold Contract.value
    simp only [R.welfare_eq_of_zero h0]
  simp only [Contract.Superior, Contract.Prefers, hv]

/-- **Possibly bad together, cost in proportion to the stake: the exact rule** (every chooser; Const. Art. 102(4)).
Requiring concurrence is every chooser's rule iff it costs nothing and `G ≤ H`. -/
theorem superior_iff_of_joint (hj : ∃ s, C.bad s R.exec ∧ C.bad s R.leg) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    C.Superior R.concur R.solo ↔ κ = 0 ∧ R.G ≤ R.H := by
  constructor
  · intro h
    have hk : κ = 0 := by
      by_contra hne
      have hpos : 0 < κ := lt_of_le_of_ne hκ0 (Ne.symm hne)
      exact R.not_superior_of_joint hj (fun b hb => by rw [hκ b hb]; exact mul_pos hpos (R.scale_pos b hb)) h
    have h0 : ∀ b ∈ R.S, R.cost b = 0 := fun b hb => by rw [hκ b hb, hk, zero_mul]
    exact ⟨hk, R.toRenewal.superior_iff.1 ((R.superior_iff_renewed h0).1 h)⟩
  · rintro ⟨hk, hGH⟩
    have h0 : ∀ b ∈ R.S, R.cost b = 0 := fun b hb => by rw [hκ b hb, hk, zero_mul]
    exact (R.superior_iff_renewed h0).2 (R.toRenewal.superior hGH)

/-- **A worked example** (Const. Art. 102(4)): where a genuine emergency gains at least what a pretext harms
(`H ≤ G`, as with `H = G = 100`) and some governed being bears a positive cost, requiring concurrence is not every
chooser's rule, whatever the chances: the utilitarian's net gain is negative. -/
theorem not_superior_of_H_le_G (hHG : R.H ≤ R.G) (hc : ∃ b ∈ R.S, 0 < R.cost b) :
    ¬ C.Superior R.concur R.solo := by
  apply R.not_superior_of_net_neg
  have hP := R.totalW_pos
  have hθ := sub_pos.2 R.hθ1
  have hX : ∀ b ∈ R.S, R.scale b * R.q * (1 - R.θ) * (R.H - R.G) ≤ 0 := fun b hb =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (R.scale_pos b hb).le R.q_pos.le) hθ.le) (by linarith)
  obtain ⟨b₁, hb₁, hc₁⟩ := hc
  unfold net
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun b hb => ?_) ⟨b₁, hb₁, ?_⟩
  · have := hX b hb
    have h1 : 0 ≤ totalW C * R.cost b - R.scale b * R.q * (1 - R.θ) * (R.H - R.G) := by
      nlinarith [mul_nonneg hP.le (R.cost_nonneg b hb)]
    nlinarith [mul_nonneg (C.chance_pos b).le h1]
  · have := hX b₁ hb₁
    have h1 : 0 < totalW C * R.cost b₁ - R.scale b₁ * R.q * (1 - R.θ) * (R.H - R.G) := by
      nlinarith [mul_pos hP hc₁]
    nlinarith [mul_pos (C.chance_pos b₁) h1]

/-- **The worked example's numbers** (clean): with `H = G = 100`, `p = q = θ = 1/4` and cost `1`, the article's old test
`p (1 - p) H = 75/4` exceeds the cost, while the net gain per unit of stake `q (1 - θ)(H - G) - 1` is `-1`. -/
theorem review_renewal_numbers :
    (1 / 4 : ℝ) * (1 - 1 / 4) * 100 = 75 / 4 ∧ (1 : ℝ) < 75 / 4 ∧
      (1 / 4 : ℝ) * (1 - 1 / 4) * (100 - 100) - 1 = -1 := by
  norm_num

end RenewalCost

end RenewalCostSec

end Lex.ExportRenewal
