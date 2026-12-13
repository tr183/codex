/-
Lex.RetreatRegion: the duty to retreat, the exact region in which every chooser agrees, and its reading for polities
(Chapter 4, Article R25(4); Chapter 7, Article I17(5)). Imports Lex.ForceDefence.

"Every chooser" means every increasing concave valuation. The model is `ForceDefence.Retreat` with the starting levels
named (`RetreatAt`): in each state the pair of attacker and defender, of equal standing, is untouched, or the attack is
fought under standing (`lS`; the least sufficient force costs the attacker `f`), or the threat of force deters it under
standing while the duty to retreat (`lR`) lets it through; under the duty every attack made costs the defender `c`. The
attacker starts at `wA`, the defender at `wD`. `F` is the weight of the fought states, `M` of all attack states under
the duty, so `s = F / M` is the share of attacks fought.

WHAT IS DERIVED
1. Common baseline (`wA = wD`), exactly (Article R25(4)):
   (a) every chooser weakly prefers the duty iff `c M ≤ f F`, i.e. `c ≤ s f`: retreat costs no more than the force
       times the share of attacks fought (`retreat_prefers_iff`); the duty is superior iff moreover `c < f` and some
       attack is fought (`retreat_superior_iff`);
   (b) every chooser weakly prefers standing iff `f ≤ c` or no attack is fought (`stand_prefers_iff`); standing is
       superior iff moreover `f F < c M` (`stand_superior_iff`);
   (c) the choosers split iff `s f < c < f` (`retreat_split_iff`): the utilitarian strictly prefers standing and
       `min (·, w − c)` strictly prefers the duty; neither law is superior (`retreat_split`).
   `ForceDefence.Models.retreat_split_model` (`s = 1/3`, `f = 2`, `c = 1`) lies in the split region;
   `Models.retreat_dominance_model` (`s = 1/3`, `f = 4`, `c = 1`) lies in region (a): attacks are let through and the
   duty is still superior and justified, standing not justified.
2. Unequal starting levels (Article R25(4)): `retreat_exact` gives the exact conditions for any `wA`, `wD`
   (`GainCovers`, proved exact for every chooser in `gain_covers_iff`). If the defender starts no worse off than the
   attacker (`wA ≤ wD`), rule (a) survives unchanged (`retreat_prefers_iff_of_le`). If the attacker starts higher by
   `Δ > 0`, every chooser prefers the duty iff `c M ≤ (f − Δ) F` (`retreat_prefers_iff_of_lt`): the head start is
   taken off the force cost. `Models.retreat_unequal_split_model` (attacker 100, defender 0, `f = 2`, `c = 1`, nothing
   let through): the choosers split and both laws are justified.
3. Polities (Article I17(5)). A polity has no place behind the veil; its costs are carried to its members
   (`RetreatGroup`): each of the attacking polity's `n` members bears `a` of the force, each of the attacked polity's
   `m` members bears `d` of the retreat, each side from a common starting level. The comparison is then exact
   (`group_retreat_exact`): the individual rule applied to the members with their shares. At a common baseline every
   chooser prefers the duty iff the totals `c = m d`, `f = n a` satisfy `c M ≤ f F` and a member's share of the
   retreat is no more than a member's share of the force (`d ≤ a`) (`group_retreat_prefers_iff`); for polities of
   equal size the second condition follows from the first and the state rule is the individual rule read with the
   totals (`group_retreat_prefers_iff_equal`). The individual premise is the case of one member a side
   (`RetreatAt.toGroup`).

NOT DERIVED HERE
- The share of attacks fought and the sizes of `f` and `c`, for a polity or a person: facts, not mathematics.
- Costs that fall unequally on a polity's members, members at different starting levels, or harm to third parties:
  `RetreatGroup` assumes equal shares, a common level on each side and no one else affected; outside it the
  comparison must be made being by being (`Contract.value`).
- In the split region the choice between the two laws: a DEFAULT, not a theorem.
-/
import Lex.ForceDefence

open Finset Filter

namespace Lex.RetreatRegion

/-! ## 1. Two losses compared by every chooser (clean) -/

/-- **Chords of a chooser.** For an increasing concave valuation, the average slope over an interval is no smaller than
over an interval lying above it (both ends no lower). -/
theorem chord_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ < y₁) (h2 : x₂ < y₂) (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) : (φ y₂ - φ x₂) * (y₁ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) := by
  have hg : ConvexOn ℝ Set.univ (fun x => -φ x) := hφ.2.neg
  have e1 := hg.secant_mono (a := x₁) (x := y₁) (y := y₂) trivial trivial trivial h1.ne' (by linarith) hy
  have e2 := hg.secant_mono (a := y₂) (x := x₁) (y := x₂) trivial trivial trivial (by linarith) h2.ne hx
  have hL : 0 < y₂ - x₁ := by linarith
  rw [div_le_div_iff₀ (by linarith) hL] at e1
  rw [show x₁ - y₂ = -(y₂ - x₁) by ring, show x₂ - y₂ = -(y₂ - x₂) by ring, div_neg, div_neg, neg_le_neg_iff,
    div_le_div_iff₀ (by linarith) hL] at e2
  have k1 := mul_le_mul_of_nonneg_right e1 (by linarith : (0 : ℝ) ≤ y₂ - x₂)
  have k2 := mul_le_mul_of_nonneg_right e2 (by linarith : (0 : ℝ) ≤ y₁ - x₁)
  have key : (φ y₂ - φ x₂) * (y₁ - x₁) * (y₂ - x₁) ≤ (φ y₁ - φ x₁) * (y₂ - x₂) * (y₂ - x₁) := by nlinarith
  exact le_of_mul_le_mul_right key hL

/-- The condition under which every chooser weighs a gain `P` times the rise of its valuation over `[wA − f, wA]` at
least as much as a loss `Q` times its rise over `[wD − c, wD]` (`gain_covers_iff`): no loss at stake, or the lower
interval starts no higher and `Q c ≤ P (f − (wA − wD)⁺)`. -/
def GainCovers (P Q f c wA wD : ℝ) : Prop :=
  Q * c = 0 ∨ (wA - f ≤ wD - c ∧ Q * c ≤ P * (f - max (wA - wD) 0))

/-- **Exact comparison of two losses by every chooser (clean).** With weights `P, Q ≥ 0` and drops `f, c ≥ 0`, every
increasing concave valuation `φ` has `Q (φ wD − φ (wD − c)) ≤ P (φ wA − φ (wA − f))` exactly when `GainCovers`.
The utilitarian and the cautious choosers `min (·, wA − f)`, `min (·, wD)` are the extreme cases. -/
theorem gain_covers_iff {P Q f c wA wD : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hf : 0 ≤ f) (hc : 0 ≤ c) :
    (∀ φ, Chooser φ → Q * (φ wD - φ (wD - c)) ≤ P * (φ wA - φ (wA - f))) ↔ GainCovers P Q f c wA wD := by
  constructor
  · intro H
    by_cases hQc : Q * c = 0
    · exact Or.inl hQc
    right
    have hQ0 : 0 < Q := lt_of_le_of_ne hQ (fun h => hQc (by rw [← h]; ring))
    have hc0 : 0 < c := lt_of_le_of_ne hc (fun h => hQc (by rw [← h]; ring))
    have hα : wA - f ≤ wD - c := by
      by_contra hlt
      replace hlt := not_le.1 hlt
      have h1 := H (fun x => min x (wA - f)) (chooser_min _)
      rw [min_eq_right (by linarith : wA - f ≤ wA), min_self, min_eq_left hlt.le] at h1
      have h2 : wD - c < min wD (wA - f) := lt_min (by linarith) hlt
      nlinarith
    refine ⟨hα, ?_⟩
    rcases le_or_gt wA wD with hw | hw
    · rw [max_eq_right (by linarith)]
      have h1 := H id chooser_id
      simp only [id] at h1
      nlinarith
    · rw [max_eq_left (by linarith)]
      have h1 := H (fun x => min x wD) (chooser_min wD)
      rw [min_self, min_eq_left (by linarith : wD - c ≤ wD), min_eq_right hw.le,
        min_eq_left (by linarith : wA - f ≤ wD)] at h1
      nlinarith
  · intro H φ hφ
    have mono := hφ.1
    have incA : 0 ≤ φ wA - φ (wA - f) := sub_nonneg.2 (mono (by linarith))
    have incD : 0 ≤ φ wD - φ (wD - c) := sub_nonneg.2 (mono (by linarith))
    by_cases hQc : Q * c = 0
    · rcases mul_eq_zero.1 hQc with h | h
      · rw [h, zero_mul]; exact mul_nonneg hP incA
      · rw [h, sub_zero, sub_self, mul_zero]; exact mul_nonneg hP incA
    rcases H with h0 | ⟨hα, hle⟩
    · exact absurd h0 hQc
    have hQ0 : 0 < Q := lt_of_le_of_ne hQ (fun h => hQc (by rw [← h]; ring))
    have hc0 : 0 < c := lt_of_le_of_ne hc (fun h => hQc (by rw [← h]; ring))
    rcases le_or_gt wA wD with hw | hw
    · rw [max_eq_right (by linarith)] at hle
      have hf0 : 0 < f := by
        rcases lt_or_eq_of_le hf with h | h
        · exact h
        · rw [← h] at hle; nlinarith
      have ch := chord_le hφ (x₁ := wA - f) (y₁ := wA) (x₂ := wD - c) (y₂ := wD) (by linarith) (by linarith) hα hw
      rw [show wA - (wA - f) = f by ring, show wD - (wD - c) = c by ring] at ch
      have k : Q * (φ wD - φ (wD - c)) * f ≤ P * (φ wA - φ (wA - f)) * f := by nlinarith
      exact le_of_mul_le_mul_right k hf0
    · rw [max_eq_left (by linarith)] at hle
      have he : 0 < f - (wA - wD) := by nlinarith
      have ch := chord_le hφ (x₁ := wA - f) (y₁ := wD) (x₂ := wD - c) (y₂ := wD) (by linarith) (by linarith) hα
        le_rfl
      rw [show wD - (wA - f) = f - (wA - wD) by ring, show wD - (wD - c) = c by ring] at ch
      have m1 : φ wD ≤ φ wA := mono hw.le
      have m2 : φ (wA - f) ≤ φ wD := mono (by linarith)
      have k1 := mul_le_mul_of_nonneg_left ch hQ
      have k2 := mul_le_mul_of_nonneg_right hle (sub_nonneg.2 m2)
      have k3 := mul_le_mul_of_nonneg_left (by linarith : φ wD - φ (wA - f) ≤ φ wA - φ (wA - f))
        (mul_nonneg hP he.le)
      have k : Q * (φ wD - φ (wD - c)) * (f - (wA - wD)) ≤ P * (φ wA - φ (wA - f)) * (f - (wA - wD)) := by
        nlinarith
      exact le_of_mul_le_mul_right k he


/-! ## 2. From a contract's values to the comparison -/

section Values

variable {W : World} {C : Contract W}

/-- Where two laws differ only for the beings `G s` in each state, the difference of their worth to every valuation,
over every long enough horizon (one horizon for all valuations), is the weighted difference over those beings. -/
theorem value_sub_local_unif {l l' : C.Law} (G : C.State → Finset W.Being)
    (hout : ∀ s b, b ∉ G s → C.welfare l s b = C.welfare l' s b) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ l - C.value T φ l' =
      ∑ s ∈ C.states, ∑ b ∈ G s, C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by
  have hev : ∀ᶠ T in atTop, ∀ s ∈ C.states, ∀ b ∈ G s, b ∈ W.upto T :=
    (Filter.eventually_all_finset _).2 fun s _ => (Filter.eventually_all_finset _).2 fun b _ =>
      (eventually_ge_atTop (W.gen b)).mono fun T hT => W.mem_upto.2 hT
  refine hev.mono fun T hT φ => ?_
  unfold Contract.value
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_subset (fun b hb => hT s hs b hb) (fun b _ hb => by
    rw [hout s b hb]; ring)]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Where two laws differ only for the beings `G s` in each state, the difference of their worth to a chooser, over
every long enough horizon, is the weighted difference over those beings. -/
theorem value_sub_local {l l' : C.Law} (G : C.State → Finset W.Being)
    (hout : ∀ s b, b ∉ G s → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' =
      ∑ s ∈ C.states, ∑ b ∈ G s, C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) :=
  (value_sub_local_unif G hout).mono fun _ hT => hT φ

/-- If the difference of worth is eventually (over one horizon for all valuations) a number `D φ` for each valuation,
every chooser weakly prefers `l` to `l'` exactly when `D φ ≥ 0` for all of them. -/
theorem prefers_iff_of_eq {l l' : C.Law} {D : (ℝ → ℝ) → ℝ}
    (hD : ∀ᶠ T in atTop, ∀ φ, C.value T φ l - C.value T φ l' = D φ) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ D φ := by
  constructor
  · intro h φ hφ
    obtain ⟨T, h1, h2⟩ := ((h.apply φ hφ).and hD).exists
    linarith [h2 φ]
  · intro h
    exact hD.mono fun T hT φ hφ => by linarith [h φ hφ, hT φ]

/-- ... and some chooser strictly prefers `l` exactly when `D φ > 0` for some chooser. -/
theorem strict_iff_of_eq {l l' : C.Law} {D : (ℝ → ℝ) → ℝ}
    (hD : ∀ φ, ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = D φ) :
    (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ↔ ∃ φ, Chooser φ ∧ 0 < D φ := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨T, h1, h2⟩ := (h.and (hD φ)).exists
    exact ⟨φ, hφ, by linarith⟩
  · rintro ⟨φ, hφ, h⟩
    exact ⟨φ, hφ, (hD φ).mono fun T hT => by linarith⟩

/-- **Superiority read off the comparison.** If the difference of worth of `l` over `l'` is eventually `P (gain) − Q
(loss)` as in `gain_covers_iff`, then `l` is superior to `l'` exactly when `GainCovers P Q f c wA wD` holds and the
reverse comparison `GainCovers Q P c f wD wA` fails. -/
theorem superior_iff_of_eq {l l' : C.Law} {P Q f c wA wD : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hD : ∀ᶠ T in atTop, ∀ φ, C.value T φ l - C.value T φ l' =
      P * (φ wA - φ (wA - f)) - Q * (φ wD - φ (wD - c))) :
    (C.Prefers l l' ↔ GainCovers P Q f c wA wD) ∧ (C.Prefers l' l ↔ GainCovers Q P c f wD wA) ∧
      (C.Superior l l' ↔ GainCovers P Q f c wA wD ∧ ¬ GainCovers Q P c f wD wA) ∧
      (C.Superior l' l ↔ GainCovers Q P c f wD wA ∧ ¬ GainCovers P Q f c wA wD) := by
  have hD' : ∀ᶠ T in atTop, ∀ φ, C.value T φ l' - C.value T φ l =
      Q * (φ wD - φ (wD - c)) - P * (φ wA - φ (wA - f)) := hD.mono fun T hT φ => by linarith [hT φ]
  have hDφ : ∀ φ, ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' =
      P * (φ wA - φ (wA - f)) - Q * (φ wD - φ (wD - c)) := fun φ => hD.mono fun T hT => hT φ
  have hDφ' : ∀ φ, ∀ᶠ T in atTop, C.value T φ l' - C.value T φ l =
      Q * (φ wD - φ (wD - c)) - P * (φ wA - φ (wA - f)) := fun φ => hD'.mono fun T hT => hT φ
  have e1 : C.Prefers l l' ↔ GainCovers P Q f c wA wD := by
    rw [prefers_iff_of_eq hD, ← gain_covers_iff hP hQ hf hc]
    exact forall_congr' fun φ => imp_congr_right fun _ => sub_nonneg
  have e2 : C.Prefers l' l ↔ GainCovers Q P c f wD wA := by
    rw [prefers_iff_of_eq hD', ← gain_covers_iff hQ hP hc hf]
    exact forall_congr' fun φ => imp_congr_right fun _ => sub_nonneg
  have s1 : (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ↔ ¬ C.Prefers l' l := by
    rw [strict_iff_of_eq hDφ, prefers_iff_of_eq hD']
    push Not
    exact exists_congr fun φ => and_congr_right fun _ => sub_pos.symm.trans (by constructor <;> intro h <;> linarith)
  have s2 : (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l < C.value T φ l') ↔ ¬ C.Prefers l l' := by
    rw [strict_iff_of_eq hDφ', prefers_iff_of_eq hD]
    push Not
    exact exists_congr fun φ => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  refine ⟨e1, e2, ?_, ?_⟩
  · unfold Contract.Superior; rw [s1, e1, e2]
  · unfold Contract.Superior; rw [s2, e1, e2]

end Values

/-! ## 3. A duty to retreat between two beings (Article R25(4)) -/

section Retreat

open Lex.ForceDefence

variable {W : World} {C : Contract W}

/-- In the state `s` the attack is fought under `lS` (the least sufficient force costs the attacker `f`) and avoided
under `lR` (the defender retreats in safety at the cost `c`); the attacker starts at `wA`, the defender at `wD`. -/
def FoughtAt (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f wA wD : ℝ) (s : C.State) : Prop :=
  C.welfare lS s (att s) = wA - f ∧ C.welfare lS s (vic s) = wD ∧ C.welfare lR s (att s) = wA ∧
    C.welfare lR s (vic s) = wD - c

/-- In the state `s` the threat of force deters the attack under `lS`; under `lR` the attack is made and the defender
retreats at the cost `c`. The attacker's gain is malice, not counted. -/
def LetAt (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c wA wD : ℝ) (s : C.State) : Prop :=
  C.welfare lS s (att s) = wA ∧ C.welfare lS s (vic s) = wD ∧ C.welfare lR s (att s) = wA ∧
    C.welfare lR s (vic s) = wD - c

/-- **Premise (a duty to retreat, with starting levels).** `ForceDefence.Retreat` with the attacker's and the
defender's starting welfare named: `wA` and `wD` in every state of an attack. In each state the pair is untouched,
or the attack is fought under `lS` and avoided under `lR`, or it is let through by `lR` only; no other being is
affected. -/
structure RetreatAt (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f wA wD : ℝ) : Prop where
  ne : ∀ s, att s ≠ vic s
  alike : ∀ s, C.chance (att s) = C.chance (vic s)
  others : ∀ s b, b ≠ att s → b ≠ vic s → C.welfare lS s b = C.welfare lR s b
  cases : ∀ s, (C.welfare lS s (att s) = C.welfare lR s (att s) ∧ C.welfare lS s (vic s) = C.welfare lR s (vic s))
    ∨ FoughtAt C lS lR att vic c f wA wD s ∨ LetAt C lS lR att vic c wA wD s

/-- **`ForceDefence.Retreat` with a common baseline is the premise at equal starting levels.** If in every state of an
attack (fought or let through) the attacker's welfare under the duty is `w`, the premise holds with `wA = wD = w`. -/
theorem retreatAt_of_retreat {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : Retreat C lS lR att vic c f)
    (hw : ∀ s, Fought C lS lR att vic c f s ∨ LetThrough C lS lR att vic c s → C.welfare lR s (att s) = w) :
    RetreatAt C lS lR att vic c f w w := by
  refine ⟨h.ne, h.alike, h.others, fun s => ?_⟩
  rcases h.cases s with hu | hF | hL
  · exact Or.inl hu
  · have e := hw s (Or.inl hF)
    obtain ⟨w', e1, e2, e3, e4⟩ := hF
    have : w' = w := e3.symm.trans e
    subst this
    exact Or.inr (Or.inl ⟨e1, e2, e3, e4⟩)
  · have e := hw s (Or.inr hL)
    obtain ⟨w', e1, e2, e3, e4⟩ := hL
    have : w' = w := e3.symm.trans e
    subst this
    exact Or.inr (Or.inr ⟨e1, e2, e3, e4⟩)

open Classical in
/-- The weight of the states in which an attack is fought: probability times the pair's chance behind the veil. -/
noncomputable def foughtMass (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f wA wD : ℝ) : ℝ :=
  ∑ s ∈ C.states with FoughtAt C lS lR att vic c f wA wD s, C.prob s * C.chance (att s)

open Classical in
/-- The weight of the states in which an attack is made under the duty to retreat (fought under `lS`, or let through):
the share of fought attacks is `foughtMass / attackMass`. -/
noncomputable def attackMass (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f wA wD : ℝ) : ℝ :=
  ∑ s ∈ C.states with (FoughtAt C lS lR att vic c f wA wD s ∨ LetAt C lS lR att vic c wA wD s),
    C.prob s * C.chance (att s)

theorem foughtMass_nonneg {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ} :
    0 ≤ foughtMass C lS lR att vic c f wA wD :=
  Finset.sum_nonneg fun s _ => (Contract.weight_pos s (att s)).le

theorem foughtMass_le {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ} :
    foughtMass C lS lR att vic c f wA wD ≤ attackMass C lS lR att vic c f wA wD := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => by
    simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, Or.inl hs.2⟩)
    fun s _ _ => (Contract.weight_pos s (att s)).le

/-- **The worth of the duty, exactly.** For every valuation `φ`, over every long enough horizon, the duty to retreat is
worth to `φ`, beyond standing, the fought weight times `φ`'s rise over the attacker's force cost, less the attack weight
times its rise over the defender's retreat cost. -/
theorem value_sub_eq_unif {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ lR - C.value T φ lS =
      foughtMass C lS lR att vic c f wA wD * (φ wA - φ (wA - f)) -
        attackMass C lS lR att vic c f wA wD * (φ wD - φ (wD - c)) := by
  classical
  have hout : ∀ s b, b ∉ ({att s, vic s} : Finset W.Being) → C.welfare lR s b = C.welfare lS s b := by
    intro s b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact (h.others s b hb.1 hb.2).symm
  refine (value_sub_local_unif (fun s => {att s, vic s}) hout).mono fun T hT φ => ?_
  rw [hT φ]
  have hs : ∀ s, ∑ b ∈ ({att s, vic s} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare lR s b) - φ (C.welfare lS s b)) =
      (if FoughtAt C lS lR att vic c f wA wD s then C.prob s * C.chance (att s) else 0) * (φ wA - φ (wA - f)) -
      (if FoughtAt C lS lR att vic c f wA wD s ∨ LetAt C lS lR att vic c wA wD s then
        C.prob s * C.chance (att s) else 0) * (φ wD - φ (wD - c)) := by
    intro s
    rw [Finset.sum_pair (h.ne s), ← h.alike s]
    by_cases hF : FoughtAt C lS lR att vic c f wA wD s
    · obtain ⟨e1, e2, e3, e4⟩ := hF
      rw [ite_eq_left ⟨e1, e2, e3, e4⟩, ite_eq_left (Or.inl ⟨e1, e2, e3, e4⟩), e1, e2, e3, e4]
      ring
    · by_cases hL : LetAt C lS lR att vic c wA wD s
      · obtain ⟨e1, e2, e3, e4⟩ := hL
        rw [ite_eq_right hF, ite_eq_left (Or.inr ⟨e1, e2, e3, e4⟩), e1, e2, e3, e4]
        ring
      · rcases h.cases s with ⟨e1, e2⟩ | h' | h'
        · rw [ite_eq_right hF, ite_eq_right (not_or.2 ⟨hF, hL⟩), e1, e2]
          ring
        · exact absurd h' hF
        · exact absurd h' hL
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_filter, ← Finset.sum_filter]
  rfl

/-- `value_sub_eq_unif` for one valuation. -/
theorem value_sub_eq {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lR - C.value T φ lS =
      foughtMass C lS lR att vic c f wA wD * (φ wA - φ (wA - f)) -
        attackMass C lS lR att vic c f wA wD * (φ wD - φ (wD - c)) :=
  (value_sub_eq_unif h).mono fun _ hT => hT φ

/-- **A duty to retreat, exactly, at any starting levels (every chooser; Article R25(4)).** Write `F` for the fought
weight, `M` for the attack weight (`F ≤ M`; the share of attacks fought is `F / M`). Every chooser weakly prefers the
duty exactly when `GainCovers F M f c wA wD`; every chooser weakly prefers standing exactly when
`GainCovers M F c f wD wA`; the duty is superior exactly when the first holds and the second fails, and standing is
superior exactly when the second holds and the first fails. Where neither holds, the choosers split: some chooser
strictly prefers each law. -/
theorem retreat_exact {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    (C.Prefers lR lS ↔ GainCovers (foughtMass C lS lR att vic c f wA wD) (attackMass C lS lR att vic c f wA wD)
        f c wA wD) ∧
      (C.Prefers lS lR ↔ GainCovers (attackMass C lS lR att vic c f wA wD) (foughtMass C lS lR att vic c f wA wD)
        c f wD wA) ∧
      (C.Superior lR lS ↔ GainCovers (foughtMass C lS lR att vic c f wA wD) (attackMass C lS lR att vic c f wA wD)
        f c wA wD ∧ ¬ GainCovers (attackMass C lS lR att vic c f wA wD) (foughtMass C lS lR att vic c f wA wD)
        c f wD wA) ∧
      (C.Superior lS lR ↔ GainCovers (attackMass C lS lR att vic c f wA wD) (foughtMass C lS lR att vic c f wA wD)
        c f wD wA ∧ ¬ GainCovers (foughtMass C lS lR att vic c f wA wD) (attackMass C lS lR att vic c f wA wD)
        f c wA wD) :=
  superior_iff_of_eq foughtMass_nonneg (foughtMass_nonneg.trans foughtMass_le) hf hc (value_sub_eq_unif h)

/-- **The duty to retreat at a common baseline: every chooser (Article R25(4)).** Where attacker and defender start
level (`wA = wD = w`), every chooser weakly prefers the duty exactly when `c · M ≤ f · F`: the retreat cost is at most
the force cost times the share of attacks that are fought. -/
theorem retreat_prefers_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    C.Prefers lR lS ↔ c * attackMass C lS lR att vic c f w w ≤ f * foughtMass C lS lR att vic c f w w := by
  rw [(retreat_exact h hc hf).1]
  have hF := (foughtMass_nonneg (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w))
  have hFM := (foughtMass_le (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w))
  set F := foughtMass C lS lR att vic c f w w
  set M := attackMass C lS lR att vic c f w w
  unfold GainCovers
  rw [sub_self, max_self, sub_zero]
  constructor
  · rintro (h0 | ⟨-, h1⟩)
    · rw [mul_comm, h0]; exact mul_nonneg hf hF
    · linarith
  · intro h1
    by_cases h0 : M * c = 0
    · exact Or.inl h0
    right
    have hM : 0 < M := lt_of_le_of_ne (hF.trans hFM) (fun e => h0 (by rw [← e]; ring))
    have hc0 : 0 < c := lt_of_le_of_ne hc (fun e => h0 (by rw [← e]; ring))
    have hcf : c ≤ f := by
      by_contra hlt
      have : f * F < c * M := by nlinarith
      linarith
    exact ⟨by linarith, by linarith⟩

/-- **Standing at a common baseline: every chooser (Article R25(4)).** Where attacker and defender start level, every
chooser weakly prefers standing exactly when the force costs no more than retreat (`f ≤ c`), or no attack is fought. -/
theorem stand_prefers_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    C.Prefers lS lR ↔ f ≤ c ∨ foughtMass C lS lR att vic c f w w = 0 := by
  rw [(retreat_exact h hc hf).2.1]
  have hF := (foughtMass_nonneg (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w))
  have hFM := (foughtMass_le (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w))
  set F := foughtMass C lS lR att vic c f w w
  set M := attackMass C lS lR att vic c f w w
  unfold GainCovers
  rw [sub_self, max_self, sub_zero]
  constructor
  · rintro (h0 | ⟨h1, -⟩)
    · rcases mul_eq_zero.1 h0 with e | e
      · exact Or.inr e
      · exact Or.inl (by rw [e]; exact hc)
    · exact Or.inl (by linarith)
  · rintro (h1 | h1)
    · by_cases h0 : F * f = 0
      · exact Or.inl h0
      exact Or.inr ⟨by linarith, by nlinarith⟩
    · exact Or.inl (by rw [h1, zero_mul])

/-- **The duty is superior at a common baseline (every chooser weakly, some strictly; Article R25(4)).** Exactly when
`c · M ≤ f · F`, `c < f` and some attack is fought. -/
theorem retreat_superior_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    C.Superior lR lS ↔ c * attackMass C lS lR att vic c f w w ≤ f * foughtMass C lS lR att vic c f w w ∧ c < f ∧
      0 < foughtMass C lS lR att vic c f w w := by
  have hF := (foughtMass_nonneg (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w))
  have e1 := retreat_prefers_iff h hc hf
  have e2 := stand_prefers_iff h hc hf
  rw [(retreat_exact h hc hf).1] at e1
  rw [(retreat_exact h hc hf).2.1] at e2
  rw [(retreat_exact h hc hf).2.2.1, e1, e2, not_or, not_le]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h0 => lt_of_le_of_ne hF (Ne.symm h0), ne_of_gt⟩

/-- **Standing is superior at a common baseline (Article R25(4)).** Exactly when `f ≤ c` or no attack is fought, and
`f · F < c · M` (the utilitarian strictly prefers standing). -/
theorem stand_superior_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    C.Superior lS lR ↔ (f ≤ c ∨ foughtMass C lS lR att vic c f w w = 0) ∧
      f * foughtMass C lS lR att vic c f w w < c * attackMass C lS lR att vic c f w w := by
  have e1 := retreat_prefers_iff h hc hf
  have e2 := stand_prefers_iff h hc hf
  rw [(retreat_exact h hc hf).1] at e1
  rw [(retreat_exact h hc hf).2.1] at e2
  rw [(retreat_exact h hc hf).2.2.2, e1, e2, not_le]

/-- **The split region, exactly (Article R25(4)).** At a common baseline the choosers split — some strictly prefer the
duty, some strictly prefer standing, and neither law is superior — exactly when `f · F < c · M`, `c < f` and some
attack is fought: retreat is cheaper than the force, but dearer than the force times the share of attacks fought. There
the utilitarian strictly prefers standing and the cautious chooser `min (·, w − c)` strictly prefers the duty. -/
theorem retreat_split_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    (¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR) ↔
      f * foughtMass C lS lR att vic c f w w < c * attackMass C lS lR att vic c f w w ∧ c < f ∧
        0 < foughtMass C lS lR att vic c f w w := by
  have hF := (foughtMass_nonneg (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w))
  rw [retreat_prefers_iff h hc hf, stand_prefers_iff h hc hf, not_or, not_le, not_le]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h0 => lt_of_le_of_ne hF (Ne.symm h0), ne_of_gt⟩

/-- **The witnesses of the split (Article R25(4)).** In the split region the utilitarian strictly prefers standing and
`min (·, w − c)` strictly prefers the duty, over every long enough horizon; neither law is superior. -/
theorem retreat_split {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c)
    (h1 : f * foughtMass C lS lR att vic c f w w < c * attackMass C lS lR att vic c f w w) (h2 : c < f)
    (h3 : 0 < foughtMass C lS lR att vic c f w w) :
    (∀ᶠ T in atTop, C.value T id lR < C.value T id lS) ∧
      (∀ᶠ T in atTop, C.value T (fun x => min x (w - c)) lS < C.value T (fun x => min x (w - c)) lR) ∧
      ¬ C.Superior lR lS ∧ ¬ C.Superior lS lR := by
  have hU : ∀ᶠ T in atTop, C.value T id lR < C.value T id lS := (value_sub_eq h id).mono fun T hT => by
    simp only [id] at hT
    nlinarith
  have hM : ∀ᶠ T in atTop, C.value T (fun x => min x (w - c)) lS < C.value T (fun x => min x (w - c)) lR :=
    (value_sub_eq h (fun x => min x (w - c))).mono fun T hT => by
      rw [min_eq_right (by linarith : w - c ≤ w), min_eq_left (by linarith : w - f ≤ w - c), min_self] at hT
      nlinarith
  exact ⟨hU, hM, Contract.not_superior_of_lt chooser_id hU,
    Contract.not_superior_of_lt (chooser_min _) hM⟩

/-- **Unequal starting levels: the defender no worse off (Article R25(4)).** If the defender starts at least as well
off as the attacker (`wA ≤ wD`), the common-baseline rule survives: every chooser weakly prefers the duty exactly when
`c · M ≤ f · F`. -/
theorem retreat_prefers_iff_of_le {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 ≤ f) (hw : wA ≤ wD) :
    C.Prefers lR lS ↔ c * attackMass C lS lR att vic c f wA wD ≤ f * foughtMass C lS lR att vic c f wA wD := by
  rw [(retreat_exact h hc hf).1]
  have hF := (foughtMass_nonneg (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := wA)
    (wD := wD))
  have hFM := (foughtMass_le (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := wA)
    (wD := wD))
  set F := foughtMass C lS lR att vic c f wA wD
  set M := attackMass C lS lR att vic c f wA wD
  unfold GainCovers
  rw [max_eq_right (by linarith), sub_zero]
  constructor
  · rintro (h0 | ⟨-, h1⟩)
    · rw [mul_comm, h0]; exact mul_nonneg hf hF
    · linarith
  · intro h1
    by_cases h0 : M * c = 0
    · exact Or.inl h0
    right
    have hM : 0 < M := lt_of_le_of_ne (hF.trans hFM) (fun e => h0 (by rw [← e]; ring))
    have hcf : c ≤ f := by
      by_contra hlt
      have : f * F < c * M := by nlinarith
      linarith
    exact ⟨by linarith, by linarith⟩

/-- **Unequal starting levels: the attacker better off (Article R25(4)).** If the attacker starts higher by
`Δ = wA − wD > 0`, every chooser weakly prefers the duty exactly when retreat costs nothing at stake (`c · M = 0`) or
`c · M ≤ (f − Δ) · F`: the attacker's head start is taken off the force cost. -/
theorem retreat_prefers_iff_of_lt {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 ≤ f) (hw : wD < wA) :
    C.Prefers lR lS ↔ c * attackMass C lS lR att vic c f wA wD = 0 ∨
      c * attackMass C lS lR att vic c f wA wD ≤ (f - (wA - wD)) * foughtMass C lS lR att vic c f wA wD := by
  rw [(retreat_exact h hc hf).1]
  have hF := (foughtMass_nonneg (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := wA)
    (wD := wD))
  have hFM := (foughtMass_le (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := wA)
    (wD := wD))
  set F := foughtMass C lS lR att vic c f wA wD
  set M := attackMass C lS lR att vic c f wA wD
  unfold GainCovers
  rw [max_eq_left (by linarith)]
  constructor
  · rintro (h0 | ⟨-, h1⟩)
    · exact Or.inl (by rw [mul_comm]; exact h0)
    · exact Or.inr (by linarith)
  · rintro (h0 | h1)
    · exact Or.inl (by rw [mul_comm]; exact h0)
    by_cases h0 : M * c = 0
    · exact Or.inl h0
    right
    have hM : 0 < M := lt_of_le_of_ne (hF.trans hFM) (fun e => h0 (by rw [← e]; ring))
    have hc0 : 0 < c := lt_of_le_of_ne hc (fun e => h0 (by rw [← e]; ring))
    have hcf : c ≤ f - (wA - wD) := by
      by_contra hlt
      have hlt' := not_le.1 hlt
      rcases lt_or_ge (f - (wA - wD)) 0 with hn | hn
      · nlinarith
      · nlinarith
    exact ⟨by linarith, by linarith⟩

end Retreat

/-! ## 4. Polities: the costs carried to their members (Article I17(5)) -/

section Polities

variable {W : World} {C : Contract W}

/-- In the state `s` the attack of one polity on another is fought under `lS`: each of the attacking polity's members
`A s` bears the share `a` of the force's cost (from `wA` to `wA − a`); under `lR` the attacked polity retreats, and
each of its members `D s` bears the share `d` of the cost (from `wD` to `wD − d`). -/
def GroupFought (C : Contract W) (lS lR : C.Law) (A D : C.State → Finset W.Being) (a d wA wD : ℝ) (s : C.State) :
    Prop :=
  (∀ b ∈ A s, C.welfare lS s b = wA - a ∧ C.welfare lR s b = wA) ∧
    ∀ b ∈ D s, C.welfare lS s b = wD ∧ C.welfare lR s b = wD - d

/-- In the state `s` the threat of force deters the attack under `lS`; under `lR` it is made and the attacked
polity's members each bear `d` of the cost of retreat. -/
def GroupLet (C : Contract W) (lS lR : C.Law) (A D : C.State → Finset W.Being) (d wA wD : ℝ) (s : C.State) : Prop :=
  (∀ b ∈ A s, C.welfare lS s b = wA ∧ C.welfare lR s b = wA) ∧
    ∀ b ∈ D s, C.welfare lS s b = wD ∧ C.welfare lR s b = wD - d

/-- **Premise (a polity's duty to retreat, carried to its members).** In each state the members of the attacking
polity, `A s` (`n` of them), and of the attacked polity, `D s` (`m` of them), are distinct beings of equal standing
behind the veil (chance `κ s`); the cost of the force falls equally on the attacking members, the cost of retreat
equally on the attacked members, each from a common starting level of its side; no other being is affected. A
polity's government has no place behind the veil: only its members count. -/
structure RetreatGroup (C : Contract W) (lS lR : C.Law) (A D : C.State → Finset W.Being) (n m : ℕ)
    (κ : C.State → ℝ) (a d wA wD : ℝ) : Prop where
  disj : ∀ s, Disjoint (A s) (D s)
  cardA : ∀ s, (A s).card = n
  cardD : ∀ s, (D s).card = m
  chanceA : ∀ s, ∀ b ∈ A s, C.chance b = κ s
  chanceD : ∀ s, ∀ b ∈ D s, C.chance b = κ s
  κ_pos : ∀ s, 0 < κ s
  others : ∀ s b, b ∉ A s → b ∉ D s → C.welfare lS s b = C.welfare lR s b
  cases : ∀ s, ((∀ b ∈ A s, C.welfare lS s b = C.welfare lR s b) ∧ ∀ b ∈ D s, C.welfare lS s b = C.welfare lR s b) ∨
    GroupFought C lS lR A D a d wA wD s ∨
    GroupLet C lS lR A D d wA wD s

open Classical in
/-- The weight of the states in which a polity's attack is fought. -/
noncomputable def groupFoughtMass (C : Contract W) (lS lR : C.Law) (A D : C.State → Finset W.Being)
    (κ : C.State → ℝ) (a d wA wD : ℝ) : ℝ :=
  ∑ s ∈ C.states with GroupFought C lS lR A D a d wA wD s, C.prob s * κ s

open Classical in
/-- The weight of the states in which a polity's attack is made under the duty to retreat. -/
noncomputable def groupAttackMass (C : Contract W) (lS lR : C.Law) (A D : C.State → Finset W.Being)
    (κ : C.State → ℝ) (a d wA wD : ℝ) : ℝ :=
  ∑ s ∈ C.states with (GroupFought C lS lR A D a d wA wD s ∨ GroupLet C lS lR A D d wA wD s), C.prob s * κ s

/-- A sum over a polity's members, each contributing the same. -/
theorem sum_members {G : Finset W.Being} {k : ℕ} (hk : G.card = k) {g : W.Being → ℝ} {x : ℝ}
    (hg : ∀ b ∈ G, g b = x) : ∑ b ∈ G, g b = k * x := by
  rw [Finset.sum_congr rfl hg, Finset.sum_const, hk, nsmul_eq_mul]

/-- **The worth of a polity's duty to retreat, exactly, for its members.** For every valuation `φ`, over every long
enough horizon, the duty is worth to `φ`, beyond standing, `n` times the fought weight times `φ`'s rise over a member's
share `a` of the force, less `m` times the attack weight times its rise over a member's share `d` of the retreat. -/
theorem group_value_sub_eq_unif {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d wA wD : ℝ} (h : RetreatGroup C lS lR A D n m κ a d wA wD) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ lR - C.value T φ lS =
      (n * groupFoughtMass C lS lR A D κ a d wA wD) * (φ wA - φ (wA - a)) -
        (m * groupAttackMass C lS lR A D κ a d wA wD) * (φ wD - φ (wD - d)) := by
  classical
  have hout : ∀ s b, b ∉ A s ∪ D s → C.welfare lR s b = C.welfare lS s b := by
    intro s b hb
    rw [Finset.mem_union, not_or] at hb
    exact (h.others s b hb.1 hb.2).symm
  refine (value_sub_local_unif (fun s => A s ∪ D s) hout).mono fun T hT φ => ?_
  rw [hT φ]
  have hs : ∀ s, ∑ b ∈ A s ∪ D s, C.prob s * C.chance b * (φ (C.welfare lR s b) - φ (C.welfare lS s b)) =
      n * ((if GroupFought C lS lR A D a d wA wD s then C.prob s * κ s else 0) * (φ wA - φ (wA - a))) -
      m * ((if GroupFought C lS lR A D a d wA wD s ∨ GroupLet C lS lR A D d wA wD s then C.prob s * κ s else 0) *
        (φ wD - φ (wD - d))) := by
    intro s
    by_cases hF : GroupFought C lS lR A D a d wA wD s
    · rw [ite_eq_left hF, ite_eq_left (Or.inl hF), Finset.sum_union (h.disj s),
        sum_members (h.cardA s) (fun b hb => by rw [h.chanceA s b hb, (hF.1 b hb).1, (hF.1 b hb).2]),
        sum_members (h.cardD s) (fun b hb => by rw [h.chanceD s b hb, (hF.2 b hb).1, (hF.2 b hb).2])]
      ring
    · by_cases hL : GroupLet C lS lR A D d wA wD s
      · rw [ite_eq_right hF, ite_eq_left (Or.inr hL), Finset.sum_union (h.disj s),
          sum_members (h.cardA s) (fun b hb => by rw [h.chanceA s b hb, (hL.1 b hb).1, (hL.1 b hb).2]),
          sum_members (h.cardD s) (fun b hb => by rw [h.chanceD s b hb, (hL.2 b hb).1, (hL.2 b hb).2])]
        ring
      · rcases h.cases s with hu | h' | h'
        · rw [ite_eq_right hF, ite_eq_right (not_or.2 ⟨hF, hL⟩),
            Finset.sum_eq_zero fun b hb => by
              rcases Finset.mem_union.1 hb with hb | hb
              · rw [hu.1 b hb]; ring
              · rw [hu.2 b hb]; ring]
          ring
        · exact absurd h' hF
        · exact absurd h' hL
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.sum_filter]
  unfold groupFoughtMass groupAttackMass
  ring

/-- `group_value_sub_eq_unif` for one valuation. -/
theorem group_value_sub_eq {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d wA wD : ℝ} (h : RetreatGroup C lS lR A D n m κ a d wA wD) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lR - C.value T φ lS =
      (n * groupFoughtMass C lS lR A D κ a d wA wD) * (φ wA - φ (wA - a)) -
        (m * groupAttackMass C lS lR A D κ a d wA wD) * (φ wD - φ (wD - d)) :=
  (group_value_sub_eq_unif h).mono fun _ hT => hT φ

theorem groupFoughtMass_nonneg {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d wA wD : ℝ} (h : RetreatGroup C lS lR A D n m κ a d wA wD) : 0 ≤ groupFoughtMass C lS lR A D κ a d wA wD :=
  Finset.sum_nonneg fun s _ => (mul_pos (C.prob_pos s) (h.κ_pos s)).le

theorem groupFoughtMass_le {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d wA wD : ℝ} (h : RetreatGroup C lS lR A D n m κ a d wA wD) :
    groupFoughtMass C lS lR A D κ a d wA wD ≤ groupAttackMass C lS lR A D κ a d wA wD := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => by
    simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, Or.inl hs.2⟩)
    fun s _ _ => (mul_pos (C.prob_pos s) (h.κ_pos s)).le

/-- **A polity's duty to retreat, exactly, for its members (every chooser; Article I17(5)).** With `F`, `M` the fought
and attack weights, every chooser weakly prefers the duty exactly when `GainCovers (n F) (m M) a d wA wD`, and
standing exactly when `GainCovers (m M) (n F) d a wD wA`; superiority as in `superior_iff_of_eq`. The polity-level
rule is thus the individual rule (`retreat_exact`) applied to the members, with each member's share of the costs. -/
theorem group_retreat_exact {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d wA wD : ℝ} (h : RetreatGroup C lS lR A D n m κ a d wA wD) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (C.Prefers lR lS ↔ GainCovers (n * groupFoughtMass C lS lR A D κ a d wA wD)
        (m * groupAttackMass C lS lR A D κ a d wA wD) a d wA wD) ∧
      (C.Prefers lS lR ↔ GainCovers (m * groupAttackMass C lS lR A D κ a d wA wD)
        (n * groupFoughtMass C lS lR A D κ a d wA wD) d a wD wA) ∧
      (C.Superior lR lS ↔ GainCovers (n * groupFoughtMass C lS lR A D κ a d wA wD)
        (m * groupAttackMass C lS lR A D κ a d wA wD) a d wA wD ∧
        ¬ GainCovers (m * groupAttackMass C lS lR A D κ a d wA wD)
        (n * groupFoughtMass C lS lR A D κ a d wA wD) d a wD wA) ∧
      (C.Superior lS lR ↔ GainCovers (m * groupAttackMass C lS lR A D κ a d wA wD)
        (n * groupFoughtMass C lS lR A D κ a d wA wD) d a wD wA ∧
        ¬ GainCovers (n * groupFoughtMass C lS lR A D κ a d wA wD)
        (m * groupAttackMass C lS lR A D κ a d wA wD) a d wA wD) :=
  superior_iff_of_eq (mul_nonneg (Nat.cast_nonneg n) (groupFoughtMass_nonneg h))
    (mul_nonneg (Nat.cast_nonneg m) ((groupFoughtMass_nonneg h).trans (groupFoughtMass_le h))) ha hd
    (group_value_sub_eq_unif h)

/-- **Polities at a common baseline (every chooser; Article I17(5)).** Where every member starts at `w`, every chooser
weakly prefers the duty exactly when `m d M ≤ n a F` (the polities' total costs, `c = m d` and `f = n a`, satisfy the
individual condition `c M ≤ f F`) and, unless nothing is at stake, a member of the attacked polity loses by retreat no
more than a member of the attacking polity loses by the force (`d ≤ a`). -/
theorem group_retreat_prefers_iff {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d w : ℝ} (h : RetreatGroup C lS lR A D n m κ a d w w) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    C.Prefers lR lS ↔ (m * d) * groupAttackMass C lS lR A D κ a d w w ≤ (n * a) * groupFoughtMass C lS lR A D κ a d w w ∧
      ((m * d) * groupAttackMass C lS lR A D κ a d w w = 0 ∨ d ≤ a) := by
  rw [(group_retreat_exact h ha hd).1]
  have hF := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (groupFoughtMass_nonneg h)
  set F := groupFoughtMass C lS lR A D κ a d w w
  set M := groupAttackMass C lS lR A D κ a d w w
  unfold GainCovers
  rw [sub_self, max_self, sub_zero]
  constructor
  · rintro (h0 | ⟨h1, h2⟩)
    · have e : (m * d) * M = 0 := by rw [← h0]; ring
      exact ⟨by rw [e]; nlinarith, Or.inl e⟩
    · exact ⟨by nlinarith, Or.inr (by linarith)⟩
  · rintro ⟨h1, h0 | h2⟩
    · exact Or.inl (by rw [← h0]; ring)
    · by_cases h0 : (m * M) * d = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by linarith, by nlinarith⟩

/-- **Equal polities: the state rule is the human rule (Article I17(5)).** Where the two polities have the same number
`n ≥ 1` of members, all starting at `w`, every chooser weakly prefers the duty exactly when `c M ≤ f F` for the
polities' total costs `c = n d`, `f = n a`: the individual condition of `retreat_prefers_iff`, read with the totals. -/
theorem group_retreat_prefers_iff_equal {lS lR : C.Law} {A D : C.State → Finset W.Being} {n : ℕ} {κ : C.State → ℝ}
    {a d w : ℝ} (h : RetreatGroup C lS lR A D n n κ a d w w) (hn : 1 ≤ n) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    C.Prefers lR lS ↔ (n * d) * groupAttackMass C lS lR A D κ a d w w ≤ (n * a) * groupFoughtMass C lS lR A D κ a d w w := by
  rw [group_retreat_prefers_iff h ha hd]
  have hF := groupFoughtMass_nonneg h
  have hFM := groupFoughtMass_le h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set F := groupFoughtMass C lS lR A D κ a d w w
  set M := groupAttackMass C lS lR A D κ a d w w
  refine ⟨fun h1 => h1.1, fun h1 => ⟨h1, ?_⟩⟩
  by_cases h0 : (n * d) * M = 0
  · exact Or.inl h0
  right
  have hM : 0 < M := lt_of_le_of_ne (hF.trans hFM) (fun e => h0 (by rw [← e]; ring))
  by_contra hlt
  replace hlt := not_le.1 hlt
  have : (n * a) * F < (n * d) * M := by
    have k1 : (n * a) * F ≤ (n * a) * M := mul_le_mul_of_nonneg_left hFM (by positivity)
    have k2 : (n * a) * M < (n * d) * M := mul_lt_mul_of_pos_right (by nlinarith) hM
    linarith
  linarith

/-- **Standing for polities at a common baseline (every chooser; Article I17(5)).** Every chooser weakly prefers
standing exactly when `n a F ≤ m d M` and, unless no force cost is at stake, a member's share of the force is no more
than a member's share of the retreat (`a ≤ d`). -/
theorem group_stand_prefers_iff {lS lR : C.Law} {A D : C.State → Finset W.Being} {n m : ℕ} {κ : C.State → ℝ}
    {a d w : ℝ} (h : RetreatGroup C lS lR A D n m κ a d w w) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    C.Prefers lS lR ↔ (n * a) * groupFoughtMass C lS lR A D κ a d w w ≤ (m * d) * groupAttackMass C lS lR A D κ a d w w ∧
      ((n * a) * groupFoughtMass C lS lR A D κ a d w w = 0 ∨ a ≤ d) := by
  rw [(group_retreat_exact h ha hd).2.1]
  have hM := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ((groupFoughtMass_nonneg h).trans (groupFoughtMass_le h))
  set F := groupFoughtMass C lS lR A D κ a d w w
  set M := groupAttackMass C lS lR A D κ a d w w
  unfold GainCovers
  rw [sub_self, max_self, sub_zero]
  constructor
  · rintro (h0 | ⟨h1, h2⟩)
    · have e : (n * a) * F = 0 := by rw [← h0]; ring
      exact ⟨by rw [e]; nlinarith, Or.inl e⟩
    · exact ⟨by nlinarith, Or.inr (by linarith)⟩
  · rintro ⟨h1, h0 | h2⟩
    · exact Or.inl (by rw [← h0]; ring)
    · by_cases h0 : (n * F) * a = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by linarith, by nlinarith⟩

/-- **The individual premise is the case of one member a side.** -/
theorem RetreatAt.toGroup {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) :
    RetreatGroup C lS lR (fun s => {att s}) (fun s => {vic s}) 1 1 (fun s => C.chance (att s)) f c wA wD := by
  refine ⟨fun s => Finset.disjoint_singleton.2 (h.ne s), fun s => Finset.card_singleton _,
    fun s => Finset.card_singleton _, fun s b hb => by rw [Finset.mem_singleton.1 hb],
    fun s b hb => by rw [Finset.mem_singleton.1 hb, h.alike s], fun s => C.chance_pos _,
    fun s b h1 h2 => h.others s b (fun e => h1 (Finset.mem_singleton.2 e)) (fun e => h2 (Finset.mem_singleton.2 e)),
    fun s => ?_⟩
  rcases h.cases s with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · left
    exact ⟨fun b hb => by rw [Finset.mem_singleton.1 hb]; exact e1, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact e2⟩
  · right; left
    exact ⟨fun b hb => by rw [Finset.mem_singleton.1 hb]; exact ⟨e1, e3⟩,
      fun b hb => by rw [Finset.mem_singleton.1 hb]; exact ⟨e2, e4⟩⟩
  · right; right
    exact ⟨fun b hb => by rw [Finset.mem_singleton.1 hb]; exact ⟨e1, e3⟩,
      fun b hb => by rw [Finset.mem_singleton.1 hb]; exact ⟨e2, e4⟩⟩

end Polities

/-! ## Models -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Model RD (the proportions of `ForceDefence.Models.retreat_split_model`, force dearer): person `j` (bad) attacks
person `j + 1`; everyone starts at 0. In the states `(j, 0)` the attack is fought under standing (`false`), the force
costing the attacker 4; in `(j, 1)` and `(j, 2)` standing deters it. Under the duty to retreat (`true`) every attack is
made and the defender retreats at a cost of 1. A third of the attacks are fought. -/
noncomputable def wRD (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 + 1 then -1 else 0) else (if s.2 = 0 ∧ b = s.1 then -4 else 0)

/-- **Retreat cheaper than the force times the share fought: the duty is derived though attacks are let through
(model RD; every chooser, G3).** A third of the attacks are fought (`F = 3`, `M = 9`), `c = 1`, `f = 4`, and
`c M = 9 ≤ f F = 12`: the duty is superior and justified, standing is not justified. -/
theorem retreat_dominance_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ RetreatAt C lS lR att vic 1 4 0 0 ∧ foughtMass C lS lR att vic 1 4 0 0 = 3 ∧
        attackMass C lS lR att vic 1 4 0 0 = 9 ∧ C.Superior lR lS ∧ C.Justified lR ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) (Fin 3) Bool Unit wRD (fun _ _ _ => ()) (fun _ _ => True)
  have hw : ∀ l s b, C.welfare l s b = wRD l s b := fun _ _ _ => rfl
  have hR : RetreatAt C false true (fun s => s.1) (fun s => s.1 + 1) 1 4 0 0 := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s b h1 h2 => ?_, fun s => Or.inr ?_⟩
    · show wRD false s b = wRD true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> fin_cases z <;> simp_all [wRD]
    · simp only [FoughtAt, LetAt, hw]
      rcases s with ⟨j, z⟩
      fin_cases z
      · left; fin_cases j <;> norm_num [wRD]
      · right; fin_cases j <;> norm_num [wRD]
      · right; fin_cases j <;> norm_num [wRD]
  have hF : ∀ s, FoughtAt C false true (fun s => s.1) (fun s => s.1 + 1) 1 4 0 0 s ↔ s.2 = 0 := by
    rintro ⟨j, z⟩
    simp only [FoughtAt, hw]
    fin_cases z <;> fin_cases j <;> norm_num [wRD]
  have hA : ∀ s, FoughtAt C false true (fun s => s.1) (fun s => s.1 + 1) 1 4 0 0 s ∨
      LetAt C false true (fun s => s.1) (fun s => s.1 + 1) 1 0 0 s := by
    intro s
    rcases hR.cases s with ⟨-, e1⟩ | h | h
    · exfalso
      rw [hw, hw] at e1
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases z <;> norm_num [wRD] at e1 <;> exact e1 rfl
    · exact Or.inl h
    · exact Or.inr h
  have hp : ∀ s, C.prob s = 1 := fun _ => rfl
  have hc : ∀ b, C.chance b = 1 := fun _ => rfl
  have hst : C.states = univ := rfl
  have e1 : foughtMass C false true (fun s => s.1) (fun s => s.1 + 1) 1 4 0 0 = 3 := by
    simp only [foughtMass, Finset.sum_filter, hF, hp, hc, hst]
    change ∑ s ∈ (univ : Finset (Fin 3 × Fin 3)), _ = (3 : ℝ)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Fin.sum_univ_three]
    norm_num
  have e2 : attackMass C false true (fun s => s.1) (fun s => s.1 + 1) 1 4 0 0 = 9 := by
    simp only [attackMass, Finset.sum_filter, hA, hp, hc, hst, ite_true]
    change ∑ s ∈ (univ : Finset (Fin 3 × Fin 3)), _ = (9 : ℝ)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Fin.sum_univ_three]
    norm_num
  have hs : C.Superior true false :=
    (retreat_superior_iff hR (by norm_num) (by norm_num)).2 ⟨by rw [e1, e2]; norm_num, by norm_num, by rw [e1]; norm_num⟩
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hR, e1, e2, hs,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hs), fun hj => hj.2 true (Set.mem_univ _) hs⟩

/-- Model RU (unequal starting levels): person `j` (bad) attacks person `j + 1` in state `j`; the attacker starts at
100, the defender at 0, the third person at 0 and is unaffected. Standing (`false`), the force costs the attacker 2;
under the duty (`true`) the defender retreats at a cost of 1. Every attack is fought; none is let through. -/
noncomputable def wRU (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = s.1 then (if l then 100 else 98) else (if l ∧ b = s.1 + 1 then -1 else 0)

/-- **Unequal starting levels: the choosers split though retreat is cheaper and lets nothing through (model RU;
G3).** With the attacker at 100 and the defender at 0, `f = 2`, `c = 1`, neither law is weakly preferred by every
chooser (the utilitarian prefers the duty, `min (·, 0)` prefers standing), and both are justified. The
common-baseline theorem `ForceDefence.retreat_superior` does not reach this case; `retreat_prefers_iff_of_lt` gives
its exact condition, which fails here. -/
theorem retreat_unequal_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ RetreatAt C lS lR att vic 1 2 100 0 ∧ ¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR ∧
        C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRU (fun _ _ _ => ()) (fun _ _ => True)
  have hw : ∀ l s b, C.welfare l s b = wRU l s b := fun _ _ _ => rfl
  have hall : ∀ s, FoughtAt C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 100 0 s := by
    rintro ⟨j, z⟩
    simp only [FoughtAt, hw]
    fin_cases j <;> norm_num [wRU]
  have hR : RetreatAt C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 100 0 := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s b h1 h2 => ?_, fun s => Or.inr (Or.inl (hall s))⟩
    show wRU false s b = wRU true s b
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> simp_all [wRU]
  have hp : ∀ s, C.prob s = 1 := fun _ => rfl
  have hc : ∀ b, C.chance b = 1 := fun _ => rfl
  have hst : C.states = univ := rfl
  have e1 : foughtMass C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 100 0 = 3 := by
    simp only [foughtMass, Finset.sum_filter, hall, hp, hc, hst, ite_true]
    change ∑ s ∈ (univ : Finset (Fin 3 × Unit)), _ = (3 : ℝ)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Fin.sum_univ_three]
    norm_num
  have e2 : attackMass C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 100 0 = 3 := by
    simp only [attackMass, Finset.sum_filter, hall, true_or, hp, hc, hst, ite_true]
    change ∑ s ∈ (univ : Finset (Fin 3 × Unit)), _ = (3 : ℝ)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Fin.sum_univ_three]
    norm_num
  have hx := retreat_exact hR (by norm_num) (by norm_num)
  have n1 : ¬ C.Prefers true false := by
    rw [hx.1, e1, e2]; unfold GainCovers; norm_num
  have n2 : ¬ C.Prefers false true := by
    rw [hx.2.1, e1, e2]; unfold GainCovers; norm_num
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hR, n1, n2,
    (mk3_justified_iff _ _ _ false).2 fun h => n1 h.1, (mk3_justified_iff _ _ _ true).2 fun h => n2 h.1⟩

end Models


end Lex.RetreatRegion
