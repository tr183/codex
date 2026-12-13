/-
Lex.EqualRights: P1 (equal rights) derived from the contract under the veil.

Target: P1 (`Contract.EqualRights`), "beings capable of a right all hold it or none does".

DERIVED (`equalRights`). Every justified law gives equal rights under `Premise C`, which asks of each right that it be
(a) or (b):
(a) Non-rival and worth having (`NonRival`): under every feasible law, a capable being without the right can be
    given it by a feasible law that costs no other being anything, in any state, and leaves the grantee no worse off
    in any state and better off in some. Then every justified law gives the right to every capable being
    (`holds_of_nonRival`). Only Pareto is used, so this holds for every chooser and whatever the beings' standing
    (animals and single AI copies included).
(b) Rival, with every two capable beings interchangeable and the right decisive between them. Interchangeable
    (`Interchangeable`): equal chance behind the veil; every feasible law has a feasible mirror image across the two
    (each fares as the other did, the states relabeled with their chances kept, `Mirrors`); and sharing a law and its
    mirror image out evenly (rotation, `Shares`) is feasible. Decisive (`Decisive`): if exactly one of them holds the
    right, their expected welfare differs. Then every chooser weakly prefers sharing (Jensen, `prefers_shares`) and a
    concave chooser strictly (`superior_shares`), so a justified law treats the two alike (`fare_alike`, `same_odds`)
    and P1 follows (`holds_iff_of_rival`). This needs the concave choosers: the utilitarian alone is indifferent to
    sharing (`value_shares_id`); the maximin-type choosers `min (·, k)` suffice.
Standing: two persons have the same chance exactly when their lineages have equally many copies
(`chance_eq_iff_copies_eq`); an animal's chance is below an individual's (`chance_animal_lt`); a lineage whose copies
fare alike weighs as one being of its standing (`lineage_weight`). So (b) relates beings of equal standing per being;
(a) relates all.

(c) PREMISE G2 (`mass_bad`, `bad_given_eq`): behind the veil every ex ante trait (kind, substrate, place, generation,
lineage, or any combination) carries no information about badness: the chance of being bad given any trait some
actor has is the same. A chance-keeping relabeling of states that exchanges two beings' badness exists only if they
have the same chance of being bad (`badChance_eq_of_exchange`); G2 gives every two actors that, but says nothing of who
turns bad together (copies of one lineage may). The veil values a law and its mirror image alike (`value_mirror`), so
it accepts both or neither (`Justified.of_mirror`, `superior_mirror_iff`, `not_superior_mirror`): no reason, a
security reason included, can make it restrict one kind rather than another in its place. If a justified law gives a
decisive right to one of two beings only, they are not interchangeable (`not_interchangeable_of_unequal`): they differ
in standing per being, in something outcomes depend on (such as power), or sharing is infeasible. In
`Worlds.Power` (G2 holds) the only justified law withholds a right from a powerful individual and gives it to a merged
being of little power: a rule on power (`rule_on_power`), not on kind. Conduct enters only through outcomes, which
depend on the state, since provisions are fixed ex ante.

CONSISTENT: `Worlds.NonRivalW.consistent` (a), `Worlds.Rotation.consistent` (b): every axiom holds, the premise holds,
and a justified law exists; in both worlds the premise bites (`NonRivalW.justified_iff`, `Rotation.not_justified_u`).

EACH PREMISE NEEDED (every axiom holds and a justified law violates P1):
- the grantee's gain in (a), and decisiveness in (b): `Worlds.Worthless.independent`;
- costlessness in (a), and sharing in (b): `Worlds.Indivisible.independent`;
- equal chance in (b) (an individual against one of two AI copies): `Worlds.Copy.independent`;
- decisiveness, with rights that matter but compensate each other: `Worlds.Compensated.independent`;
- the mirror image in (b) (two beings of unequal power): `Worlds.Power.power_not_kind`.

NOT DERIVABLE, and the suggested priority rule.
1. P1 for an indivisible rival good. A fair lottery cannot be a provision (provisions are fixed ex ante); it is an
   equal right to a fair draw (`holds`), with the winner an outcome of the state. Every chooser values the draw
   exactly as a fixed assignment (`Worlds.Indivisible.value_lot`), so both are justified. Rule: P1 ranks BELOW the
   veil, as a tie-break: among justified laws choose one that gives equal rights (the fair draw, or rotation); here
   `JustifiedWithin` P1 picks the draw (`Worlds.Indivisible.justifiedWithin_lot`). Not above the veil: there it can
   pick a law the veil rejects (`Worlds.Power.p1_above_veil`) or force waste (Lex.Existence, `σP1`).
2. P1 between beings of unequal standing per being or unequal power, for rival rights. The veil may then prefer the
   individual to one of two AI copies (`Worlds.Copy`), or withhold a right from the powerful (`Worlds.Power`, where
   no justified law satisfies P1 as written). Proposed refinement of the core's P1: P1 among the alike
   (`EqualRightsAmong`, alike = the same standing per being and the same power), derived under `PremiseAmong`
   (`equalRightsAmong`); with every pair alike it is the core's P1 (`equalRightsAmong_top`).

`EqualRightsAmong`, `copies`, `copies_pos` and `copies_mul_chance` are in the core
(`Contract.EqualRightsAmong`, with `Contract.Alike` as the relation in `PrinciplesV2`), and the local
`superior_asymm` was replaced by the core's `Contract.superior_asymm`. The local
`not_superior_of_lt` was replaced by the core's `Contract.not_superior_of_lt` (the same statement).
-/
import Lex.Axioms

open Finset

namespace Lex.EqualRights

open Contract

variable {W : World} (C : Contract W)

/-! ## Tools: when a law is not superior -/

section Tools

variable {C}

/-- If every chooser values `l` at least as highly as `l'` over every horizon, `l'` is not superior to `l`. -/
theorem not_superior_of_value_le {l l' : C.Law}
    (h : ∀ φ, Chooser φ → ∀ T, C.value T φ l' ≤ C.value T φ l) : ¬ C.Superior l' l := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (h φ hφ T) (not_le.2 hT)

/- `not_superior_of_lt` (some chooser strictly prefers `l` over every long enough horizon, so `l'` is not superior to
`l`) moved to the core (`Contract.not_superior_of_lt`). -/

/-- A concave chooser values the midpoint of two welfare levels at least at the average of their values. -/
theorem chooser_mid {φ : ℝ → ℝ} (hφ : Chooser φ) (x y : ℝ) : (φ x + φ y) / 2 ≤ φ ((x + y) / 2) := by
  have h := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  calc (φ x + φ y) / 2 = 1 / 2 * φ x + 1 / 2 * φ y := by ring
    _ ≤ φ (1 / 2 * x + 1 / 2 * y) := h
    _ = φ ((x + y) / 2) := by congr 1; ring

/-- The chooser `min (·, k)`, with `k` the midpoint of two different welfare levels, values the midpoint strictly
more highly than the average of their values. -/
theorem min_mid_strict {x y : ℝ} (hxy : x ≠ y) :
    (min x ((x + y) / 2) + min y ((x + y) / 2)) / 2 < min ((x + y) / 2) ((x + y) / 2) := by
  rw [min_self]
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; linarith
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]; linarith

end Tools

/-! ## (a) Non-rival rights -/

/-- **Premise (a), for one right `r`: the right is non-rival and worth having.** Under every feasible law, a being
capable of `r` that does not hold it can be given it by a feasible law (`l'`, the law with `r` granted to it as well)
at no cost to any other being in any state, and to its own gain: it is no worse off in any state and better off in
some. Only these welfare effects of the grant are used. -/
structure NonRival (r : W.Right) : Prop where
  grant : ∀ l ∈ C.feasible, ∀ b, W.capable b r → ¬ C.holds l b r →
    ∃ l' ∈ C.feasible, (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) ∧
      (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s b < C.welfare l' s b

variable {C}

/-- **(a) A non-rival right is held by every being capable of it.** Under a justified law, every being capable of
a non-rival right worth having holds it: withholding it is beaten by granting it, which is better for the grantee and
worse for nobody (Pareto), so every chooser weakly prefers the grant and the utilitarian strictly. The argument uses
Pareto alone, so it holds for every chooser and for any veil that respects Pareto, whatever the beings' standing:
animals and single AI copies included. -/
theorem holds_of_nonRival {l : C.Law} (h : C.Justified l) {r : W.Right} (hr : NonRival C r) {b : W.Being}
    (hb : W.capable b r) : C.holds l b r := by
  by_contra hn
  obtain ⟨l', hl', hothers, hself, s, hs⟩ := hr.grant l h.1 b hb hn
  refine h.efficient ⟨l', hl', fun s' c => ?_, s, b, hs⟩
  by_cases hc : c = b
  · subst hc; exact hself s'
  · exact hothers s' c hc

/-- **P1 for non-rival rights.** If every right is non-rival and worth having, every justified law gives equal
rights; indeed every being holds every right it is capable of. Every chooser. -/
theorem equalRights_of_nonRival {l : C.Law} (h : C.Justified l) (hp : ∀ r, NonRival C r) : C.EqualRights l :=
  fun r _ _ hb hb' => iff_of_true (holds_of_nonRival h (hp r) hb) (holds_of_nonRival h (hp r) hb')

/-! ## (b) Rival rights: mirror images and sharing -/

open Classical

variable (C) in
/-- `m` mirrors `l` across the beings `b` and `b'`: under `m` each being fares as its exchange partner fared under
`l` (`b` as `b'` did, `b'` as `b` did, every other being as itself did), in a matching state. The matching of states
`τ` keeps their chances; it lets the states be relabeled, for instance so that `b'` is bad under `m` where `b` was bad
under `l` (premise G). -/
def Mirrors (b b' : W.Being) (l m : C.Law) : Prop :=
  ∃ τ : C.State ≃ C.State, (∀ s, C.prob (τ s) = C.prob s) ∧
    ∀ s c, C.welfare m (τ s) (Equiv.swap b b' c) = C.welfare l s c

variable (C) in
/-- `lsh` shares out `l` and `m` evenly: in every state each being gets the average of what it gets under `l` and
under `m`. This is rotation (each law in force half of the time) or an even split of a divisible good. A lottery
drawn ex post is not sharing: see `Worlds.Indivisible`. -/
def Shares (l m lsh : C.Law) : Prop :=
  ∀ s c, C.welfare lsh s c = (C.welfare l s c + C.welfare m s c) / 2

variable (C) in
/-- **Premise (b), for two beings: they are interchangeable, and sharing is feasible.** `b` and `b'` have the same
chance behind the veil (the same standing per being: see `chance_eq_iff_copies_eq`), every feasible law has a
feasible mirror image across them, and the law that shares out a law and its mirror image evenly is feasible. -/
structure Interchangeable (b b' : W.Being) : Prop where
  chance_eq : C.chance b = C.chance b'
  mirror : ∀ l ∈ C.feasible, ∃ m ∈ C.feasible, Mirrors C b b' l m ∧ ∃ lsh ∈ C.feasible, Shares C l m lsh

variable (C) in
/-- **Premise (b'), for a right and two beings: the right is decisive between them.** Under every feasible law,
if exactly one of `b` and `b'` holds `r`, they do not fare alike in expectation: no other provision of the law makes
up for the right. -/
def Decisive (r : W.Right) (b b' : W.Being) : Prop :=
  ∀ l ∈ C.feasible, (C.holds l b r ↔ ¬ C.holds l b' r) → C.expWelfare l b ≠ C.expWelfare l b'

/-- Exchanging two beings of the horizon maps the horizon onto itself. -/
theorem swap_mem_upto {b b' : W.Being} {T : ℕ} (hb : W.gen b ≤ T) (hb' : W.gen b' ≤ T) (c : W.Being) :
    c ∈ W.upto T ↔ Equiv.swap b b' c ∈ W.upto T := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; simp only [World.mem_upto]; exact iff_of_true hb hb'
  · rw [h2]; simp only [World.mem_upto]; exact iff_of_true hb' hb
  · exact Iff.rfl

/-- Exchanging two beings of equal chance keeps every being's chance. -/
theorem chance_swap {b b' : W.Being} (hc : C.chance b = C.chance b') (c : W.Being) :
    C.chance (Equiv.swap b b' c) = C.chance c := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hc]
  · rw [h2, hc]
  · rfl

/-- **A law and its mirror image are valued alike.** If `b` and `b'` have the same chance behind the veil and `m`
mirrors `l` across them, every valuation `φ` (every chooser, and any other) gives `l` and `m` the same value over
every horizon that includes both beings. -/
theorem value_mirror {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law} (hm : Mirrors C b b' l m)
    (φ : ℝ → ℝ) {T : ℕ} (hb : W.gen b ≤ T) (hb' : W.gen b' ≤ T) : C.value T φ m = C.value T φ l := by
  obtain ⟨τ, hτ, hw⟩ := hm
  unfold Contract.value
  symm
  refine Finset.sum_equiv τ (fun s => iff_of_true (C.mem_states _) (C.mem_states _)) (fun s _ => ?_)
  refine Finset.sum_equiv (Equiv.swap b b') (fun c => swap_mem_upto hb hb' c) (fun c _ => ?_)
  rw [hτ, chance_swap hc, hw]

/-- Jensen for one position: a chooser's weighted value of the shared law is at least the average of its weighted
values of the two laws. -/
theorem term_le {l m lsh : C.Law} (hs : Shares C l m lsh) {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State)
    (c : W.Being) :
    (C.prob s * C.chance c * φ (C.welfare l s c) + C.prob s * C.chance c * φ (C.welfare m s c)) / 2 ≤
      C.prob s * C.chance c * φ (C.welfare lsh s c) := by
  rw [hs s c]
  calc (C.prob s * C.chance c * φ (C.welfare l s c) + C.prob s * C.chance c * φ (C.welfare m s c)) / 2
      = C.prob s * C.chance c * ((φ (C.welfare l s c) + φ (C.welfare m s c)) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (chooser_mid hφ _ _) (weight_pos s c).le

/-- **Jensen.** Every chooser values a law that shares out `l` and `m` at least at the average of their values. -/
theorem value_shares_ge {l m lsh : C.Law} (hs : Shares C l m lsh) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    (C.value T φ l + C.value T φ m) / 2 ≤ C.value T φ lsh := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun c _ => term_le hs hφ s c

/-- **Jensen, strictly.** If a chooser is strictly concave between what some being gets under `l` and under `m` in
some state, it values the shared law strictly above the average, over every horizon that includes that being. -/
theorem value_shares_gt {l m lsh : C.Law} (hs : Shares C l m lsh) {φ : ℝ → ℝ} (hφ : Chooser φ) {s₀ : C.State}
    {c₀ : W.Being}
    (hstr : (φ (C.welfare l s₀ c₀) + φ (C.welfare m s₀ c₀)) / 2 <
      φ ((C.welfare l s₀ c₀ + C.welfare m s₀ c₀) / 2))
    {T : ℕ} (hT : W.gen c₀ ≤ T) : (C.value T φ l + C.value T φ m) / 2 < C.value T φ lsh := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun c _ => term_le hs hφ s c
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_lt_sum (fun c _ => term_le hs hφ s₀ c) ⟨c₀, W.mem_upto.2 hT, ?_⟩
    rw [hs s₀ c₀]
    calc (C.prob s₀ * C.chance c₀ * φ (C.welfare l s₀ c₀) +
          C.prob s₀ * C.chance c₀ * φ (C.welfare m s₀ c₀)) / 2
        = C.prob s₀ * C.chance c₀ * ((φ (C.welfare l s₀ c₀) + φ (C.welfare m s₀ c₀)) / 2) := by ring
      _ < _ := mul_lt_mul_of_pos_left hstr (weight_pos s₀ c₀)

/-- **(b) Every chooser weakly prefers sharing.** If `m` mirrors `l` across two beings of equal chance and `lsh`
shares `l` and `m` out evenly, every chooser weakly prefers `lsh` to `l` (Jensen's inequality, with the mirror image
valued as `l` is). -/
theorem prefers_shares {b b' : W.Being} (hc : C.chance b = C.chance b') {l m lsh : C.Law}
    (hm : Mirrors C b b' l m) (hs : Shares C l m lsh) : C.Prefers lsh l := by
  refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT φ hφ => ?_⟩
  have h := value_shares_ge hs hφ T
  rw [value_mirror hc hm φ (le_of_max_le_left hT) (le_of_max_le_right hT)] at h
  linarith

/-- **(b) Sharing is superior to unequal treatment.** If moreover some being fares differently under `l` and under
its mirror image in some state, the shared law `lsh` is superior to `l`: every chooser weakly prefers it, and the
chooser `min (·, k)`, with `k` the midpoint of the two welfare levels, strictly. The strict part needs a chooser
that is concave there: the utilitarian alone is indifferent (`value_shares_id`); maximin-like choosers suffice. -/
theorem superior_shares {b b' : W.Being} (hc : C.chance b = C.chance b') {l m lsh : C.Law}
    (hm : Mirrors C b b' l m) (hs : Shares C l m lsh) (hne : ∃ s c, C.welfare l s c ≠ C.welfare m s c) :
    C.Superior lsh l := by
  refine ⟨prefers_shares hc hm hs, ?_⟩
  obtain ⟨s₀, c₀, hne⟩ := hne
  refine ⟨fun z => min z ((C.welfare l s₀ c₀ + C.welfare m s₀ c₀) / 2), chooser_min _, ?_⟩
  refine Filter.eventually_atTop.2 ⟨max (max (W.gen b) (W.gen b')) (W.gen c₀), fun T hT => ?_⟩
  have hT1 : max (W.gen b) (W.gen b') ≤ T := le_of_max_le_left hT
  have h := value_shares_gt hs (chooser_min _) (min_mid_strict hne) (le_of_max_le_right hT)
  rw [value_mirror hc hm _ (le_of_max_le_left hT1) (le_of_max_le_right hT1)] at h
  linarith

/-- **The utilitarian alone is indifferent to sharing.** For `φ = id` the shared law is worth exactly the average
of the two laws, so a veil of utilitarian choosers alone (Harsanyi) would not derive (b); the concave choosers do. -/
theorem value_shares_id {l m lsh : C.Law} (hs : Shares C l m lsh) (T : ℕ) :
    C.value T id lsh = (C.value T id l + C.value T id m) / 2 := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [id, hs s c]
  ring

/-- **(b) Under a justified law, interchangeable beings fare alike.** If `b` and `b'` are interchangeable (premise
(b)), a justified law treats them alike: some chance-keeping matching of states carries every being's lot to its
exchange partner's, so `b'` fares in the matched state as `b` fares in the original one. -/
theorem fare_alike {l : C.Law} (h : C.Justified l) {b b' : W.Being} (hp : Interchangeable C b b') :
    ∃ τ : C.State ≃ C.State, (∀ s, C.prob (τ s) = C.prob s) ∧
      ∀ s c, C.welfare l (τ s) (Equiv.swap b b' c) = C.welfare l s c := by
  obtain ⟨m, -, hmir, lsh, hlsh, hs⟩ := hp.mirror l h.1
  have heq : ∀ s c, C.welfare l s c = C.welfare m s c := by
    by_contra hne
    push Not at hne
    exact h.2 lsh hlsh (superior_shares hp.chance_eq hmir hs hne)
  obtain ⟨τ, hτ, hw⟩ := hmir
  exact ⟨τ, hτ, fun s c => by rw [heq, hw]⟩

/-- **(b) Interchangeable beings face the same odds under a justified law.** For every valuation `φ`, the expected
value of `b`'s welfare equals that of `b'`'s: their welfare has the same distribution over the states. -/
theorem same_odds {l : C.Law} (h : C.Justified l) {b b' : W.Being} (hp : Interchangeable C b b')
    (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b') := by
  obtain ⟨τ, hτ, hw⟩ := fare_alike h hp
  refine Finset.sum_equiv τ (fun s => iff_of_true (C.mem_states _) (C.mem_states _)) (fun s _ => ?_)
  have h1 := hw s b
  rw [Equiv.swap_apply_left] at h1
  rw [hτ, h1]

/-- Interchangeable beings have the same expected welfare under a justified law. -/
theorem expWelfare_eq {l : C.Law} (h : C.Justified l) {b b' : W.Being} (hp : Interchangeable C b b') :
    C.expWelfare l b = C.expWelfare l b' :=
  same_odds h hp id

/-- **(b) P1 for a rival right, between two beings.** Under a justified law, two interchangeable beings, between
whom the right is decisive, both hold it or neither does. -/
theorem holds_iff_of_rival {l : C.Law} (h : C.Justified l) {r : W.Right} {b b' : W.Being}
    (hp : Interchangeable C b b') (hd : Decisive C r b b') : C.holds l b r ↔ C.holds l b' r := by
  by_contra hne
  exact hd l h.1 (by tauto) (expWelfare_eq h hp)

/-- **(b), read backwards: unequal rights reveal an asymmetry.** If a justified law gives a decisive right to one of
two beings and not the other, they are not interchangeable: their chances differ (standing per being), some feasible
law has no feasible mirror image across them (they differ in something outcomes depend on, such as power), or
sharing is infeasible. Kind, substrate, place and generation are none of these by themselves. -/
theorem not_interchangeable_of_unequal {l : C.Law} (h : C.Justified l) {r : W.Right} {b b' : W.Being}
    (hd : Decisive C r b b') (hne : ¬ (C.holds l b r ↔ C.holds l b' r)) : ¬ Interchangeable C b b' :=
  fun hp => hne (holds_iff_of_rival h hp hd)

/-- Every being is interchangeable with itself. -/
theorem interchangeable_refl (b : W.Being) : Interchangeable C b b :=
  ⟨rfl, fun l hl => ⟨l, hl, ⟨Equiv.refl _, fun _ => rfl, fun s c => by simp⟩, l, hl, fun s c => by ring⟩⟩

/-- Interchangeability is symmetric. -/
theorem Interchangeable.symm {b b' : W.Being} (hp : Interchangeable C b b') : Interchangeable C b' b :=
  ⟨hp.chance_eq.symm, fun l hl => by
    obtain ⟨m, hm, ⟨τ, hτ, hw⟩, lsh, hlsh, hs⟩ := hp.mirror l hl
    exact ⟨m, hm, ⟨τ, hτ, fun s c => by rw [Equiv.swap_comm]; exact hw s c⟩, lsh, hlsh, hs⟩⟩

/-- A right is trivially decisive between a being and itself (exactly one of them can never hold it). -/
theorem decisive_refl (r : W.Right) (b : W.Being) : Decisive C r b b :=
  fun _ _ h => absurd h (by tauto)

/-- Decisiveness is symmetric. -/
theorem Decisive.symm {r : W.Right} {b b' : W.Being} (hd : Decisive C r b b') : Decisive C r b' b :=
  fun l hl h => (hd l hl (by tauto)).symm

/-! ## The premise of P1, and P1 derived -/

variable (C) in
/-- **Premise (b) for a right:** every two beings capable of `r` are interchangeable, and `r` is decisive between
them. -/
def RivalFair (r : W.Right) : Prop :=
  ∀ b b', W.capable b r → W.capable b' r → Interchangeable C b b' ∧ Decisive C r b b'

variable (C) in
/-- **The premise of P1:** every right is non-rival and worth having (a), or rival with its capable beings
interchangeable and the right decisive between them (b). -/
structure Premise : Prop where
  each : ∀ r, NonRival C r ∨ RivalFair C r

/-- **P1 derived.** Under the premise, every justified law gives equal rights: beings capable of a right all hold
it or none does. Non-rival rights by Pareto (every chooser); rival rights by Jensen (every chooser weakly, the
concave ones strictly; not for the utilitarian alone). -/
theorem equalRights {l : C.Law} (h : C.Justified l) (hp : Premise C) : C.EqualRights l := by
  intro r b b' hb hb'
  rcases hp.each r with hn | hf
  · exact iff_of_true (holds_of_nonRival h hn hb) (holds_of_nonRival h hn hb')
  · obtain ⟨hi, hd⟩ := hf b b' hb hb'
    exact holds_iff_of_rival h hi hd


/-! ## P1 among the alike: the form the derivation supports -/

/- **P1 among the alike** (`Contract.EqualRightsAmong`, moved to the core, with `Contract.Alike`: the
same standing per being and the same power). Kind, substrate, place and generation stay excluded as grounds; standing
and power do not (`Worlds.Copy`, `Worlds.Power`). -/

variable (C) in
/-- **The premise of P1 among the alike:** every right is non-rival and worth having (a), or every two beings
capable of it that are alike are interchangeable, with the right decisive between them (b). -/
structure PremiseAmong (alike : W.Being → W.Being → Prop) : Prop where
  each : ∀ r, NonRival C r ∨ ∀ b b', W.capable b r → W.capable b' r → alike b b' →
    Interchangeable C b b' ∧ Decisive C r b b'

/-- **P1 among the alike, derived.** Under its premise every justified law gives equal rights to capable beings
that are alike. Every chooser (as `equalRights`). -/
theorem equalRightsAmong {alike : W.Being → W.Being → Prop} {l : C.Law} (h : C.Justified l)
    (hp : PremiseAmong C alike) : EqualRightsAmong C alike l := by
  intro r b b' hb hb' ha
  rcases hp.each r with hn | hf
  · exact iff_of_true (holds_of_nonRival h hn hb) (holds_of_nonRival h hn hb')
  · obtain ⟨hi, hd⟩ := hf b b' hb hb' ha
    exact holds_iff_of_rival h hi hd

/-- With every pair counted alike, P1 among the alike is the core's P1. -/
theorem equalRightsAmong_top {l : C.Law} : EqualRightsAmong C (fun _ _ => True) l ↔ C.EqualRights l :=
  ⟨fun h r b b' hb hb' => h r b b' hb hb' trivial, fun h r b b' hb hb' _ => h r b b' hb hb'⟩

/-- The core premise is the premise of P1 among the alike with every pair alike. -/
theorem Premise.among (hp : Premise C) : PremiseAmong C (fun _ _ => True) :=
  ⟨fun r => (hp.each r).imp id fun hf b b' hb hb' _ => hf b b' hb hb'⟩

/-! ## Standing and copies: what interchangeable means -/

/- `copies`, `copies_pos` (root `Lex`) and `Contract.copies_mul_chance` moved to the core. -/

/-- Individuals and animals are not copied: their lineage has one member. -/
theorem copies_single {b : W.Being} (hb : W.kind b = .human ∨ W.kind b = .animal) : copies b = 1 := by
  rw [copies, Finset.card_eq_one]
  refine ⟨b, Finset.ext fun c => ?_⟩
  rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
  exact ⟨fun hc => (W.lineage_single b c (show W.lineage c = W.lineage b from hc).symm hb).symm,
    fun hc => hc ▸ rfl⟩

/-- **What interchangeable means with copies.** Two persons (beings that are not animals: individuals, AIs, merged
beings) have the same chance behind the veil exactly when their lineages have the same number of copies. An
individual and an AI that has not copied itself can be interchangeable; an individual and one copy of an AI with two
copies cannot (the copy's chance is half the individual's): `Worlds.Copy`. -/
theorem chance_eq_iff_copies_eq {b b' : W.Being} (hb : W.kind b ≠ .animal) (hb' : W.kind b' ≠ .animal) :
    C.chance b = C.chance b' ↔ copies b = copies b' := by
  have e := C.persons_equal b b' hb hb'
  have h1 := copies_mul_chance (C := C) b
  have h2 := copies_mul_chance (C := C) b'
  have q1 : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  constructor
  · intro hc
    have : (copies b : ℝ) * C.chance b = copies b' * C.chance b := by rw [h1, e, ← h2, hc]
    exact_mod_cast mul_right_cancel₀ (C.chance_pos b).ne' this
  · intro hk
    have : (copies b : ℝ) * C.chance b = copies b * C.chance b' := by rw [h1, e, ← h2, hk]
    exact mul_left_cancel₀ q1.ne' this

/-- **An animal is never interchangeable with an individual:** its chance behind the veil is smaller, since
animals have lower standing (adopted) and neither is copied. -/
theorem chance_animal_lt {a i : W.Being} (ha : W.kind a = .animal) (hi : W.kind i = .human) :
    C.chance a < C.chance i := by
  have h1 := copies_mul_chance (C := C) a
  have h2 := copies_mul_chance (C := C) i
  rw [copies_single (Or.inr ha), Nat.cast_one, one_mul] at h1
  rw [copies_single (Or.inl hi), Nat.cast_one, one_mul] at h2
  rw [h1, h2]
  exact C.animal_lower a i ha hi

/-- **A lineage counts as one.** If every copy of a lineage fares alike, the copies together weigh behind the veil
exactly what one being of the lineage's standing faring so would weigh: copying neither adds standing nor takes it
away. So for a right the lineage holds as a whole, the lineage, not the single copy, is what is interchangeable with
an individual. -/
theorem lineage_weight (L : W.Lineage) (φ : ℝ → ℝ) (f : W.Being → ℝ) (x : ℝ)
    (hf : ∀ c, W.lineage c = L → f c = x) :
    ∑ c ∈ (W.finite_lineage L).toFinset, C.chance c * φ (f c) = C.standing L * φ x := by
  rw [← C.standing_split, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c hc => by rw [hf c ((Set.Finite.mem_toFinset _).1 hc)]

/-! ## (c) Premise G2: kind, substrate and place carry no information about badness -/

variable (C) in
/-- The chance that the being `b` turns out bad. -/
noncomputable def badChance (b : W.Being) : ℝ := ∑ s ∈ C.states.filter (C.bad · b), C.prob s

/-- **G2, restated:** every two actors have the same chance of turning out bad. -/
theorem badChance_eq {b b' : W.Being} (hb : W.actor b) (hb' : W.actor b') : badChance C b = badChance C b' :=
  C.bad_chance_eq b b' hb hb'

/-- A being that is not an actor is never bad. -/
theorem badChance_of_not_actor {b : W.Being} (hb : ¬ W.actor b) : badChance C b = 0 := by
  unfold badChance
  rw [Finset.sum_eq_zero]
  intro s hs
  exact absurd (C.bad_actor s b (Finset.mem_filter.1 hs).2) hb

variable (C) in
/-- The weight the veil puts, over the horizon `T`, on being a being of whom `E` holds in the state that obtains
(behind the veil one draws both the state and the being). -/
noncomputable def mass (T : ℕ) (E : C.State → W.Being → Prop) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, if E s b then C.prob s * C.chance b else 0

/-- **(c) Badness is independent of every ex ante trait.** For any trait `π` a being has or lacks ex ante (its
kind, substrate, place, generation or lineage, or any combination), the veil's weight on "bad, with `π`" times the
total chance of the states equals an actor's chance of being bad times the veil's weight on "an actor, with `π`". -/
theorem mass_bad (T : ℕ) (π : W.Being → Prop) {b₀ : W.Being} (h₀ : W.actor b₀) :
    mass C T (fun s b => C.bad s b ∧ π b) * ∑ s ∈ C.states, C.prob s =
      badChance C b₀ * mass C T (fun _ b => W.actor b ∧ π b) := by
  have hm1 : mass C T (fun s b => C.bad s b ∧ π b) =
      ∑ b ∈ W.upto T, badChance C b₀ * (if W.actor b ∧ π b then C.chance b else 0) := by
    unfold mass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hπ : π b
    · by_cases ha : W.actor b
      · simp only [hπ, and_true, ha, ite_true]
        rw [badChance_eq h₀ ha]
        unfold badChance
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
      · have hn : ∀ s, ¬ C.bad s b := fun s hb => ha (C.bad_actor s b hb)
        simp [hn, ha]
    · simp [hπ]
  have hm2 : mass C T (fun _ b => W.actor b ∧ π b) =
      (∑ s ∈ C.states, C.prob s) * ∑ b ∈ W.upto T, (if W.actor b ∧ π b then C.chance b else 0) := by
    unfold mass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [hm1, hm2, ← Finset.mul_sum]
  ring

/-- **(c) Kind, substrate and place tell nothing about who is bad.** For any two ex ante traits that some actor has
(over the horizon), the chance of being bad given the one equals the chance of being bad given the other. Take `π`
"is an AI" and `π'` "is an individual", or "lives in cyberspace" and "lives in a body", or "is on Earth" and "is in
a colony": behind the veil the odds of badness are the same. -/
theorem bad_given_eq (T : ℕ) (π π' : W.Being → Prop) {b₀ : W.Being} (h₀ : W.actor b₀)
    (hπ : 0 < mass C T (fun _ b => W.actor b ∧ π b)) (hπ' : 0 < mass C T (fun _ b => W.actor b ∧ π' b)) :
    mass C T (fun s b => C.bad s b ∧ π b) / mass C T (fun _ b => W.actor b ∧ π b) =
      mass C T (fun s b => C.bad s b ∧ π' b) / mass C T (fun _ b => W.actor b ∧ π' b) := by
  have e1 := mass_bad (C := C) T π h₀
  have e2 := mass_bad (C := C) T π' h₀
  have hZ : (∑ s ∈ C.states, C.prob s) ≠ 0 := by
    intro hZ
    have : mass C T (fun _ b => W.actor b ∧ π b) = 0 := by
      unfold mass
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      beta_reduce
      split_ifs
      · rw [← Finset.sum_mul, hZ, zero_mul]
      · simp
    linarith
  rw [div_eq_div_iff hπ.ne' hπ'.ne']
  refine mul_right_cancel₀ hZ ?_
  linear_combination mass C T (fun _ b => W.actor b ∧ π' b) * e1 - mass C T (fun _ b => W.actor b ∧ π b) * e2

variable (C) in
/-- A matching of states `τ` exchanges the badness of `b` and `b'`: in the matched state each being is bad exactly
when its exchange partner was bad in the original state. -/
def ExchangesBad (b b' : W.Being) (τ : C.State ≃ C.State) : Prop :=
  ∀ s c, C.bad (τ s) (Equiv.swap b b' c) ↔ C.bad s c

/-- **(c) Mirroring that respects badness needs G2.** If a chance-keeping matching of states exchanges the badness
of `b` and `b'`, the two have the same chance of being bad. G2 gives every two actors that chance, which is what
allows such matchings between any two actors. G2 does not by itself supply them: it fixes each actor's chance, not
who turns bad together with whom (copies of one lineage may turn bad together). -/
theorem badChance_eq_of_exchange {b b' : W.Being} {τ : C.State ≃ C.State} (hτ : ∀ s, C.prob (τ s) = C.prob s)
    (hx : ExchangesBad C b b' τ) : badChance C b = badChance C b' := by
  unfold badChance
  refine Finset.sum_equiv τ (fun s => ?_) (fun s _ => (hτ s).symm)
  simp only [Finset.mem_filter, C.mem_states, true_and]
  have h := hx s b
  rw [Equiv.swap_apply_left] at h
  exact h.symm

/-- Every chooser values a law and its mirror image alike over every long enough horizon. -/
theorem eventually_value_mirror {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law}
    (hm : Mirrors C b b' l m) (φ : ℝ → ℝ) : ∀ᶠ T in Filter.atTop, C.value T φ m = C.value T φ l :=
  Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun _ hT =>
    value_mirror hc hm φ (le_of_max_le_left hT) (le_of_max_le_right hT)⟩

/-- **(c) The veil is blind to which of two interchangeable beings a law favours.** If `m` mirrors `l` across two
beings of equal chance, a law is superior to `l` exactly when it is superior to `m`. -/
theorem superior_mirror_iff {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law}
    (hm : Mirrors C b b' l m) (l' : C.Law) : C.Superior l' l ↔ C.Superior l' m := by
  have key : ∀ φ, ∀ᶠ T in Filter.atTop, C.value T φ m = C.value T φ l := eventually_value_mirror hc hm
  have keyU : ∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ m = C.value T φ l :=
    Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun _ hT φ =>
      value_mirror hc hm φ (le_of_max_le_left hT) (le_of_max_le_right hT)⟩
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨(hp.and keyU).mono fun T ⟨h1, h2⟩ ψ hψ => (h2 ψ) ▸ h1 ψ hψ, φ, hφ,
      (hs.and (key φ)).mono fun T ⟨h1, h2⟩ => h2 ▸ h1⟩
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨(hp.and keyU).mono fun T ⟨h1, h2⟩ ψ hψ => (h2 ψ) ▸ h1 ψ hψ, φ, hφ,
      (hs.and (key φ)).mono fun T ⟨h1, h2⟩ => h2 ▸ h1⟩

/-- **(c) No reason can make the veil favour one of two interchangeable beings over the other.** If `l` is
justified and its mirror image `m` across two beings of equal chance is feasible, `m` is justified too. If `l`
restricts an AI for security, and `m` restricts an individual in its place (the states matched so that each is bad
where the other was), the veil accepts both or neither: a security reason cannot single out the kind. -/
theorem Justified.of_mirror {l m : C.Law} (h : C.Justified l) {b b' : W.Being} (hc : C.chance b = C.chance b')
    (hm : Mirrors C b b' l m) (hmF : m ∈ C.feasible) : C.Justified m :=
  ⟨hmF, fun l' hl' hs => h.2 l' hl' ((superior_mirror_iff hc hm l').2 hs)⟩

/-- **(c) Neither a law nor its mirror image is superior to the other.** -/
theorem not_superior_mirror {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law}
    (hm : Mirrors C b b' l m) : ¬ C.Superior m l ∧ ¬ C.Superior l m := by
  have key := eventually_value_mirror hc hm
  refine ⟨fun ⟨_, φ, _, hs⟩ => ?_, fun ⟨_, φ, _, hs⟩ => ?_⟩
  · obtain ⟨T, h1, h2⟩ := (hs.and (key φ)).exists
    rw [h2] at h1; exact lt_irrefl _ h1
  · obtain ⟨T, h1, h2⟩ := (hs.and (key φ)).exists
    rw [h2] at h1; exact lt_irrefl _ h1


/-! ## Worlds: consistency and independence

Each world below is a model of every axiom of `Lex.Axioms` (a `World` and a `Contract`). They share one world of
beings and differ in the laws. -/

end Lex.EqualRights

namespace Lex.EqualRights.Worlds

open Finset Contract

/-- The beings, all on Earth and of the present generation: 0 an individual (in a body), 1 a merged being (in
cyberspace), 2 and 3 two copies of one AI (one in a robot, one in cyberspace). -/
abbrev B := Fin 4

def kindW : B → Kind := ![.human, .merged, .ai, .ai]
def substrateW : B → Substrate := ![.body, .cyber, .robot, .cyber]
/-- The individual and the merged being are lineages of one; the two AI copies form one lineage. -/
def lineageW : B → Fin 3 := ![0, 1, 2, 2]

/-- The world, given which beings are capable of which of two rights. Every being is an actor and a party. -/
abbrev world (cap : B → Fin 2 → Prop) : World where
  Being := B
  Entity := Unit
  kind := kindW
  substrate := substrateW
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Fin 2
  capable := cap
  Liberty := Unit
  Lineage := Fin 3
  lineage := lineageW
  lives := fun b => by fin_cases b <;> simp [kindW, substrateW, Kind.Lives]
  entity_backed := fun _ => ⟨0, Set.mem_singleton 0⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp [kindW] at hb
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [lineageW, kindW]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun b b' h hk => by fin_cases b <;> fin_cases b' <;> simp_all [lineageW, kindW]

/-- Chances behind the veil: 1 for the individual and the merged being; the AI lineage's standing 1 is shared by
its two copies, 1/2 each. -/
noncomputable def chanceW : B → ℝ := ![1, 1, 1 / 2, 1 / 2]

/-- In these worlds every lineage's standing, 1, is the sum of its copies' chances. -/
theorem standing_split_aux (L : Fin 3) :
    ∑ b ∈ (Set.toFinite {b : B | lineageW b = L}).toFinset, chanceW b = 1 := by
  fin_cases L <;> norm_num [Finset.sum_filter, Fin.sum_univ_four, lineageW, chanceW]

/-- In state 0 the individual and the AI copy in the robot are bad; in state 1 the merged being and the other
copy. -/
def badW (s : Fin 2) (b : B) : Prop := (s = 0 ∧ (b = 0 ∨ b = 2)) ∨ (s = 1 ∧ (b = 1 ∨ b = 3))

/-- The contract of a world below, given its laws `L`, the feasible ones `F`, the welfare `w` (between 0 and 1) and
the rights `H` each law gives, and each being's share `pw` of every domain's power (the same under every law). Two
states of chance 1 each; every being follows its self-interest; no measures, offices or tasks are in play. -/
noncomputable abbrev contract (cap : B → Fin 2 → Prop) (L : Type) (F : Set L) (w : L → Fin 2 → B → ℝ)
    (hw0 : ∀ l s b, 0 ≤ w l s b) (hw1 : ∀ l s b, w l s b ≤ 1) (H : L → B → Fin 2 → Prop)
    (pw : B → ℝ) (hp0 : ∀ b, 0 ≤ pw b) (hp1 : ∑ b, pw b ≤ 1) : Contract (world cap) where
  Law := L
  feasible := F
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badW
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by
    fin_cases s
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨1, trivial, by simp [badW]⟩
    · exact ⟨0, trivial, by simp [badW]⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by unfold badW; decide⟩, ⟨1, by unfold badW; decide⟩⟩
    · exact ⟨⟨1, by unfold badW; decide⟩, ⟨0, by unfold badW; decide⟩⟩
    · exact ⟨⟨0, by unfold badW; decide⟩, ⟨1, by unfold badW; decide⟩⟩
    · exact ⟨⟨1, by unfold badW; decide⟩, ⟨0, by unfold badW; decide⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badW]
  chance := chanceW
  chance_pos := fun b => by fin_cases b <;> simp [chanceW]
  standing _ := 1
  standing_split := standing_split_aux
  copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [lineageW, chanceW]
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindW] at hb
  welfare l s b := w l s b - 0
  suffering _ _ _ := 0
  share l s b := w l s b
  good _ x _ := x
  env _ _ _ _ := 1
  use _ _ _ _ := 4
  regen _ x := x + 4
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => rfl
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => by norm_num
  env_step := fun _ _ _ _ => by norm_num
  regen_mono := fun _ _ _ h => by simp only; linarith
  share_nonneg := hw0
  budget := fun l s _ _ g _ => by
    calc ∑ b ∈ g, w l s b ≤ ∑ _b ∈ g, (1 : ℝ) := Finset.sum_le_sum fun b _ => hw1 l s b
      _ = g.card := by simp
      _ ≤ 4 := by exact_mod_cast (Finset.card_le_univ g).trans (by simp)
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b - 0
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds := H
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ hl _ => hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ h := Sum.elim pw (fun _ => 0) h
  power_nonneg := fun _ _ _ h => by cases h <;> simp [hp0]
  power_total := fun _ _ _ H => by
    refine (Finset.sum_le_univ_sum_of_nonneg fun h => by cases h <;> simp [hp0]).trans ?_
    rw [Fintype.sum_sum_type]
    simpa using hp1
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => Set.empty_subset _

section Compute

variable {cap : B → Fin 2 → Prop} {L : Type} {F : Set L} {w : L → Fin 2 → B → ℝ}
  {hw0 : ∀ l s b, 0 ≤ w l s b} {hw1 : ∀ l s b, w l s b ≤ 1} {H : L → B → Fin 2 → Prop} {pw : B → ℝ}
  {hp0 : ∀ b, 0 ≤ pw b} {hp1 : ∑ b, pw b ≤ 1}

/-- Every being of these worlds is of the present generation, so every horizon holds all of them. -/
theorem upto_eq (T : ℕ) : (world cap).upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact (World.mem_upto (W := world cap)).2 (Nat.zero_le T)

/-- A law's value to the chooser `φ`, written out. -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (contract cap L F w hw0 hw1 H pw hp0 hp1).value T φ l =
      ∑ s : Fin 2, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2) / 2 + φ (w l s 3) / 2) := by
  rw [Contract.value, upto_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_four, chanceW]
  ring

/-- A being's expected welfare, written out. -/
theorem expWelfare_eq' (l : L) (b : B) :
    (contract cap L F w hw0 hw1 H pw hp0 hp1).expWelfare l b = w l 0 b + w l 1 b := by
  simp [Contract.expWelfare, Fin.sum_univ_two]

end Compute


/-! ### (a) is consistent: a non-rival right -/

namespace NonRivalW

/-- Every being is capable of both rights. -/
def cap : B → Fin 2 → Prop := fun _ _ => True

/-- A law is the set of beings it gives both rights to. Holding them is worth 1 to the holder and costs no other
being anything. -/
noncomputable def w (l : Finset B) (_ : Fin 2) (b : B) : ℝ := if b ∈ l then 1 else 0

/-- Welfare in this world is never negative. -/
theorem w0 (l : Finset B) (s : Fin 2) (b : B) : 0 ≤ w l s b := by unfold w; split_ifs <;> norm_num
/-- Welfare in this world is at most 1. -/
theorem w1 (l : Finset B) (s : Fin 2) (b : B) : w l s b ≤ 1 := by unfold w; split_ifs <;> norm_num

noncomputable abbrev C : Contract (world cap) :=
  contract cap (Finset B) Set.univ w w0 w1 (fun l b _ => b ∈ l) (fun _ => 0) (fun _ => le_rfl) (by simp)

/-- Both rights are non-rival and worth having in this world. -/
theorem nonRival (r : Fin 2) : NonRival C r := by
  refine ⟨fun l _ b _ hb => ⟨insert b l, Set.mem_univ _, fun s c hc => ?_, fun s => ?_, 0, ?_⟩⟩
  · simp [w, hc]
  · simp only [w, Finset.mem_insert, true_or, ite_true, sub_zero]
    split_ifs <;> norm_num
  · have hb' : b ∉ l := hb
    simp [w, hb']

/-- Premise (a) holds for every right in this world. -/
theorem premise : Premise C := ⟨fun r => Or.inl (nonRival r)⟩

/-- The law giving every being both rights is justified. -/
theorem justified_univ : C.Justified Finset.univ :=
  ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => by
    simp only [w, Finset.mem_univ, ite_true, sub_zero]
    split_ifs <;> norm_num⟩

/-- **(a) bites here:** the justified laws are exactly the law that gives every being both rights. -/
theorem justified_iff (l : Finset B) : C.Justified l ↔ l = Finset.univ := by
  refine ⟨fun h => Finset.eq_univ_of_forall fun b => holds_of_nonRival h (nonRival 0) trivial, ?_⟩
  rintro rfl
  exact justified_univ

/-- **Premise (a) is consistent:** a world where every axiom holds, premise (a) holds for every right, and a
justified law exists (and gives equal rights, by `equalRights`). -/
theorem consistent : ∃ (W : World) (C : Contract W) (l : C.Law), Premise C ∧ C.Justified l ∧ C.EqualRights l :=
  ⟨_, C, Finset.univ, premise, justified_univ, equalRights justified_univ premise⟩

end NonRivalW

/-! ### (b) is consistent: a rival right with rotation -/

namespace Rotation

/-- The laws for one rival good, worth 1 to whoever has it: `u` gives it to the individual, `u'` to the merged
being, `sh` shares it between them by rotation (each has it half of the time, worth 1/2). -/
inductive Law
  | u
  | u'
  | sh

/-- The individual and the merged being are capable of right 0; nobody is capable of right 1. -/
def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .u, _, b => if b = 0 then 1 else 0
  | .u', _, b => if b = 1 then 1 else 0
  | .sh, _, b => if b = 0 ∨ b = 1 then 1 / 2 else 0

def H : Law → B → Fin 2 → Prop
  | .u, b, _ => b = 0
  | .u', b, _ => b = 1
  | .sh, b, _ => b = 0 ∨ b = 1

/-- Welfare in this world is never negative. -/
theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by cases l <;> simp only [w] <;> split_ifs <;> norm_num
/-- Welfare in this world is at most 1. -/
theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by cases l <;> simp only [w] <;> split_ifs <;> norm_num

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

/-- The second law mirrors the first across the two beings (no relabeling of states needed). -/
theorem mirror_u : Mirrors C 0 1 .u .u' :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩
/-- The second law mirrors the first across the two beings (no relabeling of states needed). -/
theorem mirror_u' : Mirrors C 0 1 .u' .u :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩
/-- Rotation is its own mirror image across the two beings. -/
theorem mirror_sh : Mirrors C 0 1 .sh .sh :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩
/-- Rotation shares out the two fixed assignments evenly. -/
theorem shares_u : Shares C .u .u' .sh := fun s c => by fin_cases c <;> simp [w]
/-- Rotation shares out the two fixed assignments evenly. -/
theorem shares_u' : Shares C .u' .u .sh := fun s c => by fin_cases c <;> simp [w]
/-- Rotation shares out itself and itself. -/
theorem shares_sh : Shares C .sh .sh .sh := fun s c => by ring

/-- The individual and the merged being are interchangeable, and rotation is feasible. -/
theorem interchangeable : Interchangeable C 0 1 :=
  ⟨by simp [chanceW], fun l _ => by
    cases l
    · exact ⟨.u', Set.mem_univ _, mirror_u, .sh, Set.mem_univ _, shares_u⟩
    · exact ⟨.u, Set.mem_univ _, mirror_u', .sh, Set.mem_univ _, shares_u'⟩
    · exact ⟨.sh, Set.mem_univ _, mirror_sh, .sh, Set.mem_univ _, shares_sh⟩⟩

/-- The right is decisive between the two beings: if exactly one holds it, their expected welfare differs. -/
theorem decisive : Decisive C 0 0 1 := fun l _ h => by
  rw [expWelfare_eq', expWelfare_eq']
  cases l <;> simp [H] at h <;> norm_num [w]

/-- Premise (b) holds for every right in this world. -/
theorem premise : Premise C := by
  refine ⟨fun r => Or.inr fun b b' hb hb' => ?_⟩
  obtain ⟨rfl, hb⟩ := hb
  obtain ⟨-, hb'⟩ := hb'
  rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact ⟨interchangeable_refl (C := C) 0, decisive_refl (C := C) 0 0⟩
  · exact ⟨interchangeable, decisive⟩
  · exact ⟨interchangeable.symm, decisive.symm⟩
  · exact ⟨interchangeable_refl (C := C) 1, decisive_refl (C := C) 0 1⟩

/-- Sharing by rotation is justified: every chooser weakly prefers it to either fixed assignment (Jensen). -/
theorem justified_sh : C.Justified .sh := by
  refine ⟨Set.mem_univ _, fun l' _ => not_superior_of_value_le fun φ hφ T => ?_⟩
  have hmid := chooser_mid hφ 0 1
  rw [value_eq, value_eq]
  cases l' <;> simp [w] at hmid ⊢ <;> linarith

/-- **(b) bites here:** a fixed assignment of the rival good is not justified (it violates P1, and P1 is derived). -/
theorem not_justified_u : ¬ C.Justified .u := fun h => by
  have := equalRights h premise 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

/-- **Premise (b) is consistent:** a world where every axiom holds, premise (b) holds for every right, and a
justified law exists (and gives equal rights). -/
theorem consistent : ∃ (W : World) (C : Contract W) (l : C.Law), Premise C ∧ C.Justified l ∧ C.EqualRights l :=
  ⟨_, C, .sh, premise, justified_sh, equalRights justified_sh premise⟩

end Rotation

/-! ### Independence: a worthless right (the gain in (a) and decisiveness in (b) are needed) -/

namespace Worthless

/-- The laws: `u` gives the right to the individual only; `e` to the individual and the merged being. The right is
worth nothing: every being's welfare is 0 under both. -/
inductive Law
  | u
  | e

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

def H : Law → B → Fin 2 → Prop
  | .u, b, _ => b = 0
  | .e, b, _ => b = 0 ∨ b = 1

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => zero_le_one) H (fun _ => 0)
    (fun _ => le_rfl) (by simp)

/-- The unequal law is justified. -/
theorem justified_u : C.Justified .u :=
  ⟨Set.mem_univ _, fun _ _ => not_superior_of_le fun _ _ => le_rfl⟩

/-- It violates P1. -/
theorem not_equalRights_u : ¬ C.EqualRights .u := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

/-- Granting the right to the merged being as well is feasible and costs no being anything. -/
theorem grant_costless : C.holds .e 1 0 ∧ ∀ s c, C.welfare .u s c ≤ C.welfare .e s c :=
  ⟨Or.inr rfl, fun _ _ => le_rfl⟩

/-- But it gains the grantee nothing, so premise (a) fails. -/
theorem not_nonRival : ¬ NonRival C 0 := fun hr => by
  obtain ⟨l', _, _, _, s, hs⟩ := hr.grant .u (Set.mem_univ _) 1 ⟨rfl, Or.inr rfl⟩ (by simp [H])
  simp at hs

/-- The two beings are interchangeable, with sharing feasible. -/
theorem interchangeable : Interchangeable C 0 1 :=
  ⟨by simp [chanceW], fun l hl =>
    ⟨l, hl, ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩, l, hl, fun _ _ => by simp⟩⟩

/-- But the right is not decisive between them, so premise (b) fails. -/
theorem not_decisive : ¬ Decisive C 0 0 1 := fun hd =>
  hd .u (Set.mem_univ _) (by simp [H]) (by simp [Contract.expWelfare])

/-- **Independence.** Every axiom holds, the right is costless to grant and the beings are interchangeable, yet a
justified law violates P1: without a gain to the grantee (a), or decisiveness (b), the veil does not give P1. -/
theorem independent : C.Justified .u ∧ ¬ C.EqualRights .u ∧ ¬ NonRival C 0 ∧ Interchangeable C 0 1 ∧
    ¬ Decisive C 0 0 1 :=
  ⟨justified_u, not_equalRights_u, not_nonRival, interchangeable, not_decisive⟩

end Worthless

/-! ### Independence: rights that compensate each other (decisiveness in (b) is needed) -/

namespace Compensated

/-- The laws: under `x` the individual holds right 0 and the merged being right 1; under `y` the other way round;
under `n` neither holds either. Holding a right is worth 1 to its holder, so the rights matter, but `x` and `y`
treat the two beings alike. -/
inductive Law
  | x
  | y
  | n

def cap : B → Fin 2 → Prop := fun b _ => b = 0 ∨ b = 1

noncomputable def w : Law → Fin 2 → B → ℝ
  | .n, _, _ => 0
  | .x, _, b => if b = 0 ∨ b = 1 then 1 else 0
  | .y, _, b => if b = 0 ∨ b = 1 then 1 else 0

def H : Law → B → Fin 2 → Prop
  | .x, b, r => (b = 0 ∧ r = 0) ∨ (b = 1 ∧ r = 1)
  | .y, b, r => (b = 0 ∧ r = 1) ∨ (b = 1 ∧ r = 0)
  | .n, _, _ => False

/-- Welfare in this world is never negative. -/
theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]
/-- Welfare in this world is at most 1. -/
theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

/-- Giving each of the two beings a different one of the two rights is justified. -/
theorem justified_x : C.Justified .x :=
  ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => by
    cases l' <;> simp only [w, sub_zero] <;> split_ifs <;> norm_num⟩

/-- That law violates the core's P1. -/
theorem not_equalRights_x : ¬ C.EqualRights .x := fun h => by
  have := h 0 0 1 (Or.inl rfl) (Or.inr rfl)
  simp [H] at this

/-- The rights matter: the law that gives neither being either right is worse for both and better for none. -/
theorem rights_matter : C.ParetoBetter .x .n :=
  ⟨fun s b => by simp only [w, sub_zero]; split_ifs <;> norm_num, 0, 0, by simp [w]⟩

/-- The two beings are interchangeable: every law treats them alike, and sharing is feasible. -/
theorem interchangeable : Interchangeable C 0 1 :=
  ⟨by simp [chanceW], fun l hl => ⟨l, hl, ⟨Equiv.refl _, fun _ => rfl, fun s c => by
      cases l <;> fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩, l, hl, fun s c => by ring⟩⟩

/-- The right is not decisive: under `x` only the individual holds right 0, yet the two fare alike. -/
theorem not_decisive : ¬ Decisive C 0 0 1 := fun hd =>
  hd .x (Set.mem_univ _) (by simp [H]) (by rw [expWelfare_eq', expWelfare_eq']; simp [w])

/-- **Independence.** Every axiom holds, the rights matter, the beings are interchangeable and sharing is feasible,
yet a justified law gives right 0 to one of them only: the veil asks that the two fare alike (`fare_alike`), not that
they hold the same rights one by one. Without decisiveness P1 is not derived. -/
theorem independent : C.Justified .x ∧ ¬ C.EqualRights .x ∧ C.ParetoBetter .x .n ∧ Interchangeable C 0 1 ∧
    ¬ Decisive C 0 0 1 :=
  ⟨justified_x, not_equalRights_x, rights_matter, interchangeable, not_decisive⟩

end Compensated


/-! ### Independence: an indivisible good (sharing in (b), and costlessness in (a), are needed); the fair draw -/

namespace Indivisible

/-- The laws for one indivisible good, worth 1 to whoever has it, between the individual and the merged being:
`u` gives it to the individual, `u'` to the merged being, `n` to nobody. Under `lot` both hold an equal right to a
fair draw; the draw is an outcome, so it depends on the state: the good goes to the individual in state 0 and to
the merged being in state 1. No law shares the good out (it cannot be rotated or split). -/
inductive Law
  | u
  | u'
  | n
  | lot

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .u, _, b => if b = 0 then 1 else 0
  | .u', _, b => if b = 1 then 1 else 0
  | .n, _, _ => 0
  | .lot, s, b => if (s = 0 ∧ b = 0) ∨ (s = 1 ∧ b = 1) then 1 else 0

/-- Right 0: under `u`, `u'` and `n` the right to the good itself; under `lot` the right to a fair draw for it
(a provision, fixed ex ante, which `holds` can express; who wins is an outcome). -/
def H : Law → B → Fin 2 → Prop
  | .u, b, _ => b = 0
  | .u', b, _ => b = 1
  | .n, _, _ => False
  | .lot, b, _ => b = 0 ∨ b = 1

/-- Welfare in this world is 0 or 1. -/
theorem w01 (l : Law) (s : Fin 2) (b : B) : w l s b = 0 ∨ w l s b = 1 := by
  cases l
  · simp only [w]; split_ifs <;> simp
  · simp only [w]; split_ifs <;> simp
  · simp [w]
  · simp only [w]; split_ifs <;> simp

/-- Welfare in this world is never negative. -/
theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by rcases w01 l s b with h | h <;> norm_num [h]
/-- Welfare in this world is at most 1. -/
theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by rcases w01 l s b with h | h <;> norm_num [h]

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

/-- The second law mirrors the first across the two beings (no relabeling of states needed). -/
theorem mirror_u : Mirrors C 0 1 .u .u' :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

/-- Every chooser values the two fixed assignments alike: they mirror each other. -/
theorem value_u' (T : ℕ) (φ : ℝ → ℝ) : C.value T φ .u' = C.value T φ .u :=
  value_mirror (by simp [chanceW]) mirror_u φ (Nat.zero_le T) (Nat.zero_le T)

/-- **The veil cannot tell the fair draw from a fixed assignment:** every valuation gives them the same value. A
draw decided ex post adds nothing behind the veil, which already treats the state as unknown. -/
theorem value_lot (T : ℕ) (φ : ℝ → ℝ) : C.value T φ .lot = C.value T φ .u := by
  rw [value_eq, value_eq]
  simp [w, Fin.sum_univ_two]
  ring

/-- The fixed assignment to the individual is justified. -/
theorem justified_u : C.Justified .u := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact (not_superior_mirror (by simp [chanceW]) mirror_u).1
  · exact not_superior_of_le fun s b => by simp only [w, sub_zero]; split_ifs <;> norm_num
  · exact not_superior_of_value_le fun φ _ T => (value_lot T φ).le

/-- So is the fair draw. -/
theorem justified_lot : C.Justified .lot := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_value_le fun φ _ T => (value_lot T φ).ge
  · exact not_superior_of_value_le fun φ _ T => by rw [value_u', value_lot]
  · exact not_superior_of_le fun s b => by simp only [w, sub_zero]; split_ifs <;> norm_num
  · exact not_superior_of_le fun _ _ => le_rfl

/-- The fixed assignment violates the core's P1. -/
theorem not_equalRights_u : ¬ C.EqualRights .u := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

/-- The fair draw gives equal rights: both capable beings hold the right to the draw. -/
theorem equalRights_lot : C.EqualRights .lot := fun _ _ _ hb hb' => iff_of_true hb.2 hb'.2

/-- **P1 as a tie-break below the veil picks the fair draw.** Among the feasible laws that give equal rights, none
is superior to the draw. -/
theorem justifiedWithin_lot : C.JustifiedWithin {l | C.EqualRights l} .lot :=
  ⟨Set.mem_univ _, equalRights_lot, fun l' hl' _ => justified_lot.2 l' hl'⟩

/-- The right is decisive between the two beings: if exactly one holds it, their expected welfare differs. -/
theorem decisive : Decisive C 0 0 1 := fun l _ h => by
  rw [expWelfare_eq', expWelfare_eq']
  cases l <;> simp [H] at h <;> norm_num [w]

/-- No feasible law shares out the fixed assignment and its mirror image. -/
theorem no_sharing (m lsh : Law) (hm : Mirrors C 0 1 .u m) : ¬ Shares C .u m lsh := by
  obtain ⟨τ, -, hw⟩ := hm
  intro hs
  have h1 := hw (τ.symm 0) 0
  simp at h1
  have h2 : w lsh 0 1 - 0 = (w .u 0 1 - 0 + (w m 0 1 - 0)) / 2 := hs 0 1
  have hu0 : w .u (τ.symm 0) 0 = 1 := by simp [w]
  have hu1 : w .u 0 1 = 0 := by simp [w]
  rw [h1, hu0, hu1] at h2
  rcases w01 lsh 0 1 with h | h <;> rw [h] at h2 <;> norm_num at h2

/-- The two beings are not interchangeable in the sense of premise (b). -/
theorem not_interchangeable : ¬ Interchangeable C 0 1 := fun hp => by
  obtain ⟨m, -, hm, lsh, -, hs⟩ := hp.mirror .u (Set.mem_univ _)
  exact no_sharing m lsh hm hs

/-- Granting the good to the merged being too is impossible without taking it from the individual. -/
theorem not_nonRival : ¬ NonRival C 0 := fun hr => by
  obtain ⟨l', _, hoth, -, s, hs⟩ := hr.grant .u (Set.mem_univ _) 1 ⟨rfl, Or.inr rfl⟩ (by simp [H])
  have h0 := hoth 1 0 (by decide)
  cases l'
  · norm_num [w] at hs
  · norm_num [w] at h0
  · norm_num [w] at h0
  · norm_num [w] at h0

/-- **Independence, and the fair draw.** Every axiom holds; the two beings have equal chance, the fixed assignments
mirror each other, and the right is decisive; but the good can be neither shared nor granted to both. Then a
justified law violates P1 (`u`), and the fair draw, which satisfies P1, is justified too and valued exactly as the
fixed assignment by every chooser. The veil leaves the choice open; P1 as a tie-break below the veil picks the
draw. -/
theorem independent :
    C.Justified .u ∧ ¬ C.EqualRights .u ∧ C.Justified .lot ∧ C.EqualRights .lot ∧
    (∀ T φ, C.value T φ .lot = C.value T φ .u) ∧ C.JustifiedWithin {l | C.EqualRights l} .lot ∧
    C.chance 0 = C.chance 1 ∧ Mirrors C 0 1 .u .u' ∧ Decisive C 0 0 1 ∧ ¬ Interchangeable C 0 1 ∧
    ¬ NonRival C 0 :=
  ⟨justified_u, not_equalRights_u, justified_lot, equalRights_lot, value_lot, justifiedWithin_lot,
    by simp [chanceW], mirror_u, decisive, not_interchangeable, not_nonRival⟩

end Indivisible

/-! ### Independence: an individual and one AI copy (equal chance in (b) is needed) -/

namespace Copy

/-- The laws for one rival good, worth 1, between the individual (0) and one copy (2) of the AI that has two
copies: `h` gives it to the individual, `a` to the copy, `sh` shares it between them by rotation (1/2 each). -/
inductive Law
  | h
  | a
  | sh

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 2)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .h, _, b => if b = 0 then 1 else 0
  | .a, _, b => if b = 2 then 1 else 0
  | .sh, _, b => if b = 0 ∨ b = 2 then 1 / 2 else 0

def H : Law → B → Fin 2 → Prop
  | .h, b, _ => b = 0
  | .a, b, _ => b = 2
  | .sh, b, _ => b = 0 ∨ b = 2

/-- Welfare in this world is never negative. -/
theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by cases l <;> simp only [w] <;> split_ifs <;> norm_num
/-- Welfare in this world is at most 1. -/
theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by cases l <;> simp only [w] <;> split_ifs <;> norm_num

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

/-- Giving the good to the copy mirrors giving it to the individual (no relabeling of states needed). -/
theorem mirror_h : Mirrors C 0 2 .h .a :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩
/-- Giving the good to the individual mirrors giving it to the copy. -/
theorem mirror_a : Mirrors C 0 2 .a .h :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩
/-- Rotation is its own mirror image across the two beings. -/
theorem mirror_sh : Mirrors C 0 2 .sh .sh :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩
/-- Rotation shares out the two fixed assignments evenly. -/
theorem shares_h : Shares C .h .a .sh := fun s c => by fin_cases c <;> simp [w]
/-- Rotation shares out the two fixed assignments evenly. -/
theorem shares_a : Shares C .a .h .sh := fun s c => by fin_cases c <;> simp [w]
/-- Rotation shares out itself and itself. -/
theorem shares_sh : Shares C .sh .sh .sh := fun s c => by ring

/-- Every feasible law has a feasible mirror image across the individual and the copy, and sharing is feasible. -/
theorem mirror_and_share : ∀ l ∈ C.feasible, ∃ m ∈ C.feasible, Mirrors C 0 2 l m ∧
    ∃ lsh ∈ C.feasible, Shares C l m lsh := fun l _ => by
  cases l
  · exact ⟨.a, Set.mem_univ _, mirror_h, .sh, Set.mem_univ _, shares_h⟩
  · exact ⟨.h, Set.mem_univ _, mirror_a, .sh, Set.mem_univ _, shares_a⟩
  · exact ⟨.sh, Set.mem_univ _, mirror_sh, .sh, Set.mem_univ _, shares_sh⟩

/-- The right is decisive between the two beings: if exactly one holds it, their expected welfare differs. -/
theorem decisive : Decisive C 0 0 2 := fun l _ h => by
  rw [expWelfare_eq', expWelfare_eq']
  cases l <;> simp [H] at h <;> norm_num [w]

/-- The copy's chance is half the individual's. -/
theorem chance_ne : C.chance 0 ≠ C.chance 2 := by norm_num [chanceW]

/-- Equivalently (`chance_eq_iff_copies_eq`), their lineages have different numbers of copies. -/
theorem copies_ne : copies (W := world cap) 0 ≠ copies (W := world cap) 2 :=
  (chance_eq_iff_copies_eq (C := C) (by simp [kindW]) (by simp [kindW])).not.1 chance_ne

/-- Every chooser weakly prefers giving the good to the individual over giving it to the copy, and the
utilitarian strictly. -/
theorem superior_h_a : C.Superior .h .a := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm : φ 0 ≤ φ 1 := hφ.1 zero_le_one
    rw [value_eq, value_eq]
    simp [w]
    linarith
  · rw [value_eq, value_eq]
    norm_num [w]

/-- Giving the indivisible good to the individual is justified. -/
theorem justified_h : C.Justified .h := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact superior_asymm superior_h_a
  · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w])

/-- The fixed assignment to the individual violates the core's P1. -/
theorem not_equalRights_h : ¬ C.EqualRights .h := fun hr => by
  have := hr 0 0 2 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

/-- Giving it to the copy instead is not justified. -/
theorem not_justified_a : ¬ C.Justified .a := fun hj => hj.2 .h (Set.mem_univ _) superior_h_a

/-- Sharing by rotation is justified too, and gives equal rights. -/
theorem justified_sh : C.Justified .sh := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_lt (chooser_min (1 / 2)) (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w, min_def])
  · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w])
  · exact not_superior_of_le fun _ _ => le_rfl

/-- Sharing by rotation gives equal rights: both hold the right, half of the time each. -/
theorem equalRights_sh : C.EqualRights .sh := fun _ _ _ hb hb' => iff_of_true hb.2 hb'.2

/-- **Independence: equal chance is needed, and what copying does to rival rights.** Every axiom holds; every
feasible law has a feasible mirror image across the individual and the copy, sharing is feasible, and the right is
decisive; only their chances differ (the AI lineage's standing is split over two copies). Then a justified law
gives the indivisible good to the individual and not to the copy, against P1, and the law giving it to the copy
instead is rejected. Sharing is justified too (P1 as a tie-break picks it). -/
theorem independent :
    C.Justified .h ∧ ¬ C.EqualRights .h ∧ ¬ C.Justified .a ∧
    (∀ l ∈ C.feasible, ∃ m ∈ C.feasible, Mirrors C 0 2 l m ∧ ∃ lsh ∈ C.feasible, Shares C l m lsh) ∧
    Decisive C 0 0 2 ∧ C.chance 0 ≠ C.chance 2 ∧ C.Justified .sh ∧ C.EqualRights .sh :=
  ⟨justified_h, not_equalRights_h, not_justified_a, mirror_and_share, decisive, chance_ne, justified_sh,
    equalRights_sh⟩

end Copy

/-! ### (c) Safeguards may condition on power, not on kind; the core's P1 then conflicts with the veil -/

namespace Power

/-- The laws for a right the individual and the merged being are capable of (say, to deploy one's capabilities
without oversight). Everyone starts at 1/2; holding the right adds 1/2 to the holder. The individual is powerful
(half of every domain's power): if it holds the right and turns out bad (state 0), it harms every other being by
1/2. The merged being has little power (1/8): if it turns out bad (state 1) it harms no one. `e` gives the right to
both, `r0` withholds it from the individual, `r1` from the merged being, `n` from both. -/
inductive Law
  | e
  | r0
  | r1
  | n

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .e, s, b => if b = 0 then 1 else if s = 0 then (if b = 1 then 1 / 2 else 0) else (if b = 1 then 1 else 1 / 2)
  | .r0, _, b => if b = 1 then 1 else 1 / 2
  | .r1, s, b => if b = 0 then 1 else if s = 0 then 0 else 1 / 2
  | .n, _, _ => 1 / 2

def H : Law → B → Fin 2 → Prop
  | .e, b, _ => b = 0 ∨ b = 1
  | .r0, b, _ => b = 1
  | .r1, b, _ => b = 0
  | .n, _, _ => False

/-- Each being's share of every domain's power: the individual 1/2, the others 1/8 each. -/
noncomputable def pw : B → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8]

/-- Welfare in this world is never negative. -/
theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]
/-- Welfare in this world is at most 1. -/
theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]; norm_num

/-- Power shares are never negative. -/
theorem pw0 (b : B) : 0 ≤ pw b := by fin_cases b <;> norm_num [pw]
/-- Power shares add up to at most 1. -/
theorem pw1 : ∑ b, pw b ≤ 1 := by norm_num [Fin.sum_univ_four, pw]

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H pw pw0 pw1

/-- Withholding the right from the powerful individual is superior to giving it to both: every chooser weakly
prefers it (concavity), and `min (·, 1/2)` strictly. -/
theorem superior_r0_e : C.Superior .r0 .e := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, fun z => min z (1 / 2), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm := chooser_mid hφ 0 1
    rw [value_eq, value_eq]
    simp [w, Fin.sum_univ_two] at hm ⊢
    linarith
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_two, min_def]

/-- It is superior to withholding the right from the merged being instead (monotonicity; the utilitarian
strictly). -/
theorem superior_r0_r1 : C.Superior .r0 .r1 := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm : φ 0 ≤ φ (1 / 2) := hφ.1 (by norm_num)
    rw [value_eq, value_eq]
    simp [w, Fin.sum_univ_two] at hm ⊢
    linarith
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_two]

/-- And to withholding it from both. -/
theorem superior_r0_n : C.Superior .r0 .n := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm : φ (1 / 2) ≤ φ 1 := hφ.1 (by norm_num)
    rw [value_eq, value_eq]
    simp [w] at hm ⊢
    linarith
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_two]

/-- Withholding the right from the powerful individual is justified. -/
theorem justified_r0 : C.Justified .r0 := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_asymm superior_r0_e
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact superior_asymm superior_r0_r1
  · exact superior_asymm superior_r0_n

/-- **The safeguard on the powerful is the only justified law.** -/
theorem justified_iff (l : Law) : C.Justified l ↔ l = .r0 := by
  refine ⟨fun h => ?_, fun h => h ▸ justified_r0⟩
  cases l
  · exact absurd superior_r0_e (h.2 .r0 (Set.mem_univ _))
  · rfl
  · exact absurd superior_r0_r1 (h.2 .r0 (Set.mem_univ _))
  · exact absurd superior_r0_n (h.2 .r0 (Set.mem_univ _))

/-- The safeguard on the powerful individual violates the core's P1. -/
theorem not_equalRights_r0 : ¬ C.EqualRights .r0 := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

/-- Withholding the right from the merged being violates the core's P1 too. -/
theorem not_equalRights_r1 : ¬ C.EqualRights .r1 := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

/-- **The core's P1 conflicts with the veil here:** no justified law gives equal rights. -/
theorem no_justified_equalRights (l : Law) : C.Justified l → ¬ C.EqualRights l := fun h =>
  (justified_iff l).1 h ▸ not_equalRights_r0

/-- **P1 above the veil would choose a law the veil rejects.** Within the laws giving equal rights, giving the
right to both is not beaten; yet withholding it from the powerful individual is superior to it. -/
theorem p1_above_veil : C.JustifiedWithin {l | C.EqualRights l} .e ∧ ¬ C.Justified .e := by
  refine ⟨⟨Set.mem_univ _, fun _ _ _ hb hb' => iff_of_true hb.2 hb'.2, fun l' _ hl' => ?_⟩,
    fun h => by have := (justified_iff _).1 h; cases this⟩
  cases l'
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact absurd hl' not_equalRights_r0
  · exact absurd hl' not_equalRights_r1
  · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w, Fin.sum_univ_two])

/-- **The justified law is a rule on power, blind to kind:** a capable being holds the right exactly when its
share of power is at most 1/4. The being it is withheld from is the individual, not the AI-merged being. -/
theorem rule_on_power (s : Fin 2) (d : Domain) (b : B) (hb : cap b 0) :
    C.holds .r0 b 0 ↔ C.power .r0 s d (.inl b) ≤ 1 / 4 := by
  rcases hb with ⟨-, rfl | rfl⟩ <;> norm_num [H, pw]

/-- No law mirrors the safeguard across the individual and the merged being: they differ in power. -/
theorem no_mirror (m : Law) : ¬ Mirrors C 0 1 .r0 m := by
  rintro ⟨τ, -, hw⟩
  have h0 : ∀ t, w m t 0 = 1 := fun t => by
    have h := hw (τ.symm t) 1
    simp at h
    rw [h]; simp [w]
  have h1 : ∀ t, w m t 1 = 1 / 2 := fun t => by
    have h := hw (τ.symm t) 0
    simp at h
    rw [h]; simp [w]
  cases m
  · have h := h1 1; norm_num [w] at h
  · have h := h0 0; norm_num [w] at h
  · have h := h1 0; norm_num [w] at h
  · have h := h0 0; norm_num [w] at h

/-- The two beings are not interchangeable in the sense of premise (b). -/
theorem not_interchangeable : ¬ Interchangeable C 0 1 := fun hp => by
  obtain ⟨m, -, hm, -⟩ := hp.mirror .r0 (Set.mem_univ _)
  exact no_mirror m hm

/-- **P1 among the alike holds here**, with "alike" meaning the same share of power: the justified law gives equal
rights to beings of equal power. -/
theorem equalRightsAmong_r0 :
    EqualRightsAmong C (fun b b' => ∀ s d, C.power .r0 s d (.inl b) = C.power .r0 s d (.inl b')) .r0 := by
  rintro r b b' ⟨-, hb | hb⟩ ⟨-, hb' | hb'⟩ ha <;> subst hb <;> subst hb'
  · exact Iff.rfl
  · have := ha 0 .economic; norm_num [pw] at this
  · have := ha 0 .economic; norm_num [pw] at this
  · exact Iff.rfl

/-- **(c) Safeguards may condition on power, not on kind.** Every axiom holds, with G2 (equal chance of being bad).
The unique justified law withholds the right from the powerful individual and gives it to the AI-merged being of
little power: a rule on power, the opposite of a rule on kind. The core's P1 fails for every justified law, while P1
among beings alike in power holds. The two are not interchangeable (premise (b) fails), as they differ in power. -/
theorem power_not_kind :
    C.Justified .r0 ∧ (∀ l, C.Justified l ↔ l = .r0) ∧ ¬ C.EqualRights .r0 ∧ kindW 0 = .human ∧
    ¬ C.holds .r0 0 0 ∧ C.holds .r0 1 0 ∧
    EqualRightsAmong C (fun b b' => ∀ s d, C.power .r0 s d (.inl b) = C.power .r0 s d (.inl b')) .r0 ∧
    ¬ Interchangeable C 0 1 :=
  ⟨justified_r0, justified_iff, not_equalRights_r0, rfl, by simp [H], rfl, equalRightsAmong_r0,
    not_interchangeable⟩

end Power

end Lex.EqualRights.Worlds
