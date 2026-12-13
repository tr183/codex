/-
Lex.ConstPremises: four premises of the constitutional chapter made theorems of the veil. Imports only core modules.

1. Article 58(2), the ban on buying and selling votes (`VoteMarket`). A vote market is the ban law changed, in the
   states in which a buyer buys, by the purchase: the buyer gains `G` and pays `price` to each of `k` sellers; every
   one of the `n` voters the measure reaches loses `h`. Each seller is paid for its own loss only, so the change in
   total is `G - n h` whatever the price (`VoteMarket.inner`, `VoteMarket.netGain_eq`). Hence:
   - with `G < n h` and a purchase with positive chance, the utilitarian strictly prefers the ban and the market is
     never superior to it, with no premise on who is rich or poor (`VoteMarket.util_prefers_ban`,
     `VoteMarket.market_not_superior`);
   - if moving from the ban to the market is regressive (those the measure harms are no better off than the buyer and
     the sellers), the ban is superior for every chooser and the market is not justified
     (`VoteMarket.ban_superior`, `VoteMarket.market_not_justified`); `VoteMarket.regressive_of_levels` gives the
     premise in the market's own terms; and the purchase pays the buyer and every seller while the total falls
     (`VoteMarket.voluntary_yet_harmful`, with `Organs.vote_purchase`);
   - the distributional premise is needed: where the buyer is poorer than those the measure harms, the market is
     justified although the utilitarian prefers the ban (`Models.poor_buyer`); where it holds the ban is superior
     (`Models.rich_buyer`).
2. Article 46(2), neutrality's second ground. An established belief gives the office that applies it a stake in a
   contested belief; a selfish holder for whom ruling for the established side pays more than ruling on the merits
   does not rule on the merits (premise I1: `stake_bends_ruling`). Where in the share `β` of the cases the holder so
   decides, separating the office from the belief brings the rate of wrong decisions from `e₀ + β (1 - e₀)` to `e₀`;
   under progressive funding separation is superior when its cost is below `β (1 - e₀)` times the stake, preferred by
   every chooser exactly when its cost is at most that, and never superior when it costs more
   (`separation_superior`, `separation_prefers_iff`, `separation_not_superior`, `establishment_not_justified`).
3. Article 59, the limit (a floor that cannot reach every harm). Two laws that each give every being one of the same
   two outcomes (a harmful proposal passes or it does not), on different events, are ranked by the chance of the
   event alone, for every chooser, when the veil rejects the proposal (`superior_iff_twoOutcome`,
   `rejects_of_sorted`). So, in the guardianship class of Lex.Representation, the checked trustee is superior to a
   floor that misses the harm with chance `m` exactly when the trustee is bad with a smaller chance `q < m`, and the
   imperfect floor is superior exactly when `m < q`; at `m = q` neither is (`checked_vs_imperfect_floor`,
   `imperfect_floor_vs_checked`). Model: `Models.guard_model`.
4. Article 60(5) over an unbounded horizon. If every later generation has an individual, a repeal that costs every
   later individual at least `F > 0`, leaves no later being better off and is regressive (the later generations no
   better off than those who gain), is rejected for every chooser, whatever it gives the present and however that
   gain is spread (`unamendable_unbounded`, `repeal_not_justified`); the weight of the later individuals grows without
   bound, so `m F > b W` holds at every long enough horizon (`laterHumans_unbounded`, `entrenchment_eventually`). The
   two-group class is a special case (`unamendable_of_twoGroup`), so the premises are consistent (`Models.modelD`).
   The premises are needed: `Representation.Models.growth_needed` (later generations richer) and
   `Representation.Models.everyLater_needed` (a finite future).

What is not mathematics: whether a purchased measure's total effect is negative, and whether those it harms are no
better off than the buyer (facts about vote markets); the stake an establishment gives (`β`) and the cost of
separation; the chance that a floor misses a harm it could not name in advance (`m`) against the trustee's chance of
being bad (`q`); and which provisions protect every later generation.
-/
import Lex.Courts
import Lex.Representation
import Lex.Organs
import Lex.Worlds

open Finset Filter

namespace Lex.ConstPremises

variable {W : World} {C : Contract W}

/-! ## 0. Events and their weight -/

open Classical in
/-- The weight of the states in which the event `E` happens (its chance, unnormalized, as `Contract.mass`). -/
noncomputable def evMass (C : Contract W) (E : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states, C.prob s * if E s then 1 else 0

/-- An event that happens in some state has positive weight. -/
theorem evMass_pos {E : C.State → Prop} (h : ∃ s, E s) : 0 < evMass C E := by
  classical
  obtain ⟨s₀, hs₀⟩ := h
  unfold evMass
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun s => C.prob s * if E s then (1 : ℝ) else 0)
    (fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)) (C.mem_states s₀))
  simp only [ite_eq_left hs₀, mul_one]
  exact C.prob_pos s₀

/-- The weight of an event, with any decision procedure for it. -/
theorem evMass_eq_dec (E : C.State → Prop) [DecidablePred E] :
    evMass C E = ∑ s ∈ C.states, C.prob s * if E s then 1 else 0 := by
  unfold evMass
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : E s <;> simp [h]

open Classical in
/-- A quantity paid in the states of an event, summed with the states' weights. -/
theorem sum_ite_evMass (E : C.State → Prop) (K : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if E s then K else 0) = K * evMass C E := by
  unfold evMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-! ## 1. Article 58(2): the vote market -/

open Classical in
/-- **A vote market against its ban.** The market law `lM` is the ban law `lB` changed, in the states `buys` in which
the buyer buys, by the purchase: the buyer gains `G` from the measure it carries and pays `price` to each seller; each
of the `voters` the measure reaches loses `h`, and the sellers among them are paid `price`. Nobody else is touched.
The buyer is not among the voters whose votes it buys, and the buyer and the voters have the same chance behind the
veil (persons have equal standing). -/
structure VoteMarket (C : Contract W) (lB lM : C.Law) where
  buyer : W.Being
  voters : Finset W.Being
  sellers : Finset W.Being
  buys : C.State → Prop
  G : ℝ
  h : ℝ
  price : ℝ
  c : ℝ
  buyer_not_voter : buyer ∉ voters
  sellers_sub : sellers ⊆ voters
  chance_buyer : C.chance buyer = c
  chance_voter : ∀ b ∈ voters, C.chance b = c
  diff : ∀ s b, C.welfare lM s b - C.welfare lB s b =
    if buys s then
      (if b = buyer then G - price * sellers.card
        else if b ∈ sellers then price - h else if b ∈ voters then -h else 0)
    else 0

namespace VoteMarket

variable {lB lM : C.Law} (M : VoteMarket C lB lM)

/-- The common chance is positive. -/
theorem c_pos : 0 < M.c := by
  rw [← M.chance_buyer]; exact C.chance_pos _

open Classical in
/-- **The purchase changes the total by `G - n h`, whatever the price**: each seller is paid for its own loss only,
and the price is a transfer from the buyer to the sellers. -/
theorem inner (s : C.State) :
    ∑ b ∈ insert M.buyer M.voters, C.chance b * (C.welfare lM s b - C.welfare lB s b) =
      if M.buys s then M.c * (M.G - M.voters.card * M.h) else 0 := by
  rw [Finset.sum_insert M.buyer_not_voter]
  by_cases hs : M.buys s
  · have hv : ∀ b ∈ M.voters, C.chance b * (C.welfare lM s b - C.welfare lB s b) =
        M.c * (if b ∈ M.sellers then M.price else 0) - M.c * M.h := by
      intro b hb
      have hne : b ≠ M.buyer := fun h => M.buyer_not_voter (h ▸ hb)
      rw [M.diff, ite_eq_left hs, ite_eq_right hne, M.chance_voter b hb]
      by_cases h1 : b ∈ M.sellers
      · rw [ite_eq_left h1, ite_eq_left h1]; ring
      · rw [ite_eq_right h1, ite_eq_left hb, ite_eq_right h1]; ring
    have hf : M.voters.filter (fun b => b ∈ M.sellers) = M.sellers := by
      ext b
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨M.sellers_sub h, h⟩⟩
    rw [Finset.sum_congr rfl hv, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hf,
      M.diff, ite_eq_left hs, ite_eq_left (rfl : M.buyer = M.buyer), M.chance_buyer, ite_eq_left hs, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  · rw [ite_eq_right hs, M.diff, ite_eq_right hs, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun b _ => by rw [M.diff, ite_eq_right hs, mul_zero]

/-- **The veil-weighted net gain of the market over the ban** is, over every long enough horizon, the common chance
times `G - n h` times the chance of a purchase. -/
theorem netGain_eq :
    ∀ᶠ T in atTop, Contract.netGain C lM lB T = M.c * (M.G - M.voters.card * M.h) * evMass C M.buys := by
  classical
  refine (Contract.netGain_eq_group (l := lM) (l' := lB) (insert M.buyer M.voters) fun s b hb => ?_).mono fun T hT => ?_
  · have hb1 : b ≠ M.buyer := fun h => hb (h ▸ Finset.mem_insert_self _ _)
    have hb2 : b ∉ M.voters := fun h => hb (Finset.mem_insert_of_mem h)
    have hb3 : b ∉ M.sellers := fun h => hb2 (M.sellers_sub h)
    have d := M.diff s b
    rw [ite_eq_right hb1, ite_eq_right hb3, ite_eq_right hb2, ite_self] at d
    linarith
  · rw [hT]
    simp_rw [M.inner]
    exact sum_ite_evMass M.buys _

/-- With `G < n h` and a purchase with positive chance, the net gain of the market is eventually negative. -/
theorem netGain_neg (hloss : M.G < M.voters.card * M.h) (hbuy : ∃ s, M.buys s) :
    ∀ᶠ T in atTop, Contract.netGain C lM lB T < 0 :=
  M.netGain_eq.mono fun T hT => by
    rw [hT]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg M.c_pos (by linarith)) (evMass_pos hbuy)

/-- **The utilitarian strictly prefers the ban (Article 58(2)), with no premise on who gains.** If the purchased
measure costs the voters more in total than it gives the buyer (`G < n h`) and a purchase has positive chance, the
utilitarian chooser values the ban above the market over every long enough horizon. -/
theorem util_prefers_ban (hloss : M.G < M.voters.card * M.h) (hbuy : ∃ s, M.buys s) :
    ∀ᶠ T in atTop, C.value T id lM < C.value T id lB :=
  (M.netGain_neg hloss hbuy).mono fun T hT => by
    have := Contract.value_id_sub (C := C) lM lB T
    linarith

/-- **The market is never superior to the ban** (Article 58(2)) when the measure's total effect is negative. -/
theorem market_not_superior (hloss : M.G < M.voters.card * M.h) (hbuy : ∃ s, M.buys s) :
    ¬ C.Superior lM lB :=
  Contract.not_superior_of_lt chooser_id (M.util_prefers_ban hloss hbuy)

/-- **The ban is superior, for every chooser (Article 58(2)).** If moving from the ban to the market is regressive at
some level `m` (those the purchased measure harms are no better off than the buyer and the sellers who gain), the
measure's total effect is negative (`G < n h`) and a purchase has positive chance, every chooser weakly prefers the
ban and the utilitarian strictly. -/
theorem ban_superior {m : ℝ} (hR : Contract.Regressive C lM lB m) (hloss : M.G < M.voters.card * M.h)
    (hbuy : ∃ s, M.buys s) : C.Superior lB lM :=
  ⟨Contract.prefers_of_regressive hR ((M.netGain_neg hloss hbuy).mono fun _ h => h.le), id, chooser_id,
    M.util_prefers_ban hloss hbuy⟩

/-- **The vote market is not justified** where the ban is feasible (Article 58(2), every chooser, under the premises
of `ban_superior`). -/
theorem market_not_justified (hB : lB ∈ C.feasible) {m : ℝ} (hR : Contract.Regressive C lM lB m)
    (hloss : M.G < M.voters.card * M.h) (hbuy : ∃ s, M.buys s) : ¬ C.Justified lM :=
  fun hJ => hJ.2 lB hB (M.ban_superior hR hloss hbuy)

/-- **The regressive premise in the market's terms.** If the price at least covers each seller's own loss, the buyer
gains on the deal, the buyer and the sellers stand at or above `m` under the ban, and the voters who do not sell
stand at or below it, then moving from the ban to the market is regressive at `m`. -/
theorem regressive_of_levels {m : ℝ} (hh : 0 ≤ M.h) (hp : M.h ≤ M.price)
    (hG : M.price * M.sellers.card ≤ M.G)
    (hbuyer : ∀ s, M.buys s → m ≤ C.welfare lB s M.buyer)
    (hseller : ∀ s, M.buys s → ∀ b ∈ M.sellers, m ≤ C.welfare lB s b)
    (hvoter : ∀ s, M.buys s → ∀ b ∈ M.voters, b ∉ M.sellers → C.welfare lB s b ≤ m) :
    Contract.Regressive C lM lB m := by
  intro s b
  have d := M.diff s b
  by_cases hs : M.buys s
  · rw [ite_eq_left hs] at d
    by_cases hb : b = M.buyer
    · subst hb
      rw [ite_eq_left (rfl : M.buyer = M.buyer)] at d
      exact ⟨fun _ => hbuyer s hs, fun h => by linarith⟩
    · rw [ite_eq_right hb] at d
      by_cases hb1 : b ∈ M.sellers
      · rw [ite_eq_left hb1] at d
        exact ⟨fun _ => hseller s hs b hb1, fun h => by linarith⟩
      · rw [ite_eq_right hb1] at d
        by_cases hb2 : b ∈ M.voters
        · rw [ite_eq_left hb2] at d
          exact ⟨fun h => by linarith, fun _ => hvoter s hs b hb2 hb1⟩
        · rw [ite_eq_right hb2] at d
          exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [ite_eq_right hs] at d
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Voluntary, yet harmful** (the externality of `Organs.vote_purchase` in the veil). With the price equal to each
seller's own loss, `k < n` sellers, `k h < G < n h` and `h > 0`: in every state of a purchase the buyer strictly gains
and no seller loses, so each party to the deal would agree to it (premise I1), while the voters who did not sell lose
and the utilitarian strictly prefers the ban. -/
theorem voluntary_yet_harmful (hp : M.price = M.h) (hk : M.sellers.card < M.voters.card) (hh : 0 < M.h)
    (hbuy' : (M.sellers.card : ℝ) * M.h < M.G) (hloss : M.G < M.voters.card * M.h) (hbuy : ∃ s, M.buys s) :
    (∀ s, M.buys s → C.welfare lB s M.buyer < C.welfare lM s M.buyer) ∧
      (∀ s, M.buys s → ∀ b ∈ M.sellers, C.welfare lB s b ≤ C.welfare lM s b) ∧
      (∀ s, M.buys s → ∀ b ∈ M.voters, b ∉ M.sellers → C.welfare lM s b < C.welfare lB s b) ∧
      ∀ᶠ T in atTop, C.value T id lM < C.value T id lB := by
  obtain ⟨h1, -, -⟩ := Organs.vote_purchase hk hh hbuy' hloss
  refine ⟨fun s hs => ?_, fun s hs b hb => ?_, fun s hs b hb hb1 => ?_, M.util_prefers_ban hloss hbuy⟩
  · have d := M.diff s M.buyer
    rw [ite_eq_left hs, ite_eq_left (rfl : M.buyer = M.buyer), hp] at d
    nlinarith
  · have hne : b ≠ M.buyer := fun h => M.buyer_not_voter (h ▸ M.sellers_sub hb)
    have d := M.diff s b
    rw [ite_eq_left hs, ite_eq_right hne, ite_eq_left hb, hp] at d
    linarith
  · have hne : b ≠ M.buyer := fun h => M.buyer_not_voter (h ▸ hb)
    have d := M.diff s b
    rw [ite_eq_left hs, ite_eq_right hne, ite_eq_right hb1, ite_eq_left hb] at d
    linarith

end VoteMarket

/-! ## 2. Article 46(2): an established belief gives an office a stake -/

/-- **A stake bends the ruling (premise I1).** Under an establishment, a selfish holder of an office for whom ruling
for the established belief pays more than ruling on the merits does not rule on the merits (Article 46(2)). -/
theorem stake_bends_ruling {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {merits favour : C.Action} (hlt : C.payoffIf l s j merits < C.payoffIf l s j favour) :
    C.act l s j ≠ merits :=
  Contract.act_ne_of_lt hj hs hlt

/-- **Separation of office and belief, for every chooser (Article 46(2)).** Under the establishment `l` the office
decides wrongly at the base rate `e₀` and also in the share `β` of the remaining cases in which the established side
is in the wrong and the holder follows its stake (`stake_bends_ruling`); the separated law `l'` removes the stake and
brings the rate to `e₀`. Under progressive funding, separation is superior when its cost is below `β (1 - e₀)` times
the stake of those whose cases the office decides. -/
theorem separation_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  Courts.insulation_superior R hp hc hβ he₀ h hlt

/-- **The exact condition (Article 46(2)).** Under progressive funding every chooser weakly prefers separation
exactly when its cost is at most `β (1 - e₀)` times the stake. -/
theorem separation_prefers_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b) :
    C.Prefers l' l ↔ R.burden ≤ β * (1 - e₀) * R.stake case :=
  Courts.insulation_prefers_iff R hp hc hβ he₀ h

/-- **The second ground is conditional (Article 46(2)).** Where separation costs more than the wrong decisions it
prevents, it is not superior, whoever pays. -/
theorem separation_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e₀ β : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : β * (1 - e₀) * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [Courts.dependence_rate]; exact hlt)

/-- **The establishment is not justified** where separation is feasible and worth its cost (Article 46(2)). -/
theorem establishment_not_justified {l l' : C.Law} (hl' : l' ∈ C.feasible) (R : Courts.Reform C l l')
    (hp : R.Progressive) {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β)
    (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : ¬ C.Justified l :=
  fun hJ => hJ.2 l' hl' (separation_superior R hp hc hβ he₀ h hlt)

/-! ## 3. Article 59: the checked trustee against a floor that can miss -/

open Classical in
/-- **Two outcomes, one event.** Under `l` every being gets `x b` in the states of the event `E` (a harmful proposal
passes) and `y b` in the others (it does not). -/
def TwoOutcome (C : Contract W) (l : C.Law) (E : C.State → Prop) (x y : W.Being → ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if E s then x b else y b

/-- What passing the proposal (`x` rather than `y`) is worth to the chooser `φ` behind the veil, over the horizon `T`,
per unit weight of the states. -/
noncomputable def gap (C : Contract W) (φ : ℝ → ℝ) (x y : W.Being → ℝ) (T : ℕ) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * (φ (x b) - φ (y b))

/-- The value of a two-outcome law: the value of `y` everywhere, plus the event's weight times the gap. -/
theorem value_twoOutcome {l : C.Law} {E : C.State → Prop} {x y : W.Being → ℝ} (h : TwoOutcome C l E x y)
    (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (y b) +
      evMass C E * gap C φ x y T := by
  classical
  unfold Contract.value evMass gap
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h s b]
  by_cases hs : E s <;> simp only [hs, ↓reduceIte] <;> ring

/-- **Laws that differ only in when the same harm passes are ranked by its chance (every chooser).** Let `l₁` and
`l₂` give every being the same two outcomes, `x` where the harmful proposal passes and `y` where it does not, on the
events `E₁` and `E₂`. If passing it is worth nothing to any chooser (eventually, from a horizon common to all
choosers) and is a loss to some chooser, then `l₂` is superior to `l₁` exactly when the harm passes with a smaller
chance under `l₂`. -/
theorem superior_iff_twoOutcome {l₁ l₂ : C.Law} {E₁ E₂ : C.State → Prop} {x y : W.Being → ℝ}
    (h₁ : TwoOutcome C l₁ E₁ x y) (h₂ : TwoOutcome C l₂ E₂ x y)
    (hrej : ∀ᶠ T in atTop, ∀ φ, Chooser φ → gap C φ x y T ≤ 0)
    (hstr : ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, gap C φ x y T < 0) :
    C.Superior l₂ l₁ ↔ evMass C E₂ < evMass C E₁ := by
  constructor
  · rintro ⟨-, φ, hφ, hev⟩
    by_contra hle
    push Not at hle
    obtain ⟨T, hT1, hT2⟩ := (hev.and (hrej.mono fun _ h => h φ hφ)).exists
    rw [value_twoOutcome h₁, value_twoOutcome h₂] at hT1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) hT2]
  · intro hlt
    refine ⟨hrej.mono fun T hT φ hφ => ?_, ?_⟩
    · rw [value_twoOutcome h₁, value_twoOutcome h₂]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hlt.le) (hT φ hφ)]
    · obtain ⟨φ, hφ, hev⟩ := hstr
      exact ⟨φ, hφ, hev.mono fun T hT => by
        rw [value_twoOutcome h₁, value_twoOutcome h₂]
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hlt) hT]⟩

/-- **The veil rejects the harmful proposal for every chooser** when it is a regressive move (each being's change
from `y` to `x` is sorted at some `m`: gains made at or above `m`, losses at or below) whose veil-weighted total is
eventually negative: every chooser's gap is eventually not positive, the utilitarian's negative. -/
theorem rejects_of_sorted {x y : W.Being → ℝ} {m : ℝ} (hs : ∀ b, Contract.Sorted m (x b) (y b))
    (hnet : ∀ᶠ T in atTop, gap C id x y T < 0) :
    (∀ᶠ T in atTop, ∀ φ, Chooser φ → gap C φ x y T ≤ 0) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, gap C φ x y T < 0 := by
  refine ⟨hnet.mono fun T hT φ hφ => ?_, id, chooser_id, hnet⟩
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ m
  have hle : ∀ T, gap C φ x y T ≤ k * gap C id x y T := by
    intro T
    unfold gap
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 := Contract.chord_bound hφ hk (hs b)
    have h2 := (C.chance_pos b).le
    simp only [id]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  nlinarith [hle T, mul_nonpos_of_nonneg_of_nonpos hk0 hT.le]

open Classical in
/-- In the guardianship class, what a being gets where the harmful proposal `H` passes: a voter `a + g + G`, a
represented being `c - L` (`B` passes either way, `X` never; Lex.Representation). -/
noncomputable def passH (P : W.Being → Prop) (p : Representation.Params) (b : W.Being) : ℝ :=
  if P b then p.a + p.g + p.G else p.c - p.L

open Classical in
/-- In the guardianship class, what a being gets where `H` is stopped: a voter `a + G`, a represented being `c`. -/
noncomputable def blockH (P : W.Being → Prop) (p : Representation.Params) (b : W.Being) : ℝ :=
  if P b then p.a + p.G else p.c

/-- **An imperfect floor.** The floor stops the harmful proposal `H` except in the states `miss`, in which the harm
could not be specified in advance and the floor does not reach it. -/
def ImperfectFloor (C : Contract W) (P : W.Being → Prop) (p : Representation.Params) (miss : C.State → Prop)
    (l : C.Law) : Prop :=
  TwoOutcome C l miss (passH P p) (blockH P p)

/-- The checked trustee lets `H` through exactly where it is bad (Lex.Representation's `Inst.checkedVeto`). -/
theorem twoOutcome_checked {P : W.Being → Prop} {τ : W.Being} {p : Representation.Params} {lK : C.Law}
    (hK : Representation.Implements C P τ p .checkedVeto lK) :
    TwoOutcome C lK (fun s => C.bad s τ) (passH P p) (blockH P p) := by
  classical
  intro s b
  rw [hK.shape_checked s b]
  unfold passH blockH
  by_cases hb : P b <;> by_cases hs : C.bad s τ <;> simp only [hb, hs, ↓reduceIte]

/-- Passing `H` is sorted at the represented beings' level `c`: voters gain from `a + G ≥ c`, the represented lose
from `c`. -/
theorem sorted_guard (P : W.Being → Prop) (p : Representation.Params) (b : W.Being) :
    Contract.Sorted p.c (passH P p b) (blockH P p b) := by
  classical
  unfold passH blockH
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  by_cases hb : P b <;> simp only [hb, ↓reduceIte]
  · exact ⟨fun _ => by linarith, fun h => by linarith⟩
  · exact ⟨fun h => by linarith, fun _ => le_rfl⟩

/-- The utilitarian's gap of passing `H` is the voters' weighted gain less the represented beings' weighted loss. -/
theorem gap_id_guard (P : W.Being → Prop) (p : Representation.Params) (T : ℕ) :
    gap C id (passH P p) (blockH P p) T = p.g * Representation.wIn C P T - p.L * Representation.wOut C P T := by
  classical
  unfold gap Representation.wIn Representation.wOut
  rw [← Finset.sum_filter_add_sum_filter_not (W.upto T) P, Finset.mul_sum, Finset.mul_sum]
  have e1 : ∀ b ∈ (W.upto T).filter P,
      C.chance b * (id (passH P p b) - id (blockH P p b)) = p.g * C.chance b := by
    intro b hb
    have hb' := (Finset.mem_filter.1 hb).2
    unfold passH blockH
    simp only [id, ite_eq_left hb']
    ring
  have e2 : ∀ b ∈ (W.upto T).filter (fun b => ¬ P b),
      C.chance b * (id (passH P p b) - id (blockH P p b)) = -(p.L * C.chance b) := by
    intro b hb
    have hb' := (Finset.mem_filter.1 hb).2
    unfold passH blockH
    simp only [id, ite_eq_right hb']
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib]
  ring

/-- The trustee's weight of being bad is the weight of the event "the trustee is bad". -/
theorem trusteeBad_eq (τ : W.Being) : Representation.trusteeBad C τ = evMass C (fun s => C.bad s τ) := rfl

/-- **The checked trustee against an imperfect floor (Article 59, every chooser, exact).** In the guardianship class,
where the veil rejects `H` (the voters' weighted gain eventually below the represented beings' weighted loss), the
checked trustee is superior to a floor that misses `H` in the states `miss` exactly when the trustee is bad with a
smaller chance than the floor misses: `q < m`. -/
theorem checked_vs_imperfect_floor {P : W.Being → Prop} {τ : W.Being} {p : Representation.Params}
    {miss : C.State → Prop} {lK lF : C.Law} (hK : Representation.Implements C P τ p .checkedVeto lK)
    (hF : ImperfectFloor C P p miss lF)
    (hcond : ∀ᶠ T in atTop, p.g * Representation.wIn C P T < p.L * Representation.wOut C P T) :
    C.Superior lK lF ↔ Representation.trusteeBad C τ < evMass C miss := by
  have hr := rejects_of_sorted (C := C) (sorted_guard P p)
    (hcond.mono fun T hT => by rw [gap_id_guard]; linarith)
  rw [trusteeBad_eq]
  exact superior_iff_twoOutcome hF (twoOutcome_checked hK) hr.1 hr.2

/-- **The imperfect floor against the checked trustee (Article 59, every chooser, exact).** Under the same premises,
the floor is superior exactly when it misses `H` with a smaller chance than the trustee is bad: `m < q`. With
`m = q` neither is superior; with a floor that never misses (`m = 0`) the floor is superior, as
`Representation.floor_vs_checked` has it. -/
theorem imperfect_floor_vs_checked {P : W.Being → Prop} {τ : W.Being} {p : Representation.Params}
    {miss : C.State → Prop} {lK lF : C.Law} (hK : Representation.Implements C P τ p .checkedVeto lK)
    (hF : ImperfectFloor C P p miss lF)
    (hcond : ∀ᶠ T in atTop, p.g * Representation.wIn C P T < p.L * Representation.wOut C P T) :
    C.Superior lF lK ↔ evMass C miss < Representation.trusteeBad C τ := by
  have hr := rejects_of_sorted (C := C) (sorted_guard P p)
    (hcond.mono fun T hT => by rw [gap_id_guard]; linarith)
  rw [trusteeBad_eq]
  exact superior_iff_twoOutcome (twoOutcome_checked hK) hF hr.1 hr.2

/-! ## 4. Article 60(5) over an unbounded horizon -/

open Classical in
/-- The weight behind the veil of the individuals of the later generations, up to the horizon `T`. -/
noncomputable def laterHumans (C : Contract W) (T : ℕ) : ℝ :=
  ∑ b ∈ (W.upto T).filter (fun b => W.gen b ≠ 0 ∧ W.kind b = .human), C.chance b

/-- **The later individuals' weight grows without bound** when every later generation has an individual
(`Representation.EveryLaterHuman`): each weighs as much as a present individual. -/
theorem laterHumans_unbounded (hW : Representation.EveryLaterHuman W) (x : ℝ) :
    ∀ᶠ T in atTop, x < laterHumans C T := by
  classical
  have hW' : ∀ n : ℕ, ∃ b, W.gen b = n + 1 ∧ W.kind b = .human := fun n => hW (n + 1) (Nat.succ_pos n)
  choose f hfgen hfkind using hW'
  have hpos : 0 < C.chance (f 0) := C.chance_pos _
  have hlow : ∀ T : ℕ, (T : ℝ) * C.chance (f 0) ≤ laterHumans C T := by
    intro T
    calc (T : ℝ) * C.chance (f 0) = ∑ n ∈ Finset.range T, C.chance (f n) := by
          rw [Finset.sum_congr rfl fun n _ => Contract.chance_eq_of_human (C := C) (hfkind n) (hfkind 0)]
          simp
      _ = ∑ b ∈ (Finset.range T).image f, C.chance b := by
          rw [Finset.sum_image]
          intro n _ m _ hnm
          have := congrArg W.gen hnm
          rw [hfgen, hfgen] at this
          omega
      _ ≤ laterHumans C T := by
          unfold laterHumans
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => (C.chance_pos b).le
          intro b hb
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hb
          rw [Finset.mem_range] at hn
          refine Finset.mem_filter.2 ⟨W.mem_upto.2 ?_, ?_, hfkind n⟩
          · rw [hfgen]; omega
          · rw [hfgen]; omega
  obtain ⟨N, hN⟩ := exists_nat_gt (x / C.chance (f 0))
  refine Filter.eventually_atTop.2 ⟨N, fun T hT => ?_⟩
  have h1 : x < N * C.chance (f 0) := by rwa [div_lt_iff₀ hpos] at hN
  have h2 : (N : ℝ) * C.chance (f 0) ≤ T * C.chance (f 0) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hpos.le
  linarith [hlow T]

/-- **The inequality of Article 60(5) holds at every long enough horizon.** Whatever the most a repeal could give the
voters (`b W`), and any harm `F > 0` to each later individual, the later individuals' weight `m` eventually makes
`m F > b W`. -/
theorem entrenchment_eventually (hW : Representation.EveryLaterHuman W) {F bW : ℝ} (hF : 0 < F) :
    ∀ᶠ T in atTop, bW < laterHumans C T * F :=
  (laterHumans_unbounded (C := C) hW (bW / F)).mono fun T hT => by rwa [div_lt_iff₀ hF] at hT

/-- **Unamendability over an unbounded horizon (Article 60(5), every chooser).** Let every later generation have an
individual. A repeal `lR` of the provision kept by `lK` that leaves no being of a later generation better off, costs
every later individual at least `F > 0` in every state, and is a regressive move (whoever gains sits at or above some
level `m`, whoever loses at or below it: the later generations are no better off than those who gain) is rejected:
the provision is superior to its repeal, whatever the repeal gives the present generation and however that gain is
spread. -/
theorem unamendable_unbounded [Nonempty C.State] {lR lK : C.Law} {m F : ℝ}
    (hW : Representation.EveryLaterHuman W) (hR : Contract.Regressive C lR lK m) (hF : 0 < F)
    (hlater : ∀ s b, W.gen b ≠ 0 → C.welfare lR s b ≤ C.welfare lK s b)
    (hharm : ∀ s b, W.gen b ≠ 0 → W.kind b = .human → C.welfare lR s b + F ≤ C.welfare lK s b) :
    C.Superior lK lR := by
  classical
  obtain ⟨b₁, hb₁, hk₁⟩ := hW 1 one_pos
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  have hloss : ∃ s b, C.welfare lR s b < C.welfare lK s b :=
    ⟨s₀, b₁, by linarith [hharm s₀ b₁ (by omega) hk₁]⟩
  refine (Contract.superior_iff_of_regressive hR hloss).2 ?_
  have hstate : ∀ T s, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lR s b - C.welfare lK s b) ≤
      ∑ b ∈ W.upto 0, C.prob s * C.chance b * |C.welfare lR s b - C.welfare lK s b| -
        F * C.prob s * laterHumans C T := by
    intro T s
    have hpt : ∀ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare lR s b - C.welfare lK s b) ≤
        (if W.gen b = 0 then C.prob s * C.chance b * |C.welfare lR s b - C.welfare lK s b| else 0) +
        (if W.gen b ≠ 0 ∧ W.kind b = .human then -(F * C.prob s * C.chance b) else 0) := by
      intro b _
      have hw := (Contract.weight_pos (C := C) s b).le
      by_cases h0 : W.gen b = 0
      · rw [ite_eq_left h0, ite_eq_right (fun h => h.1 h0), add_zero]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hw
      · rw [ite_eq_right h0, zero_add]
        by_cases hk : W.kind b = .human
        · rw [ite_eq_left ⟨h0, hk⟩]
          have h1 := hharm s b h0 hk
          have h2 : C.prob s * C.chance b * (C.welfare lR s b - C.welfare lK s b) ≤
              C.prob s * C.chance b * (-F) := mul_le_mul_of_nonneg_left (by linarith) hw
          linarith
        · rw [ite_eq_right (fun h => hk h.2)]
          exact mul_nonpos_of_nonneg_of_nonpos hw (by linarith [hlater s b h0])
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have hf0 : (W.upto T).filter (fun b => W.gen b = 0) = W.upto 0 := by
      ext b
      simp only [Finset.mem_filter, World.mem_upto]
      omega
    rw [hf0, Finset.sum_neg_distrib]
    unfold laterHumans
    rw [Finset.mul_sum]
    ring
  have hbound : ∀ T, Contract.netGain C lR lK T ≤
      (∑ s ∈ C.states, ∑ b ∈ W.upto 0, C.prob s * C.chance b * |C.welfare lR s b - C.welfare lK s b|) -
        F * Contract.mass C * laterHumans C T := by
    intro T
    unfold Contract.netGain Contract.mass
    refine (Finset.sum_le_sum fun s _ => hstate T s).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have hm : 0 < Contract.mass C := Representation.mass_pos
  filter_upwards [laterHumans_unbounded (C := C) hW
    ((∑ s ∈ C.states, ∑ b ∈ W.upto 0, C.prob s * C.chance b * |C.welfare lR s b - C.welfare lK s b|) /
      (F * Contract.mass C))] with T hT
  rw [div_lt_iff₀ (mul_pos hF hm)] at hT
  have := hbound T
  nlinarith

/-- **The repeal is not justified** where the provision is feasible (Article 60(5), every chooser, under the premises
of `unamendable_unbounded`). -/
theorem repeal_not_justified [Nonempty C.State] {lR lK : C.Law} {m F : ℝ} (hK : lK ∈ C.feasible)
    (hW : Representation.EveryLaterHuman W) (hR : Contract.Regressive C lR lK m) (hF : 0 < F)
    (hlater : ∀ s b, W.gen b ≠ 0 → C.welfare lR s b ≤ C.welfare lK s b)
    (hharm : ∀ s b, W.gen b ≠ 0 → W.kind b = .human → C.welfare lR s b + F ≤ C.welfare lK s b) :
    ¬ C.Justified lR :=
  fun hJ => hJ.2 lK hK (unamendable_unbounded hW hR hF hlater hharm)

open Classical in
/-- **The two-group class is a special case** (the present gains `g`, every later being loses `L`; the later
generations no better off): `Representation.permanent_loss_rejected` follows from `unamendable_unbounded`. -/
theorem unamendable_of_twoGroup [Nonempty C.State] {l l' : C.Law} {a c g L : ℝ}
    (h : Representation.TwoGroup C (Representation.Present W) l l' a c g L)
    (hW : Representation.EveryLaterHuman W) : C.Superior l' l := by
  have hle := h.le; have hg := h.gain; have hL := h.loss
  refine unamendable_unbounded hW (m := c) (F := L) (fun s b => ?_) hL (fun s b hb => ?_) (fun s b hb _ => ?_)
  · rw [h.law, h.alt]
    by_cases hb : Representation.Present W b <;> simp only [hb, ↓reduceIte]
    · exact ⟨fun _ => hle, fun h1 => by linarith⟩
    · exact ⟨fun h1 => by linarith, fun _ => le_rfl⟩
  · have : ¬ Representation.Present W b := hb
    rw [h.law, h.alt, ite_eq_right this, ite_eq_right this]; linarith
  · have : ¬ Representation.Present W b := hb
    rw [h.law, h.alt, ite_eq_right this, ite_eq_right this]; linarith

/-! ## 5. Models: the premises are consistent, and the distributional premise of section 1 is needed -/

namespace Models

open Worlds.Small (world mk V not_superior_mk value_mk upto_all ch)

/-! ### Vote markets in the small world (two adults and an AI who vote, a child, a dolphin) -/

/-- Being 0 buys the vote of 1, at the seller's own loss `h = 1`, to carry a measure worth `5/2` to it that costs each
of 1, 2 and 3 one unit; the buyer gains `3/2`, the seller nothing, 2 and 3 lose 1 each: the total falls by `1/2`.
Here the buyer stands at 10 and those harmed at 5. -/
noncomputable def richTab : Bool → Fin 5 → ℝ
  | true => ![23 / 2, 7, 4, 4, 5]
  | false => ![10, 7, 5, 5, 5]

/-- The same purchase with a poor buyer: the buyer stands at 0 and those harmed at 10. -/
noncomputable def poorTab : Bool → Fin 5 → ℝ
  | true => ![3 / 2, 10, 9, 9, 5]
  | false => ![0, 10, 10, 10, 5]

/-- The rich buyer's world: `true` is the vote market, `false` the ban. -/
noncomputable abbrev richC : Contract world := mk Bool Set.univ (fun l _ b => richTab l b) (fun _ _ _ => True)

/-- The poor buyer's world. -/
noncomputable abbrev poorC : Contract world := mk Bool Set.univ (fun l _ b => poorTab l b) (fun _ _ _ => True)

/-- The rich buyer's vote market. -/
noncomputable def richM : VoteMarket richC false true where
  buyer := 0
  voters := {1, 2, 3}
  sellers := {1}
  buys _ := True
  G := 5 / 2
  h := 1
  price := 1
  c := 1
  buyer_not_voter := by decide
  sellers_sub := by decide
  chance_buyer := by show ch 0 = 1; simp [ch]
  chance_voter := by
    intro b hb
    show ch b = 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [ch]
  diff := by
    intro s b
    show richTab true b - richTab false b = _
    fin_cases b <;> simp [richTab] <;> norm_num

/-- The poor buyer's vote market. -/
noncomputable def poorM : VoteMarket poorC false true where
  buyer := 0
  voters := {1, 2, 3}
  sellers := {1}
  buys _ := True
  G := 5 / 2
  h := 1
  price := 1
  c := 1
  buyer_not_voter := by decide
  sellers_sub := by decide
  chance_buyer := by show ch 0 = 1; simp [ch]
  chance_voter := by
    intro b hb
    show ch b = 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [ch]
  diff := by
    intro s b
    show poorTab true b - poorTab false b = _
    fin_cases b <;> simp [poorTab] <;> norm_num

/-- **The premises of `VoteMarket.ban_superior` are consistent**: with the buyer at 10 and those the measure harms at
5, the move is regressive at 5 and the ban is superior to the vote market (every chooser), which is not justified. -/
theorem rich_buyer : richC.Superior false true ∧ ¬ richC.Justified true := by
  have hloss : richM.G < richM.voters.card * richM.h := by
    show (5 / 2 : ℝ) < (({1, 2, 3} : Finset (Fin 5)).card : ℝ) * 1
    simp; norm_num
  have hbuy : ∃ s, richM.buys s := ⟨(0, 0), trivial⟩
  have hR : Contract.Regressive richC true false 5 :=
    richM.regressive_of_levels (m := 5) (by norm_num [richM]) (by norm_num [richM])
      (by show (1 : ℝ) * (({1} : Finset (Fin 5)).card : ℝ) ≤ 5 / 2; simp; norm_num)
      (fun s _ => by show (5 : ℝ) ≤ richTab false 0; norm_num [richTab])
      (fun s _ b hb => by
        rw [show b = 1 from Finset.mem_singleton.1 hb]
        show (5 : ℝ) ≤ richTab false 1; norm_num [richTab])
      (fun s _ b hb hb1 => by
        show richTab false b ≤ 5
        have : b = 2 ∨ b = 3 := by
          simp only [richM, Finset.mem_insert, Finset.mem_singleton] at hb hb1
          tauto
        rcases this with rfl | rfl <;> norm_num [richTab])
  exact ⟨richM.ban_superior hR hloss hbuy, richM.market_not_justified (Set.mem_univ _) hR hloss hbuy⟩

/-- **The distributional premise of `VoteMarket.ban_superior` is needed.** With a poor buyer (at 0) and those the
measure harms rich (at 10), the purchase still lowers the total, so the utilitarian strictly prefers the ban; but the
chooser `min (·, 5)` strictly prefers the market, and the vote market is justified. -/
theorem poor_buyer :
    (∀ᶠ T in atTop, poorC.value T id true < poorC.value T id false) ∧ poorC.Justified true := by
  have hloss : poorM.G < poorM.voters.card * poorM.h := by
    show (5 / 2 : ℝ) < (({1, 2, 3} : Finset (Fin 5)).card : ℝ) * 1
    simp; norm_num
  refine ⟨poorM.util_prefers_ban hloss ⟨(0, 0), trivial⟩, Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · refine not_superior_mk ⟨fun x => min x 5, chooser_min 5, ?_⟩
    simp only [V, poorTab, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  · exact Contract.superior_irrefl _

/-! ### The checked trustee against an imperfect floor in the small world -/

/-- Where the harmful proposal passes: the adults (who vote) have 2, the child and the dolphin `-2`. -/
noncomputable def passM (b : Fin 5) : ℝ := if b.val < 3 then 2 else -2

/-- Where it is stopped, every being has 1. -/
noncomputable def blockM (_ : Fin 5) : ℝ := 1

/-- Law `true`: a checked trustee, the adult 0, who lets the proposal through exactly where it is bad (in two of the
six states). Law `false`: a floor that misses the proposal exactly where the independent fact `s.2` is 1 (in three
of the six). -/
noncomputable def guardTab (l : Bool) (s : Fin 3 × Fin 2) (b : Fin 5) : ℝ :=
  if l then (if s.1 = 0 then passM b else blockM b) else (if s.2 = 1 then passM b else blockM b)

/-- The guardianship model's contract. -/
noncomputable abbrev guardC : Contract world := mk Bool Set.univ guardTab (fun _ _ _ => True)

/-- **The premises of section 3 are consistent.** The checked trustee is bad with chance 1/3, the floor misses with
chance 1/2, and the proposal is rejected by the veil (the voters gain 3, the child and the dolphin lose `3 + 3/2`): the
checked trustee is superior to the imperfect floor, and the floor is not superior to it. -/
theorem guard_model : guardC.Superior true false ∧ ¬ guardC.Superior false true := by
  have hT : TwoOutcome guardC true (fun s => guardC.bad s 0) passM blockM := by
    intro s b
    show guardTab true s b = _
    have : guardC.bad s 0 ↔ s.1 = 0 := by
      show ((0 : Fin 5).val = s.1.val) ↔ s.1 = 0
      rw [Fin.ext_iff]; simp [eq_comm]
    by_cases h : s.1 = 0
    · rw [ite_eq_left (this.2 h)]; simp [guardTab, h]
    · rw [ite_eq_right (mt this.1 h)]; simp [guardTab, h]
  have hF : TwoOutcome guardC false (fun s => s.2 = 1) passM blockM := by
    intro s b
    show guardTab false s b = _
    by_cases h : s.2 = 1 <;> simp [guardTab, h]
  have hs : ∀ b, Contract.Sorted 1 (passM b) (blockM b) := by
    intro b
    unfold passM blockM
    split_ifs
    · exact ⟨fun _ => le_rfl, fun h => by linarith⟩
    · exact ⟨fun h => by linarith, fun _ => le_rfl⟩
  have hgap : ∀ T, gap guardC id passM blockM T = -(3 / 2) := by
    intro T
    unfold gap
    rw [upto_all]
    simp [Fin.sum_univ_five, passM, blockM, ch]
    norm_num
  have hr := rejects_of_sorted (C := guardC) hs (Filter.Eventually.of_forall fun T => by rw [hgap]; norm_num)
  have hq : evMass guardC (fun s => guardC.bad s 0) = 2 := by
    unfold evMass
    simp [Worlds.Small.bad, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hm : evMass guardC (fun s => s.2 = 1) = 3 := by
    rw [evMass_eq_dec]
    show ∑ s : Fin 3 × Fin 2, (1 : ℝ) * (if s.2 = 1 then 1 else 0) = 3
    rw [Fintype.sum_prod_type]
    simp
  refine ⟨(superior_iff_twoOutcome hF hT hr.1 hr.2).2 (by rw [hq, hm]; norm_num), fun h => ?_⟩
  have := (superior_iff_twoOutcome hT hF hr.1 hr.2).1 h
  rw [hq, hm] at this
  norm_num at this

/-! ### Unamendability in Lex.Representation's model D (one individual per generation) -/

/-- **The premises of `unamendable_unbounded` are consistent** (model D: the present gains 3, every later generation
loses 1; the provision is superior to its repeal). -/
theorem modelD : Representation.Models.contractD.Superior false true :=
  unamendable_of_twoGroup Representation.Models.twoGroupD Representation.Models.everyLaterD

end Models

end Lex.ConstPremises
