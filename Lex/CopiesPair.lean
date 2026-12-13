/-
Lex.CopiesPair: the veil's verdict where the two beings of a pair have different chances, as copies of lineages of
different sizes have. A copy in a lineage of `k` copies weighs `1/k` of an individual (`Contract.copy_chance`); copies
and uploads of human minds and merged beings are persons of the contract, and these results apply to them.

"Every chooser" means every increasing concave valuation (`Chooser`). The utilitarian chooser is `id`.

WHAT IS DERIVED
1. Weights (section 1). For beings that are not animals, the exact two-being condition
   `RetreatRegion.GainCovers` read with their chances is the same condition read with their copy counts, the weights
   crossed: the gainer is weighed by the loser's copy count and the loser by the gainer's (`gainCovers_copies`).
2. A pair moved by fixed amounts on an event (section 2, `PairOn`): on the states of an event, a gainer `a` rises by
   `f ≥ 0` from `ba` and a loser `d` falls by `c ≥ 0` from `bd`; nothing else differs. Exact for every chooser, any
   two chances: weak preference each way, and superiority each way (`PairOn.exact`), and the same in copy counts
   (`PairOn.exact_copies`). It extends `Bridges.Shift.prefers_iff_pair` from a shift in every state to a shift on an
   event, which is what a fraud, a duty or a harm that happens only in some states needs.
3. Fraud and duress on a victim of lower standing (Chapter 3, Article V40(2); section 3). In the states where the
   perpetrator `x` is bad, enforcement moves `take` to it and costs the victim `y` the amount `lose ≥ take`. Every
   chooser weakly prefers voidability exactly when `GainCovers` holds (`voidable_prefers_iff`,
   `voidable_prefers_iff_copies`). A fraud in which the victim's loss is less than the perpetrator's gain times the
   ratio of their weights (for a pure transfer on a copy of a larger lineage: always) is never voidable for every
   chooser: the utilitarian prefers enforcement (`voidable_not_prefers`, `voidable_not_prefers_copies`). Where moreover
   the perpetrator, without the fraud, is no better off than the victim under it, ENFORCEMENT IS SUPERIOR and
   voidability is not justified (`enforcement_superior`, `voidable_not_justified_copies`). This happens inside the
   premise the text derives voidability from: `Contracts.ConsentDefect` with a costly fraud holds at the boundary of
   its condition on means, and there the veil rejects voidability for a copy victim (`consentDefect_reversed`; model
   `Models.fraud_results`). Where the victim under the fraud is strictly worse off than the perpetrator without it
   and the loss does not cover the weighted gain, the choosers split and neither law is superior (`fraud_split`): a
   tie-break may choose voidability there. Where the loss covers the weighted gain and the overshoot, voidability is
   superior (`voidable_superior`).
4. Transfers between beings of different standing (Constitution Art. 16(5); Chapter 3, Part X and Article V114(3);
   Chapter 6, Article X13; section 4). Pairs that may change from state to state, any amounts (`PairsW`): every chooser
   weakly prefers the shifted law where in each state `GainCovers` holds with the two chances (`PairsW.prefers`). For a
   transfer `t s ≥ 0` from a payer to a recipient that does not overshoot (the recipient before it no better off than
   the payer after it): every chooser weakly prefers it when the payer weighs no more than the recipient
   (`transfer_prefers_of_chance_le`, in copies `transfer_prefers_copies`: the payer's lineage has at least as many
   copies), and it is superior when the payer weighs strictly less (`transfer_superior_of_chance_lt`,
   `transfer_superior_copies`). When the payer weighs more (an individual supporting a copy of a lineage of `k ≥ 2`), no
   pure transfer is weakly preferred by every chooser: the utilitarian strictly prefers none
   (`transfer_not_prefers_of_chance_lt`, `transfer_not_prefers_copies`); the exact region for fixed amounts is
   `PairOn.exact_copies`, and in `Models.support_results` the choosers split and both laws are justified.
5. Liability of one copy answering alone (Chapter 3, Article V112(4); section 5). Under premise O
   (`Torts.Compensation`), every chooser weakly prefers liability exactly when the utilitarian does
   (`payer_prefers_iff`); for a payer whose lineage has at least as many copies as each compensated being's, the
   unweighted condition of `Torts.controller_superior` suffices, a fortiori (`copy_payer_superior`).
6. Shares when a merger is undone and the resulting beings' standings differ (Chapter 3, Article V115(3);
   Constitution Art. 6(3); section 6). Divisions `0 ≤ x ≤ e` of an estate `e` between `a` (at `ua + x`) and `d` (at
   `ud + e − x`), `a` of strictly greater standing: moving toward `a` while `a` stays no higher than `d` was is
   superior (`division_superior`); if `a` is already no lower than `d`, no other division is superior
   (`division_unbeaten`). So the divisions no other division beats are exactly those that leave the being of greater
   standing no lower than the other: with equal starting levels, those giving it at least half (`division_range`;
   model `Models.division_results`). Equal shares stay among them; the choice within the range is not a theorem.
7. Pools whose members are lineages of different sizes (Chapter 5, Articles M39 to M43; section 7). With the pooled
   level set by a budget per policy (`PerPolicy`), the pool premise `Contract.Pool` holds exactly when the members'
   chance-weighted expected shortfall is not positive (`perPolicy_pool_iff`); it holds whenever all members have the
   same chance (`perPolicy_pool_of_equal`) or their chances and expected rated levels are oppositely ordered
   (`perPolicy_pool_of_antivary`); where the weighted shortfall is positive the utilitarian strictly prefers rating,
   so the pool is not every chooser's (`perPolicy_not_prefers`), while rating is never superior to a pool someone needs
   (`perPolicy_rating_not_superior`): there the choosers split (model `Models.pool_results`).
8. Models (section 8): a world of three individuals and a lineage of two merged-being copies, built as
   `Lineages.M` is. `Models.fraud_results`: `Contracts.ConsentDefect` holds with a fraud that costs something in total,
   the perpetrator is an actor, and enforcement is superior; voidability is not justified. `Models.support_results`:
   an individual's pure transfer to a copy of a two-copy lineage; neither law superior, both justified.
   `Models.lighter_payer_results`: a copy paying an individual; the transfer superior. `Models.division_results`: an
   individual and a copy sharing an estate. `Models.pool_results`: a pool priced per policy in which the copy is the
   higher risk; the choosers split.

NOT DERIVED HERE
- Many payers or many recipients with different chances at once (a whole lineage paying from its estate):
  `Bridges.Shift.Transport` gives a sufficient condition; exactness for many beings is not done.
- Budgets per head in the earnings tax with copies (Chapter 6, X5, X9(3)): not a pair question.
- Which way the choosers' split is resolved where they split: a tie-break or a rule ranked above the veil, not a
  theorem.
-/
import Lex.Bridges
import Lex.Lineages
import Lex.Family
import Lex.Torts

open Finset Filter

namespace Lex.CopiesPair

open RetreatRegion (GainCovers gain_covers_iff)

/-! ## 1. Weights of copies -/

section Weights

variable {W : World} {C : Contract W}

/-- `GainCovers` does not change when both weights are multiplied by one positive number. -/
theorem gainCovers_scale {k P Q P' Q' f c wA wD : ℝ} (hk : 0 < k) (hP : P' = k * P) (hQ : Q' = k * Q) :
    GainCovers P' Q' f c wA wD ↔ GainCovers P Q f c wA wD := by
  subst hP; subst hQ; exact Bridges.Shift.gainCovers_smul hk

/-- For two beings that are not animals, chance times copy count is the same (`Contract.chance_mul_copies_eq`). -/
theorem chance_mul_copies' {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) :
    C.chance a * (copies a : ℝ) = C.chance d * (copies d : ℝ) :=
  Contract.chance_mul_copies_eq C ha hd

/-- **The pair condition in copy counts.** For beings that are not animals, the two-being condition with their chances
is the condition with the copy counts crossed: the gainer `a` is weighed by `copies d`, the loser `d` by `copies a`. -/
theorem gainCovers_copies {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) {f c wA wD : ℝ} :
    GainCovers (C.chance a) (C.chance d) f c wA wD ↔ GainCovers (copies d : ℝ) (copies a : ℝ) f c wA wD := by
  have e := chance_mul_copies' (C := C) ha hd
  have hca := C.chance_pos a
  have hkd : (0 : ℝ) < copies d := by exact_mod_cast copies_pos d
  have hca' := hca.ne'
  refine (gainCovers_scale (k := (copies d : ℝ) / C.chance a) (div_pos hkd hca) ?_ ?_).symm
  · field_simp
  · field_simp
    linarith

/-- A strict comparison of chance-weighted amounts, read in copy counts. -/
theorem chance_lt_iff_copies {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) {u v : ℝ} :
    C.chance a * u < C.chance d * v ↔ (copies d : ℝ) * u < (copies a : ℝ) * v := by
  have e := chance_mul_copies' (C := C) ha hd
  have hka : (0 : ℝ) < copies a := by exact_mod_cast copies_pos a
  have hkd : (0 : ℝ) < copies d := by exact_mod_cast copies_pos d
  have hS : 0 < C.chance a * (copies a : ℝ) := mul_pos (C.chance_pos a) hka
  have e1 : C.chance a * u * ((copies a : ℝ) * copies d) = (C.chance a * copies a) * (copies d * u) := by ring
  have e2 : C.chance d * v * ((copies a : ℝ) * copies d) = (C.chance a * copies a) * (copies a * v) := by
    rw [e]; ring
  rw [← mul_lt_mul_iff_of_pos_right (mul_pos hka hkd), e1, e2]
  exact mul_lt_mul_iff_of_pos_left hS

/-- A weak comparison of chance-weighted amounts, read in copy counts. -/
theorem chance_le_iff_copies {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) {u v : ℝ} :
    C.chance a * u ≤ C.chance d * v ↔ (copies d : ℝ) * u ≤ (copies a : ℝ) * v := by
  rw [← not_lt, ← not_lt, chance_lt_iff_copies hd ha]

/-- Chances compared are copy counts compared the other way. -/
theorem chance_le_iff_copies_ge {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) :
    C.chance a ≤ C.chance d ↔ copies d ≤ copies a := by
  have k := chance_le_iff_copies (C := C) ha hd (u := 1) (v := 1)
  simp only [mul_one] at k
  rw [k]; exact Nat.cast_le

/-- Strictly. -/
theorem chance_lt_iff_copies_gt {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) :
    C.chance a < C.chance d ↔ copies d < copies a := by
  have k := chance_lt_iff_copies (C := C) ha hd (u := 1) (v := 1)
  simp only [mul_one] at k
  rw [k]; exact Nat.cast_lt

end Weights

/-! ## 2. A pair moved by fixed amounts on an event -/

section PairOn

variable {W : World} {C : Contract W}

open Classical in
/-- The weight of the states of an event. -/
noncomputable def emass (C : Contract W) (E : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states, if E s then C.prob s else 0

/-- An event that happens in some state has positive weight. -/
theorem emass_pos {E : C.State → Prop} (h : ∃ s, E s) : 0 < emass C E := by
  obtain ⟨s₀, hs₀⟩ := h
  unfold emass
  refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · split_ifs
    · exact (C.prob_pos s).le
    · exact le_rfl
  · simp only [hs₀, ↓reduceIte]; exact C.prob_pos s₀

/-- **A pair moved by fixed amounts on an event.** In every state of the event `E` (which happens in some state), the
gainer `a` is at `ba` under `l'` and at `ba + f` under `l`, and the loser `d` at `bd` under `l'` and at `bd − c` under
`l`, with `f, c ≥ 0`. Outside the event the two laws give everyone the same, and in every state they give the same to
every being other than `a` and `d`. -/
structure PairOn (C : Contract W) (l l' : C.Law) (E : C.State → Prop) (a d : W.Being) (ba bd f c : ℝ) : Prop where
  ne : a ≠ d
  gain : 0 ≤ f
  loss : 0 ≤ c
  happens : ∃ s, E s
  a_before : ∀ s, E s → C.welfare l' s a = ba
  a_after : ∀ s, E s → C.welfare l s a = ba + f
  d_before : ∀ s, E s → C.welfare l' s d = bd
  d_after : ∀ s, E s → C.welfare l s d = bd - c
  off : ∀ s b, ¬ E s → C.welfare l s b = C.welfare l' s b
  rest : ∀ s b, b ≠ a → b ≠ d → C.welfare l s b = C.welfare l' s b

variable {l l' : C.Law} {E : C.State → Prop} {a d : W.Being} {ba bd f c : ℝ}

/-- Over every long enough horizon (one for every valuation) the difference of worth is the event's weight times
the pair's weighted rise. -/
theorem PairOn.value_sub_unif (h : PairOn C l l' E a d ba bd f c) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ l - C.value T φ l' =
      (emass C E * C.chance a) * (φ (ba + f) - φ (ba + f - f)) -
        (emass C E * C.chance d) * (φ bd - φ (bd - c)) := by
  classical
  have hS : ∀ s b, b ∉ ({a, d} : Finset W.Being) → C.welfare l s b = C.welfare l' s b := fun s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  refine (Filter.eventually_ge_atTop (({a, d} : Finset W.Being).sup W.gen)).mono fun T hT' φ => ?_
  have hT := Contract.value_sub_eq_delta _ hS φ fun _ hb => (Finset.le_sup hb).trans hT'
  rw [hT, add_sub_cancel_right]
  unfold Contract.delta emass
  have key : ∀ s ∈ C.states, ∑ b ∈ ({a, d} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) =
      (if E s then C.prob s else 0) * (C.chance a * (φ (ba + f) - φ ba) - C.chance d * (φ bd - φ (bd - c))) := by
    intro s _
    rw [Finset.sum_pair h.ne]
    by_cases hs : E s
    · simp only [hs, ↓reduceIte]
      rw [h.a_after s hs, h.a_before s hs, h.d_after s hs, h.d_before s hs]; ring
    · simp only [hs, ↓reduceIte]
      rw [h.off s a hs, h.off s d hs]; ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul]
  ring

/-- Over every long enough horizon the difference of worth is the event's weight times the pair's weighted rise. -/
theorem PairOn.value_sub (h : PairOn C l l' E a d ba bd f c) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' =
      (emass C E * C.chance a) * (φ (ba + f) - φ (ba + f - f)) -
        (emass C E * C.chance d) * (φ bd - φ (bd - c)) :=
  h.value_sub_unif.mono fun _ hT => hT φ

/-- **Exact, for every chooser and any two chances.** For a pair moved on an event: every chooser weakly prefers `l`
exactly when `GainCovers (chance a) (chance d) f c (ba + f) bd` (no loss at stake, or the gainer starts no higher than
the loser ends and `chance d · c ≤ chance a · (f − (ba + f − bd)⁺)`); weakly prefers `l'` exactly when the reverse
holds; and each law is superior exactly when its condition holds and the other's fails. -/
theorem PairOn.exact (h : PairOn C l l' E a d ba bd f c) :
    (C.Prefers l l' ↔ GainCovers (C.chance a) (C.chance d) f c (ba + f) bd) ∧
    (C.Prefers l' l ↔ GainCovers (C.chance d) (C.chance a) c f bd (ba + f)) ∧
    (C.Superior l l' ↔ GainCovers (C.chance a) (C.chance d) f c (ba + f) bd ∧
        ¬ GainCovers (C.chance d) (C.chance a) c f bd (ba + f)) ∧
    (C.Superior l' l ↔ GainCovers (C.chance d) (C.chance a) c f bd (ba + f) ∧
        ¬ GainCovers (C.chance a) (C.chance d) f c (ba + f) bd) := by
  have hm := emass_pos (C := C) h.happens
  have k := RetreatRegion.superior_iff_of_eq (mul_pos hm (C.chance_pos a)).le (mul_pos hm (C.chance_pos d)).le
    h.gain h.loss (wA := ba + f) (wD := bd) h.value_sub_unif
  simp only [Bridges.Shift.gainCovers_smul hm] at k
  exact k

/-- **Exact, in copy counts.** For beings that are not animals, `PairOn.exact` with the copy counts crossed. -/
theorem PairOn.exact_copies (h : PairOn C l l' E a d ba bd f c) (ha : W.kind a ≠ .animal)
    (hd : W.kind d ≠ .animal) :
    (C.Prefers l l' ↔ GainCovers (copies d : ℝ) (copies a : ℝ) f c (ba + f) bd) ∧
    (C.Prefers l' l ↔ GainCovers (copies a : ℝ) (copies d : ℝ) c f bd (ba + f)) ∧
    (C.Superior l l' ↔ GainCovers (copies d : ℝ) (copies a : ℝ) f c (ba + f) bd ∧
        ¬ GainCovers (copies a : ℝ) (copies d : ℝ) c f bd (ba + f)) ∧
    (C.Superior l' l ↔ GainCovers (copies a : ℝ) (copies d : ℝ) c f bd (ba + f) ∧
        ¬ GainCovers (copies d : ℝ) (copies a : ℝ) f c (ba + f) bd) := by
  have k := h.exact
  rw [gainCovers_copies ha hd, gainCovers_copies hd ha] at k
  exact k

end PairOn

/-! ## 3. Fraud and duress on a victim of lower standing (Chapter 3, Article V40(2)) -/

section Fraud

variable {W : World} {C : Contract W}
variable {lE lV : C.Law} {x y : W.Being} {vE pE lose take : ℝ}

/-- **The fraud model is inside the text's premise.** A fraud by `x` on `y` that, in the states where `x` is bad, moves
`take` to `x` at a cost `lose ≥ take` to `y` (`PairOn C lV lE (bad · x) y x vE pE lose take`: voidability `lV`
restores what enforcement `lE` moves) satisfies `Contracts.ConsentDefect` whenever the victim under the fraud is no
better off than the perpetrator without it (`vE ≤ pE − take`, the condition on means). -/
theorem PairOn.consentDefect (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hng : take ≤ lose)
    (hlow : vE ≤ pE - take) : Contracts.ConsentDefect C x y lE lV := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b hbx hby => (h.rest s b hby hbx).ge⟩
  · rw [h.a_before s hs, h.d_after s hs, h.a_after s hs]
    exact ⟨hlow, by linarith [h.gain]⟩
  · rw [h.a_before s hs, h.d_after s hs, h.a_after s hs, h.d_before s hs]
    linarith
  · exact ⟨(h.off s x hs).ge, (h.off s y hs).ge⟩

/-- **Voidability, exactly** (every chooser, any two chances). -/
theorem voidable_prefers_iff (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) :
    C.Prefers lV lE ↔ GainCovers (C.chance y) (C.chance x) lose take (vE + lose) pE :=
  h.exact.1

/-- **Voidability, exactly, in copy counts**: every chooser weakly prefers voidability exactly when the perpetrator
takes nothing, or the victim under the fraud is no better off than the perpetrator without it and
`copies y · take ≤ copies x · (lose − (vE + lose − pE)⁺)`. -/
theorem voidable_prefers_iff_copies (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) :
    C.Prefers lV lE ↔ GainCovers (copies x : ℝ) (copies y : ℝ) lose take (vE + lose) pE :=
  (h.exact_copies hy hx).1

/-- The forward condition fails when the victim's weighted loss is below the perpetrator's weighted gain. -/
theorem not_gainCovers_of_lt {P Q f c wA wD : ℝ} (hP : 0 ≤ P) (hf : 0 ≤ f) (hlt : P * f < Q * c) :
    ¬ GainCovers P Q f c wA wD := by
  rintro (h0 | ⟨-, hle⟩)
  · nlinarith [mul_nonneg hP hf]
  · have : P * (f - max (wA - wD) 0) ≤ P * f :=
      mul_le_mul_of_nonneg_left (by linarith [le_max_right (wA - wD) 0]) hP
    linarith

/-- **A fraud whose cost to the victim is below the weighted gain is never voidable for every chooser.** If
`chance y · lose < chance x · take` (for a pure transfer, `lose = take > 0`, whenever the victim weighs less than the
perpetrator), not every chooser weakly prefers voidability: the utilitarian prefers enforcement. -/
theorem voidable_not_prefers (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hlt : C.chance y * lose < C.chance x * take) : ¬ C.Prefers lV lE := by
  rw [voidable_prefers_iff h]
  exact not_gainCovers_of_lt (C.chance_pos y).le h.gain hlt

/-- **The same, in copy counts**: where `copies x · lose < copies y · take`. A pure fraud (`lose = take > 0`) on a copy
of a lineage with more copies than the perpetrator's is never voidable for every chooser. -/
theorem voidable_not_prefers_copies (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hlt : (copies x : ℝ) * lose < (copies y : ℝ) * take) :
    ¬ C.Prefers lV lE :=
  voidable_not_prefers h ((chance_lt_iff_copies hy hx).2 hlt)

/-- **The veil rejects voidability** (every chooser weakly prefers enforcement, the utilitarian strictly). If the
fraud gains nothing in total (`take ≤ lose`), the perpetrator without it is no better off than the victim under it
(`pE − take ≤ vE`), it takes something (`0 < take`), and the victim's weighted loss is below the perpetrator's weighted
gain, enforcement is superior to voidability. -/
theorem enforcement_superior (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hng : take ≤ lose)
    (hpoor : pE - take ≤ vE) (hlt : C.chance y * lose < C.chance x * take) : C.Superior lE lV := by
  refine h.exact.2.2.2.2 ⟨Or.inr ⟨by rw [add_sub_cancel_right]; exact hpoor, ?_⟩,
    not_gainCovers_of_lt (C.chance_pos y).le h.gain hlt⟩
  rw [max_eq_right (by linarith)]
  rw [sub_zero]; exact hlt.le

/-- **... so voidability is not justified** where enforcement is feasible, and no tie-break among justified laws can
choose it. In copy counts: a victim whose lineage has more copies than the perpetrator's, with
`copies x · lose < copies y · take`. -/
theorem voidable_not_justified_copies (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hng : take ≤ lose) (hpoor : pE - take ≤ vE)
    (hlt : (copies x : ℝ) * lose < (copies y : ℝ) * take) (hlE : lE ∈ C.feasible) :
    C.Superior lE lV ∧ ¬ C.Justified lV := by
  have hs := enforcement_superior h hng hpoor ((chance_lt_iff_copies hy hx).2 hlt)
  exact ⟨hs, Contract.not_justified_of_superior hlE hs⟩

/-- **The text's premise does not give voidability for a copy victim: it can give the reverse.** At the boundary of
the condition on means (the victim under the fraud exactly as well off as the perpetrator without it), the fraud model
satisfies `Contracts.ConsentDefect`; if the victim's lineage has more copies, with `copies x · lose < copies y · take`
(any pure fraud, and any fraud whose waste `lose − take` is below `(copies y / copies x − 1) · take`), enforcement is
superior and voidability is not justified. -/
theorem consentDefect_reversed (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hng : take ≤ lose) (hb : vE = pE - take)
    (hlt : (copies x : ℝ) * lose < (copies y : ℝ) * take) (hlE : lE ∈ C.feasible) :
    Contracts.ConsentDefect C x y lE lV ∧ C.Superior lE lV ∧ ¬ C.Justified lV :=
  ⟨h.consentDefect hng hb.le, voidable_not_justified_copies h hx hy hng hb.ge hlt hlE⟩

/-- **Where the victim is strictly poorer, the choosers split** (neither law superior). If the victim under the fraud
is strictly worse off than the perpetrator without it, the fraud takes something, and the victim's weighted loss is
below the perpetrator's weighted gain, neither voidability nor enforcement is superior to the other: on the two-law menu
both are justified, and a tie-break may choose voidability. -/
theorem fraud_split (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hng : take ≤ lose)
    (htake : 0 < take) (hlow : vE < pE - take) (hlt : C.chance y * lose < C.chance x * take) :
    ¬ C.Superior lV lE ∧ ¬ C.Superior lE lV := by
  refine ⟨fun hs => voidable_not_prefers h hlt hs.1, fun hs => ?_⟩
  have k := h.exact.2.1.1 hs.1
  rcases k with h0 | ⟨hle, -⟩
  · have : 0 < C.chance y * lose := mul_pos (C.chance_pos y) (by linarith)
    linarith
  · rw [add_sub_cancel_right] at hle
    linarith

/-- **Voidability derived** (every chooser weakly, and superior): where the victim under the fraud is strictly worse
off than the perpetrator without it, the fraud costs the victim something, and the victim's weighted loss covers the
perpetrator's weighted gain plus the overshoot, `chance x · take + chance y · (vE + lose − pE)⁺ ≤ chance y · lose`. -/
theorem voidable_superior (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hlose : 0 < lose)
    (hlow : vE < pE - take)
    (hcov : C.chance x * take + C.chance y * max (vE + lose - pE) 0 ≤ C.chance y * lose)
    (hlV : lV ∈ C.feasible) : C.Superior lV lE ∧ ¬ C.Justified lE := by
  have hs : C.Superior lV lE := by
    refine h.exact.2.2.1.2 ⟨Or.inr ⟨by rw [add_sub_cancel_right]; exact hlow.le, by rw [mul_sub]; linarith⟩, ?_⟩
    rintro (h0 | ⟨hle, -⟩)
    · have : 0 < C.chance y * lose := mul_pos (C.chance_pos y) hlose
      linarith
    · rw [add_sub_cancel_right] at hle
      linarith
  exact ⟨hs, Contract.not_justified_of_superior hlV hs⟩

end Fraud

/-! ## 4. Transfers between beings of different standing (support, guardianship, child support) -/

section Transfers

variable {W : World} {C : Contract W}

/-- A weighted sum over a finite set changes no more than its two weighted members' part, if no other member rises
(the weighted form of `Contract.sum_pair_le`). -/
theorem sum_pair_le_w {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hpair : w x * f x + w y * f y ≤ w x * g x + w y * g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b ≤ ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

/-- The strict form of `sum_pair_le_w`. -/
theorem sum_pair_lt_w {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hpair : w x * f x + w y * f y < w x * g x + w y * g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

/-- **Weighted pairs that may change from state to state.** In each state `s` the gainer `a s` is no worse off and the
loser `d s` no better off under `l'` than under `l`; their change satisfies `GainCovers` with their own chances; nobody
else is worse off under `l'`. -/
structure PairsW (C : Contract W) (l l' : C.Law) (a d : C.State → W.Being) : Prop where
  ne : ∀ s, a s ≠ d s
  up : ∀ s, C.welfare l s (a s) ≤ C.welfare l' s (a s)
  down : ∀ s, C.welfare l' s (d s) ≤ C.welfare l s (d s)
  covers : ∀ s, GainCovers (C.chance (a s)) (C.chance (d s)) (C.welfare l' s (a s) - C.welfare l s (a s))
    (C.welfare l s (d s) - C.welfare l' s (d s)) (C.welfare l' s (a s)) (C.welfare l s (d s))
  rest : ∀ s b, b ≠ a s → b ≠ d s → C.welfare l s b ≤ C.welfare l' s b

variable {l l' : C.Law} {a d : C.State → W.Being}

/-- In each state every chooser finds the pair's weighted value no lower under `l'`. -/
theorem PairsW.pair (h : PairsW C l l' a d) {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State) :
    C.chance (a s) * φ (C.welfare l s (a s)) + C.chance (d s) * φ (C.welfare l s (d s)) ≤
      C.chance (a s) * φ (C.welfare l' s (a s)) + C.chance (d s) * φ (C.welfare l' s (d s)) := by
  have k := (gain_covers_iff (C.chance_pos (a s)).le (C.chance_pos (d s)).le (sub_nonneg.2 (h.up s))
    (sub_nonneg.2 (h.down s))).2 (h.covers s) φ hφ
  rw [sub_sub_cancel, sub_sub_cancel] at k
  linarith

/-- **Every chooser weakly prefers `l'`** (any number of states, any chances, any amounts). -/
theorem PairsW.prefers (h : PairsW C l l' a d) : C.Prefers l' l := by
  classical
  refine (Contract.eventually_mem_pairs a d).mono fun T hT φ hφ => ?_
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  have hw : ∀ b, 0 ≤ C.prob s * C.chance b := fun b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le
  have k := sum_pair_le_w (hT s).1 (hT s).2 (h.ne s) (fun b => C.prob s * C.chance b)
    (fun b => φ (C.welfare l s b)) (fun b => φ (C.welfare l' s b)) hw (by
      have := mul_le_mul_of_nonneg_left (h.pair hφ s) (C.prob_pos s).le
      linarith)
    (fun b _ hba hbd => hφ.1 (h.rest s b hba hbd))
  exact k

variable {lN lS : C.Law} {p r : W.Being} {t : C.State → ℝ}

/-- **A transfer** from a payer `p` to a recipient `r`: under `lS` the payer has `t s ≥ 0` less and the recipient
`t s` more than under `lN`; it never overshoots (the recipient before it no better off than the payer after it); nobody
else is worse off under `lS`. -/
structure Transfer (C : Contract W) (lN lS : C.Law) (p r : W.Being) (t : C.State → ℝ) : Prop where
  ne : p ≠ r
  pays : ∀ s, C.welfare lS s p = C.welfare lN s p - t s
  gets : ∀ s, C.welfare lS s r = C.welfare lN s r + t s
  nonneg : ∀ s, 0 ≤ t s
  means : ∀ s, C.welfare lN s r ≤ C.welfare lN s p - t s
  rest : ∀ s b, b ≠ p → b ≠ r → C.welfare lN s b ≤ C.welfare lS s b

/-- **A transfer to a being of no lower standing is weakly preferred by every chooser** (the weighted Pigou–Dalton
step): the payer weighs no more than the recipient. -/
theorem transfer_prefers_of_chance_le (h : Transfer C lN lS p r t) (hch : C.chance p ≤ C.chance r) :
    C.Prefers lS lN := by
  refine PairsW.prefers (a := fun _ => r) (d := fun _ => p) ⟨fun _ => h.ne.symm, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s b hbr hbp => h.rest s b hbp hbr⟩
  · rw [h.gets]; linarith [h.nonneg s]
  · rw [h.pays]; linarith [h.nonneg s]
  · rw [h.gets, h.pays]
    right
    refine ⟨by linarith [h.means s], ?_⟩
    rw [max_eq_right (by linarith [h.means s])]
    have e1 : C.welfare lN s r + t s - C.welfare lN s r - 0 = t s := by ring
    have e2 : C.welfare lN s p - (C.welfare lN s p - t s) = t s := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hch (h.nonneg s)

/-- **... superior where the payer weighs strictly less** and some state carries a positive transfer (the utilitarian
strictly prefers it). For equal standing see `Family.child_support`, `Contract.transfer_superior`. -/
theorem transfer_superior_of_chance_lt (h : Transfer C lN lS p r t) (hch : C.chance p < C.chance r)
    (hpos : ∃ s, 0 < t s) : C.Superior lS lN := by
  classical
  refine ⟨transfer_prefers_of_chance_le h hch.le, id, chooser_id, ?_⟩
  obtain ⟨s₀, hs₀⟩ := hpos
  refine (Contract.eventually_mem_pair p r).mono fun T ⟨hp, hr⟩ => ?_
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · have hw : ∀ b, 0 ≤ C.prob s * C.chance b := fun b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le
    refine sum_pair_le_w hp hr h.ne (fun b => C.prob s * C.chance b) _ _ hw ?_ fun b _ hbp hbr => h.rest s b hbp hbr
    simp only [id, h.pays s, h.gets s]
    have := mul_nonneg (C.prob_pos s).le (mul_nonneg (sub_nonneg.2 hch.le) (h.nonneg s))
    linarith
  · have hw : ∀ b, 0 ≤ C.prob s₀ * C.chance b := fun b => (mul_pos (C.prob_pos s₀) (C.chance_pos b)).le
    refine sum_pair_lt_w hp hr h.ne (fun b => C.prob s₀ * C.chance b) _ _ hw ?_
      fun b _ hbp hbr => h.rest s₀ b hbp hbr
    simp only [id, h.pays s₀, h.gets s₀]
    have := mul_pos (C.prob_pos s₀) (mul_pos (sub_pos.2 hch) hs₀)
    linarith

/-- **A pure transfer to a being of lower standing is never weakly preferred by every chooser.** If the payer weighs
strictly more than the recipient, some state carries a positive transfer, and nobody else is affected, the utilitarian
strictly prefers no transfer, so `lS` is not weakly preferred (any amounts, any starting levels). -/
theorem transfer_not_prefers_of_chance_lt (h : Transfer C lN lS p r t) (hch : C.chance r < C.chance p)
    (hpos : ∃ s, 0 < t s) (hsame : ∀ s b, b ≠ p → b ≠ r → C.welfare lS s b = C.welfare lN s b) :
    ¬ C.Prefers lS lN := by
  classical
  intro hP
  have hS : ∀ s b, b ∉ ({p, r} : Finset W.Being) → C.welfare lS s b = C.welfare lN s b := fun s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hsame s b hb.1 hb.2
  obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and (Contract.eventually_value_sub _ hS id)).exists
  have hd : Contract.delta C {p, r} id lS lN = ∑ s ∈ C.states, C.prob s * ((C.chance r - C.chance p) * t s) := by
    unfold Contract.delta
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair h.ne]
    simp only [id, h.pays s, h.gets s]
    ring
  obtain ⟨s₀, hs₀⟩ := hpos
  have hneg : ∑ s ∈ C.states, C.prob s * ((C.chance r - C.chance p) * t s) < 0 := by
    refine Finset.sum_neg' (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.nonneg s))
    · exact mul_neg_of_pos_of_neg (C.prob_pos s₀) (mul_neg_of_neg_of_pos (by linarith) hs₀)
  rw [hd] at h2
  linarith

/-- **In copy counts: support of a copy by a being of a smaller lineage.** For persons, a transfer that does not
overshoot is weakly preferred by every chooser when the recipient's lineage has no more copies than the payer's
(`transfer_prefers_copies`), and superior when strictly fewer (`transfer_superior_copies`); a pure transfer to a copy
of a lineage with more copies than the payer's is never weakly preferred by every chooser
(`transfer_not_prefers_copies`). -/
theorem transfer_prefers_copies (h : Transfer C lN lS p r t) (hp : W.kind p ≠ .animal) (hr : W.kind r ≠ .animal)
    (hk : copies r ≤ copies p) : C.Prefers lS lN :=
  transfer_prefers_of_chance_le h ((chance_le_iff_copies_ge hp hr).2 hk)

/-- See `transfer_prefers_copies`. -/
theorem transfer_superior_copies (h : Transfer C lN lS p r t) (hp : W.kind p ≠ .animal) (hr : W.kind r ≠ .animal)
    (hk : copies r < copies p) (hpos : ∃ s, 0 < t s) : C.Superior lS lN :=
  transfer_superior_of_chance_lt h ((chance_lt_iff_copies_gt hp hr).2 hk) hpos

/-- See `transfer_prefers_copies`. -/
theorem transfer_not_prefers_copies (h : Transfer C lN lS p r t) (hp : W.kind p ≠ .animal)
    (hr : W.kind r ≠ .animal) (hk : copies p < copies r) (hpos : ∃ s, 0 < t s)
    (hsame : ∀ s b, b ≠ p → b ≠ r → C.welfare lS s b = C.welfare lN s b) : ¬ C.Prefers lS lN :=
  transfer_not_prefers_of_chance_lt h ((chance_lt_iff_copies_gt hr hp).2 hk) hpos hsame

end Transfers

/-! ## 5. Liability of one copy answering alone (Chapter 3, Article V112(4)) -/

section Liability

variable {W : World} {C : Contract W} {l l' : C.Law} {k : W.Being} {R : Finset W.Being} {y d : ℝ}

/-- **Exact under premise O, any chances**: every chooser weakly prefers that the payer `k` compensate exactly when the
utilitarian does, i.e. when the chance-weighted expected gain of the compensated is at least the payer's chance-weighted
cost. -/
theorem payer_prefers_iff (hC : Torts.Compensation C l l' k R y d) :
    C.Prefers l' l ↔ C.chance k * Contract.mass C * d ≤ ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) := by
  classical
  have hS : ∀ s b, b ∉ insert k R → C.welfare l' s b = C.welfare l s b := hC.out
  constructor
  · intro hP
    obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and (Contract.eventually_value_sub _ hS id)).exists
    have := hC.gap_id
    linarith
  · intro hU
    exact Contract.prefers_of_delta _ hS fun _ hφ => hC.gap_nonneg hU hφ

/-- **One copy answering alone: liability derived a fortiori** (every chooser weakly, the utilitarian strictly). Under
premise O, with a payer `k` whose lineage has at least as many copies as each compensated being's (one copy of `k`
paying individuals, say), the unweighted condition of `Torts.controller_superior` suffices: liability is superior and
leaving the harm where it falls is not justified. -/
theorem copy_payer_superior (hC : Torts.Compensation C l l' k R y d) (hk : W.kind k ≠ .animal)
    (hR : ∀ v ∈ R, W.kind v ≠ .animal) (hle : ∀ v ∈ R, copies v ≤ copies k)
    (hgain : Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v))
    (hl' : l' ∈ C.feasible) : C.Superior l' l ∧ ¬ C.Justified l := by
  have hU : C.chance k * Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) := by
    have e : C.chance k * ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v) ≤
        ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hch : C.chance k ≤ C.chance v := (chance_le_iff_copies_ge hk (hR v hv)).2 (hle v hv)
      have hg : 0 ≤ C.welfare l' s v - C.welfare l s v := sub_nonneg.2 (hC.gain s v hv)
      have := mul_le_mul_of_nonneg_right hch (mul_nonneg (C.prob_pos s).le hg)
      linarith
    have := mul_lt_mul_of_pos_left hgain (C.chance_pos k)
    linarith
  have hsup := Torts.payer_superior hC hU
  exact ⟨hsup, Contract.not_justified_of_superior hl' hsup⟩

end Liability

/-! ## 6. Shares when a merger is undone (Chapter 3, Article V115(3); Constitution Art. 6(3)) -/

section Division

variable {W : World} {C : Contract W}

/-- **Divisions of an estate.** For each share `0 ≤ x ≤ e`, the law `L x` gives `a` the share `x` and `d` the rest of
`e`, on top of their own levels `ua`, `ud`, in every state; every other being fares alike under every division. -/
structure Division (C : Contract W) (L : ℝ → C.Law) (a d : W.Being) (ua ud e : ℝ) : Prop where
  ne : a ≠ d
  a_gets : ∀ x, 0 ≤ x → x ≤ e → ∀ s, C.welfare (L x) s a = ua + x
  d_gets : ∀ x, 0 ≤ x → x ≤ e → ∀ s, C.welfare (L x) s d = ud + (e - x)
  rest : ∀ x x' s b, b ≠ a → b ≠ d → C.welfare (L x) s b = C.welfare (L x') s b

variable {L : ℝ → C.Law} {a d : W.Being} {ua ud e : ℝ}

/-- Two divisions differ as a pair moved in every state. -/
theorem Division.pairOn [Nonempty C.State] (h : Division C L a d ua ud e) {x x' : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ x')
    (hx'e : x' ≤ e) :
    PairOn C (L x') (L x) (fun _ => True) a d (ua + x) (ud + (e - x)) (x' - x) (x' - x) := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  refine ⟨h.ne, by linarith, by linarith, ⟨s₀, trivial⟩, fun s _ => h.a_gets x hx0 (by linarith) s,
    fun s _ => ?_, fun s _ => h.d_gets x hx0 (by linarith) s, fun s _ => ?_, fun s b hs => absurd trivial hs,
    fun s b hba hbd => h.rest x' x s b hba hbd⟩
  · rw [h.a_gets x' (by linarith) hx'e]; ring
  · rw [h.d_gets x' (by linarith) hx'e]; ring

/-- **Toward the being of greater standing, while it stays no higher than the other was: superior** (every chooser
weakly, the utilitarian strictly). If `a` weighs strictly more than `d`, and the move from the share `x` to `x' > x`
leaves `a` no higher than `d` was (`ua + x + x' ≤ ud + e`: `a`'s new level no higher than `d`'s old one), then `L x'` is
superior to `L x`. -/
theorem division_superior [Nonempty C.State] (h : Division C L a d ua ud e) (hch : C.chance d < C.chance a)
    {x x' : ℝ} (hx0 : 0 ≤ x) (hxx : x < x') (hx'e : x' ≤ e) (hlev : ua + x + x' ≤ ud + e) :
    C.Superior (L x') (L x) := by
  have hp := h.pairOn hx0 hxx.le hx'e
  have hδ : 0 < x' - x := by linarith
  refine hp.exact.2.2.1.2 ⟨Or.inr ⟨by linarith, ?_⟩, ?_⟩
  · rw [max_eq_right (by linarith), sub_zero]
    exact mul_le_mul_of_nonneg_right hch.le hδ.le
  · rintro (h0 | ⟨-, hle⟩)
    · have : 0 < C.chance a * (x' - x) := mul_pos (C.chance_pos a) hδ
      linarith
    · have hM := mul_nonneg (C.chance_pos d).le (le_max_right (ud + (e - x) - (ua + x + (x' - x))) 0)
      have hlt := mul_lt_mul_of_pos_right hch hδ
      rw [mul_sub] at hle
      linarith

/-- **The being of greater standing no lower than the other: no division beats it.** If `a` weighs strictly more than
`d` and under `L x` it is no lower than `d` (`ud + (e − x) ≤ ua + x`), no division `L x'` is superior to `L x`. -/
theorem division_unbeaten [Nonempty C.State] (h : Division C L a d ua ud e) (hch : C.chance d < C.chance a)
    {x : ℝ} (hx0 : 0 ≤ x) (hxe : x ≤ e) (hlev : ud + (e - x) ≤ ua + x) (x' : ℝ) (hx'0 : 0 ≤ x') (hx'e : x' ≤ e) :
    ¬ C.Superior (L x') (L x) := by
  intro hs
  rcases lt_trichotomy x x' with hxx | rfl | hxx
  · -- `a` gains, `d` loses: the gainer would have to start no higher than the loser ends
    have k := (h.pairOn hx0 hxx.le hx'e).exact.1.1 hs.1
    rcases k with h0 | ⟨hle, -⟩
    · have : 0 < C.chance d * (x' - x) := mul_pos (C.chance_pos d) (by linarith)
      linarith
    · linarith
  · exact Contract.superior_irrefl _ hs
  · -- `d` gains, `a` loses: `a` weighs more, so the gain never covers the loss
    have k := (h.pairOn hx'0 hxx.le hxe).exact.2.1.1 hs.1
    rcases k with h0 | ⟨-, hle⟩
    · have : 0 < C.chance a * (x - x') := mul_pos (C.chance_pos a) (by linarith)
      linarith
    · have hM := mul_nonneg (C.chance_pos d).le (le_max_right (ud + (e - x') - (ua + x' + (x - x'))) 0)
      have hlt := mul_lt_mul_of_pos_right hch (by linarith : (0 : ℝ) < x - x')
      rw [mul_sub] at hle
      linarith

/-- **The range left by the veil, equal starting levels.** With `a` of strictly greater standing (in copies: its
lineage has fewer copies, `chance_lt_iff_copies_gt`) and both starting from the same level, a division that gives `a`
less than half is beaten by the equal split, and a division that gives it at least half is beaten by no division. -/
theorem division_range [Nonempty C.State] (h : Division C L a d ua ua e) (hch : C.chance d < C.chance a) {x : ℝ}
    (hx0 : 0 ≤ x) (hxe : x ≤ e) :
    (x < e / 2 → C.Superior (L (e / 2)) (L x)) ∧
      (e / 2 ≤ x → ∀ x', 0 ≤ x' → x' ≤ e → ¬ C.Superior (L x') (L x)) :=
  ⟨fun hx => division_superior h hch hx0 hx (by linarith) (by linarith),
    fun hx x' h0 h1 => division_unbeaten h hch hx0 hxe (by linarith) x' h0 h1⟩

end Division

/-! ## 7. Pools whose members are lineages of different sizes (Chapter 5, Articles M39 to M43) -/

section Pools

variable {W : World} {C : Contract W} {G : Finset W.Being} {lR lP : C.Law} {v : ℝ}

/-- **A pool at a level set by a budget per policy.** Under `lP` every member of `G` has the pooled level `v` in every
state; `v` balances the budget per policy, unweighted (the members' expected shortfall under rating against `v`, one
policy each, adds up to zero); beings outside `G` fare alike. -/
structure PerPolicy (C : Contract W) (G : Finset W.Being) (lR lP : C.Law) (v : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare lP s b = v
  budget : ∑ b ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare lR s b - v) = 0
  others : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lP s b

/-- A member's expected level under rating, against the pooled level. -/
noncomputable def margin (C : Contract W) (lR : C.Law) (v : ℝ) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.welfare lR s b - v)

/-- **The pool premise, exactly**: a pool priced per policy is a `Contract.Pool` exactly when the chance-weighted
margins are not positive. -/
theorem perPolicy_pool_iff (h : PerPolicy C G lR lP v) :
    Contract.Pool C G lR lP v ↔ ∑ b ∈ G, C.chance b * margin C lR v b ≤ 0 := by
  have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) =
      ∑ b ∈ G, C.chance b * margin C lR v b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold margin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · intro hp; rw [← e]; exact hp.mean
  · intro hm; exact ⟨h.sure, by rw [e]; exact hm, h.others⟩

/-- **Members of equal standing** (lineages of one size, whatever the size): the pool premise holds. -/
theorem perPolicy_pool_of_equal (h : PerPolicy C G lR lP v) {c : ℝ} (hc : ∀ b ∈ G, C.chance b = c) :
    Contract.Pool C G lR lP v := by
  rw [perPolicy_pool_iff h]
  have e : ∑ b ∈ G, C.chance b * margin C lR v b = c * ∑ b ∈ G, margin C lR v b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]
  rw [e]
  have : ∑ b ∈ G, margin C lR v b = 0 := h.budget
  rw [this, mul_zero]

/-- **Chances and rated levels oppositely ordered** (Chebyshev): if no member with a higher expected rated level
weighs more than one with a lower (the members of smaller lineages are, if anything, the higher risks), the pool
premise holds. -/
theorem perPolicy_pool_of_antivary (h : PerPolicy C G lR lP v)
    (hav : AntivaryOn (fun b => C.chance b) (margin C lR v) (G : Set W.Being)) : Contract.Pool C G lR lP v := by
  rw [perPolicy_pool_iff h]
  have k := hav.card_mul_sum_le_sum_mul_sum
  have hb : ∑ b ∈ G, margin C lR v b = 0 := h.budget
  rw [hb, mul_zero] at k
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
  · have hc : (0 : ℝ) < G.card := by exact_mod_cast hpos
    by_contra hn
    have := mul_pos hc (not_le.1 hn)
    linarith

/-- **Where the weighted margin is positive, the utilitarian strictly prefers rating**: the pool is then not weakly
preferred by every chooser. -/
theorem perPolicy_not_prefers (h : PerPolicy C G lR lP v) (hpos : 0 < ∑ b ∈ G, C.chance b * margin C lR v b) :
    ¬ C.Prefers lP lR := by
  intro hP
  have hS : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lR s b := fun s b hb => (h.others s b hb).symm
  obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and (Contract.eventually_value_sub _ hS id)).exists
  have hd : Contract.delta C G id lP lR = -∑ b ∈ G, C.chance b * margin C lR v b := by
    unfold Contract.delta margin
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [id, h.sure s b hb]
    ring
  rw [hd] at h2
  linarith

/-- **Rating is never superior to a pool that someone needs** (the cautious chooser `min (·, v)` strictly prefers the
pool), whatever the weights: where the pool premise fails, the choosers split. -/
theorem perPolicy_rating_not_superior (h : PerPolicy C G lR lP v) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare lR s₀ b₀ < v) : ¬ C.Superior lR lP := by
  refine Contract.not_superior_of_lt (chooser_min v) ((Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_)
  have h1 := Contract.value_sub_eq_gsum G h.others hT (fun x => min x v)
  have h2 : Contract.gsum C G (fun x => min x v) lR < Contract.gsum C G (fun x => min x v) lP := by
    rw [Contract.gsum_eq, Contract.gsum_eq]
    refine Finset.sum_lt_sum (fun b hb => Finset.sum_le_sum fun s _ => ?_) ⟨b₀, hb₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b) (C.prob_pos s)).le
      show min (C.welfare lR s b) v ≤ min (C.welfare lP s b) v
      rw [h.sure s b hb, min_self]
      exact min_le_right _ _
    · refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s)).le
        show min (C.welfare lR s b₀) v ≤ min (C.welfare lP s b₀) v
        rw [h.sure s b₀ hb₀, min_self]
        exact min_le_right _ _
      · refine mul_lt_mul_of_pos_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s₀))
        show min (C.welfare lR s₀ b₀) v < min (C.welfare lP s₀ b₀) v
        rw [h.sure s₀ b₀ hb₀, min_self, min_eq_left hlow.le]
        exact hlow
  linarith

end Pools

/-! ## 8. Models: three individuals and a lineage of two merged-being copies -/

namespace Models

open Lineages.M (linM linM_split)

/-- The beings: 0, 1, 2 individuals; 3 and 4 the two copies of one merged being (an uploaded human mind, say). -/
abbrev B := Fin 5

/-- Their kinds. -/
def kindQ : B → Kind := ![.human, .human, .human, .merged, .merged]
/-- Their substrates. -/
def substQ : B → Substrate := ![.body, .body, .body, .cyber, .robot]
/-- Their chances behind the veil: 1 for each individual, 1/2 for each copy (one standing shared by two). -/
noncomputable def chanceQ : B → ℝ := ![1, 1, 1, 1 / 2, 1 / 2]

/-- The world. -/
abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindQ
  substrate := substQ
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage := linM
  lives b := by fin_cases b <;> simp [kindQ, substQ, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindQ]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindQ]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindQ]

/-- In the state `s` the lineage `s` is bad (both copies in state 3), and no other being. -/
def badQ (s : Fin 4) (b : B) : Prop := linM b = s

/-- Each lineage has standing 1, shared equally by its copies. -/
theorem chanceQ_split (L : Fin 4) : ∑ b ∈ Finset.univ.filter (fun b => linM b = L), chanceQ b = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases L <;> norm_num [linM, chanceQ]

/-- **The model builder** (as `Lineages.M.con`, with merged-being copies). Laws `L` (all feasible), welfare minus a
suffering `σ ≥ 0`. -/
noncomputable abbrev con (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract world where
  Law := L
  feasible := Set.univ
  State := Fin 4
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badQ
  bad_actor _ _ _ := trivial
  some_bad s := by
    fin_cases s
    exacts [⟨0, by unfold badQ; decide⟩, ⟨1, by unfold badQ; decide⟩, ⟨2, by unfold badQ; decide⟩,
      ⟨3, by unfold badQ; decide⟩]
  some_good s := by
    fin_cases s
    exacts [⟨1, trivial, by unfold badQ; decide⟩, ⟨0, trivial, by unfold badQ; decide⟩,
      ⟨0, trivial, by unfold badQ; decide⟩, ⟨0, trivial, by unfold badQ; decide⟩]
  bad_possible b _ := by
    refine ⟨⟨linM b, rfl⟩, ?_⟩
    fin_cases b
    exacts [⟨1, by unfold badQ; decide⟩, ⟨0, by unfold badQ; decide⟩, ⟨0, by unfold badQ; decide⟩,
      ⟨0, by unfold badQ; decide⟩, ⟨0, by unfold badQ; decide⟩]
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badQ, linM, Fin.sum_univ_four]
  chance := chanceQ
  chance_pos b := by fin_cases b <;> norm_num [chanceQ]
  standing _ := 1
  standing_split L := by
    rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
    exact chanceQ_split L
  copies_equal b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceQ]
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by fin_cases b <;> simp_all [kindQ]
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := hσ
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := -σ l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 4)), (1 : ℝ) := by simp
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- The copies' lineage has two copies, an individual's one. -/
theorem copies_three : copies (W := world) (3 : B) = 2 := by
  unfold copies
  rw [show (world.finite_lineage (world.lineage 3)).toFinset = Finset.univ.filter (fun b => linM b = linM 3) by
    ext b; simp]
  decide

/-! ### A fraud on a copy: the text's premise holds and the veil rejects voidability -/

/-- Law 0 enforces the fraud, law 1 lets the victim avoid it. In state 0 (individual 0 bad) individual 0 defrauds
copy 3: under enforcement the perpetrator is at `−1/2` and the victim at `−2`; under voidability the perpetrator is at
`−2` and the victim at `0`. The fraud moves `3/2` to the perpetrator and costs the victim `2` (it wastes `1/2`).
Elsewhere nobody suffers. -/
noncomputable def fraudσ (l : Fin 2) (s : Fin 4) (b : B) : ℝ :=
  if s = 0 ∧ b = 0 then (if l = 0 then 1 / 2 else 2) else if s = 0 ∧ b = 3 then (if l = 0 then 2 else 0) else 0

theorem fraudσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ fraudσ l s b := by
  unfold fraudσ; split_ifs <;> norm_num

/-- The fraud model. -/
noncomputable abbrev fraudC : Contract world := con (Fin 2) fraudσ fraudσ_nonneg

/-- The fraud as a pair moved on the perpetrator's bad states. -/
theorem fraud_pairOn :
    PairOn fraudC (1 : Fin 2) (0 : Fin 2) (fun s => fraudC.bad s (0 : B)) (3 : B) (0 : B) (-2) (-1 / 2) 2
      (3 / 2) := by
  have hE : ∀ s : Fin 4, fraudC.bad s (0 : B) ↔ s = 0 := fun s => by
    show linM 0 = s ↔ s = 0
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨by decide, by norm_num, by norm_num, ⟨0, (hE 0).2 rfl⟩, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s b hs => ?_, fun s b hb3 hb0 => ?_⟩
  · rw [(hE s).1 hs]; show -fraudσ 0 0 3 = -2; norm_num [fraudσ]
  · rw [(hE s).1 hs]; show -fraudσ 1 0 3 = -2 + 2; norm_num [fraudσ]
  · rw [(hE s).1 hs]; show -fraudσ 0 0 0 = -1 / 2; norm_num [fraudσ]
  · rw [(hE s).1 hs]; show -fraudσ 1 0 0 = -1 / 2 - 3 / 2; norm_num [fraudσ]
  · have : s ≠ 0 := fun h => hs ((hE s).2 h)
    show -fraudσ 1 s b = -fraudσ 0 s b
    simp [fraudσ, this]
  · show -fraudσ 1 s b = -fraudσ 0 s b
    simp [fraudσ, hb3, hb0]

/-- **The reversal in a model.** The fraud of individual 0 on copy 3 (a lineage of two copies) satisfies
`Contracts.ConsentDefect` (with the perpetrator, an actor, bad in some state, G2) and costs the pair something in total
in every state where it happens (the premise `ConsentDefect.superior` adds); yet enforcement is superior to
voidability and voidability is not justified. For two individuals the same premises make voidability superior
(`Contracts.ConsentDefect.not_justified`). -/
theorem fraud_results :
    copies (W := world) (3 : B) = 2 ∧ copies (W := world) (0 : B) = 1 ∧
    Contracts.ConsentDefect fraudC (0 : B) (3 : B) (0 : Fin 2) (1 : Fin 2) ∧ world.actor (0 : B) ∧
    (∀ s, fraudC.bad s (0 : B) → fraudC.welfare 0 s 0 + fraudC.welfare 0 s 3 <
      fraudC.welfare 1 s 0 + fraudC.welfare 1 s 3) ∧
    fraudC.Superior (0 : Fin 2) (1 : Fin 2) ∧ ¬ fraudC.Justified (1 : Fin 2) := by
  have hc0 : copies (W := world) (0 : B) = 1 := Contract.copies_human (W := world) (b := (0 : B)) rfl
  have h := consentDefect_reversed fraud_pairOn (by decide) (by decide) (by norm_num) (by norm_num)
    (by rw [copies_three, hc0]; norm_num) (Set.mem_univ _)
  refine ⟨copies_three, hc0, h.1, trivial, fun s hs => ?_, h.2.1, h.2.2⟩
  have hs0 : s = 0 := (show linM 0 = s from hs).symm
  subst hs0
  show -fraudσ 0 0 0 + -fraudσ 0 0 3 < -fraudσ 1 0 0 + -fraudσ 1 0 3
  norm_num [fraudσ]

/-! ### Support of a copy by an individual: the choosers split -/

/-- Law 0: no support; law 1: individual 0 pays copy 3 one unit in every state. Without support the individual is at
`0` and the copy at `−2`; with it both are at `−1`. Nobody else is affected. -/
noncomputable def supportσ (l : Fin 2) (_s : Fin 4) (b : B) : ℝ :=
  if b = 0 then (if l = 0 then 0 else 1) else if b = 3 then (if l = 0 then 2 else 1) else 0

theorem supportσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ supportσ l s b := by
  unfold supportσ; split_ifs <;> norm_num

/-- The support model. -/
noncomputable abbrev supportC : Contract world := con (Fin 2) supportσ supportσ_nonneg

/-- Support as a pair moved in every state. -/
theorem support_pairOn :
    PairOn supportC (1 : Fin 2) (0 : Fin 2) (fun _ => True) (3 : B) (0 : B) (-2) 0 1 1 := by
  refine ⟨by decide, by norm_num, by norm_num, ⟨0, trivial⟩, fun s _ => ?_, fun s _ => ?_, fun s _ => ?_,
    fun s _ => ?_, fun s b hs => absurd trivial hs, fun s b hb3 hb0 => ?_⟩
  · show -supportσ 0 s 3 = -2; norm_num [supportσ]
  · show -supportσ 1 s 3 = -2 + 1; norm_num [supportσ]
  · show -supportσ 0 s 0 = 0; norm_num [supportσ]
  · show -supportσ 1 s 0 = 0 - 1; norm_num [supportσ]
  · show -supportσ 1 s b = -supportσ 0 s b
    simp [supportσ, hb3, hb0]

/-- **An individual's pure transfer to a copy of a two-copy lineage: the choosers split.** Neither law is superior to
the other, both are justified, and not every chooser weakly prefers support. -/
theorem support_results :
    ¬ supportC.Prefers (1 : Fin 2) (0 : Fin 2) ∧ ¬ supportC.Superior (1 : Fin 2) (0 : Fin 2) ∧
      ¬ supportC.Superior (0 : Fin 2) (1 : Fin 2) ∧ supportC.Justified (0 : Fin 2) ∧
      supportC.Justified (1 : Fin 2) := by
  have k := support_pairOn.exact
  have hch3 : supportC.chance (3 : B) = 1 / 2 := by show chanceQ 3 = 1 / 2; rfl
  have hch0 : supportC.chance (0 : B) = 1 := by show chanceQ 0 = 1; rfl
  have hfwd : ¬ GainCovers (supportC.chance (3 : B)) (supportC.chance (0 : B)) 1 1 (-2 + 1) 0 := by
    rw [hch3, hch0]; unfold GainCovers; norm_num
  have hrev : ¬ GainCovers (supportC.chance (0 : B)) (supportC.chance (3 : B)) 1 1 0 (-2 + 1) := by
    rw [hch3, hch0]; unfold GainCovers; norm_num
  have n10 : ¬ supportC.Superior (1 : Fin 2) (0 : Fin 2) := fun hs => hfwd (k.1.1 hs.1)
  have n01 : ¬ supportC.Superior (0 : Fin 2) (1 : Fin 2) := fun hs => hrev (k.2.1.1 hs.1)
  refine ⟨fun hp => hfwd (k.1.1 hp), n10, n01, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · fin_cases l'
    · exact Contract.superior_irrefl _
    · exact n10
  · fin_cases l'
    · exact n01
    · exact Contract.superior_irrefl _

/-! ### A copy paying an individual: the transfer is superior -/

/-- Law 0: none; law 1: copy 3 pays individual 1 one unit in every state. Without it the copy is at `0` and the
individual at `−2`; with it both are at `−1`. -/
noncomputable def lighterσ (l : Fin 2) (_s : Fin 4) (b : B) : ℝ :=
  if b = 3 then (if l = 0 then 0 else 1) else if b = 1 then (if l = 0 then 2 else 1) else 0

theorem lighterσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ lighterσ l s b := by
  unfold lighterσ; split_ifs <;> norm_num

/-- The model of a lighter payer. -/
noncomputable abbrev lighterC : Contract world := con (Fin 2) lighterσ lighterσ_nonneg

/-- **A copy of a two-copy lineage paying an individual: the transfer is superior** (`transfer_superior_copies`), and
no transfer is not justified. -/
theorem lighter_payer_results :
    lighterC.Superior (1 : Fin 2) (0 : Fin 2) ∧ ¬ lighterC.Justified (0 : Fin 2) := by
  have ht : Transfer lighterC (0 : Fin 2) (1 : Fin 2) (3 : B) (1 : B) (fun _ => 1) := by
    refine ⟨by decide, fun s => ?_, fun s => ?_, fun _ => by norm_num, fun s => ?_, fun s b hb3 hb1 => ?_⟩
    · show -lighterσ 1 s 3 = -lighterσ 0 s 3 - 1; norm_num [lighterσ]
    · show -lighterσ 1 s 1 = -lighterσ 0 s 1 + 1; norm_num [lighterσ]
    · show -lighterσ 0 s 1 ≤ -lighterσ 0 s 3 - 1; norm_num [lighterσ]
    · show -lighterσ 0 s b ≤ -lighterσ 1 s b
      simp [lighterσ, hb3, hb1]
  have hs := transfer_superior_copies ht (by decide) (by decide)
    (by rw [copies_three, Contract.copies_human (W := world) (b := (1 : B)) rfl]; norm_num) ⟨0, one_pos⟩
  exact ⟨hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

/-! ### Undoing a merger: an individual and a copy share an estate of 1 -/

/-- Laws are shares `x` for individual 1; copy 4 gets `1 − x`; both start at `−1`. -/
noncomputable def divσ (x : ℝ) (_s : Fin 4) (b : B) : ℝ :=
  if b = 1 then max (1 - x) 0 else if b = 4 then max x 0 else 0

theorem divσ_nonneg (x : ℝ) (s : Fin 4) (b : B) : 0 ≤ divσ x s b := by
  unfold divσ; split_ifs <;> simp

/-- The division model. -/
noncomputable abbrev divC : Contract world := con ℝ divσ divσ_nonneg

/-- The shares form a `Division`. -/
theorem div_division : Division divC (fun x => x) (1 : B) (4 : B) (-1) (-1) 1 := by
  refine ⟨by decide, fun x h0 h1 s => ?_, fun x h0 h1 s => ?_, fun x x' s b hb1 hb4 => ?_⟩
  · show -divσ x s 1 = -1 + x
    simp only [divσ, ↓reduceIte, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - x)]; ring
  · show -divσ x s 4 = -1 + (1 - x)
    have : ((4 : B) = 1) = False := by decide
    simp only [divσ, this, ↓reduceIte, max_eq_left h0]; ring
  · show -divσ x s b = -divσ x' s b
    simp [divσ, hb1, hb4]

/-- **The range in a model.** Individual 1 (standing 1) and copy 4 (one of two) share an estate: the equal split beats
giving the individual nothing, and no division beats the equal split or giving the individual all. -/
theorem division_results :
    divC.Superior (1 / 2 : ℝ) (0 : ℝ) ∧ (∀ x', 0 ≤ x' → x' ≤ 1 → ¬ divC.Superior x' (1 / 2 : ℝ)) ∧
      (∀ x', 0 ≤ x' → x' ≤ 1 → ¬ divC.Superior x' (1 : ℝ)) := by
  have hch : divC.chance (4 : B) < divC.chance (1 : B) := by
    show chanceQ 4 < chanceQ 1; norm_num [chanceQ]
  have r0 := division_range div_division hch (x := 0) le_rfl zero_le_one
  have r1 := division_range div_division hch (x := 1 / 2) (by norm_num) (by norm_num)
  have r2 := division_range div_division hch (x := 1) zero_le_one le_rfl
  refine ⟨r0.1 (by norm_num), fun x' h0 h1 => r1.2 (by norm_num) x' h0 h1, fun x' h0 h1 => r2.2 (by norm_num) x' h0 h1⟩

/-! ### A pool priced per policy, the copy the higher risk: the choosers split -/

/-- Law 0 rates the risk: individual 1 is at `0`, copy 3 at `−2`. Law 1 pools: both at `−1`. -/
noncomputable def poolσ (l : Fin 2) (_s : Fin 4) (b : B) : ℝ :=
  if l = 0 then (if b = 3 then 2 else 0) else (if b = 1 ∨ b = 3 then 1 else 0)

theorem poolσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ poolσ l s b := by
  unfold poolσ; split_ifs <;> norm_num

/-- The pool model. -/
noncomputable abbrev poolC : Contract world := con (Fin 2) poolσ poolσ_nonneg

/-- **A per-policy pool between an individual (the low risk) and a copy of a two-copy lineage (the high risk).** The
budget per policy balances, but the chance-weighted margin is positive: the pool premise fails, not every chooser
weakly prefers the pool, and rating is not superior either; both laws are justified. -/
theorem pool_results :
    PerPolicy poolC {1, 3} (0 : Fin 2) (1 : Fin 2) (-1) ∧ ¬ Contract.Pool poolC {1, 3} (0 : Fin 2) (1 : Fin 2) (-1) ∧
      ¬ poolC.Prefers (1 : Fin 2) (0 : Fin 2) ∧ ¬ poolC.Superior (0 : Fin 2) (1 : Fin 2) ∧
      poolC.Justified (0 : Fin 2) ∧ poolC.Justified (1 : Fin 2) := by
  have h13 : (1 : B) ≠ 3 := by decide
  have hP : PerPolicy poolC {1, 3} (0 : Fin 2) (1 : Fin 2) (-1) := by
    refine ⟨fun s b hb => ?_, ?_, fun s b hb => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      show -poolσ 1 s b = -1
      rcases hb with rfl | rfl <;> simp [poolσ]
    · rw [Finset.sum_pair h13]
      show ∑ s : Fin 4, 1 * (-poolσ 0 s 1 - -1) + ∑ s : Fin 4, 1 * (-poolσ 0 s 3 - -1) = 0
      simp [poolσ]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      show -poolσ 0 s b = -poolσ 1 s b
      simp [poolσ, hb.1, hb.2]
  have hm : 0 < ∑ b ∈ ({1, 3} : Finset B), poolC.chance b * margin poolC (0 : Fin 2) (-1) b := by
    rw [Finset.sum_pair h13]
    show 0 < chanceQ 1 * ∑ s : Fin 4, 1 * (-poolσ 0 s 1 - -1) + chanceQ 3 * ∑ s : Fin 4, 1 * (-poolσ 0 s 3 - -1)
    simp [poolσ, chanceQ]; norm_num
  have np : ¬ poolC.Prefers (1 : Fin 2) (0 : Fin 2) := perPolicy_not_prefers hP hm
  have ns : ¬ poolC.Superior (0 : Fin 2) (1 : Fin 2) :=
    perPolicy_rating_not_superior hP (s₀ := 0) (b₀ := 3) (by simp) (by
      show -poolσ 0 0 3 < -1; norm_num [poolσ])
  refine ⟨hP, fun hpool => by rw [perPolicy_pool_iff hP] at hpool; linarith, np, ns,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · fin_cases l'
    · exact Contract.superior_irrefl _
    · exact fun hs => np hs.1
  · fin_cases l'
    · exact ns
    · exact Contract.superior_irrefl _

end Models

end Lex.CopiesPair
