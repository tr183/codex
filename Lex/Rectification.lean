/-
Lex.Rectification: rectification of past injustice, indigenous peoples, transitional justice.
The model builder is `Worlds.Space4.spaceC` (formerly `Space.Models.spaceC`) and `share_loss` is the core's
`Contract.share_loss`. Articles 002.83, 002.84, 005.48 and 008.61.

IMPORTS: `Lex.Transitions`. It brings `Lex.PropertyII` and
`Lex.Space` (Barzel's race; the model builder every model here uses is `Worlds.Space4.spaceC`), `Lex.Property`, `Lex.TaxBases`,
`Lex.Lineages` (`Lineages.nonsharer_sanction_rejected`) and `Lex.Criminal`. Results of Lex.Polities, Lex.Peace,
Lex.WarLaw, Lex.Treaties, Lex.EqualityII and Lex.Succession are not imported (not needed).

PREMISES. The veil (`Contract.Justified`); G1–G3 (every model has four actors and one bad actor per state:
`Worlds.Space4.spaceC_badMinority`); I1 (an actor does what pays it: a holder invests, a regime hands over, a
perpetrator discloses, exactly when that pays it); L1 (`Contract.able_scope`). "Every chooser" means every increasing
concave φ (Rawls and Harsanyi at once); where fewer, the theorem says which. Premises introduced, each as hypotheses:
VALUES (the original owner's and the present holder's values `vo`, `vh` of a thing taken; the owner's falls and the
holder's reliance rises with time: SUPERSESSION); PERSISTING LOSS (a wrong's lasting effect shows in its successors'
welfare, so a transfer by need reaches it); ESTATE (a claim passes through the estate, split among successors);
NO DEADWEIGHT (the general revenue costs no more than its amount); CARE `α ≤ 1` (a decider weighs a burden on its
descendant at most as one on itself); the regime's values of handing over and of clinging `uH`, `uC` (BAND);
ONE-SHOT (no later regime anticipates the deal) and DEEP LOSS (victims of undeterred crimes fall below the sanctioned
official); the chance `q` of expropriation (TITLE); the bargaining success `β` and the assessed value `a` (FPIC).

WHAT IS DERIVED
(1) Restitution or compensation (002.83). Restitution in kind is efficient exactly when the owner (or its successor)
  values the thing at least as the present holder does; otherwise compensation at the owner's value leaves the owner
  as well off and the holder better (`rule_total`, `restitution_wastes`, `compensation_owner_same`). With the owner's
  value falling and the holder's reliance rising, the window for restitution is an initial stretch of time
  (`restitution_window`), after which compensation for ever supersedes it (`supersession`; Waldron 1992). Veil:
  `Models.compensation_consistent` (every chooser, Pareto), `Models.restitution_needed` (VALUES needed).
(2) Who receives (002.83). A rectification budget given by need (the persisting loss) is weakly preferred by EVERY
  chooser to the same budget given by descent, whenever some descendants are not worse off and some non-descendants
  are (`need_beats_descent`); veil: `Models.need_consistent` (descent not justified). Claims pass through the estate:
  split among successors they total the original claim whatever the number of heirs or copies (`estate_split`); one
  full claim per heir grows without bound over generations (`perHeir_unbounded`) and one per copy multiplies with
  forking (`fork_inflates`).
(3) Who pays (002.83, 005.48). A continuing wrongdoer (a polity, an entity) that expects to rectify is deterred
  exactly when its gain is at most the expected payment (`Deterred`), less the later the payment (`delay_weakens`,
  `deterred_of_later`), never if nothing is ever paid (`never_rectified_undeters`). A descendant who holds the gain
  repays it (`heir_repays_gain`, from Transitions' `legacy_liability`; `legacy_capped` cited); a burden beyond it
  spread over the general revenue is weakly preferred by every chooser where revenue costs no more than its amount (`spread_beats_heir`;
  veil: `Models.heir_consistent`), and with a deadweight the choosers split (`Models.heir_split`). A burden on a
  descendant buys deterrence only at `1/α` the cost of a sanction on the reachable decider (`heir_burden_dearer`),
  and a burden on a being who did not share the act is rejected (`heir_sanction_rejected`, from
  `Lineages.nonsharer_sanction_rejected`): no inherited guilt.
(4) Indigenous peoples (002.84, 008.61). A level defined by membership cannot handle a task that affects a
  non-member (`membership_level_unable`, L1): self-government covers the members' own affairs. Insecure title chills
  worthwhile investment (`insecure_chills`); securer title never lowers it (`secure_invests_more`). Consent for
  projects on a people's land: consent never wastes (`consent_never_wastes`) but loses good projects when bargaining
  fails (`veto_holdout_loss`); a taking at an assessed value below the people's own loses value (`taking_overtakes`)
  and leaves the people worse off (`taking_people_loss`); with exact assessment it is efficient
  (`taking_exact_efficient`).
(5) Transitional justice (005.48). The outgoing regime hands over exactly when the sanction is within the band
  `uH - uC` (`handsOver_iff`); the most deterring sanction that buys the handover is `min S (uH - uC)`
  (`best_sanction`); no amnesty is needed where the full sanction is within the band (`no_amnesty_needed`); none
  buys anything where handing over loses even with impunity (`amnesty_buys_nothing`); a blanket amnesty is beaten by
  the band sanction (`blanket_dominated`). Under discretion the band falls as entrenchment rises, so the regime's
  handover value rises one for one with its power to cling (`discretion_rewards_entrenchment`,
  `discretion_handover_value`); a bar fixed at a level above makes it independent (`bar_handover_value`). Truth
  commissions: a perpetrator discloses exactly when the disclosure sanction plus its cost is at most the expected
  sanction for silence (`Discloses`); blanket amnesty buys no disclosure (`blanket_no_disclosure`); a conditional
  amnesty does and keeps a sanction (`conditional_discloses`). Lustration: removal by membership removes innocents
  (`membership_removes_innocents`); vetting by conduct beats it exactly when `π α h + v ≤ (1 - π)(1 - β) c`
  (`vetting_beats_all_iff`). Veil: `Models.deal_consistent` (one-shot, deep loss: the deal is Pareto-better than the
  failed bar and superior to blanket amnesty for every chooser), `Models.bar_wins_with_anticipation` (ONE-SHOT
  needed), `Models.blanket_wins_shallow` (DEEP LOSS needed), `Models.deal_bar_split` (the choosers split).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. Whether a conditional deal beats a credible bar when later regimes anticipate it: the choosers split
   (`Models.deal_bar_split`). DEFAULT: no amnesty granted by the polity itself; sentence reductions (never impunity,
   never disqualification from office) only on full disclosure and handover, by the independent court above.
2. A descendant's burden beyond the gain it holds, where revenue has a deadweight: the choosers split
   (`Models.heir_split`). DEFAULT: the general revenue (no inherited guilt).
3. The bargaining success `β` and the assessment error decide consent against taking: a weighing. DEFAULT: the
   people's consent; a taking only by a level reaching all affected, on a court's finding that negotiation failed, at
   the people's full value.
4. The length of the restitution window: a weighing for the legislature, shaped by `restitution_window` and
   `PropertyII.period_anti_proof` (cited).
-/
import Lex.Transitions

open Finset

namespace Lex.Rectification

open Contract

/-! ## 1. Restitution or compensation; supersession (002.83)

A thing (land, say) was taken from an owner and is now held by a holder. The owner (or its successor) values it at
`vo`, the holder at `vh` (its reliance: what it built, where it lives). Restitution in kind gives the owner the thing;
compensation leaves it with the holder, who pays the owner `vo`. -/

section Restitution

/-- The total value of the thing under the rule "restitution where the owner values it at least as much, otherwise
compensation at the owner's value": the thing ends with whoever values it more. -/
noncomputable def ruleTotal (vo vh : ℝ) : ℝ := max vo vh

/-- **The rule puts the thing where it is worth most (clean).** Its total is at least that of restitution in kind
(`vo`) and at least that of leaving the thing with the holder (`vh`). -/
theorem rule_total (vo vh : ℝ) : vo ≤ ruleTotal vo vh ∧ vh ≤ ruleTotal vo vh :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- **Restitution in kind wastes where the holder values the thing more (clean).** Its total `vo` is then strictly
below the rule's. -/
theorem restitution_wastes {vo vh : ℝ} (h : vo < vh) : vo < ruleTotal vo vh := by
  unfold ruleTotal; rw [max_eq_right h.le]; exact h

/-- **Compensation leaves the owner as well off and the holder better off (clean).** Where `vo ≤ vh`, compensation at
the owner's value gives the owner `vo` (as restitution does) and the holder `vh - vo ≥ 0` (restitution gives it
nothing): for every chooser, compensation is weakly preferred. -/
theorem compensation_owner_same {φ : ℝ → ℝ} (hφ : Chooser φ) {vo vh o h : ℝ} (hle : vo ≤ vh) :
    φ (o + vo) + φ h ≤ φ (o + vo) + φ (h + (vh - vo)) := by
  have : φ h ≤ φ (h + (vh - vo)) := hφ.1 (by linarith)
  linarith

/-- **The restitution window is an initial stretch of time (clean).** If the owner's value of the thing in kind falls
with time (`Antitone vo`: attachment fades with the generations, Waldron's supersession) and the holder's rises
(`Monotone vh`: reliance accumulates), then if restitution in kind is efficient at time `t` it is efficient at every
earlier time. -/
theorem restitution_window {vo vh : ℕ → ℝ} (ho : Antitone vo) (hh : Monotone vh) {t t' : ℕ} (htt : t' ≤ t)
    (h : vh t ≤ vo t) : vh t' ≤ vo t' :=
  (hh htt).trans (h.trans (ho htt))

/-- **Supersession (clean).** Under the same premises, once the holder values the thing more than the owner, it does so
at every later time: the claim in kind is superseded for good, and only compensation remains. -/
theorem supersession {vo vh : ℕ → ℝ} (ho : Antitone vo) (hh : Monotone vh) {t0 : ℕ} (h : vo t0 < vh t0) :
    ∀ t, t0 ≤ t → vo t < vh t :=
  fun _ ht => lt_of_le_of_lt (ho ht) (lt_of_lt_of_le h (hh ht))

end Restitution

/-! ## 2. Who receives: need, descent, estates (002.83)

Four groups: descendants of the wronged who are still worse off (`wP`), descendants who are not (`wR`), others who are
worse off (`wP`) and others who are not (`wR`), with `wP ≤ wR`. A budget of two transfers `x` goes either to the two
descendants (by descent) or to the two who are worse off (by need). -/

section Receivers

/-- **Need beats descent (every chooser).** For every increasing concave chooser, the budget given to the two beings
who are worse off is weakly preferred to the same budget given to the two descendants, one of whom is not worse off:
`φ (wP + x) + φ (wR + x) + φ wP + φ wR ≤ φ (wP + x) + φ wR + φ (wP + x) + φ wR`. Equal for the utilitarian; strictly
for a chooser that is strictly concave between `wP` and `wR + x`. Where every descendant is worse off and no one else
is, the two rules coincide: descent is then the whole information (EqualityII's `groupRule_best`). -/
theorem need_beats_descent {φ : ℝ → ℝ} (hφ : Chooser φ) {wP wR x : ℝ} (hx : 0 ≤ x) (hPR : wP ≤ wR) :
    φ (wP + x) + φ (wR + x) + φ wP + φ wR ≤ φ (wP + x) + φ wR + φ (wP + x) + φ wR := by
  have := chooser_incr hφ (a := wP) (b := wP + x) (c := wR) (d := wR + x) hPR (by linarith) (by ring)
  linarith

/-- **An estate's claim, split among successors, is the claim (clean).** However many heirs (or copies of a wronged
lineage) share it equally, the shares add up to the original claim `c`. -/
theorem estate_split (c : ℝ) {n : ℕ} (hn : 0 < n) : ∑ _i : Fin n, c / n = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **One full claim per heir grows without bound (clean).** If every successor inherits the whole claim `c > 0` and
each generation has `b ≥ 2` successors per ancestor, the claims after `g` generations total `c * b ^ g`, which
exceeds every bound: perpetual per-capita claims are unbounded. -/
theorem perHeir_unbounded {c : ℝ} (hc : 0 < c) {b : ℕ} (hb : 2 ≤ b) (M : ℝ) : ∃ g : ℕ, M < c * (b : ℝ) ^ g := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  obtain ⟨g, hg⟩ := pow_unbounded_of_one_lt (M / c) hb1
  refine ⟨g, ?_⟩
  have := (div_lt_iff₀ hc).1 hg
  linarith

/-- **One claim per copy multiplies with forking (clean).** A wronged lineage that forks into `k ≥ 2` copies, each
holding the whole claim `c > 0`, would claim `k c > c`: the claim belongs to the lineage, split among its copies
(`estate_split`), as the dilution rule splits standing. -/
theorem fork_inflates {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) : c < k * c := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Receivers

/-! ## 3. Who pays (002.83, 005.48)

A continuing wrongdoer (a polity, a company) takes a gain `g` from a wrong. With chance `p` it is made to rectify the
harm `R`, `T` periods later, discounted by `δ ∈ [0, 1]` per period. -/

section Payers

/-- A self-interested wrongdoer is deterred when its gain is at most the expected, discounted rectification. -/
def Deterred (g p δ R : ℝ) (T : ℕ) : Prop := g ≤ p * δ ^ T * R

/-- **Late rectification deters less (clean).** The expected discounted payment falls with the delay `T`. -/
theorem delay_weakens {δ p R : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hp : 0 ≤ p) (hR : 0 ≤ R) {T T' : ℕ} (h : T ≤ T') :
    p * δ ^ T' * R ≤ p * δ ^ T * R := by
  have : δ ^ T' ≤ δ ^ T := pow_le_pow_of_le_one h0 h1 h
  have hpR : 0 ≤ p * R := mul_nonneg hp hR
  nlinarith

/-- **A wrongdoer deterred by later rectification is deterred by earlier (clean).** -/
theorem deterred_of_later {g δ p R : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hp : 0 ≤ p) (hR : 0 ≤ R) {T T' : ℕ}
    (h : T ≤ T') (hd : Deterred g p δ R T') : Deterred g p δ R T :=
  hd.trans (delay_weakens h0 h1 hp hR h)

/-- **No rectification, no deterrence (clean).** A wrong with any gain is never deterred if nothing is ever paid. -/
theorem never_rectified_undeters {g δ R : ℝ} (hg : 0 < g) (T : ℕ) : ¬ Deterred g 0 δ R T := by
  unfold Deterred; simp; linarith

/-- **The heir repays the gain it holds (every chooser; Transitions' `legacy_liability` read for successors).** An
heir who holds a wrongful gain `g` and repays the rectification `c ≤ g` from it, rather than a fund raising `k` from
each of `n + 1` beings (`c ≤ (n + 1) k`), is weakly preferred by every chooser: what is returned is an unentitled
gain, not a sanction. -/
theorem heir_repays_gain {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g c k : ℝ} (hk : 0 ≤ k)
    (hck : c ≤ (n + 1) * k) (hg : c ≤ g) :
    n * φ (w - k) + φ (w + g - k) ≤ n * φ w + φ (w + g - c) :=
  Transitions.legacy_liability hφ hk hck hg

/-- **A burden beyond the gain held, spread over the revenue (every chooser).** With no deadweight, a burden `c` laid
on one descendant (who already returned what it holds of the gain, so starts at the common `w`) is weakly worse for
every chooser than the same burden spread over the descendant and `n` others:
`n φ w + φ (w - c) ≤ (n + 1) φ (w - c / (n + 1))`. -/
theorem spread_beats_heir {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} (hn : 0 < n) {w c : ℝ} (hc : 0 ≤ c) :
    n * φ w + φ (w - c) ≤ (n + 1) * φ (w - c / (n + 1)) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hx : 0 ≤ c * n / (n + 1) := div_nonneg (mul_nonneg hc hnpos.le) hn1.le
  have e1 : w - c + c * n / (n + 1) = w - c / (n + 1) := by field_simp; ring
  have e2 : w - c * n / (n + 1) / n = w - c / (n + 1) := by field_simp
  have key := Contract.share_loss hφ (n := n) hn (wL := w - c) (wG := w) (x := c * n / (n + 1)) hx
    (by rw [e1, e2])
  rw [e1, e2] at key
  linarith

/-- **A burden on a descendant is dearer than a sanction on the decider (clean).** A decider who weighs its
descendant's welfare at `α ∈ (0, 1]` of its own is deterred by a burden `B` on the descendant only as by `α B` on
itself; the deterrence a sanction `s` on the reachable decider gives needs a burden `s / α ≥ s` on the descendant. -/
theorem heir_burden_dearer {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 0 ≤ s) : s ≤ s / α ∧ α * (s / α) = s := by
  refine ⟨(le_div_iff₀ hα0).2 (by nlinarith), by field_simp⟩

/-- **No inherited guilt (every chooser; from `Lineages.nonsharer_sanction_rejected`).** A law that lays a burden on a
being who did not share the wrongful act (a descendant, a later copy, a later member), and changes nothing for anyone
else, is rejected: some feasible law without the burden is better for that being and no worse for any other. -/
theorem heir_sanction_rejected {W : World} {C : Contract W} {l l' : C.Law} {heir : W.Being} (hl' : l' ∈ C.feasible)
    (hc : ∀ s, C.welfare l s heir ≤ C.welfare l' s heir) (hlt : ∃ s, C.welfare l s heir < C.welfare l' s heir)
    (hout : ∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) : ¬ C.Justified l :=
  Lineages.nonsharer_sanction_rejected hl' hc hlt hout

end Payers

/-! ## 4. Indigenous peoples (002.84, 008.61)

Self-government as a level defined by membership (Lex.Polities' clubs; Const. Art. 111); collective title; consent
for projects on a people's land. -/

section Peoples

/-- **A membership level cannot handle a task that reaches a non-member (L1).** If a task affects a being outside a
level's reach (its members), that level is not able to handle it: a people's self-government covers the tasks that
affect its members, and a task reaching others goes to a level that reaches them too (`Contract.able_scope`). -/
theorem membership_level_unable {W : World} {C : Contract W} {j : C.Level} {t : C.Task} {b : W.Being}
    (hb : b ∈ C.affected t) (hn : b ∉ C.scope j) : ¬ C.able j t :=
  fun h => hn (C.able_scope j t h hb)

/-- A holder invests `k` for a return `R` when the return it keeps, after expropriation with chance `q`, covers it. -/
def Invests (q R k : ℝ) : Prop := k ≤ (1 - q) * R

/-- **Securer title never lowers investment (clean, I1).** If the holder invests at expropriation chance `q`, it
invests at any lower chance `q' ≤ q`. -/
theorem secure_invests_more {q q' R k : ℝ} (hq : q' ≤ q) (hR : 0 ≤ R) (h : Invests q R k) : Invests q' R k := by
  unfold Invests at *; nlinarith

/-- **Insecure title chills worthwhile investment (clean, I1; Anderson and Parker 2008, Dippel 2014).** With any
chance `q > 0` of expropriation there is an investment worth making (`k ≤ R`) that is not made. -/
theorem insecure_chills {q R : ℝ} (hq : 0 < q) (hR : 0 < R) : ∃ k, k ≤ R ∧ ¬ Invests q R k :=
  ⟨R, le_rfl, fun h => by unfold Invests at h; nlinarith⟩

/-- The surplus of a project of value `V` on a people's land, whose loss to the people is `s`, under the consent
rule when bargaining succeeds with chance `β`: the project goes ahead only if it covers the loss. -/
noncomputable def consentSurplus (β V s : ℝ) : ℝ := β * max (V - s) 0

/-- The surplus under a taking at an assessed value `a`: the project goes ahead whenever it covers `a`. -/
noncomputable def takingSurplus (a V s : ℝ) : ℝ := if a ≤ V then V - s else 0

/-- **Consent never wastes (clean).** Under the consent rule no project goes ahead that is worth less than the
people's loss. -/
theorem consent_never_wastes {β V s : ℝ} (hβ : 0 ≤ β) : 0 ≤ consentSurplus β V s :=
  mul_nonneg hβ (le_max_right _ _)

/-- **A veto loses good projects when bargaining fails (clean).** Where the project is worth more than the loss and
bargaining fails with positive chance, the consent rule gets strictly less than the project's surplus. -/
theorem veto_holdout_loss {β V s : ℝ} (hβ : β < 1) (hV : s < V) : consentSurplus β V s < V - s := by
  unfold consentSurplus; rw [max_eq_left (by linarith)]; nlinarith

/-- **A taking at an assessed value below the people's own value destroys value (clean).** Where `a ≤ V < s`, the
project goes ahead though it is worth less than the people lose. -/
theorem taking_overtakes {a V s : ℝ} (ha : a ≤ V) (hV : V < s) : takingSurplus a V s < 0 := by
  unfold takingSurplus; simp only [ha, ↓reduceIte]; linarith

/-- **The people lose under an undervalued taking (clean).** Paid `a < s` for a loss `s`, the people end `s - a` worse. -/
theorem taking_people_loss {a s : ℝ} (ha : a < s) : a - s < 0 := by linarith

/-- **A taking at the people's exact value is efficient (clean).** With `a = s` the project goes ahead exactly when it
covers the loss: the surplus is `max (V - s) 0`, the consent rule's with sure bargaining. -/
theorem taking_exact_efficient (V s : ℝ) : takingSurplus s V s = max (V - s) 0 ∧
    consentSurplus 1 V s = max (V - s) 0 := by
  refine ⟨?_, by unfold consentSurplus; ring⟩
  unfold takingSurplus
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

end Peoples

/-! ## 5. Transitional justice (005.48)

An outgoing regime's officials value handing over power at `uH` before any sanction and clinging on at `uC`. Facing
an expected sanction `e` after handing over, they hand over when `uH - e ≥ uC` (I1). The full sanction is `S`. The
deterrence of later regimes, `D e`, rises with the sanction kept. -/

section Transition

/-- The regime hands over power when its value after the expected sanction is at least its value of clinging on. -/
def HandsOver (uH uC e : ℝ) : Prop := uC ≤ uH - e

/-- **The band (clean, I1).** The regime hands over exactly when the sanction is at most `uH - uC`. -/
theorem handsOver_iff {uH uC e : ℝ} : HandsOver uH uC e ↔ e ≤ uH - uC := by
  unfold HandsOver; constructor <;> intro h <;> linarith

/-- **No amnesty is needed where the full sanction is within the band (clean).** -/
theorem no_amnesty_needed {uH uC S : ℝ} (h : S ≤ uH - uC) : HandsOver uH uC S := handsOver_iff.2 h

/-- **An amnesty buys nothing where handing over loses even with impunity (clean).** If `uH < uC`, no nonnegative
sanction, not even none, buys the handover. -/
theorem amnesty_buys_nothing {uH uC e : ℝ} (h : uH < uC) (he : 0 ≤ e) : ¬ HandsOver uH uC e := by
  rw [handsOver_iff]; intro h'; linarith

/-- **The most deterring sanction that buys the handover (clean).** Among sanctions between zero and the full sanction
`S` that buy the handover, `min S (uH - uC)` buys it and deters at least as much as any other, for any deterrence
value `D` increasing in the sanction. -/
theorem best_sanction {D : ℝ → ℝ} (hD : Monotone D) {uH uC S e : ℝ} (heS : e ≤ S) (hH : HandsOver uH uC e) :
    HandsOver uH uC (min S (uH - uC)) ∧ D e ≤ D (min S (uH - uC)) := by
  rw [handsOver_iff] at hH
  exact ⟨handsOver_iff.2 (min_le_right _ _), hD (le_min heS hH)⟩

/-- **Blanket amnesty is beaten by the band sanction (clean).** Where the band and the full sanction are positive, the
band sanction buys the handover as a blanket amnesty (`e = 0`) does, and deters strictly more for any strictly
increasing deterrence value. -/
theorem blanket_dominated {D : ℝ → ℝ} (hD : StrictMono D) {uH uC S : ℝ} (hS : 0 < S) (hb : 0 < uH - uC) :
    HandsOver uH uC 0 ∧ HandsOver uH uC (min S (uH - uC)) ∧ D 0 < D (min S (uH - uC)) :=
  ⟨handsOver_iff.2 hb.le, handsOver_iff.2 (min_le_right _ _), hD (lt_min hS hb)⟩

/-- **Discretion rewards entrenchment (clean).** The band sanction `uH - uC` falls as the regime's value of clinging
on rises: a regime that expects a deal struck at the band gains from making itself harder to remove. -/
theorem discretion_rewards_entrenchment (uH : ℝ) : Antitone fun uC : ℝ => uH - uC :=
  fun _ _ h => by simp only; linarith

/-- **Under discretion the regime keeps its clinging value (clean).** Its value of handing over at the band sanction
is exactly `uC`: every gain in power to cling is paid back to it one for one. -/
theorem discretion_handover_value (uH uC : ℝ) : uH - (uH - uC) = uC := by ring

/-- **Under a bar the handover value does not depend on entrenchment (clean).** With the sanction fixed at `eBar` by
a level above the polity, the regime's value of handing over is `uH - eBar`, whatever `uC`. -/
theorem bar_handover_value (uH eBar uC uC' : ℝ) :
    (fun _ : ℝ => uH - eBar) uC = (fun _ : ℝ => uH - eBar) uC' := rfl

/-- A perpetrator discloses its acts to a truth commission when the sanction on disclosure `sD`, plus the cost `r`
of disclosing (shame, exposure), is at most the expected sanction for silence `p S`. -/
def Discloses (sD r p S : ℝ) : Prop := sD + r ≤ p * S

/-- **Blanket amnesty buys no disclosure (clean, I1).** If nothing is sanctioned whether or not one discloses
(`sD = 0`, `S = 0`), a perpetrator with any cost of disclosing stays silent. -/
theorem blanket_no_disclosure {r p : ℝ} (hr : 0 < r) : ¬ Discloses 0 r p 0 := by
  unfold Discloses; simp; linarith

/-- **A conditional amnesty buys disclosure and keeps a sanction (clean, I1).** A disclosure sanction `sD ≥ 0` with
`sD + r ≤ p S` makes the perpetrator disclose, and silence keeps its expected sanction `p S > 0`. -/
theorem conditional_discloses {sD r p S : ℝ} (hsD : 0 ≤ sD) (h : sD + r ≤ p * S) (hpos : 0 < sD + r) :
    Discloses sD r p S ∧ 0 ≤ sD ∧ 0 < p * S :=
  ⟨h, hsD, by linarith⟩

/-- The expected loss of removing every member of the former regime's apparatus from office: the innocent share
`1 - π` lose `c` each (their loss and the skill lost). -/
def lossAll (π c : ℝ) : ℝ := (1 - π) * c

/-- The expected loss of vetting by conduct: a bad member missed (chance `α`) does harm `h` in office, an innocent
wrongly removed (chance `β`) costs `c`, and vetting costs `v` per member. -/
def lossVet (π α β h c v : ℝ) : ℝ := π * α * h + (1 - π) * β * c + v

/-- **Removal by membership removes innocents (clean).** Where some members are innocent (`π < 1`) and removal costs
them something, removal of all members has a positive expected loss. -/
theorem membership_removes_innocents {π c : ℝ} (hπ : π < 1) (hc : 0 < c) : 0 < lossAll π c := by
  unfold lossAll; nlinarith

/-- **Vetting by conduct beats removal by membership exactly when (clean)** the harm from the bad it misses plus its
cost is at most the loss it spares the innocents: `π α h + v ≤ (1 - π)(1 - β) c`. -/
theorem vetting_beats_all_iff (π α β h c v : ℝ) :
    lossVet π α β h c v ≤ lossAll π c ↔ π * α * h + v ≤ (1 - π) * (1 - β) * c := by
  unfold lossVet lossAll; constructor <;> intro hh <;> nlinarith

end Transition

/-! ## 6. Models: every premise consistent with the axioms and G3, and needed

Every model is `Worlds.Space4.spaceC` (Lex.Worlds; formerly `Space.Models.spaceC`): four individuals and four equally likely states with one bad actor in
each, so G1–G3 hold (`Worlds.Space4.spaceC_badMinority`) and every axiom of `Lex.Axioms` holds for any welfare table.
Beings 0 and 1 are of the present generation, 2 and 3 of the next. Welfare here does not depend on the state. -/

namespace Models

open Worlds.Space4 (B4 spaceC spaceC_value spaceC_badMinority)

/-- A welfare row: being 0 gets `a`, 1 gets `b`, 2 gets `c`, 3 gets `d`. -/
def row (a b c d : ℝ) (i : B4) : ℝ := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- The veil's sum over the four states and four beings of a row. -/
theorem sum_row (φ : ℝ → ℝ) (a b c d : ℝ) :
    ∑ _s : Fin 4, ∑ i : B4, φ (row a b c d i) = 4 * (φ a + φ b + φ c + φ d) := by
  simp [row, Fin.sum_univ_four]; ring

/-- The utilitarian's sum of a row. -/
theorem sum_row_id (a b c d : ℝ) : ∑ _s : Fin 4, ∑ i : B4, row a b c d i = 4 * (a + b + c + d) := by
  simp [row, Fin.sum_univ_four]; ring

/-- The sum of a row for the chooser `min (·, k)`. -/
theorem sum_row_min (k a b c d : ℝ) :
    ∑ _s : Fin 4, ∑ i : B4, min (row a b c d i) k = 4 * (min a k + min b k + min c k + min d k) := by
  simp [row, Fin.sum_univ_four]; ring

/-- A `spaceC` law beats another when every chooser's sum is no lower and one chooser's is strictly higher. -/
theorem sup_mk {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {l l' : L}
    (hle : ∀ φ, Chooser φ → ∑ s : Fin 4, ∑ b : B4, φ (w l' s b) ≤ ∑ s : Fin 4, ∑ b : B4, φ (w l s b))
    {φ0 : ℝ → ℝ} (h0 : Chooser φ0)
    (hlt : ∑ s : Fin 4, ∑ b : B4, φ0 (w l' s b) < ∑ s : Fin 4, ∑ b : B4, φ0 (w l s b)) :
    (spaceC L F w fun _ _ => 2).Superior l l' := by
  refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, φ0, h0,
    Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
  · rw [spaceC_value hT, spaceC_value hT]; exact hle φ hφ
  · rw [spaceC_value hT, spaceC_value hT]; exact hlt

/-- A `spaceC` law is not beaten by another that some chooser values strictly lower. -/
theorem notSup_mk {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {l l' : L} {φ0 : ℝ → ℝ} (h0 : Chooser φ0)
    (hlt : ∑ s : Fin 4, ∑ b : B4, φ0 (w l' s b) < ∑ s : Fin 4, ∑ b : B4, φ0 (w l s b)) :
    ¬ (spaceC L F w fun _ _ => 2).Superior l' l :=
  not_superior_of_lt h0 (Filter.eventually_atTop.2 ⟨1, fun T hT => by
    rw [spaceC_value hT, spaceC_value hT]; exact hlt⟩)

/-! ### Restitution or compensation -/

/-- **The compensation model.** Being 0 is the wronged owner's successor (it values the land at 3), being 1 the
present holder (it values it at 6). `true`: compensation (the holder keeps the land and pays 3): `(3, 3, 0, 0)`.
`false`: restitution in kind: `(3, 0, 0, 0)`. -/
noncomputable def wC (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 3 3 0 0 else row 3 0 0 0

/-- **VALUES consistent: compensation beats restitution where the holder values the thing more (every chooser).**
Compensation is better for the holder and no worse for anyone: it is superior, restitution in kind is not
justified, compensation is; G3 holds. -/
theorem compensation_consistent :
    (spaceC Bool Set.univ wC fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wC fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wC fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wC fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wC fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wC, Bool.false_eq_true, ↓reduceIte, sum_row]
      have : φ 0 ≤ φ 3 := hφ.1 (by norm_num)
      linarith
    · simp only [wC, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    spaceC_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

/-- **The restitution model.** The successor values the land at 6, the holder at 3. `true`: compensation at the
owner's value (the holder keeps land worth 3 and pays 6): `(6, -3, 0, 0)`. `false`: restitution: `(6, 0, 0, 0)`. -/
noncomputable def wR (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 6 (-3) 0 0 else row 6 0 0 0

/-- **VALUES needed: where the owner values the thing more, restitution in kind beats compensation (every
chooser).** Restitution is superior and compensation not justified. -/
theorem restitution_needed :
    (spaceC Bool Set.univ wR fun _ _ => 2).Superior false true ∧
      ¬ (spaceC Bool Set.univ wR fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wR fun _ _ => 2).Superior false true := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wR, Bool.false_eq_true, ↓reduceIte, sum_row]
      have : φ (-3) ≤ φ 0 := hφ.1 (by norm_num)
      linarith
    · simp only [wR, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  exact ⟨hsup, fun hj => hj.2 false (Set.mem_univ _) hsup⟩

/-! ### Need or descent -/

/-- **The receivers model.** Being 0 a descendant of the wronged still worse off (0), being 1 a descendant who is
not (6), being 2 another being worse off (0), being 3 another who is not (6). A budget of two transfers of 2.
`true`: by need, `(2, 6, 2, 6)`. `false`: by descent, `(2, 8, 0, 6)`. -/
noncomputable def wN (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 2 6 2 6 else row 2 8 0 6

/-- **PERSISTING LOSS consistent: rectification by need beats rectification by descent.** Need is superior (every
chooser weakly, by `need_beats_descent`; the chooser `min (·, 3)` strictly: 40 against 32); descent is not
justified, need is. -/
theorem need_consistent :
    (spaceC Bool Set.univ wN fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wN fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wN fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wN fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) (chooser_min 3) ?_
    · simp only [wN, Bool.false_eq_true, ↓reduceIte, sum_row]
      have key := need_beats_descent hφ (wP := 0) (wR := 6) (x := 2) (by norm_num) (by norm_num)
      norm_num at key
      linarith
    · simp only [wN, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

/-! ### Who pays beyond the gain -/

/-- **The heir model (no deadweight).** A burden of 4 beyond the gain already returned. Every being starts at 4.
`true`: spread over all four through the revenue, `(3, 3, 3, 3)`. `false`: laid on the heir (being 2), `(4, 4, 0, 4)`. -/
noncomputable def wH (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 3 3 3 3 else row 4 4 0 4

/-- **NO DEADWEIGHT consistent: no inherited burden beyond the gain.** Spreading is superior (every chooser weakly,
by `spread_beats_heir`; `min (·, 3)` strictly: 48 against 36); laying it on the heir is not justified. -/
theorem heir_consistent :
    (spaceC Bool Set.univ wH fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wH fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wH fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wH fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) (chooser_min 3) ?_
    · simp only [wH, Bool.false_eq_true, ↓reduceIte, sum_row]
      have key := spread_beats_heir hφ (n := 3) (by norm_num) (w := 4) (c := 4) (by norm_num)
      norm_num at key
      linarith
    · simp only [wH, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

/-- **The heir model with a deadweight.** Every being starts at 8; a burden of 8. `true`: through the revenue at a
cost of 3 each (12 raised for 8), `(5, 5, 5, 5)`. `false`: on the heir, `(8, 8, 0, 8)`. -/
noncomputable def wD (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 5 5 5 5 else row 8 8 0 8

/-- **NO DEADWEIGHT needed: with a deadweight the choosers split.** Both laws are justified: the utilitarian strictly
prefers the heir's burden (96 against 80), `min (·, 5)` strictly prefers the revenue (80 against 60). -/
theorem heir_split :
    (spaceC Bool Set.univ wD fun _ _ => 2).Justified true ∧
      (spaceC Bool Set.univ wD fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine notSup_mk (chooser_min 5) ?_
      simp only [wD, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine notSup_mk chooser_id ?_
      simp only [wD, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]
      norm_num

/-! ### Transitional justice -/

/-- The three laws of the transition model: a bar on any reduction that leaves the regime clinging on, a deal at
the band sanction, a blanket amnesty. -/
inductive TJ
  /-- No reduction of the sanction; the regime clings on. -/
  | bar
  /-- The band sanction: a reduced sanction that buys the handover. -/
  | deal
  /-- Blanket amnesty: no sanction. -/
  | blanket

/-- **The one-shot transition model.** Being 0 is the regime's official, 1 a present subject, 2 and 3 the next
generation. Bar: the official clings on (2), its subjects are abused (0): `(2, 0, 0, 0)`. Deal: the official hands
over at the band sanction, indifferent (2), the subjects free (4): `(2, 4, 4, 4)`. Blanket: the official keeps
everything (4), but the next regime, undeterred, crushes one being below the official's sanctioned level (DEEP LOSS):
`(4, 4, -2, 4)`. -/
noncomputable def wT : TJ → Fin 4 → B4 → ℝ
  | .bar, _ => row 2 0 0 0
  | .deal, _ => row 2 4 4 4
  | .blanket, _ => row 4 4 (-2) 4

/-- **ONE-SHOT and DEEP LOSS consistent: the deal is justified, the failed bar and blanket amnesty are not.** The
deal is better than the failed bar for the subjects and no worse for the official (the handover is its own choice):
superior for every chooser. It is superior to blanket amnesty for every chooser (the victim's `-2` lies below the
sanctioned official's `2`; the utilitarian strictly, 56 against 40). G3 holds. -/
theorem deal_consistent :
    (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .bar ∧
      (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .blanket ∧
      (spaceC TJ Set.univ wT fun _ _ => 2).Justified .deal ∧
      ¬ (spaceC TJ Set.univ wT fun _ _ => 2).Justified .bar ∧
      ¬ (spaceC TJ Set.univ wT fun _ _ => 2).Justified .blanket ∧
      BadMinority (spaceC TJ Set.univ wT fun _ _ => 2) := by
  have h1 : (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .bar := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wT, sum_row]
      have : φ 0 ≤ φ 4 := hφ.1 (by norm_num)
      linarith
    · simp only [wT, sum_row_id, id_eq]; norm_num
  have h2 : (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .blanket := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wT, sum_row]
      have : φ (-2) ≤ φ 2 := hφ.1 (by norm_num)
      linarith
    · simp only [wT, sum_row_id, id_eq]; norm_num
  refine ⟨h1, h2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 .deal (Set.mem_univ _) h1,
    fun hj => hj.2 .deal (Set.mem_univ _) h2, spaceC_badMinority⟩
  cases l'
  · exact superior_asymm h1
  · exact superior_irrefl _
  · exact superior_asymm h2

/-- **The anticipation model.** Later regimes anticipate deals. `true`: a credible bar: this regime clings on (its
subject at 0), but the next generation is safe, `(2, 0, 4, 4)`. `false`: the deal, anticipated, leaves one later
being deeply harmed, `(2, 4, -2, 4)`. -/
noncomputable def wA (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 2 0 4 4 else row 2 4 (-2) 4

/-- **ONE-SHOT needed: with anticipation the bar can beat the deal (every chooser).** The bar is superior (the
victim's `-2` lies below the abused subject's `0`; the utilitarian strictly, 40 against 32); the deal is not
justified. -/
theorem bar_wins_with_anticipation :
    (spaceC Bool Set.univ wA fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wA fun _ _ => 2).Justified false := by
  have hsup : (spaceC Bool Set.univ wA fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wA, Bool.false_eq_true, ↓reduceIte, sum_row]
      have : φ (-2) ≤ φ 0 := hφ.1 (by norm_num)
      linarith
    · simp only [wA, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- **The shallow model.** The undeterred next regime harms one being only slightly. `true`: blanket amnesty,
`(4, 4, 3, 4)`. `false`: the deal at the band sanction, `(2, 4, 4, 4)`. -/
noncomputable def wB (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 4 4 3 4 else row 2 4 4 4

/-- **DEEP LOSS needed: where the undeterred harm is shallow, blanket amnesty beats the deal (every chooser).** The
official's `2` under the deal lies below the victim's `3` under the amnesty; blanket amnesty is superior (the
utilitarian strictly, 60 against 56), the deal not justified. -/
theorem blanket_wins_shallow :
    (spaceC Bool Set.univ wB fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wB fun _ _ => 2).Justified false := by
  have hsup : (spaceC Bool Set.univ wB fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wB, Bool.false_eq_true, ↓reduceIte, sum_row]
      have h1 : φ 2 ≤ φ 3 := hφ.1 (by norm_num)
      have h2 : φ 4 ≤ φ 4 := le_rfl
      linarith
    · simp only [wB, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- **The split model.** `true`: a credible bar, `(2, 0, 4, 4)`: this regime's subject abused, the next generation
safe. `false`: the deal, anticipated, spreads a lesser harm over the next generation, `(2, 4, 1, 1)`. -/
noncomputable def wS (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 2 0 4 4 else row 2 4 1 1

/-- **Bar or deal: the choosers split.** Both are justified: the utilitarian strictly prefers the bar (40 against
32), the chooser `min (·, 1)` strictly prefers the deal (16 against 12), because under the bar the abused subject is
the worst-off. -/
theorem deal_bar_split :
    (spaceC Bool Set.univ wS fun _ _ => 2).Justified true ∧
      (spaceC Bool Set.univ wS fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine notSup_mk chooser_id ?_
      simp only [wS, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine notSup_mk (chooser_min 1) ?_
      simp only [wS, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num

end Models

end Lex.Rectification
