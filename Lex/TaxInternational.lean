/-
Lex.TaxInternational: international taxation (topics 007.36, 008.28, 008.32 in part).
It uses `MarketFailures.not_justified_of_deadweight` (moved there from `TaxBases`) and
the models' world `Worlds.Gen3` (`world`, `econS`, `allocC`). Imports
`Lex.TaxBases` (it brings `Lex.DoubleDistortion`, `Lex.CostBenefit`, `Lex.ThreeActors`,
`Lex.Tax`, `Lex.MarketFailures`, `Lex.Lineages`). `Lex.International` (core), `Lex.Polities`, `Lex.Treaties`
and `Lex.Cyberspace` are cited, not imported: nothing of theirs is needed as a Lean term.

"Every chooser": every increasing concave valuation (Rawls and Harsanyi at once). "Clean": an economic model without
the veil. "Given transfers": under the core's one transfers premise `Contract.Transfers` (here: lump-sum transfers
across polities, which the one veil over birthplace, Chapter 7 Article I1, allows).

WHAT IS DERIVED

§1 CEN, CIN, CON (clean). A tax system is a rate `τ i j` on the return an owner resident in `i` earns at source `j`.
  Capital export neutrality `CEN` (an owner faces one rate wherever it invests), capital import neutrality `CIN` (all
  owners face one rate at a source) and capital ownership neutrality `CON` (Desai and Hines 2003: the difference
  between two sources is the same for every owner, so taxes do not change who owns what) are defined exactly.
  `CEN.con`, `CIN.con`: each of the first two gives the third. `cen_cin_iff`, `all_three_iff`: CEN and CIN hold
  together exactly when every owner faces the same rate at every source; `not_all_three`: with any difference in
  rates, they cannot all hold (the impossibility). The systems: residence with a full credit gives CEN
  (`credit_cen`) and CIN only if residence rates are equal (`credit_cin_iff`); source taxation with exemption gives
  CIN (`exemption_cin`) and CEN only if source rates are equal (`exemption_cen_iff`); the deduction system fails CON,
  hence all three, whenever residence and source rates both differ (`deduction_not_con`); the credit limited to the
  residence rate fails CON (`limited_credit_not_con`). `const_all_three`: a system that taxes the mobile normal return
  at one rate everywhere (zero, under Article X7's presumption) meets all three: the impossibility binds only where
  the normal return is taxed at different rates.

§2 Where capital goes (clean). Two sources with marginal products `a₁ - k` and `a₂ - (K - k)`. With a wedge `d`
  between the rates an investor faces at the two sources, capital settles at `kEq d` (`kEq_spec`, `kEq_unique`);
  world output falls short of its maximum by exactly `d²/4` (`location_loss`, `location_best`, `location_loss_pos`).
  Under CEN the wedge is zero for every owner (`CEN.wedge_zero`): production efficiency.
  National neutrality (Musgrave): a small polity whose residents own the capital and whose residents' interest alone
  counts invests abroad until `a₁ - k = (1 - s) a₂` (`deduction_choice`: what the deduction system makes them do), and
  gains `(s a₂)²/2` by it (`national_gain`), while the world loses `(s a₂)²/2` (`national_rule_loss`). A contract that
  weighs each polity's own residents chooses deduction; the one veil (I1: no weight to the polity; the foreign tax is
  welfare of beings abroad) chooses the credit.

§3 The one-veil choice (veil). `wedge_not_justified` (every chooser, given transfers): a law whose taxes leave a
  wedge `d ≠ 0` between sources on the mobile normal return is not justified when the law without the wedge
  (residence taxation with a credit, or no tax on the normal return) is feasible. `national_rule_not_justified`
  (every chooser, given transfers): the national-neutrality rule is rejected. `reach_not_justified` (every chooser,
  given transfers): a law that leaves part of a base unreached (rents taxed only by the owners' residence, some owners
  in places that do not tax them; or residence taxation without information from sources) is rejected against a law
  that reaches it, wherever the shortfall, raised by distorting taxes at the marginal excess burden `μ`, costs more than
  reaching it (`reach_loss`). Rents are taxed at source: a source tax on a location-specific rent changes no choice
  (`Tax.inelastic_no_distortion`) and reaches every owner. Beings' earnings are taxed by residence: a convex schedule
  applied source by source taxes a being with income from several sources less than one with the same total from one
  source (`source_schedule_le`, strictly `source_schedule_lt`), so the schedule of Article X5 needs the being's whole
  income, which only its residence (its register of membership, Const. Art. 123; for a distributed being its
  registered domicile, Const. Art. 121) sees.

§4 Transfer pricing (clean). A group buys `M` units from its affiliate in the low-tax place at the transfer price `π`
  (the price between independent parties is `p`). The bases are `base₁`, `base₂`; `groupTax_sub`: overpricing moves
  `(t₁ - t₂)(π - p) M` of tax out; `shift_best`: the group prices at the top of whatever band it can defend, strictly
  wherever the rates differ. `arm_length_bases`: at the price between independent parties each place taxes its own
  profit. `base_sum_invariant`, `formula_shift_proof`: formula apportionment of the group's total cannot be shifted by
  prices; `formula_factor_wedge` (McLure 1980): it turns the profit tax into a tax on the apportioning factor, a wedge
  `(t₁ - t₂) P e / L` on moving `e` units of the factor; `TaxBases.dbcft_shift_proof`: a destination-based cash-flow
  tax cannot be shifted. `no_rule_loss`: without a rule the shifted revenue is lost to distorting taxes.
  Veil: `costlier_rule_not_justified` (every chooser, given transfers): among the shift-proof rules (arm's length,
  formula, destination) the veil keeps the one with the least total cost (administration, compliance, the residual
  shifting and the formula's wedge); which one is a question of fact (Lex.Simplicity: complexity justified only by an
  accuracy gain above its cost). How the base is divided between polities is a transfer between beings behind one
  veil (I1), not a cost.

§5 Controlled foreign corporations (clean, veil). `deferral_lowers`: deferring a residence tax `n` periods lowers its
  present value; `interest_charge_neutral`: an interest charge at the normal return restores it exactly (the deferral
  is worth nothing); `deferral_wedge_pos`: deferral is a wedge on investing through an entity abroad, so
  `deferral_not_justified` (every chooser, given transfers): a law that lets income the residence taxes accumulate
  untaxed in an entity abroad is rejected against current inclusion (a CFC rule: the entity is looked through, as
  entities hold no standing, `TaxBases.incidence_only`) or an interest charge on deferral.

§6 Exit taxes (clean, veil). A being leaves when its own gain from leaving, `g` plus the net fiscal saving `F`, covers
  the exit charge `x` (`exitW`). The world's surplus is `g` if it leaves (the fiscal amounts are transfers among beings
  behind one veil), else nothing. `exit_charge_best`: the charge `x = F` is best for every `g`; `exit_charge_unique`:
  every other charge loses for some leaver (too high, it keeps a being whose move gains the world; too low, it lets a
  being leave for a tax saving alone); `exit_idle`: where no leaver lies between, nothing is lost. `F` is the net loss
  to ALL others: the origin's loss less the destination's gain. `netLoss_eq`, `accrued_gains_charge_best`: under one
  schedule for the being's later income (redistribution at the level containing the mobility, Const. Art. 125(2);
  X11) and a step-up of the basis at arrival, `F` is exactly the tax on the gains accrued before leaving: the exit tax
  on accrued gains only is the efficient charge. `stepup_needed`: where the destination also taxes the gain accrued
  before arrival, the efficient charge falls by the destination's tax on it (no double tax). Veil:
  `exit_charge_not_justified` (every chooser, given transfers): a law charging anything but `F` is not justified
  where a leaver lies in between. Reconciliation with Lex.Polities' rule (the charge bounded by the net fiscal loss to
  others): that bound read world-wide is `F`; it equals the accrued-gains tax wherever the code's architecture holds,
  and exceeds it only by `E - E'`, the difference in the later net taxes, which is tax competition and is cured by
  X11's minimum, not by an exit charge.

§7 Minimum taxes by treaty (008.28; clean). `minimum_binds`: with a minimum `m` at or above the race's rate `tNash`,
  no jurisdiction gains by taxing above it (strictly, by going above): a binding minimum acts as the uniform rate of
  `Tax.coordinated_beats_race` (Article X11(2), derived here as its own theorem).
  `unenforced_minimum_unravels`: a minimum not enforced (each jurisdiction free to go below) is not kept unless it is
  the race's rate (`Tax.symmetric_nash`): the treaty must be enforced.

PREMISES (each shown consistent; needed where stated)
- `Contract.Transfers` (core) for §3–§6's veil theorems: consistent with G3 (`Models.wedge_model`,
  `Models.exit_model`, in `Worlds.Gen3.allocC`); needed (`Models.transfers_needed`: without transfers across
  polities the credit and source taxation of the normal return are both justified; the choosers split).
- The welfare identities (`hacc`) of each veil theorem: the laws differ only in the rule named, the group's total is
  the clean model's surplus plus the same remainder.
- A wedge `d ≠ 0`: needed (`location_loss` at `d = 0` is zero; `const_all_three`).
- For the deduction's failure: residence and source rates both differ: needed (`credit_cen`, `exemption_cin`: with
  one of them equal the deduction system is CEN or CIN).
- For the exit charge: a leaver whose gain lies between `0` and `x - F` (or `x - F` and `0`): needed (`exit_idle`).
- For the minimum: `m ≥ tNash`, `ν > 1`, `n ≥ 2`, `β > 0` as in `Tax.symmetric_nash`; consistent
  (`Models.minimum_instance`); enforcement needed (`unenforced_minimum_unravels`, `Models.minimum_needs_enforcement`).
Every veil model is a contract over `Worlds.Gen3.world` built with `Worlds.Gen3.econS` (three
actors, one bad in each of three states): every axiom of `Lex.Axioms` and G3 hold.

NOT DERIVABLE, AND THE SUGGESTED RANK (all below the veil; no rule is added above it)
1. Which shift-proof rule (arm's length, formula, destination): a question of fact (their costs). DEFAULT: a
   destination-based cash-flow tax for mobile rents (as in Lex.TaxBases), arm's length kept for location-specific rents
   where comparables exist; formula apportionment where it is cheaper than both.
2. How taxing rights, and so revenue, are divided between polities: a transfer behind one veil (I1); the equal-rights
   step (equal shares per being of standing), then the majority step, as International's item 1.
3. Without transfers across polities, the one-veil choice of the credit is not derived for every chooser
   (`Models.transfers_needed`); the adopted redistribution of starting endowments, planet-wide, supplies them.
4. The exit charge where the destination's later net taxes are lower (`E' < E`): the efficient charge is `F`, above
   the accrued-gains tax; DERIVED verdict: a charge up to `F`, never a ban. Note: the
   alternative "accrued gains only, always" would protect leaving above the veil (ICCPR 12(2) read as absolute); not
   adopted as a rule above the veil, adopted as the code's rule because, with X11 and Const. Art. 125(2) in force,
   `F` equals the accrued-gains tax.

CHOICES MADE
TI1 the normal return to mobile capital: no source tax; residence taxes it only as Article X7 allows, with a full
credit for any source tax (CEN); TI2 rents: location-specific rents at source (X4, X10), mobile rents by destination;
TI3 beings' earnings and gains by residence (membership register, Const. Art. 123; registered domicile for
distributed beings, Const. Art. 121), never by citizenship; TI4 transfer pricing: the least-cost shift-proof rule, DEFAULT
as item 1; TI5 CFC rules as look-through of entities abroad for the income the residence taxes (earnings, gains above
the normal return, rents not taxed at source), with a credit for source tax; or an interest charge on deferral; TI6
exit taxes: the tax on gains accrued while resident, deemed realized at departure, payment deferred on security with
interest at the normal return, the destination stepping the basis up to the value at arrival; no other charge for
leaving where X11 and Art. 125(2) are in force; TI7 minimum taxes on mobile rents by enforced treaty (X11), automatic
exchange of information where its cost is below `reach_loss`.
-/
import Lex.TaxBases

open Finset Filter

namespace Lex.TaxInternational

open Contract

/-! ## 1. CEN, CIN, CON (clean) -/

section Neutrality

variable {I J : Type*}

/-- **Capital export neutrality (CEN).** Under the rates `τ i j` (owner resident in `i`, return earned at source
`j`), every owner faces the same rate wherever it invests: taxes do not change where it puts its capital. -/
def CEN (τ : I → J → ℝ) : Prop := ∀ i j j', τ i j = τ i j'

/-- **Capital import neutrality (CIN).** Every owner investing at a source faces the same rate there, wherever it
resides: competitors at one source are taxed alike. -/
def CIN (τ : I → J → ℝ) : Prop := ∀ i i' j, τ i j = τ i' j

/-- **Capital ownership neutrality (CON; Desai and Hines 2003).** The difference between the rates at two sources is
the same for every owner: taxes do not change which owner values an asset most, so they do not change who owns
what. -/
def CON (τ : I → J → ℝ) : Prop := ∀ i i' j j', τ i j - τ i j' = τ i' j - τ i' j'

/-- **CEN gives CON (clean).** If every owner faces one rate everywhere, the difference between two sources is zero
for every owner. -/
theorem CEN.con {τ : I → J → ℝ} (h : CEN τ) : CON τ := fun i i' j j' => by
  rw [h i j j', h i' j j']; ring

/-- **CIN gives CON (clean).** If all owners face one rate at each source, the difference between two sources is
the same for all of them. -/
theorem CIN.con {τ : I → J → ℝ} (h : CIN τ) : CON τ := fun i i' j j' => by
  rw [h i i' j, h i i' j']

/-- **Under CEN no owner faces a wedge between sources (clean).** -/
theorem CEN.wedge_zero {τ : I → J → ℝ} (h : CEN τ) (i : I) (j j' : J) : τ i j - τ i j' = 0 := by
  rw [h i j j']; ring

/-- **CEN and CIN together mean one rate for all (clean).** Both hold exactly when every owner faces the same rate at
every source. -/
theorem cen_cin_iff {τ : I → J → ℝ} : CEN τ ∧ CIN τ ↔ ∀ i i' j j', τ i j = τ i' j' := by
  constructor
  · rintro ⟨hE, hI⟩ i i' j j'
    rw [hE i j j', hI i i' j']
  · intro h
    exact ⟨fun i j j' => h i i j j', fun i i' j => h i i' j j⟩

/-- **All three neutralities mean one rate for all (clean; the impossibility, exactly).** CEN, CIN and CON hold
together exactly when every owner faces the same rate at every source. -/
theorem all_three_iff {τ : I → J → ℝ} : CEN τ ∧ CIN τ ∧ CON τ ↔ ∀ i i' j j', τ i j = τ i' j' := by
  constructor
  · rintro ⟨hE, hI, -⟩
    exact cen_cin_iff.1 ⟨hE, hI⟩
  · intro h
    obtain ⟨hE, hI⟩ := cen_cin_iff.2 h
    exact ⟨hE, hI, hE.con⟩

/-- **The impossibility (clean).** Wherever two owner-source pairs face different rates, CEN and CIN cannot both
hold, and so the three neutralities cannot all hold. -/
theorem not_all_three {τ : I → J → ℝ} (h : ∃ i i' j j', τ i j ≠ τ i' j') : ¬ (CEN τ ∧ CIN τ) := by
  obtain ⟨i, i', j, j', hne⟩ := h
  intro hc
  exact hne (cen_cin_iff.1 hc i i' j j')

/-- **Residence taxation with a full credit gives CEN (clean).** Each owner pays its residence rate `r i` on
whatever it earns, the source tax credited in full. -/
theorem credit_cen (r : I → ℝ) : CEN (fun i (_ : J) => r i) := fun _ _ _ => rfl

/-- **The full credit gives CIN only with equal residence rates (clean).** -/
theorem credit_cin_iff [Nonempty J] (r : I → ℝ) : CIN (fun i (_ : J) => r i) ↔ ∀ i i', r i = r i' :=
  ⟨fun h i i' => h i i' (Classical.arbitrary J), fun h i i' _ => h i i'⟩

/-- **Source taxation with exemption gives CIN (clean).** Each source taxes at its rate `s j`; the residence exempts
foreign income. -/
theorem exemption_cin (s : J → ℝ) : CIN (fun (_ : I) j => s j) := fun _ _ _ => rfl

/-- **Exemption gives CEN only with equal source rates (clean).** -/
theorem exemption_cen_iff [Nonempty I] (s : J → ℝ) : CEN (fun (_ : I) j => s j) ↔ ∀ j j', s j = s j' :=
  ⟨fun h j j' => h (Classical.arbitrary I) j j', fun h _ j j' => h j j'⟩

/-- **The deduction system fails all three (clean).** If the residence taxes foreign income net of the source tax,
`s j + r i (1 - s j)`, and both residence rates and source rates differ somewhere, CON fails, and with it CEN and
CIN: the difference between two sources is `(r i - r i')(s j' - s j)` larger for one owner than for the other. -/
theorem deduction_not_con {r : I → ℝ} {s : J → ℝ} {i i' : I} {j j' : J} (hr : r i ≠ r i') (hs : s j ≠ s j') :
    ¬ CON (fun i j => s j + r i * (1 - s j)) := by
  intro h
  have e : (s j + r i * (1 - s j)) - (s j' + r i * (1 - s j')) =
      (s j + r i' * (1 - s j)) - (s j' + r i' * (1 - s j')) := h i i' j j'
  have hz : (r i - r i') * (s j' - s j) = 0 := by linear_combination e
  rcases mul_eq_zero.1 hz with h1 | h1
  · exact hr (by linarith)
  · exact hs (by linarith)

/-- **The deduction system fails CEN and CIN too (clean).** -/
theorem deduction_not_cen_cin {r : I → ℝ} {s : J → ℝ} {i i' : I} {j j' : J} (hr : r i ≠ r i')
    (hs : s j ≠ s j') : ¬ CEN (fun i j => s j + r i * (1 - s j)) ∧ ¬ CIN (fun i j => s j + r i * (1 - s j)) :=
  ⟨fun h => deduction_not_con hr hs h.con, fun h => deduction_not_con hr hs h.con⟩

/-- **A credit limited to the residence rate fails CON (clean).** With residence rates `1/5`, `2/5` and source rates
`0`, `3/10`, the rate `max (r i) (s j)` gives the first owner a difference of `-1/10` between the two sources and the
second none. -/
theorem limited_credit_not_con :
    ¬ CON (fun (i : Fin 2) (j : Fin 2) => max (![1 / 5, 2 / 5] i : ℝ) (![0, 3 / 10] j)) := by
  intro h
  have e := h 0 1 0 1
  norm_num [max_def] at e

/-- **One rate for the mobile normal return meets all three (clean).** A system that taxes the normal return at the
same rate `c` everywhere (zero under Article X7's presumption) is CEN, CIN and CON at once. -/
theorem const_all_three (c : ℝ) :
    CEN (fun (_ : I) (_ : J) => c) ∧ CIN (fun (_ : I) (_ : J) => c) ∧ CON (fun (_ : I) (_ : J) => c) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Neutrality

/-! ## 2. Where capital goes (clean) -/

section Location

/-- **World output** with `k` units of a world stock `K` at the first source (marginal product `a₁ - k`) and the rest
at the second (marginal product `a₂ - (K - k)`). -/
noncomputable def out (a₁ a₂ K k : ℝ) : ℝ := a₁ * k - k ^ 2 / 2 + (a₂ * (K - k) - (K - k) ^ 2 / 2)

/-- **Where capital settles under a wedge `d`**: the allocation at which the return at the first source, less the
wedge, equals the return at the second. -/
noncomputable def kEq (a₁ a₂ K d : ℝ) : ℝ := (a₁ - a₂ + K - d) / 2

/-- At `kEq d` the after-wedge returns are equal (clean). -/
theorem kEq_spec (a₁ a₂ K d : ℝ) : a₁ - kEq a₁ a₂ K d - d = a₂ - (K - kEq a₁ a₂ K d) := by
  unfold kEq; ring

/-- `kEq d` is the only allocation equalizing the after-wedge returns (clean). -/
theorem kEq_unique {a₁ a₂ K d k : ℝ} (h : a₁ - k - d = a₂ - (K - k)) : k = kEq a₁ a₂ K d := by
  unfold kEq; linarith

/-- **The output gap (clean).** Output at the allocation without a wedge exceeds output at any `k` by
`(k - kEq 0)²`. -/
theorem out_gap (a₁ a₂ K k : ℝ) : out a₁ a₂ K (kEq a₁ a₂ K 0) - out a₁ a₂ K k = (k - kEq a₁ a₂ K 0) ^ 2 := by
  unfold out kEq; ring

/-- **Without a wedge capital goes where it produces most (clean; production efficiency).** -/
theorem location_best (a₁ a₂ K k : ℝ) : out a₁ a₂ K k ≤ out a₁ a₂ K (kEq a₁ a₂ K 0) := by
  have := out_gap a₁ a₂ K k
  nlinarith [sq_nonneg (k - kEq a₁ a₂ K 0)]

/-- **The cost of a wedge, exactly (clean).** A wedge `d` between the rates at the two sources costs the world
`d²/4` of output. -/
theorem location_loss (a₁ a₂ K d : ℝ) :
    out a₁ a₂ K (kEq a₁ a₂ K 0) - out a₁ a₂ K (kEq a₁ a₂ K d) = d ^ 2 / 4 := by
  unfold out kEq; ring

/-- **Any wedge costs output (clean).** -/
theorem location_loss_pos {a₁ a₂ K d : ℝ} (hd : d ≠ 0) :
    out a₁ a₂ K (kEq a₁ a₂ K d) < out a₁ a₂ K (kEq a₁ a₂ K 0) := by
  have := location_loss a₁ a₂ K d
  have : 0 < d ^ 2 := by positivity
  linarith

/-- **World output when the second place is large (clean)**: its return `a₂` does not fall with the capital placed
there. -/
noncomputable def worldY (a₁ a₂ K k : ℝ) : ℝ := a₁ * k - k ^ 2 / 2 + a₂ * (K - k)

/-- **What the home polity's residents get (clean)**: the home output and the foreign return net of the foreign tax
`s`, which stays abroad. -/
noncomputable def natY (a₁ a₂ s K k : ℝ) : ℝ := a₁ * k - k ^ 2 / 2 + (1 - s) * a₂ * (K - k)

/-- **The world's best allocation (clean)**: `kW = a₁ - a₂`, with gap `(k - kW)²/2`. -/
theorem world_gap (a₁ a₂ K k : ℝ) : worldY a₁ a₂ K (a₁ - a₂) - worldY a₁ a₂ K k = (k - (a₁ - a₂)) ^ 2 / 2 := by
  unfold worldY; ring

/-- **The home polity's best allocation (clean; national neutrality)**: `kN = a₁ - (1 - s) a₂`, with gap
`(k - kN)²/2`. -/
theorem nat_gap (a₁ a₂ s K k : ℝ) :
    natY a₁ a₂ s K (a₁ - (1 - s) * a₂) - natY a₁ a₂ s K k = (k - (a₁ - (1 - s) * a₂)) ^ 2 / 2 := by
  unfold natY; ring

/-- **The deduction system makes owners choose the national allocation (clean).** With the residence rate `r < 1`
on home income and on foreign income net of the foreign tax, an owner is indifferent at the margin exactly at
`kN = a₁ - (1 - s) a₂`; under the full credit the condition is `(1 - r)(a₁ - k) = (1 - r) a₂`, exactly at
`kW = a₁ - a₂`. -/
theorem deduction_choice {a₁ a₂ s r k : ℝ} (hr : r < 1) :
    ((1 - r) * (a₁ - k) = (1 - r) * ((1 - s) * a₂) ↔ k = a₁ - (1 - s) * a₂) ∧
      ((1 - r) * (a₁ - k) = (1 - r) * a₂ ↔ k = a₁ - a₂) := by
  have h0 : (1 - r) ≠ 0 := by linarith
  constructor
  · constructor
    · intro h; have := mul_left_cancel₀ h0 h; linarith
    · intro h; rw [h]; ring
  · constructor
    · intro h; have := mul_left_cancel₀ h0 h; linarith
    · intro h; rw [h]; ring

/-- **What the national rule gains its residents (clean).** Moving from the world's allocation to the national one
gains the home polity's residents `(s a₂)²/2`. -/
theorem national_gain (a₁ a₂ s K : ℝ) :
    natY a₁ a₂ s K (a₁ - (1 - s) * a₂) - natY a₁ a₂ s K (a₁ - a₂) = (s * a₂) ^ 2 / 2 := by
  unfold natY; ring

/-- **What the national rule costs the world (clean).** The national allocation loses the world `(s a₂)²/2`: the
foreign tax the home polity ignores is welfare of beings abroad. -/
theorem national_rule_loss (a₁ a₂ s K : ℝ) :
    worldY a₁ a₂ K (a₁ - a₂) - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) = (s * a₂) ^ 2 / 2 := by
  unfold worldY; ring

end Location

/-! ## 3. Residence of beings, source of rents (clean) -/

section Assignment

/-- **A schedule applied source by source taxes less (clean; any convex schedule with `T 0 = 0`).** A being whose
income `y i` comes from the sources in `S`, each applying the schedule `T` to its own part, pays at most what it
would pay on the total. -/
theorem source_schedule_le {ι : Type*} {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) (S : Finset ι)
    (y : ι → ℝ) (hy : ∀ i ∈ S, 0 ≤ y i) : ∑ i ∈ S, T (y i) ≤ T (∑ i ∈ S, y i) :=
  TaxBases.split_gifts_le hT h0 S y hy

/-- **Strictly so (clean; strictly convex schedule).** Two positive parts taxed apart pay strictly less than their
sum taxed together: under source taxation of earnings a being lowers its tax by spreading its income over places,
and two beings with equal incomes pay different taxes. The schedule needs the whole income, which only the being's
residence sees. -/
theorem source_schedule_lt {T : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : T a + T b < T (a + b) := by
  have hs : 0 < a + b := by linarith
  have hne : a + b ≠ 0 := hs.ne'
  have hx : a + b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hs.le
  have hz : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have h1 := hT.2 hx hz hne (div_pos ha hs) (div_pos hb hs) (by rw [← add_div]; exact div_self hne)
  have h2 := hT.2 hx hz hne (div_pos hb hs) (div_pos ha hs) (by rw [← add_div, add_comm]; exact div_self hne)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h1 h2
  have e1 : a / (a + b) * (a + b) = a := by field_simp
  have e2 : b / (a + b) * (a + b) = b := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have e3 : a / (a + b) * T (a + b) + b / (a + b) * T (a + b) = T (a + b) := by
    rw [← add_mul, ← add_div, div_self hne, one_mul]
  linarith

/-- **What an unreached base costs (clean).** If a share `1 - θ` of the tax `t R` on a base goes unreached (rents
taxed only by their owners' residence, some owners living where they are not taxed; or a residence tax without
information from the sources), and the shortfall is raised by distorting taxes at the marginal excess burden
`μ > 0`, the loss is `μ (1 - θ) t R > 0`. A source tax reaches the whole rent. -/
theorem reach_loss {μ θ t R : ℝ} (hμ : 0 < μ) (hθ : θ < 1) (ht : 0 < t) (hR : 0 < R) :
    0 < μ * ((1 - θ) * (t * R)) := by
  have : 0 < 1 - θ := by linarith
  positivity

end Assignment

/-! ## 4. Transfer pricing (clean) -/

section Pricing

/-- The base in the high-tax place: its profit `P₁` at the price between independent parties `p`, less the excess
`(π - p) M` paid to the affiliate for `M` units. -/
noncomputable def base₁ (P₁ M p π : ℝ) : ℝ := P₁ - (π - p) * M

/-- The base in the low-tax place: its profit `P₂` plus the excess it receives. -/
noncomputable def base₂ (P₂ M p π : ℝ) : ℝ := P₂ + (π - p) * M

/-- The group's tax at the rates `t₁`, `t₂` under source taxation of the separate accounts. -/
noncomputable def groupTax (t₁ t₂ P₁ P₂ M p π : ℝ) : ℝ := t₁ * base₁ P₁ M p π + t₂ * base₂ P₂ M p π

/-- **At the price between independent parties each place taxes its own profit (clean).** -/
theorem arm_length_bases (P₁ P₂ M p : ℝ) : base₁ P₁ M p p = P₁ ∧ base₂ P₂ M p p = P₂ := by
  unfold base₁ base₂; constructor <;> ring

/-- **Overpricing moves tax out (clean).** The transfer price `π` lowers the group's tax by `(t₁ - t₂)(π - p) M`
against the price between independent parties. -/
theorem groupTax_sub (t₁ t₂ P₁ P₂ M p π : ℝ) :
    groupTax t₁ t₂ P₁ P₂ M p π - groupTax t₁ t₂ P₁ P₂ M p p = -((t₁ - t₂) * (π - p) * M) := by
  unfold groupTax base₁ base₂; ring

/-- **The group shifts as far as it can (clean; I1).** With `t₂ < t₁` and `M > 0`, among the prices up to `p + δ` the
group's tax is least at `p + δ`, strictly below every lower price. -/
theorem shift_best {t₁ t₂ P₁ P₂ M p δ π : ℝ} (ht : t₂ < t₁) (hM : 0 < M) (hπ : π ≤ p + δ) :
    groupTax t₁ t₂ P₁ P₂ M p (p + δ) ≤ groupTax t₁ t₂ P₁ P₂ M p π ∧
      (π < p + δ → groupTax t₁ t₂ P₁ P₂ M p (p + δ) < groupTax t₁ t₂ P₁ P₂ M p π) := by
  have e : groupTax t₁ t₂ P₁ P₂ M p π - groupTax t₁ t₂ P₁ P₂ M p (p + δ) = (t₁ - t₂) * (p + δ - π) * M := by
    unfold groupTax base₁ base₂; ring
  constructor
  · have := mul_nonneg (mul_nonneg (sub_pos.2 ht).le (sub_nonneg.2 hπ)) hM.le
    linarith
  · intro h
    have := mul_pos (mul_pos (sub_pos.2 ht) (sub_pos.2 h)) hM
    linarith

/-- **The group's total profit does not depend on the transfer price (clean).** -/
theorem base_sum_invariant (P₁ P₂ M p π : ℝ) : base₁ P₁ M p π + base₂ P₂ M p π = P₁ + P₂ := by
  unfold base₁ base₂; ring

/-- The group's tax under formula apportionment: the first place taxes the share `w` of the group's total profit,
the second the rest. -/
noncomputable def formulaTax (t₁ t₂ w P₁ P₂ M p π : ℝ) : ℝ :=
  t₁ * (w * (base₁ P₁ M p π + base₂ P₂ M p π)) + t₂ * ((1 - w) * (base₁ P₁ M p π + base₂ P₂ M p π))

/-- **Formula apportionment cannot be shifted by prices (clean).** -/
theorem formula_shift_proof (t₁ t₂ w P₁ P₂ M p π : ℝ) :
    formulaTax t₁ t₂ w P₁ P₂ M p π = formulaTax t₁ t₂ w P₁ P₂ M p p := by
  unfold formulaTax; rw [base_sum_invariant, base_sum_invariant]

/-- The group's tax when the share is the first place's part `L₁` of a factor (payroll, assets) totalling `L`. -/
noncomputable def factorTax (t₁ t₂ L₁ L P : ℝ) : ℝ := t₁ * (L₁ / L * P) + t₂ * ((L - L₁) / L * P)

/-- **Formula apportionment taxes the factor (clean; McLure 1980).** Moving `e` units of the apportioning factor from
the high-tax place to the other lowers the group's tax (on the group's profit `P`) by `(t₁ - t₂) P e / L`: the profit
tax becomes a tax on where the factor is, a wedge wherever rates differ and the factor can move. -/
theorem formula_factor_wedge (t₁ t₂ L₁ L P e : ℝ) :
    factorTax t₁ t₂ L₁ L P - factorTax t₁ t₂ (L₁ - e) L P = (t₁ - t₂) * P * e / L := by
  unfold factorTax; ring

/-- **A destination-based cash-flow tax cannot be shifted by prices (clean;** `TaxBases.dbcft_shift_proof`**).** -/
theorem destination_shift_proof (D X K M π π' : ℝ) :
    TaxBases.dbcftBase D X K M π' = TaxBases.dbcftBase D X K M π :=
  (TaxBases.dbcft_shift_proof D X K M π π').1

/-- **Without a rule the shifted revenue is lost (clean).** Shifting `δ M` at the rate gap `t₁ - t₂ > 0` loses
`(t₁ - t₂) δ M` of revenue; raised by distorting taxes at the marginal excess burden `μ > 0` it costs
`μ (t₁ - t₂) δ M > 0`. -/
theorem no_rule_loss {μ t₁ t₂ δ M : ℝ} (hμ : 0 < μ) (ht : t₂ < t₁) (hδ : 0 < δ) (hM : 0 < M) :
    0 < μ * ((t₁ - t₂) * δ * M) := by
  have := sub_pos.2 ht
  positivity

end Pricing

/-! ## 5. Deferral and controlled foreign corporations (clean) -/

section Deferral

/-- The present value at the normal return `r` of `x` paid `n` periods from now. -/
noncomputable def pv (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := x / (1 + r) ^ n

/-- **Deferral lowers the tax (clean).** A residence tax `τ Y` deferred `n ≥ 1` periods, at a normal return `r > 0`,
is worth strictly less than the same tax paid now. -/
theorem deferral_lowers {τ Y r : ℝ} {n : ℕ} (hτ : 0 < τ) (hY : 0 < Y) (hr : 0 < r) (hn : 0 < n) :
    pv r n (τ * Y) < τ * Y :=
  div_lt_self (mul_pos hτ hY) (one_lt_pow₀ (by linarith) hn.ne')

/-- **An interest charge on deferral restores the tax exactly (clean; as `TaxBases.retrospective_neutral` for
gains).** The tax `τ Y` paid after `n` periods with interest at the normal return is worth `τ Y` now. -/
theorem interest_charge_neutral {r : ℝ} (hr : 0 < 1 + r) (τ Y : ℝ) (n : ℕ) :
    pv r n (τ * Y * (1 + r) ^ n) = τ * Y := by
  unfold pv; rw [mul_div_assoc, div_self (pow_ne_zero n hr.ne'), mul_one]

/-- **Deferral is a wedge (clean).** Income kept in an entity abroad bears the residence tax at the effective rate
`τ / (1 + r)^n`, below the rate `τ` on the same income at home: a wedge `d > 0` between investing through the entity
and investing directly. -/
theorem deferral_wedge_pos {τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) :
    0 < τ - τ / (1 + r) ^ n := by
  have := div_lt_self hτ (one_lt_pow₀ (by linarith : 1 < 1 + r) hn.ne')
  linarith

end Deferral

/-! ## 6. Exit (clean) -/

section Exit

/-- **The world's surplus from one being's choice to leave.** The being leaves when its gain `g` plus its net fiscal
saving `F` covers the exit charge `x` (in doubt, it leaves). If it leaves the world gains `g`: the taxes, the saving
and the charge are transfers among beings behind one veil. If it stays, nothing changes. -/
noncomputable def exitW (g F x : ℝ) : ℝ := if x ≤ g + F then g else 0

/-- **The charge equal to the net fiscal loss is best (clean, for every leaver).** With `x = F` the being leaves
exactly when leaving gains the world something, so no other charge does better for any `g`. -/
theorem exit_charge_best (g F x : ℝ) : exitW g F x ≤ exitW g F F := by
  unfold exitW
  split_ifs with h1 h2 h2 <;> linarith

/-- **Every other charge loses for some leaver (clean).** A charge above `F` keeps a being whose move gains the world
`(x - F)/2`; a charge below `F` lets a being leave for the tax saving alone, losing `(F - x)/2`. -/
theorem exit_charge_unique {F x : ℝ} (hx : x ≠ F) : ∃ g, exitW g F x < exitW g F F := by
  refine ⟨(x - F) / 2, ?_⟩
  rcases lt_or_gt_of_ne hx with h | h <;> unfold exitW <;> split_ifs <;> linarith

/-- **Where no leaver lies in between, the charge does not matter (clean; the premise is needed).** A being that
leaves under both charges, or stays under both, gives the world the same. -/
theorem exit_idle {g F x : ℝ} (h : (x ≤ g + F ∧ F ≤ g + F) ∨ (g + F < x ∧ g + F < F)) :
    exitW g F x = exitW g F F := by
  unfold exitW
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> first | rfl | linarith

/-- **The net fiscal loss to all others (clean).** Staying, the being pays the tax `τ A` on the gain `A` accrued so far
and later net taxes `E`; leaving (the destination stepping the basis up to the value at arrival) it pays `E'` to the
destination. The loss to the origin less the gain to the destination is `τ A + (E - E')`. -/
theorem netLoss_eq (τ A E E' : ℝ) : (τ * A + E) - E' = τ * A + (E - E') := by ring

/-- **Under one schedule the efficient exit charge is the tax on accrued gains, exactly (clean).** Where the being's
later income bears the same net taxes wherever it lives (`E' = E`: redistribution at the level containing the
mobility), the net fiscal loss is `τ A`, and the charge `τ A` is best for every leaver. -/
theorem accrued_gains_charge_best (g τ A E x : ℝ) :
    (τ * A + E) - E = τ * A ∧ exitW g ((τ * A + E) - E) x ≤ exitW g ((τ * A + E) - E) (τ * A) := by
  have e : (τ * A + E) - E = τ * A := by ring
  refine ⟨e, ?_⟩
  rw [e]
  exact exit_charge_best g (τ * A) x

/-- **The step-up at arrival is needed (clean).** If the destination also taxes the gain accrued before arrival, at
`τ'`, the net fiscal loss is `(τ - τ') A`, and a charge of the full `τ A` is not the best: for some leaver it loses,
whenever `τ' A ≠ 0`. -/
theorem stepup_needed {τ τ' A E : ℝ} (h : τ' * A ≠ 0) :
    (τ * A + E) - (τ' * A + E) = (τ - τ') * A ∧
      ∃ g, exitW g ((τ - τ') * A) (τ * A) < exitW g ((τ - τ') * A) ((τ - τ') * A) := by
  refine ⟨by ring, exit_charge_unique ?_⟩
  intro hc
  apply h
  linarith

end Exit

/-! ## 7. Minimum taxes by treaty (clean) -/

section Minimum

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **A binding minimum acts as the uniform rate (clean; closes Article X11(2)'s open step).** In `Lex.Tax`'s
economy of tax competition (`n ≥ 2` jurisdictions, mobile capital, public funds worth `ν > 1`), let every
jurisdiction tax at the minimum `m ≥ tNash`. No jurisdiction raises its residents' welfare by taxing above the
minimum, and taxing strictly above it lowers their welfare strictly. With the minimum enforced (no rate below it),
the uniform `m` is an equilibrium, and `Tax.coordinated_beats_race` gives every jurisdiction more than the race
when `m > tNash`. -/
theorem minimum_binds {a κ β ν m : ℝ} (hβ : 0 < β) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J)
    (hm : Tax.tNash J κ β ν ≤ m) (i : J) {x : ℝ} (hx : m ≤ x) :
    Tax.Wj a κ β ν (Function.update (fun _ : J => m) i x) i ≤ Tax.Wj a κ β ν (fun _ : J => m) i ∧
      (m < x → Tax.Wj a κ β ν (Function.update (fun _ : J => m) i x) i < Tax.Wj a κ β ν (fun _ : J => m) i) := by
  obtain ⟨hm0, hm1⟩ := Tax.mfrac_pos (J := J) hn
  have hν0 : 0 < ν := by linarith
  have hP : 0 < ν * β * Tax.mfrac J := mul_pos (mul_pos hν0 hβ) hm0
  have hT : ν * β * Tax.mfrac J * Tax.tNash J κ β ν = κ * (ν - 1) := by
    unfold Tax.tNash
    field_simp
  have hL : κ * (ν - 1) - ν * β * Tax.mfrac J * m ≤ 0 := by
    rw [← hT]
    nlinarith [mul_le_mul_of_nonneg_left hm hP.le]
  have hQ : 0 < β * Tax.mfrac J * (ν - Tax.mfrac J / 2) := mul_pos (mul_pos hβ hm0) (by linarith)
  have e := Tax.deviation (a := a) (κ := κ) (ν := ν) hβ m (x - m) i
  rw [add_sub_cancel] at e
  have h1 : (x - m) * (κ * (ν - 1) - ν * β * Tax.mfrac J * m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx) hL
  constructor
  · nlinarith [mul_nonneg hQ.le (sq_nonneg (x - m))]
  · intro hlt
    have : 0 < (x - m) ^ 2 := by have := sub_pos.2 hlt; positivity
    nlinarith [mul_pos hQ this]

/-- **An unenforced minimum unravels (clean).** If each jurisdiction stays free to tax below the minimum, a uniform
rate other than the race's is not kept: some jurisdiction gains by deviating (`Tax.symmetric_nash`). The treaty must
be enforced, as for abatement (`International.Unenforced.not_justified`). -/
theorem unenforced_minimum_unravels {a κ β ν m : ℝ} (hβ : 0 < β) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J)
    (hm : m ≠ Tax.tNash J κ β ν) :
    ∃ i x, Tax.Wj a κ β ν (fun _ : J => m) i < Tax.Wj a κ β ν (Function.update (fun _ : J => m) i x) i := by
  by_contra h
  push Not at h
  exact hm ((Tax.symmetric_nash (a := a) hβ hν hn).2 m h)

end Minimum

/-! ## 8. The veil -/

section Veil

variable {W : World} {C : Contract W}

/-- **The one veil rejects a wedge on the mobile normal return (every chooser, given transfers).** Let the laws `l`
and `l'` differ only in how the normal return to mobile capital is taxed, so that the group's total welfare is the
world output of `§2` plus the same remainder: under `l` investors face a wedge `d ≠ 0` between two sources (source
taxes at different rates, a deduction, a limited credit, or deferral through an entity abroad), under `l'` none
(residence taxation with a full credit, or no tax on the normal return). If transfers across the group are
feasible and beings outside it are no worse off, `l` is not justified when `l'` is feasible. -/
theorem wedge_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {a₁ a₂ K d : ℝ} (hd : d ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - out a₁ a₂ K (kEq a₁ a₂ K d) = total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) :
    ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight hTr (location_loss_pos hd) hl' hout hacc

/-- **The one veil rejects the national rule (every chooser, given transfers).** A law under which owners invest at
the national allocation `a₁ - (1 - s) a₂` (the deduction system) is not justified against the law at the world's
allocation `a₁ - a₂` (the credit), wherever the foreign tax `s a₂` is not zero: the foreign tax is welfare of beings
abroad, who sit behind the same veil (Chapter 7, Article I1). -/
theorem national_rule_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {a₁ a₂ s K : ℝ} (hs : s * a₂ ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ st b, b ∉ G → C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ st, total C G l st - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
      total C G l' st - worldY a₁ a₂ K (a₁ - a₂)) :
    ¬ C.Justified l := by
  have hlt : worldY a₁ a₂ K (a₁ - (1 - s) * a₂) < worldY a₁ a₂ K (a₁ - a₂) := by
    have := national_rule_loss a₁ a₂ s K
    have : 0 < (s * a₂) ^ 2 := by positivity
    linarith
  exact MarketFailures.not_justified_of_deadweight hTr hlt hl' hout hacc

/-- **The one veil rejects an unreached base (every chooser, given transfers).** Let `l` leave a share `1 - θ` of
the tax `t R` unreached (rents taxed only by the owners' residence; a residence tax without information from the
sources), the shortfall raised by distorting taxes at the marginal excess burden `μ > 0`, and let `l'` reach the
whole base (source taxation of the rent; automatic exchange of information) at the cost `c`. If
`c < μ (1 - θ) t R`, `l` is not justified when `l'` is feasible. -/
theorem reach_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {μ θ t R c : ℝ} (hc : c < μ * ((1 - θ) * (t * R))) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-(μ * ((1 - θ) * (t * R)))) = total C G l' s - (-c)) :
    ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight hTr (by linarith) hl' hout hacc

/-- **The costlier pricing rule is rejected (every chooser, given transfers; Lex.Simplicity's trade-off).** Among
rules for dividing a group's profit (arm's length, formula apportionment, destination-based cash flow, or none),
let `l` cost `cA` in total (administration, compliance, residual shifting priced at `μ`, the formula's wedge) and
`l'` cost `cR < cA`. Then `l` is not justified when `l'` is feasible. Which rule is cheapest is a question of fact. -/
theorem costlier_rule_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {cA cR : ℝ} (hc : cR < cA) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-cA) = total C G l' s - (-cR)) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight hTr (by linarith) hl' hout hacc

/-- **The one veil rejects deferral through entities abroad (every chooser, given transfers).** A law under which
income the residence taxes at `τ > 0` accumulates `n ≥ 1` periods untaxed in an entity abroad (at the normal return
`r > 0`) leaves the wedge `τ - τ/(1 + r)^n` between investing through the entity and directly; against current
inclusion (a CFC rule) or an interest charge on deferral, which leave none, it is not justified. -/
theorem deferral_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {a₁ a₂ K τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - out a₁ a₂ K (kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l :=
  wedge_not_justified hTr (deferral_wedge_pos hτ hr hn).ne' hl' hout hacc

/-- **The one veil rejects an exit charge other than the net fiscal loss (every chooser, given transfers).** Let `l`
charge a leaver `x` and `l'` charge `F`, the net loss its leaving causes all others, the laws differing only in the
charge. Where the leaver's gain `g` lies so that the charges lead to different choices with
`exitW g F x < exitW g F F` (by `exit_charge_unique` such a `g` exists for every `x ≠ F`), `l` is not justified when
`l'` is feasible. Too high a charge is a restriction on leaving that protects no one (Lex.Polities'
`leave_fails_weighing`); too low a charge makes leaving a tax shelter. -/
theorem exit_charge_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {g F x : ℝ} (hlt : exitW g F x < exitW g F F) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - exitW g F x = total C G l' s - exitW g F F) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight hTr hlt hl' hout hacc

end Veil

/-! ## 9. Models

Every veil model is a contract over `Worlds.Gen3.world` built with `Worlds.Gen3.econS` or its
allocation model `allocC`: three equally likely states, one bad actor in each, so G1, G2 and G3 hold
(`Worlds.Gen3.econS_badMinority`), and transfers within `{0, 1}` are feasible in `allocC`
(`Worlds.Gen3.allocC_transfers`). Read being 0 as the residents of one polity and being 1 as those of
another. -/

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

/-- The law with a wedge `d = 1` (`a₁ = 2`, `a₂ = 0`, `K = 2`): output `7/4`, all to being 0. -/
noncomputable def lW : Fin 3 → B3 → ℝ := fun _ => ![7 / 4, 0, 0]

/-- The law with no wedge: output `2`. -/
noncomputable def lC : Fin 3 → B3 → ℝ := fun _ => ![2, 0, 0]

/-- The numbers of the wedge model: output `2` without a wedge, `7/4` with the wedge `1`. -/
theorem wedge_numbers : out 2 0 2 (kEq 2 0 2 0) = 2 ∧ out 2 0 2 (kEq 2 0 2 1) = 7 / 4 := by
  constructor <;> norm_num [out, kEq]

/-- **The premises of `wedge_not_justified` are consistent (G3, transfers).** With `a₁ = 2`, `a₂ = 0`, `K = 2` and
the wedge `1`, the wedge law loses `1/4` of output and is not justified. -/
theorem wedge_model : ¬ (allocC fun _ => 2).Justified lW ∧ BadMinority (allocC fun _ => 2) := by
  have : Nonempty (allocC fun _ => (2 : ℝ)).State := ⟨(0 : Fin 3)⟩
  refine ⟨wedge_not_justified (G := {0, 1}) (l' := lC) (a₁ := 2) (a₂ := 0) (K := 2) (d := 1)
    (allocC_transfers _) one_ne_zero (fun s => ⟨by norm_num [lC], by norm_num [lC]⟩) (fun s b hb => ?_)
    (fun s => ?_), econS_badMinority⟩
  · fin_cases b <;> simp_all [lW, lC]
  · rw [wedge_numbers.1, wedge_numbers.2]
    simp [Contract.total, lW, lC]

/-- Welfare under the credit (`true`: more output, all of the gain to polity 0) and under source taxation of the
normal return (`false`: less output, more to polity 1), with no transfers between the polities. -/
noncomputable def wN (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 0, 1] b else ![1, 1 / 2, 1] b

/-- **Transfers across polities are needed (G3).** Without them the credit (`true`, total `3`) and source taxation
of the normal return (`false`, total `5/2`) are both justified: the utilitarian strictly prefers the credit, the
chooser `min (·, 1/2)` source taxation (it leaves polity 1 better off). -/
theorem transfers_needed :
    (econS Bool Set.univ wN).Justified true ∧ (econS Bool Set.univ wN).Justified false ∧
      (∀ s, total (econS Bool Set.univ wN) Finset.univ false s < total (econS Bool Set.univ wN) Finset.univ true s) ∧
      BadMinority (econS Bool Set.univ wN) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun s => ?_, econS_badMinority⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wN]
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (1 / 2)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wN, min_def]
  · simp [Contract.total, Fin.sum_univ_three, wN]
    norm_num

/-- The law charging the leaver `3` (it stays; nothing gained). -/
noncomputable def lHigh : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

/-- The law charging the net fiscal loss `1` (it leaves; the world gains `1`). -/
noncomputable def lExact : Fin 3 → B3 → ℝ := fun _ => ![1, 0, 0]

/-- The law with no exit charge: a being with gain `-1/2` leaves for the tax saving `1`. -/
noncomputable def lNone : Fin 3 → B3 → ℝ := fun _ => ![-1 / 2, 0, 0]

/-- **The premises of `exit_charge_not_justified` are consistent, both ways (G3, transfers).** With the net fiscal
loss `F = 1`: a charge of `3` keeps a being whose move gains `1`, and is not justified against the charge `1`; no
charge lets a being whose move loses `1/2` leave for the tax saving, and is not justified against the charge `1`. -/
theorem exit_model :
    exitW 1 1 3 = 0 ∧ exitW 1 1 1 = 1 ∧ exitW (-1 / 2) 1 0 = -1 / 2 ∧ exitW (-1 / 2) 1 1 = 0 ∧
      ¬ (allocC fun _ => 1).Justified lHigh ∧ ¬ (allocC fun _ => 0).Justified lNone ∧
      BadMinority (allocC fun _ => 1) := by
  have e1 : exitW 1 1 3 = 0 := by norm_num [exitW]
  have e2 : exitW 1 1 1 = 1 := by norm_num [exitW]
  have e3 : exitW (-1 / 2) 1 0 = -1 / 2 := by norm_num [exitW]
  have e4 : exitW (-1 / 2) 1 1 = 0 := by norm_num [exitW]
  refine ⟨e1, e2, e3, e4, ?_, ?_, econS_badMinority⟩
  · have : Nonempty (allocC fun _ => (1 : ℝ)).State := ⟨(0 : Fin 3)⟩
    refine exit_charge_not_justified (G := {0, 1}) (l' := lExact) (g := 1) (F := 1) (x := 3)
      (allocC_transfers _) (by rw [e1, e2]; norm_num) (fun s => ⟨by norm_num [lExact], by norm_num [lExact]⟩)
      (fun s b hb => ?_) (fun s => ?_)
    · fin_cases b <;> simp_all [lHigh, lExact]
    · rw [e1, e2]
      simp [Contract.total, lHigh, lExact]
  · have : Nonempty (allocC fun _ => (0 : ℝ)).State := ⟨(0 : Fin 3)⟩
    refine exit_charge_not_justified (G := {0, 1}) (l' := lHigh) (g := -1 / 2) (F := 1) (x := 0)
      (allocC_transfers _) (by rw [e3, e4]; norm_num) (fun s => ⟨by norm_num [lHigh], by norm_num [lHigh]⟩)
      (fun s b hb => ?_) (fun s => ?_)
    · fin_cases b <;> simp_all [lNone, lHigh]
    · rw [e3, e4]
      simp [Contract.total, lNone, lHigh]

/-- **The minimum's premises are consistent.** Two jurisdictions, `κ = β = 1`, `ν = 2`: the race's rate is `1`
(`Tax.Models.tNash_model`), and the minimum `2` binds: no jurisdiction gains by taxing above it. -/
theorem minimum_instance (a x : ℝ) (hx : 2 ≤ x) (i : Fin 2) :
    Tax.Wj a 1 1 2 (Function.update (fun _ : Fin 2 => (2 : ℝ)) i x) i ≤ Tax.Wj a 1 1 2 (fun _ : Fin 2 => 2) i :=
  (minimum_binds (a := a) one_pos (by norm_num) (by simp) (by rw [Tax.Models.tNash_model]; norm_num) i hx).1

/-- **Enforcement is needed.** In the same economy the minimum `2`, if each jurisdiction may go below it, is not
kept: some jurisdiction gains by deviating. -/
theorem minimum_needs_enforcement (a : ℝ) :
    ∃ i x, Tax.Wj a 1 1 2 (fun _ : Fin 2 => (2 : ℝ)) i < Tax.Wj a 1 1 2 (Function.update (fun _ : Fin 2 => 2) i x) i :=
  unenforced_minimum_unravels one_pos (by norm_num) (by simp) (by rw [Tax.Models.tNash_model]; norm_num)

end Models

end Lex.TaxInternational
