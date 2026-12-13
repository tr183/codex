/-
Lex.Transport: carriage of goods and passengers, and maritime private law.
`CommercialFinance.Saving` is the core's `Contract.Saving`,
`ContractsII.JointCost` the core's `Contract.JointCost`, `Corporations.Minimizes` the core's `Lex.Minimizes`, and the
model builder `Insurance.Models.mk` the core's `Worlds.Kinds.mk`. Articles 004.89 (carriage of goods and
passengers) and 004.90 (maritime private law).

**Imports.** `Lex.ContractsII` (`JointCost`, the Hadley results; it brings `Lex.Insurance`:
`eu`, `eu_fair_le`, the model builder `Worlds.Kinds.mk`, and through `Lex.Insolvency` `Lex.Corporations`: premise R,
`tortShield_not_justified`, `cappedCost`, `minimumCapital_iff`), `Lex.CommercialFinance`
(`secretLien_not_justified`, with the core's `Contract.Saving`), `Lex.Obligations` (`Attempts`, `RewardedRescue`) and
`Lex.Cyberspace` (`standards_race_rejected`). Lex.Torts (V55, V59, V60), Lex.TortsII, Lex.Space and Lex.Corporations'
`Priced` are cited where their results are applied unchanged.

**Premises.** The veil (`Contract.Justified`, the one normative axiom); G and G3 (every model has three actors, one bad
in each of three equally likely states: `Worlds.Kinds.mk_badMinority`); I1 (self-interest, used through the
carrier's and the salvor's choices); the code's choices that malice is not counted and that redistribution corrects a market
failure (the core's one transfers premise, read here as the freight: the price of carriage moves value between shipper
and carrier). Results hold for every chooser (every increasing concave `φ`, Rawls and Harsanyi at once) unless they say
otherwise. No new premise structure is introduced: every contract-level result uses a premise shape already shown
consistent (and, where it can be, needed) in the module that made it; the two new uses that needed their own models
(premise R with a cap on passengers' claims, and the equalizing pool of general average) have them in section 9.

**Derived.**
1. Carriage of goods (004.89). A cap on the carrier's liability below the loss under-deters (`cap_underdeters`); a cap
   at or above the ordinary shipment's loss, with declared value above it, gives efficient care for both classes of
   shipper (`declaredValue_efficient`); at a fair surcharge every risk-averse shipper of a valuable cargo declares
   (`declare_preferred`, every concave utility). Between shipper and carrier, the costlier rule is rejected given
   transfers (`unlimitedCargo_not_justified`, through ContractsII's `JointCost`): unlimited liability where the
   declared-value regime is cheaper, and the nautical-fault and fire exemptions (`nauticalFault_not_justified`), which
   put on the cargo a loss the carrier avoids more cheaply.
2. Passengers (004.89). A cap on liability for death and injury is the tort shield of V87 in another form: rejected,
   every chooser weakly and the utilitarian strictly, where it changes the carrier's care
   (`passengerCap_not_justified`); premise needed (`Models.passengerCap_needed`). Delay: compensation at the passengers'
   loss makes the carrier's choice efficient (`delayCompensation_efficient`); compensation for events outside its
   control deters nothing (`uncontrollable_no_deterrence`); a fixed sum above the loss over-deters
   (`overcompensation_example`).
3. General average (004.90). Contributions add up to the sacrifice (`gaShare_sum`); under general average every
   party ranks the possible sacrifices by their size, so the master's choice is the least loss (`ga_aligned`), which
   without it is not so (`noGA_misaligned`); every risk-averse party prefers its share to bearing the sacrifice with
   the chance of its value share (`ga_share_preferred`, every concave utility); behind the veil, general average among
   parties of equal chance is superior (`generalAverage_superior`, every chooser weakly, the maximin-type strictly), but
   not where adjustment costs exceed the mean (`Models.costlyAdjustment`: the choosers split).
4. Limitation of liability (004.90). A limitation fund below the harm under-deters (`limitationFund_underdeters`);
   global limitation against those harmed otherwise than by contract is rejected (`globalLimitation_not_justified`,
   V87); toward contractual creditors who price it, limitation is V84 (Corporations' `Priced`, cited).
5. Maritime liens (004.90). An unregistered lien binding later creditors is rejected where they verify at a cost
   (`secretMaritimeLien_not_justified`, V124(2)); a lien for salvage (or for necessaries that preserved the ship) ranking
   first leaves the earlier mortgagee no worse (`salvageLien_no_loss`), and without that rank a salvor of a ship worth
   less than its debt is not paid and does not attempt the rescue (`junior_salvor_unpaid`, `junior_salvor_declines`);
   the law without preservation priority is rejected (`noPreservationPriority_not_justified`).
6. Collision (004.90). Under any rule that puts the whole loss on the one negligent ship, due care by both is an
   equilibrium whatever the split between two negligent ships (`collision_due_care_nash`): the split is not fixed by
   efficiency.
7. Salvage (004.90). A reward counting only the property saved under-induces rescues that avert harm to others
   (`propertyOnly_underinduces`); counting the harm averted induces exactly the efficient ones; unrewarded environmental
   salvage is rejected (`envSalvage_not_justified`, through Obligations' `RewardedRescue`).
8. Flags of convenience (004.90). The local equilibrium of flag-state standards is rejected where standards spill over
   (`flagRace_rejected`, through Cyberspace's `standards_race_rejected`): minimum standards at a level reaching all
   flag states.
Autonomous carriers: V60 applies unchanged (the operator that decides is the controller, strictly liable and insured;
`Torts.controller_superior`, `Lineages.liability_follows_decider`); nothing new is needed in Lean.

**Not derivable, and the rank suggested** (all below the veil; no rule is added above it).
- The size of the default cap per unit and of the delay sums: ranges (at least the ordinary loss of the class; the
  average loss of the delayed passengers). DEFAULT: the legislature, from the loss data.
- The split between two negligent ships: efficiency is silent (`collision_due_care_nash`). DEFAULT: in proportion to
  fault, equally where fault cannot be told apart (the 1910 Convention's rule).
- General average where adjustment costs are positive: the choosers split (`Models.costlyAdjustment`). DEFAULT: general
  average for casualties above a threshold at which adjustment costs are small against the sacrifice; below it the loss
  lies where it falls (absorption).
- Whether the rule against killing an innocent to save others (above the veil) covers jettisoning an animal with
  standing to save a ship: left open. No being with standing is ever a general-average
  sacrifice or contribution (V114).

**Choices made**: (1) strict carrier liability with a
default cap per unit not below the ordinary loss of its class, and declared value above it; (2) the nautical-fault and
fire exemptions abolished; (3) no cap on liability for death or injury of passengers, compulsory insurance up to the
harm; (4) delay compensation only for causes within the carrier's control, at the average loss; (5) general average
kept as a default above an absorption threshold; (6) global limitation only toward contractual creditors who price it;
(7) maritime liens only for involuntary claims, crew wages and value-preserving claims, all others registered; (8)
collision by proportion of fault; (9) environmental salvage reward counting harm averted, paid by the one liable for it;
(10) life salvage rewarded as a rescue (Obligations' `RewardedRescue`), paid by the shipowner's insurer or the
victims' fund; (11) flag-state
minimum standards set at the level reaching all flag states, enforced by port states; (12) autonomous carriers under
V60, no cap on liability for injury.
-/

import Lex.ContractsII
import Lex.CommercialFinance
import Lex.Obligations
import Lex.Cyberspace

open Finset Filter

namespace Lex.Transport

open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le not_superior_of_floor
  not_superior_of_lt Transfers)

/-! ## 1. Carriage of goods: caps, declared value, the nautical-fault exemption (004.89) -/

section Goods

variable {X : Type*}

/-- **(004.89) A cap below the loss under-deters the carrier** (clean; Corporations' `judgmentProof_more_risk`). A
carrier choosing care `x` at cost `c x`, with chance `q x` of losing a shipment worth `h`, and liable at most `A < h`,
chooses care that leaves at least the chance of loss that efficient care leaves. -/
theorem cap_underdeters {c q : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Lex.Minimizes (Corporations.cappedCost c q h A) xA)
    (hs : Corporations.EfficientCare c q h xs) : q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hA hxA hs

/-- **(004.89) A cap at or above the ordinary loss, with declared value above it, gives efficient care for both
classes of shipper** (clean). For an ordinary shipment, whose loss `Ll` is within the cap `A`, the carrier bears the
whole loss and chooses efficient care; for a shipment whose higher value `Lh` was declared, the carrier bears `Lh`
(and charges for it) and chooses the efficient care for that value. This is Hadley v. Baxendale (a carrier case) as a
penalty default (Bebchuk and Shavell 1991; ContractsII's `hadley_le_of_free`). -/
theorem declaredValue_efficient {c q : X → ℝ} {Ll Lh A : ℝ} (hl : Ll ≤ A) {x y : X} :
    (Lex.Minimizes (Corporations.cappedCost c q Ll A) x ↔ Corporations.EfficientCare c q Ll x) ∧
    (Lex.Minimizes (fun z => c z + q z * Lh) y ↔ Corporations.EfficientCare c q Lh y) :=
  ⟨Corporations.minimumCapital_iff hl, Corporations.mandatoryInsurance_iff⟩

/-- **(004.89) At a fair surcharge, a risk-averse shipper declares the value of a valuable cargo** (every concave
utility; Insurance's `eu_fair_le`). A shipper of wealth `w` whose cargo, worth `L`, is lost with chance `q`, and who
undeclared recovers the cap `A` (paid for in the freight at `q A`), is no better off than declaring the full value at
the fair surcharge (`q L` in all): full cover at a fair price is the best fair contract. -/
theorem declare_preferred {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w L q A : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Insurance.eu u w L q A (q * A) ≤ Insurance.eu u w L q L (q * L) := by
  rw [Insurance.eu_full]
  exact Insurance.eu_fair_le hu hq0 hq1

variable {W : World} {C : Contract W}

/-- **(004.89) Between shipper and carrier the cheaper liability rule is chosen, given transfers (every chooser).**
Shipper `x` and carrier `y` get together a common amount less a joint cost (care, losses left, the cost of declaring,
the cost of contracting around the rule: ContractsII's `JointCost`). Where the declared-value regime `lD` costs the
pair no more in any state and less in some than unlimited liability `lU`, and the freight can move value between them,
unlimited liability is not justified. Without transfers the utilitarian alone rejects it
(`Contract.JointCost.not_superior`). Consistent with transfers: `ContractsII.Models.hadley_model`; transfers needed:
`ContractsII.Models.hadley_no_transfers`. -/
theorem unlimitedCargo_not_justified [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law} {κ c c' : C.State → ℝ}
    (h : Contract.JointCost C x y lU lD κ c c') (hxy : x ≠ y) (hT : Transfers C {x, y}) (hf : lD ∈ C.feasible)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lU :=
  h.not_justified hxy hT hf hle hlt

/-- **(004.89) The nautical-fault and fire exemptions are rejected, given transfers (every chooser).** Under the
exemption (`lE`) the carrier bears none of the losses from errors in navigation or management of the ship, which it
alone can avoid: its care is that of a carrier without liability (`cap_underdeters` with cap `0`), and the pair's
joint cost (care plus losses left, plus the cargo insurance the shipper buys instead) is no lower in any state and
higher in some than under carrier liability (`lL`). Given transfers through the freight, the exemption is not
justified. -/
theorem nauticalFault_not_justified [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law} {κ c c' : C.State → ℝ}
    (h : Contract.JointCost C x y lE lL κ c c') (hxy : x ≠ y) (hT : Transfers C {x, y}) (hf : lL ∈ C.feasible)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lE :=
  h.not_justified hxy hT hf hle hlt

end Goods

/-! ## 2. Passengers: caps on injury, delay (004.89) -/

section Passengers

variable {X : Type*}

/-- **(004.89) Compensation for delay at the passengers' loss makes the carrier's choice efficient** (clean). A carrier
choosing punctuality effort `x` at cost `c x`, with chance `d x` of a delay that costs its passengers `L` in all, and
paying `L` when it happens, minimizes its own cost exactly when it minimizes the social cost. -/
theorem delayCompensation_efficient {c d : X → ℝ} {L : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + d y * L) x ↔ Corporations.EfficientCare c d L x :=
  Corporations.mandatoryInsurance_iff

/-- **(004.89) Compensation for delays the carrier cannot influence deters nothing** (clean). Where the chance of the
delay `d0` does not depend on the carrier's effort (weather, air-traffic control, a strike outside it: "extraordinary
circumstances"), whatever sum `K` it must pay, it chooses the effort it would choose without paying anything. Such a
payment is insurance of the passenger, bundled into the fare, not deterrence. -/
theorem uncontrollable_no_deterrence {c d : X → ℝ} {K d0 : ℝ} (hd : ∀ y, d y = d0) {x : X} :
    Lex.Minimizes (fun y => c y + d y * K) x ↔ Lex.Minimizes c x := by
  constructor
  · intro h y
    have := h y
    simp only [hd] at this
    linarith
  · intro h y
    simp only [hd]
    linarith [h y]

/-- The cost of punctuality in the worked case: effort (`true`) costs `2`, none costs nothing. -/
def punctualCost : Bool → ℝ := fun x => if x then 2 else 0

/-- The chance of a delay in the worked case: `1/2` without effort, `0` with it. -/
noncomputable def delayChance : Bool → ℝ := fun x => if x then 0 else 1 / 2

/-- **(004.89) A fixed sum above the passengers' loss over-deters** (clean worked case). Effort costs `2` and removes a
delay that happens with chance `1/2` and costs the passengers `3`: accepting the delay is efficient (social cost `3/2`
against `2`). A carrier that must pay `6` per delay takes the effort, at a social cost of `2`. -/
theorem overcompensation_example :
    Corporations.EfficientCare punctualCost delayChance 3 false ∧
      Lex.Minimizes (fun y => punctualCost y + delayChance y * 6) true ∧
      Corporations.socialCost punctualCost delayChance 3 false <
        Corporations.socialCost punctualCost delayChance 3 true := by
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · cases y <;> norm_num [Corporations.socialCost, punctualCost, delayChance]
  · cases y <;> norm_num [punctualCost, delayChance]
  · norm_num [Corporations.socialCost, punctualCost, delayChance]

variable {W : World} {C : Contract W}

/-- **(004.89) A cap on liability for the death or injury of passengers is rejected where it changes the carrier's
care (every chooser weakly, the utilitarian strictly; V87, Corporations' `tortShield_not_justified`).** Under the cap
(`lC`) the carrier chooses the care `xA` that minimizes what it bears, and the beings of `G` (who may be passengers,
carriers' owners or insurers behind the veil) bear on average the social cost of `xA` (premise R). Under unlimited
liability with compulsory insurance rated on care (`lU`, V59) it chooses efficient care `xs`, and each being of `G`
bears the social cost of `xs` for sure. If `xA` is not efficient, `lU` is superior and the cap is not justified. A
passenger cannot spread the risk to its own body as a lender spreads loans, so V84's case for limited liability does
not reach it. Consistent: `Models.passengerCap_consistent`; the inefficiency of `xA` is needed:
`Models.passengerCap_needed`. -/
theorem passengerCap_not_justified {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : Corporations.EfficientCare c q h xs) (hne : ¬ Corporations.EfficientCare c q h xA) {lC lU : C.Law}
    {G : Finset W.Being} {base : W.Being → ℝ}
    (hR : Corporations.Reciprocal C G lC base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lU base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b = C.welfare lC s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lU ∈ C.feasible) : C.Superior lU lC ∧ ¬ C.Justified lC :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end Passengers

/-! ## 3. General average (004.90) -/

section GeneralAverage

/-- **A party's contribution in general average**: the sacrifice `L` shared in proportion to the values `v` saved,
over the parties `S` to the common adventure (hull, cargo, freight). -/
noncomputable def gaShare {ι : Type*} (v : ι → ℝ) (S : Finset ι) (L : ℝ) (j : ι) : ℝ :=
  v j / (∑ i ∈ S, v i) * L

/-- **(004.90) The contributions add up to the sacrifice** (clean). Whatever the values, the parties together make
good exactly what was sacrificed: general average moves the loss, it neither adds nor removes any. -/
theorem gaShare_sum {ι : Type*} {v : ι → ℝ} {S : Finset ι} (hV : ∑ i ∈ S, v i ≠ 0) (L : ℝ) :
    ∑ j ∈ S, gaShare v S L j = L := by
  unfold gaShare
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hV, one_mul]

/-- **(004.90) Under general average every party ranks the possible sacrifices by their size** (clean). A party with a
positive share of the values bears, for each possible sacrifice, its share of that sacrifice: it prefers one sacrifice
to another exactly when it is the smaller. The master who chooses what to sacrifice, for whichever party it acts, then
chooses the least loss to the adventure. -/
theorem ga_aligned {ι : Type*} {v : ι → ℝ} {S : Finset ι} {j : ι} (hθ : 0 < v j / ∑ i ∈ S, v i) {L L' : ℝ} :
    gaShare v S L j ≤ gaShare v S L' j ↔ L ≤ L' := by
  unfold gaShare
  exact ⟨fun h => le_of_mul_le_mul_left h hθ, fun h => mul_le_mul_of_nonneg_left h hθ.le⟩

/-- What the hull owner bears of a sacrifice without general average: the whole of it if it is its own property
(`own`), nothing if it is cargo. -/
def noGABurden (own : Bool) (L : ℝ) : ℝ := if own then L else 0

/-- **(004.90) Without general average the master's choice is not aligned** (clean worked case). Sacrificing tackle of
the ship costs `2`, jettisoning cargo `5`. A master acting for the hull owner bears `2` for the first and nothing for
the second, so it jettisons the cargo, though the loss to the adventure is larger. Under general average, with the hull
holding half the values, it bears `1` against `5/2` and sacrifices the tackle. -/
theorem noGA_misaligned :
    noGABurden false 5 < noGABurden true 2 ∧ (2 : ℝ) < 5 ∧ (1 / 2 : ℝ) * 2 < 1 / 2 * 5 := by
  norm_num [noGABurden]

/-- **(004.90) A risk-averse party prefers its general-average share to the sacrifice falling on it with the chance of
its value share** (every concave utility). If the chance that the sacrifice falls on a party's property is its share
`θ` of the values, bearing the sacrifice `L` with chance `θ` is worth no more than bearing `θ L` for sure: general
average is mutual insurance among hull and cargo. -/
theorem ga_share_preferred {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w L θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * u w + θ * u (w - L) ≤ u (w - θ * L) := by
  have key := hu.2 (Set.mem_univ w) (Set.mem_univ (w - L)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - θ) * w + θ * (w - L) = w - θ * L by ring] at key
  exact key

variable {W : World} {C : Contract W}

/-- **(004.90) General average is superior to leaving the sacrifice where it falls (every chooser weakly; the
maximin-type chooser strictly; the core's `superior_of_equalize`).** The parties `G` to a common adventure have equal
chances behind the veil (equal interests). Under general average (`lGA`) each of them gets, in each state, the level
`m s`, at least the mean of what they get without it (`lN`): adjustment costs no more than nothing on average. Every
other being fares alike, and in some state some party (the one whose property was sacrificed) is below the common
level. Then general average is superior. Where adjustment costs push the common level below the mean, the choosers
split (`Models.costlyAdjustment`). -/
theorem generalAverage_superior {G : Finset W.Being} {lN lGA : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (hga : ∀ s, ∀ b ∈ G, C.welfare lGA s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lGA s b)
    (hloss : ∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) : C.Superior lGA lN :=
  Contract.superior_of_equalize hch hga hmean hout hloss

/-- **(004.90) The law without general average is not justified** where general average is feasible, under the
hypotheses of `generalAverage_superior`. -/
theorem noGA_not_justified {G : Finset W.Being} {lN lGA : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (hga : ∀ s, ∀ b ∈ G, C.welfare lGA s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lGA s b)
    (hloss : ∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) (hf : lGA ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf (generalAverage_superior hch hga hmean hout hloss)

end GeneralAverage

/-! ## 4. Limitation of the shipowner's liability (004.90) -/

section Limitation

variable {X : Type*}

/-- **(004.90) A limitation fund below the harm under-deters the shipowner** (clean). A fund `A` fixed by tonnage, not
by the harm, below the harm `h` a casualty can do (a spill, a collision with a passenger ship), leaves the owner
choosing care that leaves at least the chance of a casualty that efficient care leaves. -/
theorem limitationFund_underdeters {c q : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Lex.Minimizes (Corporations.cappedCost c q h A) xA)
    (hs : Corporations.EfficientCare c q h xs) : q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hA hxA hs

variable {W : World} {C : Contract W}

/-- **(004.90) Global limitation of liability against those harmed otherwise than by contract is rejected (every
chooser weakly, the utilitarian strictly; V87).** Under global limitation (`lG`) the owner chooses the care `xA` that
minimizes what it bears up to the fund, and the beings of `G` (owners, crews, passengers, other ships, coastal beings,
behind the veil) bear on average the social cost of `xA`; under liability up to the harm with compulsory insurance
rated on care (`lI`) the owner takes efficient care `xs` and every being of `G` bears its social cost for sure. If
`xA` is not efficient, global limitation is not justified. Toward contractual creditors who price and spread the risk,
limitation is limited liability (V84; `Corporations.Priced.not_justified`). -/
theorem globalLimitation_not_justified {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : Corporations.EfficientCare c q h xs) (hne : ¬ Corporations.EfficientCare c q h xA) {lG lI : C.Law}
    {G : Finset W.Being} {base : W.Being → ℝ}
    (hR : Corporations.Reciprocal C G lG base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lI base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b = C.welfare lG s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lI ∈ C.feasible) : C.Superior lI lG ∧ ¬ C.Justified lG :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end Limitation

/-! ## 5. Maritime liens (004.90) -/

section Liens

/-- **(004.90) A lien for salvage ranking first leaves the earlier mortgagee no worse** (clean). Without the salvage
the ship is lost and the mortgagee, owed `D ≥ 0`, recovers nothing; with it the ship is worth `V`, the salvor is paid
`S ≤ V` first (the reward never exceeds the value saved), and the mortgagee recovers `min (V - S) D ≥ 0`. The same
holds for necessaries that kept the ship in being. -/
theorem salvageLien_no_loss {V S D : ℝ} (hS : S ≤ V) (hD : 0 ≤ D) : min 0 D ≤ min (V - S) D := by
  rw [min_eq_left hD]
  exact le_min (by linarith) hD

/-- **(004.90) Ranking after the mortgagee, a salvor of a ship worth less than its debt is paid nothing** (clean). -/
theorem junior_salvor_unpaid {V S D : ℝ} (hVD : V ≤ D) (hS : 0 ≤ S) : min S (max (V - D) 0) = 0 := by
  rw [max_eq_right (by linarith)]
  exact min_eq_right hS

/-- **(004.90) ... and so does not attempt a costly rescue** (I1 in the clean form of Obligations' `Attempts`). With a
cost `c > 0` and nothing to be paid, the self-interested salvor stays away, though the rescue may save the mortgagee's
security. -/
theorem junior_salvor_declines {π c V S D : ℝ} (hVD : V ≤ D) (hS : 0 ≤ S) (hc : 0 < c) :
    ¬ Obligations.Attempts π (min S (max (V - D) 0)) c := by
  rw [junior_salvor_unpaid hVD hS]
  unfold Obligations.Attempts
  rw [mul_zero]
  exact not_le.2 hc

variable {W : World} {C : Contract W}

/-- **(004.90) A secret maritime lien is rejected (every chooser, no transfers needed; V124(2), CommercialFinance's
`secretLien_not_justified`).** Where later lenders and buyers of a ship protect themselves against liens they cannot
see by verifying, at a cost passed on to the owner through the price of credit, and a register costs less, the owner
saves the difference and nobody is worse off (premise `Contract.Saving` (from Lex.CommercialFinance), consistent:
`CommercialFinance.Models.notice_consistent`, needed: `CommercialFinance.Models.saving_needed`). The law under which an
unregistered lien for a contractual claim binds later creditors is not justified. -/
theorem secretMaritimeLien_not_justified {lS lR : C.Law} {d : W.Being} {κ : C.State → ℝ}
    (h : Contract.Saving C lS lR d κ) (hf : lR ∈ C.feasible) : ¬ C.Justified lS :=
  CommercialFinance.secretLien_not_justified h hf

/-- **(004.90) The law without first rank for value-preserving claims is rejected (every chooser; CommercialFinance's
purchase-money argument, `noPM_not_justified`).** Where first rank for salvage or necessaries lets a rescue or a supply
be made that the overhang would otherwise block (`junior_salvor_declines`), the provider is paid, the owner is no worse
and the earlier creditor gains (`salvageLien_no_loss`): premise `Contract.Saving` (from Lex.CommercialFinance) with the earlier creditor as
the saver (consistent: `CommercialFinance.Models.pmsi_consistent`). -/
theorem noPreservationPriority_not_justified {lN lP : C.Law} {d : W.Being} {κ : C.State → ℝ}
    (h : Contract.Saving C lN lP d κ) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  CommercialFinance.noPM_not_justified h hf

end Liens

/-! ## 6. Collision (004.90) -/

section Collision

/-- **(004.90) Due care by both ships is an equilibrium whatever the split between two negligent ships** (clean;
Landes and Posner). Due care costs a ship `e`; the chance of a collision is `pdd` when both take due care and `pnd` when
it alone does not; the loss is `L ≥ 0`. If neither is negligent, a ship bears the share `β ∈ [0, 1]` of the loss
(where it falls; any `β ≤ 1`, so the proof needs no lower bound); if it alone is negligent, the whole. If due care is worth its cost (`e ≤ (pnd − pdd) L`), deviating
from due care never pays. The split `α` between two negligent ships does not enter: at a deviation by one ship from
due care only one ship is negligent. So efficiency does not choose between division by fault, equal division and any
other split. -/
theorem collision_due_care_nash {e pnd pdd L β : ℝ} (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hp : 0 ≤ pdd)
    (heff : e ≤ (pnd - pdd) * L) : e + pdd * (β * L) ≤ pnd * L := by
  have h1 : β * L ≤ L := by nlinarith
  have h2 : pdd * (β * L) ≤ pdd * L := mul_le_mul_of_nonneg_left h1 hp
  nlinarith

end Collision

/-! ## 7. Salvage: harm averted to others (004.90) -/

section Salvage

/-- **(004.90) A reward counting only the property saved under-induces rescues that avert harm to others** (clean;
Obligations' `Attempts`). A rescue costing `c`, succeeding with chance `π`, saves property worth `Hp` and averts harm
`He` to others (a spill, a wreck in a fairway). Where `π Hp < c ≤ π (Hp + He)`, the rescue is efficient but a reward
capped at the property saved does not induce it; a reward that may reach the harm averted does. -/
theorem propertyOnly_underinduces {π c Hp He : ℝ} (hlow : π * Hp < c) (heff : c ≤ π * (Hp + He)) :
    ¬ Obligations.Attempts π Hp c ∧ Obligations.Attempts π (Hp + He) c :=
  ⟨not_le.2 hlow, heff⟩

/-- **(004.90) A reward between the rescue's expected cost and the value saved, harm averted included, leaves the
salvor and the one liable for the harm no worse off** (clean; Obligations' `reward_both_gain`). The payer is the one
whose liability the rescue averts (the shipowner and its insurer). -/
theorem envReward_both_gain {π R c Hp He : ℝ} (hπ : 0 ≤ π) (hatt : Obligations.Attempts π R c)
    (hR : R ≤ Hp + He) : 0 ≤ π * R - c ∧ 0 ≤ π * (Hp + He - R) :=
  Obligations.reward_both_gain hπ hatt hR

variable {W : World} {C : Contract W}

/-- **(004.90) Leaving environmental salvage unrewarded is rejected (every chooser; Obligations'
`RewardedRescue`).** Under `lR` the salvor `r` is paid, by the owner `v` whose liability the rescue averts, a reward
between its cost and the harm averted; under `lN` no reward for harm averted is paid and the rescue is not made. Nobody
is worse off under `lR` and someone is better off (consistent: `Obligations.Models.salvage_model`). -/
theorem envSalvage_not_justified {r v : W.Being} {lN lR : C.Law} (h : Obligations.RewardedRescue C r v lN lR)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hf

end Salvage

/-! ## 8. Flags of convenience (004.90) -/

section Flags

variable {W : World} {C : Contract W}

/-- **(004.90) The race among flag states is rejected (every chooser; Cyberspace's `standards_race_rejected`).** Where
each flag state's standard of safety, crewing and pollution prevention benefits beings beyond its registry (a spillover
`σ ≠ 0`: ships sail everywhere) and each sets its own for its registry alone (a local equilibrium), the law under which
a level reaching all flag states sets minimum standards is better for some being and worse for none: the local
equilibrium is not justified. -/
theorem flagRace_rejected {J : Type*} [Fintype J] [DecidableEq J] {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0)
    (hJ : 2 ≤ Fintype.card J) {p : J → ℝ} (hp : Subsidiarity.LocalEquilibrium σ p) {lown lmin : C.Law}
    (hown : ∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b))
    (hmin : ∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b))
    (hf : lmin ∈ C.feasible) (s₀ : C.State) (b₀ : W.Being) : ¬ C.Justified lown :=
  Cyberspace.standards_race_rejected hσ hJ hp hown hmin hf s₀ b₀

end Flags

/-! ## 9. Models

Every model uses `Worlds.Kinds.mk` (Lex.Insurance's `Models.mk`): three beings (an individual, an AI in a robot, a merged being in cyberspace),
three equally likely states with one bad actor in each, so every axiom of `Lex.Axioms` and G3 hold
(`Worlds.Kinds.mk_badMinority`). -/

namespace Models

open Worlds.Kinds

/-! ### Model P: a cap on passengers' claims (premise R and `Insured` consistent) -/

/-- The laws of model P. -/
inductive LP
  /-- Liability for injury capped: the carrier takes no care; in the state of its own index a being is the injured
  passenger and recovers too little. -/
  | cap
  /-- Unlimited liability, compulsory insurance rated on care: the carrier takes care, the cost spread in the fare. -/
  | insured

/-- Welfare in model P: under the cap a being gets `-5` when injured and `10` otherwise (mean `5`, the base `10` less
the social cost `5` of no care); insured, it gets `9` (the base less the social cost `1` of care). -/
noncomputable def wP : LP → Fin 3 → B → ℝ
  | .cap, s, b => if s = b then -5 else 10
  | .insured, _, _ => 9

/-- **Model P.** -/
noncomputable abbrev cP : Contract worldK := mk LP Set.univ wP

/-- **Model P: the premises of `passengerCap_not_justified` are consistent, and the cap is rejected.** With
Corporations' worked case (care costs `1`, prevents a harm of `10` that otherwise happens with chance `1/2`), premise R
holds for the cap with the social cost of no care, `Insured` for unlimited liability with the social cost of care; the
cap is not justified, unlimited insured liability is, and G3 holds. -/
theorem passengerCap_consistent :
    Corporations.Reciprocal cP Finset.univ LP.cap (fun _ => 10)
        (Corporations.socialCost Corporations.exCare Corporations.exProb 10 false) ∧
      Corporations.Insured cP Finset.univ LP.insured (fun _ => 10)
        (Corporations.socialCost Corporations.exCare Corporations.exProb 10 true) ∧
      ¬ cP.Justified LP.cap ∧ cP.Justified LP.insured ∧ BadMinority cP := by
  have hR : Corporations.Reciprocal cP Finset.univ LP.cap (fun _ => 10)
      (Corporations.socialCost Corporations.exCare Corporations.exProb 10 false) := by
    refine ⟨fun b _ => ?_⟩
    show ∑ s : Fin 3, (1 : ℝ) * wP .cap s b =
      ∑ s : Fin 3, (1 : ℝ) * (10 - Corporations.socialCost Corporations.exCare Corporations.exProb 10 false)
    fin_cases b <;>
      norm_num [Fin.sum_univ_three, wP, Corporations.socialCost, Corporations.exCare, Corporations.exProb]
  have hI : Corporations.Insured cP Finset.univ LP.insured (fun _ => 10)
      (Corporations.socialCost Corporations.exCare Corporations.exProb 10 true) := by
    refine ⟨fun s b _ => ?_⟩
    show wP .insured s b = 10 - Corporations.socialCost Corporations.exCare Corporations.exProb 10 true
    norm_num [wP, Corporations.socialCost, Corporations.exCare, Corporations.exProb]
  have hex := Corporations.judgmentProof_example
  have h := passengerCap_not_justified (C := cP) hex.1 hex.2.1 hR hI
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (Finset.mem_univ 0) ⟨0, Finset.mem_univ 0⟩ (Set.mem_univ _)
  refine ⟨hR, hI, h.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | cap =>
    exact not_superior_of_floor (t := 9) (fun _ _ => le_rfl) ⟨0, 0, by show wP .cap 0 0 < 9; norm_num [wP]⟩
  | insured => exact Contract.superior_irrefl _

/-- The laws of model P0. -/
inductive LP0
  /-- A cap that does not change the carrier's care, the passengers' residual risk insured first-party. -/
  | cap
  /-- Unlimited liability with compulsory insurance. -/
  | insured

/-- Welfare in model P0: both laws give every being `9` in every state. -/
noncomputable def wP0 : LP0 → Fin 3 → B → ℝ
  | _, _, _ => 9

/-- **Model P0.** -/
noncomputable abbrev cP0 : Contract worldK := mk LP0 Set.univ wP0

/-- **The under-deterrence premise of `passengerCap_not_justified` is needed.** Where the cap does not change the
carrier's care and the passengers' residual risk is insured at the same cost, the cap gives every being what
unlimited liability gives, and the capped law is justified. G3 holds. -/
theorem passengerCap_needed : cP0.Justified LP0.cap ∧ BadMinority cP0 :=
  ⟨⟨Set.mem_univ _, fun _ _ => not_superior_of_le fun _ _ => le_rfl⟩, mk_badMinority⟩

/-! ### Model GA: general average (the equalizing premise consistent; the mean condition needed) -/

/-- The laws of model GA. -/
inductive LG
  /-- No general average: in the state of its own index a being's property is sacrificed (it loses `3`). -/
  | noGA
  /-- General average without adjustment costs: each bears `1`. -/
  | ga
  /-- General average whose adjustment costs a further `1` each. -/
  | costly

/-- Welfare in model GA. -/
noncomputable def wG : LG → Fin 3 → B → ℝ
  | .noGA, s, b => if s = b then 7 else 10
  | .ga, _, _ => 9
  | .costly, _, _ => 8

/-- **Model GA.** -/
noncomputable abbrev cG : Contract worldK := mk LG Set.univ wG

/-- **Model GA: the premises of `generalAverage_superior` are consistent.** General average is superior to leaving
the sacrifice where it falls, the law without it is not justified against it, and G3 holds. -/
theorem generalAverage_consistent :
    cG.Superior LG.ga LG.noGA ∧ ¬ cG.Justified LG.noGA ∧ BadMinority cG := by
  have hs : cG.Superior LG.ga LG.noGA := by
    refine generalAverage_superior (G := Finset.univ) (m := fun _ => 9) (w0 := 1) (fun _ _ => rfl)
      (fun s b _ => rfl) (fun s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb)
      ⟨0, 0, Finset.mem_univ 0, by show wG .noGA 0 0 < 9; norm_num [wG]⟩
    show ∑ b : B, wG .noGA s b ≤ (Finset.univ : Finset B).card * 9
    fin_cases s <;> norm_num [Fin.sum_univ_three, wG]
  exact ⟨hs, not_justified_of_superior (Set.mem_univ _) hs, mk_badMinority⟩

/-- **The mean condition is needed: costly adjustment splits the choosers.** Where adjusting general average costs
each party `1`, so that the common level `8` is below the mean `9`, the law without general average and the costly
general average are both justified against each other: the utilitarian prefers the first, the cautious chooser the
second. G3 holds. -/
theorem costlyAdjustment :
    ¬ cG.Superior LG.costly LG.noGA ∧ ¬ cG.Superior LG.noGA LG.costly ∧ BadMinority cG := by
  refine ⟨not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_),
    not_superior_of_floor (t := 8) (fun _ _ => le_rfl) ⟨0, 0, by show wG .noGA 0 0 < 8; norm_num [wG]⟩,
    mk_badMinority⟩
  rw [mk_value, mk_value]
  norm_num [Fin.sum_univ_three, wG]

end Models

end Lex.Transport
