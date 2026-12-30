import Lex.Animals
import Lex.Antitrust
import Lex.Axioms
import Lex.BoundedTransfers
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.CommercialFinance
import Lex.Contracts
import Lex.ContractsII
import Lex.Corporations
import Lex.CorporationsII
import Lex.CorporationsIII
import Lex.CounterCivil
import Lex.CulturalProperty
import Lex.DoubleDistortion
import Lex.IP
import Lex.IPII
import Lex.International
import Lex.Lineages
import Lex.Litigation
import Lex.Migrate.ContractsIIW
import Lex.Migrate.CorporationsIIIW
import Lex.Migrate.CorporationsIIW
import Lex.Migrate.CulturalPropertyW
import Lex.Migrate.IPIIW
import Lex.Migrate.IPW
import Lex.Migrate.ObligationsW
import Lex.Migrate.PropertyIIW
import Lex.Migrate.PropertyW
import Lex.Obligations
import Lex.PersonalRights
import Lex.Property
import Lex.PropertyII
import Lex.RankFree
import Lex.Space
import Lex.Torts
import Lex.TortsII

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E04_1_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ), Lex.Property.Commons C G lo lq A c Xs d e κ → lq ∈ C.feasible → ¬C.Justified lo

def E04_1_c2 : Prop :=
  ∀ (ι : Type) (G : Finset ι) (A : ℝ → ℝ) (c Xs : ℝ) (e : ι → ℝ), Lex.Property.IsNash G A c e → Lex.Property.IsEfficient A c Xs → ∀ (i j : ι), i ∈ G → j ∈ G → i ≠ j → 0 < e i → ∀ (d : ℝ), HasDerivAt A d (Lex.Property.tot G e) → d < 0 → Lex.Property.surplus A c (Lex.Property.tot G e) < Lex.Property.surplus A c Xs

def E04_1_c3 : Prop :=
  ∀ (A : ℝ → ℝ) (c Xs : ℝ), AntitoneOn A (Set.Ici 0) → MonotoneOn (Lex.Property.surplus A c) (Set.Icc 0 Xs) → ∀ (qi Y : ℝ), 0 ≤ Y → qi + Y = Xs → ∀ (y : ℝ), 0 ≤ y → y ≤ qi → y * (A (y + Y) - c) ≤ qi * (A (qi + Y) - c)

def E04_1_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ), Lex.Property.Commons C G lo lq A c Xs d e κ → C.Superior lq lo

def E04_1_c5 : Prop :=
  ∀ (A : ℝ → ℝ) (c Xs E ei : ℝ),
    0 < E →
      0 < ei → Lex.Property.surplus A c E < Lex.Property.surplus A c Xs → ei * (A E - c) < ei * Xs / E * (A Xs - c)

def E04_1 : Prop :=
  E04_1_c1 ∧ E04_1_c2 ∧ E04_1_c3 ∧ E04_1_c4 ∧ E04_1_c5

theorem E04_1_holds : E04_1 := by
  unfold E04_1
  exact ⟨(by unfold E04_1_c1; exact @Lex.Property.openAccess_not_justified), (by unfold E04_1_c2; exact @Lex.Property.open_access_inefficient), (by unfold E04_1_c3; exact @Lex.Property.quota_best), (by unfold E04_1_c4; exact @Lex.Property.quotas_superior), (by unfold E04_1_c5; exact @Lex.Property.proportional_quota_gt)⟩

def E04_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ) (lvl : C.Action → ℝ), Lex.Property.PresentOwnership C lp lt owner later u p R lvl → lt ∈ C.feasible → ¬C.Justified lp

def E04_2_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ) (lvl : C.Action → ℝ), Lex.Property.PresentOwnership C lp lt owner later u p R lvl → C.Superior lt lp

def E04_2_c3 : Prop :=
  ∀ (p : ℝ → ℝ) (R c : ℝ), StrictMonoOn p (Set.Icc 0 R) → c ∈ Set.Icc 0 R → p R ≤ p c → c = R

def E04_2_c4 : Prop :=
  ∀ (u : ℝ → ℝ) (R β c : ℝ), StrictMonoOn u (Set.Icc 0 R) → β < 1 → c ∈ Set.Icc 0 R → (∀ c' ∈ Set.Icc 0 R, u c' + β * u (R - c') ≤ u c + β * u (R - c)) → R / 2 ≤ c

def E04_2_c5 : Prop :=
  ∀ (v b m : ℝ), Lex.Space.vickrey v b m ≤ Lex.Space.vickrey v v m

def E04_2 : Prop :=
  E04_2_c1 ∧ E04_2_c2 ∧ E04_2_c3 ∧ E04_2_c4 ∧ E04_2_c5

theorem E04_2_holds : E04_2 := by
  unfold E04_2
  exact ⟨(by unfold E04_2_c1; exact @Lex.Property.presentOwnership_not_justified), (by unfold E04_2_c2; exact @Lex.Property.trusteeship_superior), (by unfold E04_2_c3; exact @Lex.Property.owner_takes_all), (by unfold E04_2_c4; exact @Lex.Property.bequest_takes_half), (by unfold E04_2_c5; exact @Lex.Space.vickrey_truthful)⟩

def E04_3_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being) (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ), Lex.Property.Takings C G lk lu official target V v w → ∀ (w0 : ℝ), (∀ b ∈ G, w b = w0) → lk ∈ C.feasible → ¬C.Justified lu

def E04_3_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being) (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ), Lex.Property.Takings C G lk lu official target V v w → ∀ (w0 : ℝ), (∀ b ∈ G, w b = w0) → C.Superior lk lu

def E04_3_c3 : Prop :=
  ∀ (k v : ℝ), (∀ (V : ℝ), k < V ↔ v < V) ↔ k = v

def E04_3_c4 : Prop :=
  ∀ (v : ℝ), 0 < v → ∃ V, 0 < V ∧ V < v

def E04_3_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being) (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ), Lex.Property.Takings C G lk lu official target V v w → ∀ (s : C.State), C.bad s official → C.welfare lu s (target s) < C.welfare lk s (target s)

def E04_3_c6 : Prop :=
  (Lex.Property.Models.takeM Lex.Property.Models.richW 10).Justified Lex.Property.Models.TkLaw.uncomp

def E04_3 : Prop :=
  E04_3_c1 ∧ E04_3_c2 ∧ E04_3_c3 ∧ E04_3_c4 ∧ E04_3_c5 ∧ E04_3_c6

theorem E04_3_holds : E04_3 := by
  unfold E04_3
  exact ⟨(by unfold E04_3_c1; exact @Lex.Property.uncompensated_not_justified), (by unfold E04_3_c2; exact @Lex.Property.compensation_superior), (by unfold E04_3_c3; exact @Lex.Property.compensation_efficient_iff), (by unfold E04_3_c4; exact @Lex.Property.uncompensated_overtakes), (by unfold E04_3_c5; exact @Lex.Property.bad_official_harms_target), (by unfold E04_3_c6; exact @Lex.Property.Models.rich_owner_justified)⟩

def E04_4_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Lex.Space.Race C G lr base V c win t e → ∀ (la : C.Law), la ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E04_4_c2 : Prop :=
  ∀ (V : ℝ) (c : ℝ → ℝ) (t : ℝ), ContinuousWithinAt c (Set.Iio t) t → Lex.Space.NoPreempt V c t → V - c t ≤ 0

def E04_4_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
    (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ),
    Lex.Space.Race C G lr base V c win t e →
      ∀ la ∈ C.feasible,
        (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E04_4_c4 : Prop :=
  ∀ (v b m : ℝ), Lex.Space.vickrey v b m ≤ Lex.Space.vickrey v v m

def E04_4_c5 : Prop :=
  ∀ (p R k : ℝ), 0 < p → (0 ≤ Lex.PropertyII.searchPay p R k ↔ k / p ≤ R)

def E04_4_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lp lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lp s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lp s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lt s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lp s b = C.welfare lt s b) → C.Superior lt lp

def E04_4 : Prop :=
  E04_4_c1 ∧ E04_4_c2 ∧ E04_4_c3 ∧ E04_4_c4 ∧ E04_4_c5 ∧ E04_4_c6

theorem E04_4_holds : E04_4 := by
  unfold E04_4
  exact ⟨(by unfold E04_4_c1; exact @Lex.PropertyII.firstPossession_not_justified), (by unfold E04_4_c2; exact @Lex.Space.race_dissipates), (by unfold E04_4_c3; exact @Lex.Space.Race.not_justified), (by unfold E04_4_c4; exact @Lex.Space.vickrey_truthful), (by unfold E04_4_c5; exact @Lex.PropertyII.searches_iff), (by unfold E04_4_c6; exact @Lex.Contract.superior_of_trust)⟩

def E04_5_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (_inst : DecidableEq W.Being) (G : Finset W.Being) (f : W.Being), f ∈ G → 2 ≤ G.card → ∀ (lR lT : C.Law) (w0 x g : ℝ), 0 < g → (∀ b ∈ G, C.chance b = w0) → (∀ (s : C.State), C.welfare lR s f = x + g) → (∀ (s : C.State), ∀ b ∈ G, b ≠ f → C.welfare lR s b = x) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = x + g / ↑G.card) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lR s b = C.welfare lT s b) → C.Superior lT lR

def E04_5_c2 : Prop :=
  ∀ (p R k : ℝ), 0 < p → (0 ≤ Lex.PropertyII.searchPay p R k ↔ k / p ≤ R)

def E04_5_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lN lR : C.Law), lR ∈ C.feasible → ∀ (f : W.Being), (∀ (s : C.State) (b : W.Being), C.welfare lN s b ≤ C.welfare lR s b) → (∃ s, C.welfare lN s f < C.welfare lR s f) → ¬C.Justified lN

def E04_5_c4 : Prop :=
  ¬(Lex.Worlds.Space4.spaceC (Fin 3) Set.univ Lex.PropertyII.Models.wDisc fun x x_1 => 2).Justified 0 ∧ (Lex.Worlds.Space4.spaceC (Fin 3) Set.univ Lex.PropertyII.Models.wDisc fun x x_1 => 2).Superior 2 1 ∧ (Lex.Worlds.Space4.spaceC (Fin 3) Set.univ Lex.PropertyII.Models.wDisc fun x x_1 => 2).Justified 2 ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC (Fin 3) Set.univ Lex.PropertyII.Models.wDisc fun x x_1 => 2)

def E04_5 : Prop :=
  E04_5_c1 ∧ E04_5_c2 ∧ E04_5_c3 ∧ E04_5_c4

theorem E04_5_holds : E04_5 := by
  unfold E04_5
  exact ⟨(by unfold E04_5_c1; exact @Lex.PropertyII.leastReward_superior), (by unfold E04_5_c2; exact @Lex.PropertyII.searches_iff), (by unfold E04_5_c3; exact @Lex.PropertyII.noReward_not_justified), (by unfold E04_5_c4; exact @Lex.PropertyII.Models.discovery_consistent)⟩

open scoped Classical in

def E04_6_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] [inst : DecidableEq W.Being] (o bu : W.Being)
    (lD lC : C.Law) (κ : C.State → ℝ) (a b L lam M : ℝ),
    Lex.Contract.CostlyTransfers C ({o, bu} : Finset W.Being) lam →
      0 ≤ lam →
        lC ∈ C.feasible →
          (∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lD s c ≤ C.welfare lC s c) →
            (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lD s = κ s - Lex.PropertyII.borne b L) →
              (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lC s = κ s - Lex.PropertyII.borne a L) →
                (∀ (s : C.State), Lex.Contract.lossOf C ({o, bu} : Finset W.Being) lD lC s ≤ M) →
                  Max.max (lam - 1) 0 * M < Lex.PropertyII.borne b L - Lex.PropertyII.borne a L →
                    ¬Lex.Contract.Justified C lD

def E04_6_c2 : Prop :=
  ∀ (aO kB L : ℝ), (if aO < kB then Lex.PropertyII.borne aO L else Lex.PropertyII.borne kB L) = Min.min (Lex.PropertyII.borne aO L) (Lex.PropertyII.borne kB L)

def E04_6_c3 : Prop :=
  ∀ (a b L : ℝ), a < b → a < L → Lex.PropertyII.borne a L < Lex.PropertyII.borne b L

def E04_6 : Prop :=
  E04_6_c1 ∧ E04_6_c2 ∧ E04_6_c3

theorem E04_6_holds : E04_6 := by
  unfold E04_6
  exact ⟨(by unfold E04_6_c1; exact @Lex.Migrate.PropertyIIW.dearerAvoider_not_justified_W), (by unfold E04_6_c2; exact @Lex.PropertyII.goodFaith_rule_cost), (by unfold E04_6_c3; exact @Lex.PropertyII.cheaper_avoider_lt)⟩

def E04_7_c1 : Prop :=
  ∀ (m k L : ℝ), m < k → m < L → Lex.PropertyII.borne m L < Lex.PropertyII.borne k L

def E04_7_c2 : Prop :=
  ∀ (n k kr R : ℝ), 0 ≤ n * (k - kr) - R ↔ R ≤ n * (k - kr)

open scoped Classical in

def E04_7_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] [inst : DecidableEq W.Being] (o bu : W.Being)
    (lD lC : C.Law) (κ : C.State → ℝ) (a b L lam M : ℝ),
    Lex.Contract.CostlyTransfers C ({o, bu} : Finset W.Being) lam →
      0 ≤ lam →
        lC ∈ C.feasible →
          (∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lD s c ≤ C.welfare lC s c) →
            (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lD s = κ s - Lex.PropertyII.borne b L) →
              (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lC s = κ s - Lex.PropertyII.borne a L) →
                (∀ (s : C.State), Lex.Contract.lossOf C ({o, bu} : Finset W.Being) lD lC s ≤ M) →
                  Max.max (lam - 1) 0 * M < Lex.PropertyII.borne b L - Lex.PropertyII.borne a L →
                    ¬Lex.Contract.Justified C lD

def E04_7_c4 : Prop :=
  ∀ (R s0 s : ℝ), 0 ≤ R → 0 < s → ∃ N, ∀ (n : ℕ), N ≤ n → R + ↑n * s0 < Lex.CommercialFinance.chainCost s n

def E04_7 : Prop :=
  E04_7_c1 ∧ E04_7_c2 ∧ E04_7_c3 ∧ E04_7_c4

theorem E04_7_holds : E04_7 := by
  unfold E04_7
  exact ⟨(by unfold E04_7_c1; exact @Lex.PropertyII.register_conclusive), (by unfold E04_7_c2; exact @Lex.PropertyII.registry_pays_iff), (by unfold E04_7_c3; exact @Lex.Migrate.PropertyIIW.dearerAvoider_not_justified_W), (by unfold E04_7_c4; exact @Lex.CommercialFinance.register_eventually_cheaper)⟩

def E04_8_c1 : Prop :=
  ∀ (a : ℝ → ℝ), StrictAnti a → ∀ (c g0 : ℝ), 0 < c → ∀ (T : ℝ), c * a (T + 1) + g0 < c * a T + g0

def E04_8 : Prop :=
  E04_8_c1

theorem E04_8_holds : E04_8 := by
  unfold E04_8
  exact (by unfold E04_8_c1; exact @Lex.PropertyII.registered_no_best)

def E04_9_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Lex.Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → D.Only lP lM h → (∀ (s : C.State), C.welfare lP s h ≤ C.welfare lM s h) → (∃ s, C.welfare lP s h < C.welfare lM s h) → ¬C.Justified lP

def E04_9_c2 : Prop :=
  ∀ (v c : ℕ → ℝ) (T0 : ℕ), (∀ (t : ℕ), T0 ≤ t → v t ≤ c t) → ∀ (N t1 : ℕ), T0 ≤ t1 → t1 < N → v t1 < c t1 → LT.lt (α := ℝ) (∑ t ∈ Finset.range N, (v t - c t)) (∑ t ∈ Finset.range (Min.min T0 N), (v t - c t))

def E04_9_c3 : Prop :=
  ∀ (S d τ : ℝ), S - d ≤ τ → Lex.Property.reached S d τ = d

def E04_9_c4 : Prop :=
  Lex.PropertyII.Models.dDead.Only Bool.false Bool.true 2 ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wDead fun x x_1 => 2).Justified Bool.false ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wDead fun x x_1 => 2)

def E04_9_c5 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wDead2 fun x x_1 => 2).Justified Bool.false

def E04_9 : Prop :=
  E04_9_c1 ∧ E04_9_c2 ∧ E04_9_c3 ∧ E04_9_c4 ∧ E04_9_c5

theorem E04_9_holds : E04_9 := by
  unfold E04_9
  exact ⟨(by unfold E04_9_c1; exact @Lex.PropertyII.perpetual_not_justified), (by unfold E04_9_c2; exact @Lex.PropertyII.terminate_at_lapse_gt), (by unfold E04_9_c3; exact @Lex.PropertyII.dead_cannot_bargain), (by unfold E04_9_c4; exact @Lex.PropertyII.Models.deadHand_consistent), (by unfold E04_9_c5; exact @Lex.PropertyII.Models.deadHand_needed)⟩

def E04_10_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (I M : Finset W.Being) (lo lz : C.Law) (g d mid : ℝ) (_inst : Nonempty C.State), Lex.PropertyII.Exclusion C I M lo lz g d mid → ∀ (w0 : ℝ), (∀ b ∈ I ∪ M, C.chance b = w0) → lo ∈ C.feasible → 0 < d → M.Nonempty → ↑I.card * g ≤ ↑M.card * d → ¬C.Justified lz

def E04_10_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (I M : Finset W.Being) (lo lz : C.Law) (g d mid : ℝ), Lex.PropertyII.Exclusion C I M lo lz g d mid → C.Regressive lz lo mid

def E04_10_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (I M : Finset W.Being) (lo lz : C.Law) (g d mid : ℝ), Lex.PropertyII.Exclusion C I M lo lz g d mid → ∀ (w0 : ℝ), (∀ b ∈ I ∪ M, C.chance b = w0) → ∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lz lo T = (∑ s ∈ C.states, C.prob s) * w0 * (↑I.card * g - ↑M.card * d)

def E04_10_c4 : Prop :=
  ∀ (W : Lex.World) (I : Finset W.Being) (g : ℝ), 0 < g → I.Nonempty → 0 < ↑I.card * g

def E04_10_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (V : Lex.Levels C) (l : C.Law), C.SubsidiaryCapable V.move V.can l → ∀ (t : C.Task) (G : Set W.Being), G ⊆ C.affected t → G ⊆ C.scope (C.assigned l t)

def E04_10_c6 : Prop :=
  ¬(Lex.Worlds.Space4.spaceC Bool Set.univ (Lex.PropertyII.Models.wZon 1 2) fun x x_1 => 2).Justified Bool.true ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ (Lex.PropertyII.Models.wZon 1 2) fun x x_1 => 2)

def E04_10_c7 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ (Lex.PropertyII.Models.wZon 3 1) fun x x_1 => 2).Justified Bool.true ∧ (Lex.Worlds.Space4.spaceC Bool Set.univ (Lex.PropertyII.Models.wZon 3 1) fun x x_1 => 2).Justified Bool.false

def E04_10 : Prop :=
  E04_10_c1 ∧ E04_10_c2 ∧ E04_10_c3 ∧ E04_10_c4 ∧ E04_10_c5 ∧ E04_10_c6 ∧ E04_10_c7

theorem E04_10_holds : E04_10 := by
  unfold E04_10
  exact ⟨(by unfold E04_10_c1; exact @Lex.PropertyII.Exclusion.not_justified), (by unfold E04_10_c2; exact @Lex.PropertyII.Exclusion.regressive), (by unfold E04_10_c3; exact @Lex.PropertyII.Exclusion.netGain), (by unfold E04_10_c4; exact @Lex.PropertyII.local_gain_pos), (by unfold E04_10_c5; exact @Lex.International.planetary_of_global_v2), (by unfold E04_10_c6; exact @Lex.PropertyII.Models.exclusion_consistent), (by unfold E04_10_c7; exact @Lex.PropertyII.Models.exclusion_band)⟩

def E04_11_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lc lm : C.Law) (κ : C.State → ℝ) (dw lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lm ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lc s b ≤ C.welfare lm s b) → (∀ (s : C.State), C.total G lc s = κ s - dw) → (∀ (s : C.State), C.total G lm s = κ s) → (∀ (s : C.State), C.lossOf G lc lm s ≤ M) → Max.max (lam - 1) 0 * M < dw → ¬C.Justified lc

def E04_11_c2 : Prop :=
  ∀ (S : ℝ → ℝ), StrictMono S → ∀ (pc ps : ℝ), pc < ps → S pc < S ps

def E04_11_c3 : Prop :=
  ∀ (S D : ℝ → ℝ), StrictMono S → StrictAnti D → ∀ (pc ps : ℝ), S ps = D ps → pc < ps → S pc < D pc

def E04_11_c4 : Prop :=
  ∀ (ι : Type) (inst : DecidableEq ι) (A : Finset ι) (v : ι → ℝ) (i j : ι), i ∈ A → v i < v j → ∑ b ∈ A, v b < ∑ b ∈ A.erase i, v b + v j

def E04_11_c5 : Prop :=
  ∀ (Θ : Type) [inst : Fintype Θ] (v : Θ → ℝ → ℝ) (Y : Set ℝ) (w : Θ → ℝ) (E : ℝ)
    (R : Lex.DoubleDistortion.Regime Θ) (bₑ : ℝ → ℝ),
    0 < ∑ θ, w θ →
      Lex.DoubleDistortion.SelfSelects v Y R →
        Lex.DoubleDistortion.Budget w E R →
          Lex.DoubleDistortion.burden w bₑ R.y < Lex.DoubleDistortion.burden w R.b R.y →
            Lex.DoubleDistortion.SelfSelects v Y (Lex.DoubleDistortion.ksReplace w R bₑ) ∧
              Lex.DoubleDistortion.Budget w E (Lex.DoubleDistortion.ksReplace w R bₑ) ∧
                (Lex.DoubleDistortion.ksReplace w R bₑ).y = R.y ∧
                  ∀ (θ : Θ),
                    Lex.DoubleDistortion.util v R θ (R.y θ) <
                      Lex.DoubleDistortion.util v (Lex.DoubleDistortion.ksReplace w R bₑ) θ
                        ((Lex.DoubleDistortion.ksReplace w R bₑ).y θ)

def E04_11_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Θ : Type) (inst : Fintype Θ) (G : Finset W.Being) (ty : W.Being → Θ) (v : Θ → ℝ → ℝ) (Y : Set ℝ) (w : Θ → ℝ) (E : ℝ) (Rules : Set (ℝ → ℝ)) (_inst : Nonempty C.State) (P : Lex.DoubleDistortion.TaxRule C G ty v Y w E Rules), G.Nonempty → ∀ (l : C.Law), Lex.DoubleDistortion.SelfSelects v Y (P.regime l) → Lex.DoubleDistortion.Budget w E (P.regime l) → ∀ (bₑ : ℝ → ℝ), bₑ ∈ Rules → Lex.DoubleDistortion.burden w bₑ (P.regime l).y < Lex.DoubleDistortion.burden w (P.regime l).b (P.regime l).y → ¬C.Justified l

def E04_11_c7 : Prop :=
  ¬(Lex.Worlds.Space4.spaceC (Fin 3) Set.univ Lex.PropertyII.Models.wRent fun x x_1 => 2).Justified 1 ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC (Fin 3) Set.univ Lex.PropertyII.Models.wRent fun x x_1 => 2)

def E04_11_c8 : Prop :=
  (Lex.Worlds.Space4.spaceC (Fin 3) {0, 1} Lex.PropertyII.Models.wRent fun x x_1 => 2).Justified 0 ∧
    (Lex.Worlds.Space4.spaceC (Fin 3) {0, 1} Lex.PropertyII.Models.wRent fun x x_1 => 2).Justified 1

def E04_11_c9 : Prop :=
  (1 : ℝ) ≤ (3 : ℝ) ∧
    (3 : ℝ) ≤ (9 : ℝ) ∧
      (∃ (s : (Lex.CounterCivil.M Lex.CounterCivil.rcBase).State),
          (Lex.CounterCivil.M Lex.CounterCivil.rcBase).welfare (Bool.true, (0 : Fin (3 : ℕ) → ℝ)) s
                (0 : (Lex.Worlds.pers (3 : ℕ) Lex.CounterCivil.kd Lex.CounterCivil.kd_ne).Being) +
              (Lex.CounterCivil.M Lex.CounterCivil.rcBase).welfare (Bool.true, (0 : Fin (3 : ℕ) → ℝ)) s
                (1 : (Lex.Worlds.pers (3 : ℕ) Lex.CounterCivil.kd Lex.CounterCivil.kd_ne).Being) <
            (Lex.CounterCivil.M Lex.CounterCivil.rcBase).welfare (Bool.false, (0 : Fin (3 : ℕ) → ℝ)) s
                (0 : (Lex.Worlds.pers (3 : ℕ) Lex.CounterCivil.kd Lex.CounterCivil.kd_ne).Being) +
              (Lex.CounterCivil.M Lex.CounterCivil.rcBase).welfare (Bool.false, (0 : Fin (3 : ℕ) → ℝ)) s
                (1 : (Lex.Worlds.pers (3 : ℕ) Lex.CounterCivil.kd Lex.CounterCivil.kd_ne).Being)) ∧
        ¬(Lex.CounterCivil.M Lex.CounterCivil.rcBase).Justified (Bool.true, (0 : Fin (3 : ℕ) → ℝ)) ∧
          Lex.BadMinority (Lex.CounterCivil.M Lex.CounterCivil.rcBase)

def E04_11 : Prop :=
  E04_11_c1 ∧ E04_11_c2 ∧ E04_11_c3 ∧ E04_11_c4 ∧ E04_11_c5 ∧ E04_11_c6 ∧ E04_11_c7 ∧ E04_11_c8 ∧ E04_11_c9

theorem E04_11_holds : E04_11 := by
  unfold E04_11
  exact ⟨(by unfold E04_11_c1; exact @Lex.Migrate.PropertyIIW.rentControl_not_justified_W), (by unfold E04_11_c2; exact @Lex.PropertyII.ceiling_supply_lt), (by unfold E04_11_c3; exact @Lex.PropertyII.ceiling_shortage), (by unfold E04_11_c4; exact @Lex.PropertyII.swap_gain), (by unfold E04_11_c5; exact @Lex.DoubleDistortion.kaplow_shavell), (by unfold E04_11_c6; exact @Lex.DoubleDistortion.not_justified_of_costlier_rule), (by unfold E04_11_c7; exact @Lex.PropertyII.Models.rentControl_consistent), (by unfold E04_11_c8; exact @Lex.PropertyII.Models.rentControl_needs_transfers), (by unfold E04_11_c9; exact @Lex.CounterCivil.rentCeiling_model)⟩

def E04_12_c1 : Prop :=
  ∀ (f q K : ℝ), Lex.PropertyII.evictGain f q K ≤ Lex.PropertyII.evictGain f q q

def E04_12_c2 : Prop :=
  ∀ (f q : ℝ), q < f → 0 < Lex.PropertyII.evictGain f q q

def E04_12_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lS : C.Law) (ll tn : W.Being), Lex.PropertyII.TenureGain C lA lS ll tn → lS ∈ C.feasible → ¬C.Justified lA

def E04_12_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wTen2 fun x x_1 => 2).Justified Bool.false

def E04_12 : Prop :=
  E04_12_c1 ∧ E04_12_c2 ∧ E04_12_c3 ∧ E04_12_c4

theorem E04_12_holds : E04_12 := by
  unfold E04_12
  exact ⟨(by unfold E04_12_c1; exact @Lex.PropertyII.compensated_eviction_best), (by unfold E04_12_c2; exact @Lex.PropertyII.ban_evicts_too_rarely), (by unfold E04_12_c3; exact @Lex.PropertyII.TenureGain.not_justified), (by unfold E04_12_c4; exact @Lex.PropertyII.Models.tenure_needed)⟩

def E04_13_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lS : C.Law) (ll tn : W.Being), Lex.PropertyII.TenureGain C lA lS ll tn → lS ∈ C.feasible → ¬C.Justified lA

def E04_13_c2 : Prop :=
  ∀ (k z : ℝ), 0 < k → Lex.PropertyII.keeps Bool.true z - k < 0

def E04_13_c3 : Prop :=
  ∀ (f q : ℝ), 0 < f → f < q → Lex.PropertyII.evictGain f q 0 < Lex.PropertyII.evictGain f q q

def E04_13_c4 : Prop :=
  ∀ (k z : ℝ), 0 ≤ Lex.PropertyII.keeps Bool.false z - k ↔ k ≤ z

def E04_13_c5 : Prop :=
  Lex.PropertyII.TenureGain (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wTen fun x x_1 => 2) Bool.false Bool.true 0 1 ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wTen fun x x_1 => 2).Justified Bool.false ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.PropertyII.Models.wTen fun x x_1 => 2)

def E04_13 : Prop :=
  E04_13_c1 ∧ E04_13_c2 ∧ E04_13_c3 ∧ E04_13_c4 ∧ E04_13_c5

theorem E04_13_holds : E04_13 := by
  unfold E04_13
  exact ⟨(by unfold E04_13_c1; exact @Lex.PropertyII.TenureGain.not_justified), (by unfold E04_13_c2; exact @Lex.PropertyII.atWill_heldUp), (by unfold E04_13_c3; exact @Lex.PropertyII.atWill_evicts_too_often), (by unfold E04_13_c4; exact @Lex.PropertyII.indexed_invests_iff), (by unfold E04_13_c5; exact @Lex.PropertyII.Models.tenure_consistent)⟩

open scoped Classical in

def E04_14_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) [Nonempty C.State] [inst : DecidableEq W.Being] (o bu : W.Being),
    Lex.Contract.CostlyTransfers C ({o, bu} : Finset W.Being) lam →
      1 ≤ lam →
        ∀ (lKeep lReturn : C.Law),
          lReturn ∈ C.feasible →
            ∀ (κ : C.State → ℝ) (k a L M : ℝ),
              (∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lKeep s c ≤ C.welfare lReturn s c) →
                (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lKeep s = κ s - Lex.PropertyII.borne a L) →
                  (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lReturn s = κ s - Lex.PropertyII.borne k L) →
                    (∀ (s : C.State), Lex.Contract.lossOf C ({o, bu} : Finset W.Being) lKeep lReturn s ≤ M) →
                      (lam - 1) * M < Lex.PropertyII.borne a L - Lex.PropertyII.borne k L →
                        ¬Lex.Contract.Justified C lKeep

open scoped Classical in

def E04_14_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] [inst : DecidableEq W.Being] (o bu : W.Being)
    (lD lC : C.Law) (κ : C.State → ℝ) (a b L lam M : ℝ),
    Lex.Contract.CostlyTransfers C ({o, bu} : Finset W.Being) lam →
      0 ≤ lam →
        lC ∈ C.feasible →
          (∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lD s c ≤ C.welfare lC s c) →
            (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lD s = κ s - Lex.PropertyII.borne b L) →
              (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lC s = κ s - Lex.PropertyII.borne a L) →
                (∀ (s : C.State), Lex.Contract.lossOf C ({o, bu} : Finset W.Being) lD lC s ≤ M) →
                  Max.max (lam - 1) 0 * M < Lex.PropertyII.borne b L - Lex.PropertyII.borne a L →
                    ¬Lex.Contract.Justified C lD

def E04_14 : Prop :=
  E04_14_c1 ∧ E04_14_c2

theorem E04_14_holds : E04_14 := by
  unfold E04_14
  exact ⟨(by unfold E04_14_c1; exact @Lex.Migrate.CulturalPropertyW.stolenWork_owner_wins_reach), (by unfold E04_14_c2; exact @Lex.Migrate.PropertyIIW.dearerAvoider_not_justified_W)⟩

open scoped Classical in

def E04_15_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) [Nonempty C.State] [inst : DecidableEq W.Being] (o bu : W.Being),
    Lex.Contract.CostlyTransfers C ({o, bu} : Finset W.Being) lam →
      1 ≤ lam →
        ∀ (lKeep lReturn : C.Law),
          lReturn ∈ C.feasible →
            ∀ (κ : C.State → ℝ) (k a L M : ℝ),
              (∀ (s : C.State), ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lKeep s c ≤ C.welfare lReturn s c) →
                (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lKeep s = κ s - Lex.PropertyII.borne a L) →
                  (∀ (s : C.State), Lex.Contract.total C ({o, bu} : Finset W.Being) lReturn s = κ s - Lex.PropertyII.borne k L) →
                    (∀ (s : C.State), Lex.Contract.lossOf C ({o, bu} : Finset W.Being) lKeep lReturn s ≤ M) →
                      (lam - 1) * M < Lex.PropertyII.borne a L - Lex.PropertyII.borne k L →
                        ¬Lex.Contract.Justified C lKeep

def E04_15 : Prop :=
  E04_15_c1

theorem E04_15_holds : E04_15 := by
  unfold E04_15
  exact (by unfold E04_15_c1; exact @Lex.Migrate.CulturalPropertyW.stolenWork_owner_wins_reach)

def E04_16_c1 : Prop :=
  ∀ (q r : ℝ), 0 < r → Lex.CulturalProperty.diligencePay q 0 r < 0

def E04_16 : Prop :=
  E04_16_c1

theorem E04_16_holds : E04_16 := by
  unfold E04_16
  exact (by unfold E04_16_c1; exact @Lex.CulturalProperty.theftPeriod_no_diligence)

def E04_17_c1 : Prop :=
  ∀ (a : ℝ → ℝ), StrictAnti a → ∀ (c g0 : ℝ), 0 < c → ∀ (T : ℝ), c * a (T + 1) + g0 < c * a T + g0

def E04_17_c2 : Prop :=
  ∀ (a : ℝ → ℝ), StrictAnti a → ∀ (c g0 : ℝ), 0 < c → ∀ (T : ℝ), c * a (T + 1) + g0 < c * a T + g0

def E04_17_c3 : Prop :=
  ∀ (q r : ℝ), 0 < r → Lex.CulturalProperty.diligencePay q 0 r < 0

def E04_17_c4 : Prop :=
  ∀ (q0 q1 L r : ℝ), 0 ≤ q0 → 0 ≤ L → 0 ≤ Lex.CulturalProperty.diligencePay (q1 - q0) L r → 0 ≤ Lex.CulturalProperty.diligencePay q1 L r

def E04_17 : Prop :=
  E04_17_c1 ∧ E04_17_c2 ∧ E04_17_c3 ∧ E04_17_c4

theorem E04_17_holds : E04_17 := by
  unfold E04_17
  exact ⟨(by unfold E04_17_c1; exact @Lex.CulturalProperty.registeredStolen_no_best), (by unfold E04_17_c2; exact @Lex.PropertyII.registered_no_best), (by unfold E04_17_c3; exact @Lex.CulturalProperty.theftPeriod_no_diligence), (by unfold E04_17_c4; exact @Lex.CulturalProperty.diligenceRule_wider)⟩

def E04_18_c1 : Prop :=
  ∀ (q0 q1 L r : ℝ), 0 ≤ q0 → 0 ≤ L → 0 ≤ Lex.CulturalProperty.diligencePay (q1 - q0) L r → 0 ≤ Lex.CulturalProperty.diligencePay q1 L r

def E04_18_c2 : Prop :=
  ∀ (q0 q1 L r : ℝ), (q1 - q0) * L < r → r ≤ q1 * L → Lex.CulturalProperty.diligencePay (q1 - q0) L r < 0 ∧ 0 ≤ Lex.CulturalProperty.diligencePay q1 L r

def E04_18 : Prop :=
  E04_18_c1 ∧ E04_18_c2

theorem E04_18_holds : E04_18 := by
  unfold E04_18
  exact ⟨(by unfold E04_18_c1; exact @Lex.CulturalProperty.diligenceRule_wider), (by unfold E04_18_c2; exact @Lex.CulturalProperty.diligenceRule_gap)⟩

def E04_19_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lB lE : C.Law), lE ∈ C.feasible → ∀ (o : W.Being), (∀ (s : C.State), C.welfare lB s o < C.welfare lE s o) → (∀ (s : C.State) (b : W.Being), b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) → ¬C.Justified lB

def E04_19_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being), C.CostlyTransfers G lam → 1 ≤ lam → ∀ (lB lO : C.Law), lO ∈ C.feasible → ∀ (κ : C.State → ℝ) (vf vd g M : ℝ), (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lO s b) → (∀ (s : C.State), C.total G lB s = κ s + (vd + g)) → (∀ (s : C.State), C.total G lO s = κ s + Lex.CulturalProperty.optionSurplus vf vd g) → (∀ (s : C.State), C.lossOf G lB lO s ≤ M) → (lam - 1) * M < Lex.CulturalProperty.optionSurplus vf vd g - (vd + g) → ¬C.Justified lB

def E04_19_c3 : Prop :=
  ∀ (vf vd g : ℝ), vd + g < vf → vd + g < Lex.CulturalProperty.optionSurplus vf vd g

def E04_19_c4 : Prop :=
  ∀ (vf vd g : ℝ), vf ≤ Lex.CulturalProperty.optionSurplus vf vd g

def E04_19_c5 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wRet fun x x_1 => 2).Superior Bool.true Bool.false ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wRet fun x x_1 => 2).Justified Bool.false ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wRet fun x x_1 => 2)

def E04_19 : Prop :=
  E04_19_c1 ∧ E04_19_c2 ∧ E04_19_c3 ∧ E04_19_c4 ∧ E04_19_c5

theorem E04_19_holds : E04_19 := by
  unfold E04_19
  exact ⟨(by unfold E04_19_c1; exact @Lex.CulturalProperty.banNoAccess_not_justified), (by unfold E04_19_c2; exact @Lex.Migrate.CulturalPropertyW.costlyBan_not_justified_reach), (by unfold E04_19_c3; exact @Lex.CulturalProperty.option_gt_ban), (by unfold E04_19_c4; exact @Lex.CulturalProperty.option_ge_export), (by unfold E04_19_c5; exact @Lex.CulturalProperty.Models.compensated_superior)⟩

def E04_20_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lB lE : C.Law), lE ∈ C.feasible → ∀ (o : W.Being), (∀ (s : C.State), C.welfare lB s o < C.welfare lE s o) → (∀ (s : C.State) (b : W.Being), b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) → ¬C.Justified lB

def E04_20_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being), C.CostlyTransfers G lam → 1 ≤ lam → ∀ (lB lO : C.Law), lO ∈ C.feasible → ∀ (κ : C.State → ℝ) (vf vd g M : ℝ), (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lO s b) → (∀ (s : C.State), C.total G lB s = κ s + (vd + g)) → (∀ (s : C.State), C.total G lO s = κ s + Lex.CulturalProperty.optionSurplus vf vd g) → (∀ (s : C.State), C.lossOf G lB lO s ≤ M) → (lam - 1) * M < Lex.CulturalProperty.optionSurplus vf vd g - (vd + g) → ¬C.Justified lB

def E04_20 : Prop :=
  E04_20_c1 ∧ E04_20_c2

theorem E04_20_holds : E04_20 := by
  unfold E04_20
  exact ⟨(by unfold E04_20_c1; exact @Lex.CulturalProperty.banNoAccess_not_justified), (by unfold E04_20_c2; exact @Lex.Migrate.CulturalPropertyW.costlyBan_not_justified_reach)⟩

def E04_21_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lE : C.Law) (bu se : W.Being) (v p : ℝ) (cost : C.State → ℝ), bu ≠ se → (Lex.Contracts.Plays C bu se v p cost lS 0 Bool.true fun x => Bool.true) → Lex.Contracts.ExpectationPlays C bu se v p cost lE → (∀ (s : C.State) (b : W.Being), b ≠ bu → b ≠ se → C.welfare lS s b ≤ C.welfare lE s b) → (∃ s, v < cost s) → C.ParetoBetter lE lS

def E04_21_c2 : Prop :=
  ∀ (p c v : ℝ), Lex.Contracts.sellerPay p c v 0 Bool.true < Lex.Contracts.sellerPay p c v 0 Bool.false ↔ v < c

def E04_21_c3 : Prop :=
  ∀ (p c D : ℝ), Lex.Contracts.sellerPay p c D 0 Bool.false ≤ Lex.Contracts.sellerPay p c D 0 Bool.true ↔ c ≤ D

def E04_21_c4 : Prop :=
  ∀ (v c : ℝ), v < c → v - c < Lex.Contracts.joint v c v

def E04_21_c5 : Prop :=
  ∀ (v D : ℝ), (∀ (c : ℝ), Lex.Contracts.joint v c D = Lex.Contracts.joint v c v) ↔ D = v

def E04_21 : Prop :=
  E04_21_c1 ∧ E04_21_c2 ∧ E04_21_c3 ∧ E04_21_c4 ∧ E04_21_c5

theorem E04_21_holds : E04_21 := by
  unfold E04_21
  exact ⟨(by unfold E04_21_c1; exact @Lex.Contracts.expectation_paretoBetter_specific), (by unfold E04_21_c2; exact @Lex.Contracts.efficient_breach), (by unfold E04_21_c3; exact @Lex.Contracts.performs_iff), (by unfold E04_21_c4; exact @Lex.Contracts.specific_fails), (by unfold E04_21_c5; exact @Lex.Contracts.expectation_unique)⟩

def E04_22_c1 : Prop :=
  ∀ (ρ d q K : ℝ), Lex.ContractsII.mailboxCost ρ d q K < Lex.ContractsII.receiptCost ρ d ↔ q * K < 2 * ρ * d

def E04_22_c2 : Prop :=
  ∀ (ρ q K : ℝ), 0 < ρ → ∃ d₀, ∀ (d : ℝ), d₀ < d → Lex.ContractsII.mailboxCost ρ d q K < Lex.ContractsII.receiptCost ρ d

def E04_22_c3 : Prop :=
  ∀ (ρ d q K : ℝ), Lex.ContractsII.receiptCost ρ d - Lex.ContractsII.mailboxCost ρ d q K = 2 * ρ * d - q * K

def E04_22_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (inst : DecidableEq W.Being) (x y : W.Being) (κ c c' : C.State → ℝ), C.JointCost x y l l' κ c c' → x ≠ y → C.BoundedTransfers {x, y} → l' ∈ C.feasible → (∀ (s : C.State), c' s ≤ c s) → (∃ s, c' s < c s) → ¬C.Justified l

def E04_22_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (inst : DecidableEq W.Being) (x y : W.Being) (_inst : Nonempty C.State) (κ c c' : C.State → ℝ), C.JointCost x y l l' κ c c' → x ≠ y → C.BoundedTransfers {x, y} → l' ∈ C.feasible → ∀ (k f : ℝ), (∀ (s : C.State), κ s = k) → (∀ (s : C.State), c' s = f) → C.mass * f < ∑ s ∈ C.states, C.prob s * c s → (∀ (s : C.State) (b : W.Being), Membership.mem (γ := Finset W.Being) {x, y} b → C.WithinReach s b (C.sureShare {x, y} l (k - f) b)) → ¬C.Justified l

def E04_22_c6 : Prop :=
  ∀ (k k' q L η η' : ℝ), k ≤ k' → η ≤ η' → 0 ≤ q * L → Lex.Torts.bearerCost k q L η ≤ Lex.Torts.bearerCost k' q L η'

def E04_22_c7 : Prop :=
  Lex.ContractsII.mailboxCost 1 1 (1 / 3) 3 < Lex.ContractsII.receiptCost 1 1 ∧ 1 * 1 + 1 / 2 < Lex.ContractsII.mailboxCost 1 1 (1 / 3) 3 ∧ ((Lex.CounterCivil.M Lex.CounterCivil.mbBase).JointCost 0 1 (Bool.false, 0) (Bool.true, 0) (fun x => 10) Lex.CounterCivil.mbCost fun x => 3 / 2) ∧ ¬(Lex.CounterCivil.M Lex.CounterCivil.mbBase).Justified (Bool.false, 0) ∧ Lex.BadMinority (Lex.CounterCivil.M Lex.CounterCivil.mbBase)

def E04_22 : Prop :=
  E04_22_c1 ∧ E04_22_c2 ∧ E04_22_c3 ∧ E04_22_c4 ∧ E04_22_c5 ∧ E04_22_c6 ∧ E04_22_c7

theorem E04_22_holds : E04_22 := by
  unfold E04_22
  exact ⟨(by unfold E04_22_c1; exact @Lex.ContractsII.mailbox_lt_iff), (by unfold E04_22_c2; exact @Lex.ContractsII.mailbox_far), (by unfold E04_22_c3; exact @Lex.ContractsII.receipt_sub_mailbox), (by unfold E04_22_c4; exact @Lex.Contract.JointCost.not_justified_bt), (by unfold E04_22_c5; exact @Lex.Contract.JointCost.not_justified_of_mean_bt), (by unfold E04_22_c6; exact @Lex.Torts.bearerCost_le), (by unfold E04_22_c7; exact @Lex.CounterCivil.mailbox_model)⟩

def E04_23_c1 : Prop :=
  ∀ (θ Lh Ll eh el : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ (p : ℝ → ℝ), (∀ (a : ℝ), eh ≤ a + p a * Lh) → (∀ (a : ℝ), el ≤ a + p a * Ll) → ∀ (a : ℝ), θ * eh + (1 - θ) * el ≤ a + p a * (θ * Lh + (1 - θ) * Ll)

def E04_23_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (tell hide : C.Action) (p cd : ℝ), C.Choice l s b tell hide p (-cd) → W.actor b → C.selfish s b → 0 < cd → C.act l s b ≠ tell

def E04_23_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (tell hide : C.Action) (p cd G : ℝ), C.Choice l s b tell hide p (G - cd) → W.actor b → C.selfish s b → cd < G → C.act l s b ≠ hide

def E04_23_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (inst : DecidableEq W.Being) (x y : W.Being) (κ c c' : C.State → ℝ), C.JointCost x y l l' κ c c' → x ≠ y → C.BoundedTransfers {x, y} → l' ∈ C.feasible → (∀ (s : C.State), c' s ≤ c s) → (∃ s, c' s < c s) → ¬C.Justified l

def E04_23_c5 : Prop :=
  ((Lex.Worlds.Kinds.mkP Lex.ContractsII.Models.hBase).JointCost 0 1 (Bool.false, 0) (Bool.true, 0) (fun x => 10) (fun x => 3) fun x => 2) ∧ ¬(Lex.Worlds.Kinds.mkP Lex.ContractsII.Models.hBase).Justified (Bool.false, 0) ∧ Lex.BadMinority (Lex.Worlds.Kinds.mkP Lex.ContractsII.Models.hBase)

def E04_23_c6 : Prop :=
  (Lex.ContractsII.Models.cHN.JointCost 0 1 Bool.false Bool.true (fun x => 10) (fun x => 3) fun x => 2) ∧ Lex.ContractsII.Models.cHN.Justified Bool.false ∧ Lex.ContractsII.Models.cHN.Justified Bool.true ∧ Lex.BadMinority Lex.ContractsII.Models.cHN

def E04_23 : Prop :=
  E04_23_c1 ∧ E04_23_c2 ∧ E04_23_c3 ∧ E04_23_c4 ∧ E04_23_c5 ∧ E04_23_c6

theorem E04_23_holds : E04_23 := by
  unfold E04_23
  exact ⟨(by unfold E04_23_c1; exact @Lex.ContractsII.pooling_loss), (by unfold E04_23_c2; exact @Lex.ContractsII.unlimited_hides), (by unfold E04_23_c3; exact @Lex.ContractsII.hadley_tells), (by unfold E04_23_c4; exact @Lex.Contract.JointCost.not_justified_bt), (by unfold E04_23_c5; exact @Lex.ContractsII.Models.hadley_model), (by unfold E04_23_c6; exact @Lex.ContractsII.Models.hadley_no_transfers)⟩

def E04_24_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lY lX : C.Law) (τ lam R : ℝ) (y : W.Being), C.WastefulTransfers G lam → 1 ≤ lam → lX ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lY s b ≤ C.welfare lX s b) → (∀ (s : C.State), C.total G lX s = τ) → ∀ (c : W.Being → ℝ), (∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ C.mass * c b) → (∀ (s : C.State), ∀ b ∈ G, C.WithinReach s b (c b)) → (∀ (s : C.State), C.received G (fun s b => c b - C.welfare lX s b) s ≤ R) → (lam - 1) * R ≤ τ - ∑ b ∈ G, c b → y ∈ G → ∀ (s₁ s₂ : C.State), C.welfare lY s₁ y ≠ C.welfare lY s₂ y → ¬C.Justified lY

def E04_24_c2 : Prop :=
  ∀ (k k' q L η η' : ℝ), Lex.Torts.bearerCost k q L η < k' → Lex.Torts.bearerCost k q L η < q * L * (1 + η') → Lex.Torts.bearerCost k q L η < Lex.Torts.bearerCost k' q L η'

def E04_24_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (τ : ℝ), C.BoundedTransfers G → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l' s = τ) → ∑ s ∈ C.states, C.prob s * C.total G l s ≤ C.mass * τ → ∀ (b₀ : W.Being), b₀ ∈ G → ∀ (s₁ s₂ : C.State), C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀ → (∀ (s : C.State), ∀ b ∈ G, C.WithinReach s b (C.sureShare G l τ b)) → ¬C.Justified l

def E04_24_c4 : Prop :=
  ∀ (k k' q L η η' : ℝ), k ≤ k' → η ≤ η' → 0 ≤ q * L → Lex.Torts.bearerCost k q L η ≤ Lex.Torts.bearerCost k' q L η'

def E04_24_c5 : Prop :=
  ¬(Lex.Worlds.Kinds.mkP Lex.ContractsII.Models.rBase).Justified (Bool.false, 0) ∧ Lex.BadMinority (Lex.Worlds.Kinds.mkP Lex.ContractsII.Models.rBase)

def E04_24_c6 : Prop :=
  ((Lex.CounterCivil.M Lex.CounterCivil.rbBase).JointCost 0 1 (Bool.false, 0) (Bool.true, 0) (fun x => 10) (fun x => 3) fun x => 1) ∧ ¬(Lex.CounterCivil.M Lex.CounterCivil.rbBase).Justified (Bool.false, 0) ∧ Lex.BadMinority (Lex.CounterCivil.M Lex.CounterCivil.rbBase)

def E04_24 : Prop :=
  E04_24_c1 ∧ E04_24_c2 ∧ E04_24_c3 ∧ E04_24_c4 ∧ E04_24_c5 ∧ E04_24_c6

theorem E04_24_holds : E04_24 := by
  unfold E04_24
  exact ⟨(by unfold E04_24_c1; exact @Lex.Migrate.ContractsIIW.superiorRiskBearer_W), (by unfold E04_24_c2; exact @Lex.Torts.bearerCost_lt), (by unfold E04_24_c3; exact @Lex.Contract.BoundedTransfers.not_justified_of_insurable), (by unfold E04_24_c4; exact @Lex.Torts.bearerCost_le), (by unfold E04_24_c5; exact @Lex.ContractsII.Models.risk_model), (by unfold E04_24_c6; exact @Lex.CounterCivil.riskBearer_model)⟩

def E04_25_c1 : Prop :=
  ∀ (β G k A : ℝ), 0 ≤ β → 0 ≤ G → 0 ≤ A → Lex.ContractsII.relSurplus A (1 - β) G k ≤ Lex.ContractsII.relSurplus A 1 G k ∧ Lex.ContractsII.relSurplus 0 1 G k ≤ Lex.ContractsII.relSurplus A 1 G k

def E04_25_c2 : Prop :=
  ∀ (β G k A : ℝ), (1 - β) * G < k → k < G → 0 < A → Lex.ContractsII.relSurplus A (1 - β) G k < Lex.ContractsII.relSurplus A 1 G k ∧ Lex.ContractsII.relSurplus 0 1 G k < Lex.ContractsII.relSurplus A 1 G k

def E04_25_c3 : Prop :=
  ∀ (β G k A : ℝ), (1 - β) * G < k → k < G → Lex.ContractsII.relSurplus A (1 - β) G k < Lex.ContractsII.relSurplus A 1 G k

def E04_25_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (lE lV : C.Law), Lex.Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y → W.actor x → (∀ (s : C.State), C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) → lV ∈ C.feasible → ¬C.Justified lE

def E04_25 : Prop :=
  E04_25_c1 ∧ E04_25_c2 ∧ E04_25_c3 ∧ E04_25_c4

theorem E04_25_holds : E04_25 := by
  unfold E04_25
  exact ⟨(by unfold E04_25_c1; exact @Lex.ContractsII.duress_test_best), (by unfold E04_25_c2; exact @Lex.ContractsII.duress_test_strict), (by unfold E04_25_c3; exact @Lex.ContractsII.holdup_underinvests), (by unfold E04_25_c4; exact @Lex.Contracts.ConsentDefect.not_justified)⟩

def E04_26_c1 : Prop :=
  ∀ (k k' q L η η' : ℝ), k ≤ k' → η ≤ η' → 0 ≤ q * L → Lex.Torts.bearerCost k q L η ≤ Lex.Torts.bearerCost k' q L η'

def E04_26_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop), Lex.ContractsII.LossyTransfer C x y lE lV when → x ≠ y → C.chance x = C.chance y → C.Superior lV lE

def E04_26_c3 : Prop :=
  ∀ (V k : ℝ), 0 < k → k < V → Lex.ContractsII.infoNet 0 V k < Lex.ContractsII.infoNet V V k

def E04_26_c4 : Prop :=
  ∀ (R V : ℝ), 0 ≤ R → 0 ≤ V → ((∀ (k : ℝ), 0 ≤ k → Lex.ContractsII.infoNet R V k = Lex.ContractsII.infoNet V V k) ↔ R = V)

def E04_26 : Prop :=
  E04_26_c1 ∧ E04_26_c2 ∧ E04_26_c3 ∧ E04_26_c4

theorem E04_26_holds : E04_26 := by
  unfold E04_26
  exact ⟨(by unfold E04_26_c1; exact @Lex.Torts.bearerCost_le), (by unfold E04_26_c2; exact @Lex.ContractsII.LossyTransfer.superior), (by unfold E04_26_c3; exact @Lex.ContractsII.kronman), (by unfold E04_26_c4; exact @Lex.ContractsII.infoNet_efficient_iff)⟩

def E04_27_c1 : Prop :=
  ∀ (V T : ℝ), 0 ≤ V → 0 < T → ∃ k, 0 ≤ k ∧ Lex.ContractsII.infoNet (V + T) V k < Lex.ContractsII.infoNet V V k

def E04_27_c2 : Prop :=
  ∀ (R V : ℝ), 0 ≤ R → 0 ≤ V → ((∀ (k : ℝ), 0 ≤ k → Lex.ContractsII.infoNet R V k = Lex.ContractsII.infoNet V V k) ↔ R = V)

def E04_27 : Prop :=
  E04_27_c1 ∧ E04_27_c2

theorem E04_27_holds : E04_27 := by
  unfold E04_27
  exact ⟨(by unfold E04_27_c1; exact @Lex.ContractsII.seller_noDuty_inefficient), (by unfold E04_27_c2; exact @Lex.ContractsII.infoNet_efficient_iff)⟩

def E04_28_c1 : Prop :=
  ∀ (S : Lex.RankFree.Sale), (∀ (φ : ℝ → ℝ), Lex.Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G)) ↔ Min.min S.uS S.uP ≤ Min.min (S.uS + S.e) (S.uP + S.G) ∧ S.c ≤ S.g

def E04_28_c2 : Prop :=
  ∀ (S : Lex.RankFree.Sale), 0 ≤ S.e → 0 ≤ S.G → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G)

def E04_28_c3 : Prop :=
  ∀ (S : Lex.RankFree.Sale), S.e + S.G = S.g - S.c

def E04_28_c4 : Prop :=
  ∀ (S : Lex.RankFree.Sale), S.c < S.g → S.uS + S.e < Min.min S.uS S.uP → Min.min (S.uS + S.e) (Min.min S.uS S.uP) + Min.min (S.uP + S.G) (Min.min S.uS S.uP) < Min.min S.uS (Min.min S.uS S.uP) + Min.min S.uP (Min.min S.uS S.uP) ∧ S.uS + S.uP < S.uS + S.e + (S.uP + S.G)

def E04_28_c5 : Prop :=
  ∀ (S : Lex.RankFree.Sale), S.G = 0 → S.e < 0 → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → φ (S.uS + S.e) + φ (S.uP + S.G) ≤ φ S.uS + φ S.uP

def E04_28_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop), (∀ (b : W.Being), cap b) → ∀ (b₀ : W.Being) (R : Lex.CompelledDonation.Regime) (wB wS : C.State → W.Being → ℝ) (m : ℝ), (∀ (b : W.Being), Lex.HybridRisk.ex C wB b = m) → (∀ (b : W.Being), Lex.HybridRisk.ex C wS b = m + R.net) → (Lex.HybridRisk.SuperiorH C cap wS wB ↔ R.v * R.g + R.h + R.d + R.a < R.q * (R.g - (1 + R.b) * R.c))

def E04_28_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (cap : W.Being → Prop), (∀ (b : W.Being), cap b) → ∀ (b₀ : W.Being) (R : Lex.CompelledDonation.Regime) (wB wS : C.State → W.Being → ℝ) (m : ℝ), (∀ (b : W.Being), Lex.HybridRisk.ex C wB b = m) → (∀ (b : W.Being), Lex.HybridRisk.ex C wS b = m + R.net) → (Lex.HybridRisk.PrefersH C cap wB wS ↔ R.q * R.g - (R.v * R.g + R.h + R.d + R.a) ≤ R.q * (1 + R.b) * R.c)

def E04_28_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law), (∀ (b : W.Being) (x : W.Liberty), C.free l b x) → C.WeighedFreedomStrict I.competent I.lift l ∧ l ∈ C.PaternalismRules I.toLiberties bySurrender irreversible

def E04_28_c9 : Prop :=
  Lex.ContractsII.Models.cO.Superior Bool.false Bool.true

def E04_28_c10 : Prop :=
  ¬Lex.Lineages.ProtectsNoOne Lex.ContractsII.Models.cO Lex.ContractsII.Models.noSoft Bool.false Bool.true 0 ∧ Bool.false ∈ Lex.ContractsII.Models.cO.PaternalismRules (Lex.ContractsII.Models.oLib Lex.ContractsII.Models.noSoft) Lex.ContractsII.Models.noSur Lex.ContractsII.Models.noSur

def E04_28_c11 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E04_28_c12 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) (b : W.Being) (z : W.Liberty),
    ¬C.free l b z →
      I.lift l b z ∈ C.feasible →
        Lex.Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b →
          (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty →
            l ∉ C.Order I t bySurrender irreversible

def E04_28_c13 : Prop :=
  Lex.Lineages.ProtectsNoOne Lex.ContractsII.Models.cO (fun x x_1 => True) Bool.false Bool.true 0 ∧ Lex.ContractsII.Models.cO.Justified Bool.false ∧ ¬Lex.ContractsII.Models.cO.Justified Bool.true ∧ Bool.false ∉ Lex.ContractsII.Models.cO.PaternalismRules (Lex.ContractsII.Models.oLib fun x x_1 => True) Lex.ContractsII.Models.noSur Lex.ContractsII.Models.noSur ∧ Lex.Contract.JustifiedWithin (Lex.ContractsII.Models.cO.PaternalismRules (Lex.ContractsII.Models.oLib fun x x_1 => True) Lex.ContractsII.Models.noSur Lex.ContractsII.Models.noSur) Bool.true ∧ Lex.BadMinority Lex.ContractsII.Models.cO

def E04_28 : Prop :=
  E04_28_c1 ∧ E04_28_c2 ∧ E04_28_c3 ∧ E04_28_c4 ∧ E04_28_c5 ∧ E04_28_c6 ∧ E04_28_c7 ∧ E04_28_c8 ∧ E04_28_c9 ∧ E04_28_c10 ∧ E04_28_c11 ∧ E04_28_c12 ∧ E04_28_c13

theorem E04_28_holds : E04_28 := by
  unfold E04_28
  exact ⟨(by unfold E04_28_c1; exact @Lex.RankFree.Sale.sale_iff), (by unfold E04_28_c2; exact @Lex.RankFree.Sale.sale_pareto), (by unfold E04_28_c3; exact @Lex.RankFree.Sale.price_cancels), (by unfold E04_28_c4; exact @Lex.RankFree.Sale.sale_split), (by unfold E04_28_c5; exact @Lex.RankFree.Sale.modelO_bare), (by unfold E04_28_c6; exact @Lex.RankFree.sale_superior_iff), (by unfold E04_28_c7; exact @Lex.RankFree.ban_kept_iff_loss), (by unfold E04_28_c8; exact @Lex.PersonalRights.soft_measure_passes), (by unfold E04_28_c9; exact @Lex.ContractsII.Models.organs_veil), (by unfold E04_28_c10; exact @Lex.ContractsII.Models.organs_soft_needed), (by unfold E04_28_c11; exact @Lex.Lineages.ban_fails), (by unfold E04_28_c12; exact @Lex.Lineages.ban_not_in_order), (by unfold E04_28_c13; exact @Lex.ContractsII.Models.organs_rules_override_veil)⟩

def E04_29_c1 : Prop :=
  ∀ (u0 α R e h f : ℝ), u0 ≤ Max.max u0 (u0 + α * R - e * h - f) ∧ (f < α * R - e * h → u0 < Max.max u0 (u0 + α * R - e * h - f))

def E04_29_c2 : Prop :=
  ∀ (w0 r g : ℝ), 0 < r → r ≤ g → w0 - r < w0 ∧ w0 - r + r = w0 ∧ w0 - r + r ≤ w0 - r + g

def E04_29_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E04_29 : Prop :=
  E04_29_c1 ∧ E04_29_c2 ∧ E04_29_c3

theorem E04_29_holds : E04_29 := by
  unfold E04_29
  exact ⟨(by unfold E04_29_c1; exact @Lex.ContractsII.form_option), (by unfold E04_29_c2; exact @Lex.ContractsII.reliance_minimal), (by unfold E04_29_c3; exact @Lex.Lineages.ban_fails)⟩

def E04_30_c1 : Prop :=
  ∀ (kT q L η : ℝ), 0 ≤ kT → 0 ≤ q * L * (1 + η) → Lex.Torts.bearerCost 0 q L η = 0 ∧ Lex.Torts.bearerCost 0 q L η ≤ Lex.Torts.bearerCost kT q L η

def E04_30_c2 : Prop :=
  ∀ (m E : ℝ), Lex.Obligations.tpExpect m E E = E

def E04_30_c3 : Prop :=
  ∀ (m E D : ℝ), 0 < m → D < E → Lex.Obligations.tpExpect m E D < E

def E04_30_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (inst : DecidableEq W.Being) (_inst : Nonempty C.State) (x y : W.Being) (lE lB : C.Law) (κ : C.State → ℝ) (cE cB lam M : ℝ), (C.JointCost x y lE lB κ (fun x => cE) fun x => cB) → x ≠ y → C.CostlyTransfers {x, y} lam → 0 ≤ lam → lB ∈ C.feasible → (∀ (s : C.State), C.lossOf {x, y} lE lB s ≤ M) → Max.max (lam - 1) 0 * M < cE - cB → ¬C.Justified lE

def E04_30 : Prop :=
  E04_30_c1 ∧ E04_30_c2 ∧ E04_30_c3 ∧ E04_30_c4

theorem E04_30_holds : E04_30 := by
  unfold E04_30
  exact ⟨(by unfold E04_30_c1; exact @Lex.Obligations.agent_avoids_free), (by unfold E04_30_c2; exact @Lex.Obligations.expectation_whole), (by unfold E04_30_c3; exact @Lex.Obligations.reliance_short), (by unfold E04_30_c4; exact @Lex.Migrate.ObligationsW.cheaper_bearer_not_justified_W)⟩

def E04_31_c1 : Prop :=
  ∀ (g q D : ℝ), 0 < D → ((∀ (d : ℝ), 0 ≤ d → d ≤ D → Lex.Corporations.divert g q 0 d ≤ Lex.Corporations.divert g q 0 0) ↔ g ≤ q)

def E04_31_c2 : Prop :=
  ∀ (g q f : ℝ), 0 < q → (g ≤ q * (1 + f) ↔ g / q - 1 ≤ f)

def E04_31_c3 : Prop :=
  ∀ (g q f D : ℝ), 0 < D → ((∀ (d : ℝ), 0 ≤ d → d ≤ D → Lex.Corporations.divert g q f d ≤ Lex.Corporations.divert g q f 0) ↔ g ≤ q * (1 + f))

def E04_31_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ) (u0 V lam D κ sN sG : ℝ), Lex.Corporations.Agency C O M lN lG base u0 V lam D κ sN sG → κ < lam * D → O.Nonempty → Nonempty C.State → C.Superior lG lN

def E04_31 : Prop :=
  E04_31_c1 ∧ E04_31_c2 ∧ E04_31_c3 ∧ E04_31_c4

theorem E04_31_holds : E04_31 := by
  unfold E04_31
  exact ⟨(by unfold E04_31_c1; exact @Lex.Obligations.disgorgement_only_iff), (by unfold E04_31_c2; exact @Lex.Obligations.least_fine_iff), (by unfold E04_31_c3; exact @Lex.Obligations.fiduciary_deterred_iff), (by unfold E04_31_c4; exact @Lex.Corporations.Agency.superior)⟩

def E04_32_c1 : Prop :=
  ∀ (X : Type) (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π q m : X → ℝ) (h : ℝ), StrictMono c → (∃ y, Lex.Torts.socialCost c π h y < Lex.Torts.socialCost c π h ⊥) → (∀ (x : X), q x ≤ 1 / 2) → ∀ (lN lS : C.Law) (i : W.Being), W.actor i → ∀ (care : C.Action → X), Function.Surjective care → ∀ (r : C.State → ℝ), (∀ (s : C.State) (a : C.Action), C.payoffIf lN s i a = r s - Lex.TortsII.prepCost c q m h (care a)) → (Lex.Torts.Reciprocal C G lN base fun s => Lex.Torts.socialCost c π h (care (C.act lN s i))) → ∀ (xs : X), Lex.Torts.EfficientCare c π h xs → Lex.Torts.Insured C G lS base (Lex.Torts.socialCost c π h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b = C.welfare lN s b) → G.Nonempty → lS ∈ C.feasible → C.Superior lS lN ∧ ¬C.Justified lN

def E04_32_c2 : Prop :=
  ∀ (X : Type) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π q m : X → ℝ) (h : ℝ), StrictMono c → (∃ y, Lex.Torts.socialCost c π h y < Lex.Torts.socialCost c π h ⊥) → (∀ (x : X), q x ≤ 1 / 2) → ∀ (x : X), Lex.Minimizes (Lex.TortsII.prepCost c q m h) x → x = ⊥ ∧ ¬Lex.Torts.EfficientCare c π h x

def E04_32_c3 : Prop :=
  ∀ (u : ℝ → ℝ) (S : Set ℝ) (a βh sE sP : ℝ),
    0 < βh →
      sE ∈ S →
        sP ∈ S →
          (∀ s ∈ S, u s - s * a ≤ u sE - sE * a) → (∀ s ∈ S, u s - s * (a + βh) ≤ u sP - sP * (a + βh)) → sP ≤ sE

def E04_32_c4 : Prop :=
  Lex.Torts.EfficientCare Lex.TortsII.ocC Lex.TortsII.ocπ 4 Bool.false ∧ ¬Lex.Torts.EfficientCare Lex.TortsII.ocC Lex.TortsII.ocπ 4 Bool.true ∧ Lex.Minimizes (Lex.TortsII.prepCost Lex.TortsII.ocC Lex.TortsII.ocq Lex.TortsII.ocm 4) Bool.true ∧ ¬Lex.Minimizes (Lex.TortsII.prepCost Lex.TortsII.ocC Lex.TortsII.ocq Lex.TortsII.ocm 4) Bool.false ∧ Lex.Minimizes (Lex.TortsII.propCost Lex.TortsII.ocC Lex.TortsII.ocq Lex.TortsII.ocm 4) Bool.false

def E04_32_c5 : Prop :=
  ∀ (X : Type) (c π q m : X → ℝ) (h : ℝ), (∀ (x : X), m x * q x = π x) → ∀ (x : X), Lex.Minimizes (Lex.TortsII.propCost c q m h) x ↔ Lex.Torts.EfficientCare c π h x

def E04_32_c6 : Prop :=
  ∀ (p₀ p₁ H : ℝ), 0 < H → 0 < p₀ - p₁ → p₀ - p₁ < 1 → (p₀ - p₁) * H < H ∧ 0 < (p₀ - p₁) * H

def E04_32 : Prop :=
  E04_32_c1 ∧ E04_32_c2 ∧ E04_32_c3 ∧ E04_32_c4 ∧ E04_32_c5 ∧ E04_32_c6

theorem E04_32_holds : E04_32 := by
  unfold E04_32
  exact ⟨(by unfold E04_32_c1; exact @Lex.TortsII.prepBelow_not_justified), (by unfold E04_32_c2; exact @Lex.TortsII.prep_below_inefficient), (by unfold E04_32_c3; exact @Lex.TortsII.prep_above_activity), (by unfold E04_32_c4; exact @Lex.TortsII.prep_overcare), (by unfold E04_32_c5; exact @Lex.TortsII.proportional_efficient), (by unfold E04_32_c6; exact @Lex.TortsII.lossOfChance)⟩

def E04_33_c1 : Prop :=
  ∀ (X : Type) (c π q m : X → ℝ) (h : ℝ), (∀ (x : X), m x * q x = π x) → ∀ (x : X), Lex.Minimizes (Lex.TortsII.propCost c q m h) x ↔ Lex.Torts.EfficientCare c π h x

def E04_33_c2 : Prop :=
  ∀ (X : Type) (c π q : X → ℝ) (h β : ℝ), (∀ (x : X), 1 / 2 < q x) → Lex.TortsII.prepCost c q (fun x => π x + β) h = fun x => Lex.Torts.socialCost c π h x + β * h

def E04_33_c3 : Prop :=
  ∀ (u : ℝ → ℝ) (S : Set ℝ) (a βh sE sP : ℝ),
    0 < βh →
      sE ∈ S →
        sP ∈ S →
          (∀ s ∈ S, u s - s * a ≤ u sE - sE * a) → (∀ s ∈ S, u s - s * (a + βh) ≤ u sP - sP * (a + βh)) → sP ≤ sE

def E04_33_c4 : Prop :=
  ∀ (X : Type) (σ : ℝ) (c π : X → ℝ) (h : ℝ),
    0 < σ → ∀ (x : X), Lex.Minimizes (Lex.TortsII.rsCost σ c π h) x ↔ Lex.Torts.EfficientCare c π h x

def E04_33 : Prop :=
  E04_33_c1 ∧ E04_33_c2 ∧ E04_33_c3 ∧ E04_33_c4

theorem E04_33_holds : E04_33 := by
  unfold E04_33
  exact ⟨(by unfold E04_33_c1; exact @Lex.TortsII.proportional_efficient), (by unfold E04_33_c2; exact @Lex.TortsII.prep_above_cost), (by unfold E04_33_c3; exact @Lex.TortsII.prep_above_activity), (by unfold E04_33_c4; exact @Lex.TortsII.riskShare_efficient)⟩

def E04_34_c1 : Prop :=
  ∀ (θ h A B : ℝ), Min.min (θ * h) A + Min.min ((1 - θ) * h) B ≤ Min.min h (A + B)

def E04_34_c2 : Prop :=
  ∀ (h : ℝ), 0 < h → Min.min (1 / 2 * h) 0 + Min.min ((1 - 1 / 2) * h) h = h / 2 ∧ Min.min h (0 + h) = h

def E04_34_c3 : Prop :=
  ∀ (α : Type) (β : Type) (inst : LinearOrder α) (inst_1 : LinearOrder β) (ca : α → ℝ) (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ), Monotone ca → Monotone cb → (∀ (a : α) (b : β), 0 ≤ π a b * h) → ∀ (as : α) (bs : β), Lex.Torts.Efficient2 ca cb π h as bs → ∀ (θ : ℝ), Lex.Torts.Nash (Lex.TortsII.jsA ca π h θ as bs) (Lex.TortsII.jsB cb π h θ as bs) as bs

def E04_34_c4 : Prop :=
  ∀ (θ h A B : ℝ), θ * h ≤ A → (1 - θ) * h ≤ B → Min.min (θ * h) A + Min.min ((1 - θ) * h) B = h ∧ Min.min h (A + B) = h

def E04_34_c5 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (θ w h : ℝ), 0 ≤ θ → θ ≤ 1 → θ * φ (w - h) + (1 - θ) * φ w ≤ φ (w - θ * h)

def E04_34 : Prop :=
  E04_34_c1 ∧ E04_34_c2 ∧ E04_34_c3 ∧ E04_34_c4 ∧ E04_34_c5

theorem E04_34_holds : E04_34 := by
  unfold E04_34
  exact ⟨(by unfold E04_34_c1; exact @Lex.TortsII.joint_protects), (by unfold E04_34_c2; exact @Lex.TortsII.joint_protects_strict), (by unfold E04_34_c3; exact @Lex.TortsII.joint_nash), (by unfold E04_34_c4; exact @Lex.TortsII.several_eq_joint_of_solvent), (by unfold E04_34_c5; exact @Lex.TortsII.contribution_insures)⟩

def E04_35_c1 : Prop :=
  ∀ (X : Type) (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π : X → ℝ) (h : ℝ), 0 ≤ h → StrictMono c → (∃ y, Lex.Torts.socialCost c π h y < Lex.Torts.socialCost c π h ⊥) → ∀ (lJ lM : C.Law) (i : W.Being), W.actor i → ∀ (care : C.Action → X), Function.Surjective care → ∀ (r : C.State → ℝ), (∀ (s : C.State) (a : C.Action), C.payoffIf lJ s i a = r s - Lex.Torts.cappedCost c π h 0 (care a)) → (Lex.Torts.Reciprocal C G lJ base fun s => Lex.Torts.socialCost c π h (care (C.act lJ s i))) → ∀ (xs : X), Lex.Torts.EfficientCare c π h xs → Lex.Torts.Insured C G lM base (Lex.Torts.socialCost c π h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b = C.welfare lJ s b) → G.Nonempty → lM ∈ C.feasible → C.Superior lM lJ ∧ ¬C.Justified lJ

def E04_35_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π : X → ℝ) (h : ℝ), 0 ≤ h → StrictMono c → (∃ y, Lex.Torts.socialCost c π h y < Lex.Torts.socialCost c π h ⊥) → ∀ (lJ lM : C.Law) (i : W.Being), W.actor i → ∀ (care : C.Action → X), Function.Surjective care → ∀ (r : C.State → ℝ), (∀ (s : C.State) (a : C.Action), C.payoffIf lJ s i a = r s - Lex.Torts.cappedCost c π h 0 (care a)) → (Lex.Torts.Reciprocal C G lJ base fun s => Lex.Torts.socialCost c π h (care (C.act lJ s i))) → ∀ (xs : X), Lex.Torts.EfficientCare c π h xs → Lex.Torts.Insured C G lM base (Lex.Torts.socialCost c π h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b = C.welfare lJ s b) → G.Nonempty → lM ∈ C.feasible → C.Superior lM lJ ∧ ¬C.Justified lJ

def E04_35_c3 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h A : ℝ),
    A < h →
      ∀ (xA xs x : X),
        Lex.Minimizes (Lex.Torts.cappedCost c π h A) xA →
          Lex.Torts.EfficientCare c π h xs →
            π xs ≤ π xA ∧ (Lex.Minimizes (fun y => c y + π y * h) x ↔ Lex.Torts.EfficientCare c π h x)

def E04_35_c4 : Prop :=
  ∀ (ι : Type) (w ρ : ι → ℝ) (h : ℝ) (i : ι),
    Lex.Minimizes (fun j => w j + ρ j * h) i ↔ Lex.Torts.EfficientCare w ρ h i

def E04_35 : Prop :=
  E04_35_c1 ∧ E04_35_c2 ∧ E04_35_c3 ∧ E04_35_c4

theorem E04_35_holds : E04_35 := by
  unfold E04_35
  exact ⟨(by unfold E04_35_c1; exact @Lex.TortsII.agentOnly_not_justified), (by unfold E04_35_c2; exact @Lex.Torts.assetless_not_justified), (by unfold E04_35_c3; exact @Lex.TortsII.vicarious_restores), (by unfold E04_35_c4; exact @Lex.TortsII.selection_efficient)⟩

def E04_36_c1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h p D : ℝ), h < p * D → ∀ (x xs : X), Lex.Minimizes (fun y => c y + π y * (p * D)) x → Lex.Torts.EfficientCare c π h xs → π x ≤ π xs

def E04_36_c2 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h p : ℝ),
    0 < p → ∀ (x : X), Lex.Minimizes (fun y => c y + π y * (p * (h / p))) x ↔ Lex.Torts.EfficientCare c π h x

def E04_36_c3 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h p : ℝ),
    p < 1 →
      0 < h →
        ∀ (x xs : X), Lex.Minimizes (fun y => c y + π y * (p * h)) x → Lex.Torts.EfficientCare c π h xs → π xs ≤ π x

def E04_36 : Prop :=
  E04_36_c1 ∧ E04_36_c2 ∧ E04_36_c3

theorem E04_36_holds : E04_36 := by
  unfold E04_36
  exact ⟨(by unfold E04_36_c1; exact @Lex.TortsII.overmultiplier_less_risk), (by unfold E04_36_c2; exact @Lex.TortsII.multiplier_restores), (by unfold E04_36_c3; exact @Lex.TortsII.escape_more_risk)⟩

def E04_37_c1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h p : ℝ),
    p < 1 →
      0 < h →
        ∀ (x xs : X), Lex.Minimizes (fun y => c y + π y * (p * h)) x → Lex.Torts.EfficientCare c π h xs → π xs ≤ π x

def E04_37_c2 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h p : ℝ),
    0 < p → ∀ (x : X), Lex.Minimizes (fun y => c y + π y * (p * (h / p))) x ↔ Lex.Torts.EfficientCare c π h x

def E04_37_c3 : Prop :=
  Lex.Torts.EfficientCare Lex.TortsII.dmC Lex.TortsII.dmπ 10 Bool.true ∧
    ¬Lex.Torts.EfficientCare Lex.TortsII.dmC Lex.TortsII.dmπ 10 Bool.false ∧
      Lex.Minimizes (fun y => Lex.TortsII.dmC y + Lex.TortsII.dmπ y * (1 / 10 * 10)) Bool.false ∧
        Lex.Minimizes (fun y => Lex.TortsII.dmC y + Lex.TortsII.dmπ y * (1 / 10 * (10 / (1 / 10)))) Bool.true

def E04_37 : Prop :=
  E04_37_c1 ∧ E04_37_c2 ∧ E04_37_c3

theorem E04_37_holds : E04_37 := by
  unfold E04_37
  exact ⟨(by unfold E04_37_c1; exact @Lex.TortsII.escape_more_risk), (by unfold E04_37_c2; exact @Lex.TortsII.multiplier_restores), (by unfold E04_37_c3; exact @Lex.TortsII.multiplier_example)⟩

def E04_38_c1 : Prop :=
  ∀ (φ : ℝ → ℝ),
    ConcaveOn ℝ Set.univ φ →
      ∀ (p w h L I : ℝ),
        0 ≤ p →
          p ≤ 1 →
            p * φ (w - h - L + I - p * I) + (1 - p) * φ (w - p * I) ≤
              p * φ (w - h - L + (h + L) - p * (h + L)) + (1 - p) * φ (w - p * (h + L))

def E04_38_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), ConcaveOn ℝ Set.univ φ → ∀ (p y₁ y₀ I : ℝ), 0 ≤ p → p ≤ 1 → p * φ (y₁ + I - p * I) + (1 - p) * φ (y₀ - p * I) ≤ φ (p * y₁ + (1 - p) * y₀)

def E04_38_c3 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h₁ h₂ : ℝ), h₁ < h₂ → ∀ (x₁ x₂ : X), Lex.Minimizes (fun y => c y + π y * h₁) x₁ → Lex.Minimizes (fun y => c y + π y * h₂) x₂ → π x₂ ≤ π x₁

def E04_38_c4 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (p w h : ℝ), 0 ≤ p → 0 ≤ h → p * φ (w - h) + (1 - p) * φ w ≤ φ w

def E04_38 : Prop :=
  E04_38_c1 ∧ E04_38_c2 ∧ E04_38_c3 ∧ E04_38_c4

theorem E04_38_holds : E04_38 := by
  unfold E04_38
  exact ⟨(by unfold E04_38_c1; exact @Lex.TortsII.offset_full), (by unfold E04_38_c2; exact @Lex.TortsII.fair_cover_best), (by unfold E04_38_c3; exact @Lex.Torts.risk_antitone_harm), (by unfold E04_38_c4; exact @Lex.Torts.full_compensation)⟩

def E04_39_c1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h₁ h₂ : ℝ), h₁ < h₂ → ∀ (x₁ x₂ : X), Lex.Minimizes (fun y => c y + π y * h₁) x₁ → Lex.Minimizes (fun y => c y + π y * h₂) x₂ → π x₂ ≤ π x₁

def E04_39_c2 : Prop :=
  ∀ (X : Type) (inst : LinearOrder X) (inst_1 : OrderBot X) (c π : X → ℝ) (h : ℝ), StrictMono c → (∃ y, Lex.Torts.socialCost c π h y < Lex.Torts.socialCost c π h ⊥) → ∀ (x xN : X), Lex.Minimizes c xN → ∀ (πb : ℝ), πb * h < π x * h → (Lex.Minimizes (fun y => c y + π y * h) x ↔ Lex.Torts.EfficientCare c π h x) ∧ (xN = ⊥ ∧ ¬Lex.Torts.EfficientCare c π h xN) ∧ c x + πb * h ≤ c x + πb * h ∧ c x + πb * h < c x + π x * h

def E04_39_c3 : Prop :=
  ∀ (φ : ℝ → ℝ),
    ConcaveOn ℝ Set.univ φ →
      ∀ (p w h L I : ℝ),
        0 ≤ p →
          p ≤ 1 →
            p * φ (w - h - L + I - p * I) + (1 - p) * φ (w - p * I) ≤
              p * φ (w - h - L + (h + L) - p * (h + L)) + (1 - p) * φ (w - p * (h + L))

def E04_39 : Prop :=
  E04_39_c1 ∧ E04_39_c2 ∧ E04_39_c3

theorem E04_39_holds : E04_39 := by
  unfold E04_39
  exact ⟨(by unfold E04_39_c1; exact @Lex.Torts.risk_antitone_harm), (by unfold E04_39_c2; exact @Lex.TortsII.manufacturing), (by unfold E04_39_c3; exact @Lex.TortsII.offset_full)⟩

def E04_40_c1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (d V : ℝ), d < V → ∀ (xd xV : X), Lex.Minimizes (fun y => c y + π y * d) xd → Lex.Torts.EfficientCare c π V xV → π xV ≤ π xd

def E04_40_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), ConcaveOn ℝ Set.univ φ → ∀ (p w h L I : ℝ), 0 ≤ p → p ≤ 1 → p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) ≤ p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h)

def E04_40_c3 : Prop :=
  ∀ (φ : ℝ → ℝ),
    StrictConcaveOn ℝ Set.univ φ →
      ∀ (p w h L I : ℝ),
        0 < p →
          p < 1 →
            I ≠ h →
              p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) <
                p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h)

def E04_40 : Prop :=
  E04_40_c1 ∧ E04_40_c2 ∧ E04_40_c3

theorem E04_40_holds : E04_40 := by
  unfold E04_40
  exact ⟨(by unfold E04_40_c1; exact @Lex.TortsII.death_deterrence), (by unfold E04_40_c2; exact @Lex.TortsII.irreplaceable_pecuniary), (by unfold E04_40_c3; exact @Lex.TortsII.irreplaceable_strict)⟩

def E04_41_c1 : Prop :=
  ∀ (u : ℝ → ℝ) (S : Set ℝ) (a b sN sE : ℝ), a < b → sN ∈ S → sE ∈ S → (∀ s ∈ S, u s - s * a ≤ u sN - sN * a) → (∀ s ∈ S, u s - s * b ≤ u sE - sE * b) → sE ≤ sN

def E04_41_c2 : Prop :=
  ∀ (u : ℝ → ℝ) (a b sN sE uN uE : ℝ), a < b → 0 < sE → 0 ≤ sN → HasDerivAt u uE sE → HasDerivAt u uN sN → (∀ (s : ℝ), 0 ≤ s → u s - s * a ≤ u sN - sN * a) → (∀ (s : ℝ), 0 ≤ s → u s - s * b ≤ u sE - sE * b) → sE < sN ∧ u sN - sN * b < u sE - sE * b

def E04_41_c3 : Prop :=
  ∀ (X : Type) (u : ℝ → ℝ) (c π : X → ℝ) (h : ℝ) (S : Set ℝ) (s : ℝ) (x : X), (∀ s' ∈ S, ∀ (x' : X), u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h)) ↔ ∀ s' ∈ S, ∀ (x' : X), u s' - s' * Lex.Torts.socialCost c π h x' ≤ u s - s * Lex.Torts.socialCost c π h x

def E04_41_c4 : Prop :=
  ∀ (u : ℝ → ℝ) (S : Set ℝ) (a b sN sE : ℝ), a < b → sN ∈ S → sE ∈ S → (∀ s ∈ S, u s - s * a ≤ u sN - sN * a) → (∀ s ∈ S, u s - s * b ≤ u sE - sE * b) → sE ≤ sN

def E04_41_c5 : Prop :=
  ∀ (u : ℝ → ℝ) (a b sN sE uN uE : ℝ),
    a < b →
      0 < sE →
        0 ≤ sN →
          HasDerivAt u uE sE →
            HasDerivAt u uN sN →
              (∀ (s : ℝ), 0 ≤ s → u s - s * a ≤ u sN - sN * a) →
                (∀ (s : ℝ), 0 ≤ s → u s - s * b ≤ u sE - sE * b) → sE < sN ∧ u sN - sN * b < u sE - sE * b

def E04_41 : Prop :=
  E04_41_c1 ∧ E04_41_c2 ∧ E04_41_c3 ∧ E04_41_c4 ∧ E04_41_c5

theorem E04_41_holds : E04_41 := by
  unfold E04_41
  exact ⟨(by unfold E04_41_c1; exact @Lex.Animals.keeper_negligence_excess), (by unfold E04_41_c2; exact @Lex.Animals.keeper_negligence_strict), (by unfold E04_41_c3; exact @Lex.Animals.keeper_strict_efficient), (by unfold E04_41_c4; exact @Lex.Torts.activity_excess), (by unfold E04_41_c5; exact @Lex.Torts.activity_strict)⟩

def E04_42_c1 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → 0 < w.dwl → w.cost - w.own < w.prof → 0 < w.val + w.own - w.cost - w.dwl * w.least → w.surplus 1 < w.surplus w.least

def E04_42_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (ip : ℝ → C.Law) (cr : W.Being) (U : Finset W.Being) (wk : Lex.IP.Work) (val pay dw : W.Being → ℝ) (base' : C.State → W.Being → ℝ) (inst : DecidableEq W.Being) (_inst : Nonempty C.State), Lex.IP.OneWork C ip cr U wk val pay dw base' → C.CostlyTransfers (Insert.insert cr U) lam → 0 ≤ lam → 0 < wk.prof → (∀ u ∈ U, 0 ≤ pay u + dw u) → wk.cost - wk.own < wk.prof → Lex.Migrate.AxiomsW.CoverW lam (wk.prof * (1 - wk.least)) (wk.dwl * (1 - wk.least)) → ¬C.Justified (ip 1)

def E04_42_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : C.State → ℝ) (wk : Lex.IP.Work) (pol : ℝ → C.Law) (policy : C.Law → ℝ), Lex.IP.PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base → C.Shareable G → ∀ (l : C.Law), C.Justified l → wk.UniqueOpt → policy l = wk.least

def E04_42_c4 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → w.own < w.cost → 0 < w.val + w.own - w.cost - w.dwl * w.least → w.surplus 0 < w.surplus w.least

def E04_42_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (ι : Type) (_inst : Nonempty C.State) (G : Finset W.Being) (lx lo : C.Law) (U : Finset ι) (θ : ι → ℝ) (p : ℝ) (κ : C.State → ℝ) (lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lo ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lx s b ≤ C.welfare lo s b) → (∀ (s : C.State), C.total G lx s = κ s + Lex.Property.excluded θ U p) → (∀ (s : C.State), C.total G lo s = κ s + ∑ i ∈ U, θ i) → (∀ (s : C.State), C.lossOf G lx lo s ≤ M) → Max.max (lam - 1) 0 * M < ∑ i ∈ U, θ i - Lex.Property.excluded θ U p → ¬C.Justified lx

def E04_42_c6 : Prop :=
  ∀ (ι : Type) (θ : ι → ℝ) (U : Finset ι) (p : ℝ), (∀ i ∈ U, 0 ≤ θ i) → (∃ i ∈ U, 0 < θ i ∧ θ i < p) → Lex.Property.excluded θ U p < ∑ i ∈ U, θ i

def E04_42_c7 : Prop :=
  ¬Lex.IP.Models.C1.Justified (Lex.IP.Models.ipL Lex.IP.Models.hg1 1)

def E04_42_c8 : Prop :=
  Lex.IP.Models.CN1.Justified (Lex.IP.Models.ipL Lex.IP.Models.hgN1 1)

def E04_42 : Prop :=
  E04_42_c1 ∧ E04_42_c2 ∧ E04_42_c3 ∧ E04_42_c4 ∧ E04_42_c5 ∧ E04_42_c6 ∧ E04_42_c7 ∧ E04_42_c8

theorem E04_42_holds : E04_42 := by
  unfold E04_42
  exact ⟨(by unfold E04_42_c1; exact @Lex.IP.Work.perpetual_rejected), (by unfold E04_42_c2; exact @Lex.Migrate.IPW.OneWork.perpetual_not_justified_W), (by unfold E04_42_c3; exact @Lex.IP.PolicyFamily.justified_least), (by unfold E04_42_c4; exact @Lex.IP.Work.zero_rejected), (by unfold E04_42_c5; exact @Lex.Migrate.PropertyW.exclusion_not_justified_W), (by unfold E04_42_c6; exact @Lex.Property.exclusion_loss_strict), (by unfold E04_42_c7; exact @Lex.IP.Models.m1_perpetual_not_justified), (by unfold E04_42_c8; exact @Lex.IP.Models.n1_perpetual_justified)⟩

def E04_43_c1 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (wk : ι → Lex.IP.Work), (∀ (i : ι), (wk i).UniqueOpt) → ∀ (τ : ι → ℝ), (∀ (i : ι), 0 ≤ τ i) → Lex.IP.Work.ruleTotal wk τ ≤ Lex.IP.Work.ruleTotal wk fun i => (wk i).least

def E04_43_c2 : Prop :=
  ∀ (ι : Type) (inst : Fintype ι) (wk : ι → Lex.IP.Work), (∀ (i : ι), (wk i).UniqueOpt) → ∀ (τ : ι → ℝ), (∀ (i : ι), 0 ≤ τ i) → (τ ≠ fun i => (wk i).least) → Lex.IP.Work.ruleTotal wk τ < Lex.IP.Work.ruleTotal wk fun i => (wk i).least

def E04_43_c3 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → 0 < w.dwl → w.cost ≤ w.own → w.cost < w.val + w.own → ∀ (x : ℝ), 0 < x → w.surplus x < w.surplus 0

def E04_43_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : C.State → ℝ) (ι : Type) (inst : Fintype ι) (wk : ι → Lex.IP.Work) (pol : (ι → ℝ) → C.Law) (policy : C.Law → ι → ℝ), Lex.IP.PolicyFamily C G {τ | ∀ (i : ι), τ i ∈ Set.Icc 0 1} pol policy (Lex.IP.Work.ruleTotal wk) base → C.Shareable G → ∀ (l : C.Law), C.Justified l → (∀ (i : ι), (wk i).UniqueOpt) → policy l = fun i => (wk i).least

def E04_43_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : C.State → ℝ) (pol : ℝ → C.Law)
    (policy : C.Law → ℝ) (wk : Lex.IP.Work),
    Lex.IP.PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base →
      C.Shareable G →
        ∀ (l : C.Law),
          C.Justified l → 0 < wk.prof → 0 < wk.dwl → wk.cost ≤ wk.own → wk.cost < wk.val + wk.own → policy l = 0

def E04_43 : Prop :=
  E04_43_c1 ∧ E04_43_c2 ∧ E04_43_c3 ∧ E04_43_c4 ∧ E04_43_c5

theorem E04_43_holds : E04_43 := by
  unfold E04_43
  exact ⟨(by unfold E04_43_c1; exact @Lex.IP.Work.need_rule_optimal), (by unfold E04_43_c2; exact @Lex.IP.Work.need_rule_unique), (by unfold E04_43_c3; exact @Lex.IP.Work.anyway_no_right), (by unfold E04_43_c4; exact @Lex.IP.PolicyFamily.justified_need), (by unfold E04_43_c5; exact @Lex.IP.PolicyFamily.justified_anyway)⟩

def E04_44_c1 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] (wk : ι → Lex.IP.Work),
    (∀ (i : ι), (wk i).UniqueOpt) →
      ∀ (τ : ι → ℝ),
        (∀ (i : ι), 0 ≤ τ i) →
          (∀ (τ' : ι → ℝ), (∀ (i : ι), 0 ≤ τ' i) → Lex.IP.Work.ruleTotal wk τ' ≤ Lex.IP.Work.ruleTotal wk τ) →
            ∀ (i j : ι), wk i = wk j → τ i = τ j

def E04_44_c2 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] (wk : ι → Lex.IP.Work),
    (∀ (i : ι), (wk i).UniqueOpt) →
      ∀ (kd : ι → Lex.Kind) (κ : Lex.Kind → ℝ),
        (∀ (k : Lex.Kind), 0 ≤ κ k) →
          ∀ (i j : ι),
            kd i = kd j →
              (wk i).least ≠ (wk j).least →
                (Lex.IP.Work.ruleTotal wk fun i => κ (kd i)) < Lex.IP.Work.ruleTotal wk fun i => (wk i).least

def E04_44_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : C.State → ℝ) (ι : Type) (inst : Fintype ι) (wk : ι → Lex.IP.Work) (pol : (ι → ℝ) → C.Law) (policy : C.Law → ι → ℝ), Lex.IP.PolicyFamily C G {τ | ∀ (i : ι), τ i ∈ Set.Icc 0 1} pol policy (Lex.IP.Work.ruleTotal wk) base → C.Shareable G → ∀ (l : C.Law), C.Justified l → (∀ (i : ι), (wk i).UniqueOpt) → policy l = fun i => (wk i).least

def E04_44 : Prop :=
  E04_44_c1 ∧ E04_44_c2 ∧ E04_44_c3

theorem E04_44_holds : E04_44 := by
  unfold E04_44
  exact ⟨(by unfold E04_44_c1; exact @Lex.IP.Work.optimal_rule_kind_blind), (by unfold E04_44_c2; exact @Lex.IP.Work.kind_rule_beaten), (by unfold E04_44_c3; exact @Lex.IP.PolicyFamily.justified_need)⟩

def E04_45_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (κ : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lI lF : C.Law) (V K : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lF ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lF s b) → (∀ (s : C.State), C.total G lI s = κ s + 0) → (∀ (s : C.State), C.total G lF s = κ s + (V - K)) → (∀ (s : C.State), C.lossOf G lI lF s ≤ M) → (lam - 1) * M < V - K → ¬C.Justified lI

def E04_45_c2 : Prop :=
  ∀ (θ β S : ℝ), Lex.IPII.holdupRoyalty θ β S - θ = β * S

def E04_45_c3 : Prop :=
  ∀ (V K θ β S : ℝ), V - Lex.IPII.holdupRoyalty θ β S < K → K ≤ V - θ → ¬K ≤ V - Lex.IPII.holdupRoyalty θ β S ∧ K ≤ V - θ

def E04_45 : Prop :=
  E04_45_c1 ∧ E04_45_c2 ∧ E04_45_c3

theorem E04_45_holds : E04_45 := by
  unfold E04_45
  exact ⟨(by unfold E04_45_c1; exact @Lex.Migrate.IPIIW.frand_not_justified_reach), (by unfold E04_45_c2; exact @Lex.IPII.holdup_excess), (by unfold E04_45_c3; exact @Lex.IPII.holdup_deters)⟩

def E04_46_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (κ : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lL lB : C.Law) (v₁ v₂ c₁ c₂ : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lB ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lB s b) → (∀ (s : C.State), C.total G lL s = κ s + 0) → (∀ (s : C.State), C.total G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) → (∀ (s : C.State), C.lossOf G lL lB s ≤ M) → (lam - 1) * M < v₁ + v₂ - c₁ - c₂ → ¬C.Justified lL

def E04_46_c2 : Prop :=
  ∀ (v₂ c₂ β c₁ r₁ : ℝ), β * v₂ < c₂ → ¬Lex.IPII.BothMade c₁ c₂ r₁ (β * v₂)

def E04_46_c3 : Prop :=
  ∀ (v₁ v₂ c₁ c₂ ρ : ℝ), Lex.IPII.BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ) ↔ c₁ - v₁ ≤ ρ ∧ ρ ≤ v₂ - c₂

def E04_46_c4 : Prop :=
  ∀ (πO a c qR I : ℝ), 0 < qR → c + (I - πO) / qR ≤ a → I ≤ πO + (a - c) * qR

def E04_46_c5 : Prop :=
  ∀ (SM SC K r : ℝ), (SM < SC - r ↔ r < SC - SM) ∧ (SC - K < SC - r ↔ r < K)

def E04_46 : Prop :=
  E04_46_c1 ∧ E04_46_c2 ∧ E04_46_c3 ∧ E04_46_c4 ∧ E04_46_c5

theorem E04_46_holds : E04_46 := by
  unfold E04_46
  exact ⟨(by unfold E04_46_c1; exact @Lex.Migrate.IPIIW.lost_pair_not_justified_reach), (by unfold E04_46_c2; exact @Lex.IPII.holdup_loses_followon), (by unfold E04_46_c3; exact @Lex.IPII.royalty_band_iff), (by unfold E04_46_c4; exact @Lex.IPII.licence_keeps_investment), (by unfold E04_46_c5; exact @Lex.Antitrust.access_least_cost)⟩

def E04_47_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lS lP : C.Law) (n : ℝ) (base : C.State → W.Being → ℝ) (hold use : W.Being → ℝ), Lex.IPII.Stacking C lS lP n base hold use → 2 ≤ n → (∃ b, 0 < use b) → lP ∈ C.feasible → ¬C.Justified lS

def E04_47_c2 : Prop :=
  ∀ (n : ℝ), 0 < n → ∀ (r : ℝ), Lex.IPII.holderProfit r ((n - 1) / (n + 1)) ≤ Lex.IPII.holderProfit (1 / (n + 1)) ((n - 1) / (n + 1))

def E04_47_c3 : Prop :=
  ∀ (n : ℝ), 0 < n → 1 - n * (1 / (n + 1)) = 1 / (n + 1) ∧ Lex.IPII.holderProfit (1 / (n + 1)) ((n - 1) / (n + 1)) = 1 / (n + 1) ^ 2

def E04_47_c4 : Prop :=
  ∀ (n : ℝ), 1 ≤ n → Lex.IPII.stackProfit n ≤ Lex.IPII.poolShare n ∧ (2 ≤ n → Lex.IPII.stackProfit n < Lex.IPII.poolShare n)

def E04_47_c5 : Prop :=
  ∀ (n : ℝ), 1 ≤ n → Lex.IPII.stackUsers n ≤ Lex.IPII.poolUsers ∧ (1 < n → Lex.IPII.stackUsers n < Lex.IPII.poolUsers)

def E04_47 : Prop :=
  E04_47_c1 ∧ E04_47_c2 ∧ E04_47_c3 ∧ E04_47_c4 ∧ E04_47_c5

theorem E04_47_holds : E04_47 := by
  unfold E04_47
  exact ⟨(by unfold E04_47_c1; exact @Lex.IPII.Stacking.not_justified), (by unfold E04_47_c2; exact @Lex.IPII.stack_equilibrium), (by unfold E04_47_c3; exact @Lex.IPII.stack_output), (by unfold E04_47_c4; exact @Lex.IPII.pool_holder_gain), (by unfold E04_47_c5; exact @Lex.IPII.pool_user_gain)⟩

def E04_48_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (user : W.Being), Lex.IP.HarmlessUse C l l' user → ¬C.Justified l

def E04_48 : Prop :=
  E04_48_c1

theorem E04_48_holds : E04_48 := by
  unfold E04_48
  exact (by unfold E04_48_c1; exact @Lex.IPII.dilution_not_justified)

def E04_49_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (trainer : W.Being), Lex.IP.HarmlessUse C l l' trainer → ¬C.Justified l

def E04_49_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (user : W.Being), Lex.IP.HarmlessUse C l l' user → ¬C.Justified l

def E04_49_c3 : Prop :=
  ∀ (w : Lex.IP.Work) (g x : ℝ), (w.withException 0 g).Made x ↔ w.Made x

def E04_49_c4 : Prop :=
  ∀ (w : Lex.IP.Work) (g x : ℝ), (w.withException 0 g).creatorGain x = w.creatorGain x

def E04_49_c5 : Prop :=
  ∀ (w : Lex.IP.Work) (g x : ℝ), w.Made x → (w.withException 0 g).usersGain x = w.usersGain x + g * x

def E04_49 : Prop :=
  E04_49_c1 ∧ E04_49_c2 ∧ E04_49_c3 ∧ E04_49_c4 ∧ E04_49_c5

theorem E04_49_holds : E04_49 := by
  unfold E04_49
  exact ⟨(by unfold E04_49_c1; exact @Lex.IPII.training_ban_not_justified), (by unfold E04_49_c2; exact @Lex.IP.HarmlessUse.not_justified), (by unfold E04_49_c3; exact @Lex.IPII.training_keeps_incentive), (by unfold E04_49_c4; exact @Lex.IPII.training_creator_same), (by unfold E04_49_c5; exact @Lex.IPII.training_users_gain)⟩

def E04_50_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (trainer : W.Being), Lex.IP.HarmlessUse C l l' trainer → ¬C.Justified l

def E04_50_c2 : Prop :=
  ∀ (w : Lex.IP.Work) (δ g x : ℝ), 0 < g → 0 < x → w.Made x → w.surplus x < (Lex.IP.licensed w δ g δ).surplus x

def E04_50_c3 : Prop :=
  ∀ (w : Lex.IP.Work) (δ g : ℝ), 0 < w.prof → 0 < δ → w.own < w.cost → 0 ≤ g → 0 < w.val + w.own - w.cost - w.dwl * w.least → (w.withException δ g).surplus w.least < (Lex.IP.licensed w δ g δ).surplus w.least

def E04_50_c4 : Prop :=
  ∀ (w : Lex.IP.Work) (δ g : ℝ), Lex.IP.licensed w δ g δ = w.withException 0 g

def E04_50_c5 : Prop :=
  ∀ (w : Lex.IP.Work) (δ g : ℝ), 0 < w.prof → δ < w.prof → w.own < w.cost → (w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least ↔ w.dwl * δ < g * w.prof)

def E04_50 : Prop :=
  E04_50_c1 ∧ E04_50_c2 ∧ E04_50_c3 ∧ E04_50_c4 ∧ E04_50_c5

theorem E04_50_holds : E04_50 := by
  unfold E04_50
  exact ⟨(by unfold E04_50_c1; exact @Lex.IPII.training_ban_not_justified), (by unfold E04_50_c2; exact @Lex.IPII.licence_beats_ban), (by unfold E04_50_c3; exact @Lex.IPII.licence_beats_free), (by unfold E04_50_c4; exact @Lex.IP.licensed_full), (by unfold E04_50_c5; exact @Lex.IPII.substitutive_training_iff)⟩

def E04_51_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lN lW : C.Law), lW ∈ C.feasible → ∀ (a o : W.Being), (∀ (s : C.State), C.welfare lN s a ≤ C.welfare lW s a) → (∀ (s : C.State), C.welfare lN s o < C.welfare lW s o) → (∀ (s : C.State) (b : W.Being), b ≠ a → b ≠ o → C.welfare lN s b ≤ C.welfare lW s b) → ¬C.Justified lN

def E04_51_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (lN lC : C.Law) (use : W.Being → ℝ) (σ : ℝ), Lex.IPII.Confusion C lN lC use σ → 0 < σ → (∃ b, 0 < use b) → lC ∈ C.feasible → ¬C.Justified lN

def E04_51_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (a d : W.Being), l' ∈ C.feasible → Lex.Speech.Exposure C l l' a d → Lex.Speech.DirectHarmOnly C l l' d ∅ → ¬C.Justified l

def E04_51_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wMR2 fun x x_1 => 2).Justified Bool.false

def E04_51 : Prop :=
  E04_51_c1 ∧ E04_51_c2 ∧ E04_51_c3 ∧ E04_51_c4

theorem E04_51_holds : E04_51 := by
  unfold E04_51
  exact ⟨(by unfold E04_51_c1; exact @Lex.CulturalProperty.nonWaivable_not_justified), (by unfold E04_51_c2; exact @Lex.IPII.Confusion.not_justified), (by unfold E04_51_c3; exact @Lex.IPII.persona_control), (by unfold E04_51_c4; exact @Lex.CulturalProperty.Models.moralRights_needed)⟩

def E04_52_c1 : Prop :=
  ∀ (v d : ℝ), v < d → v < Lex.CulturalProperty.destroyOffer v d

def E04_52_c2 : Prop :=
  ∀ (v d : ℝ), v ≤ Lex.CulturalProperty.destroyOffer v d

def E04_52_c3 : Prop :=
  ∀ (v d : ℝ), Lex.CulturalProperty.destroyFree v d ≤ Lex.CulturalProperty.destroyOffer v d

def E04_52 : Prop :=
  E04_52_c1 ∧ E04_52_c2 ∧ E04_52_c3

theorem E04_52_holds : E04_52 := by
  unfold E04_52
  exact ⟨(by unfold E04_52_c1; exact @Lex.CulturalProperty.ban_loses), (by unfold E04_52_c2; exact @Lex.CulturalProperty.offer_ge_ban), (by unfold E04_52_c3; exact @Lex.CulturalProperty.offer_ge_free)⟩

def E04_53_c1 : Prop :=
  ∀ (v δ ρ R : ℝ), Lex.CulturalProperty.firstPrice v δ ρ R + δ * ρ * R = Lex.CulturalProperty.firstPrice v δ 0 R

def E04_53_c2 : Prop :=
  ∀ (v δ ρ R c : ℝ), 0 < δ → 0 < c → Lex.CulturalProperty.firstPrice v δ ρ R + δ * (ρ * R - c) < Lex.CulturalProperty.firstPrice v δ 0 R

def E04_53_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), Lex.Chooser φ → ∀ (x y : ℝ), x ≤ 0 → x + y ≤ 0 → φ x + φ y ≤ φ 0 + φ 0

def E04_53_c4 : Prop :=
  (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wRoy fun x x_1 => 2).Superior Bool.false Bool.true ∧ ¬(Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wRoy fun x x_1 => 2).Justified Bool.true ∧ Lex.BadMinority (Lex.Worlds.Space4.spaceC Bool Set.univ Lex.CulturalProperty.Models.wRoy fun x x_1 => 2)

def E04_53 : Prop :=
  E04_53_c1 ∧ E04_53_c2 ∧ E04_53_c3 ∧ E04_53_c4

theorem E04_53_holds : E04_53 := by
  unfold E04_53
  exact ⟨(by unfold E04_53_c1; exact @Lex.CulturalProperty.royalty_deferred_price), (by unfold E04_53_c2; exact @Lex.CulturalProperty.royalty_costly), (by unfold E04_53_c3; exact @Lex.CulturalProperty.royalty_lottery_le), (by unfold E04_53_c4; exact @Lex.CulturalProperty.Models.royalty_consistent)⟩

def E04_54_c1 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → 0 < w.dwl → w.cost - w.own < w.prof → 0 < w.val + w.own - w.cost - w.dwl * w.least → w.surplus 1 < w.surplus w.least

def E04_54_c2 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.dwl → ∀ (σ : ℝ), σ < 1 → w.Made σ → w.Made 1 → w.surplus 1 < w.surplus σ

def E04_54_c3 : Prop :=
  ∀ (r : ℝ), 0 < r → Lex.IPII.secretFrac r 0 = 1

def E04_54_c4 : Prop :=
  ∀ (w : Lex.IP.Work), 0 < w.prof → 0 < w.dwl → w.cost - w.own < w.prof → 0 < w.val + w.own - w.cost - w.dwl * w.least → w.surplus 1 < w.surplus w.least

def E04_54 : Prop :=
  E04_54_c1 ∧ E04_54_c2 ∧ E04_54_c3 ∧ E04_54_c4

theorem E04_54_holds : E04_54 := by
  unfold E04_54
  exact ⟨(by unfold E04_54_c1; exact @Lex.IPII.re_ban_rejected), (by unfold E04_54_c2; exact @Lex.IPII.re_free_better), (by unfold E04_54_c3; exact @Lex.IPII.secretFrac_ban), (by unfold E04_54_c4; exact @Lex.IP.Work.perpetual_rejected)⟩

def E04_55_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ), Lex.Corporations.Priced C I lU lL w c k r → lL ∈ C.feasible → ∀ (b0 : W.Being), b0 ∈ I → ∀ (s0 : C.State), k < Lex.Corporations.shortfall c (r s0) → ¬C.Justified lU

def E04_55_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ), Lex.Corporations.Priced C I lU lL w c k r → ∀ (b0 : W.Being), b0 ∈ I → ∀ (s0 : C.State), k < Lex.Corporations.shortfall c (r s0) → C.Superior lL lU

def E04_55_c3 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ), (∀ s ∈ S, 0 ≤ π s) → ∀ (φ : ℝ → ℝ), Monotone φ → ∀ (w c : ℝ) (r : σ → ℝ), (Lex.Contract.lot S π φ fun s => w + r s) ≤ Lex.Contract.lot S π φ fun s => w + Max.max (r s) (-c)

def E04_55_c4 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ), (∀ s ∈ S, 0 ≤ π s) → ∀ (φ : ℝ → ℝ), Monotone φ → ∀ (w c : ℝ) (r : σ → ℝ), ((Lex.Contract.lot S π φ fun x => w) ≤ Lex.Contract.lot S π φ fun s => w + r s) → (Lex.Contract.lot S π φ fun x => w) ≤ Lex.Contract.lot S π φ fun s => w + Max.max (r s) (-c)

def E04_55_c5 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ), (∀ s ∈ S, 0 ≤ π s) → 0 < ∑ s ∈ S, π s → ∀ (φ : ℝ → ℝ), Lex.Chooser φ → StrictMono φ → ∀ (w c k : ℝ) (r : σ → ℝ), k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * Lex.Corporations.shortfall c (r s) → ((Lex.Contract.lot S π φ fun x => w) ≤ Lex.Contract.lot S π φ fun s => w + Max.max (r s) (-c) - k) → 0 ≤ ∑ s ∈ S, π s * r s

def E04_55_c6 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ), (∀ s ∈ S, 0 ≤ π s) → ∀ (v k : ℝ) (sf : σ → ℝ), (∃ s ∈ S, 0 < π s ∧ k < sf s) → (Lex.Contract.lot S π (fun z => Min.min z v) fun s => v + k - sf s) < Lex.Contract.lot S π (fun z => Min.min z v) fun x => v

def E04_55_c7 : Prop :=
  Lex.Corporations.Priced Lex.Corporations.Models.cP {0} Bool.false Bool.true 10 1 2 Lex.Corporations.Models.rP ∧
    Lex.Corporations.Models.cP.Superior Bool.true Bool.false

def E04_55 : Prop :=
  E04_55_c1 ∧ E04_55_c2 ∧ E04_55_c3 ∧ E04_55_c4 ∧ E04_55_c5 ∧ E04_55_c6 ∧ E04_55_c7

theorem E04_55_holds : E04_55 := by
  unfold E04_55
  exact ⟨(by unfold E04_55_c1; exact @Lex.Corporations.Priced.not_justified), (by unfold E04_55_c2; exact @Lex.Corporations.Priced.superior), (by unfold E04_55_c3; exact @Lex.Corporations.ll_dominates), (by unfold E04_55_c4; exact @Lex.Corporations.ll_participation), (by unfold E04_55_c5; exact @Lex.Corporations.priced_only_good), (by unfold E04_55_c6; exact @Lex.Corporations.undiversified_creditor_worse), (by unfold E04_55_c7; exact @Lex.Corporations.Models.priced_consistent)⟩

def E04_56_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X), Lex.Corporations.EfficientCare c q h xs → ¬Lex.Corporations.EfficientCare c q h xA → ∀ (lL lM : C.Law), Lex.Corporations.Reciprocal C G lL base (Lex.Corporations.socialCost c q h xA) → Lex.Corporations.Insured C G lM base (Lex.Corporations.socialCost c q h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b = C.welfare lL s b) → ∀ (b0 : W.Being), b0 ∈ G → C.states.Nonempty → lM ∈ C.feasible → C.Superior lM lL ∧ ¬C.Justified lL

def E04_56_c2 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h A : ℝ), A < h → ∀ (xA xs : X), Lex.Minimizes (Lex.Corporations.cappedCost c q h A) xA → Lex.Corporations.EfficientCare c q h xs → q xs ≤ q xA

def E04_56_c3 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ), 0 ≤ h → Lex.Corporations.cappedCost c q h 0 = c

def E04_56_c4 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ) (x : X), Lex.Minimizes (fun y => c y + q y * h) x ↔ Lex.Corporations.EfficientCare c q h x

def E04_56_c5 : Prop :=
  Lex.Corporations.Reciprocal Lex.Corporations.Models.cT Finset.univ Bool.false (fun x => 10)
      (Lex.Corporations.socialCost Lex.Corporations.exCare Lex.Corporations.exProb 10 Bool.false) ∧
    Lex.Corporations.Insured Lex.Corporations.Models.cT Finset.univ Bool.true (fun x => 10)
        (Lex.Corporations.socialCost Lex.Corporations.exCare Lex.Corporations.exProb 10 Bool.true) ∧
      ¬Lex.Corporations.Models.cT.Justified Bool.false

def E04_56 : Prop :=
  E04_56_c1 ∧ E04_56_c2 ∧ E04_56_c3 ∧ E04_56_c4 ∧ E04_56_c5

theorem E04_56_holds : E04_56 := by
  unfold E04_56
  exact ⟨(by unfold E04_56_c1; exact @Lex.Corporations.tortShield_not_justified), (by unfold E04_56_c2; exact @Lex.Corporations.judgmentProof_more_risk), (by unfold E04_56_c3; exact @Lex.Corporations.assetless_subsidiary), (by unfold E04_56_c4; exact @Lex.Corporations.mandatoryInsurance_iff), (by unfold E04_56_c5; exact @Lex.Corporations.Models.tort_consistent)⟩

def E04_57_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (L : C.State → ℝ) (lK lS : C.Law) (d : C.State → ι → ℝ) (slack : C.State → ℝ) (K : ℝ), (C.Alloc G lK I base v fun s i => d s i ≤ slack s - K) → (C.Alloc G lS I base v fun s i => d s i ≤ slack s) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lS s b) → C.CostlyTransfers G lam → 1 ≤ lam → lS ∈ C.feasible → (∀ (s : C.State), C.lossOf G lK lS s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ Lex.Migrate.ReachA.allocGain I v (fun s i => d s i ≤ slack s - K) (fun s i => d s i ≤ slack s) s) → (∃ s, (lam - 1) * L s < Lex.Migrate.ReachA.allocGain I v (fun s i => d s i ≤ slack s - K) (fun s i => d s i ≤ slack s) s) → ¬C.Justified lK

def E04_57_c2 : Prop :=
  ∀ (A D K : ℝ), 0 < K → D < A → ∃ d, 0 < d ∧ Min.min (A - d) D = Min.min A D ∧ A - D - K < d

def E04_57_c3 : Prop :=
  ∀ (A D d : ℝ), 0 ≤ d → (Min.min (A - d) D = Min.min A D ↔ d = 0 ∨ d ≤ A - D)

def E04_57_c4 : Prop :=
  ∀ (A D d : ℝ), 0 ≤ d → (Min.min (A - d) D < Min.min A D ↔ 0 < d ∧ A - d < D)

def E04_57 : Prop :=
  E04_57_c1 ∧ E04_57_c2 ∧ E04_57_c3 ∧ E04_57_c4

theorem E04_57_holds : E04_57 := by
  unfold E04_57
  exact ⟨(by unfold E04_57_c1; exact @Lex.Migrate.CorporationsIIW.capitalRule_not_justified_reach), (by unfold E04_57_c2; exact @Lex.CorporationsII.capital_blocks_harmless), (by unfold E04_57_c3; exact @Lex.CorporationsII.harmless_iff), (by unfold E04_57_c4; exact @Lex.CorporationsII.creditors_harmed_iff)⟩

def E04_58_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (L : C.State → ℝ) (unver : C.State → ι → Prop), (C.Alloc G lX I base v fun x x_1 => True) → C.Alloc G lE I base v unver → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 1 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), C.lossOf G lX lE s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ Lex.Migrate.ReachA.allocGain I v (fun x x_1 => True) unver s) → (∃ s, (lam - 1) * L s < Lex.Migrate.ReachA.allocGain I v (fun x x_1 => True) unver s) → ¬C.Justified lX

def E04_58_c2 : Prop :=
  ∀ (v c σ P : ℝ), 0 < P → 0 < c → 0 < v → 0 < σ → Lex.CorporationsII.npSurplus v c σ P < Lex.CorporationsII.fpSurplus v c P

def E04_58_c3 : Prop :=
  Lex.CorporationsII.npSurplus 2 1 (1 / 4) 10 = 5 ∧ Lex.CorporationsII.fpSurplus 2 1 10 = 10

def E04_58 : Prop :=
  E04_58_c1 ∧ E04_58_c2 ∧ E04_58_c3

theorem E04_58_holds : E04_58 := by
  unfold E04_58
  exact ⟨(by unfold E04_58_c1; exact @Lex.Migrate.CorporationsIIW.nonprofitMandate_not_justified_reach), (by unfold E04_58_c2; exact @Lex.CorporationsII.fp_beats_np), (by unfold E04_58_c3; exact @Lex.CorporationsII.hansmann_example)⟩

def E04_59_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (L : C.State → ℝ) (unver : C.State → ι → Prop), (C.Alloc G lX I base v fun x x_1 => False) → C.Alloc G lE I base v unver → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 1 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), C.lossOf G lX lE s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ Lex.Migrate.ReachA.allocGain I v (fun x x_1 => False) unver s) → (∃ s, (lam - 1) * L s < Lex.Migrate.ReachA.allocGain I v (fun x x_1 => False) unver s) → ¬C.Justified lX

def E04_59_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law), Lex.CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lA

def E04_59_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law),
    Lex.CorporationsII.Menu C lA lB lM →
      (∃ s b, C.welfare lB s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lB

def E04_59 : Prop :=
  E04_59_c1 ∧ E04_59_c2 ∧ E04_59_c3

theorem E04_59_holds : E04_59 := by
  unfold E04_59
  exact ⟨(by unfold E04_59_c1; exact @Lex.Migrate.CorporationsIIW.nonprofitBan_not_justified_reach), (by unfold E04_59_c2; exact @Lex.CorporationsII.Menu.not_justified_left), (by unfold E04_59_c3; exact @Lex.CorporationsII.Menu.not_justified_right)⟩

def E04_60_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (L : C.State → ℝ) (passes : C.State → ι → Prop), (C.Alloc G lX I base v fun x x_1 => True) → C.Alloc G lE I base v passes → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 1 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), C.lossOf G lX lE s ≤ L s) → (∀ (s : C.State), (lam - 1) * L s ≤ Lex.Migrate.ReachA.allocGain I v (fun x x_1 => True) passes s) → (∃ s, (lam - 1) * L s < Lex.Migrate.ReachA.allocGain I v (fun x x_1 => True) passes s) → ¬C.Justified lX

def E04_60_c2 : Prop :=
  ∀ (A : Type) (RO : A → ℝ) (F θ w : ℝ), 0 < θ → ∀ (a : A), Lex.Maximizes (fun b => w + θ * RO b) a ↔ Lex.Maximizes (fun b => RO b + F) a

def E04_60_c3 : Prop :=
  Lex.Maximizes (fun b => if b = Bool.true then 1 else 0) Bool.true ∧ ¬Lex.Maximizes (fun b => (if b = Bool.true then 1 else 0) + if b = Bool.true then 0 else 5) Bool.true

def E04_60_c4 : Prop :=
  ∀ (wO wW : ℝ),
    0 < wO →
      0 < wW →
        ((∀ (RO RW : Bool → ℝ) (a : Bool),
            Lex.Maximizes (fun b => wO * RO b + wW * RW b) a → Lex.Maximizes (fun b => RO b + RW b) a) ↔
          wO = wW)

def E04_60_c5 : Prop :=
  ∀ (ι : Type) [inst : DecidableEq ι] (J : Finset ι) (n : ι → ℝ) (κ : ℝ),
    0 < κ →
      ∀ (d d' : ι),
        d ∈ J → d' ∈ J → (Lex.CorporationsII.optOut J n κ d ≤ Lex.CorporationsII.optOut J n κ d' ↔ n d' ≤ n d)

def E04_60 : Prop :=
  E04_60_c1 ∧ E04_60_c2 ∧ E04_60_c3 ∧ E04_60_c4 ∧ E04_60_c5

theorem E04_60_holds : E04_60 := by
  unfold E04_60
  exact ⟨(by unfold E04_60_c1; exact @Lex.Migrate.CorporationsIIW.codeterminationMandate_not_justified_reach), (by unfold E04_60_c2; exact @Lex.CorporationsII.contract_protection_efficient), (by unfold E04_60_c3; exact @Lex.CorporationsII.owner_control_can_waste), (by unfold E04_60_c4; exact @Lex.CorporationsII.weights_efficient_iff), (by unfold E04_60_c5; exact @Lex.CorporationsII.majoritarian_default_iff)⟩

def E04_61_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X), Lex.Corporations.EfficientCare c q h xs → ¬Lex.Corporations.EfficientCare c q h xA → ∀ (lL lM : C.Law), Lex.Corporations.Reciprocal C G lL base (Lex.Corporations.socialCost c q h xA) → Lex.Corporations.Insured C G lM base (Lex.Corporations.socialCost c q h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b = C.welfare lL s b) → ∀ (b0 : W.Being), b0 ∈ G → C.states.Nonempty → lM ∈ C.feasible → C.Superior lM lL ∧ ¬C.Justified lL

def E04_61_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X), Lex.Corporations.EfficientCare c q h xs → ¬Lex.Corporations.EfficientCare c q h xA → ∀ (lL lM : C.Law), Lex.Corporations.Reciprocal C G lL base (Lex.Corporations.socialCost c q h xA) → Lex.Corporations.Insured C G lM base (Lex.Corporations.socialCost c q h xs) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b = C.welfare lL s b) → ∀ (b0 : W.Being), b0 ∈ G → C.states.Nonempty → lM ∈ C.feasible → C.Superior lM lL ∧ ¬C.Justified lL

def E04_61_c3 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ),
    0 < h → ∀ (xA xs : X), Lex.Minimizes c xA → Lex.Corporations.EfficientCare c q h xs → q xs ≤ q xA

def E04_61_c4 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ) (x : X),
    Lex.Minimizes (fun y => c y + q y * h) x ↔ Lex.Corporations.EfficientCare c q h x

def E04_61 : Prop :=
  E04_61_c1 ∧ E04_61_c2 ∧ E04_61_c3 ∧ E04_61_c4

theorem E04_61_holds : E04_61 := by
  unfold E04_61
  exact ⟨(by unfold E04_61_c1; exact @Lex.CorporationsII.unattachedProgram_not_justified), (by unfold E04_61_c2; exact @Lex.Corporations.tortShield_not_justified), (by unfold E04_61_c3; exact @Lex.CorporationsII.unattached_more_risk), (by unfold E04_61_c4; exact @Lex.CorporationsII.attached_efficient_iff)⟩

def E04_62_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι)
    (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (go : C.State → ι → Prop),
    C.Alloc G lX I base v go →
      (C.Alloc G lE I base v fun s i => 0 < v s i) →
        (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) →
          C.CostlyTransfers G lam →
            0 ≤ lam →
              lE ∈ C.feasible →
                (∀ (s : C.State),
                    (lam - 1) * C.lossOf G lX lE s ≤
                      ∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i) -
                        ∑ i ∈ I, Lex.Contract.gated (go s i) (v s i)) →
                  (∃ s,
                      (lam - 1) * C.lossOf G lX lE s <
                        ∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i) -
                          ∑ i ∈ I, Lex.Contract.gated (go s i) (v s i)) →
                    ¬C.Justified lX

def E04_62_c2 : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (E Lx : ℝ), 0 < Lex.CorporationsIII.mgrGain α 0 E Lx ↔ 0 < E

def E04_62_c3 : Prop :=
  ∀ (α κ Lx : ℝ), 0 < α → 0 < κ → 0 < Lx → ∃ E, 0 < E ∧ Lex.CorporationsIII.mgrGain α κ E Lx < 0

def E04_62_c4 : Prop :=
  ∀ (e r e' : ℝ), e * r < (1 - e) * e' → Lex.CorporationsIII.reviewGain e r e' < 0

def E04_62_c5 : Prop :=
  ∀ (e r : ℝ), 0 ≤ e → 0 ≤ r → 0 ≤ Lex.CorporationsIII.reviewGain e r 0

def E04_62_c6 : Prop :=
  Lex.CorporationsIII.mgrGain (1 / 10) (1 / 5) 1 1 < 0 ∧ 0 < Lex.CorporationsIII.mgrGain (1 / 10) 0 1 1

def E04_62 : Prop :=
  E04_62_c1 ∧ E04_62_c2 ∧ E04_62_c3 ∧ E04_62_c4 ∧ E04_62_c5 ∧ E04_62_c6

theorem E04_62_holds : E04_62 := by
  unfold E04_62
  exact ⟨(by unfold E04_62_c1; exact @Lex.Migrate.CorporationsIIIW.outcomeLiability_not_justified_W), (by unfold E04_62_c2; exact @Lex.CorporationsIII.bjr_aligned), (by unfold E04_62_c3; exact @Lex.CorporationsIII.liability_overcautious), (by unfold E04_62_c4; exact @Lex.CorporationsIII.hindsight_review_harms), (by unfold E04_62_c5; exact @Lex.CorporationsIII.process_review_gain), (by unfold E04_62_c6; exact @Lex.CorporationsIII.Models.care_example)⟩

def E04_63_c1 : Prop :=
  ∀ (α κ : ℝ), 0 < α → 0 ≤ κ → ((∀ (E Lx : ℝ), 0 ≤ Lx → (0 < Lex.CorporationsIII.mgrGain α κ E Lx ↔ 0 < E)) ↔ κ = 0)

def E04_63_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι)
    (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (go : C.State → ι → Prop),
    C.Alloc G lX I base v go →
      (C.Alloc G lE I base v fun s i => 0 < v s i) →
        (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) →
          C.CostlyTransfers G lam →
            0 ≤ lam →
              lE ∈ C.feasible →
                (∀ (s : C.State),
                    (lam - 1) * C.lossOf G lX lE s ≤
                      ∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i) -
                        ∑ i ∈ I, Lex.Contract.gated (go s i) (v s i)) →
                  (∃ s,
                      (lam - 1) * C.lossOf G lX lE s <
                        ∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i) -
                          ∑ i ∈ I, Lex.Contract.gated (go s i) (v s i)) →
                    ¬C.Justified lX

def E04_63 : Prop :=
  E04_63_c1 ∧ E04_63_c2

theorem E04_63_holds : E04_63 := by
  unfold E04_63
  exact ⟨(by unfold E04_63_c1; exact @Lex.CorporationsIII.care_aligned_iff), (by unfold E04_63_c2; exact @Lex.Migrate.CorporationsIIIW.outcomeLiability_not_justified_W)⟩

def E04_64_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law), Lex.CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lA

def E04_64_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law),
    Lex.CorporationsII.Menu C lA lB lM →
      (∃ s b, C.welfare lB s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lB

def E04_64_c3 : Prop :=
  ∀ (α κ : ℝ), 0 < α → 0 ≤ κ → ((∀ (E Lx : ℝ), 0 ≤ Lx → (0 < Lex.CorporationsIII.mgrGain α κ E Lx ↔ 0 < E)) ↔ κ = 0)

def E04_64 : Prop :=
  E04_64_c1 ∧ E04_64_c2 ∧ E04_64_c3

theorem E04_64_holds : E04_64 := by
  unfold E04_64
  exact ⟨(by unfold E04_64_c1; exact @Lex.CorporationsII.Menu.not_justified_left), (by unfold E04_64_c2; exact @Lex.CorporationsII.Menu.not_justified_right), (by unfold E04_64_c3; exact @Lex.CorporationsIII.care_aligned_iff)⟩

def E04_65_c1 : Prop :=
  ∀ (g q f ι D : ℝ), 0 < D → ((∀ (d : ℝ), 0 ≤ d → d ≤ D → Lex.Corporations.divert g (q * (1 - ι)) f d ≤ Lex.Corporations.divert g (q * (1 - ι)) f 0) ↔ g ≤ q * (1 - ι) * (1 + f))

def E04_65_c2 : Prop :=
  ∀ (g q f D : ℝ), 0 < g → 0 < D → ¬∀ (d : ℝ), 0 ≤ d → d ≤ D → Lex.Corporations.divert g (q * (1 - 1)) f d ≤ Lex.Corporations.divert g (q * (1 - 1)) f 0

def E04_65 : Prop :=
  E04_65_c1 ∧ E04_65_c2

theorem E04_65_holds : E04_65 := by
  unfold E04_65
  exact ⟨(by unfold E04_65_c1; exact @Lex.CorporationsIII.insured_diversion_iff), (by unfold E04_65_c2; exact @Lex.CorporationsIII.fully_insured_undeterred)⟩

def E04_66_c1 : Prop :=
  ∀ (κ : Type) (J : Finset κ), J.Nonempty → ∀ (x θ : κ → ℝ), (∀ i ∈ J, 0 < x i) → (∀ i ∈ J, 0 < θ i) → ∀ (q Δ : ℝ), 0 ≤ q → q < 1 → (q * ∑ i ∈ J, x i < ∑ i ∈ J with 0 < θ i * Δ, x i ↔ 0 < Δ)

def E04_66_c2 : Prop :=
  ∀ (c c' lam q f : ℝ), c ≤ c' → 1 - lam - c ≤ q * (1 + f) → 1 - lam - c' ≤ q * (1 + f)

def E04_66_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lA lB lM : C.Law), Lex.CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) → lM ∈ C.feasible → ¬C.Justified lA

def E04_66 : Prop :=
  E04_66_c1 ∧ E04_66_c2 ∧ E04_66_c3

theorem E04_66_holds : E04_66 := by
  unfold E04_66
  exact ⟨(by unfold E04_66_c1; exact @Lex.Corporations.disinterested_adopts_iff), (by unfold E04_66_c2; exact @Lex.CorporationsIII.wedge_needs_more), (by unfold E04_66_c3; exact @Lex.CorporationsII.Menu.not_justified_left)⟩

def E04_67_c1 : Prop :=
  ∀ (θ Δ c : ℝ), 0 < θ * Δ - c ↔ c < θ * Δ

def E04_67_c2 : Prop :=
  ∀ (θ c : ℝ), 0 < θ → θ < 1 → 0 < c → ∃ Δ, c < Δ ∧ θ * Δ - c ≤ 0

def E04_67_c3 : Prop :=
  ∀ (θ Δ c : ℝ), 0 < θ → 0 < c → (0 < Lex.CorporationsIII.reimbursedPay θ Δ c ↔ 0 < Δ)

def E04_67 : Prop :=
  E04_67_c1 ∧ E04_67_c2 ∧ E04_67_c3

theorem E04_67_holds : E04_67 := by
  unfold E04_67
  exact ⟨(by unfold E04_67_c1; exact @Lex.CorporationsIII.contest_run_iff), (by unfold E04_67_c2; exact @Lex.CorporationsIII.contest_underprovided), (by unfold E04_67_c3; exact @Lex.CorporationsIII.reimbursed_run_iff)⟩

def E04_68_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (go ok : C.State → ι → Prop), C.Alloc G lX I base v go → C.Alloc G lE I base v ok → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 0 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (go s i) (v s i))) → (∃ s, (lam - 1) * C.lossOf G lX lE s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (go s i) (v s i))) → ¬C.Justified lX

def E04_68_c2 : Prop :=
  ∀ (cf cr : ℝ), (∃ S ≤ cr, cf < S) ↔ cf < cr

def E04_68_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (go ok : C.State → ι → Prop), C.Alloc G lX I base v go → C.Alloc G lE I base v ok → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 0 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (go s i) (v s i))) → (∃ s, (lam - 1) * C.lossOf G lX lE s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (go s i) (v s i))) → ¬C.Justified lX

def E04_68_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being),
    W.actor b →
      C.selfish s b →
        ∀ (sue drop : C.Action) (x L : ℝ),
          C.payoffIf l s b sue = x - L → C.payoffIf l s b drop = x → 0 < L → C.act l s b ≠ sue

def E04_68 : Prop :=
  E04_68_c1 ∧ E04_68_c2 ∧ E04_68_c3 ∧ E04_68_c4

theorem E04_68_holds : E04_68 := by
  unfold E04_68
  exact ⟨(by unfold E04_68_c1; exact @Lex.Migrate.CorporationsIIIW.anyHolder_not_justified_W), (by unfold E04_68_c2; exact @Lex.Litigation.nuisance_pays_iff), (by unfold E04_68_c3; exact @Lex.Migrate.CorporationsIIIW.boardAlways_not_justified_W), (by unfold E04_68_c4; exact @Lex.CorporationsIII.selfish_board_drops)⟩

def E04_69_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (ok : C.State → ι → Prop), (C.Alloc G lX I base v fun x x_1 => False) → C.Alloc G lE I base v ok → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 0 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated False (v s i))) → (∃ s, (lam - 1) * C.lossOf G lX lE s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated False (v s i))) → ¬C.Justified lX

def E04_69_c2 : Prop :=
  ∀ (θ V V' P : ℝ), (1 - θ) * V ≤ P → θ * V < V' - P → V < V'

def E04_69_c3 : Prop :=
  ∀ (θ V V' : ℝ), V < V' → θ * V < V' - (1 - θ) * V

def E04_69_c4 : Prop :=
  ∀ (θ V P : ℝ), P < (1 - θ) * V → ∃ V' < V, θ * V < V' - P

def E04_69 : Prop :=
  E04_69_c1 ∧ E04_69_c2 ∧ E04_69_c3 ∧ E04_69_c4

theorem E04_69_holds : E04_69 := by
  unfold E04_69
  exact ⟨(by unfold E04_69_c1; exact @Lex.Migrate.CorporationsIIIW.freezeoutBan_not_justified_W), (by unfold E04_69_c2; exact @Lex.CorporationsIII.fairPrice_only_efficient), (by unfold E04_69_c3; exact @Lex.CorporationsIII.fairPrice_allows_efficient), (by unfold E04_69_c4; exact @Lex.CorporationsIII.unfair_price_waste)⟩

def E04_70_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (v : C.State → ι → ℝ) (lam : ℝ) (go ok : C.State → ι → Prop), C.Alloc G lX I base v go → C.Alloc G lE I base v ok → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) → C.CostlyTransfers G lam → 0 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (go s i) (v s i))) → (∃ s, (lam - 1) * C.lossOf G lX lE s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (ok s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (go s i) (v s i))) → ¬C.Justified lX

def E04_70_c2 : Prop :=
  ∀ (p0 p1 B k : ℝ), p0 * B ≤ p1 * B - k ↔ k ≤ (p1 - p0) * B

def E04_70_c3 : Prop :=
  ∀ (p0 p1 k : ℝ), p0 < p1 → k ≤ (p1 - p0) * (k / (p1 - p0)) ∧ ∀ (B : ℝ), k ≤ (p1 - p0) * B → k / (p1 - p0) ≤ B

def E04_70_c4 : Prop :=
  ∀ (p0 p1 k cap : ℝ), p0 < p1 → cap < k / (p1 - p0) → (p1 - p0) * cap < k

def E04_70 : Prop :=
  E04_70_c1 ∧ E04_70_c2 ∧ E04_70_c3 ∧ E04_70_c4

theorem E04_70_holds : E04_70 := by
  unfold E04_70
  exact ⟨(by unfold E04_70_c1; exact @Lex.Migrate.CorporationsIIIW.payCap_not_justified_W), (by unfold E04_70_c2; exact @Lex.CorporationsIII.bonus_ic_iff), (by unfold E04_70_c3; exact @Lex.CorporationsIII.min_bonus), (by unfold E04_70_c4; exact @Lex.CorporationsIII.cap_blocks_effort)⟩

end Lex.Clauses.Qual.Annex
