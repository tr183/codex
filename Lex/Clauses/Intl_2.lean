import Lex.International
import Lex.CostlyTransfers
import Lex.TradeII
import Lex.CounterIntl
import Lex.Tax

open Finset Filter

namespace Lex
namespace Clauses

section I2

open Contract

variable {W : World}

def I2_1 (C : Contract W) (V : Levels C) : Prop :=
  ∀ (l : C.Law), C.SubsidiaryCapable V.move V.can l →
    (∀ (t : C.Task) (G : Set W.Being), G ⊆ C.affected t → G ⊆ C.scope (C.assigned l t)) ∧
      ∀ (t : C.Task) (j : C.Level), C.Capable V.move V.can j t → ¬ C.smaller j (C.assigned l t)

theorem I2_1_iff (C : Contract W) (V : Levels C) : I2_1 C V ↔ True :=
  iff_true_intro fun _ hP4 => ⟨fun _ _ ht => International.planetary_of_global_v2 V hP4 ht,
    fun _ _ hj => International.not_above_capable V hP4 hj⟩

def I2_2 (C : Contract W) (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (E : International.Economy ι) (pol : W.Being → Option ι) (lN lT : C.Law),
    International.ClimateLaws C E pol lN lT → (∃ i, E.n i * E.β i < E.B) → (∃ b i, pol b = some i) →
    Nonempty C.State → lT ∈ C.feasible → ¬ C.Justified lN

theorem I2_2_iff (C : Contract W) (ι : Type) [Fintype ι] [Nonempty ι] : I2_2 C ι ↔ True :=
  iff_true_intro fun _ _ _ _ h hs hb hst hT => h.not_justified hs hb hst hT

def I2_3 {ι : Type} [Fintype ι] (E : International.Economy ι) : Prop :=
  ∑ i, E.n i * E.τ i = 0 ∧ ((∃ i, E.n i * E.β i < E.B) → ∀ i, E.U E.aN i < E.U E.aE i + E.τ i)

theorem I2_3_iff {ι : Type} [Fintype ι] [Nonempty ι] (E : International.Economy ι) : I2_3 E ↔ True :=
  iff_true_intro ⟨E.τ_balanced, fun h i => E.τ_gain h i⟩

def I2_4 (C : Contract W) (ι : Type) [Fintype ι] [Nonempty ι] : Prop :=
  ∀ (E : International.Economy ι) (pol : W.Being → Option ι)
    (lN lT lU : C.Law) (a : ι → ℝ), International.Unenforced C E pol lN lU a → International.ClimateLaws C E pol lN lT →
    (∀ s b, C.welfare lU s b = C.welfare lN s b) ∧
      ((∃ i, E.n i * E.β i < E.B) → (∃ b i, pol b = some i) → Nonempty C.State → lT ∈ C.feasible →
        ¬ C.Justified lU)

theorem I2_4_iff (C : Contract W) (ι : Type) [Fintype ι] [Nonempty ι] : I2_4 C ι ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hU hN =>
    ⟨fun s b => hU.same_as_nash hN s b, fun hs hb hst hT => hU.not_justified hN hs hb hst hT⟩

end I2

section I3

open Contract

variable {W : World}

def I3_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lR lC : C.Law) (SF : C.State → ℝ), International.TradeLaws C G lR lC SF → G.Nonempty →
    Nonempty C.State → lC ∈ C.feasible → ¬ C.Justified lR

theorem I3_2_iff (C : Contract W) : I3_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hG hst hC => h.not_justified hG hst hC

def I3_2c_before (loss gain : ℝ) : Prop := loss < gain

def I3_2c (lam loss gain : ℝ) : Prop := lam * loss < gain

theorem I3_2c_iff (lam loss gain : ℝ) : I3_2c lam loss gain ↔ lam * loss < gain := Iff.rfl

def I3_2c_fix (lam loss gain : ℝ) : Prop := lam * loss < gain

theorem I3_2c_fix_iff (lam loss gain : ℝ) : I3_2c_fix lam loss gain ↔ lam * loss < gain := Iff.rfl

theorem I3_2c_fix_void {C : Contract W} {G : Finset W.Being} {lam : ℝ} {l l' : C.Law} [Nonempty C.State]
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (h : ∀ s, I3_2c_fix lam (lossOf C G l l' s) (gainOf C G l l' s)) : ¬ C.Justified l :=
  not_justified_of_costly hT hlam hl' hout (fun s => (h s).le)
    ⟨Classical.arbitrary C.State, h _⟩

theorem I3_2c_gap (lam : ℝ) :
    (∀ loss gain : ℝ, 0 ≤ loss → (I3_2c_before loss gain ↔ I3_2c_fix lam loss gain)) ↔ lam = 1 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := (h 1 ((1 + lam) / 2) zero_le_one).2 (by unfold I3_2c_fix; linarith)
      unfold I3_2c_before at this; linarith
    · have := (h 1 ((1 + lam) / 2) zero_le_one).1 (by unfold I3_2c_before; linarith)
      unfold I3_2c_fix at this; linarith
  · rintro rfl loss gain _
    unfold I3_2c_before I3_2c_fix; rw [one_mul]

def I3_3 : Prop :=
  ∀ (α : Type) (G : Finset α) (wR : α → ℝ) (SF : ℝ), G.Nonempty → ∑ b ∈ G, wR b < SF →
    ∑ b ∈ G, (wR b + (SF - ∑ c ∈ G, wR c) / G.card) = SF ∧
      ∀ b ∈ G, wR b < wR b + (SF - ∑ c ∈ G, wR c) / G.card

theorem I3_3_iff : I3_3 ↔ True :=
  iff_true_intro fun _ _ wR _ hG h => International.compensation hG wR h

def I3_4 : Prop := ∀ a e t : ℝ, 0 < e → CounterIntl.totalT a e t < CounterIntl.totalC a e e

theorem I3_4_iff : I3_4 ↔ True :=
  iff_true_intro fun _ _ t he => CounterIntl.charge_beats_tariff he t

def I3_5 (J : Type) [Fintype J] [Nonempty J] : Prop :=
  ∀ a κ β ν tC : ℝ, 0 < κ → 1 < ν → Tax.tNash J κ β ν < tC →
    ∀ i : J, Tax.Wj a κ β ν (fun _ => Tax.tNash J κ β ν) i < Tax.Wj a κ β ν (fun _ => tC) i

theorem I3_5_iff (J : Type) [Fintype J] [Nonempty J] : I3_5 J ↔ True :=
  iff_true_intro fun _ _ _ _ _ hκ hν ht i => Tax.coordinated_beats_race hκ hν ht i

def I3_6_fix (lam a t : ℝ) : Prop :=
  (lam - 1) * (TradeII.homeSurplus a t - TradeII.homeSurplus a 0) < t ^ 2 / 4

theorem I3_6_fix_iff (lam a t : ℝ) :
    I3_6_fix lam a t ↔ (lam - 1) * (TradeII.homeSurplus a t - TradeII.homeSurplus a 0) <
      TradeII.worldSurplus a 0 - TradeII.worldSurplus a t := by
  rw [TradeII.world_loss a t]; unfold I3_6_fix; constructor <;> intro h <;> linarith

def I3_6 (lam G L : ℝ) : Prop := lam * L < G

theorem I3_6_iff (lam a t : ℝ) :
    I3_6 lam (TradeII.foreignSurplus a 0 - TradeII.foreignSurplus a t)
      (TradeII.homeSurplus a t - TradeII.homeSurplus a 0) ↔
      (lam - 1) * (TradeII.homeSurplus a t - TradeII.homeSurplus a 0) <
        TradeII.worldSurplus a 0 - TradeII.worldSurplus a t := by
  rw [← I3_6_fix_iff]
  have h := TradeII.loss_exceeds_gain a t
  unfold I3_6 I3_6_fix
  constructor <;> intro h' <;> nlinarith

theorem I3_6_apart {lam a t : ℝ} (ht : 0 < t) (hta : t < a) :
    I3_6 lam ((TradeII.imports a 0 ^ 2 / 2 - TradeII.imports a t ^ 2 / 2) +
        (TradeII.foreignSurplus a 0 - TradeII.foreignSurplus a t)) (t * TradeII.imports a t) ↔
      lam < (2 * a - t) / (2 * (a - t)) := by
  have h2 : (0 : ℝ) < 2 * (a - t) := by linarith
  rw [lt_div_iff₀ h2]
  unfold I3_6 TradeII.imports TradeII.foreignSurplus
  have e1 : lam * (t * ((a - t) / 2)) = t / 4 * (lam * (2 * (a - t))) := by ring
  have e2 : ((a - 0) / 2) ^ 2 / 2 - ((a - t) / 2) ^ 2 / 2 + ((a - 0) ^ 2 / 8 - (a - t) ^ 2 / 8) =
      t / 4 * (2 * a - t) := by ring
  rw [e1, e2]
  exact mul_lt_mul_iff_of_pos_left (by linarith)

theorem I3_6_apart_optimal {lam a : ℝ} (ha : 0 < a) :
    I3_6 lam ((TradeII.imports a 0 ^ 2 / 2 - TradeII.imports a (a / 3) ^ 2 / 2) +
        (TradeII.foreignSurplus a 0 - TradeII.foreignSurplus a (a / 3))) (a / 3 * TradeII.imports a (a / 3)) ↔
      lam < 5 / 4 := by
  rw [I3_6_apart (by linarith) (by linarith)]
  have : (2 * a - a / 3) / (2 * (a - a / 3)) = 5 / 4 := by
    rw [div_eq_div_iff (by linarith) (by norm_num)]; ring
  rw [this]

example : (6 / 5 : ℝ) < (2 * 3 - 1) / (2 * (3 - 1)) ∧ ¬ (3 / 2 : ℝ) < (2 * 3 - 1) / (2 * (3 - 1)) := by norm_num

theorem I3_6_gap {lam a : ℝ} (ha : 0 < a) : I3_6_fix lam a (a / 3) ↔ lam < 5 / 3 := by
  have e : TradeII.homeSurplus a (a / 3) - TradeII.homeSurplus a 0 = a ^ 2 / 24 := by
    unfold TradeII.homeSurplus; ring
  unfold I3_6_fix
  rw [e]
  have ha2 : 0 < a ^ 2 := by positivity
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) ha2.le]
  · intro h
    nlinarith [mul_pos (sub_pos.2 h) ha2]

def I3_7 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lN lB : C.Law) (κ : C.State → ℝ) (a t : ℝ), SharesGain C G lN lB →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b) →
    (∀ s, total C G lN s = κ s + (TradeII.payoff a t t + TradeII.payoff a t t)) →
    (∀ s, total C G lB s = κ s + (TradeII.payoff a 0 0 + TradeII.payoff a 0 0)) → t ≠ 0 → ¬ C.Justified lN

theorem I3_7_iff (C : Contract W) [Nonempty C.State] : I3_7 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS ho hN hB ht => TradeII.nashTariffs_not_justified_of_sharesGain hS ho hN hB ht

end I3

end Clauses
end Lex
