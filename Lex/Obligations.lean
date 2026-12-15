import Lex.ContractsII
import Lex.CriminalGeneral
import Lex.SharesGain

open Finset Filter

namespace Lex.Obligations

open Contract (not_justified_of_superior superior_of_paretoBetter not_justified_of_better exists_bad superior_irrefl
  superior_asymm Transfers JointCost paretoBetter_of_pair)
open Torts (bearerCost bearerCost_le)

section AgencyClean

theorem cheaper_avoider {kP kT q L η : ℝ} (hqL : 0 ≤ q * L) :
    bearerCost (min kP kT) q L η ≤ bearerCost kP q L η ∧ bearerCost (min kP kT) q L η ≤ bearerCost kT q L η :=
  ⟨bearerCost_le (min_le_left _ _) le_rfl hqL, bearerCost_le (min_le_right _ _) le_rfl hqL⟩

theorem agent_avoids_free {kT q L η : ℝ} (hkT : 0 ≤ kT) (hq : 0 ≤ q * L * (1 + η)) :
    bearerCost 0 q L η = 0 ∧ bearerCost 0 q L η ≤ bearerCost kT q L η := by
  unfold bearerCost
  rw [min_eq_left hq]
  exact ⟨rfl, le_min hkT hq⟩

def tpExpect (m E D : ℝ) : ℝ := (1 - m) * E + m * D

theorem expectation_whole (m E : ℝ) : tpExpect m E E = E := by
  unfold tpExpect
  ring

theorem reliance_short {m E D : ℝ} (hm : 0 < m) (hD : D < E) : tpExpect m E D < E := by
  unfold tpExpect
  nlinarith

theorem check_pays_iff {m E D k : ℝ} : tpExpect m E D < E - k ↔ k < m * (E - D) := by
  unfold tpExpect
  constructor <;> intro h <;> nlinarith

theorem no_check_under_expectation {m E k : ℝ} (hk : 0 ≤ k) : ¬ tpExpect m E E < E - k := by
  rw [expectation_whole]
  linarith

end AgencyClean

section Fiduciary

theorem fiduciary_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

theorem disgorgement_only_iff {g q D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q 0 d ≤ Corporations.divert g q 0 0) ↔ g ≤ q := by
  rw [Corporations.divert_deterred_iff hD]
  simp

theorem least_fine_iff {g q f : ℝ} (hq : 0 < q) : g ≤ q * (1 + f) ↔ g / q - 1 ≤ f := by
  have e : g / q - 1 ≤ f ↔ g / q ≤ 1 + f := by constructor <;> intro h <;> linarith
  rw [e, div_le_iff₀ hq, mul_comm]

end Fiduciary

section AgencyVeil

variable {W : World} {C : Contract W}

theorem cheaper_bearer_not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lE lB : C.Law}
    {κ : C.State → ℝ} {cE cB : ℝ} (h : Contract.JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB))
    (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lE lB) (hlt : cB < cE) (s₀ : C.State) : ¬ C.Justified lE :=
  h.not_justified_of_sharesGain hxy hS ⟨s₀, hlt⟩

theorem cheaper_bearer_not_justified [DecidableEq W.Being] {x y : W.Being} {lE lB : C.Law} {κ : C.State → ℝ}
    {cE cB : ℝ} (h : JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB)) (hxy : x ≠ y)
    (hT : Transfers C {x, y}) (hf : lB ∈ C.feasible) (hlt : cB < cE) (s₀ : C.State) : ¬ C.Justified lE :=
  cheaper_bearer_not_justified_of_sharesGain h hxy (hT.sharesGain hf fun s => by
      unfold Contract.total; rw [Finset.sum_pair hxy, Finset.sum_pair hxy, h.pair, h.pair']; linarith) hlt s₀

end AgencyVeil

section BothSides

variable {W : World} {C : Contract W}

structure BothSides (C : Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ) : Prop where
  winner : ∀ s, C.welfare lC s x = C.welfare lI s x - t s
  loser : ∀ s, C.welfare lC s y = C.welfare lI s y + t s
  nonneg : ∀ s, 0 ≤ t s
  means : ∀ s, C.welfare lI s y ≤ C.welfare lI s x - t s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lI s b ≤ C.welfare lC s b
  collusion : ∀ s, 0 < t s → C.bad s a₁ ∧ C.bad s a₂
  bites : ∀ s, C.bad s a₁ → C.bad s a₂ → 0 < t s ∧ C.welfare lI s y + t s ≤ C.welfare lI s x - t s

variable {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}

theorem BothSides.superior_of_together (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (ha : W.actor a₁) (htog : ∀ s, C.bad s a₁ → C.bad s a₂) : C.Superior lC lI := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) ha
  exact Contract.transfer_superior hxy hch h.winner h.loser h.nonneg h.means h.rest ⟨s, h.bites s hs (htog s hs)⟩

theorem BothSides.copies_superior (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hL : Corporations.LineageControl C) (hlin : W.lineage a₁ = W.lineage a₂) (ha : W.actor a₁) :
    C.Superior lC lI :=
  h.superior_of_together hxy hch ha fun s hs => (hL.together s a₁ a₂ hlin).1 hs

theorem BothSides.control_superior (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hL : Corporations.LineageControl C) (K : Control C)
    (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b))) (hS : K.Same a₁ a₂) (ha : W.actor a₁) :
    C.Superior lC lI :=
  h.superior_of_together hxy hch ha fun s hs => (Corporations.LineageControl.same_bad hL K hown hS s).1 hs

theorem BothSides.copies_not_justified (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hL : Corporations.LineageControl C) (hlin : W.lineage a₁ = W.lineage a₂)
    (ha : W.actor a₁) (hf : lC ∈ C.feasible) : ¬ C.Justified lI :=
  not_justified_of_superior hf (h.copies_superior hxy hch hL hlin ha)

theorem BothSides.no_transfer (h : BothSides C a₁ a₂ x y lI lC t) (hno : ∀ s, ¬ (C.bad s a₁ ∧ C.bad s a₂))
    (s : C.State) : C.welfare lC s x = C.welfare lI s x ∧ C.welfare lC s y = C.welfare lI s y := by
  have ht : t s = 0 := by
    rcases (h.nonneg s).lt_or_eq with hp | he
    · exact absurd (h.collusion s hp) (hno s)
    · exact he.symm
  exact ⟨by rw [h.winner, ht, sub_zero], by rw [h.loser, ht, add_zero]⟩

end BothSides

section Enrichment

variable {W : World} {C : Contract W}

structure MistakenPayment (C : Contract W) (F : Windfalls C) (x y : W.Being) (lN lR : C.Law) (t : C.State → ℝ) :
    Prop where
  payer : ∀ s, C.welfare lR s x = C.welfare lN s x + t s
  nonneg : ∀ s, 0 ≤ t s
  gets : ∀ s, F.gets lN s y = F.gets lR s y + t s
  unentitled : ∀ s, F.windfall lN s y = F.windfall lR s y + t s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lR s b
  occurs : ∃ s, 0 < t s

variable {F : Windfalls C} {x y : W.Being} {lN lR : C.Law} {t : C.State → ℝ}

theorem MistakenPayment.payee_eq (h : MistakenPayment C F x y lN lR t) (s : C.State) :
    C.welfare lN s y = C.welfare lR s y := by
  rw [F.welfare_eq, F.welfare_eq, h.gets, h.unentitled]
  ring

theorem MistakenPayment.paretoBetter (h : MistakenPayment C F x y lN lR t) : C.ParetoBetter lR lN :=
  paretoBetter_of_pair (fun s => by rw [h.payer]; linarith [h.nonneg s]) (fun s => (h.payee_eq s).le) h.rest
    (h.occurs.imp fun s hs => Or.inl (by rw [h.payer]; linarith))

theorem MistakenPayment.superior (h : MistakenPayment C F x y lN lR t) : C.Superior lR lN :=
  superior_of_paretoBetter h.paretoBetter

theorem MistakenPayment.not_justified (h : MistakenPayment C F x y lN lR t) (hf : lR ∈ C.feasible) :
    ¬ C.Justified lN :=
  not_justified_of_superior hf h.superior

theorem change_of_position {base t d : ℝ} (hd : 0 < d) :
    base + t - d - (t - d) = base ∧ base + t - d - t < base :=
  ⟨by ring, by linarith⟩

end Enrichment

section Unrequested

noncomputable def claimSurplus (v c m : ℝ) : ℝ := if c ≤ m then v - c else 0

noncomputable def contractSurplus (v c : ℝ) : ℝ := max (v - c) 0

theorem claim_le_contract (v c m : ℝ) : claimSurplus v c m ≤ contractSurplus v c := by
  unfold claimSurplus contractSurplus
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem claim_forces_loss {v c m : ℝ} (hvc : v < c) (hcm : c ≤ m) : claimSurplus v c m < contractSurplus v c := by
  unfold claimSurplus contractSurplus
  rw [ite_eq_left hcm, max_eq_right (by linarith)]
  linarith

theorem emergency_claim_gains {v c m : ℝ} (hcm : c ≤ m) (hcv : c < v) : 0 < claimSurplus v c m := by
  unfold claimSurplus
  rw [ite_eq_left hcm]
  linarith

theorem emergency_needs_interest {v c m : ℝ} (hcm : c ≤ m) (hvc : v < c) : claimSurplus v c m < 0 := by
  unfold claimSurplus
  rw [ite_eq_left hcm]
  linarith

noncomputable def interestSurplus (v c m : ℝ) : ℝ := if c ≤ m ∧ c ≤ v then v - c else 0

theorem interest_ge_claim (v c m : ℝ) : 0 ≤ interestSurplus v c m ∧ claimSurplus v c m ≤ interestSurplus v c m := by
  unfold interestSurplus claimSurplus
  constructor
  · split_ifs with h
    · linarith [h.2]
    · exact le_rfl
  · by_cases h1 : c ≤ m
    · by_cases h2 : c ≤ v
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right fun h => h2 h.2]
        linarith
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]

theorem interest_efficient {v c m : ℝ} (hcm : c ≤ m) : interestSurplus v c m = contractSurplus v c := by
  unfold interestSurplus contractSurplus
  by_cases h : c ≤ v
  · rw [ite_eq_left ⟨hcm, h⟩, max_eq_left (by linarith)]
  · rw [ite_eq_right fun h' => h h'.2, max_eq_right (by linarith)]

variable {W : World} {C : Contract W}

theorem unrequested_not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lC lN : C.Law} {v c m : ℝ}
    (h : JointCost C x y lC lN (fun _ => 0) (fun _ => - claimSurplus v c m) (fun _ => - contractSurplus v c))
    (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lC lN) (hvc : v < c) (hcm : c ≤ m) (s₀ : C.State) :
    ¬ C.Justified lC :=
  h.not_justified_of_sharesGain hxy hS ⟨s₀, neg_lt_neg (claim_forces_loss hvc hcm)⟩

theorem unrequested_not_justified [DecidableEq W.Being] {x y : W.Being} {lC lN : C.Law} {v c m : ℝ}
    (h : JointCost C x y lC lN (fun _ => 0) (fun _ => - claimSurplus v c m) (fun _ => - contractSurplus v c))
    (hxy : x ≠ y) (hT : Transfers C {x, y}) (hf : lN ∈ C.feasible) (hvc : v < c) (hcm : c ≤ m) (s₀ : C.State) :
    ¬ C.Justified lC :=
  unrequested_not_justified_of_sharesGain h hxy (hT.sharesGain hf fun s => by
      unfold Contract.total; rw [Finset.sum_pair hxy, Finset.sum_pair hxy, h.pair, h.pair']
      linarith [claim_le_contract v c m]) hvc hcm s₀

end Unrequested

section Rescue

variable {W : World} {C : Contract W}

theorem easy_rescue {lN lD : C.Law} {x y : W.Being} (h : CriminalGeneral.EasyRescue C lN lD x y)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.noDuty_not_justified hD⟩

theorem forced_rescue_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {z : W.Liberty} (hz : ¬ C.free l b z) (hf : lift l b z ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C compt l (lift l b z) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  Lineages.ban_fails hz hf hp

end Rescue

section Salvage

def Attempts (π R c : ℝ) : Prop := c ≤ π * R

theorem attempts_iff {π R c : ℝ} (hπ : 0 < π) : Attempts π R c ↔ c / π ≤ R := by
  unfold Attempts
  rw [div_le_iff₀ hπ, mul_comm]

theorem value_reward_efficient {π H c : ℝ} : Attempts π H c ↔ c ≤ π * H := Iff.rfl

theorem reward_both_gain {π R c H : ℝ} (hπ : 0 ≤ π) (hatt : Attempts π R c) (hRH : R ≤ H) :
    0 ≤ π * R - c ∧ 0 ≤ π * (H - R) :=
  ⟨by unfold Attempts at hatt; linarith, mul_nonneg hπ (by linarith)⟩

theorem least_reward_within_cap {π c H : ℝ} (hπ : 0 < π) (heff : c ≤ π * H) : c / π ≤ H :=
  (attempts_iff hπ).1 heff

end Salvage

section SalvageVeil

variable {W : World} {C : Contract W}

structure RewardedRescue (C : Contract W) (r v : W.Being) (lN lR : C.Law) : Prop where
  rescuer : ∀ s, C.welfare lN s r ≤ C.welfare lR s r
  victim : ∀ s, C.welfare lN s v ≤ C.welfare lR s v
  rest : ∀ s b, b ≠ r → b ≠ v → C.welfare lN s b ≤ C.welfare lR s b
  saves : ∃ s, C.welfare lN s v < C.welfare lR s v

variable {r v : W.Being} {lN lR : C.Law}

theorem RewardedRescue.paretoBetter (h : RewardedRescue C r v lN lR) : C.ParetoBetter lR lN :=
  paretoBetter_of_pair h.rescuer h.victim h.rest (h.saves.imp fun _ hs => Or.inr hs)

theorem RewardedRescue.superior (h : RewardedRescue C r v lN lR) : C.Superior lR lN :=
  superior_of_paretoBetter h.paretoBetter

theorem RewardedRescue.not_justified (h : RewardedRescue C r v lN lR) (hf : lR ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf h.superior

structure Reimbursement (C : Contract W) (r v : W.Being) (lN lE : C.Law) (e : C.State → ℝ) : Prop where
  rescuer : ∀ s, C.welfare lE s r = C.welfare lN s r + e s
  victim : ∀ s, C.welfare lE s v = C.welfare lN s v - e s
  nonneg : ∀ s, 0 ≤ e s
  means : ∀ s, C.welfare lN s r ≤ C.welfare lN s v - e s
  rest : ∀ s b, b ≠ v → b ≠ r → C.welfare lN s b ≤ C.welfare lE s b
  occurs : ∃ s, 0 < e s ∧ C.welfare lN s r + e s ≤ C.welfare lN s v - e s

theorem Reimbursement.superior {lE : C.Law} {e : C.State → ℝ} (h : Reimbursement C r v lN lE e) (hvr : v ≠ r)
    (hch : C.chance v = C.chance r) : C.Superior lE lN :=
  Contract.transfer_superior hvr hch h.victim h.rescuer h.nonneg h.means h.rest h.occurs

theorem Reimbursement.not_justified {lE : C.Law} {e : C.State → ℝ} (h : Reimbursement C r v lN lE e) (hvr : v ≠ r)
    (hch : C.chance v = C.chance r) (hf : lE ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf (h.superior hvr hch)

theorem reimbursed_sanction {c e p : ℝ} (hp : 0 < p) (he : 0 ≤ e) : (c - e) / p ≤ c / p :=
  CriminalGeneral.least_rescue_mono hp (by linarith)

theorem fully_reimbursed {c p S : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) : CriminalGeneral.Rescues (c - c) p S := by
  show c - c ≤ p * S
  rw [sub_self]
  exact mul_nonneg hp hS

end SalvageVeil

namespace Models

open Worlds.Kinds (B worldK mkF mkF_badMinority mkP mkP_transfers pW mk_badMinority)

noncomputable def aBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 4 else if b = 1 then 3 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 4 else 0

theorem authority_model :
    JointCost (mkP aBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) ∧
      ¬ (mkP aBase).Justified (false, 0) ∧ BadMinority (mkP aBase) := by
  have hJ : JointCost (mkP aBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW aBase (false, 0) s 0 + pW aBase (false, 0) s 1 = 10 - 3
      norm_num [pW, aBase]
    · show pW aBase (true, 0) s 0 + pW aBase (true, 0) s 1 = 10 - 1
      norm_num [pW, aBase]
    · show pW aBase (false, 0) s b ≤ pW aBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, aBase]
  exact ⟨hJ, cheaper_bearer_not_justified hJ (by decide) (mkP_transfers aBase) (Set.mem_univ _) (by norm_num) 0,
    mk_badMinority⟩

noncomputable def gBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 3 else if b = 1 then 5 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 5 else 0

theorem ai_agent_model :
    worldK.kind 1 = .ai ∧
      JointCost (mkP gBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 2) (fun _ => 0) ∧
      ¬ (mkP gBase).Justified (false, 0) ∧ BadMinority (mkP gBase) := by
  have hJ : JointCost (mkP gBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 2) (fun _ => 0) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW gBase (false, 0) s 0 + pW gBase (false, 0) s 1 = 10 - 2
      norm_num [pW, gBase]
    · show pW gBase (true, 0) s 0 + pW gBase (true, 0) s 1 = 10 - 0
      norm_num [pW, gBase]
    · show pW gBase (false, 0) s b ≤ pW gBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, gBase]
  exact ⟨rfl, hJ, cheaper_bearer_not_justified hJ (by decide) (mkP_transfers gBase) (Set.mem_univ _)
    (by norm_num) 0, mk_badMinority⟩

noncomputable def rW (l : Bool) (s : Fin 3) (b : B) : ℝ :=
  if b = 0 then (if l = false ∧ s = 0 then 3 else 4) else 0

noncomputable def rWf (l : Bool) (s : Fin 3) (b : B) : ℝ := if l = false ∧ s = 0 ∧ b = 1 then 1 else 0

noncomputable def rt (s : Fin 3) : ℝ := if s = 0 then 1 else 0

noncomputable abbrev cR : Contract worldK := mkF Bool Set.univ rW fun _ _ _ => True

noncomputable def rF : Windfalls cR where
  gets l s b := rW l s b + rWf l s b
  windfall := rWf
  windfall_nonneg l s b := by unfold rWf; split_ifs <;> norm_num
  welfare_eq l s b := by
    show rW l s b = rW l s b + rWf l s b - rWf l s b
    ring

theorem restitution_model :
    MistakenPayment cR rF 0 1 false true rt ∧ ¬ cR.Justified false ∧ cR.Justified true ∧ BadMinority cR := by
  have hM : MistakenPayment cR rF 0 1 false true rt := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, ⟨0, by norm_num [rt]⟩⟩
    · show rW true s 0 = rW false s 0 + rt s
      fin_cases s <;> norm_num [rW, rt]
    · unfold rt; split_ifs <;> norm_num
    · show rW false s 1 + rWf false s 1 = rW true s 1 + rWf true s 1 + rt s
      fin_cases s <;> norm_num [rW, rWf, rt]
    · show rWf false s 1 = rWf true s 1 + rt s
      fin_cases s <;> norm_num [rWf, rt]
    · show rW false s b ≤ rW true s b
      simp [rW, hb0]
  refine ⟨hM, hM.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hM.paretoBetter.1 s b
  · exact superior_irrefl _

noncomputable def rW2 (l : Bool) (s : Fin 3) (b : B) : ℝ :=
  if b = 0 then (if l = false ∧ s = 0 then 3 else 4) else if b = 1 ∧ l = false ∧ s = 0 then 1 else 0

noncomputable abbrev cR2 : Contract worldK := mkF Bool Set.univ rW2 fun _ _ _ => True

theorem windfall_needed : cR2.Superior false true ∧ ¬ cR2.Justified true ∧ BadMinority cR2 := by
  have hs : cR2.Superior false true := by
    refine Contract.transfer_superior (x := 0) (y := 1) (t := rt) (by decide) rfl (fun s => ?_) (fun s => ?_)
      (fun s => ?_) (fun s => ?_) (fun s b hb0 hb1 => ?_) ⟨0, ?_⟩
    · show rW2 false s 0 = rW2 true s 0 - rt s
      fin_cases s <;> norm_num [rW2, rt]
    · show rW2 false s 1 = rW2 true s 1 + rt s
      fin_cases s <;> norm_num [rW2, rt]
    · unfold rt; split_ifs <;> norm_num
    · show rW2 true s 1 ≤ rW2 true s 0 - rt s
      fin_cases s <;> norm_num [rW2, rt]
    · show rW2 true s b ≤ rW2 false s b
      simp [rW2, hb0, hb1]
    · show 0 < rt 0 ∧ rW2 true 0 1 + rt 0 ≤ rW2 true 0 0 - rt 0
      norm_num [rW2, rt]
  exact ⟨hs, not_justified_of_superior (Set.mem_univ _) hs, mkF_badMinority⟩

noncomputable def uBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 1 then -1 else 0
  | true, _, _ => 0

theorem unrequested_model :
    JointCost (mkP uBase) 0 1 (false, 0) (true, 0) (fun _ => 0) (fun _ => - claimSurplus 1 2 2)
        (fun _ => - contractSurplus 1 2) ∧
      ¬ (mkP uBase).Justified (false, 0) ∧ BadMinority (mkP uBase) := by
  have hc : claimSurplus 1 2 2 = -1 := by norm_num [claimSurplus]
  have hk : contractSurplus 1 2 = 0 := by norm_num [contractSurplus]
  have hJ : JointCost (mkP uBase) 0 1 (false, 0) (true, 0) (fun _ => 0) (fun _ => - claimSurplus 1 2 2)
      (fun _ => - contractSurplus 1 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW uBase (false, 0) s 0 + pW uBase (false, 0) s 1 = 0 - - claimSurplus 1 2 2
      rw [hc]
      norm_num [pW, uBase]
    · show pW uBase (true, 0) s 0 + pW uBase (true, 0) s 1 = 0 - - contractSurplus 1 2
      rw [hk]
      norm_num [pW, uBase]
    · show pW uBase (false, 0) s b ≤ pW uBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, uBase]
  exact ⟨hJ, unrequested_not_justified hJ (by decide) (mkP_transfers uBase) (Set.mem_univ _) (by norm_num)
    (by norm_num) 0, mk_badMinority⟩

noncomputable def sW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 0 ∧ b = 1 then -3 else 0
  | true, s, b => if s = 0 ∧ b = 0 then 1 else if s = 0 ∧ b = 1 then -2 else 0

noncomputable abbrev cS : Contract worldK := mkF Bool Set.univ sW fun _ _ _ => True

theorem salvage_model :
    RewardedRescue cS 0 1 false true ∧ ¬ cS.Justified false ∧ cS.Justified true ∧ BadMinority cS := by
  have hR : RewardedRescue cS 0 1 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, ⟨0, ?_⟩⟩
    · show sW false s 0 ≤ sW true s 0
      fin_cases s <;> norm_num [sW]
    · show sW false s 1 ≤ sW true s 1
      fin_cases s <;> norm_num [sW]
    · show sW false s b ≤ sW true s b
      simp [sW, hb0, hb1]
    · show sW false 0 1 < sW true 0 1
      norm_num [sW]
  refine ⟨hR, hR.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hR.paretoBetter.1 s b
  · exact superior_irrefl _

noncomputable def eW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 0 ∧ b = 0 then -2 else if s = 0 ∧ b = 1 then 2 else 0
  | true, _, _ => 0

noncomputable def eT (s : Fin 3) : ℝ := if s = 0 then 2 else 0

noncomputable abbrev cE : Contract worldK := mkF Bool Set.univ eW fun _ _ _ => True

theorem reimbursement_model :
    Reimbursement cE 0 1 false true eT ∧ cE.Superior true false ∧ ¬ cE.Justified false ∧ BadMinority cE := by
  have hR : Reimbursement cE 0 1 false true eT := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb1 hb0 => ?_, ⟨0, ?_⟩⟩
    · show eW true s 0 = eW false s 0 + eT s
      fin_cases s <;> norm_num [eW, eT]
    · show eW true s 1 = eW false s 1 - eT s
      fin_cases s <;> norm_num [eW, eT]
    · unfold eT; split_ifs <;> norm_num
    · show eW false s 0 ≤ eW false s 1 - eT s
      fin_cases s <;> norm_num [eW, eT]
    · show eW false s b ≤ eW true s b
      simp [eW, hb0, hb1]
    · show 0 < eT 0 ∧ eW false 0 0 + eT 0 ≤ eW false 0 1 - eT 0
      norm_num [eW, eT]
  have hs : cE.Superior true false := hR.superior (by decide) rfl
  exact ⟨hR, hs, not_justified_of_superior (Set.mem_univ _) hs, mkF_badMinority⟩

namespace D

open Lineages.M (world con badM linM chanceM)

def σD (l : Bool) (s : Fin 4) (b : Lineages.M.B) : ℝ :=
  if b = 0 then (if l = false ∧ s = 3 then 2 else 1) else if b = 1 then (if l = false ∧ s = 3 then 0 else 1) else 0

theorem σD_nonneg (l : Bool) (s : Fin 4) (b : Lineages.M.B) : 0 ≤ σD l s b := by
  unfold σD; split_ifs <;> norm_num

noncomputable abbrev cD : Contract world := con Bool σD σD_nonneg fun _ _ => True

noncomputable def tD (s : Fin 4) : ℝ := if s = 3 then 1 else 0

theorem double_agency_model :
    BothSides cD 3 4 1 0 false true tD ∧ cD.Superior true false ∧ ¬ cD.Justified false ∧ BadMinority cD ∧
      Corporations.LineageControl cD := by
  have hB : BothSides cD 3 4 1 0 false true tD := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb1 hb0 => ?_, fun s hs => ?_,
      fun s h3 _ => ?_⟩
    · show -σD true s 1 = -σD false s 1 - tD s
      fin_cases s <;> norm_num [σD, tD]
    · show -σD true s 0 = -σD false s 0 + tD s
      fin_cases s <;> norm_num [σD, tD]
    · unfold tD; split_ifs <;> norm_num
    · show -σD false s 0 ≤ -σD false s 1 - tD s
      fin_cases s <;> norm_num [σD, tD]
    · show -σD false s b ≤ -σD true s b
      simp [σD, hb0, hb1]
    · have h3 : s = 3 := by
        by_contra hne
        simp [tD, hne] at hs
      subst h3
      exact ⟨by show linM 3 = 3; decide, by show linM 4 = 3; decide⟩
    · have hs : linM 3 = s := h3
      have e : s = 3 := by rw [← hs]; decide
      subst e
      show 0 < tD 3 ∧ -σD false 3 0 + tD 3 ≤ -σD false 3 1 - tD 3
      norm_num [σD, tD]
  have hch : cD.chance 1 = cD.chance 0 := by
    show chanceM 1 = chanceM 0
    simp [chanceM]
  have hs : cD.Superior true false :=
    hB.copies_superior (by decide) hch (Lineages.M.lineageControl _ _ _ _) (by show linM 3 = linM 4; decide) trivial
  exact ⟨hB, hs, not_justified_of_superior (Set.mem_univ _) hs, Lineages.M.badMinority _ _ _ _,
    Lineages.M.lineageControl _ _ _ _⟩

theorem independent_agents_never_together : ∀ s, ¬ (cD.bad s 2 ∧ cD.bad s 3) := by
  rintro s ⟨h2, h3⟩
  have h2' : linM 2 = s := h2
  have h3' : linM 3 = s := h3
  exact absurd (h2'.trans h3'.symm) (by decide)

end D

end Models

end Lex.Obligations
