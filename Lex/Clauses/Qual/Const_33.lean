import Lex.Clauses.Qual.Const_32
import Lex.Administration
import Lex.Catastrophe
import Lex.Elections

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A70

variable {W : World}

def C70_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (E : Courts.ErrorComp C l l'), E.toTransfer.Progressive →
    E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible → ¬ C.Justified l

theorem C70_1_iff (C : Contract W) : C70_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ E hp h hr hl' => E.uncompensated_not_justified hp h hr hl'⟩

def C70_1_claim (C : Contract W) : Prop :=
  (∀ (l : C.Law) (s : C.State) (b : W.Being) (claim stay : C.Action) (a k cf : ℝ), W.actor b → C.selfish s b →
    C.payoffIf l s b claim = a + k - cf → C.payoffIf l s b stay = a → cf < k → C.act l s b ≠ stay) ∧
  (∀ (l : C.Law) (s : C.State) (b : W.Being) (avoid provoke : C.Action) (w L k : ℝ), W.actor b → C.selfish s b →
    C.payoffIf l s b avoid = w → C.payoffIf l s b provoke = w - L + k → L < k → C.act l s b ≠ avoid)

theorem C70_1_claim_iff (C : Contract W) : C70_1_claim C ↔ True :=
  ⟨fun _ => trivial, fun _ =>
    ⟨fun _ _ _ _ _ _ _ _ hb hs hc hst hk => Administration.pay_on_claim_invites hb hs hc hst hk,
     fun _ _ _ _ _ _ _ _ hb hs hav hpr hk => Administration.overcompensation_invites hb hs hav hpr hk⟩⟩

def C70_5 : Prop :=
  ∀ α σ : ℝ, 0 < α → 0 ≤ σ → σ < α → ∃ V H : ℝ, 0 < V ∧ V - H < 0 ∧ 0 < Administration.officeNet α σ V H

theorem C70_5_iff : C70_5 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hα hσ h => Administration.underdeter_of_lt hα hσ h⟩

end A70

section A72

variable {W : World}

def C72_3 (C : Contract W) : Prop :=
  ∀ (E : Concentration.Exposure C) (K : Concentration.CapLaws E) (φ : ℝ → ℝ), Concentration.ScaleAndHarm K →
    0 < E.p → E.p < 1 → (∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) → Chooser φ → StrictMono φ →
    C.Justified (K.law (Concentration.lowCap (Concentration.capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty))

theorem C72_3_iff (C : Contract W) : C72_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ K _ hP hp hp1 only hφ hs => K.lowCap_justified hP hp hp1 only hφ hs⟩

def C72_4 (C : Contract W) : Prop :=
  ∀ (Z : Catastrophe.Hazard C) (K : Catastrophe.CatLaws Z), Catastrophe.Worse K → 0 < Catastrophe.genW C 0 →
    0 < Z.q 0 → (∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) → C.Justified (K.law (K.grid.min' K.grid_nonempty))

theorem C72_4_iff (C : Contract W) : C72_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ K hT h0 hq0 only => K.min_justified hT h0 hq0 only⟩

end A72

section A73

variable {W : World}

def C73_1 (C : Contract W) : Prop :=
  ∀ (K : Type) [DecidableEq K] (l : C.Law) (π : ℝ → ℝ) (ctrl : W.Being ⊕ W.Entity → K)
    (H : Finset (W.Being ⊕ W.Entity)) (given : C.State → K → ℝ) (c κ : ℝ), Monotone π →
    (∀ s k, Contract.ctrlPower C ctrl H l s .political k ≤ π (given s k)) → (∀ s k, given s k ≤ c) → π c ≤ κ →
    ∀ s, ∀ h ∈ H, C.power l s .political h ≤ κ

theorem C73_1_iff (C : Contract W) : C73_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hπ bought hcap hc => Elections.contribution_cap_ctrl hπ _ _ _ bought hcap hc⟩

def C73_2 (C : Contract W) : Prop :=
  ∀ (lCap lDisc : C.Law) (b : W.Being) (x : W.Liberty), C.Justified lDisc →
    (∀ c u, C.free lCap c u → C.free lDisc c u) → C.free lDisc b x → ¬ C.free lCap b x → ¬ C.FreestJustified lCap

theorem C73_2_iff (C : Contract W) : C73_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hD hk hf hc => Elections.disclosure_before_cap hD hk hf hc⟩

def C73_3 : Prop :=
  ∀ (p G D Ds κ : ℝ) (φ : ℝ → ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ Ds → Ds ≤ D → 0 ≤ κ → κ ≤ p * (D - Ds) → Chooser φ →
    Concentration.lv φ p G (G - D) ≤ Concentration.lv φ p (G - κ) (G - κ - Ds)

theorem C73_3_iff : C73_3 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ hp0 hp1 hDs hDsD hκ0 hκ hφ =>
    Elections.public_funding_every_chooser hp0 hp1 hDs hDsD hκ0 hκ hφ⟩

end A73

section A75

variable {W : World}

def C75_2_rec (C : Contract W) : Prop :=
  ∀ l l' : C.Law, FeaturesConst3.RecordDuty C l l' → C.Superior l' l

theorem C75_2_rec_iff (C : Contract W) : C75_2_rec C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => h.superior⟩

end A75

section A77

variable {W : World}

def C77_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Chamber C holder l l'),
    (∀ s, C.bad s (holder R.checking) ↔ C.bad s (holder R.acting)) → ¬ C.Superior l' l

theorem C77_1_iff (C : Contract W) : C77_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h => R.alike_not_superior h⟩

def C77_3 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Chamber C holder l l'), W.actor (holder R.acting) →
    W.actor (holder R.checking) → R.harmMass = R.lostMass → 0 < R.delayMass →
    ¬ C.Superior l' l ∧ ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l

theorem C77_3_iff (C : Contract W) (hE : C.EqualBadChance) : C77_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R ha hc hHL hD => R.equal_stakes_not_superior hE ha hc hHL hD⟩

end A77

section A78

variable {W : World}

def C78_1 (C : Contract W) : Prop :=
  ∀ (lN lI : C.Law) (R : Organs.Threatened C lN lI),
    (∃ s b, C.bad s R.exec ∧ ¬ C.bad s R.member ∧ 0 < R.harm b) → C.Superior lI lN

theorem C78_1_iff (C : Contract W) : C78_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ R hs => R.superior hs⟩

def C78_2 (C : Contract W) : Prop :=
  ∀ (lN lI lF : C.Law) (R : Organs.Threatened C lN lI) (S : Organs.Shielded C lI lF),
    (∃ s b, C.bad s R.exec ∧ ¬ C.bad s R.member ∧ 0 < R.harm b) →
    (∃ s, C.payoffIf lF s S.member S.abstain < C.payoffIf lF s S.member S.crime ∧
      (C.act lF s S.member = S.crime ∨ C.act lF s S.member = S.abstain)) →
    (∃ b, 0 < S.harm b) → lI ∈ C.feasible →
    C.Superior lI lN ∧ C.Superior lI lF ∧ ¬ C.Justified lN ∧ ¬ C.Justified lF

theorem C78_2_iff (C : Contract W) : C78_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R S hs ht hh hI => Organs.votes_only R S hs ht hh hI⟩

end A78

section A79

variable {W : World}

def C79_1 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem C79_1_iff (C : Contract W) : C79_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ R h => R.same_holder_not_superior h⟩

open Classical in

def C79_2 (C : Contract W) : Prop :=
  (∀ (I : Institutions C) (l : C.Law), C.Justified l → MinCascade.CheckedWorth C I.holder I.toControl l) ∧
  (∀ (I : Institutions C) (t : ℝ) (lC lU : C.Law), Contract.stepFreedom C I {l | C.Justified l} = {lC, lU} →
    Contract.CheckedC C I.holder I.toControl lC → ¬ Contract.CheckedC C I.holder I.toControl lU →
    C.Cascade I t = {lC}) ∧
  (∀ (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) (o' : C.Office),
    (B.recuse o b hq).errChance o' ≤ B.errChance o')

open Classical in

theorem C79_2_iff (C : Contract W) : C79_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ h => MinCascade.justified_checkedWorth h,
    fun _ _ _ _ h2 hC hU => SettledFamilies.checks_settles h2 hC hU,
    fun B _ _ hq o' => B.errChance_recuse_le hq o'⟩⟩

end A79

end Const
end Qual
end Clauses
end Lex
