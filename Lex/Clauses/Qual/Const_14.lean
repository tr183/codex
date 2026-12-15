import Lex.Policing
import Lex.HumansOnly
import Lex.ConstGaps
import Lex.VeilAnimals
import Lex.AnimalUses
import Lex.DueProcess
import Lex.PersonalRights
import Lex.Elections

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A27

variable {W : World}

def C27_1 (C : Contract W) : Prop :=
  ∀ (lN lF : C.Law) (sus pro : C.State → W.Being), Contract.PairShift C lN lF sus pro → lF ∈ C.feasible →
    C.Superior lF lN ∧ ¬ C.Justified lN

theorem C27_1_iff (C : Contract W) : C27_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hF => Policing.arrest_force_superior h hF⟩

def C27_1_least (C : Contract W) : Prop :=
  ∀ (L : Contract.Ledger C) (l lX : C.Law), l ∈ C.feasible → C.act l = C.act lX →
    (∀ s b, L.burden l s b ≤ L.burden lX s b) → (∀ s b, L.receipt lX s b ≤ L.receipt l s b) →
    (∃ s b, L.burden l s b < L.burden lX s b) → ¬ C.Justified lX

theorem C27_1_least_iff (C : Contract W) : C27_1_least C ↔ True :=
  ⟨fun _ => trivial, fun _ L _ _ hl hact hb hr hlt => Policing.excess_force_not_justified L hl hact hb hr hlt⟩

def C27_2 (C : Contract W) : Prop :=
  ∀ (lL lM : C.Law) (lo hi : ℝ), lM ∈ C.feasible → Contract.Banded C lL lM lo hi → lo < hi →
    (∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) → ¬ C.Justified lL

theorem C27_2_iff (C : Contract W) : C27_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hM hB hlh hnet => Policing.lethal_force_rejected hM hB hlh hnet⟩

def C27_2_robot (C : Contract W) : Prop :=
  ∀ (lL lM : C.Law) (lo hi : ℝ), lM ∈ C.feasible → Contract.Banded C lL lM lo hi → lo < hi →
    (∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) → ¬ C.Justified lL

theorem C27_2_robot_iff (C : Contract W) : C27_2_robot C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hM hB hlh hnet => Policing.robot_lethal_self_protection_rejected hM hB hlh hnet⟩

end A27

def C27_3 : Prop :=
  (∀ m r r' f : ℝ, 0 ≤ f → r ≤ r' → Policing.abusePay m r f < 0 → Policing.abusePay m r' f < 0) ∧
    ∀ m f : ℝ, 0 < m → 0 < Policing.abusePay m 0 f

theorem C27_3_iff : C27_3 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ hf hr h => Policing.recording_deters_more hf hr h,
    fun _ _ hm => Policing.unrecorded_undeters hm⟩⟩

def C27_3_person : Prop :=
  (∀ m r : ℝ, 0 < m → 0 < Policing.abusePay m r 0) ∧
    ∀ M m r f : ℝ, m ≤ M → M < r * f → Policing.abusePay m r f < 0

theorem C27_3_person_iff : C27_3_person ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ hm => Policing.unborne_undeters hm,
    fun _ _ _ _ hm hf => Policing.liability_deters_all hm hf⟩⟩

def C27_4 : Prop :=
  (∀ g r fR f : ℝ, 0 ≤ r → f ≤ fR → r * fR < g → r * f < g) ∧
    ∀ r fR f : ℝ, 0 < r → fR < f → ∃ g, r * fR < g ∧ ¬ r * f < g

theorem C27_4_iff : C27_4 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ hr hf h => Policing.robot_route_closed hr hf h,
    fun _ _ _ hr hf => Policing.robot_route_evades hr hf⟩⟩

section A27b

variable {W : World}

def C27_4_fleet (C : Contract W) : Prop :=
  ∀ {K : Type*} [DecidableEq K] (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law)
    (s : C.State) (κ : ℝ), (∀ c, Contract.ctrlPower C ctrl H l s .force c ≤ κ) → ∀ h ∈ H, C.power l s .force h ≤ κ

theorem C27_4_fleet_iff (C : Contract W) : C27_4_fleet C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ hcap => Policing.fleet_capped hcap⟩

end A27b

section A28

variable {W : World}

def C28_2_lift (C : Contract W) : Prop :=
  ∀ (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), HumansOnly.AnimalConcern C lP lN cost concern →
    lP ∈ C.feasible → (∀ s b, cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) →
    C.Superior lP lN ∧ ¬ C.Justified lN

theorem C28_2_lift_iff (C : Contract W) : C28_2_lift C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hP hle hlt => ⟨h.superior hle hlt, h.unprotected_rejected hP hle hlt⟩⟩

def C28_2_rej (C : Contract W) : Prop :=
  ∀ (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), HumansOnly.AnimalConcern C lP lN cost concern →
    lN ∈ C.feasible → (∀ s b, concern s b ≤ cost s b) → (∃ s b, concern s b < cost s b) →
    C.Superior lN lP ∧ ¬ C.Justified lP

theorem C28_2_rej_iff (C : Contract W) : C28_2_rej C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hN hle hlt => ⟨h.rejected hle hlt, h.protection_rejected hN hle hlt⟩⟩

def C28_2_menu (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  ∀ (unprot : C.Law → Prop) (lift : C.Law → C.Law) (cost concern : C.Law → C.State → W.Being → ℝ),
    C.feasible.Finite → C.feasible.Nonempty → ConstGaps.ProtectsEverywhere C unprot lift cost concern →
    ((∃ l, C.Justified l ∧ ¬ unprot l) ∧ ∀ l, C.Justified l → ¬ unprot l) ∧
      (Contract.Cascade C I t).Nonempty ∧ ∀ l ∈ Contract.Cascade C I t, ¬ unprot l

theorem C28_2_menu_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C28_2_menu C I t ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hfin hne h =>
    ⟨ConstGaps.protection_justified_over_menu hfin hne h, ConstGaps.cascade_protects hfin hne I t h⟩⟩

end A28

def C28_2_split : Prop := HumansOnly.ConcernModel.conS.Justified true ∧ HumansOnly.ConcernModel.conS.Justified false

theorem C28_2_split_iff : C28_2_split ↔ True := ⟨fun _ => trivial, fun _ => HumansOnly.ConcernModel.split⟩

def C28_4_none : Prop :=
  ∀ Nh α Na e L : ℝ, e ≤ 0 → 0 ≤ α → 0 ≤ Na → 0 ≤ Nh * L → AnimalUses.netRelief Nh α Na e L ≤ 0

theorem C28_4_none_iff : C28_4_none ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ he hα hN hL => AnimalUses.never_banned_of_nonpos_relief he hα hN hL⟩

def C28_4_total : Prop :=
  ∀ {ι : Type} (U : Finset ι) (n : ι → ℝ), (∃ i ∈ U, n i < 0) → AnimalUses.valueOf n U < AnimalUses.perUse U n

theorem C28_4_total_iff : C28_4_total ↔ True :=
  ⟨fun _ => trivial, fun _ _ U n ⟨i, hi, hn⟩ => lt_of_le_of_ne (AnimalUses.perUse_ge_total U n) fun h =>
    absurd (AnimalUses.total_not_chosen U n h.ge i hi) (not_le.2 hn)⟩

def C28_8 : Prop :=
  ∀ (n : ℕ) (wPerm wBan cost concern comp pay : Fin n → ℝ) (lam : ℝ),
    (∀ i, wBan i = wPerm i - cost i + concern i + comp i - (1 + lam) * pay i) → (∀ i, 0 ≤ pay i) →
    ∑ i, comp i = ∑ i, pay i → (∀ i, pay i = 0 → cost i ≤ concern i + comp i) →
    (∀ i j, 0 < pay i → wPerm j < wBan j → wBan j ≤ wBan i) → lam * ∑ i, pay i ≤ ∑ i, (concern i - cost i) →
    ∀ φ : ℝ → ℝ, Chooser φ → ∑ i, φ (wPerm i) ≤ ∑ i, φ (wBan i)

theorem C28_8_iff : C28_8 ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hban hpay hbal hfull htop hagg =>
    VeilAnimals.compensated_ban_chosen _ _ _ _ _ _ _ hban hpay hbal hfull htop hagg⟩

def C28_8_split : Prop :=
  (∀ i, VeilAnimals.banU i = VeilAnimals.permU i - (![1, 0, 0] : Fin 3 → ℝ) i + (![0, 2, 2] : Fin 3 → ℝ) i) ∧
    ∑ i, id (VeilAnimals.permU i) < ∑ i, id (VeilAnimals.banU i) ∧
    ∑ i, min (VeilAnimals.banU i) 1 < ∑ i, min (VeilAnimals.permU i) 1

theorem C28_8_split_iff : C28_8_split ↔ True := ⟨fun _ => trivial, fun _ => VeilAnimals.uncompensated_split⟩

section A29

variable {W : World}

def C29 (C : Contract W) : Prop :=
  ∀ b : W.Being, W.actor b →
    (∀ P : W.Being → Prop, ¬ ∀ s, P b ↔ C.bad s b) ∧
    (∀ (l : C.Law) (r : W.Right), ¬ ∀ s, ¬ C.holds l b r ↔ C.bad s b) ∧
    (∀ (l : C.Law) (x : W.Liberty), ¬ ∀ s, ¬ C.free l b x ↔ C.bad s b)

theorem C29_iff (C : Contract W) : C29 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ hb => ⟨fun P => DueProcess.no_provision_names_bad (C := C) P hb,
    fun l r => DueProcess.no_right_names_bad l r hb, fun l x => DueProcess.no_liberty_names_bad l x hb⟩⟩

def C29_obs (C : Contract W) : Prop :=
  ∀ {E : Type} (obs : C.State → E) (convict : E → Prop) (b : W.Being) (s s' : C.State), obs s = obs s' →
    C.bad s b → ¬ C.bad s' b → (¬ convict (obs s) ∧ C.bad s b) ∨ (convict (obs s') ∧ ¬ C.bad s' b)

theorem C29_obs_iff (C : Contract W) : C29_obs C ↔ True :=
  ⟨fun _ => trivial, fun _ _ obs convict _ _ _ he hs hs' => DueProcess.observed_errs obs convict he hs hs'⟩

end A29

section A30

variable {W : World}

def C30_1 (C : Contract W) : Prop :=
  ∀ (lF lK : C.Law) (b : W.Being), PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬ C.Justified lF

theorem C30_1_iff (C : Contract W) : C30_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ h hK => PersonalRights.forfeiture_rejected h hK⟩

end A30

section A31

variable {W : World}

def C31 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lD lR : C.Law), Elections.Contest C lD lR → lR ∈ C.feasible → C.Superior lR lD ∧ ¬ C.Justified lD

theorem C31_iff (C : Contract W) [Nonempty C.State] : C31 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ K hR => ⟨K.rule_superior, K.discretion_not_justified hR⟩⟩

end A31

end Const
end Qual
end Clauses
end Lex
