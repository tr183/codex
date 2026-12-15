import Lex.DueProcess
import Lex.Transitions
import Lex.Property

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A33

variable {W : World}

def C33_1 (C : Contract W) : Prop :=
  ∀ (S : DueProcess.Sanctions C), DueProcess.Announced S → DueProcess.CostOnly S →
    ∀ l : C.Law, S.Retroactive l → ¬ C.Justified l

theorem C33_1_iff (C : Contract W) : C33_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ hA hC _ hr => Transitions.unpublished_sanction_not_justified hA hC hr⟩

end A33

def C34_1 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ q w x : ℝ, 0 ≤ q → q ≤ 1 → q * φ (w - x) + (1 - q) * φ w ≤ φ (w - q * x)

theorem C34_1_iff : C34_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ hq0 hq1 => Transitions.prospective_beats_retro hφ hq0 hq1⟩

section A34

variable {W : World}

def C34_2 (C : Contract W) : Prop :=
  ∀ (S : DueProcess.Sanctions C), DueProcess.Announced S → DueProcess.CostOnly S →
    ∀ l : C.Law, C.Justified l → ∀ s b, S.sanction l s b ≤ S.prescribed l s b

theorem C34_2_iff (C : Contract W) : C34_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ hA hC _ h => DueProcess.nulla_poena hA hC h⟩

end A34

def C35_1 : Prop :=
  (∀ v p L r y : ℝ, Transitions.surplus v p L r y ≤ Transitions.surplus v p L 0 y) ∧
    ∀ φ : ℝ → ℝ, Chooser φ → ∀ v p L r y t : ℝ, 0 ≤ p → p ≤ 1 →
      φ (max (Transitions.privX v p L r) y) +
          (p * φ (t - Transitions.paid v p L r y) + (1 - p) * φ t) ≤
        φ (max (Transitions.socX v p L) y + p * Transitions.paid v p L r y) +
          φ (t - p * Transitions.paid v p L r y)

theorem C35_1_iff : C35_1 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨Transitions.surplus_le,
    fun _ hφ _ _ _ _ _ _ hp0 hp1 => Transitions.kaplow_role_lottery hφ hp0 hp1⟩⟩

def C36_1 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ (n : ℕ) (wL wG x : ℝ), 0 < n → 0 ≤ x → wL + x ≤ wG - x / n →
    φ wL + n * φ wG ≤ φ (wL + x) + n * φ (wG - x / n)

theorem C36_1_iff : C36_1 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ _ hn hx h => Contract.share_loss hφ hn hx h⟩

def C36_1_model : Prop :=
  (Worlds.Space4.spaceC Bool Set.univ Transitions.Models.wS fun _ _ => 2).Superior true false ∧
    ¬ (Worlds.Space4.spaceC Bool Set.univ Transitions.Models.wS fun _ _ => 2).Justified false ∧
    (Worlds.Space4.spaceC Bool Set.univ Transitions.Models.wS fun _ _ => 2).Justified true

theorem C36_1_model_iff : C36_1_model ↔ True :=
  ⟨fun _ => trivial, fun _ => Transitions.Models.gains_consistent⟩

section A37

variable {W : World}

def C37_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lk lu : C.Law) (official : W.Being) (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ)
    (w : W.Being → ℝ) (w0 : ℝ), Property.Takings C G lk lu official target V v w → (∀ b ∈ G, w b = w0) →
    C.Superior lk lu

theorem C37_1_iff (C : Contract W) : C37_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hT hw => Property.compensation_superior hT hw⟩

end A37

def C37_2 : Prop :=
  (∀ G R : ℝ, 0 < G - R ↔ R < G) ∧ ∀ G R : ℝ, 0 < G → G < R → 0 < G - 0 ∧ G - R < 0

theorem C37_2_iff : C37_2 ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨Transitions.compensated_revokes_iff,
    fun _ _ hG hGR => Transitions.uncompensated_overrevokes hG hGR⟩⟩

def C38_1 : Prop :=
  ∀ (P E : Finset ℕ) (h : ℝ) (c : ℕ → ℝ),
    Transitions.gfCost P (Transitions.effSet P h c) h c ≤ Transitions.gfCost P E h c

theorem C38_1_iff : C38_1 ↔ True := ⟨fun _ => trivial, fun _ => Transitions.gfCost_opt⟩

section A38

variable {W : World}

def C38_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lP lE : C.Law), Contract.SharesGain C G lP lE → ∀ (κ : C.State → ℝ) (P : Finset ℕ) (h : ℝ)
    (c : ℕ → ℝ), (∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b) →
    (∀ s, Contract.total C G lP s = κ s - Transitions.gfCost P P h c) →
    (∀ s, Contract.total C G lE s = κ s - Transitions.gfCost P (Transitions.effSet P h c) h c) →
    ∀ t ∈ P, c t < h → ¬ C.Justified lP

theorem C38_2_iff (C : Contract W) [Nonempty C.State] : C38_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hS _ _ _ _ hout hP hE _ ht hlt =>
    Transitions.permanent_grandfathering_not_justified_of_sharesGain hS hout hP hE ht hlt⟩

end A38

end Const
end Qual
end Clauses
end Lex
