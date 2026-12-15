import Lex.Population
import Lex.CoreExtPopulation
import Lex.Lineages
import Lex.Proportionality

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A18

def C18_1 {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ (P Q : Population.Prospect ι) (x j : ι) (z : ℝ), x ∈ P.ex → j ∉ P.ex → Q.ex = insert j P.ex →
    (∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) → 0 ≤ σ x → 0 ≤ σ j →
    Population.mean φ P x ≤ Population.mean φ Q x → φ z ≤ Population.mean φ Q j →
    Population.cl σ φ z P ≤ Population.cl σ φ z Q

theorem C18_1_iff {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (φ : ℝ → ℝ) : C18_1 σ φ ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hx hj hex hs hσx hσj hg hab =>
    Population.liberty_to_create hx hj hex hs hσx hσj hg hab⟩

def C18_1_support {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (φ : ℝ → ℝ) : Prop :=
  Monotone φ → ∀ (P Q : Population.Prospect ι) (x j : ι) (a g s w z : ℝ), x ∈ P.ex → j ∉ P.ex →
    Q.ex = insert j P.ex → (∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) → 0 ≤ σ x →
    0 ≤ σ j → Population.mean φ P x = φ a → Population.mean φ Q x = φ (a + g - s) →
    Population.mean φ Q j = φ (w + s) → s ≤ g → z ≤ w + s → Population.cl σ φ z P ≤ Population.cl σ φ z Q

theorem C18_1_support_iff {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (φ : ℝ → ℝ) : C18_1_support σ φ ↔ True :=
  ⟨fun _ => trivial, fun _ hφ _ _ _ _ _ _ _ _ _ hx hj hex hs hσx hσj hPx hQx hQj hgs hz =>
    Population.support_allows_creation hφ hx hj hex hs hσx hσj hPx hQx hQj hgs hz⟩

variable {W : World}

def C18_2 (C : Contract W) (P : CoreExtPopulation.Pop C) : Prop :=
  ∀ (lC lN : C.Law) (b : W.Being), lN ∈ C.feasible → P.ex lC b → ¬ P.ex lN b → (∀ s, C.welfare lC s b ≤ P.z) →
    (∃ s, C.welfare lC s b < P.z) → (∀ s c, c ≠ b → P.ew lC s c ≤ P.ew lN s c) →
    P.Superior lN lC ∧ ¬ P.Justified lC

theorem C18_2_iff (C : Contract W) (P : CoreExtPopulation.Pop C) : C18_2 C P ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hN hC hnot hle hlt hrest => P.creation_below_rejected hN hC hnot hle hlt hrest⟩

def C18_5 : Prop :=
  ∀ {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (R : Population.Recount C₁ C₂) (l : C₁.Law),
    C₂.Justified (R.law l) ↔ C₁.Justified l

theorem C18_5_iff : C18_5 ↔ True :=
  ⟨fun _ => trivial, fun _ => by intro _ _ _ _ R l; exact R.justified_iff l⟩

def C18_5_share : Prop := ∀ (R : ℝ) (N k : ℕ), 0 < k → (k : ℝ) * (R / N / k) = R / N

theorem C18_5_share_iff : C18_5_share ↔ True :=
  ⟨fun _ => trivial, fun _ R N _ hk => Lineages.grant_per_lineage R N hk⟩

open Classical in

def C18_6 (C : Contract W) (P : CoreExtPopulation.Pop C) : Prop :=
  ∀ (T : ℕ) (φ : ℝ → ℝ) (l : C.Law),
    P.value T φ l = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
        (if P.ex l b then φ (C.welfare l s b) - φ P.z else 0)) +
      (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b) * φ P.z

theorem C18_6_iff (C : Contract W) (P : CoreExtPopulation.Pop C) : C18_6 C P ↔ True :=
  ⟨fun _ => trivial, fun _ T φ l => P.value_eq_cl T φ l⟩

def C18_6_fixed (C : Contract W) (P : CoreExtPopulation.Pop C) : Prop :=
  ∀ l l' : C.Law, (∀ b, P.ex l b ↔ P.ex l' b) → ∀ z' : ℝ, (P.withZ z').Prefers l l' ↔ P.Prefers l l'

theorem C18_6_fixed_iff (C : Contract W) (P : CoreExtPopulation.Pop C) : C18_6_fixed C P ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ hsame z' => P.prefers_indep_level hsame z'⟩

end A18

section A19

variable {W : World}

def C19_1 (C : Contract W) : Prop :=
  ∀ (lA lB : C.Law) (x : W.Being), lA ∈ C.feasible → (∀ s, C.welfare lB s x ≤ C.welfare lA s x) →
    (∃ s, C.welfare lB s x < C.welfare lA s x) → (∀ s b, b ≠ x → C.welfare lB s b ≤ C.welfare lA s b) →
    ¬ C.Justified lB

theorem C19_1_iff (C : Contract W) : C19_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hA hx hg hr => Population.ban_before_onset_rejected hA hx hg hr⟩

end A19

section A19b

def C19_2 : Prop :=
  ∀ (φ : ℝ → ℝ), Chooser φ → ∀ a b c d : ℝ, 0 ≤ d → d ≤ c → a - c ≤ b - d → φ (a - c) + φ b ≤ φ a + φ (b - d)

theorem C19_2_iff : C19_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ _ hd hdc hlow => Population.permit_when_burden_exceeds hφ hd hdc hlow⟩

def C19_2_band : Prop := (1 : ℝ) + 1 < 0 + 3 ∧ min (0 : ℝ) 1 + min 3 1 < min 1 1 + min 1 1

theorem C19_2_band_iff : C19_2_band ↔ True :=
  ⟨fun _ => trivial, fun _ => Population.abortion_split⟩

end A19b

section A20

variable {W : World}

def C20_1 (C : Contract W) : Prop :=
  Proportionality.MeasuresMatter C → ∀ l : C.Law, C.Justified l → Contract.ProportionateV C l

theorem C20_1_iff (C : Contract W) : C20_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ hp _ h => Proportionality.proportionateV_of_justified h hp⟩

end A20

section A20b

def C20_2 : Prop :=
  ∃ (C : Contract Proportionality.duo) (l l' : C.Law), C.Justified l ∧ C.Justified l' ∧
    Proportionality.MeasuresBurden C ∧ (∀ m, C.inForce l m → C.without l m = l') ∧
    (∀ T, C.value T id l' < C.value T id l) ∧
    (∀ T, C.value T (fun x => min x 1) l < C.value T (fun x => min x 1) l') ∧
    ¬ C.Proportionate l ∧ Contract.ProportionateV C l

theorem C20_2_iff : C20_2 ↔ True :=
  ⟨fun _ => trivial, fun _ => Proportionality.appropriate_stricter_than_veil⟩

end A20b

end Const
end Qual
end Clauses
end Lex
