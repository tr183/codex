import Lex.Clauses.Qual.FeaturesMarket
import Lex.Freedom
import Lex.Health

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M19

variable {W : World} {C : Contract W}

def M19_1 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ l : C.Law, (∀ b x, C.free l b x) →
    ExAnteFreedomStrict C compt lift l ∧ ExAnteFreedom C compt lift l ∧ C.MaxFreedom l

theorem M19_1_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : M19_1 C compt lift ↔ True :=
  iff_true_intro fun _ h => Freedom.freedom_of_free h

open Freedom.Small in

def M19_1s (g k h : ℝ) : Prop :=
  (softM g k h).Justified .soft ∧ ¬ (softM g k h).Justified .nothing ∧ ¬ (softM g k h).Justified .ban

open Freedom.Small in

theorem M19_1s_iff {g k h : ℝ} (hk0 : 0 ≤ k) (hk : k < g) (hkh : k ≤ h) (hh : 0 < h) : M19_1s g k h ↔ True :=
  iff_true_intro (let r := soft_only hk0 hk hkh hh capAll; ⟨r.1, r.2.1, r.2.2.1⟩)

def M19_2 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ s, compt s b) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) →
    (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → Void l

theorem M19_2_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hS : Freedom.Sovereign C compt lift) : M19_2 C compt lift ↔ True :=
  iff_true_intro fun _ _ _ hb hx hf hoth hgain hj =>
    Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf hoth hgain (Freedom.exAnteFreedom_of_justified hS hj)

end M19

section M85

variable {W : World} {C : Contract W}

def M85_2 (p₁ k r e lag : ℝ) : Prop := p₁ * k ≤ r + e + lag

theorem M85_2_iff {c Δb q A h p₀ p₁ k r e lag : ℝ} (hD : CostBenefit.Deters c Δb q A h) :
    M85_2 p₁ k r e lag ↔
      ¬ Health.costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) := by
  rw [Health.approval_iff, M85_2]
  constructor
  · rintro hk (⟨hn, -⟩ | ⟨-, hlt⟩)
    · exact hn hD
    · linarith
  · intro hn
    by_contra hlt
    exact hn (Or.inr ⟨hD, not_le.1 hlt⟩)

def M85_4 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ s, compt s b) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) →
    (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → Void l

theorem M85_4_iff {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (hS : Freedom.Sovereign C compt lift) : M85_4 C compt lift ↔ True :=
  iff_true_intro fun _ _ _ hb hx hf hoth hgain hj =>
    Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf hoth hgain (Freedom.exAnteFreedom_of_justified hS hj)

end M85

section M54

open Freedom.Small

def M54_3 (g k h : ℝ) : Prop := (softM g k h).Justified .ban → g ≤ k

theorem M54_3_iff (g k h : ℝ) : M54_3 g k h ↔ True :=
  iff_true_intro fun hj => by
    by_contra hlt
    exact hj.2 .soft (Set.mem_univ _) (soft_superior_ban_iff.2 (not_le.1 hlt))

end M54

end Market
end Qual
end Clauses
end Lex
