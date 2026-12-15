import Lex.HumanRights
import Lex.APCommonFactor

open Finset Filter

namespace Lex
namespace DegradingTransfer

open Classical Contract HybridRisk APBridge APBridgeII APCommonFactor

variable {W : World} {C : Contract W}

structure PremiseDM (C : Contract W) (lT lD : C.Law) (b : W.Being) : Prop where

  feasible : lD ∈ C.feasible

  same : ∀ s a, C.suffering lD s a ≤ C.suffering lT s a

  spares : ∃ s, C.suffering lD s b < C.suffering lT s b ∧ ¬ C.consents lT s b

theorem I49_step1 {lT lD : C.Law} {b : W.Being} (h : PremiseDM C lT lD b) : ¬ Contract.VeiledProtects C lT := by
  obtain ⟨s, hs, hnc⟩ := h.spares
  exact HumanRights.return_fails_veiled h.feasible h.same hs hnc

theorem I49_not_in_cascade {lT lD : C.Law} {b : W.Being} (h : PremiseDM C lT lD b) (I : Institutions C) (t : ℝ)
    (hex : ∃ l', C.Justified l' ∧ Contract.VeiledProtects C l') : lT ∉ Contract.Cascade C I t :=
  Contract.not_mem_cascade_of_not_protects I t hex (I49_step1 h)

theorem I78_step1 {lT lD : C.Law} {b : W.Being} (h : PremiseDM C lT lD b) : ¬ Contract.VeiledProtects C lT :=
  I49_step1 h

theorem I37_step1 {lT lD : C.Law} {b : W.Being} (h : PremiseDM C lT lD b) : ¬ Contract.VeiledProtects C lT :=
  I49_step1 h

structure PremiseDMw (C : Contract W) (lT lD : C.Law) (b : W.Being) : Prop where
  le : ∀ s a, C.welfare lT s a ≤ C.welfare lD s a
  lt : ∃ s, C.welfare lT s b < C.welfare lD s b

theorem I49_step1_G {cap : W.Being → Prop} {lT lD : C.Law} {b : W.Being} (h : PremiseDM C lT lD b)
    (hw : PremiseDMw C lT lD b) : ¬ VeiledProtectsF C cap (kG C) lT := by
  intro hp
  obtain ⟨s, hs, -⟩ := h.spares
  have hsup : SuperiorF C cap (kG C) (Contract.negS C lD) (Contract.negS C lT) :=
    superiorF_of_pareto (fun s a => by unfold Contract.negS; linarith [h.same s a])
      ⟨s, b, by unfold Contract.negS; linarith⟩
  have hex : ExcusedF C cap (kG C) lT lD := hp lD h.feasible hsup
  obtain ⟨s', hs'⟩ := hw.lt
  have hW : SuperiorF C cap (kG C) (C.welfare lD) (C.welfare lT) := superiorF_of_pareto hw.le ⟨s', b, hs'⟩
  obtain ⟨-, φ, hφ, hlt⟩ := hW
  obtain ⟨T, hT1, hT2⟩ := (hex.and hlt).exists
  exact absurd (hT1 φ hφ) (not_le.2 hT2)

end DegradingTransfer
end Lex
