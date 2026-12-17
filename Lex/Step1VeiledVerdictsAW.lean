import Lex.Step1DefaultsB

namespace Lex
namespace Step1VeiledVerdicts

open Contract Suffering Step1DefaultsB

theorem aw_take_only (M : AWData) (heh : M.e ≤ M.h) :
    (contract M.spec).Superior false true ∧ ¬ (contract M.spec).Justified true ∧
      (contract M.spec).Justified false ∧ {l | (contract M.spec).Justified l} = ({false} : Set Bool) := by
  have hα := M.α_pos; have hα1 := M.α_lt; have hh := M.h_pos; have he := M.e_pos
  have hweak : ∀ φ, Chooser φ → val M.spec φ true ≤ val M.spec φ false := by
    intro φ hφ
    rw [AWData.val_true, AWData.val_false]
    have h1 : φ (M.g - M.h) ≤ φ (M.g - M.e) := hφ.1 (by linarith)
    have h2 : φ (M.g - M.e) ≤ φ M.g := hφ.1 (by linarith)
    nlinarith
  have hstrict : val M.spec id true < val M.spec id false := by
    rw [AWData.val_true, AWData.val_false]
    simp only [id]
    nlinarith
  have hsup : (contract M.spec).Superior false true := superior_of_val M.spec hweak chooser_id hstrict
  have hnT : ¬ (contract M.spec).Justified true := fun hT => hT.2 false (Set.mem_univ _) hsup
  have hF : (contract M.spec).Justified false := justified_of_val M.spec false fun l' hl' => by
    cases l'
    · exact absurd rfl hl'
    · exact ⟨id, chooser_id, hstrict⟩
  refine ⟨hsup, hnT, hF, ?_⟩
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    exact hF
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
    exact hnT

end Step1VeiledVerdicts
end Lex
