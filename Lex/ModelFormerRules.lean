import Lex.Model

namespace Lex.Model

theorem decisionLV5_eq (bs irr : Bool → B → Unit → Prop) (permits kills : Bool → Prop) (hp : ¬ permits true)
    (hk : ¬ kills true) (task : Unit) (j : Fin 2) (E : Finset B) :
    contract.DecisionL inst 1 (contract.TRulesV5 inst.toLiberties bs irr permits kills) task j E = {true} := by
  refine Set.Subset.antisymm (fun l hl => orderLV5_eq bs irr permits kills hp hk ▸
    Contract.decisionL_subset inst 1 _ task j E hl) ?_
  obtain ⟨l, hl⟩ := Contract.decisionL_nonempty inst 1
    (contract.TRulesV5 inst.toLiberties bs irr permits kills) task j E (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have := orderLV5_eq bs irr permits kills hp hk ▸ Contract.decisionL_subset inst 1 _ task j E hl
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hl

theorem orderL_decisionLV5_eq (bs irr : Bool → B → Unit → Prop) (permits kills : Bool → Prop)
    (hp : ¬ permits true) (hk : ¬ kills true) :
    contract.OrderL inst 1 (contract.TRulesV5 inst.toLiberties bs irr permits kills) = {true} ∧
      ∀ (task : Unit) (j : Fin 2) (E : Finset B),
        contract.DecisionL inst 1 (contract.TRulesV5 inst.toLiberties bs irr permits kills) task j E = {true} :=
  ⟨orderLV5_eq bs irr permits kills hp hk, decisionLV5_eq bs irr permits kills hp hk⟩

end Lex.Model
