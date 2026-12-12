/-
Lex.Witnesses: every headline theorem of `Lex.Derived` that has hypotheses is shown not to be vacuous.

A theorem of the form "under these premises, a justified law has this property" says nothing if its premises can
never hold together. For each headline of `Lex.Derived` whose hypotheses were not already met together in a model of
the development, the five parts below (`Lex.WitnessesA` to `Lex.WitnessesE`) prove a theorem
`<headline>_nonvacuous`: some world, contract and data meet every hypothesis of the headline at once. The headlines
already applied to a concrete model elsewhere in the development, and those with no hypotheses, are listed in the
table that accompanies this module. Where a witness is degenerate (the conclusion then holds trivially, or a premise
holds only in a limiting form), its docstring says so. One headline has hypotheses that can never hold together by
design: `badMinority_not_two`, whose conclusion is `False` (bad actors cannot be a minority among exactly two actors).
This module imports the five parts, so it also shows that their names live together without clashing.
-/
import Lex.WitnessesA
import Lex.WitnessesB
import Lex.WitnessesC
import Lex.WitnessesD
import Lex.WitnessesE
