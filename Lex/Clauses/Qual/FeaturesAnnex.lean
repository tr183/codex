import Lex.Checks
import Lex.Courts

namespace Lex.Clauses.Qual.Annex

opaque NotDerived (s : String) : Prop

theorem remedy_gap {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}
    (R : Checks.Remedy C holder l l') (h : R.gain < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_of_lt h

theorem reform_gap {W : World} {C : Contract W} {l l' : C.Law} (R : Courts.Reform C l l')
    (h : R.gain < R.burden) : ¬ C.Superior l' l :=
  R.not_superior h

end Lex.Clauses.Qual.Annex
