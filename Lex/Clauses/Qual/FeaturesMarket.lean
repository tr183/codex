import Lex.Axioms

namespace Lex
open Contract
namespace Clauses
namespace Qual
namespace Market

variable {W : World} {C : Contract W}

def Independent (I : Institutions C) (l : C.Law) : Prop := CheckedC C I.holder I.toControl l

def Void (l : C.Law) : Prop := ¬ C.Justified l

def RejectedBy (l' l : C.Law) : Prop := l' ∈ C.feasible ∧ C.Superior l' l

theorem rejected_void {l l' : C.Law} (h : RejectedBy l' l) : Void l := fun hj => hj.2 l' h.1 h.2

def KeptAlone (I : Institutions C) (t : ℝ) (l : C.Law) : Prop := C.Cascade I t = {l}

end Market
end Qual
end Clauses
end Lex
