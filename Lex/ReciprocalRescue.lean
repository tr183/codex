import Lex.Corporations
import Lex.Torts

namespace Lex.ReciprocalRescue

variable {W : World} {C : Contract W}

theorem corp_reciprocal_iff_torts {G : Finset W.Being} {l : C.Law} {base : W.Being → ℝ} {K : ℝ} :
    Corporations.Reciprocal C G l base K ↔ Torts.Reciprocal C G l base (fun _ => K) :=
  ⟨fun h => ⟨h.mean⟩, fun h => ⟨h.mean⟩⟩

theorem rescue_chance_eq {x y : W.Being} (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal)
    (hcx : copies x = 1) (hcy : copies y = 1) : C.chance x = C.chance y :=
  Contract.chance_eq_of_single hx hy hcx hcy

end Lex.ReciprocalRescue
