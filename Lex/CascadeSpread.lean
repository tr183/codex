import Lex.CascadeSplitsIII
import Lex.CounterMarket
import Lex.MarketGapsII

namespace Lex.CascadeSpread

open Contract MinCascade CounterMarket
open Worlds.Gen3 (econS)

theorem wSpread_eq : wSpread = CascadeSplitsIII.spreadTable := rfl

theorem spread_cascade (I : Institutions (econS Bool Set.univ wSpread)) (t : ℝ) :
    (econS Bool Set.univ wSpread).Cascade I t = {true} :=
  CascadeSplitsIII.spread_cascade wSpread_eq ⟨costly_spread_both.1, costly_spread_both.2.1⟩ I t

theorem spread_dom (I : Institutions (econS Bool Set.univ wSpread)) (t : ℝ) :
    MinCascade.Dom (TieBreaks.tests (econS Bool Set.univ wSpread) I t) false true :=
  CascadeSplitsIII.spread_dom wSpread_eq ⟨costly_spread_both.1, costly_spread_both.2.1⟩ I t

theorem kind_rights {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} (l : Fin 4) :
    TieBreaks.Rights (MarketGapsII.Models.cK (kd := kd) (hna := hna)) l :=
  CascadePlain.equalRights_of_holds (fun _ _ => trivial) _

end Lex.CascadeSpread
