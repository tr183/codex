import Lex.Clauses.Qual.FeaturesMarket
import Lex.Subsidiarity
import Lex.Administration
import Lex.IPII

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M21

variable {W : World} {C : Contract W} {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def M21_jointLevel (J : Type*) [Fintype J] (σ : ℝ) : ℝ := Subsidiarity.joint (J := J) σ

def M21_2 (lown lint : C.Law) : Prop := C.ParetoBetter lint lown

theorem M21_2_iff {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0) (hJ : 2 ≤ Fintype.card J)
    {p : J → ℝ} (hp : Subsidiarity.LocalEquilibrium σ p) {lown lint : C.Law}
    (hown : ∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b))
    (hint : ∀ s b, C.welfare lint s b = Subsidiarity.spill σ (fun _ => M21_jointLevel J σ) (home b))
    (s₀ : C.State) (b₀ : W.Being) : M21_2 lown lint ↔ True :=
  iff_true_intro (Subsidiarity.spill_paretoBetter hσ hJ hp hown hint s₀ b₀)

end M21

def M86_2 (σ θ lam : ℝ) : Prop := Administration.hsv σ θ (lam * σ) ≤ Administration.hsv σ θ (σ - θ)

theorem M86_2_iff (σ θ lam : ℝ) : M86_2 σ θ lam ↔ True :=
  iff_true_intro (Administration.contractible_private_best σ θ lam).2

def M113_3 (w : IP.Work) : Prop := ∀ x, 0 < x → w.surplus x < w.surplus 0

theorem M113_3_iff (w : IP.Work) (hπ : 0 < w.prof) (hd : 0 < w.dwl) (h : w.cost ≤ w.own)
    (hv : w.cost < w.val + w.own) : M113_3 w ↔ True :=
  iff_true_intro fun _ hx => IPII.results_free w hπ hd h hv hx

def M113_4 (w : IP.Work) (ex q : ℝ) : Prop := w.surplus w.least < w.prizeSurplus ex q (w.leastPrize q)

theorem M113_4_iff (w : IP.Work) {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    M113_4 w ex q ↔ ex * w.prof < w.dwl * (1 - q) :=
  IPII.prize_for_goal_iff w hπ hq h

end Market
end Qual
end Clauses
end Lex
