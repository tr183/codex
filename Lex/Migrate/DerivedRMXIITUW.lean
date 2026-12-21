import Lex.Migrate.PremisesW
import Lex.DerivedRMXII

namespace Lex.Migrate.DerivedRMXIITUW

open Contract Migrate.AxiomsW DerivedRMXII LambdaRatios

variable {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}

theorem charge_gain (X : ExternalityMP C G) (t : ℝ) (s : C.State) :
    total C G (X.law (tStar X.a X.h)) s - total C G (X.law t) s = (t - tStar X.a X.h) ^ 2 / 8 := by
  rw [X.total_eq, X.total_eq]
  unfold surplusM qm tStar
  ring

theorem charge_not_justified_W (X : ExternalityMP C G) [Nonempty C.State] (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hf : X.law (tStar X.a X.h) ∈ C.feasible) {t : ℝ}
    (hL : ∀ s, lossOf C G (X.law t) (X.law (tStar X.a X.h)) s ≤ L)
    (hc : CoverW lam L ((t - tStar X.a X.h) ^ 2 / 8)) : ¬ C.Justified (X.law t) :=
  not_justified_W hT hlam hf (fun s b hb => (X.out_eq t _ s b hb).le) (fun s => (charge_gain X t s).ge) hL hc

theorem pigou_charge_not_justified_W (X : ExternalityMP C G) [Nonempty C.State] (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hf : X.law (tStar X.a X.h) ∈ C.feasible)
    (hL : ∀ s, lossOf C G (X.law X.h) (X.law (tStar X.a X.h)) s ≤ L)
    (hc : CoverW lam L ((X.a - X.h) ^ 2 / 8)) : ¬ C.Justified (X.law X.h) :=
  charge_not_justified_W X hT hlam hf hL (by unfold tStar; convert hc using 2; ring)

theorem charge_fails_near {a h t c : ℝ} (hc0 : 0 < c) (ht : t ≠ tStar a h) (hL : c * |t - tStar a h| ≤ L)
    (hnear : |t - tStar a h| ≤ 6 * c / 25) :
    ∀ lam, Admitted lam → ¬ CoverW lam L ((t - tStar a h) ^ 2 / 8) := by
  have hd : 0 < |t - tStar a h| := abs_pos.2 (sub_ne_zero.2 ht)
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hc0 hd) hL
  refine (coverW_fails_iff hLpos).2 ?_
  have hsq : (t - tStar a h) ^ 2 = |t - tStar a h| ^ 2 := (sq_abs _).symm
  rw [hsq]
  nlinarith

end Lex.Migrate.DerivedRMXIITUW
