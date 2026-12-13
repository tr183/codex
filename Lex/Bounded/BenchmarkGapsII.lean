/-
Lex.Bounded.BenchmarkGapsII: the results of `Lex.BenchmarkGapsII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.BenchmarkGapsII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.BenchmarkGapsII
import Lex.BoundedTransfers

open Finset


namespace Lex.BenchmarkGapsII.Bounded
variable {J : Type*} [Fintype J]

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(I67(1)) A profile of terms other than the coordinated one is rejected (every chooser, given transfers within reach).**
Under the transfers premise (I3(3)) for the beings `G` of the polities, where a law's total is `κ s` plus the world's
welfare under its profile, a law whose profile `x` is not the coordinated profile `xs` is not justified when the law
with `xs` is feasible and leaves no one outside `G` worse off. -/
theorem profile_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a : ℝ} {m e x xs : J → ℝ} (hT : Contract.BoundedTransfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hne : x ≠ xs) : ¬ C.Justified lx :=
  Contract.BoundedTransfers.not_justified_of_total hT hlo hout hx ho (wW_lt hopt hme hne)

end Lex.BenchmarkGapsII.Bounded

namespace Lex.BenchmarkGapsII.Bounded
variable {J : Type*} [Fintype J]

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(I67(1)) Where costs differ, one uniform world term is rejected (every chooser, given transfers within reach).** The case of
`profile_not_justified` for a uniform profile: with two polities whose costs of protection differ, every uniform term
is beaten by the coordinated non-uniform profile. -/
theorem uniform_not_justified [Nonempty C.State] {G : Finset W.Being} {lu lo : C.Law} {κ : C.State → ℝ}
    {a u : ℝ} {m e xs : J → ℝ} (hT : Contract.BoundedTransfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lu s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lu s = κ s + wW a m e (fun _ => u))
    (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hgap : a - worldTerm m xs ≠ 0) {i j : J} (hij : e i ≠ e j) :
    ¬ C.Justified lu :=
  profile_not_justified hT hlo hout hx ho hopt hme (uniform_not_opt hopt hgap hij u)

end Lex.BenchmarkGapsII.Bounded

namespace Lex.BenchmarkGapsII.Bounded
variable {J : Type*} [Fintype J]

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(I67(1)) Terms set alone are rejected (every chooser, given transfers within reach).** A law under which some polity of less
than the whole market sets its own best term (`nash_not_opt`) is not justified when the coordinated profile is
feasible. -/
theorem nash_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a p : ℝ} {m e θ x xs : J → ℝ} {j : J} (hT : Contract.BoundedTransfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hm1 : m j < 1) (hp : 0 ≤ p * (1 - θ j))
    (hgap : 0 < a - worldTerm m x) (hN : e j * x j = m j * (a - worldTerm m x) - p * (1 - θ j)) :
    ¬ C.Justified lx :=
  profile_not_justified hT hlo hout hx ho hopt hme fun h => nash_not_opt hm1 hp hgap hN (h ▸ hopt)

end Lex.BenchmarkGapsII.Bounded

namespace Lex.BenchmarkGapsII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(X8) Given transfers, every rate on the responsive part but the best is rejected (every chooser).** Under the
transfers premise (I3(3)) for the beings `G` of the families `ι` (capacities `k i > 0`, one altruism `β > 0`), where the
rate `τ`'s law gives `G` the total `κ s + ∑ famTot`, and the law at `tauStar` is feasible and changes nothing outside
`G`: every rate `τ ≠ tauStar` is not justified. -/
theorem rate_not_justified [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i)
    {η ω β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hT : Contract.BoundedTransfers C G) (hf : inhL (tauStar η ω β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot η ω β (k i) τ) {τ : ℝ}
    (hτ : τ ≠ tauStar η ω β) : ¬ C.Justified (inhL τ) :=
  Contract.BoundedTransfers.not_justified_of_total hT hf (fun s b hb => (hout _ _ s b hb).le) (htot τ)
    (htot (tauStar η ω β))
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => fam_lt (hk i) hβ.ne' hτ)

end Lex.BenchmarkGapsII.Bounded

namespace Lex.BenchmarkGapsII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(X8) The zero rate is rejected behind the veil, given transfers within reach (every chooser)**: with `η = ω = 1` the best
rate is `−1/β < 0` (`tauStar_veil`), so zero is not it. -/
theorem zero_rate_not_justified [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ}
    (hk : ∀ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hT : Contract.BoundedTransfers C G) (hf : inhL (tauStar 1 1 β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot 1 1 β (k i) τ) :
    ¬ C.Justified (inhL 0) :=
  rate_not_justified hk hβ hT hf hout htot fun h => by linarith [(tauStar_veil hβ).2]

end Lex.BenchmarkGapsII.Bounded

