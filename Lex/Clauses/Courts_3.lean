import Lex.Clauses.Courts_2
import Lex.BenchmarkGaps
import Lex.CounterCourts
import Lex.PenalOrdersChildSupport
import Lex.StandardsBurdens
import Lex.Torts
import Lex.Evidence

open Finset

namespace Lex
namespace Clauses
namespace Courts

variable {W : World} {C : Contract W}

section K36

def K36_7 (f : ℕ → ℝ) (τ : ℝ) (j : ℕ) : Prop := (∀ k < j, f k ≤ τ) ∧ τ < f j

theorem K36_7_iff {f : ℕ → ℝ} (hf : StrictMono f) {τ : ℝ} {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    K36_7 f τ j ↔ ∀ k ≤ n, (τ < f k ↔ j ≤ k) := by
  rw [BenchmarkGaps.quota_iff hf hj1 hjn, K36_7]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 (j - 1) (by omega), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => (hf.monotone (by omega : k ≤ j - 1)).trans h1, h2⟩

end K36

section K38

def K38_1 (π D H : ℝ) : Prop := D / (D + H) < π

theorem K38_1_iff {π D H : ℝ} (hDH : 0 < D + H) : K38_1 π D H ↔ 0 < CriminalProcedure.detainGain π H D :=
  (CriminalProcedure.detain_iff hDH).symm

def K38_2 (F B : ℝ) : Prop := IsLeast {B' : ℝ | F ≤ B'} B

theorem K38_2_iff (F B : ℝ) : K38_2 F B ↔ IsLeast {B' : ℝ | ¬ CriminalProcedure.Flees F B'} B := by
  have e : {B' : ℝ | F ≤ B'} = {B' : ℝ | ¬ CriminalProcedure.Flees F B'} :=
    Set.ext fun B' => CriminalProcedure.bail_deters_iff.symm
  rw [K38_2, e]

end K38

section K40

def K40_3 (δ e S c : ℝ) : Prop := δ ≤ 1 - e - c / S

theorem K40_3_iff {δ e S c : ℝ} (hS : 0 < S) : K40_3 δ e S c ↔ ¬ CounterCourts.PleadsC ((1 - δ) * S) e S c :=
  (CounterCourts.plea_cap_with_cost_iff hS).symm

def K40_7 (P σ e S : ℝ) : Prop := P + σ ≤ e * (S + σ)

theorem K40_7_iff (P σ e S c : ℝ) :
    K40_7 P σ e S ↔ ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → CourtsGaps.penalInnocent ν (P + σ) e (S + σ) c ≤ e * (S + σ) :=
  PenalOrdersChildSupport.penal_stigma_safe_iff.symm

def K40_7n (σ e S : ℝ) : Prop := e * S < (1 - e) * σ

theorem K40_7n_iff (σ e S : ℝ) : K40_7n σ e S ↔ ∀ P : ℝ, 0 ≤ P → ¬ K40_7 P σ e S := by
  constructor
  · exact fun h => PenalOrdersChildSupport.penal_stigma_none_cap h
  · intro h
    by_contra hc
    unfold K40_7n at hc
    exact h 0 le_rfl (by unfold K40_7; linarith)

end K40

section K45

def K45_4 (cE cP pInc pCap : ℝ) : Prop := cE / (cE + cP) < pInc / (pInc + pCap)

theorem K45_4_iff {cE cP pInc pCap : ℝ} (hP : 0 < cP) (hE : 0 < cE) (hp : 0 < pInc + pCap) :
    K45_4 cE cP pInc pCap ↔ 0 < cP * pInc - cE * pCap :=
  (StandardsBurdens.incapacity_standard hP hE hp).symm

def K45_4h (cE cP : ℝ) : Prop := cP < cE

theorem K45_4h_iff {cE cP : ℝ} (hP : 0 < cP) (hE : 0 < cE) : K45_4h cE cP ↔ 1 / 2 < cE / (cE + cP) :=
  (StandardsBurdens.incapacity_standard_gt_half_iff hP hE).symm

end K45

section K54

variable {l l' : C.Law}

def K54_1_before (value burden : ℝ) : Prop := burden < value

def K54_1 (value burden : ℝ) : Prop := burden ≤ value

theorem K54_1_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) (hg : 0 < R.gain) :
    K54_1 R.gain R.burden ↔ C.Superior l' l :=
  ⟨fun h => R.superior_of_le hp hl h hg, fun hs => le_of_not_gt fun hn => R.not_superior hn hs⟩

theorem K54_1_before_gap (R : Lex.Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) (hg : 0 < R.gain) :
    (K54_1_before R.gain R.burden ↔ C.Superior l' l) ↔ R.burden ≠ R.gain :=
  reform_lt_gap (K54_1_iff R hp hl hg)

end K54

section K56

variable {X : Type*}

def K56_1 (c π : X → ℝ) (h : ℝ) (x : X) : Prop := ∃ y, c y - c x < (π x - π y) * h

theorem K56_1_iff {c π : X → ℝ} {h : ℝ} {x : X} : K56_1 c π h x ↔ ¬ Torts.EfficientCare c π h x :=
  Torts.hand_iff

end K56

end Courts
end Clauses
end Lex
