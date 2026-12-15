import Lex.Clauses.Courts_1
import Lex.NationalSecurity
import Lex.ProcedureError
import Lex.Profession
import Lex.BenchmarkGaps

open Finset

namespace Lex
namespace Clauses
namespace Courts

variable {W : World} {C : Contract W}

section K10

def K10_3 (h ρ S : ℝ) : Prop := S = h / ρ

theorem K10_3_iff {h ρ S : ℝ} (hρ : 0 < ρ) : K10_3 h ρ S ↔ ∀ g : ℝ, (g < ρ * S ↔ g < h) := by
  constructor
  · rintro rfl g
    exact NationalSecurity.internalized_deters_iff hρ
  · intro hg
    have e : ρ * S = h := by
      rcases lt_trichotomy (ρ * S) h with hl | he | hl
      · exact absurd ((hg (ρ * S)).2 hl) (lt_irrefl _)
      · exact he
      · exact absurd ((hg h).1 hl) (lt_irrefl _)
    unfold K10_3
    rw [← e, mul_div_cancel_left₀ S hρ.ne']

end K10

section K17

def K17_1 (v : ℝ) : Prop := 0 < v

theorem K17_1_iff (w k q q' H : ℝ) :
    K17_1 (q * H - k - q' * H) ↔ RulesPresumptions.lot id w q H < RulesPresumptions.inq id w k q' H := by
  unfold K17_1 RulesPresumptions.lot RulesPresumptions.inq
  simp only [id]
  constructor <;> intro h <;> linarith

theorem K17_1_post {π β α V S : ℝ} (hg : 0 < π * (1 - β)) (hi : 0 ≤ (1 - π) * α) (hV : 0 < V) (hS : 0 < S) :
    K17_1 (ProcedureError.retrialValue π β α V S 0 0) ↔ S / (S + V) < ProcedureError.post π β α :=
  ProcedureError.retrialValue_pos_iff_post hg hi hV hS

def K36_1 (t p : ℝ) : Prop := t < p

theorem K36_1_iff {S V g i : ℝ} (hc : 0 < S + V) (hp : 0 < g + i) :
    K36_1 (S / (S + V)) (g / (g + i)) ↔ S * i < V * g :=
  (Chooser.posterior_lt_iff hc hp).symm

def K17_2 (t p : ℝ) : Prop := t < p

theorem K17_2_iff {S V g i : ℝ} (hc : 0 < S + V) (hp : 0 < g + i) :
    K17_2 (S / (S + V)) (g / (g + i)) ↔ S * i < V * g :=
  K36_1_iff hc hp

end K17

section K25

def K25_2 (c D : ℝ) : Prop := c ≤ D

theorem K25_2_iff {φ : ℝ → ℝ} (hφ : StrictMono φ) {χA χV wA wV c D h : ℝ} (hχA : 0 < χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) :
    K25_2 c D ↔ DueProcess.measureThr φ χA χV wA wV c h ≤ DueProcess.measureThr φ χA χV wA wV D h := by
  have hm : StrictMono fun x => DueProcess.measureThr φ χA χV wA wV x h :=
    fun _ _ hxy => Policing.measureThr_strictMono hφ hχA hD hxy
  exact hm.le_iff_le.symm

end K25

section K35

def K35_2 (k x : ℝ) : Prop := k < x

theorem K35_2_iff (k e r L : ℝ) : K35_2 k (e * r * L) ↔ k + e * (1 - r) * L < e * L :=
  Profession.verify_pays_iff.symm

end K35

section K82

variable {l l' : C.Law}

theorem hearing_value_min_sub (H : BenchmarkGaps.Hearing C l l') {T : ℕ} (hP : H.parties ⊆ W.upto T)
    (hQ : H.payers ⊆ W.upto T) :
    C.value T (fun x => min x H.t) l' - C.value T (fun x => min x H.t) l = H.worth := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    Lex.Courts.sum_split H.disjoint hP hQ _ fun b hb hj => by
      rw [show C.expect (fun x => min x H.t) l' b = C.expect (fun x => min x H.t) l b from by
        unfold Contract.expect; exact Finset.sum_congr rfl fun s _ => by rw [H.other s b hb hj], sub_self]]
  have e2 : ∑ j ∈ H.payers, (C.chance j * C.expect (fun x => min x H.t) l' j -
      C.chance j * C.expect (fun x => min x H.t) l j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have e : C.expect (fun x => min x H.t) l' j = C.expect (fun x => min x H.t) l j := by
      unfold Contract.expect
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := H.progressive s j hj
      have h2 : H.t ≤ C.welfare l s j := by
        have := H.payer s j hj
        linarith [H.cost_nonneg s j]
      simp only [min_eq_right h1, min_eq_right h2]
    rw [e, sub_self]
  rw [e2, add_zero]
  unfold BenchmarkGaps.Hearing.worth
  refine Finset.sum_congr rfl fun b hb => ?_
  have e1 : C.expect (fun x => min x H.t) l' b = C.expect id l' b := by
    unfold Contract.expect
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [min_eq_left (H.party_le s b hb), id]
  have e0 : C.expect (fun x => min x H.t) l b = C.expect id l b := by
    unfold Contract.expect
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 := H.party_le s b hb
    have h2 := H.party_ge s b hb
    have h3 := H.voice_nonneg b hb
    simp only [min_eq_left (show C.welfare l s b ≤ H.t by linarith), id]
  rw [e1, e0, mul_sub]

theorem hearing_superior_of_le (H : BenchmarkGaps.Hearing C l l') (h : H.burden ≤ H.worth) (hw : 0 < H.worth) :
    C.Superior l' l :=
  ⟨H.prefers_iff.2 h, _, chooser_min H.t,
    (Lex.Courts.eventually_subset₂ H.parties H.payers).mono fun _ hT => by
      have := hearing_value_min_sub H hT.1 hT.2
      linarith⟩

theorem hearing_superior_iff (H : BenchmarkGaps.Hearing C l l') (hw : 0 < H.worth) :
    C.Superior l' l ↔ H.burden ≤ H.worth :=
  ⟨fun hs => H.prefers_iff.1 hs.1, fun h => hearing_superior_of_le H h hw⟩

theorem le_lt_gap {x y : ℝ} {P : Prop} (hP : x < y ↔ P) : ((x ≤ y) ↔ P) ↔ x ≠ y := by
  rw [← hP]
  constructor
  · intro h he
    have := h.1 (le_of_eq he)
    rw [he] at this
    exact lt_irrefl _ this
  · intro hne
    exact ⟨fun hle => lt_of_le_of_ne hle hne, le_of_lt⟩

def K82_1_before (worth cost : ℝ) : Prop := worth ≤ cost

def K82_1 (worth cost : ℝ) : Prop := worth < cost

theorem K82_1_iff (H : BenchmarkGaps.Hearing C l l') (hw : 0 < H.worth) :
    K82_1 H.worth H.burden ↔ ¬ C.Superior l' l := by
  rw [hearing_superior_iff H hw, not_le]
  exact Iff.rfl

theorem K82_1_before_gap (H : BenchmarkGaps.Hearing C l l') (hw : 0 < H.worth) :
    (K82_1_before H.worth H.burden ↔ ¬ C.Superior l' l) ↔ H.worth ≠ H.burden :=
  le_lt_gap (K82_1_iff H hw)

def K82_2_before (worth cost : ℝ) : Prop := cost < worth

def K82_2 (worth cost : ℝ) : Prop := cost ≤ worth

theorem K82_2_iff (H : BenchmarkGaps.Hearing C l l') (hw : 0 < H.worth) :
    K82_2 H.worth H.burden ↔ C.Superior l' l :=
  (hearing_superior_iff H hw).symm

theorem K82_2_before_gap (H : BenchmarkGaps.Hearing C l l') (hw : 0 < H.worth) :
    (K82_2_before H.worth H.burden ↔ C.Superior l' l) ↔ H.burden ≠ H.worth :=
  reform_lt_gap (K82_2_iff H hw)

end K82

end Courts
end Clauses
end Lex
