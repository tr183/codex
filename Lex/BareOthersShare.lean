import Lex.BareQuota

open Finset

namespace Lex.BareOthersShare

open Lex.ProcedureContract Lex.BareLastStep Lex.BareShare Lex.BareQuota

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {m M : ℝ}

theorem beats_all_others (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hm : 0 < m) (hmM : m ≤ M)
    {G : Ω → V → Prop} (hG : ∀ ω v, ballot ω = p → G ω v → u ω v y + m ≤ u ω v x)
    (hstart : ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G ω v → u ω' v' x < u ω' v' y → u ω v y ≤ u ω' v' x)
    (hM : cost μ w u ballot p x y ≤ M * counted μ w ballot p (fun ω v => ¬ G ω v))
    (h : M * counted μ w ballot p (fun ω v => ¬ G ω v) < m * counted μ w ballot p G) : BeatsOn μ w u ballot p x y := by
  classical
  have hW : ∀ i : Ω × V, 0 ≤ μ i.1 * w i.2 := fun i => mul_nonneg (hμ _) (hw _)
  have hc : ∀ G : Ω → V → Prop, counted μ w ballot p G = ∑ i ∈ at_ V ballot p, if G i.1 i.2 then μ i.1 * w i.2 else 0 :=
    fun G => by unfold counted; rw [Finset.sum_filter]
  have hb : behind μ w u ballot p y x =
      ∑ i ∈ at_ V ballot p, if u i.1 i.2 x < u i.1 i.2 y then μ i.1 * w i.2 else 0 := by
    unfold behind up at_; rw [Finset.sum_filter]
  have h0 : 0 ≤ counted μ w ballot p G := Finset.sum_nonneg fun i _ => mul_nonneg (hμ _) (hw _)
  have hle : behind μ w u ballot p y x ≤ counted μ w ballot p (fun ω v => ¬ G ω v) := by
    rw [hb, hc]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases h3 : u i.1 i.2 x < u i.1 i.2 y
    · have h4 : ¬ G i.1 i.2 := fun h4 => by linarith [hG i.1 i.2 (mem_at.1 hi) h4]
      simp [h3, h4]
    · by_cases h4 : G i.1 i.2 <;> simp [h3, h4, hW i]
  have hMpos : 0 < M := hm.trans_le hmM
  have hlt : counted μ w ballot p (fun ω v => ¬ G ω v) ≤ counted μ w ballot p G :=
    le_of_mul_le_mul_left (h.le.trans (mul_le_mul_of_nonneg_right hmM h0)) hMpos
  exact beatsOn_of_counted hμ hw hm hG hstart (hle.trans hlt) (hM.trans h.le) (Or.inr (hM.trans_lt h))

theorem must_adopt_all_others (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x : Λ} {m M : Λ → ℝ} (hm : ∀ y, y ≠ x → 0 < m y)
    (hmM : ∀ y, y ≠ x → m y ≤ M y) {G : Λ → Ω → V → Prop}
    (hG : ∀ y, y ≠ x → ∀ ω v, ballot ω = p → G y ω v → u ω v y + m y ≤ u ω v x)
    (hstart : ∀ y, y ≠ x → ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G y ω v → u ω' v' x < u ω' v' y → u ω v y ≤ u ω' v' x)
    (hM : ∀ y, y ≠ x → cost μ w u ballot p x y ≤ M y * counted μ w ballot p (fun ω v => ¬ G y ω v))
    (h : ∀ y, y ≠ x → M y * counted μ w ballot p (fun ω v => ¬ G y ω v) < m y * counted μ w ballot p (G y)) {P : Pf → Λ}
    (hP : ∀ Q, ¬ PSup μ w u ballot Q P) : P p = x := by
  by_contra hne
  exact not_beaten hP p x (beats_all_others hμ hw (hm _ hne) (hmM _ hne) (hG _ hne) (hstart _ hne) (hM _ hne) (h _ hne))

theorem share_iff {a b : ℝ} (hm : 0 < m) (hM : 0 < M) : M * b < m * a ↔ M / (m + M) * (a + b) < a := by
  have h : 0 < m + M := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ h]
  constructor <;> intro h <;> nlinarith

noncomputable def five (_ : Unit) (v : Fin 5) (l : Bool) : ℝ := if l then ![1, 1, 1, 0, 0] v else ![0, 0, 0, 1, 0] v

example {P : Unit → Bool} (hP : ∀ Q, ¬ PSup (fun _ : Unit => (1 : ℝ)) (fun _ : Fin 5 => 1) five (fun _ => ()) Q P) : P () = true := by
  classical
  have hc : ∀ G : Unit → Fin 5 → Prop, counted (fun _ : Unit => (1 : ℝ)) (fun _ : Fin 5 => 1) (fun _ => ()) () G =
      ∑ v : Fin 5, if G () v then (1 : ℝ) else 0 := fun G => by
    unfold counted at_
    rw [Finset.sum_filter, Finset.sum_product]
    simp
  have hk : cost (fun _ : Unit => (1 : ℝ)) (fun _ : Fin 5 => 1) five (fun _ => ()) () true false = 1 := by
    unfold cost toll at_
    rw [Finset.sum_filter, Finset.sum_product]
    simp only [Fin.sum_univ_five, five]
    norm_num
  refine must_adopt_all_others (m := fun _ => 1) (M := fun _ => 1) (G := fun _ _ v => v.val < 3) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun _ _ => one_pos) (fun _ _ => le_rfl) ?_ ?_ ?_ ?_ hP
  · intro y hy ω v _ hv
    have : y = false := by simpa using hy
    subst this
    fin_cases v <;> simp_all [five]
  · intro y hy ω v ω' v' _ _ hv hl
    have : y = false := by simpa using hy
    subst this
    fin_cases v <;> fin_cases v' <;> simp_all [five]
  · intro y hy
    have : y = false := by simpa using hy
    subst this
    rw [hk, hc]
    simp only [Fin.sum_univ_five]
    norm_num
  · intro y hy
    rw [hc, hc]
    simp only [Fin.sum_univ_five]
    norm_num

end Lex.BareOthersShare

#print axioms Lex.BareOthersShare.beats_all_others
#print axioms Lex.BareOthersShare.must_adopt_all_others
#print axioms Lex.BareOthersShare.share_iff
