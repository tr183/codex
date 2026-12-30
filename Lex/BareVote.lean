import Lex.BareAnyTwo
import Lex.TieBreaks

namespace Lex.BareVote

open Finset Filter Contract ProcedureContract

section Laws

variable {W : World} {C : Contract W} {l l' : C.Law} {F L : Finset W.Being} {hi lo : C.State → ℝ}

theorem vote_sub (hd : Disjoint F L)
    (hF : ∀ s, ∀ b ∈ F, C.welfare l' s b = hi s ∧ C.welfare l s b = lo s)
    (hL : ∀ s, ∀ b ∈ L, C.welfare l' s b = lo s ∧ C.welfare l s b = hi s)
    (ho : ∀ s b, b ∉ F → b ∉ L → C.welfare l' s b = C.welfare l s b) {T : ℕ}
    (hT : ∀ b, b ∈ F ∨ b ∈ L → W.gen b ≤ T) (φ : ℝ → ℝ) :
    C.value T φ l' - C.value T φ l =
      (∑ b ∈ F, C.chance b - ∑ b ∈ L, C.chance b) * ∑ s ∈ C.states, C.prob s * (φ (hi s) - φ (lo s)) := by
  classical
  have hsub : F ∪ L ⊆ W.upto T := fun b hb => W.mem_upto.2 (hT b (Finset.mem_union.1 hb))
  rw [value_eq, value_eq, ← Finset.sum_sub_distrib, ← Finset.sum_subset hsub fun b _ hb => ?_, Finset.sum_union hd]
  · set K := ∑ s ∈ C.states, C.prob s * (φ (hi s) - φ (lo s)) with hK
    have e1 : ∀ b ∈ F, C.chance b * C.expect φ l' b - C.chance b * C.expect φ l b = C.chance b * K := fun b hb => by
      rw [← mul_sub]
      unfold Contract.expect
      rw [← Finset.sum_sub_distrib, hK]
      exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [(hF s b hb).1, (hF s b hb).2]; ring)
    have e2 : ∀ b ∈ L, C.chance b * C.expect φ l' b - C.chance b * C.expect φ l b = -(C.chance b * K) := fun b hb => by
      rw [← mul_sub, ← mul_neg]
      unfold Contract.expect
      rw [← Finset.sum_sub_distrib, hK, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [(hL s b hb).1, (hL s b hb).2]; ring)
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  · rw [Finset.mem_union, not_or] at hb
    simp only [Contract.expect, fun s => ho s b hb.1 hb.2, sub_self]

theorem vote_superior_iff (hd : Disjoint F L)
    (hF : ∀ s, ∀ b ∈ F, C.welfare l' s b = hi s ∧ C.welfare l s b = lo s)
    (hL : ∀ s, ∀ b ∈ L, C.welfare l' s b = lo s ∧ C.welfare l s b = hi s)
    (ho : ∀ s b, b ∉ F → b ∉ L → C.welfare l' s b = C.welfare l s b) (hle : ∀ s, lo s ≤ hi s)
    (hlt : ∃ s, lo s < hi s) : C.Superior l' l ↔ ∑ b ∈ L, C.chance b < ∑ b ∈ F, C.chance b := by
  classical
  have hev : ∀ᶠ T in atTop, ∀ b, b ∈ F ∨ b ∈ L → W.gen b ≤ T := by
    filter_upwards [(Filter.eventually_all_finset (F ∪ L)).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT b hb
    exact hT b (Finset.mem_union.2 hb)
  have hK : ∀ φ, Chooser φ → 0 ≤ ∑ s ∈ C.states, C.prob s * (φ (hi s) - φ (lo s)) := fun φ hφ =>
    Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hφ.1 (hle s)))
  constructor
  · rintro ⟨-, φ, hφ, h⟩
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    have h3 := vote_sub hd hF hL ho h2 φ
    by_contra hn
    push Not at hn
    have := mul_nonneg (sub_nonneg.2 hn) (hK φ hφ)
    nlinarith
  · intro h
    refine ⟨?_, id, chooser_id, ?_⟩
    · filter_upwards [hev] with T hT φ hφ
      have h3 := vote_sub hd hF hL ho hT φ
      have := mul_nonneg (sub_nonneg.2 h.le) (hK φ hφ)
      linarith
    · filter_upwards [hev] with T hT
      have h3 := vote_sub hd hF hL ho hT id
      obtain ⟨s₀, hs₀⟩ := hlt
      have hpos : 0 < ∑ s ∈ C.states, C.prob s * (id (hi s) - id (lo s)) :=
        Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hle s)))
          ⟨s₀, C.mem_states s₀, mul_pos (C.prob_pos s₀) (sub_pos.2 hs₀)⟩
      have := mul_pos (sub_pos.2 h) hpos
      linarith

theorem vote_not_justified (hd : Disjoint F L)
    (hF : ∀ s, ∀ b ∈ F, C.welfare l' s b = hi s ∧ C.welfare l s b = lo s)
    (hL : ∀ s, ∀ b ∈ L, C.welfare l' s b = lo s ∧ C.welfare l s b = hi s)
    (ho : ∀ s b, b ∉ F → b ∉ L → C.welfare l' s b = C.welfare l s b) (hle : ∀ s, lo s ≤ hi s)
    (hlt : ∃ s, lo s < hi s) (hf : l' ∈ C.feasible) (h : ∑ b ∈ L, C.chance b < ∑ b ∈ F, C.chance b) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf ((vote_superior_iff hd hF hL ho hle hlt).2 h)

end Laws

section Procedures

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf] {m : ℕ}
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin m}

def ByRank (μ : Ω → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin m) (φ : ℝ → ℝ)
    (h : Pf → Fin m → ℝ) : Prop :=
  ∀ p v x y, ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * (φ (u ω v y) - φ (u ω v x)) =
    h p (rank p v y) - h p (rank p v x)

theorem byRank_of_exch {φ : ℝ → ℝ} {c : Pf → Λ → Fin m → ℝ} (hEX : Exch μ u ballot rank φ c) (hN : Neutral c) (x₀ : Λ) :
    ByRank μ u ballot rank φ fun p k => ProcedureContract.mass μ ballot p * c p x₀ k := by
  intro p v x y
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hEX p v y, hEX p v x, hN p y x₀, hN p x x₀]

theorem pval_sub {φ : ℝ → ℝ} {h : Pf → Fin m → ℝ} (hR : ByRank μ u ballot rank φ h) (P Q : Pf → Λ) :
    pval μ w u ballot φ Q - pval μ w u ballot φ P =
      ∑ p, ∑ v, w v * (h p (rank p v (Q p)) - h p (rank p v (P p))) := by
  unfold pval
  rw [← Finset.sum_sub_distrib, ← Finset.sum_fiberwise univ ballot]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc ∑ ω ∈ univ.filter (fun ω => ballot ω = p), (μ ω * ∑ v, w v * φ (u ω v (Q (ballot ω))) -
        μ ω * ∑ v, w v * φ (u ω v (P (ballot ω))))
      = ∑ ω ∈ univ.filter (fun ω => ballot ω = p), ∑ v, w v * (μ ω * (φ (u ω v (Q p)) - φ (u ω v (P p)))) := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.1 hω).2, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, hR p v (P p) (Q p)]

end Procedures

section Two

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin 2}

theorem part_two (h : Fin 2 → ℝ) (p : Pf) (x y : Λ) :
    ∑ v, w v * (h (rank p v y) - h (rank p v x)) = (h 0 - h 1) * (stand w rank p y - stand w rank p x) := by
  have e : ∀ z : Λ, ∑ v, w v * h (rank p v z) = h 1 * ∑ v, w v + (h 0 - h 1) * stand w rank p z := fun z => by
    unfold stand
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hz : rank p v z = 0
    · rw [ite_eq_left hz, hz]; ring
    · rw [ite_eq_right hz, fin2_ne_zero hz]; ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e y, e x]
  ring

theorem majority_iff {h : (ℝ → ℝ) → Pf → Fin 2 → ℝ} (hR : ∀ φ, Chooser φ → ByRank μ u ballot rank φ (h φ))
    (h0 : ∀ φ, Chooser φ → ∀ p, h φ p 1 ≤ h φ p 0)
    (h1 : ∀ p, 0 < ProcedureContract.mass μ ballot p → h id p 1 < h id p 0)
    (hz : ∀ φ, Chooser φ → ∀ p, ¬ 0 < ProcedureContract.mass μ ballot p → h φ p 0 = h φ p 1) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ FollowsMajority μ w ballot rank P := by
  have key : ∀ φ, Chooser φ → ∀ Q, pval μ w u ballot φ Q - pval μ w u ballot φ P =
      ∑ p, (h φ p 0 - h φ p 1) * (stand w rank p (Q p) - stand w rank p (P p)) := fun φ hφ Q => by
    rw [pval_sub (hR φ hφ)]
    exact Finset.sum_congr rfl fun p _ => part_two (h φ p) p (P p) (Q p)
  constructor
  · intro hP p hp y
    by_contra hlt
    push Not at hlt
    have hup : ∀ φ, Chooser φ → pval μ w u ballot φ (Function.update P p y) - pval μ w u ballot φ P =
        (h φ p 0 - h φ p 1) * (stand w rank p y - stand w rank p (P p)) := fun φ hφ => by
      rw [key φ hφ, Finset.sum_eq_single p (fun q _ hq => by simp [Function.update_apply, hq]) (by simp)]
      simp
    refine hP (Function.update P p y) ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := mul_nonneg (sub_nonneg.2 (h0 φ hφ p)) (sub_nonneg.2 hlt.le)
      linarith [hup φ hφ]
    · have := mul_pos (sub_pos.2 (h1 p hp)) (sub_pos.2 hlt)
      linarith [hup id chooser_id]
  · rintro hP Q ⟨-, φ, hφ, hlt⟩
    have h2 : ∑ p, (h φ p 0 - h φ p 1) * (stand w rank p (Q p) - stand w rank p (P p)) ≤ 0 := by
      refine Finset.sum_nonpos fun p _ => ?_
      by_cases hp : 0 < ProcedureContract.mass μ ballot p
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (h0 φ hφ p)) (sub_nonpos.2 (hP p hp (Q p)))
      · rw [hz φ hφ p hp, sub_self, zero_mul]
    linarith [key φ hφ Q]

theorem draw_rejected {h : (ℝ → ℝ) → Pf → Fin 2 → ℝ} (hR : ∀ φ, Chooser φ → ByRank μ u ballot rank φ (h φ)) {p : Pf}
    (h0 : ∀ φ, Chooser φ → h φ p 1 ≤ h φ p 0) (h1 : h id p 1 < h id p 0) (P : Pf → Λ) {y : Λ}
    (hy : stand w rank p y < stand w rank p (P p)) {q : ℝ} (hq : 0 < q) :
    (∀ φ, Chooser φ → TieBreaks.drawVal μ w u ballot φ q P (Function.update P p y) ≤ pval μ w u ballot φ P) ∧
      TieBreaks.drawVal μ w u ballot id q P (Function.update P p y) < pval μ w u ballot id P := by
  have hup : ∀ φ, Chooser φ → pval μ w u ballot φ (Function.update P p y) - pval μ w u ballot φ P =
      (h φ p 0 - h φ p 1) * (stand w rank p y - stand w rank p (P p)) := fun φ hφ => by
    rw [pval_sub (hR φ hφ), Finset.sum_eq_single p (fun q _ hq => by simp [Function.update_apply, hq]) (by simp),
      part_two (h φ p)]
    simp
  constructor
  · intro φ hφ
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (h0 φ hφ)) (sub_nonpos.2 hy.le)
    have h3 := hup φ hφ
    have h4 := mul_nonpos_of_nonneg_of_nonpos hq.le (h3.le.trans this)
    unfold TieBreaks.drawVal
    linarith
  · have := mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 hy)
    have h4 := mul_neg_of_pos_of_neg hq ((hup id chooser_id).le.trans_lt this)
    unfold TieBreaks.drawVal
    linarith

theorem draw_free {φ : ℝ → ℝ} {h : Pf → Fin 2 → ℝ} (hR : ByRank μ u ballot rank φ h) (P : Pf → Λ) (p : Pf) {y : Λ}
    (hy : stand w rank p y = stand w rank p (P p)) (q : ℝ) :
    TieBreaks.drawVal μ w u ballot φ q P (Function.update P p y) = pval μ w u ballot φ P := by
  have h3 : pval μ w u ballot φ (Function.update P p y) - pval μ w u ballot φ P = 0 := by
    rw [pval_sub hR, Finset.sum_eq_single p (fun q _ hq => by simp [Function.update_apply, hq]) (by simp),
      part_two (h p)]
    simp [hy]
  unfold TieBreaks.drawVal
  linear_combination q * h3

end Two

theorem fishburn_rejects_condorcet {Ω Pf : Type*} [Fintype Ω] [Fintype Pf] [DecidableEq Pf] {μ : Ω → ℝ}
    {u : Ω → Fin 7 → Fin 3 → ℝ} {ballot : Ω → Pf} {rank : Pf → Fin 7 → Fin 3 → Fin 3} {h : (ℝ → ℝ) → Pf → Fin 3 → ℝ}
    (hR : ∀ φ, Chooser φ → ByRank μ u ballot rank φ (h φ)) {w0 : ℝ} (hw0 : 0 < w0) {p : Pf} (hp : rank p = fr)
    (h0 : ∀ φ, Chooser φ → h φ p 2 ≤ h φ p 1) (h1 : h id p 2 < h id p 1) (P : Pf → Fin 3) (hPa : P p = 0) :
    PSup μ (fun _ => w0) u ballot (Function.update P p 1) P := by
  have hup : ∀ φ, Chooser φ → pval μ (fun _ => w0) u ballot φ (Function.update P p 1) -
      pval μ (fun _ => w0) u ballot φ P = w0 * (h φ p 1 - h φ p 2) := fun φ hφ => by
    rw [pval_sub (hR φ hφ), Finset.sum_eq_single p (fun q _ hq => by simp [Function.update_apply, hq]) (by simp), hp,
      hPa]
    simp only [Function.update_self, Fin.sum_univ_seven, fr]
    simp
    ring
  exact ⟨fun φ hφ => by have := mul_nonneg hw0.le (sub_nonneg.2 (h0 φ hφ)); linarith [hup φ hφ],
    id, chooser_id, by have := mul_pos hw0 (sub_pos.2 h1); linarith [hup id chooser_id]⟩

section Example

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if (b.val < 3) = (l = true) then 6 else 4

example : (mk tab).Superior true false ∧ ¬ (mk tab).Justified false := by
  have hF : ∀ (s : (mk tab).State), ∀ b ∈ ({0, 1, 2} : Finset (Fin 5)), (mk tab).welfare true s b = 6 ∧
      (mk tab).welfare false s b = 4 := by
    intro s b hb
    show tab true s b = 6 ∧ tab false s b = 4
    fin_cases b <;> simp_all [tab]
  have hL : ∀ (s : (mk tab).State), ∀ b ∈ ({3, 4} : Finset (Fin 5)), (mk tab).welfare true s b = 4 ∧
      (mk tab).welfare false s b = 6 := by
    intro s b hb
    show tab true s b = 4 ∧ tab false s b = 6
    fin_cases b <;> simp_all [tab]
  have ho : ∀ (s : (mk tab).State) (b : Fin 5), b ∉ ({0, 1, 2} : Finset (Fin 5)) → b ∉ ({3, 4} : Finset (Fin 5)) →
      (mk tab).welfare true s b = (mk tab).welfare false s b := by
    intro s b h1 h2
    exfalso
    fin_cases b <;> simp_all
  have h : ∑ b ∈ ({3, 4} : Finset (Fin 5)), (mk tab).chance b < ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (mk tab).chance b := by
    show ∑ b ∈ ({3, 4} : Finset (Fin 5)), (1 : ℝ) < ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have e1 : ({3, 4} : Finset (Fin 5)).card = 2 := by decide
    have e2 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    rw [e1, e2]
    norm_num
  have hd : Disjoint ({0, 1, 2} : Finset (Fin 5)) {3, 4} := by decide
  exact ⟨(vote_superior_iff (C := mk tab) (hi := fun _ => 6) (lo := fun _ => 4) hd hF hL ho (fun _ => by norm_num)
      ⟨(0 : Fin 3), by norm_num⟩).2 h,
    vote_not_justified (C := mk tab) (hi := fun _ => 6) (lo := fun _ => 4) hd hF hL ho (fun _ => by norm_num)
      ⟨(0 : Fin 3), by norm_num⟩ trivial h⟩

end Example

end Lex.BareVote
