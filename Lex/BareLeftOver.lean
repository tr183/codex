import Lex.LambdaDerived
import Lex.Space
import Lex.IP
import Lex.LineagesII
import Lex.AbstractPremises

namespace Lex.BareLeftOver

open Finset

section Economy

open LambdaDerived

variable {ι : Type} [Fintype ι] (E : Economy ι) (x : Scheme ι)

theorem loss_iff : E.received x < E.paid x ↔
    0 < ∑ i, E.n i * (x.y i - x.c i) + ∑ i, E.n i * (E.V i - (x.y i - E.k i (x.y i))) := by
  have h1 := E.received_sub_paid x
  rw [E.total_split x] at h1
  have a : ∑ i, E.n i * (x.y i - x.c i) = - ∑ i, E.n i * (x.c i - x.y i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have b : ∑ i, E.n i * (E.V i - (x.y i - E.k i (x.y i))) = - ∑ i, E.n i * (x.y i - E.k i (x.y i) - E.V i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [a, b]
  constructor <;> intro h <;> linarith

theorem loss_of_one (hB : E.Balanced x) {i : ι} (h : x.y i - E.k i (x.y i) < E.V i) : E.received x < E.paid x := by
  rw [loss_iff]
  have hB' : ∑ i, E.n i * (x.c i - x.y i) ≤ 0 := hB
  have a : ∑ i, E.n i * (x.y i - x.c i) = - ∑ i, E.n i * (x.c i - x.y i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have b : 0 < ∑ i, E.n i * (E.V i - (x.y i - E.k i (x.y i))) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (E.n_pos j).le (by linarith [E.V_ge j (x.y j)]))
      ⟨i, Finset.mem_univ i, mul_pos (E.n_pos i) (by linarith)⟩
  linarith

end Economy

theorem race_near {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : ContinuousWithinAt c (Set.Iio t) t)
    (h : ∃ᶠ t' in nhdsWithin t (Set.Iio t), V - c t' ≤ 0) : V - c t ≤ 0 := by
  have hlim : Filter.Tendsto (fun t' => V - c t') (nhdsWithin t (Set.Iio t)) (nhds (V - c t)) :=
    tendsto_const_nhds.sub hc
  exact le_of_tendsto_of_frequently hlim h

example {V : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : ContinuousWithinAt c (Set.Iio t) t) (h : Space.NoPreempt V c t) :
    V - c t ≤ 0 :=
  race_near hc (eventually_nhdsWithin_of_forall fun t' ht' => h t' ht').frequently

section Lineages

variable {W W' : World} {C : Contract W} {C' : Contract W'}

theorem lineages_count [DecidableEq W.Lineage] {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal)
    (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V) {h : W.Being} (hh : W.kind h ≠ .animal) :
    ∑ b ∈ V, C.chance b = (V.image W.lineage).card * ((copies h : ℝ) * C.chance h) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image W.lineage) (g := W.lineage)
    (fun b hb => Finset.mem_image_of_mem _ hb), Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hL
  have e : V.filter (fun b => W.lineage b = W.lineage b₀) = (W.finite_lineage (W.lineage b₀)).toFinset := by
    ext b
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hcl b₀ hb₀ b h, h⟩⟩
  rw [e, C.standing_split, Nat.cast_one, one_mul, Contract.copies_mul_chance]
  exact C.persons_equal b₀ h (hV b₀ hb₀) hh

theorem new_lineages_add [DecidableEq W.Lineage] [DecidableEq W'.Lineage] {V : Finset W.Being}
    (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    (hone : (V.image W.lineage).card = 1) {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V') {n : ℕ}
    (hn : (V'.image W'.lineage).card = 1 + n) {h : W.Being} (hh : W.kind h ≠ .animal) {h' : W'.Being}
    (hh' : W'.kind h' ≠ .animal) :
    (∑ b ∈ V, C.chance b) / ((copies h : ℝ) * C.chance h) = 1 ∧
      (∑ b ∈ V', C'.chance b) / ((copies h' : ℝ) * C'.chance h') = 1 + n := by
  have p : (0 : ℝ) < (copies h : ℝ) * C.chance h :=
    mul_pos (by exact_mod_cast copies_pos h) (C.chance_pos h)
  have p' : (0 : ℝ) < (copies h' : ℝ) * C'.chance h' :=
    mul_pos (by exact_mod_cast copies_pos h') (C'.chance_pos h')
  rw [lineages_count hV hcl hh, lineages_count hV' hcl' hh', hone, hn]
  exact ⟨by rw [Nat.cast_one, one_mul, div_self p.ne'], by
    rw [mul_div_assoc, div_self p'.ne', mul_one]; push_cast; ring⟩

end Lineages

noncomputable def openWork : IP.Work := ⟨10, 0, 2, 4, 0⟩

theorem free_term : openWork.least = 1 / 2 ∧ openWork.surplus (1 / 2) = 8 ∧ openWork.surplus 1 = 8 ∧
    0 < openWork.prof ∧ 0 < openWork.val + openWork.own - openWork.cost - openWork.dwl * openWork.least ∧
      openWork.cost - openWork.own ≤ openWork.prof := by
  have l : openWork.least = 1 / 2 := by
    unfold IP.Work.least openWork; norm_num
  have a : openWork.Made (1 / 2) := by unfold IP.Work.Made openWork; norm_num
  have b : openWork.Made 1 := by unfold IP.Work.Made openWork; norm_num
  refine ⟨l, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IP.Work.surplus; rw [ite_eq_left a]; unfold openWork; norm_num
  · unfold IP.Work.surplus; rw [ite_eq_left b]; unfold openWork; norm_num
  · unfold openWork; norm_num
  · unfold openWork; norm_num
  · unfold openWork; norm_num

theorem honest_differs : let a : Unit → Fin 2 → ℝ := fun _ r => if r = 0 then 1 else 2
    let rep : Fin 2 → Fin 2 := id
    a () (rep 0) ≠ a () (rep 1) ∧ ¬ AbstractPremises.ReportsBest a (fun _ : Fin 2 => ()) rep := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h 0 1
  norm_num at this

end Lex.BareLeftOver

#print axioms Lex.BareLeftOver.loss_iff
#print axioms Lex.BareLeftOver.loss_of_one
#print axioms Lex.BareLeftOver.race_near
#print axioms Lex.BareLeftOver.lineages_count
#print axioms Lex.BareLeftOver.new_lineages_add
#print axioms Lex.BareLeftOver.free_term
#print axioms Lex.BareLeftOver.honest_differs
