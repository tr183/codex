import Lex.BareTreatyCases
import Lex.BareTransfers
import Lex.SmallTable

namespace Lex.BareTreatyMore

open Finset Contract BareTransfers

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem treaty_from_spill [Nonempty C.State] (hG : G.Nonempty) {f h : ℝ → ℝ} {a r : ℝ} (hbest : ∀ x, f x ≤ f a) (hf : DifferentiableAt ℝ f a)
    (hh : HasDerivAt h r a) (hr : 0 < r) {κ : C.State → ℝ} {lN : C.Law} (all : ∀ s, ∑ b ∈ G, C.welfare lN s b = f a + h a + κ s) :
    ∃ x, f a + h a < f x + h x ∧ (∀ s, ∃ y : W.Being → ℝ, ∑ b ∈ G, y b = f x + h x + κ s ∧ ∀ b ∈ G, C.welfare lN s b ≤ y b) ∧
      ∀ lT lU, (∀ s, ∑ b ∈ G, C.welfare lT s b = f x + h x + κ s) → (∀ s, ∀ b ∈ G, C.welfare lN s b ≤ C.welfare lT s b) →
        (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lN s b) → (∀ s b, C.welfare lU s b = C.welfare lN s b) →
        C.Superior lT lN ∧ C.Superior lT lU := by
  obtain ⟨x, hx⟩ := BareTreatyCases.spill_improves hbest hf hh hr
  refine ⟨x, hx, fun s => ?_, fun lT lU hT hin hout hU => ?_⟩
  · obtain ⟨y, h1, h2, -⟩ := (BareOneNumber.share_iff hG (C.welfare lN s) (f x + h x + κ s)).2 (by rw [all s]; linarith)
    exact ⟨y, h1, h2⟩
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    have e : C.welfare lU = C.welfare lN := by funext s b; exact hU s b
    have lt : ∑ b ∈ G, C.welfare lN s b < ∑ b ∈ G, C.welfare lT s b := by rw [hT s, all s]; linarith
    exact ⟨(BareOneNumber.handed_out_superior_iff hin hout).2 ⟨s, lt⟩,
      (BareOneNumber.handed_out_superior_iff (l := lU) (by rw [e]; exact hin) (by rw [e]; exact hout)).2 ⟨s, by rw [e]; exact lt⟩⟩

theorem lower_total_repaid {lam : ℝ} (h : Repaid C G lam l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hrise : (lam - 1) * ∑ s ∈ C.states, C.prob s * lossOf C G l l' s <
      ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s)) : ¬ C.Justified l := by
  refine not_justified_of_repaid_mean h hout ?_
  have e : ∀ s, C.prob s * gainOf C G l l' s = C.prob s * (total C G l' s - total C G l s) + C.prob s * lossOf C G l l' s := fun s => by
    have := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
    rw [← this]; ring
  have e2 : ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s) = lam * ∑ s ∈ C.states, C.prob s * lossOf C G l l' s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, e2]
  linarith

theorem justified_total_of_acts {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {w : C.State → ι → ℝ} {go ok : C.State → ι → Prop} {lE : C.Law}
    (hS : Contract.Sorting w ok) (hE : Contract.Alloc C G lE I base w ok) (hl : Contract.Alloc C G l I base w go)
    (hP : Repaid C G 1 l lE) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b) (hj : C.Justified l) (s : C.State) :
    total C G l s = total C G lE s := by
  classical
  have eE : ∀ s, total C G lE s = base s + ∑ i ∈ I, max (w s i) 0 := fun s => by
    rw [hE.total_eq s]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    unfold Contract.gated
    split_ifs with h
    · rw [max_eq_left (hS.pass s i h)]
    · rw [max_eq_right (hS.fail s i h)]
  have hle : ∀ s, total C G l s ≤ total C G lE s := fun s => by rw [eE s]; exact BareTreatyCases.total_le_of_acts hl s
  by_contra hne
  exact not_justified_of_repaid_one hP hout hle ⟨s, lt_of_le_of_ne (hle s) hne⟩ hj

section Numbers

open SmallTable

noncomputable def airTab (l : Option ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b.val < 2 then 5 + (match l with | none => 0 | some x => (2 * x - x ^ 2) / 2) else 3

example : ∃ x : ℝ, (mk airTab).Superior (some x) none := by
  have : Nonempty (mk airTab).State := ⟨(0 : Fin 3)⟩
  have hm : ∀ b : Fin 5, b ∈ ({0, 1} : Finset (Fin 5)) ↔ b.val < 2 := by decide
  have hs : ∀ (l : Option ℝ) (s : Fin 3), ∑ b ∈ ({0, 1} : Finset (Fin 5)), airTab l s b = airTab l s 0 + airTab l s 1 :=
    fun l s => Finset.sum_pair (by decide)
  obtain ⟨x, hx, -, h⟩ := treaty_from_spill (C := mk airTab) (G := ({0, 1} : Finset (Fin 5))) ⟨(0 : Fin 5), by decide⟩ (f := fun x => -x ^ 2)
    (h := fun x => 2 * x) (a := 0) (r := 2) (fun x => by nlinarith [sq_nonneg x]) (by fun_prop)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)) (by norm_num) (κ := fun _ => 10) (lN := none) (fun s => by
      refine (hs none s).trans ?_
      norm_num [airTab])
  refine ⟨x, (h (some x) none (fun s => (hs (some x) s).trans ?_) (fun s b hb => ?_) (fun s b hb => ?_) fun s b => rfl).1⟩
  · norm_num [airTab]; ring
  · show airTab none s b ≤ airTab (some x) s b
    have h2 := (hm b).1 hb
    simp only [airTab, h2, ite_true]
    nlinarith
  · show airTab (some x) s b = airTab none s b
    have h2 : ¬ b.val < 2 := fun h => hb ((hm b).2 h)
    simp only [airTab, h2, ite_false]

example : ¬ (Worlds.Gen3.econS (Option Bool) Set.univ Models.wFlat).Justified (some false) := by
  have ht : ∀ (l : Option Bool) (s : Fin 3), total (Worlds.Gen3.econS (Option Bool) Set.univ Models.wFlat) {0, 1} l s = Models.wFlat l s 0 + Models.wFlat l s 1 :=
    fun l s => Finset.sum_pair (by decide)
  refine lower_total_repaid Models.flat_payment.1 (fun s b hb => ?_) ?_
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [Models.wFlat]
  · rw [sub_self, zero_mul]
    refine Finset.sum_pos (fun s _ => mul_pos (Contract.prob_pos _ s) ?_) ⟨(0 : Fin 3), Contract.mem_states _ _⟩
    rw [ht, ht]
    fin_cases s <;> norm_num [Models.wFlat]

end Numbers

end Lex.BareTreatyMore
