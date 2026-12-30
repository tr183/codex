import Lex.BareCourtMenu

namespace Lex.BareCourtTax

open Finset Contract Filter BareAnyTwo BareReform BareTaxByClass BareCourtMenu

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being} {lo hi : ℝ} {a r : C.State → W.Being → ℝ}

theorem one_class_iff (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x)
    (h : Within C S (fun _ : Unit => lo) (fun _ => hi) (fun _ => ()) (fun _ _ => ()) (fun _ _ => ()) (C.welfare l) a r (C.welfare l'))
    (hG : 0 < spared C S (fun _ => ()) (fun _ _ => ()) (C.welfare l) a r ())
    (hs : ∃ m, (∀ s, ∀ x ∈ S, C.welfare l' s x < r s x → m ≤ C.welfare l' s x) ∧
      0 < ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) m - min (C.welfare l i.1 i.2) m)) :
    C.Superior l' l ↔ paid C S (fun _ _ => ()) r (C.welfare l') () ≤ spared C S (fun _ => ()) (fun _ _ => ()) (C.welfare l) a r () := by
  refine key_superior_iff (T := {()}) ho h (fun x _ => ⟨Finset.mem_singleton_self _, fun s => ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩⟩) hG
    (Finset.sum_singleton _ _) (Finset.sum_singleton _ _) (fun n => by cases n; exact hG.le) (fun n => ?_) hs
  cases n
  rw [div_self hG.ne', mul_one]

theorem one_class_prefers_iff (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x)
    (h : Within C S (fun _ : Unit => lo) (fun _ => hi) (fun _ => ()) (fun _ _ => ()) (fun _ _ => ()) (C.welfare l) a r (C.welfare l'))
    (hG : 0 < spared C S (fun _ => ()) (fun _ _ => ()) (C.welfare l) a r ()) :
    C.Prefers l' l ↔ paid C S (fun _ _ => ()) r (C.welfare l') () ≤ spared C S (fun _ => ()) (fun _ _ => ()) (C.welfare l) a r () := by
  refine key_iff (T := {()}) ho h (fun x _ => ⟨Finset.mem_singleton_self _, fun s => ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩⟩) hG
    (Finset.sum_singleton _ _) (Finset.sum_singleton _ _) (fun n => by cases n; exact hG.le) (fun n => ?_)
  cases n
  rw [div_self hG.ne', mul_one]

section Numbers

open SmallTable

noncomputable def layers (c : ℝ) (k s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if (s = 0 ∧ k ≠ 2) ∨ (s = 1 ∧ k = 0) then 6 else 10) else if b = 3 then (if k = 0 then 20 else if k = 1 then 19 else 19 - c) else 9

noncomputable def decided (_ : Fin 3) (b : Fin 5) : ℝ := if b = 2 then 10 else if b = 3 then 19 else 9

theorem party (c : ℝ) (s : Fin 3) : layers c 0 s 2 = (if s = 0 ∨ s = 1 then 6 else 10) ∧ layers c 1 s 2 = (if s = 0 then 6 else 10) ∧ layers c 2 s 2 = 10 ∧ decided s 2 = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [layers, decided]

theorem payer (c : ℝ) (s : Fin 3) : layers c 0 s 3 = 20 ∧ layers c 1 s 3 = 19 ∧ layers c 2 s 3 = 19 - c ∧ decided s 3 = 19 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [layers, decided]

theorem rest (c : ℝ) (s : Fin 3) {b : Fin 5} (hb : b ∉ ({2, 3} : Finset (Fin 5))) (k k' : Fin 3) : layers c k s b = layers c k' s b := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [layers, hb.1, hb.2]

variable {K : Type*} [DecidableEq K]

theorem layers_paid (c : ℝ) (e n : K) :
    paid (mk (layers c)) ({2, 3} : Finset (Fin 5)) (fun _ _ => e) decided ((mk (layers c)).welfare (2 : Fin 3)) n = if n = e then 3 * c else 0 := by
  unfold paid
  split_ifs with hn
  · rw [Finset.filter_true_of_mem fun _ _ => hn.symm]
    refine (two_three fun s b => (1 : ℝ) * 1 * (decided s b - layers c 2 s b)).trans ?_
    simp only [(party c _).2.2.1, (party c _).2.2.2, (payer c _).2.2.1, (payer c _).2.2.2]; ring
  · rw [Finset.filter_false_of_mem fun _ _ h => hn h.symm, Finset.sum_empty]

theorem layers_spared (c : ℝ) (e n : K) :
    spared (mk (layers c)) ({2, 3} : Finset (Fin 5)) (fun _ => e) (fun _ _ => e) ((mk (layers c)).welfare (1 : Fin 3)) decided decided n = if n = e then 4 else 0 := by
  unfold spared
  rw [Finset.sum_eq_zero (s := ((mk (layers c)).states ×ˢ ({2, 3} : Finset (Fin 5))).filter _) fun i _ => by simp, add_zero]
  split_ifs with hn
  · rw [Finset.filter_true_of_mem fun _ _ => hn.symm, Finset.sum_pair (by decide)]
    unfold own
    show (1 : ℝ) * (∑ s : Fin 3, 1 * (decided s 2 - layers c 1 s 2)) + 1 * (∑ s : Fin 3, 1 * (decided s 3 - layers c 1 s 3)) = 4
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [(party c _).2.1, (party c _).2.2.2, (payer c _).2.1, (payer c _).2.2.2]
    norm_num
  · rw [Finset.filter_false_of_mem fun _ _ h => hn h.symm, Finset.sum_empty]

omit [DecidableEq K] in

theorem layers_within {c : ℝ} (h0 : 0 < c) (hc : c ≤ 9) (e : K) : Within (mk (layers c)) ({2, 3} : Finset (Fin 5)) (fun _ : K => 6) (fun _ => 10) (fun _ => e) (fun _ _ => e)
    (fun _ _ => e) ((mk (layers c)).welfare (1 : Fin 3)) decided decided ((mk (layers c)).welfare (2 : Fin 3)) := by
  refine ⟨fun x hx => Or.inl fun s => ?_, fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun s x hx => ?_⟩
  · show (layers c 1 s x < decided s x → layers c 1 s x ≤ 6 ∧ decided s x ≤ 10) ∧ (decided s x < layers c 1 s x → 6 ≤ decided s x ∧ 10 ≤ layers c 1 s x)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [(party c s).2.1, (party c s).2.2.2]; split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hx, (payer c s).2.1, (payer c s).2.2.2]; norm_num
  · show layers c 2 s x ≤ decided s x ∧ (layers c 2 s x < decided s x → 6 ≤ layers c 2 s x ∧ 10 ≤ decided s x)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [(party c s).2.2.1, (party c s).2.2.2]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
    · rw [Finset.mem_singleton.1 hx, (payer c s).2.2.1, (payer c s).2.2.2]; exact ⟨by linarith, fun _ => ⟨by linarith, by norm_num⟩⟩

theorem layers_low {c : ℝ} (hc : c ≤ 9) : ∃ m, (∀ s, ∀ x ∈ ({2, 3} : Finset (Fin 5)), (mk (layers c)).welfare (2 : Fin 3) s x < decided s x → m ≤ (mk (layers c)).welfare (2 : Fin 3) s x) ∧
    0 < ∑ i ∈ (mk (layers c)).states ×ˢ ({2, 3} : Finset (Fin 5)), (mk (layers c)).prob i.1 * (mk (layers c)).chance i.2 *
      (min (decided i.1 i.2) m - min ((mk (layers c)).welfare (1 : Fin 3) i.1 i.2) m) := by
  refine ⟨10, fun s x hx _ => ?_, ?_⟩
  · show 10 ≤ layers c 2 s x
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [(party c s).2.2.1]
    · rw [Finset.mem_singleton.1 hx, (payer c s).2.2.1]; linarith
  · refine lt_of_lt_of_eq ?_ (two_three fun s b => (1 : ℝ) * 1 * (min (decided s b) 10 - min (layers c 1 s b) 10)).symm
    simp only [(party c _).2.1, (party c _).2.2.2, (payer c _).2.1, (payer c _).2.2.2]
    norm_num

theorem numbers_one_class {c : ℝ} (h0 : 0 < c) (hc : c ≤ 9) : (mk (layers c)).Superior (2 : Fin 3) (1 : Fin 3) ↔ 3 * c ≤ 4 := by
  have k := one_class_iff (C := mk (layers c)) (l := (1 : Fin 3)) (l' := (2 : Fin 3)) (fun s x hx => rest c s hx 2 1) (layers_within h0 hc ()) (by rw [layers_spared]; norm_num) (layers_low hc)
  rwa [layers_paid, layers_spared, ite_eq_left rfl, ite_eq_left rfl] at k

example {c : ℝ} (h0 : 0 < c) (hc : c ≤ 9) : (mk (layers c)).Prefers (2 : Fin 3) (1 : Fin 3) ↔ 3 * c ≤ 4 := by
  have k := one_class_prefers_iff (C := mk (layers c)) (l := (1 : Fin 3)) (l' := (2 : Fin 3)) (fun s x hx => rest c s hx 2 1) (layers_within h0 hc ()) (by rw [layers_spared]; norm_num)
  rwa [layers_paid, layers_spared, ite_eq_left rfl, ite_eq_left rfl] at k

end Numbers

end Lex.BareCourtTax

#print axioms Lex.BareCourtTax.one_class_iff
#print axioms Lex.BareCourtTax.one_class_prefers_iff
#print axioms Lex.BareCourtTax.numbers_one_class
