import Lex.BareAnySchedule
import Lex.SmallTable

namespace Lex.BareAllGain

open Finset Contract BareAnySchedule

section Finite

variable {ι A : Type*} {G : Finset ι} {val : ι → A → ℝ} {cost : A → ℝ} {ν : ι → ℝ} {E : ℝ} {c : ι → ℝ} {x : ι → A}

def AllGain (G : Finset ι) (val : ι → A → ℝ) (ν : ι → ℝ) (cost : A → ℝ) (E : ℝ) (c : ι → ℝ) (x : ι → A) (c' : ι → ℝ) (x' : ι → A) : Prop :=
  Selects G val c' x' ∧ Within G ν cost E c' x' ∧ ∀ b ∈ G, c b + val b (x b) < c' b + val b (x' b)

theorem left_over_all (hν : ∀ b ∈ G, 0 < ν b) (hG : G.Nonempty) (hS : Selects G val c x) (hs : ∑ b ∈ G, ν b * (c b + cost (x b)) + E < 0) :
    ∃ c', AllGain G val ν cost E c x c' x := by
  obtain ⟨ε, -, h1, h2, h3⟩ := left_over (E := E) (cost := cost) hν hG hS hs.le
  exact ⟨_, h2, h3, fun b _ => by have := h1 hs; linarith⟩

open Classical in

theorem option_all (hν : ∀ b ∈ G, 0 < ν b) (hS : Selects G val c x) (hB : Within G ν cost E c x) {z : A} {k : ℝ}
    (hrev : ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * (k + cost z) < ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * (c b + cost (x b))) :
    ∃ (c' : ι → ℝ) (x' : ι → A), AllGain G val ν cost E c x c' x' := by
  have hG : G.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hrev
  have h1 := (option_added hS hB hrev.le).1
  have h2 : ∑ b ∈ G, ν b * ((if c b + val b (x b) < k + val b z then k else c b) + cost (if c b + val b (x b) < k + val b z then z else x b)) + E < 0 := by
    unfold Within at hB
    rw [← Finset.sum_filter_add_sum_filter_not G (fun b => c b + val b (x b) < k + val b z)] at hB ⊢
    have e1 : ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * ((if c b + val b (x b) < k + val b z then k else c b) +
        cost (if c b + val b (x b) < k + val b z then z else x b)) = ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * (k + cost z) :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.1 hb).2, ite_eq_left (Finset.mem_filter.1 hb).2]
    have e2 : ∑ b ∈ G with ¬ c b + val b (x b) < k + val b z, ν b * ((if c b + val b (x b) < k + val b z then k else c b) +
        cost (if c b + val b (x b) < k + val b z then z else x b)) = ∑ b ∈ G with ¬ c b + val b (x b) < k + val b z, ν b * (c b + cost (x b)) :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.1 hb).2, ite_eq_right (Finset.mem_filter.1 hb).2]
    rw [e1, e2]; linarith
  obtain ⟨c', h3, h4, h5⟩ := left_over_all hν hG h1 h2
  refine ⟨c', _, h3, h4, fun b hb => lt_of_le_of_lt ?_ (h5 b hb)⟩
  dsimp only
  split_ifs with h <;> linarith

theorem moved_all (hν : ∀ b ∈ G, 0 < ν b) (hG : G.Nonempty) (hS : Selects G val c x) (hB : Within G ν cost E c x) (mv : ι → Prop) [DecidablePred mv] {z : A} {k r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ m ∈ G, mv m → c m + val m (x m) ≤ k + val m z) (h2 : ∀ b ∈ G, ¬ mv b → k + val b z ≤ c b + r + val b (x b))
    (h3 : ∀ m ∈ G, mv m → ∀ b ∈ G, ¬ mv b → c b + r + val m (x b) ≤ k + val m z)
    (h4 : ∑ b ∈ G with mv b, ν b * (k + cost z) + r * ∑ b ∈ G with ¬ mv b, ν b < ∑ b ∈ G with mv b, ν b * (c b + cost (x b))) :
    ∃ (c' : ι → ℝ) (x' : ι → A), AllGain G val ν cost E c x c' x' := by
  have hS0 : Selects G val (fun b => if mv b then k else c b + r) (fun b => if mv b then z else x b) := fun a ha b hb => by
    dsimp only
    by_cases ha' : mv a <;> by_cases hb' : mv b
    · rw [ite_eq_left ha', ite_eq_left hb', ite_eq_left ha', ite_eq_left hb']
    · rw [ite_eq_right hb', ite_eq_right hb', ite_eq_left ha', ite_eq_left ha']; exact h3 a ha ha' b hb hb'
    · rw [ite_eq_left hb', ite_eq_left hb', ite_eq_right ha', ite_eq_right ha']; exact h2 a ha ha'
    · rw [ite_eq_right hb', ite_eq_right hb', ite_eq_right ha', ite_eq_right ha']; have := hS a ha b hb; linarith
  have hB0 : ∑ b ∈ G, ν b * ((if mv b then k else c b + r) + cost (if mv b then z else x b)) + E < 0 := by
    unfold Within at hB
    rw [← Finset.sum_filter_add_sum_filter_not G mv] at hB ⊢
    have e1 : ∑ b ∈ G with mv b, ν b * ((if mv b then k else c b + r) + cost (if mv b then z else x b)) = ∑ b ∈ G with mv b, ν b * (k + cost z) :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.1 hb).2, ite_eq_left (Finset.mem_filter.1 hb).2]
    have e2 : ∑ b ∈ G with ¬ mv b, ν b * ((if mv b then k else c b + r) + cost (if mv b then z else x b)) =
        ∑ b ∈ G with ¬ mv b, ν b * (c b + cost (x b)) + r * ∑ b ∈ G with ¬ mv b, ν b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.1 hb).2, ite_eq_right (Finset.mem_filter.1 hb).2]; ring
    rw [e1, e2]; linarith
  obtain ⟨c', h5, h6, h7⟩ := left_over_all hν hG hS0 hB0
  refine ⟨c', _, h5, h6, fun b hb => lt_of_le_of_lt ?_ (h7 b hb)⟩
  dsimp only
  split_ifs with h
  · exact h1 b hb h
  · linarith

end Finite

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {A : Type*} {base : C.State → W.Being → ℝ} {val : C.State → W.Being → A → ℝ} {cost : A → ℝ}
  {ν : W.Being → ℝ} {E : ℝ} {c c' : C.State → W.Being → ℝ} {x x' : C.State → W.Being → A}

theorem superior_of_all [hne : Nonempty C.State] (hG : G.Nonempty) (hl : Gives C G base val l c x) (hl' : Gives C G base val l' c' x') (h : ∀ s, AllGain G (val s) ν cost E (c s) (x s) (c' s) (x' s))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) :
    (∀ s, ∀ b ∈ G, C.welfare l s b < C.welfare l' s b) ∧ C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have key : ∀ s, ∀ b ∈ G, C.welfare l s b < C.welfare l' s b := fun s b hb => by rw [hl s b hb, hl' s b hb]; linarith [(h s).2.2 b hb]
  obtain ⟨b, hb⟩ := hG
  exact ⟨key, nobody_loses hout (fun s b hb => (key s b hb).le) ⟨hne.some, b, hb, key _ b hb⟩⟩

noncomputable def worth (b : Fin 2) (y : Fin 3) : ℝ := if y = 0 then 0 else if y = 1 then (if b = 0 then -3 else -1 / 2) else (if b = 0 then -6 else -1)

noncomputable def earned (y : Fin 3) : ℝ := if y = 0 then 0 else if y = 1 then 2 else 4

example : ∃ (c' : Fin 2 → ℝ) (x' : Fin 2 → Fin 3), AllGain Finset.univ worth (fun _ => 1) (fun y => -earned y) (-2) (fun _ => 1) (fun _ => 0) c' x' := by
  classical
  have e : ∀ b : Fin 2, ((1 : ℝ) + worth b 0 < 3 + worth b 2) ↔ b = 1 := fun b => by fin_cases b <;> norm_num [worth]
  refine option_all (z := 2) (k := 3) (fun _ _ => by norm_num) (fun a _ b _ => le_rfl) ?_ ?_
  · unfold Within; norm_num [earned]
  · have hf : (Finset.univ.filter fun b : Fin 2 => (1 : ℝ) + worth b 0 < 3 + worth b 2) = {1} := by ext b; simp [e b]
    rw [hf]; norm_num [earned]

example : ∃ (c' : Fin 2 → ℝ) (x' : Fin 2 → Fin 3), AllGain Finset.univ worth (fun _ => 1) (fun y => -earned y) (-2) (fun _ => 1) (fun _ => 0) c' x' := by
  refine moved_all (z := 2) (k := 3) (r := 1 / 2) (fun _ _ => by norm_num) ⟨0, Finset.mem_univ _⟩ (fun a _ b _ => le_rfl) ?_ (fun b => b = 1) (by norm_num) (fun m _ h => ?_) (fun b _ h => ?_) (fun m _ h b _ _ => ?_) ?_
  · unfold Within; norm_num [earned]
  · subst h; norm_num [worth]
  · have : b = 0 := by omega
    subst this; norm_num [worth]
  · subst h; norm_num [worth]
  · rw [show (Finset.univ.filter fun b : Fin 2 => b = 1) = {1} by decide, show (Finset.univ.filter fun b : Fin 2 => ¬ b = 1) = {0} by decide]; norm_num [earned]

section Table

open SmallTable

noncomputable def tab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l then 3 / 2 else 1) else if b = 1 then (if l then 5 / 2 else 1) else 7

noncomputable def worth5 (b : Fin 5) (y : Fin 3) : ℝ := if y = 0 then 0 else if b = 0 then -6 else -1

noncomputable def money (b : Fin 5) : ℝ := if b = 0 then 3 / 2 else 7 / 2

def part (b : Fin 5) : Fin 3 := if b = 0 then 0 else 2

example : (mk tab).Superior true false := by
  have hne : Nonempty (mk tab).State := ⟨(0 : Fin 3)⟩
  have hm : ∀ {b : Fin 5}, b ∈ ({0, 1} : Finset (Fin 5)) → b = 0 ∨ b = 1 := fun h => by simpa using h
  refine (superior_of_all (C := mk tab) (G := ({0, 1} : Finset (Fin 5))) (l := false) (l' := true) (base := fun _ _ => 0) (val := fun _ => worth5) (cost := fun y : Fin 3 => -earned y) (ν := fun _ => 1) (E := -2)
    (c := fun _ _ => 1) (x := fun _ _ => 0) (c' := fun _ => money) (x' := fun _ => part) ⟨(0 : Fin 5), by decide⟩ (fun s b hb => ?_) (fun s b hb => ?_) (fun s => ⟨fun a ha b hb => ?_, ?_, fun b hb => ?_⟩) fun s b hb => ?_).2.1
  · show tab false s b = 0 + (1 + worth5 b 0)
    rcases hm hb with rfl | rfl <;> norm_num [tab, worth5]
  · show tab true s b = 0 + (money b + worth5 b (part b))
    rcases hm hb with rfl | rfl <;> norm_num [tab, worth5, money, part]
  · show money b + worth5 a (part b) ≤ money a + worth5 a (part a)
    rcases hm ha with rfl | rfl <;> rcases hm hb with rfl | rfl <;> norm_num [worth5, money, part]
  · show ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * (money b + -earned (part b)) + -2 ≤ 0
    rw [Finset.sum_pair (by decide)]; norm_num [money, part, earned]
  · show (1 : ℝ) + worth5 b 0 < money b + worth5 b (part b)
    rcases hm hb with rfl | rfl <;> norm_num [worth5, money, part]
  · have h : ¬ (b = (0 : Fin 5) ∨ b = (1 : Fin 5)) := fun h => hb (by simpa using h)
    rw [not_or] at h
    show tab false s b ≤ tab true s b
    simp [tab, h.1, h.2]

end Table

end Lex.BareAllGain

#print axioms Lex.BareAllGain.left_over_all
#print axioms Lex.BareAllGain.option_all
#print axioms Lex.BareAllGain.moved_all
#print axioms Lex.BareAllGain.superior_of_all
