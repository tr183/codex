import Lex.BareRemedy
import Lex.BareOneNumber
import Lex.SmallTable

namespace Lex.BareWarFacts

open Finset Contract BareAnyTwo BareEnds BareRemedy

variable {W : World} {C : Contract W} {G A O : Finset W.Being} {lW lP : C.Law}

theorem war_void_of_total {T : C.State → ℝ} (hG : G.Nonempty) (less : ∀ s, ∑ b ∈ G, C.welfare lW s b ≤ T s)
    (destroys : ∃ s, ∑ b ∈ G, C.welfare lW s b < T s)
    (divide : ∀ x : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, x s b = T s) → (∀ s, ∀ b ∈ G, C.welfare lW s b ≤ x s b) →
      ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = x s b) ∧ ∀ s b, b ∉ G → C.welfare lW s b ≤ C.welfare l s b) :
    (∃ l ∈ C.feasible, C.Superior l lW) ∧ ¬ C.Justified lW := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  obtain ⟨l, hl, hin, hout⟩ := divide (fun s b => C.welfare lW s b + (T s - ∑ b ∈ G, C.welfare lW s b) / G.card)
    (fun s => by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']; ring)
    (fun s b _ => le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (less s)) hc.le))
  have hS : C.Superior l lW := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
    · by_cases hb : b ∈ G
      · rw [hin s b hb]; exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (less s)) hc.le)
      · exact hout s b hb
    · obtain ⟨s, hs⟩ := destroys
      obtain ⟨b, hb⟩ := hG
      exact ⟨s, b, by rw [hin s b hb]; exact lt_add_of_pos_right _ (div_pos (sub_pos.2 hs) hc)⟩
  exact ⟨⟨l, hl, hS⟩, fun hj => hj.2 l hl hS⟩

theorem war_barred_by_amounts [DecidableEq W.Being] {h x : C.State → W.Being → ℝ} (hd : Disjoint A O) (hh : ∀ s, ∀ b ∈ A, 0 ≤ h s b)
    (hx : ∀ s, ∀ b ∈ O, 0 ≤ x s b) (takes : ∀ s, ∀ b ∈ A, C.welfare lW s b = C.welfare lP s b - h s b)
    (brings : ∀ s, ∀ b ∈ O, C.welfare lW s b = C.welfare lP s b + x s b) (rest : ∀ s b, b ∉ A → b ∉ O → C.welfare lW s b = C.welfare lP s b)
    (before : ∀ s s', ∀ b ∈ A, ∀ b' ∈ O, 0 < h s b → 0 < x s' b' → C.welfare lP s b - h s b ≤ C.welfare lP s' b')
    (after : ∀ s s', ∀ b ∈ A, ∀ b' ∈ O, 0 < h s b → 0 < x s' b' → C.welfare lP s b ≤ C.welfare lP s' b' + x s' b')
    (struck : ∃ s, ∃ b ∈ A, 0 < h s b ∧ ∀ s', ∀ b' ∈ O, 0 < x s' b' → C.welfare lP s b - h s b < C.welfare lP s' b') :
    C.Superior lP lW ↔ ∑ b ∈ O, C.chance b * ∑ s ∈ C.states, C.prob s * x s b ≤ ∑ b ∈ A, C.chance b * ∑ s ∈ C.states, C.prob s * h s b := by
  refine gain_loss_superior_iff (C := C) (P := A) (O := O) (u := C.welfare lP) (v := C.welfare lW) hd hh hx
    (fun s b hb => by linarith [takes s b hb]) (fun s b hb => by linarith [brings s b hb]) (fun s b h1 h2 => (rest s b h1 h2).symm)
    (fun s s' b hb b' hb' h1 h2 => ⟨?_, ?_⟩) ?_
  · linarith [takes s b hb, brings s' b' hb', before s s' b hb b' hb' h1 h2]
  · linarith [takes s b hb, brings s' b' hb', after s s' b hb b' hb' h1 h2]
  · obtain ⟨s, b, hb, h1, h2⟩ := struck
    exact ⟨s, b, hb, h1, fun s' b' hb' h3 => by linarith [takes s b hb, brings s' b' hb', h2 s' b' hb' h3]⟩

open SmallTable

noncomputable abbrev anyDivision : Contract Checks.TwoOffices.world := mk (fun l : Fin 3 → Fin 5 → ℝ => l)

example : ¬ anyDivision.Justified (fun s b => if s = 0 then (if b = 0 then 14 else if b = 1 then 2 else 10) else 10) := by
  refine (war_void_of_total (C := anyDivision) (G := ({0, 1} : Finset (Fin 5))) (T := fun _ => 20) ⟨(0 : Fin 5), by decide⟩ (fun s => ?_) ⟨(0 : Fin 3), ?_⟩
    fun x hx _ => ⟨fun s b => if b ∈ ({0, 1} : Finset (Fin 5)) then x s b else 10, trivial, fun s b hb => ?_, fun s b hb => ?_⟩).2
  · show ∑ b ∈ ({0, 1} : Finset (Fin 5)), (if s = (0 : Fin 3) then (if b = 0 then (14 : ℝ) else if b = 1 then 2 else 10) else 10) ≤ 20
    rw [Finset.sum_pair (by decide)]
    by_cases h : s = (0 : Fin 3) <;> simp [h] <;> norm_num
  · show ∑ b ∈ ({0, 1} : Finset (Fin 5)), (if (0 : Fin 3) = 0 then (if b = 0 then (14 : ℝ) else if b = 1 then 2 else 10) else 10) < 20
    rw [Finset.sum_pair (by decide)]
    norm_num
  · show (if b ∈ ({0, 1} : Finset (Fin 5)) then x s b else 10) = x s b
    rw [ite_eq_left hb]
  · show (if s = (0 : Fin 3) then (if b = 0 then (14 : ℝ) else if b = 1 then 2 else 10) else 10) ≤ if b ∈ ({0, 1} : Finset (Fin 5)) then x s b else 10
    have h0 : b ≠ (0 : Fin 5) := fun e => hb (by rw [e]; decide)
    have h1 : b ≠ (1 : Fin 5) := fun e => hb (by rw [e]; decide)
    rw [ite_eq_right hb, ite_eq_right h0, ite_eq_right h1, ite_self]

noncomputable def attackTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  (if b.val < 2 then 8 else 10) + if l = false ∧ s = 0 then (if b.val < 2 then -5 else if b = 2 then 4 else 0) else 0

example : (mk attackTab).Superior true false := by
  have hA : ∀ b : Fin 5, b ∈ ({0, 1} : Finset (Fin 5)) → b.val < 2 := by decide
  have ho : ∀ b : Fin 5, b ∉ ({0, 1} : Finset (Fin 5)) → b ∉ ({2} : Finset (Fin 5)) → ¬ b.val < 2 ∧ b ≠ 2 := by decide
  refine (war_barred_by_amounts (C := mk attackTab) (A := ({0, 1} : Finset (Fin 5))) (O := ({2} : Finset (Fin 5))) (lW := false) (lP := true)
    (h := fun s _ => if s = (0 : Fin 3) then 5 else 0) (x := fun s _ => if s = (0 : Fin 3) then 4 else 0) (by decide) (fun s b _ => ?_) (fun s b _ => ?_)
    (fun s b hb => ?_) (fun s b hb => ?_) (fun s b h1 h2 => ?_) (fun s s' b hb b' hb' h1 h2 => ?_) (fun s s' b hb b' hb' h1 h2 => ?_)
    ⟨(0 : Fin 3), (0 : Fin 5), by decide, by norm_num, fun s' b' hb' h2 => ?_⟩).2 ?_
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num
  · show attackTab false s b = attackTab true s b - _
    by_cases h : s = (0 : Fin 3) <;> simp [attackTab, h, hA b hb]; norm_num
  · show attackTab false s b = attackTab true s b + _
    rw [Finset.mem_singleton.1 hb]
    by_cases h : s = (0 : Fin 3) <;> simp [attackTab, h]
  · show attackTab false s b = attackTab true s b
    simp [attackTab, (ho b h1 h2).1, (ho b h1 h2).2]
  · show attackTab true s b - _ ≤ attackTab true s' b'
    rw [Finset.mem_singleton.1 hb']
    have hs : s = (0 : Fin 3) := by by_contra hn; simp [hn] at h1
    simp [attackTab, hs, hA b hb]; norm_num
  · show attackTab true s b ≤ attackTab true s' b' + _
    rw [Finset.mem_singleton.1 hb']
    have hs' : s' = (0 : Fin 3) := by by_contra hn; simp [hn] at h2
    simp [attackTab, hs', hA b hb]; norm_num
  · show attackTab true 0 0 - _ < attackTab true s' b'
    rw [Finset.mem_singleton.1 hb']
    norm_num [attackTab]
  · show ∑ _b ∈ ({2} : Finset (Fin 5)), (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 4 else 0) ≤
      ∑ _b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 5 else 0)
    rw [Finset.sum_singleton, Finset.sum_pair (by decide)]
    simp; norm_num

#print axioms war_void_of_total
#print axioms war_barred_by_amounts

end Lex.BareWarFacts
