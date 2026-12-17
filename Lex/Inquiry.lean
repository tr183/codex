import Mathlib

namespace Lex.Inquiry

open Finset

inductive Tree (R S : Type*) where
  | stop : (R → Bool) → Tree R S
  | ask : R × S → (Bool → Tree R S) → Tree R S

namespace Tree

variable {R S : Type*}

def run : Tree R S → (R × S → Bool) → R → Bool
  | stop o, _ => o
  | ask q k, a => run (k (a q)) a

def qs : Tree R S → (R × S → Bool) → List (R × S)
  | stop _, _ => []
  | ask q k, a => q :: qs (k (a q)) a

def cost (c : R → ℕ) (T : Tree R S) (a : R × S → Bool) : ℕ := ((T.qs a).map fun q => c q.1).sum

theorem cost_stop (c : R → ℕ) (o : R → Bool) (a : R × S → Bool) : (stop o : Tree R S).cost c a = 0 := rfl

theorem cost_ask (c : R → ℕ) (q : R × S) (k : Bool → Tree R S) (a : R × S → Bool) :
    (ask q k).cost c a = c q.1 + (k (a q)).cost c a := by
  simp [cost, qs]

theorem run_congr : ∀ (T : Tree R S) (a a' : R × S → Bool), (∀ q ∈ T.qs a, a q = a' q) →
    T.run a = T.run a' ∧ T.qs a' = T.qs a
  | stop _, _, _, _ => ⟨rfl, rfl⟩
  | ask q k, a, a', h => by
      have hq : a q = a' q := h q (by simp [qs])
      have ih := run_congr (k (a q)) a a' fun q' hq' => h q' (by simp [qs, hq'])
      simp only [run, qs, ← hq]
      exact ⟨ih.1, by rw [ih.2]⟩

theorem take_prefix : ∀ (T : Tree R S) (a a' : R × S → Bool) (p : ℕ),
    (∀ q ∈ (T.qs a).take p, a q = a' q) → (T.qs a).take (p + 1) <+: T.qs a'
  | stop _, _, _, _, _ => by simp [qs]
  | ask q k, a, a', 0, _ => by simp [qs]
  | ask q k, a, a', p + 1, h => by
      have hq : a q = a' q := h q (by simp [qs])
      have ih := take_prefix (k (a q)) a a' p fun q' hq' => h q' (by
        simp only [qs, List.take_succ_cons, List.mem_cons]; exact Or.inr hq')
      simp only [qs, List.take_succ_cons, ← hq]
      exact List.cons_prefix_cons.2 ⟨rfl, ih⟩

end Tree

structure World (R S : Type*) where
  t : R → Bool
  bad : Finset S
  lie : R → Bool

variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

def World.ans (w : World R S) (q : R × S) : Bool := if q.2 ∈ w.bad then w.lie q.1 else w.t q.1

def Correct (f : ℕ) (T : Tree R S) : Prop := ∀ w : World R S, w.bad.card ≤ f → T.run w.ans = w.t

def org (L : List (R × S)) (x : R) : Finset S := univ.filter fun o => (x, o) ∈ L

theorem org_mono {L L' : List (R × S)} (h : ∀ q ∈ L, q ∈ L') (x : R) : org L x ⊆ org L' x := by
  intro o; simp only [org, mem_filter, mem_univ, true_and]; exact h _

def zero : R × S → Bool := fun _ => false

def single (x : R) : R → Bool := Function.update (fun _ => false) x true

theorem sum_org_le (c : R → ℕ) (L : List (R × S)) :
    ∑ x, c x * (org L x).card ≤ (L.map fun q => c q.1).sum := by
  classical
  have h1 : ∑ x, c x * (org L x).card = ∑ q ∈ L.toFinset, c q.1 := by
    have : ∑ q ∈ L.toFinset, c q.1 = ∑ q : R × S, if q ∈ L then c q.1 else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext q; simp
    rw [this, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [org, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_list_map_count]
  refine Finset.sum_le_sum fun q hq => ?_
  have : 1 ≤ L.count q := List.count_pos_iff.2 (List.mem_toFinset.1 hq)
  simpa using Nat.le_mul_of_pos_left (c q.1) this

theorem bill_ge (c : R → ℕ) (T : Tree R S) (a : R × S → Bool) (g : R → ℕ)
    (hg : ∀ x, g x ≤ (org (T.qs a) x).card) : ∑ x, c x * g x ≤ T.cost c a :=
  (Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hg x)).trans (sum_org_le c _)

section Lower

variable {f : ℕ} {T : Tree R S}

theorem same_truth (hT : Correct f T) {w w' : World R S} (hw : w.bad.card ≤ f) (hw' : w'.bad.card ≤ f)
    (h : ∀ q ∈ T.qs w.ans, w.ans q = w'.ans q) : w.t = w'.t := by
  rw [← hT w hw, ← hT w' hw']; exact (Tree.run_congr T _ _ h).1

theorem org_nonempty (hT : Correct f T) (w : World R S) (hw : w.bad.card ≤ f) (x : R) :
    (org (T.qs w.ans) x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  let w' : World R S := ⟨Function.update w.t x (!w.t x), w.bad, w.lie⟩
  have := same_truth hT (w' := w') hw hw fun q hq => by
    obtain ⟨y, o⟩ := q
    by_cases hy : y = x
    · subst hy
      have : o ∈ org (T.qs w.ans) y := by simp [org, hq]
      simp [hne] at this
    · simp [World.ans, w', hy]
  have := congrFun this x
  simp [w'] at this

theorem org_zero (hT : Correct f T) (x : R) : f + 1 ≤ (org (T.qs zero) x).card := by
  by_contra hlt
  push_neg at hlt
  set A := org (T.qs zero) x with hAdef
  let w0 : World R S := ⟨fun _ => false, ∅, fun _ => false⟩
  let w1 : World R S := ⟨single x, A, fun _ => false⟩
  have h0 : w0.ans = zero := by funext q; simp [World.ans, w0, zero]
  have hA : A.card ≤ f := by omega
  have := same_truth hT (w := w0) (w' := w1) (by simp [w0]) hA fun q hq => by
    obtain ⟨y, o⟩ := q
    rw [h0] at hq
    by_cases ho : o ∈ A
    · simp [World.ans, w0, w1, ho]
    · have hy : y ≠ x := by
        rintro rfl; exact ho (by simp [A, org, hq])
      simp [World.ans, w0, w1, ho, single, hy]
  have := congrFun this x
  simp [w0, w1, single] at this

theorem critical (hT : Correct f T) (P : Finset R) (hP : P.Nonempty) :
    ∃ p j o₂, j ∈ P ∧ (T.qs zero)[p]? = some (j, o₂) ∧
      (org ((T.qs zero).take p) j).card = f ∧ o₂ ∉ org ((T.qs zero).take p) j ∧
      ∀ x ∈ P, x ≠ j → f + 1 ≤ (org ((T.qs zero).take p) x).card := by
  classical
  set L := T.qs zero with hL
  let Q : ℕ → Prop := fun p => ∀ x ∈ P, f + 1 ≤ (org (L.take p) x).card
  have hQ : ∃ p, Q p := ⟨L.length, fun x _ => by simpa [List.take_length] using org_zero hT x⟩
  have hQ0 : ¬ Q 0 := by
    obtain ⟨x, hx⟩ := hP
    intro h; have := h x hx; simp [org] at this
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hQ = p + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    hQ0 (h0 ▸ Nat.find_spec hQ)
  have hQp1 : Q (p + 1) := hp ▸ Nat.find_spec hQ
  have hnQp : ¬ Q p := Nat.find_min hQ (by omega)
  have hlen : p < L.length := by
    by_contra hge; push_neg at hge
    exact hnQp fun x hx => by
      have := hQp1 x hx
      rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (l := L) hge] at this
  obtain ⟨y, o₂⟩ := L[p]
  have hget : L[p]? = some L[p] := List.getElem?_eq_getElem hlen
  set q := L[p] with hq
  obtain ⟨y, o₂⟩ := q
  have htake : L.take (p + 1) = L.take p ++ [(y, o₂)] := by
    rw [List.take_succ, hget]; rfl
  have horg : ∀ x, org (L.take (p + 1)) x = if x = y then insert o₂ (org (L.take p) x) else org (L.take p) x := by
    intro x; ext o
    simp only [org, htake, mem_filter, mem_univ, true_and, List.mem_append, List.mem_singleton, Prod.mk.injEq]
    split_ifs with hx
    · subst hx; simp [mem_insert, org]; tauto
    · simp [hx]
  simp only [Q, not_forall, not_le] at hnQp
  obtain ⟨j, hj, hjlt⟩ := hnQp
  have hjy : j = y := by
    by_contra hne
    have := hQp1 j hj
    rw [horg, if_neg hne] at this; omega
  subst hjy
  have hj1 := hQp1 j hj
  rw [horg, if_pos rfl] at hj1
  have hnot : o₂ ∉ org (L.take p) j := by
    intro hmem; rw [Finset.insert_eq_of_mem hmem] at hj1; omega
  rw [Finset.card_insert_of_notMem hnot] at hj1
  refine ⟨p, j, o₂, hj, hget, by omega, hnot, fun x hx hxj => ?_⟩
  have := hQp1 x hx
  rwa [horg, if_neg hxj] at this

theorem weight_sum (c : R → ℕ) (P : Finset R) {j : R} (hj : j ∈ P) (f e : ℕ) :
    ∑ x, c x * ((if x ∈ P then f + 1 else 1) + if x = j then e else 0) =
      (f + 1) * ∑ x ∈ P, c x + e * c j + ∑ x ∈ Pᶜ, c x := by
  have hB : ∑ x, c x * (if x = j then e else 0) = e * c j := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, mul_comm]
  have hP' : ∑ x ∈ P, c x * (if x ∈ P then f + 1 else 1) = (f + 1) * ∑ x ∈ P, c x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx, mul_comm]
  have hPc : ∑ x ∈ Pᶜ, c x * (if x ∈ P then f + 1 else 1) = ∑ x ∈ Pᶜ, c x :=
    Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.mem_compl.1 hx), mul_one]
  have hA : ∑ x, c x * (if x ∈ P then f + 1 else 1) = (f + 1) * ∑ x ∈ P, c x + ∑ x ∈ Pᶜ, c x := by
    rw [← Finset.sum_add_sum_compl P, hP', hPc]
  simp only [mul_add, Finset.sum_add_distrib, hA, hB]
  ring

theorem adversary (hT : Correct f T) (c : R → ℕ) (P : Finset R) (hP : P.Nonempty) :
    ∃ j ∈ P, ∃ w : World R S, w.bad.card ≤ f ∧
      (f + 1) * ∑ x ∈ P, c x + f * c j + ∑ x ∈ Pᶜ, c x ≤ T.cost c w.ans := by
  classical
  obtain ⟨p, j, o₂, hj, hget, hA, -, hrest⟩ := critical hT P hP
  set L := T.qs zero
  set A := org (L.take p) j
  let w : World R S := ⟨single j, A, fun _ => false⟩
  have hw : w.bad.card ≤ f := by simp [w, hA]
  have hagree : ∀ q ∈ L.take p, zero q = w.ans q := by
    rintro ⟨y, o⟩ hq
    by_cases ho : o ∈ A
    · simp [World.ans, w, ho, zero]
    · have : y ≠ j := by rintro rfl; exact ho (by simp [A, org, hq])
      simp [World.ans, w, ho, zero, single, this]
  have hpre := Tree.take_prefix T zero w.ans p hagree
  have hsub : ∀ q ∈ L.take p, q ∈ T.qs w.ans := fun q hq =>
    hpre.subset (List.take_subset_take_left _ (by omega) hq)

  have hB : f + 1 ≤ (org (T.qs w.ans) j \ A).card := by
    by_contra hlt; push_neg at hlt
    set B := org (T.qs w.ans) j \ A
    let w' : World R S := ⟨fun _ => false, B, single j⟩
    have := same_truth hT (w := w) (w' := w') hw (by simp [w']; omega) fun q hq => by
      obtain ⟨y, o⟩ := q
      by_cases hy : y = j
      · subst hy
        by_cases ho : o ∈ A
        · have : o ∉ B := by simp [B, ho]
          simp [World.ans, w, w', ho, this]
        · have : o ∈ B := by simp [B, ho, org, hq]
          simp [World.ans, w, w', ho, this, single]
      · simp [World.ans, w, w', single, hy] <;> split_ifs <;> rfl
    have := congrFun this j
    simp [w, w', single] at this
  have hAsub : A ⊆ org (T.qs w.ans) j := org_mono hsub j
  have hj' : 2 * f + 1 ≤ (org (T.qs w.ans) j).card := by
    have := Finset.card_sdiff_add_card_eq_card hAsub; omega
  refine ⟨j, hj, w, hw, ?_⟩
  rw [← weight_sum c P hj f f]
  refine bill_ge c T w.ans _ fun x => ?_
  by_cases hxj : x = j
  · subst hxj; simp [hj]; omega
  · simp only [hxj, if_false, add_zero]
    split_ifs with hx
    · exact (hrest x hx hxj).trans (Finset.card_le_card (org_mono hsub x))
    · exact Finset.one_le_card.2 (org_nonempty hT w hw x)

theorem adversary_two (hT : Correct 1 T) (c : R → ℕ) (P : Finset R) (hP : P.Nonempty) :
    ∃ j ∈ P, ∃ o₁ o₂ : S, o₁ ≠ o₂ ∧ ∀ b ∈ ({o₁, o₂} : Finset S), ∃ w : World R S, w.bad = {b} ∧
      2 * ∑ x ∈ P, c x + c j + ∑ x ∈ Pᶜ, c x ≤ T.cost c w.ans := by
  classical
  obtain ⟨p, j, o₂, hj, hget, hA, hnot, hrest⟩ := critical hT P hP
  set L := T.qs zero
  set A := org (L.take p) j
  obtain ⟨o₁, hA1⟩ := Finset.card_eq_one.1 hA
  have ho12 : o₁ ≠ o₂ := by rintro rfl; exact hnot (by simp [A, hA1])
  refine ⟨j, hj, o₁, o₂, ho12, fun b hb => ?_⟩

  have hw1 : ∀ w : World R S, w.bad.card ≤ 1 → (∀ q ∈ L.take p, zero q = w.ans q) →
      (∀ x ∈ P, x ≠ j → 1 + 1 ≤ (org (T.qs w.ans) x).card) := fun w _ hag x hx hxj =>
    (hrest x hx hxj).trans (Finset.card_le_card (org_mono (fun q hq =>
      (Tree.take_prefix T zero w.ans p hag).subset (List.take_subset_take_left _ (by omega) hq)) x))
  rcases Finset.mem_insert.1 hb with hb | hb
  · subst hb
    let w : World R S := ⟨single j, {b}, fun _ => false⟩
    have hw : w.bad.card ≤ 1 := by simp [w]
    have hagree : ∀ q ∈ L.take p, zero q = w.ans q := by
      rintro ⟨y, o⟩ hq
      by_cases ho : o = b
      · simp [World.ans, w, ho, zero]
      · have : y ≠ j := by
          rintro rfl
          have hm : o ∈ A := by simp [A, org, hq]
          rw [hA1, Finset.mem_singleton] at hm; exact ho hm
        simp [World.ans, w, ho, zero, single, this]
    have hsub : ∀ q ∈ L.take p, q ∈ T.qs w.ans := fun q hq =>
      (Tree.take_prefix T zero w.ans p hagree).subset (List.take_subset_take_left _ (by omega) hq)
    have hj3 : 3 ≤ (org (T.qs w.ans) j).card := by
      by_contra hlt; push_neg at hlt
      have hb1 : b ∈ org (T.qs w.ans) j := org_mono hsub j (show b ∈ A by rw [hA1]; exact Finset.mem_singleton_self _)

      have h2 : 2 ≤ (org (T.qs w.ans) j).card := by
        by_contra h1; push_neg at h1
        let w' : World R S := ⟨fun _ => false, ∅, fun _ => false⟩
        have := same_truth hT (w := w) (w' := w') hw (by simp [w']) fun q hq => by
          obtain ⟨y, o⟩ := q
          by_cases hy : y = j
          · subst hy
            have ho : o ∈ org (T.qs w.ans) y := by simp [org, hq]
            have : o = b := Finset.card_le_one.1 (by omega) _ ho _ hb1
            simp [World.ans, w, w', this]
          · simp [World.ans, w, w', single, hy] <;> split_ifs <;> rfl
        have := congrFun this j; simp [w, w', single] at this
      obtain ⟨o, ho, hob⟩ := Finset.exists_mem_ne h2 b
      let w' : World R S := ⟨fun _ => false, {o}, single j⟩
      have := same_truth hT (w := w) (w' := w') hw (by simp [w']) fun q hq => by
        obtain ⟨y, o'⟩ := q
        by_cases hy : y = j
        · subst hy
          have ho' : o' ∈ org (T.qs w.ans) y := by simp [org, hq]
          have hpair : o' = b ∨ o' = o := by
            by_contra hn; push_neg at hn
            have : ({b, o, o'} : Finset S) ⊆ org (T.qs w.ans) y := by
              intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
            have := Finset.card_le_card this
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hob, hn.1.symm]),
              Finset.card_pair (Ne.symm hn.2)] at this
            omega
          rcases hpair with rfl | rfl
          · simp [World.ans, w, w', hob.symm, Ne.symm hob]
          · simp [World.ans, w, w', hob, single]
        · simp [World.ans, w, w', single, hy] <;> split_ifs <;> rfl
      have := congrFun this j; simp [w, w', single] at this
    refine ⟨w, rfl, ?_⟩
    rw [show 2 * ∑ x ∈ P, c x + c j + ∑ x ∈ Pᶜ, c x = (1 + 1) * ∑ x ∈ P, c x + 1 * c j + ∑ x ∈ Pᶜ, c x by ring,
      ← weight_sum c P hj 1 1]
    refine bill_ge c T w.ans _ fun x => ?_
    by_cases hxj : x = j
    · subst hxj; simp [hj]; omega
    · simp only [hxj, if_false, add_zero]
      split_ifs with hx
      · exact hw1 w hw hagree x hx hxj
      · exact Finset.one_le_card.2 (org_nonempty hT w hw x)
  · rw [Finset.mem_singleton] at hb; subst b
    let w : World R S := ⟨fun _ => false, {o₂}, single j⟩
    have hw : w.bad.card ≤ 1 := by simp [w]
    have hagree : ∀ q ∈ L.take p, zero q = w.ans q := by
      rintro ⟨y, o⟩ hq
      by_cases ho : o = o₂
      · have : y ≠ j := by rintro rfl; subst ho; exact hnot (by simp [A, org, hq])
        simp [World.ans, w, ho, zero, single, this]
      · simp [World.ans, w, ho, zero]
    have hpre := Tree.take_prefix T zero w.ans p hagree
    have hsub : ∀ q ∈ L.take (p + 1), q ∈ T.qs w.ans := fun q hq => hpre.subset hq
    have hjo2 : (j, o₂) ∈ L.take (p + 1) := by
      rw [List.take_succ, hget]; simp
    have hj3 : 3 ≤ (org (T.qs w.ans) j).card := by
      by_contra hlt; push_neg at hlt
      have ho1 : o₁ ∈ org (T.qs w.ans) j :=
        org_mono (fun q hq => hsub q (List.take_subset_take_left _ (Nat.le_succ p) hq)) j
          (show o₁ ∈ A by rw [hA1]; exact Finset.mem_singleton_self _)
      have ho2 : o₂ ∈ org (T.qs w.ans) j := by simp [org, hsub _ hjo2]
      let w' : World R S := ⟨single j, {o₁}, fun _ => false⟩
      have := same_truth hT (w := w) (w' := w') hw (by simp [w']) fun q hq => by
        obtain ⟨y, o⟩ := q
        by_cases hy : y = j
        · subst hy
          have ho : o ∈ org (T.qs w.ans) y := by simp [org, hq]
          have hpair : o = o₁ ∨ o = o₂ := by
            by_contra hn; push_neg at hn
            have : ({o₁, o₂, o} : Finset S) ⊆ org (T.qs w.ans) y := by
              intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
            have := Finset.card_le_card this
            rw [Finset.card_insert_of_notMem (by simp [ho12, Ne.symm hn.1]),
              Finset.card_pair (Ne.symm hn.2)] at this
            omega
          rcases hpair with rfl | rfl
          · simp [World.ans, w, w', ho12, single]
          · simp [World.ans, w, w', Ne.symm ho12, single]
        · simp [World.ans, w, w', single, hy] <;> split_ifs <;> rfl
      have := congrFun this j; simp [w, w', single] at this
    refine ⟨w, rfl, ?_⟩
    rw [show 2 * ∑ x ∈ P, c x + c j + ∑ x ∈ Pᶜ, c x = (1 + 1) * ∑ x ∈ P, c x + 1 * c j + ∑ x ∈ Pᶜ, c x by ring,
      ← weight_sum c P hj 1 1]
    refine bill_ge c T w.ans _ fun x => ?_
    by_cases hxj : x = j
    · subst hxj; simp [hj]; omega
    · simp only [hxj, if_false, add_zero]
      split_ifs with hx
      · exact hw1 w hw (fun q hq => hagree q hq) x hx hxj
      · exact Finset.one_le_card.2 (org_nonempty hT w hw x)

end Lower

section Upper

def solo (r : S) : List R → (R → Bool) → Tree R S
  | [], acc => .stop acc
  | x :: xs, acc => .ask (x, r) fun v => solo r xs (Function.update acc x v)

def pairT (p q r : S) : List R → (R → Bool) → Tree R S
  | [], acc => .stop acc
  | x :: xs, acc => .ask (x, p) fun v => .ask (x, q) fun v' =>
      if v = v' then pairT p q r xs (Function.update acc x v)
      else .ask (x, r) fun u => solo r xs (Function.update acc x u)

def E (c : R → ℕ) : List R → ℕ
  | [] => 0
  | x :: xs => max (c x - (xs.map c).sum) (E c xs)

theorem solo_run (w : World R S) {r : S} (hr : r ∉ w.bad) :
    ∀ (xs : List R) (acc : R → Bool), (solo r xs acc).run w.ans = fun y => if y ∈ xs then w.t y else acc y
  | [], acc => by funext y; simp [solo, Tree.run]
  | x :: xs, acc => by
      funext y
      simp only [solo, Tree.run, solo_run w hr xs, World.ans, hr, if_false, List.mem_cons]
      by_cases hy : y ∈ xs
      · simp [hy]
      · by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hy, hyx, Function.update_of_ne hyx]

theorem solo_cost (c : R → ℕ) (r : S) (a : R × S → Bool) :
    ∀ (xs : List R) (acc : R → Bool), (solo r xs acc).cost c a = (xs.map c).sum
  | [], acc => rfl
  | x :: xs, acc => by simp only [solo, Tree.cost_ask, solo_cost c r a xs, List.map_cons, List.sum_cons]

theorem pairT_run (w : World R S) (hw : w.bad.card ≤ 1) {p q r : S} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    ∀ (xs : List R) (acc : R → Bool), (pairT p q r xs acc).run w.ans = fun y => if y ∈ xs then w.t y else acc y
  | [], acc => by funext y; simp [pairT, Tree.run]
  | x :: xs, acc => by
      have one := Finset.card_le_one.1 hw
      simp only [pairT, Tree.run]
      split_ifs with heq
      ·
        have hv : w.ans (x, p) = w.t x := by
          by_cases hp : p ∈ w.bad
          · have hq : q ∉ w.bad := fun hq => hpq (one _ hp _ hq)
            rw [heq]; simp [World.ans, hq]
          · simp [World.ans, hp]
        rw [pairT_run w hw hpq hrp hrq xs, hv]
        funext y
        by_cases hy : y ∈ xs
        · simp [hy]
        · by_cases hyx : y = x
          · subst hyx; simp [hy]
          · simp [hy, hyx, Function.update_of_ne hyx]
      ·
        have hr : r ∉ w.bad := by
          intro hr
          by_cases hp : p ∈ w.bad
          · exact hrp (one _ hr _ hp)
          · by_cases hq : q ∈ w.bad
            · exact hrq (one _ hr _ hq)
            · exact heq (by simp [World.ans, hp, hq])
        simp only [Tree.run]
        rw [solo_run w hr xs]
        have hu : w.ans (x, r) = w.t x := by simp [World.ans, hr]
        rw [hu]
        funext y
        by_cases hy : y ∈ xs
        · simp [hy]
        · by_cases hyx : y = x
          · subst hyx; simp [hy]
          · simp [hy, hyx, Function.update_of_ne hyx]

theorem pairT_cost (c : R → ℕ) (p q r : S) (a : R × S → Bool) :
    ∀ (xs : List R) (acc : R → Bool), (pairT p q r xs acc).cost c a ≤ 2 * (xs.map c).sum + E c xs
  | [], acc => by simp [pairT, Tree.cost_stop, E]
  | x :: xs, acc => by
      simp only [pairT, Tree.cost_ask, List.map_cons, List.sum_cons, E]
      split_ifs with heq
      · have := pairT_cost c p q r a xs (Function.update acc x (a (x, p)))
        have := le_max_right (c x - (xs.map c).sum) (E c xs)
        omega
      · rw [Tree.cost_ask, solo_cost]
        dsimp only
        have := le_max_left (c x - (xs.map c).sum) (E c xs)
        omega

theorem pairT_cost_agree (c : R → ℕ) (p q r : S) (a : R × S → Bool) (ha : ∀ x, a (x, p) = a (x, q)) :
    ∀ (xs : List R) (acc : R → Bool), (pairT p q r xs acc).cost c a = 2 * (xs.map c).sum
  | [], acc => by simp [pairT, Tree.cost_stop]
  | x :: xs, acc => by
      simp only [pairT, Tree.cost_ask, List.map_cons, List.sum_cons, ha x, if_true]
      rw [pairT_cost_agree c p q r a ha xs]; ring

theorem pairT_correct {p q r : S} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (l : List R) (hl : ∀ x, x ∈ l)
    (acc : R → Bool) : Correct 1 (pairT p q r l acc) := fun w hw => by
  rw [pairT_run w hw hpq hrp hrq]; funext y; simp [hl y]

theorem E_one_le : ∀ xs : List R, E (fun _ => 1) xs ≤ 1
  | [] => by simp [E]
  | _ :: xs => by simp only [E]; have := E_one_le xs; omega

theorem E_one : ∀ xs : List R, xs ≠ [] → E (fun _ => 1) xs = 1
  | [], h => absurd rfl h
  | [_], _ => by simp [E]
  | _ :: y :: ys, _ => by
      have ih := E_one (y :: ys) (by simp)
      show max _ (E (fun _ => 1) (y :: ys)) = 1
      rw [ih]; exact max_eq_right (Nat.sub_le _ _)

theorem E_spec (c : R → ℕ) : ∀ l : List R, l ≠ [] →
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ (l₂.map c).sum ≤ c x ∧ E c l = c x - (l₂.map c).sum
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, [], by simp, by simp, by simp [E]⟩
  | x :: y :: ys, _ => by
      obtain ⟨l₁, z, l₂, hl, hle, hE⟩ := E_spec c (y :: ys) (by simp)
      by_cases hc : E c (y :: ys) ≤ c x - ((y :: ys).map c).sum ∧ ((y :: ys).map c).sum ≤ c x
      · exact ⟨[], x, y :: ys, by simp, hc.2, by rw [E]; exact max_eq_left hc.1⟩
      · refine ⟨x :: l₁, z, l₂, by simp [hl], hle, ?_⟩
        rw [E, ← hE]
        apply max_eq_right
        by_contra hlt; push_neg at hlt
        exact hc ⟨hlt.le, by omega⟩

end Upper

section Shared

theorem shared_lower {f : ℕ} (c : R → ℕ) (l : List R) (hnd : l.Nodup) (hl : ∀ x, x ∈ l) (hne : l ≠ [])
    (hdesc : l.Pairwise fun x y => c y ≤ c x) (T : Tree R S) (hT : Correct f T) :
    ∃ w : World R S, w.bad.card ≤ f ∧ (f + 1) * ∑ x, c x + f * E c l ≤ T.cost c w.ans := by
  classical
  obtain ⟨l₁, i, l₂, hsplit, hle, hE⟩ := E_spec c l hne
  set P : Finset R := (l₁ ++ [i]).toFinset
  have hP : P.Nonempty := ⟨i, by simp [P]⟩
  obtain ⟨j, hj, w, hw, hbill⟩ := adversary hT c P hP
  refine ⟨w, hw, le_trans ?_ hbill⟩
  have hnd' : (l₁ ++ i :: l₂).Nodup := hsplit ▸ hnd
  have hcompl : Pᶜ = l₂.toFinset := by
    ext y
    simp only [P, mem_compl, List.mem_toFinset, List.mem_append, List.mem_singleton]
    have hy := hl y
    rw [hsplit] at hy
    have hdisj := List.nodup_append.1 hnd'
    constructor
    · intro h; simp at hy; tauto
    · intro hy2 hy1
      rcases hy1 with h1 | rfl
      · exact List.disjoint_of_nodup_append hnd' h1 (List.mem_cons_of_mem _ hy2)
      · exact (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1 hy2
  have hsum2 : ∑ x ∈ Pᶜ, c x = (l₂.map c).sum := by
    rw [hcompl, List.sum_toFinset _ (List.nodup_append.1 hnd').2.1.of_cons]
  have htot : ∑ x, c x = ∑ x ∈ P, c x + ∑ x ∈ Pᶜ, c x := (Finset.sum_add_sum_compl P c).symm
  have hcj : c i ≤ c j := by
    have hj' : j ∈ l₁ ∨ j = i := by
      simp only [P, List.mem_toFinset, List.mem_append, List.mem_singleton] at hj; exact hj
    rcases hj' with h | rfl
    · rw [hsplit] at hdesc
      exact (List.pairwise_append.1 hdesc).2.2 j h i (by simp)
    · exact le_rfl
  rw [hE, htot, hsum2]
  rw [hsum2] at hbill
  have : f * (c i - (l₂.map c).sum) + f * (l₂.map c).sum ≤ f * c j := by
    rw [← mul_add, Nat.sub_add_cancel hle]; exact Nat.mul_le_mul_left _ hcj
  nlinarith

theorem shared_upper (c : R → ℕ) (l : List R) (hnd : l.Nodup) (hl : ∀ x, x ∈ l) {p q r : S} (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    Correct 1 (pairT p q r l fun _ => false) ∧
      ∀ w : World R S, (pairT p q r l fun _ => false).cost c w.ans ≤ 2 * ∑ x, c x + E c l := by
  refine ⟨pairT_correct hpq hrp hrq l hl _, fun w => ?_⟩
  have : ∑ x, c x = (l.map c).sum := by
    rw [← List.sum_toFinset _ hnd]; congr 1; ext x; simp [hl x]
  rw [this]; exact pairT_cost c p q r w.ans l _

theorem three_origins (hm : 3 ≤ Fintype.card S) : ∃ p q r : S, p ≠ q ∧ r ≠ p ∧ r ≠ q := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (univ : Finset S)) (n := 3) (by simpa using hm)
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht
  exact ⟨p, q, r, hpq, Ne.symm hpr, Ne.symm hqr⟩

theorem shared_exact (hm : 3 ≤ Fintype.card S) (c : R → ℕ) (l : List R) (hnd : l.Nodup) (hl : ∀ x, x ∈ l)
    (hne : l ≠ []) (hdesc : l.Pairwise fun x y => c y ≤ c x) :
    (∃ T : Tree R S, Correct 1 T ∧ ∀ w : World R S, w.bad.card ≤ 1 → T.cost c w.ans ≤ 2 * ∑ x, c x + E c l) ∧
      ∀ T : Tree R S, Correct 1 T → ∃ w : World R S, w.bad.card ≤ 1 ∧ 2 * ∑ x, c x + E c l ≤ T.cost c w.ans := by
  obtain ⟨p, q, r, hpq, hrp, hrq⟩ := three_origins hm
  refine ⟨⟨_, (shared_upper c l hnd hl hpq hrp hrq).1, fun w _ => (shared_upper c l hnd hl hpq hrp hrq).2 w⟩,
    fun T hT => ?_⟩
  obtain ⟨w, hw, h⟩ := shared_lower (f := 1) c l hnd hl hne hdesc T hT
  exact ⟨w, hw, by simpa using h⟩

theorem shared_unit (hm : 3 ≤ Fintype.card S) [Nonempty R] :
    (∃ T : Tree R S, Correct 1 T ∧ ∀ w : World R S, w.bad.card ≤ 1 → T.cost (fun _ => 1) w.ans ≤
        2 * Fintype.card R + 1) ∧
      ∀ T : Tree R S, Correct 1 T → ∃ w : World R S, w.bad.card ≤ 1 ∧
        2 * Fintype.card R + 1 ≤ T.cost (fun _ => 1) w.ans := by
  classical
  obtain ⟨l, hnd, hl⟩ : ∃ l : List R, l.Nodup ∧ ∀ x, x ∈ l := ⟨univ.toList, nodup_toList _, by simp⟩
  have hne : l ≠ [] := by
    obtain ⟨x⟩ := ‹Nonempty R›; intro h; simpa [h] using hl x
  have hdesc : l.Pairwise fun (x y : R) => (fun _ => 1 : R → ℕ) y ≤ (fun _ => 1 : R → ℕ) x :=
    List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
  have hE : E (fun _ => 1) l = 1 := E_one l hne
  obtain ⟨hup, hlo⟩ := shared_exact hm (fun _ => 1) l hnd hl hne hdesc
  simp only [hE, Finset.sum_const, card_univ, smul_eq_mul, mul_one] at hup hlo
  exact ⟨hup, hlo⟩

end Shared

section Sealed

theorem group_lower [Nonempty R] (T : Tree R S) (hT : Correct 1 T) :
    ∃ P : Finset S, 2 ≤ P.card ∧ ∀ b, ∃ w : World R S, w.bad = {b} ∧
      2 * Fintype.card R + (if b ∈ P then 1 else 0) ≤ T.cost (fun _ => 1) w.ans := by
  classical
  obtain ⟨j, -, o₁, o₂, h12, hw⟩ := adversary_two hT (fun _ => 1) univ univ_nonempty
  refine ⟨{o₁, o₂}, by rw [Finset.card_pair h12], fun b => ?_⟩
  by_cases hb : b ∈ ({o₁, o₂} : Finset S)
  · obtain ⟨w, hwb, hc⟩ := hw b hb
    refine ⟨w, hwb, ?_⟩
    simpa [hb, Finset.sum_const, card_univ] using hc
  · refine ⟨⟨fun _ => false, {b}, fun _ => false⟩, rfl, ?_⟩
    have h0 : (⟨fun _ => false, {b}, fun _ => false⟩ : World R S).ans = zero := by
      funext q; simp [World.ans, zero]
    rw [h0, if_neg hb, add_zero]
    have := bill_ge (fun _ => 1) T zero (fun _ => 2) fun x => by simpa using org_zero hT x
    simpa [Finset.sum_const, card_univ, mul_comm] using this

variable {G : Type*} [Fintype G] [DecidableEq G] {Rg : G → Type*} [∀ i, Fintype (Rg i)] [∀ i, DecidableEq (Rg i)]

structure JWorld (Rg : G → Type*) (S : Type*) where
  t : ∀ i, Rg i → Bool
  bad : Finset S
  lie : ∀ i, Rg i → Bool

def JWorld.loc (w : JWorld Rg S) (i : G) : World (Rg i) S := ⟨w.t i, w.bad, w.lie i⟩

def sealedCost (T : ∀ i, Tree (Rg i) S) (w : JWorld Rg S) : ℕ :=
  ∑ i, (T i).cost (fun _ => 1) (w.loc i).ans

theorem le_ceil_of_le_mul {a m k : ℕ} (hm : 0 < m) (h : a ≤ m * k) : (a + m - 1) / m ≤ k := by
  rw [Nat.div_le_iff_le_mul_add_pred hm]; generalize m * k = t at *; omega

theorem sealed_lower [∀ i, Nonempty (Rg i)] (hm : 0 < Fintype.card S) (T : ∀ i, Tree (Rg i) S)
    (hT : ∀ i, Correct 1 (T i)) :
    ∃ w : JWorld Rg S, w.bad.card ≤ 1 ∧
      2 * ∑ i, Fintype.card (Rg i) + (2 * Fintype.card G + Fintype.card S - 1) / Fintype.card S ≤
        sealedCost T w := by
  classical
  choose P hP2 hPw using fun i => group_lower (T i) (hT i)
  let cnt : S → ℕ := fun b => (univ.filter fun i => b ∈ P i).card
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ cnt (univ_nonempty_iff.2 (Fintype.card_pos_iff.1 hm))
  have hdouble : 2 * Fintype.card G ≤ ∑ b, cnt b := by
    have : ∑ b, cnt b = ∑ i, (P i).card := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [this, ← card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => hP2 i
  have hmax : ∑ b', cnt b' ≤ Fintype.card S * cnt b := by
    have := Finset.sum_le_card_nsmul univ cnt (cnt b) fun b' _ => hb b' (mem_univ _)
    simpa [card_univ] using this
  have hceil := le_ceil_of_le_mul hm (hdouble.trans hmax)
  choose w hwb hwc using fun i => hPw i b
  let W : JWorld Rg S := ⟨fun i => (w i).t, {b}, fun i => (w i).lie⟩
  have hloc : ∀ i, W.loc i = w i := fun i => by
    cases hwi : w i with
    | mk t bad lie =>
      have := hwb i; rw [hwi] at this; simp only at this
      simp [JWorld.loc, W, hwi, this]
  refine ⟨W, by simp [W], ?_⟩
  have : ∑ i, (2 * Fintype.card (Rg i) + if b ∈ P i then 1 else 0) ≤ sealedCost T W := by
    unfold sealedCost
    exact Finset.sum_le_sum fun i _ => by rw [hloc]; exact hwc i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at this
  simp only [Nat.cast_id] at this
  exact le_trans (by simp only [cnt] at hceil; omega) this

theorem mod_ne (a k m : ℕ) (hk : 0 < k) (hkm : k < m) : (a + k) % m ≠ a % m := by
  intro h
  have h' : a + k ≡ a + 0 [MOD m] := by rw [add_zero]; exact h
  have := Nat.ModEq.add_left_cancel' a h'
  have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_zero_iff_dvd).1 this) hkm
  omega

theorem count_slots {ι' : Type*} {s : Finset ι'} {m : ℕ} (hm : 0 < m) (sl : ι' → ℕ) (N v : ℕ)
    (hlt : ∀ i ∈ s, sl i < N) (hmod : ∀ i ∈ s, sl i % m = v) (hinj : Set.InjOn sl s) :
    s.card ≤ (N + m - 1) / m := by
  have := Finset.card_le_card_of_injOn (fun i => sl i / m) (t := Finset.range ((N + m - 1) / m))
    (fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio]
      have h1 : sl i / m ≤ (N - 1) / m := Nat.div_le_div_right (by have := hlt i hi; omega)
      have h2 : (N - 1 + m) / m = (N - 1) / m + 1 := Nat.add_div_right _ hm
      have h3 : N - 1 + m = N + m - 1 := by have := hlt i hi; omega
      rw [h3] at h2; omega)
    (fun i hi i' hi' h => hinj hi hi' (by
      have h1 := Nat.div_add_mod (sl i) m
      have h2 := Nat.div_add_mod (sl i') m
      simp only at h
      rw [hmod i hi] at h1; rw [hmod i' hi'] at h2; rw [h] at h1
      omega))
  simpa using this

theorem sealed_upper (hm : 3 ≤ Fintype.card S) :
    ∃ T : ∀ i, Tree (Rg i) S, (∀ i, Correct 1 (T i)) ∧ ∀ w : JWorld Rg S, w.bad.card ≤ 1 →
      sealedCost T w ≤ 2 * ∑ i, Fintype.card (Rg i) + (2 * Fintype.card G + Fintype.card S - 1) / Fintype.card S := by
  classical
  set m := Fintype.card S
  have hm0 : 0 < m := by omega
  let e : S ≃ Fin m := Fintype.equivFin S
  let ι : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let o : ℕ → S := fun s => e.symm ⟨s % m, Nat.mod_lt _ hm0⟩
  let pp : G → S := fun i => o (2 * (ι i : ℕ))
  let qq : G → S := fun i => o (2 * (ι i : ℕ) + 1)
  let rr : G → S := fun i => o (2 * (ι i : ℕ) + 2)
  have hinj : ∀ s s', o s = o s' ↔ s % m = s' % m := fun s s' => by
    simp only [o, e.symm.injective.eq_iff, Fin.mk.injEq]
  have hpq : ∀ i, pp i ≠ qq i := fun i h => by
    have := (hinj _ _).1 h
    exact mod_ne (2 * (ι i : ℕ)) 1 m (by norm_num) (by omega) this.symm
  have hrp : ∀ i, rr i ≠ pp i := fun i h => by
    have := (hinj _ _).1 h
    exact mod_ne (2 * (ι i : ℕ)) 2 m (by norm_num) (by omega) this
  have hrq : ∀ i, rr i ≠ qq i := fun i h => by
    have := (hinj _ _).1 h
    exact mod_ne (2 * (ι i : ℕ) + 1) 1 m (by norm_num) (by omega) (by rw [add_assoc]; exact this)
  let lst : ∀ i, List (Rg i) := fun i => univ.toList
  refine ⟨fun i => pairT (pp i) (qq i) (rr i) (lst i) fun _ => false,
    fun i => pairT_correct (hpq i) (hrp i) (hrq i) _ (by simp [lst]) _, fun w hw => ?_⟩

  have hloc : ∀ i, (pairT (pp i) (qq i) (rr i) (lst i) fun _ => false).cost (fun _ => 1) (w.loc i).ans ≤
      2 * Fintype.card (Rg i) + if (pp i ∈ w.bad ∨ qq i ∈ w.bad) then 1 else 0 := fun i => by
    have hlen : ((lst i).map fun _ => (1 : ℕ)).sum = Fintype.card (Rg i) := by
      simp [lst, List.map_const', Finset.length_toList]
    split_ifs with hb
    · have := pairT_cost (fun _ => 1) (pp i) (qq i) (rr i) (w.loc i).ans (lst i) (fun _ => false)
      have := E_one_le (lst i)
      omega
    · push_neg at hb
      rw [pairT_cost_agree (fun _ => 1) (pp i) (qq i) (rr i) (w.loc i).ans
        (fun x => by simp [World.ans, JWorld.loc, hb.1, hb.2]) (lst i), hlen]
      omega
  unfold sealedCost
  refine (Finset.sum_le_sum fun i _ => hloc i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine Nat.add_le_add_left ?_ _
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]

  rcases Finset.eq_empty_or_nonempty w.bad with h0 | ⟨b, hb⟩
  · simp [h0]
  · have hbad : ∀ z, z ∈ w.bad ↔ z = b := fun z =>
      ⟨fun hz => Finset.card_le_one.1 hw _ hz _ hb, fun h => h ▸ hb⟩
    simp only [hbad]

    let slot : G → ℕ := fun i => if pp i = b then 2 * (ι i : ℕ) else 2 * (ι i : ℕ) + 1
    exact count_slots hm0 slot (2 * Fintype.card G) (e b).val
      (fun i _ => by have := (ι i).isLt; simp only [slot]; split_ifs <;> omega)
      (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [slot]
        split_ifs with h
        · rw [← h]; simp [pp, o]
        · rw [← hi.resolve_left h]; simp [qq, o])
      (fun i _ i' _ h => by
        have h2 : slot i / 2 = slot i' / 2 := by rw [h]
        have hs : ∀ k, slot k / 2 = ι k := fun k => by simp only [slot]; split_ifs <;> omega
        rw [hs, hs] at h2
        exact ι.injective (Fin.ext h2))

theorem sealed_moving [∀ i, Nonempty (Rg i)] (T : ∀ i, Tree (Rg i) S) (hT : ∀ i, Correct 1 (T i)) :
    ∃ w : ∀ i, World (Rg i) S, (∀ i, (w i).bad.card ≤ 1) ∧
      2 * ∑ i, Fintype.card (Rg i) + Fintype.card G ≤ ∑ i, (T i).cost (fun _ => 1) (w i).ans := by
  classical
  choose P hP2 hPw using fun i => group_lower (T i) (hT i)
  have hne : ∀ i, (P i).Nonempty := fun i => Finset.card_pos.1 (by have := hP2 i; omega)
  choose b hb using hne
  choose w hwb hwc using fun i => hPw i (b i)
  refine ⟨w, fun i => by rw [hwb i, Finset.card_singleton], ?_⟩
  have : ∀ i, 2 * Fintype.card (Rg i) + 1 ≤ (T i).cost (fun _ => 1) (w i).ans := fun i => by
    have := hwc i; rw [if_pos (hb i)] at this; exact this
  calc 2 * ∑ i, Fintype.card (Rg i) + Fintype.card G = ∑ i, (2 * Fintype.card (Rg i) + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => this i

theorem sealed_exact [∀ i, Nonempty (Rg i)] (hm : 3 ≤ Fintype.card S) :
    (∃ T : ∀ i, Tree (Rg i) S, (∀ i, Correct 1 (T i)) ∧ ∀ w : JWorld Rg S, w.bad.card ≤ 1 →
      sealedCost T w ≤ 2 * ∑ i, Fintype.card (Rg i) + (2 * Fintype.card G + Fintype.card S - 1) / Fintype.card S) ∧
    ∀ T : ∀ i, Tree (Rg i) S, (∀ i, Correct 1 (T i)) → ∃ w : JWorld Rg S, w.bad.card ≤ 1 ∧
      2 * ∑ i, Fintype.card (Rg i) + (2 * Fintype.card G + Fintype.card S - 1) / Fintype.card S ≤ sealedCost T w :=
  ⟨sealed_upper hm, fun T hT => sealed_lower (by omega) T hT⟩

end Sealed

section Fixed

def FixedWorks (f : ℕ) (L : List (R × S)) : Prop :=
  ∃ δ : (R × S → Bool) → R → Bool, (∀ a a', (∀ q ∈ L, a q = a' q) → δ a = δ a') ∧
    ∀ w : World R S, w.bad.card ≤ f → δ w.ans = w.t

theorem fixed_three {L : List (R × S)} (h : FixedWorks 1 L) (x : R) : 3 ≤ (org L x).card := by
  classical
  obtain ⟨δ, hδ, hcorr⟩ := h
  by_contra hlt; push_neg at hlt

  obtain ⟨A, hA, hA1, hB1⟩ : ∃ A ⊆ org L x, A.card ≤ 1 ∧ (org L x \ A).card ≤ 1 := by
    rcases Finset.eq_empty_or_nonempty (org L x) with h0 | ⟨o, ho⟩
    · exact ⟨∅, by simp, by simp, by simp [h0]⟩
    · refine ⟨{o}, by simpa using ho, by simp, ?_⟩
      have := Finset.card_sdiff_add_card_eq_card (s := {o}) (t := org L x) (by simpa using ho)
      simp at this; omega
  let w : World R S := ⟨fun _ => false, org L x \ A, single x⟩
  let w' : World R S := ⟨single x, A, fun _ => false⟩
  have := hδ w.ans w'.ans fun q hq => by
    obtain ⟨y, o⟩ := q
    by_cases hy : y = x
    · subst hy
      have ho : o ∈ org L y := by simp [org, hq]
      by_cases hoA : o ∈ A
      · simp [World.ans, w, w', hoA]
      · simp [World.ans, w, w', hoA, ho, single]
    · simp [World.ans, w, w', single, hy] <;> split_ifs <;> rfl
  rw [hcorr w hB1, hcorr w' hA1] at this
  have := congrFun this x; simp [w, w', single] at this

theorem fixed_lower (c : R → ℕ) {L : List (R × S)} (h : FixedWorks 1 L) : 3 * ∑ x, c x ≤ (L.map fun q => c q.1).sum := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_org_le c L)
  rw [mul_comm]; exact Nat.mul_le_mul_left _ (fixed_three h x)

def trip (p q r : S) : List R → List (R × S)
  | [] => []
  | x :: xs => (x, p) :: (x, q) :: (x, r) :: trip p q r xs

theorem mem_trip (p q r : S) {x : R} : ∀ {l : List R}, x ∈ l →
    (x, p) ∈ trip p q r l ∧ (x, q) ∈ trip p q r l ∧ (x, r) ∈ trip p q r l
  | y :: ys, h => by
      rcases List.mem_cons.1 h with rfl | h
      · simp [trip]
      · have := mem_trip p q r h
        simp only [trip, List.mem_cons]
        exact ⟨Or.inr (Or.inr (Or.inr this.1)), Or.inr (Or.inr (Or.inr this.2.1)), Or.inr (Or.inr (Or.inr this.2.2))⟩

theorem sum_trip (c : R → ℕ) (p q r : S) : ∀ l : List R,
    ((trip p q r l).map fun q => c q.1).sum = 3 * (l.map c).sum
  | [] => rfl
  | x :: xs => by
      simp only [trip, List.map_cons, List.sum_cons, sum_trip c p q r xs]; ring

theorem fixed_upper (c : R → ℕ) {p q r : S} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    ∃ L : List (R × S), FixedWorks 1 L ∧ (L.map fun q => c q.1).sum = 3 * ∑ x, c x := by
  classical
  refine ⟨trip p q r univ.toList, ⟨fun a x => (a (x, p) && a (x, q)) || (a (x, r) && (a (x, p) || a (x, q))),
    fun a a' h => ?_, fun w hw => ?_⟩, ?_⟩
  · funext x
    have hx := mem_trip p q r (Finset.mem_toList.2 (mem_univ x))
    have hp : a (x, p) = a' (x, p) := h _ hx.1
    have hq : a (x, q) = a' (x, q) := h _ hx.2.1
    have hr : a (x, r) = a' (x, r) := h _ hx.2.2
    dsimp only
    rw [hp, hq, hr]
  · funext x
    have one := Finset.card_le_one.1 hw
    by_cases hp : p ∈ w.bad
    · have hq : q ∉ w.bad := fun hq => hpq (one _ hp _ hq)
      have hr : r ∉ w.bad := fun hr => hrp (one _ hr _ hp)
      simp only [World.ans, hp, hq, hr, if_true, if_false]
      cases w.t x <;> cases w.lie x <;> rfl
    · by_cases hq : q ∈ w.bad
      · have hr : r ∉ w.bad := fun hr => hrq (one _ hr _ hq)
        simp only [World.ans, hp, hq, hr, if_true, if_false]
        cases w.t x <;> cases w.lie x <;> rfl
      · simp only [World.ans, hp, hq, if_false]
        cases w.t x <;> split_ifs <;> simp
  · rw [sum_trip, Finset.sum_map_toList]

end Fixed

section Numbers

def c9 : Fin 4 → ℕ := ![9, 1, 1, 1]

theorem weighted_example :
    (∃ T : Tree (Fin 4) (Fin 3), Correct 1 T ∧ ∀ w : World (Fin 4) (Fin 3), w.bad.card ≤ 1 → T.cost c9 w.ans ≤ 30) ∧
      ∀ T : Tree (Fin 4) (Fin 3), Correct 1 T → ∃ w : World (Fin 4) (Fin 3), w.bad.card ≤ 1 ∧ 30 ≤ T.cost c9 w.ans := by
  have h := shared_exact (R := Fin 4) (S := Fin 3) (by simp) c9 [0, 1, 2, 3] (by decide) (by decide) (by decide)
    (by decide)
  have hv : 2 * ∑ x, c9 x + E c9 [0, 1, 2, 3] = 30 := by decide
  rw [hv] at h; exact h

theorem costly_last :
    (∀ w : World (Fin 4) (Fin 3), (pairT 0 1 2 [1, 2, 3, 0] fun _ => false).cost c9 w.ans ≤ 33) ∧
      (pairT (0 : Fin 3) 1 2 [1, 2, 3, 0] fun _ => false).cost c9 (⟨fun _ => false, {0}, single 0⟩ : World _ _).ans
        = 33 := by
  refine ⟨fun w => ?_, by decide⟩
  have := pairT_cost c9 (0 : Fin 3) 1 2 w.ans [1, 2, 3, 0] fun _ => false
  have hv : 2 * ([1, 2, 3, 0].map c9).sum + E c9 [1, 2, 3, 0] = 33 := by decide
  omega

theorem table :
    (3 * ∑ _x : Fin 3 × Fin 2, 1 = 18) ∧
    (∀ L : List ((Fin 3 × Fin 2) × Fin 3), FixedWorks 1 L → 18 ≤ L.length) ∧
    (2 * Fintype.card (Fin 2) + 1 = 5 ∧ 3 * 5 = 15) ∧
    (2 * ∑ _i : Fin 3, Fintype.card (Fin 2) + (2 * Fintype.card (Fin 3) + Fintype.card (Fin 3) - 1) /
      Fintype.card (Fin 3) = 14) ∧
    (2 * Fintype.card (Fin 3 × Fin 2) + 1 = 13) := by
  refine ⟨by decide, fun L hL => ?_, by decide, by decide, by decide⟩
  have := fixed_lower (fun _ => 1) hL
  simpa [List.map_const', Finset.sum_const] using this

theorem table_derived :
    ((∃ L : List ((Fin 3 × Fin 2) × Fin 3), FixedWorks 1 L ∧ L.length = 18) ∧
      ∀ L : List ((Fin 3 × Fin 2) × Fin 3), FixedWorks 1 L → 18 ≤ L.length) ∧
    ((∃ T : Tree (Fin 2) (Fin 3), Correct 1 T ∧
        ∀ w : World (Fin 2) (Fin 3), w.bad.card ≤ 1 → T.cost (fun _ => 1) w.ans ≤ 5) ∧
      (∀ T : Tree (Fin 2) (Fin 3), Correct 1 T →
        ∃ w : World (Fin 2) (Fin 3), w.bad.card ≤ 1 ∧ 5 ≤ T.cost (fun _ => 1) w.ans) ∧
      ∀ T : Fin 3 → Tree (Fin 2) (Fin 3), (∀ i, Correct 1 (T i)) →
        ∃ w : Fin 3 → World (Fin 2) (Fin 3), (∀ i, (w i).bad.card ≤ 1) ∧
          15 ≤ ∑ i, (T i).cost (fun _ => 1) (w i).ans) ∧
    ((∃ T : Fin 3 → Tree (Fin 2) (Fin 3), (∀ i, Correct 1 (T i)) ∧
        ∀ w : JWorld (fun _ : Fin 3 => Fin 2) (Fin 3), w.bad.card ≤ 1 → sealedCost T w ≤ 14) ∧
      ∀ T : Fin 3 → Tree (Fin 2) (Fin 3), (∀ i, Correct 1 (T i)) →
        ∃ w : JWorld (fun _ : Fin 3 => Fin 2) (Fin 3), w.bad.card ≤ 1 ∧ 14 ≤ sealedCost T w) ∧
    ((∃ T : Tree (Fin 3 × Fin 2) (Fin 3), Correct 1 T ∧
        ∀ w : World (Fin 3 × Fin 2) (Fin 3), w.bad.card ≤ 1 → T.cost (fun _ => 1) w.ans ≤ 13) ∧
      ∀ T : Tree (Fin 3 × Fin 2) (Fin 3), Correct 1 T →
        ∃ w : World (Fin 3 × Fin 2) (Fin 3), w.bad.card ≤ 1 ∧ 13 ≤ T.cost (fun _ => 1) w.ans) := by
  refine ⟨⟨?_, table.2.1⟩, ?_, ?_, ?_⟩
  · obtain ⟨L, hL, hs⟩ := fixed_upper (R := Fin 3 × Fin 2) (fun _ => 1) (p := (0 : Fin 3)) (q := 1) (r := 2)
      (by decide) (by decide) (by decide)
    refine ⟨L, hL, ?_⟩
    simpa [List.map_const', Finset.sum_const] using hs
  · have h := shared_unit (R := Fin 2) (S := Fin 3) (by simp)
    simp only [Fintype.card_fin] at h
    refine ⟨h.1, h.2, fun T hT => ?_⟩
    obtain ⟨w, hw, hc⟩ := sealed_moving (G := Fin 3) (Rg := fun _ => Fin 2) (S := Fin 3) T hT
    refine ⟨w, hw, ?_⟩
    simpa [Fintype.card_fin, Finset.sum_const] using hc
  · have h := sealed_exact (G := Fin 3) (Rg := fun _ => Fin 2) (S := Fin 3) (by simp)
    simpa [Fintype.card_fin, Finset.sum_const] using h
  · have h := shared_unit (R := Fin 3 × Fin 2) (S := Fin 3) (by simp)
    simpa [Fintype.card_prod, Fintype.card_fin] using h

end Numbers

end Lex.Inquiry
