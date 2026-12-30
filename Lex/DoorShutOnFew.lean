import Lex.TotalAsChooser
import Lex.AveragedRelief

namespace Lex.DoorShutOnFew

open Finset Filter Contract

section Lists

variable {ι : Type*} {I : Finset ι} {w p d : ι → ℝ}

noncomputable def excess (I : Finset ι) (w x : ι → ℝ) (r : ℝ) : ℝ := ∑ i ∈ I, w i * max (x i - r) 0

def WorstFirst (I : Finset ι) (w p d : ι → ℝ) : Prop :=
  ∀ e : ι → ℝ, (∀ i ∈ I, 0 ≤ e i ∧ e i ≤ w i) →
    ∃ f : ι → ℝ, (∀ i ∈ I, 0 ≤ f i ∧ f i ≤ w i) ∧ ∑ i ∈ I, f i = ∑ i ∈ I, e i ∧ ∑ i ∈ I, e i * p i ≤ ∑ i ∈ I, f i * d i

theorem exists_worst (d : ι → ℝ) (I : Finset ι) (hw : ∀ i ∈ I, 0 ≤ w i) (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ ∑ i ∈ I, w i) :
    ∃ (f : ι → ℝ) (r : ℝ), (∀ i ∈ I, 0 ≤ f i ∧ f i ≤ w i) ∧ ∑ i ∈ I, f i = σ ∧ ∀ i ∈ I, (r < d i → f i = w i) ∧ (d i < r → f i = 0) := by
  classical
  induction I using Finset.induction_on_max_value d generalizing σ with
  | empty => exact ⟨fun _ => 0, 0, by simp, by simp at h1 ⊢; linarith, by simp⟩
  | insert a I ha hmax ih =>
    rw [Finset.sum_insert ha] at h1
    have hne : ∀ i ∈ I, i ≠ a := fun i hi e => ha (e ▸ hi)
    have hwa := hw a (Finset.mem_insert_self _ _)
    rcases le_or_gt σ (w a) with hs | hs
    · refine ⟨fun i => if i = a then σ else 0, d a, fun i hi => ?_, ?_, fun i hi => ?_⟩
      · by_cases e : i = a
        · subst e; simp [h0, hs]
        · simp [e, hw i hi]
      · rw [Finset.sum_insert ha, Finset.sum_eq_zero fun i hi => by simp [hne i hi]]; simp
      · rcases Finset.mem_insert.1 hi with e | hi'
        · subst e; simp
        · exact ⟨fun h => absurd h (not_lt.2 (hmax i hi')), fun _ => by simp [hne i hi']⟩
    · obtain ⟨f, r, hf, hsum, hr⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)) (σ - w a) (by linarith) (by linarith)
      refine ⟨fun i => if i = a then w a else f i, r, fun i hi => ?_, ?_, fun i hi => ?_⟩
      · rcases Finset.mem_insert.1 hi with e | hi'
        · subst e; simp [hwa]
        · simpa [hne i hi'] using hf i hi'
      · rw [Finset.sum_insert ha, Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (hne i hi)], hsum]; simp
      · rcases Finset.mem_insert.1 hi with e | hi'
        · subst e
          refine ⟨fun _ => by simp, fun hlt => ?_⟩
          exfalso
          have : ∑ i ∈ I, f i = 0 := Finset.sum_eq_zero fun j hj => (hr j hj).2 ((hmax j hj).trans_lt hlt)
          linarith
        · simpa [hne i hi'] using hr i hi'

theorem worstFirst_iff (hw : ∀ i ∈ I, 0 ≤ w i) : WorstFirst I w p d ↔ ∀ r, excess I w p r ≤ excess I w d r := by
  classical
  have shift : ∀ (f x : ι → ℝ) (r : ℝ), ∑ i ∈ I, f i * (x i - r) = ∑ i ∈ I, f i * x i - r * ∑ i ∈ I, f i := fun f x r => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have le_ex : ∀ (f x : ι → ℝ) (r : ℝ), (∀ i ∈ I, 0 ≤ f i ∧ f i ≤ w i) → ∑ i ∈ I, f i * (x i - r) ≤ excess I w x r :=
    fun f x r hf => Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hf i hi).1).trans (mul_le_mul_of_nonneg_right (hf i hi).2 (le_max_right _ _))
  constructor
  · intro h r
    obtain ⟨f, hf, hs, hle⟩ := h (fun i => if r < p i then w i else 0) fun i hi => by
      by_cases e : r < p i
      · simp [e, hw i hi]
      · simp [e, hw i hi]
    have e1 : excess I w p r = ∑ i ∈ I, (if r < p i then w i else 0) * (p i - r) := Finset.sum_congr rfl fun i _ => by
      by_cases e : r < p i
      · simp only [e, ite_true]; rw [max_eq_left (by linarith)]
      · simp only [e, ite_false]; rw [max_eq_right (by linarith), mul_zero, zero_mul]
    have := le_ex f d r hf
    rw [shift] at this
    rw [e1, shift, ← hs]
    linarith
  · intro h e he
    obtain ⟨f, r, hf, hs, hr⟩ := exists_worst d I hw (∑ i ∈ I, e i) (Finset.sum_nonneg fun i hi => (he i hi).1)
      (Finset.sum_le_sum fun i hi => (he i hi).2)
    refine ⟨f, hf, hs, ?_⟩
    have e1 : excess I w d r = ∑ i ∈ I, f i * (d i - r) := Finset.sum_congr rfl fun i hi => by
      rcases lt_trichotomy (d i) r with hl | hl | hl
      · rw [max_eq_right (by linarith), (hr i hi).2 hl, mul_zero, zero_mul]
      · rw [hl, sub_self, max_self, mul_zero, mul_zero]
      · rw [max_eq_left (by linarith), (hr i hi).1 hl]
    have h1 := (le_ex e p r he).trans (h r)
    rw [e1, shift, shift, hs] at h1
    linarith

theorem exists_worst_set (d : ι → ℝ) (I : Finset ι) (n : ℕ) (hn : n ≤ I.card) :
    ∃ B ⊆ I, ∃ r : ℝ, B.card = n ∧ (∀ i ∈ I, r < d i → i ∈ B) ∧ ∀ i ∈ B, r ≤ d i := by
  classical
  induction I using Finset.induction_on_max_value d generalizing n with
  | empty => exact ⟨∅, Finset.Subset.refl _, 0, by simp only [Finset.card_empty, Nat.le_zero] at hn ⊢; exact hn.symm, by simp, by simp⟩
  | insert a I ha hmax ih =>
    rcases n with - | n
    · refine ⟨∅, Finset.empty_subset _, d a, rfl, fun i hi h => ?_, by simp⟩
      rcases Finset.mem_insert.1 hi with e | hi'
      · subst e; exact absurd h (lt_irrefl _)
      · exact absurd h (not_lt.2 (hmax i hi'))
    · rw [Finset.card_insert_of_notMem ha] at hn
      obtain ⟨B, hB, r, hc, h1, h2⟩ := ih n (by omega)
      refine ⟨insert a B, Finset.insert_subset_insert _ hB, min r (d a), ?_, fun i hi h => ?_, fun i hi => ?_⟩
      · rw [Finset.card_insert_of_notMem fun h => ha (hB h), hc]
      · rcases Finset.mem_insert.1 hi with e | hi'
        · exact Finset.mem_insert.2 (Or.inl e)
        · refine Finset.mem_insert_of_mem (h1 i hi' ?_)
          rcases min_lt_iff.1 h with h | h
          · exact h
          · exact absurd h (not_lt.2 (hmax i hi'))
      · rcases Finset.mem_insert.1 hi with e | hi'
        · rw [e]; exact min_le_right _ _
        · exact (min_le_left _ _).trans (h2 i hi')

theorem worstFirst_sets_iff : (∀ A ⊆ I, ∃ B ⊆ I, B.card = A.card ∧ ∑ i ∈ A, p i ≤ ∑ i ∈ B, d i) ↔
    ∀ r, ∑ i ∈ I, max (p i - r) 0 ≤ ∑ i ∈ I, max (d i - r) 0 := by
  classical
  have shift : ∀ (B : Finset ι) (x : ι → ℝ) (r : ℝ), ∑ i ∈ B, (x i - r) = ∑ i ∈ B, x i - B.card * r := fun B x r => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have le_ex : ∀ (B : Finset ι) (x : ι → ℝ) (r : ℝ), B ⊆ I → ∑ i ∈ B, (x i - r) ≤ ∑ i ∈ I, max (x i - r) 0 := fun B x r hB =>
    (Finset.sum_le_sum fun i _ => le_max_left _ 0).trans (Finset.sum_le_sum_of_subset_of_nonneg hB fun i _ _ => le_max_right _ _)
  constructor
  · intro h r
    obtain ⟨B, hB, hc, hle⟩ := h (I.filter fun i => r < p i) (Finset.filter_subset _ _)
    have e1 : ∑ i ∈ I, max (p i - r) 0 = ∑ i ∈ I.filter (fun i => r < p i), (p i - r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases e : r < p i
      · simp only [e, ite_true]; exact max_eq_left (by linarith)
      · simp only [e, ite_false]; exact max_eq_right (by linarith)
    have := le_ex B d r hB
    rw [shift, hc] at this
    rw [e1, shift]
    linarith
  · intro h A hA
    obtain ⟨B, hB, r, hc, h1, h2⟩ := exists_worst_set d I A.card (Finset.card_le_card hA)
    refine ⟨B, hB, hc, ?_⟩
    have e1 : ∑ i ∈ I, max (d i - r) 0 = ∑ i ∈ B, (d i - r) := by
      rw [← Finset.sum_subset hB fun i hi hn => max_eq_right (by linarith [not_lt.1 fun e => hn (h1 i hi e)])]
      exact Finset.sum_congr rfl fun i hi => max_eq_left (by linarith [h2 i hi])
    have := (le_ex A p r hA).trans (h r)
    rw [e1, shift, shift, hc] at this
    linarith

end Lists

variable {W : World} {C : Contract W} {S G K : Finset W.Being} {shut opn : C.State → W.Being → ℝ}

theorem min_level (z x k : ℝ) : min (z - x) k = k - max (x - (z - k)) 0 := by
  rcases le_total (z - x) k with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem sum_min {ι : Type*} (I : Finset ι) (w z x : ι → ℝ) (k : ℝ) :
    ∑ i ∈ I, w i * min (z i - x i) k = k * ∑ i ∈ I, w i - ∑ i ∈ I, w i * max (x i - (z i - k)) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [min_level]; ring

theorem one_level_iff (ho : ∀ s b, b ∉ S → shut s b = opn s b) {z : ℝ} {p d : C.State → W.Being → ℝ}
    (hp : ∀ s, ∀ b ∈ S, shut s b = z - p s b) (hd : ∀ s, ∀ b ∈ S, opn s b = z - d s b) :
    PrefersP C shut opn ↔
      WorstFirst (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => p i.1 i.2) fun i => d i.1 i.2 := by
  rw [BareAnyTwo.prefersP_iff_caps ho, worstFirst_iff BareAnyTwo.wt_nonneg]
  have e : ∀ (u x : C.State → W.Being → ℝ), (∀ s, ∀ b ∈ S, u s b = z - x s b) → ∀ k,
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) k =
        k * ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 -
          excess (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => x i.1 i.2) (z - k) := fun u x hu k => by
    rw [Finset.sum_congr rfl fun i hi => by rw [hu i.1 i.2 (Finset.mem_product.1 hi).2]]
    exact sum_min _ _ (fun _ => z) _ k
  constructor
  · intro h r
    have := h (z - r)
    rw [e _ _ hp, e _ _ hd, sub_sub_cancel] at this
    linarith
  · intro h k
    rw [e _ _ hp, e _ _ hd]
    linarith [h (z - k)]

theorem known_iff (hne : C.states.Nonempty) (ho : ∀ s b, b ∉ S → shut s b = opn s b) {z c : ℝ} (hc : ∀ b ∈ S, C.chance b = c)
    {p d : W.Being → ℝ} (hp : ∀ s, ∀ b ∈ S, shut s b = z - p b) (hd : ∀ s, ∀ b ∈ S, opn s b = z - d b) :
    PrefersP C shut opn ↔ ∀ A ⊆ S, ∃ B ⊆ S, B.card = A.card ∧ ∑ b ∈ A, p b ≤ ∑ b ∈ B, d b := by
  rw [one_level_iff ho (p := fun _ => p) (d := fun _ => d) hp hd, worstFirst_iff BareAnyTwo.wt_nonneg, worstFirst_sets_iff]
  rcases S.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · simp [excess]
  have hc0 : 0 < c := hc b0 hb0 ▸ C.chance_pos b0
  have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  have e : ∀ (x : W.Being → ℝ) (r : ℝ), excess (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => x i.2) r =
      (∑ s ∈ C.states, C.prob s) * c * ∑ b ∈ S, max (x b - r) 0 := fun x r => by
    unfold excess
    rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by dsimp only; rw [hc b hb]
  refine forall_congr' fun r => ?_
  rw [e, e]
  exact mul_le_mul_iff_right₀ (mul_pos hP hc0)

theorem group_sum (L : W.Being → ℝ) (x : C.State → ℝ) {u : C.State → W.Being → ℝ} (hu : ∀ s, ∀ b ∈ G, u s b = L b - x s) (k : ℝ) :
    ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) k =
      k * ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 - ∑ b ∈ G, C.chance b * excess C.states C.prob x (L b - k) := by
  have key := sum_min (C.states ×ˢ G) (fun i => C.prob i.1 * C.chance i.2) (fun i => L i.2) (fun i => x i.1) k
  rw [Finset.sum_congr rfl fun i hi => by rw [hu i.1 i.2 (Finset.mem_product.1 hi).2], key]
  congr 1
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold excess
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem for_all [DecidableEq W.Being] (hGK : Disjoint G K) (ho : ∀ s b, b ∉ G → b ∉ K → shut s b = opn s b) {L : W.Being → ℝ}
    {p d : C.State → ℝ} (hp : ∀ s, ∀ b ∈ G, L b - p s ≤ shut s b) (hd : ∀ s, ∀ b ∈ G, opn s b ≤ L b - d s)
    (hG : WorstFirst C.states C.prob p d) {z : ℝ} {q r : C.State → W.Being → ℝ} (hq : ∀ s, ∀ b ∈ K, z - q s b ≤ shut s b)
    (hr : ∀ s, ∀ b ∈ K, opn s b ≤ z - r s b)
    (hK : WorstFirst (C.states ×ˢ K) (fun i => C.prob i.1 * C.chance i.2) (fun i => q i.1 i.2) fun i => r i.1 i.2) :
    PrefersP C shut opn := by
  classical
  rw [BareAnyTwo.prefersP_iff_caps (S := G ∪ K) fun s b hb => ho s b (fun h => hb (Finset.mem_union_left _ h))
    fun h => hb (Finset.mem_union_right _ h)]
  intro k
  have hdis : Disjoint (C.states ×ˢ G) (C.states ×ˢ K) := Finset.disjoint_product.2 (Or.inr hGK)
  rw [Finset.product_union, Finset.sum_union hdis, Finset.sum_union hdis]
  have mono : ∀ (H : Finset W.Being) (u v : C.State → W.Being → ℝ), (∀ s, ∀ b ∈ H, u s b ≤ v s b) →
      ∑ i ∈ C.states ×ˢ H, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) k ≤
        ∑ i ∈ C.states ×ˢ H, C.prob i.1 * C.chance i.2 * min (v i.1 i.2) k := fun H u v h =>
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_min_right k (h i.1 i.2 (Finset.mem_product.1 hi).2))
      (C.weight_pos i.1 i.2).le
  refine add_le_add ?_ ?_
  · refine (mono G _ (fun s b => L b - d s) hd).trans (le_trans ?_ (mono G (fun s b => L b - p s) _ hp))
    rw [group_sum L p (u := fun s b => L b - p s) fun _ _ _ => rfl, group_sum L d (u := fun s b => L b - d s) fun _ _ _ => rfl]
    have := (worstFirst_iff fun s _ => (C.prob_pos s).le).1 hG
    linarith [Finset.sum_le_sum fun b (_ : b ∈ G) => mul_le_mul_of_nonneg_left (this (L b - k)) (C.chance_pos b).le]
  · have := (worstFirst_iff BareAnyTwo.wt_nonneg).1 hK (z - k)
    have e : ∀ (u x : C.State → W.Being → ℝ), (∀ s, ∀ b ∈ K, u s b = z - x s b) →
        ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) k =
          k * ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 -
            excess (C.states ×ˢ K) (fun i => C.prob i.1 * C.chance i.2) (fun i => x i.1 i.2) (z - k) := fun u x hu => by
      rw [Finset.sum_congr rfl fun i hi => by rw [hu i.1 i.2 (Finset.mem_product.1 hi).2]]
      exact sum_min _ _ (fun _ => z) _ k
    refine (mono K _ (fun s b => z - r s b) hr).trans (le_trans ?_ (mono K (fun s b => z - q s b) _ hq))
    rw [e (fun s b => z - r s b) r fun _ _ _ => rfl, e (fun s b => z - q s b) q fun _ _ _ => rfl]
    linarith

theorem unknown (ho : ∀ s b, b ∉ G → shut s b = opn s b) {L : W.Being → ℝ} {p d : C.State → ℝ}
    (hp : ∀ s, ∀ b ∈ G, L b - p s ≤ shut s b) (hd : ∀ s, ∀ b ∈ G, opn s b ≤ L b - d s) (hG : WorstFirst C.states C.prob p d) :
    PrefersP C shut opn := by
  classical
  exact for_all (K := ∅) (z := 0) (q := fun _ _ => 0) (r := fun _ _ => 0) (Finset.disjoint_empty_right _) (fun s b hb _ => ho s b hb)
    hp hd hG (by simp) (by simp) fun e _ => ⟨e, by simp, rfl, by simp⟩

theorem unknown_iff (hS : G.Nonempty) (ho : ∀ s b, b ∉ G → shut s b = opn s b) {z : ℝ} {p d : C.State → ℝ}
    (hp : ∀ s, ∀ b ∈ G, shut s b = z - p s) (hd : ∀ s, ∀ b ∈ G, opn s b = z - d s) :
    PrefersP C shut opn ↔ WorstFirst C.states C.prob p d := by
  refine ⟨fun h => (worstFirst_iff fun s _ => (C.prob_pos s).le).2 fun r => ?_, unknown (L := fun _ => z) ho
    (fun s b hb => (hp s b hb).ge) fun s b hb => (hd s b hb).le⟩
  have := (BareAnyTwo.prefersP_iff_caps ho).1 h (z - r)
  rw [group_sum (fun _ => z) p hp, group_sum (fun _ => z) d hd, sub_sub_cancel, ← Finset.sum_mul, ← Finset.sum_mul] at this
  exact le_of_mul_le_mul_left (by linarith) (Finset.sum_pos (fun b _ => C.chance_pos b) hS)

theorem one_pattern (ho : ∀ s b, b ∉ G → shut s b = opn s b) {L : W.Being → ℝ} {p d : ℝ}
    (hp : ∀ s, ∀ b ∈ G, L b - p ≤ shut s b) (hd : ∀ s, ∀ b ∈ G, opn s b ≤ L b - d) (h : p ≤ d) : PrefersP C shut opn :=
  unknown (p := fun _ => p) (d := fun _ => d) ho hp hd fun e he =>
    ⟨e, he, rfl, Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left h (he s hs).1⟩

theorem superior_of_less (hall : PrefersP C shut opn) (ho : ∀ s b, b ∉ S → shut s b = opn s b)
    (h : TotalAsChooser.total C S opn < TotalAsChooser.total C S shut) : SuperiorP C shut opn :=
  ⟨hall, id, chooser_id, TotalAsChooser.eventually_of_total ho h⟩

theorem never_all_open (ho : ∀ s b, b ∉ S → shut s b = opn s b)
    (h : TotalAsChooser.total C S opn < TotalAsChooser.total C S shut) : ¬ PrefersP C opn shut :=
  TotalAsChooser.not_prefersP_of_group ho h

theorem not_all_shut {s0 : C.State} {x0 : W.Being} (h0 : shut s0 x0 < opn s0 x0)
    (h : ∀ s b, opn s b < shut s b → shut s0 x0 < opn s b) : ¬ PrefersP C shut opn :=
  BareRelieved.not_prefersP_of_raised h0 h

theorem splits (ho : ∀ s b, b ∉ S → shut s b = opn s b) (h : TotalAsChooser.total C S opn < TotalAsChooser.total C S shut)
    {s0 : C.State} {x0 : W.Being} (h0 : shut s0 x0 < opn s0 x0) (h1 : ∀ s b, opn s b < shut s b → shut s0 x0 < opn s b) :
    (¬ PrefersP C shut opn ∧ ¬ PrefersP C opn shut) ∧ ¬ SuperiorP C shut opn ∧ ¬ SuperiorP C opn shut :=
  ⟨⟨not_all_shut h0 h1, never_all_open ho h⟩, fun hs => not_all_shut h0 h1 hs.1, fun hs => never_all_open ho h hs.1⟩

variable {lS lO : C.Law} {cap : W.Being → Prop}

theorem known_averaged (hne : C.states.Nonempty) (ho : ∀ s b, b ∉ S → C.welfare lS s b = C.welfare lO s b) {z c : ℝ}
    (hc : ∀ b ∈ S, C.chance b = c) {p d : W.Being → ℝ} (hp : ∀ s, ∀ b ∈ S, C.apgProfile cap (C.welfare lS) s b = z - p b)
    (hd : ∀ s, ∀ b ∈ S, C.apgProfile cap (C.welfare lO) s b = z - d b) :
    C.PrefersAPG cap lS lO ↔ ∀ A ⊆ S, ∃ B ⊆ S, B.card = A.card ∧ ∑ b ∈ A, p b ≤ ∑ b ∈ B, d b :=
  known_iff hne (TotalAsChooser.same_apg ho cap) hc hp hd

theorem for_all_superior [DecidableEq W.Being] (hGK : Disjoint G K) (hcap : ∀ b ∈ K, ¬ cap b)
    (ho : ∀ s b, b ∉ G → b ∉ K → C.welfare lS s b = C.welfare lO s b) {L : W.Being → ℝ} {p d : C.State → ℝ}
    (hp : ∀ s, ∀ b ∈ G, L b - p s ≤ C.apgProfile cap (C.welfare lS) s b)
    (hd : ∀ s, ∀ b ∈ G, C.apgProfile cap (C.welfare lO) s b ≤ L b - d s) (hG : WorstFirst C.states C.prob p d) {z : ℝ}
    {q r : C.State → W.Being → ℝ} (hq : ∀ s, ∀ b ∈ K, z - q s b ≤ C.welfare lS s b) (hr : ∀ s, ∀ b ∈ K, C.welfare lO s b ≤ z - r s b)
    (hK : WorstFirst (C.states ×ˢ K) (fun i => C.prob i.1 * C.chance i.2) (fun i => q i.1 i.2) fun i => r i.1 i.2) :
    C.PrefersAPG cap lS lO ∧ (TotalAsChooser.total C (G ∪ K) (C.welfare lO) < TotalAsChooser.total C (G ∪ K) (C.welfare lS) →
      C.SuperiorAPG cap lS lO) := by
  have hs : ∀ (l : C.Law) (s : C.State), ∀ b ∈ K, C.apgProfile cap (C.welfare l) s b = C.welfare l s b := fun l s b hb => by
    simp only [apgProfile, hcap b hb, ite_false]
  have ho' : ∀ s b, b ∉ G ∪ K → C.welfare lS s b = C.welfare lO s b := fun s b hb =>
    ho s b (fun h => hb (Finset.mem_union_left _ h)) fun h => hb (Finset.mem_union_right _ h)
  have hoA := TotalAsChooser.same_apg ho' cap
  have key : PrefersP C (C.apgProfile cap (C.welfare lS)) (C.apgProfile cap (C.welfare lO)) :=
    for_all hGK (fun s b h1 h2 => hoA s b fun h => (Finset.mem_union.1 h).elim h1 h2) hp hd hG
      (fun s b hb => (hq s b hb).trans (hs lS s b hb).ge) (fun s b hb => (hs lO s b hb).le.trans (hr s b hb)) hK
  exact ⟨key, fun h => superior_of_less key hoA (by rwa [TotalAsChooser.total_apg, TotalAsChooser.total_apg])⟩

theorem splits_averaged (ho : ∀ s b, b ∉ S → C.welfare lS s b = C.welfare lO s b)
    (h : TotalAsChooser.total C S (C.welfare lO) < TotalAsChooser.total C S (C.welfare lS)) {s0 : C.State} {x0 : W.Being}
    (h0 : C.apgProfile cap (C.welfare lS) s0 x0 < C.apgProfile cap (C.welfare lO) s0 x0)
    (h1 : ∀ s b, C.apgProfile cap (C.welfare lO) s b < C.apgProfile cap (C.welfare lS) s b →
      C.apgProfile cap (C.welfare lS) s0 x0 < C.apgProfile cap (C.welfare lO) s b) :
    ¬ C.SuperiorAPG cap lS lO ∧ ¬ C.SuperiorAPG cap lO lS :=
  (splits (TotalAsChooser.same_apg ho cap) (by rwa [TotalAsChooser.total_apg, TotalAsChooser.total_apg]) h0 h1).2

theorem ten_and_two (r : ℝ) : 2 * max (10 - r) 0 + 10 * max (1 - r) 0 ≤ 2 * max (5 - r) 0 + 10 * max ((10 : ℝ) - r) 0 := by
  rcases le_total r 1 with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  · rw [max_eq_right (a := 1 - r) (by linarith)]
    have h2 := le_max_right (5 - r) 0
    have h3 := le_max_right ((10 : ℝ) - r) 0
    linarith

end Lex.DoorShutOnFew
