import Lex.BareLifeBans
import Lex.BarePaternal
import Lex.NYDConstMenu

namespace Lex.BareLifeFacts

open Finset Filter Contract BareAnyTwo
open BareLifeBans (massOf massOf_nonneg)

variable {W : World} {C : Contract W}

theorem band_loss {lo hi u v c k : ℝ} (h : lo < hi) (h0 : u ≤ v) (h1 : lo ≤ u) (h2 : v ≤ u + c) (h3 : hi ≤ u + c) :
    (hi - lo) * (min v k - min u k) ≤ c * (min hi k - min lo k) := by
  have hc : 0 ≤ c := by linarith
  have e : (hi - lo) * (min v k - min u k) ≤ (hi - lo) * (min (u + c) k - min u k) :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_min_right k h2]) (by linarith)
  refine e.trans ?_
  rcases le_total k u with a | a
  · rw [min_eq_right a, min_eq_right (a.trans (by linarith)), sub_self, mul_zero]
    exact mul_nonneg hc (sub_nonneg.2 (min_le_min_right k h.le))
  rw [min_eq_left a, min_eq_left (h1.trans a)]
  rcases le_total (u + c) k with b | b
  · rw [min_eq_left b, min_eq_left (h3.trans b)]; exact le_of_eq (by ring)
  rw [min_eq_right b]
  rcases le_total hi k with d | d
  · rw [min_eq_left d, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [min_eq_right d]
    nlinarith [mul_nonneg (sub_nonneg.2 d) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 (h1.trans a))]

theorem band_gain {lo hi u v g k : ℝ} (h : lo < hi) (hg : 0 ≤ g) (h1 : v ≤ lo) (h2 : v + g ≤ u) (h3 : v + g ≤ hi) :
    g * (min hi k - min lo k) ≤ (hi - lo) * (min u k - min v k) := by
  have e : (hi - lo) * (min (v + g) k - min v k) ≤ (hi - lo) * (min u k - min v k) :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_min_right k h2]) (by linarith)
  refine le_trans ?_ e
  rcases le_total k lo with a | a
  · rw [min_eq_right a, min_eq_right (a.trans h.le), sub_self, mul_zero]
    exact mul_nonneg (by linarith) (sub_nonneg.2 (min_le_min_right k (by linarith)))
  rw [min_eq_left a, min_eq_left (h1.trans a)]
  rcases le_total (v + g) k with b | b
  · rw [min_eq_left b, mul_comm]
    have : min hi k ≤ hi := min_le_left _ _
    calc (min hi k - lo) * g ≤ (hi - lo) * g := mul_le_mul_of_nonneg_right (by linarith) hg
      _ = _ := by ring
  rw [min_eq_right b, min_eq_right (b.trans h3)]
  nlinarith [mul_nonneg (sub_nonneg.2 (b.trans h3)) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 h3)]

open Classical in

noncomputable def paid (C : Contract W) (G : Finset W.Being) (u v c : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (if u s b < v s b then c s b else 0)

open Classical in

noncomputable def sparedSum (C : Contract W) (G : Finset W.Being) (P : C.State → W.Being → Prop)
    (g : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (if P s b then g s b else 0)

section General

variable {u v g c : C.State → W.Being → ℝ} {G : Finset W.Being} {P : C.State → W.Being → Prop} {lo hi : ℝ}

theorem facts_prefers (h : lo < hi) (hg : ∀ s b, P s b → 0 ≤ g s b)
    (hP : ∀ s b, P s b → v s b ≤ lo ∧ v s b + g s b ≤ u s b ∧ v s b + g s b ≤ hi)
    (hL : ∀ s b, u s b < v s b → b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + c s b ∧ hi ≤ u s b + c s b)
    (total : paid C G u v c ≤ sparedSum C G P g) : PrefersP C u v := by
  classical
  have hv : PrefersP C (fun s b => if b ∈ G then v s b else u s b) v := by
    refine Eventually.of_forall fun T φ hφ => ?_
    unfold Contract.valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.weight_pos s b).le
    show v s b ≤ if b ∈ G then v s b else u s b
    split_ifs with hb
    · exact le_rfl
    · exact not_lt.1 fun hlt => hb (hL s b hlt).1
  have hu : PrefersP C u (fun s b => if b ∈ G then v s b else u s b) := by
    refine (prefersP_iff_caps (S := G) fun s b hb => by simp [hb]).2 fun k => ?_
    set κ := min hi k - min lo k with hκ
    have hκ0 : 0 ≤ κ := sub_nonneg.2 (min_le_min_right k h.le)
    have one : ∀ s b, (hi - lo) * (min (v s b) k - min (u s b) k) ≤
        ((if u s b < v s b then c s b else 0) - if P s b then g s b else 0) * κ := fun s b => by
      by_cases hp : P s b
      · obtain ⟨h1, h2, h3⟩ := hP s b hp
        have hn : ¬ u s b < v s b := not_lt.2 (by linarith [hg s b hp])
        rw [ite_eq_right hn, ite_eq_left hp]
        have := band_gain (k := k) h (hg s b hp) h1 h2 h3
        nlinarith
      · rw [ite_eq_right hp]
        by_cases hl : u s b < v s b
        · obtain ⟨-, h1, h2, h3⟩ := hL s b hl
          rw [ite_eq_left hl, sub_zero]
          exact band_loss h hl.le h1 h2 h3
        · rw [ite_eq_right hl, sub_zero, zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [min_le_min_right k (not_lt.1 hl)])
    have all : (hi - lo) * (∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (v s b) k -
        ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (u s b) k) ≤
        (paid C G u v c - sparedSum C G P g) * κ := by
      unfold paid sparedSum
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      have := mul_le_mul_of_nonneg_left (one s b) (C.weight_pos s b).le
      calc _ = C.prob s * C.chance b * ((hi - lo) * (min (v s b) k - min (u s b) k)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have neg : (paid C G u v c - sparedSum C G P g) * κ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hκ0
    have fin : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (v s b) k ≤
        ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (u s b) k := by
      by_contra hcon
      have := mul_pos (sub_pos.2 h) (sub_pos.2 (not_le.1 hcon))
      linarith
    rw [Finset.sum_product, Finset.sum_product]
    refine le_trans (le_of_eq ?_) fin
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by simp only [ite_eq_left hb]
  exact (hu.and hv).mono fun T hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

theorem total_gain (hg : ∀ s b, P s b → 0 ≤ g s b) (hP : ∀ s b, P s b → v s b + g s b ≤ u s b)
    (hL : ∀ s b, u s b < v s b → b ∈ G ∧ v s b ≤ u s b + c s b) :
    ∀ᶠ T in atTop, sparedSum C G P g - paid C G u v c ≤ valueP C T id u - valueP C T id v := by
  classical
  filter_upwards [(Filter.eventually_all_finset G).2 fun b _ => eventually_ge_atTop (W.gen b)] with T hT
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 (hT b hb)
  unfold paid sparedSum Contract.valueP
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun b _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ hb => ?_)
  · have hw := (C.weight_pos s b).le
    rw [← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hw
    simp only [id_eq]
    by_cases hp : P s b
    · have h2 := hP s b hp
      rw [ite_eq_left hp, ite_eq_right (not_lt.2 (by linarith [hg s b hp]))]; linarith
    · rw [ite_eq_right hp]
      by_cases hl : u s b < v s b
      · rw [ite_eq_left hl]; linarith [(hL s b hl).2]
      · rw [ite_eq_right hl]; linarith [not_lt.1 hl]
  · rw [← mul_sub]
    exact mul_nonneg (C.weight_pos s b).le (sub_nonneg.2 (not_lt.1 fun hlt => hb (hL s b hlt).1))

theorem facts_superior (h : lo < hi) (hg : ∀ s b, P s b → 0 ≤ g s b)
    (hP : ∀ s b, P s b → v s b ≤ lo ∧ v s b + g s b ≤ u s b ∧ v s b + g s b ≤ hi)
    (hL : ∀ s b, u s b < v s b → b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + c s b ∧ hi ≤ u s b + c s b)
    (total : paid C G u v c < sparedSum C G P g) : SuperiorP C u v := by
  refine ⟨facts_prefers h hg hP hL total.le, id, chooser_id, ?_⟩
  refine (total_gain hg (fun s b h => (hP s b h).2.1) fun s b h => ⟨(hL s b h).1, (hL s b h).2.2.1⟩).mono fun T hT => ?_
  linarith

theorem facts_superior_lowest (h : lo < hi) (hg : ∀ s b, P s b → 0 ≤ g s b)
    (hP : ∀ s b, P s b → v s b ≤ lo ∧ v s b + g s b ≤ u s b ∧ v s b + g s b ≤ hi)
    (hL : ∀ s b, u s b < v s b → b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + c s b ∧ hi ≤ u s b + c s b)
    (total : paid C G u v c ≤ sparedSum C G P g)
    (hlow : ∃ s, ∃ b ∈ G, ∃ k, v s b < k ∧ ∀ s', ∀ b' ∈ G, k ≤ u s' b') : SuperiorP C u v := by
  obtain ⟨s₀, b₀, hb₀, k, h1, h2⟩ := hlow
  refine ⟨facts_prefers h hg hP hL total, _, chooser_min k, ?_⟩
  filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
  have le : ∀ s b, min (v s b) k ≤ min (u s b) k := fun s b => by
    by_cases hb : b ∈ G
    · rw [min_eq_right (h2 s b hb)]; exact min_le_right _ _
    · exact min_le_min_right k (not_lt.1 fun hlt => hb (hL s b hlt).1)
  unfold Contract.valueP
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le s b) (C.weight_pos s b).le)
    ⟨s₀, C.mem_states s₀, Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (le s₀ b) (C.weight_pos s₀ b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)⟩⟩
  show min (v s₀ b₀) k < min (u s₀ b₀) k
  rw [min_eq_right (h2 s₀ b₀ hb₀)]
  exact (min_le_left _ _).trans_lt h1

theorem level_needed (ho : ∀ s b, b ∉ G → u s b = v s b)
    (hlow : ∃ s, ∃ b ∈ G, ∃ k, u s b < k ∧ ∀ s', ∀ b' ∈ G, k ≤ v s' b') : ¬ PrefersP C u v := fun hp => by
  obtain ⟨s, b, hb, k, h1, h2⟩ := hlow
  have := (prefersP_iff_caps ho).1 hp k
  refine absurd this (not_le.2 (Finset.sum_lt_sum (fun i hi => ?_) ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, ?_⟩))
  · rw [min_eq_right (h2 i.1 i.2 (Finset.mem_product.1 hi).2)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (C.weight_pos i.1 i.2).le
  · rw [min_eq_right (h2 s b hb)]
    exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt h1) (C.weight_pos s b)

theorem lowest_objects {k : ℝ} (gainers : ∀ s b, v s b < u s b → k ≤ v s b) (loser : ∃ s b, u s b < v s b ∧ u s b < k) :
    ¬ PrefersP C u v := fun hp => by
  obtain ⟨s₀, b₀, h1, h2⟩ := loser
  obtain ⟨T, hT, hb⟩ := (hp.and (eventually_ge_atTop (W.gen b₀))).exists
  have le : ∀ s b, min (u s b) k ≤ min (v s b) k := fun s b => by
    rcases lt_or_ge (v s b) (u s b) with h | h
    · rw [min_eq_right (gainers s b h)]; exact min_le_right _ _
    · exact min_le_min_right k h
  refine absurd (hT _ (chooser_min k)) (not_le.2 ?_)
  unfold Contract.valueP
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le s b) (C.weight_pos s b).le)
    ⟨s₀, C.mem_states s₀, Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (le s₀ b) (C.weight_pos s₀ b).le)
      ⟨b₀, W.mem_upto.2 hb, mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)⟩⟩
  show min (u s₀ b₀) k < min (v s₀ b₀) k
  rw [min_eq_left h2.le]
  exact lt_min h1 h2

theorem facts_superior_someone (h : lo < hi) (hg : ∀ s b, P s b → 0 ≤ g s b)
    (hP : ∀ s b, P s b → v s b ≤ lo ∧ v s b + g s b ≤ u s b ∧ v s b + g s b ≤ hi)
    (hL : ∀ s b, u s b < v s b → b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + c s b ∧ hi ≤ u s b + c s b)
    (total : paid C G u v c ≤ sparedSum C G P g) (someone : ∃ s b, ¬ P s b ∧ v s b < u s b) : SuperiorP C u v := by
  classical
  obtain ⟨s₀, b₀, h1, h2⟩ := someone
  refine ⟨facts_prefers h hg hP hL total, id, chooser_id, ?_⟩
  have e1 : paid C (insert b₀ G) u v c = paid C G u v c := by
    unfold paid
    refine Finset.sum_congr rfl fun s _ => (Finset.sum_subset (Finset.subset_insert _ _) fun b _ hb => ?_).symm
    rw [ite_eq_right fun hlt => hb (hL s b hlt).1, mul_zero]
  obtain ⟨P', hP'⟩ : ∃ P' : C.State → W.Being → Prop, ∀ s b, P' s b ↔ P s b ∨ s = s₀ ∧ b = b₀ := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨g', h3, h4⟩ : ∃ g' : C.State → W.Being → ℝ, (∀ s b, P s b → g' s b = g s b) ∧ ∀ s b, ¬ P s b → g' s b = u s₀ b₀ - v s₀ b₀ :=
    ⟨fun s b => if P s b then g s b else u s₀ b₀ - v s₀ b₀, fun s b k => ite_eq_left k, fun s b k => ite_eq_right k⟩
  have e2 : sparedSum C G P g < sparedSum C (insert b₀ G) P' g' := by
    unfold sparedSum
    have nn : ∀ s b, 0 ≤ C.prob s * C.chance b * (if P s b then g s b else 0) := fun s b =>
      mul_nonneg (C.weight_pos s b).le (by split_ifs with k <;> [exact hg s b k; exact le_rfl])
    have le : ∀ s b, C.prob s * C.chance b * (if P s b then g s b else 0) ≤ C.prob s * C.chance b *
        (if P' s b then g' s b else 0) := fun s b => by
      refine mul_le_mul_of_nonneg_left ?_ (C.weight_pos s b).le
      by_cases hp : P s b
      · rw [ite_eq_left hp, ite_eq_left ((hP' s b).2 (Or.inl hp)), h3 s b hp]
      · rw [ite_eq_right hp]
        by_cases hq : P' s b
        · rw [ite_eq_left hq, h4 s b hp]; linarith
        · rw [ite_eq_right hq]
    refine Finset.sum_lt_sum (fun s _ => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun b _ _ => nn s b).trans
      (Finset.sum_le_sum fun b _ => le s b)) ⟨s₀, C.mem_states s₀, ?_⟩
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert b₀ G) fun b _ _ => nn s₀ b)
      (Finset.sum_lt_sum (fun b _ => le s₀ b) ⟨b₀, Finset.mem_insert_self _ _, ?_⟩)
    rw [ite_eq_right h1, ite_eq_left ((hP' s₀ b₀).2 (Or.inr ⟨rfl, rfl⟩)), h4 _ _ h1, mul_zero]
    exact mul_pos (C.weight_pos s₀ b₀) (by linarith)
  refine (total_gain (G := insert b₀ G) (P := P') (g := g') (c := c) (u := u) (v := v) (fun s b hp => ?_) (fun s b hp => ?_)
    fun s b hl => ⟨Finset.mem_insert_of_mem (hL s b hl).1, (hL s b hl).2.2.1⟩).mono fun T hT => by linarith
  · by_cases k : P s b
    · rw [h3 s b k]; exact hg s b k
    · rw [h4 s b k]; linarith
  · by_cases k : P s b
    · rw [h3 s b k]; exact (hP s b k).2.1
    · obtain ⟨rfl, rfl⟩ := ((hP' s b).1 hp).resolve_left k
      rw [h4 _ _ k]; linarith

theorem not_preferred_of_total (hg : ∀ s b, P s b → 0 ≤ g s b) (hP : ∀ s b, P s b → v s b + g s b ≤ u s b)
    (hL : ∀ s b, u s b < v s b → b ∈ G ∧ v s b ≤ u s b + c s b) (total : paid C G u v c < sparedSum C G P g) : ¬ PrefersP C v u :=
  fun hp => by
  obtain ⟨T, h1, h2⟩ := ((total_gain hg hP hL).and hp).exists
  linarith [h2 id chooser_id]

end General

section Groups

variable {G : Finset W.Being} {spared pays : C.State → W.Being → Prop} {lo d e : ℝ}

open Classical in
theorem sum_const (G : Finset W.Being) (P : C.State → W.Being → Prop) (x : ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (if P s b then x else 0) = massOf C G P * x := by
  unfold BareLifeBans.massOf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring

theorem paid_le {u v : C.State → W.Being → ℝ} (he : 0 ≤ e) (hL : ∀ s b, u s b < v s b → pays s b) :
    paid C G u v (fun _ _ => e) ≤ massOf C G pays * e := by
  classical
  rw [← sum_const G pays e]
  unfold paid
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.weight_pos s b).le
  by_cases h : u s b < v s b
  · rw [ite_eq_left h, ite_eq_left (hL s b h)]
  · rw [ite_eq_right h]; split_ifs <;> [exact he; exact le_rfl]

theorem many_spared {u v : C.State → W.Being → ℝ} (hd : 0 < d) (he : 0 ≤ e)
    (hS : ∀ s b, spared s b → v s b ≤ lo ∧ v s b + d ≤ u s b)
    (hE : ∀ s b, u s b < v s b → pays s b ∧ b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + e ∧ lo + d ≤ u s b + e)
    (total : massOf C G pays * e < massOf C G spared * d) : SuperiorP C u v := by
  refine facts_superior (G := G) (P := spared) (g := fun _ _ => d) (c := fun _ _ => e) (lo := lo) (hi := lo + d)
    (by linarith) (fun _ _ _ => hd.le)
    (fun s b h => ⟨(hS s b h).1, (hS s b h).2, by linarith [(hS s b h).1]⟩) (fun s b h => (hE s b h).2)
    ((paid_le he fun s b h => (hE s b h).1).trans_lt ?_)
  show _ < sparedSum C G spared fun _ _ => d
  unfold sparedSum
  rwa [sum_const]

theorem many_spared_laws {l l' : C.Law} (hd : 0 < d) (he : 0 ≤ e)
    (hS : ∀ s b, spared s b → C.welfare l s b ≤ lo ∧ C.welfare l s b + d ≤ C.welfare l' s b)
    (hE : ∀ s b, C.welfare l' s b < C.welfare l s b →
      pays s b ∧ b ∈ G ∧ lo ≤ C.welfare l' s b ∧ C.welfare l s b ≤ C.welfare l' s b + e ∧ lo + d ≤ C.welfare l' s b + e)
    (total : massOf C G pays * e < massOf C G spared * d) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  have h : C.Superior l' l := many_spared hd he hS hE total
  ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem many_spared_averaged {cap : W.Being → Prop} {l l' : C.Law} (hd : 0 < d) (he : 0 ≤ e)
    (hS : ∀ s b, spared s b → C.apgProfile cap (C.welfare l) s b ≤ lo ∧
      C.apgProfile cap (C.welfare l) s b + d ≤ C.apgProfile cap (C.welfare l') s b)
    (hE : ∀ s b, C.apgProfile cap (C.welfare l') s b < C.apgProfile cap (C.welfare l) s b →
      pays s b ∧ b ∈ G ∧ lo ≤ C.apgProfile cap (C.welfare l') s b ∧
      C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b + e ∧
      lo + d ≤ C.apgProfile cap (C.welfare l') s b + e)
    (total : massOf C G pays * e < massOf C G spared * d) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) :=
  have h : C.SuperiorAPG cap l' l := many_spared hd he hS hE total
  ⟨h, fun hf hj => hj.2 l' hf h⟩

theorem ban_facts {lB lP : C.Law} {victim left : C.State → W.Being → Prop} {h D k b : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hV : ∀ s x, victim s x → x ∈ G ∧ C.welfare lP s x ≤ lo ∧ C.welfare lP s x + h ≤ C.welfare lB s x)
    (hE : ∀ s x, C.welfare lB s x < C.welfare lP s x →
      left s x ∧ x ∈ G ∧ lo ≤ C.welfare lB s x ∧ C.welfare lP s x ≤ C.welfare lB s x + D ∧ lo + h ≤ C.welfare lB s x + D)
    (some : ∃ s x, victim s x) (hk : (1 + b) * massOf C G left ≤ k * massOf C G victim) (stake : k * D < (1 + b) * h) :
    C.Superior lB lP ∧ (lB ∈ C.feasible → ¬ C.Justified lP) := by
  classical
  have hm : 0 < massOf C G victim := by
    obtain ⟨s, x, hx⟩ := some
    unfold BareLifeBans.massOf
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun x _ => ?_) ⟨s, C.mem_states s,
      Finset.sum_pos' (fun x _ => ?_) ⟨x, (hV s x hx).1, ?_⟩⟩
    · exact mul_nonneg (C.weight_pos s x).le (by split_ifs <;> norm_num)
    · exact mul_nonneg (C.weight_pos s x).le (by split_ifs <;> norm_num)
    · rw [ite_eq_left hx, mul_one]; exact C.weight_pos s x
  refine many_spared_laws hh hD (fun s x h => (hV s x h).2) hE ?_
  have e1 := mul_le_mul_of_nonneg_right hk hD
  have e2 := mul_lt_mul_of_pos_right stake hm
  have h1 : 0 < 1 + b := by linarith
  refine lt_of_mul_lt_mul_left (a := 1 + b) ?_ h1.le
  calc (1 + b) * (massOf C G left * D) = (1 + b) * massOf C G left * D := by ring
    _ ≤ k * massOf C G victim * D := e1
    _ = k * D * massOf C G victim := by ring
    _ < (1 + b) * h * massOf C G victim := e2
    _ = _ := by ring

open SanctionCost Classical in

theorem sanction_facts {lT lR : C.Law} {off : C.State → W.Being → Prop} {m : ℝ} {D S S' : W.Being → Finset C.State}
    {z a r : W.Being → ℝ} (hoff : ∀ s b, off s b ↔ s ∈ D b) (hS : ∀ b, S b ⊆ D b) (hS' : ∀ b, S' b ⊆ D b)
    (hv : ∀ b, ∀ s ∈ D b, C.welfare lT s b = if s ∈ S b then z b - a b else z b)
    (hu : ∀ b, ∀ s ∈ D b, C.welfare lR s b = if s ∈ S' b then z b - r b else z b) (hr : ∀ b, 0 ≤ r b) (hra : ∀ b, r b ≤ a b)
    (he : ∀ b, (∑ s ∈ S' b, C.prob s) * r b ≤ (∑ s ∈ S b, C.prob s) * a b)
    (pay : ∀ s b, ¬ off s b → C.welfare lR s b < C.welfare lT s b → m ≤ C.welfare lR s b)
    (repaid : ∀ᶠ T in atTop, costT C (C.welfare lR) (C.welfare lT) off T ≤ sparedT C (C.welfare lR) (C.welfare lT) off m T)
    (someone : ∃ s b, ¬ off s b ∧ C.welfare lT s b < C.welfare lR s b) :
    C.Superior lR lT ∧ (lR ∈ C.feasible → ¬ C.Justified lT) :=
  have R : Repaid C (C.welfare lR) (C.welfare lT) off m :=
    ⟨Eventually.of_forall fun T _ hφ => offenders_weak hoff hS hS' hv hu hr hra he T hφ, pay, repaid, someone⟩
  ⟨R.superior_expost, fun hf => not_justified_of_superior hf R.superior_expost⟩

open SanctionCost in

theorem sanction_facts_averaged {cap : W.Being → Prop} {lT lR : C.Law} {m : ℝ}
    (pay : ∀ s b, C.apgProfile cap (C.welfare lR) s b < C.apgProfile cap (C.welfare lT) s b →
      m ≤ C.apgProfile cap (C.welfare lR) s b)
    (repaid : ∀ᶠ T in atTop, costT C (C.apgProfile cap (C.welfare lR)) (C.apgProfile cap (C.welfare lT)) (fun _ _ => False) T ≤
      sparedT C (C.apgProfile cap (C.welfare lR)) (C.apgProfile cap (C.welfare lT)) (fun _ _ => False) m T)
    (someone : ∃ s b, C.apgProfile cap (C.welfare lT) s b < C.apgProfile cap (C.welfare lR) s b) :
    C.SuperiorAPG cap lR lT ∧ (lR ∈ C.feasible → ¬ C.JustifiedAPG cap lT) :=
  have R : Repaid C (C.apgProfile cap (C.welfare lR)) (C.apgProfile cap (C.welfare lT)) (fun _ _ => False) m :=
    ⟨Eventually.of_forall fun T _ _ => by simp [offValue], fun s b _ => pay s b, repaid, someone.imp fun s ⟨b, h⟩ => ⟨b, not_false, h⟩⟩
  ⟨R.superior_averaged, fun hf hj => hj.2 lR hf R.superior_averaged⟩

theorem robust_facts {ι : Type*} {W : ι → World} (C : ∀ i, Contract (W i)) (lA lD : ∀ i, (C i).Law) (G : ∀ i, Finset (W i).Being)
    (P : ∀ i, (C i).State → (W i).Being → Prop) (g c : ∀ i, (C i).State → (W i).Being → ℝ) (lo hi : ι → ℝ) {S : Set ι}
    (h : ∀ i ∈ S, lo i < hi i) (hg : ∀ i ∈ S, ∀ s b, P i s b → 0 ≤ g i s b)
    (hP : ∀ i ∈ S, ∀ s b, P i s b → (C i).welfare (lD i) s b ≤ lo i ∧ (C i).welfare (lD i) s b + g i s b ≤ (C i).welfare (lA i) s b ∧
      (C i).welfare (lD i) s b + g i s b ≤ hi i)
    (hL : ∀ i ∈ S, ∀ s b, (C i).welfare (lA i) s b < (C i).welfare (lD i) s b → b ∈ G i ∧ lo i ≤ (C i).welfare (lA i) s b ∧
      (C i).welfare (lD i) s b ≤ (C i).welfare (lA i) s b + c i s b ∧ hi i ≤ (C i).welfare (lA i) s b + c i s b)
    (total : ∀ i ∈ S, paid (C i) (G i) ((C i).welfare (lA i)) ((C i).welfare (lD i)) (c i) ≤ sparedSum (C i) (G i) (P i) (g i))
    (one : ∃ i ∈ S, paid (C i) (G i) ((C i).welfare (lA i)) ((C i).welfare (lD i)) (c i) < sparedSum (C i) (G i) (P i) (g i)) :
    (∀ i ∈ S, ¬ (C i).Superior (lD i) (lA i)) ∧ ∃ i ∈ S, (C i).Superior (lA i) (lD i) := by
  refine ⟨fun i hi hs => ?_, ?_⟩
  · have hp : (C i).Prefers (lA i) (lD i) := facts_prefers (h i hi) (hg i hi) (hP i hi) (hL i hi) (total i hi)
    obtain ⟨-, φ, hφ, h2⟩ := hs
    obtain ⟨T, h3, h4⟩ := (hp.and h2).exists
    exact absurd (h3 φ hφ) (not_le.2 h4)
  · obtain ⟨i, hi, ht⟩ := one
    exact ⟨i, hi, facts_superior (h i hi) (hg i hi) (hP i hi) (hL i hi) ht⟩

end Groups

section One

open Classical in

noncomputable def often (C : Contract W) (S : C.State → Prop) : ℝ := ∑ s ∈ C.states, if S s then C.prob s else 0

theorem often_pos {S : C.State → Prop} (h : ∃ s, S s) : 0 < often C S := by
  classical
  obtain ⟨s, hs⟩ := h
  unfold often
  exact Finset.sum_pos' (fun s _ => by split_ifs <;> [exact (C.prob_pos s).le; exact le_rfl])
    ⟨s, C.mem_states s, by rw [ite_eq_left hs]; exact C.prob_pos s⟩

theorem often_none {S : C.State → Prop} (h : ∀ s, ¬ S s) : often C S = 0 := by
  classical
  unfold often
  exact Finset.sum_eq_zero fun s _ => ite_eq_right (h s)

variable {t : W.Being} {G : Finset W.Being} {S E : C.State → Prop} {lo d e : ℝ} {c : C.State → W.Being → ℝ}

theorem one_sums {u v : C.State → W.Being → ℝ} (ht : t ∈ G) (hc0 : ∀ s b, 0 ≤ c s b)
    (hE : ∀ s b, u s b < v s b → E s) (hc : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e) (hd : 0 ≤ d) :
    paid C G u v c ≤ often C E * e ∧
      often C S * (C.chance t * d) ≤ sparedSum C G (fun s b => S s ∧ b = t) (fun _ _ => d) := by
  classical
  constructor
  · unfold paid often
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : E s
    · rw [ite_eq_left h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc s h) (C.prob_pos s).le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (C.weight_pos s b).le
      split_ifs <;> [exact le_rfl; exact hc0 s b]
    · rw [ite_eq_right h, zero_mul]
      exact (Finset.sum_eq_zero fun b _ => by rw [ite_eq_right fun hl => h (hE s b hl), mul_zero]).le
  · unfold sparedSum often
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun b _ => mul_nonneg (C.weight_pos s b).le ?_) ht)
    · by_cases h : S s
      · rw [ite_eq_left h, ite_eq_left ⟨h, rfl⟩]; ring
      · rw [ite_eq_right h, ite_eq_right fun k => h k.1]; ring
    · split_ifs <;> [exact hd; exact le_rfl]

theorem one_spared {u v : C.State → W.Being → ℝ} (ht : t ∈ G) (hd : 0 < d) (hS : ∀ s, S s → v s t ≤ lo ∧ v s t + d ≤ u s t)
    (hE : ∀ s b, u s b < v s b → E s ∧ b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + c s b ∧ lo + d ≤ u s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (hc : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e ≤ often C S * (C.chance t * d)) : PrefersP C u v := by
  have h := one_sums (S := S) (u := u) (v := v) ht hc0 (fun s b h => (hE s b h).1) hc hd.le
  exact facts_prefers (G := G) (P := fun s b => S s ∧ b = t) (g := fun _ _ => d) (c := c) (lo := lo) (hi := lo + d)
    (by linarith) (fun _ _ _ => hd.le)
    (fun s b h => by rw [h.2]; exact ⟨(hS s h.1).1, (hS s h.1).2, by linarith [(hS s h.1).1]⟩)
    (fun s b h => (hE s b h).2) (h.1.trans (total.trans h.2))

theorem one_spared_superior {u v : C.State → W.Being → ℝ} (ht : t ∈ G) (hd : 0 < d) (hS : ∀ s, S s → v s t ≤ lo ∧ v s t + d ≤ u s t)
    (hE : ∀ s b, u s b < v s b → E s ∧ b ∈ G ∧ lo ≤ u s b ∧ v s b ≤ u s b + c s b ∧ lo + d ≤ u s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (hc : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e < often C S * (C.chance t * d)) : SuperiorP C u v := by
  have h := one_sums (S := S) (u := u) (v := v) ht hc0 (fun s b h => (hE s b h).1) hc hd.le
  exact facts_superior (G := G) (P := fun s b => S s ∧ b = t) (g := fun _ _ => d) (c := c) (lo := lo) (hi := lo + d)
    (by linarith) (fun _ _ _ => hd.le)
    (fun s b h => by rw [h.2]; exact ⟨(hS s h.1).1, (hS s h.1).2, by linarith [(hS s h.1).1]⟩)
    (fun s b h => (hE s b h).2) (h.1.trans_lt (total.trans_le h.2))

theorem check_facts {lU lC : C.Law} (ht : t ∈ G) (hd : 0 < d)
    (stopped : ∀ s, S s → C.welfare lU s t ≤ lo ∧ C.welfare lU s t + d ≤ C.welfare lC s t)
    (charged : ∀ s b, C.welfare lC s b < C.welfare lU s b → E s ∧ b ∈ G ∧ lo ≤ C.welfare lC s b ∧
      C.welfare lU s b ≤ C.welfare lC s b + c s b ∧ lo + d ≤ C.welfare lC s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (cost : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e < often C S * (C.chance t * d)) :
    C.Superior lC lU ∧ (lC ∈ C.feasible → ¬ C.Justified lU) :=
  have h : C.Superior lC lU := one_spared_superior ht hd stopped charged hc0 cost total
  ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem substrate_facts {lP lB : C.Law} (ht : t ∈ G) (hd : 0 < d)
    (damaged : ∀ s, S s → C.welfare lP s t ≤ lo ∧ C.welfare lP s t + d ≤ C.welfare lB s t)
    (owner : ∀ s b, C.welfare lB s b < C.welfare lP s b → E s ∧ b ∈ G ∧ lo ≤ C.welfare lB s b ∧
      C.welfare lP s b ≤ C.welfare lB s b + c s b ∧ lo + d ≤ C.welfare lB s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (cost : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e < often C S * (C.chance t * d)) :
    C.Superior lB lP ∧ (lB ∈ C.feasible → ¬ C.Justified lP) := check_facts ht hd damaged owner hc0 cost total

theorem exit_facts {lE lN : C.Law} {stay exit dmg : C.State → ℝ} (ht : t ∈ G) (hd : 0 < d) (hEb : ∀ s, C.welfare lE s t = stay s)
    (hNb : ∀ s, C.welfare lN s t = max (stay s) (exit s - dmg s)) (leaves : ∀ s, S s → stay s ≤ lo ∧ stay s + d ≤ exit s - dmg s)
    (short : ∀ s b, b ≠ t → C.welfare lN s b < C.welfare lE s b → E s ∧ b ∈ G ∧ lo ≤ C.welfare lN s b ∧
      C.welfare lE s b ≤ C.welfare lN s b + c s b ∧ lo + d ≤ C.welfare lN s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (cost : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e < often C S * (C.chance t * d)) :
    C.Superior lN lE ∧ (lN ∈ C.feasible → ¬ C.Justified lE) := by
  refine check_facts ht hd (fun s hs => ⟨by rw [hEb]; exact (leaves s hs).1, ?_⟩) (fun s b hlt => ?_) hc0 cost total
  · rw [hEb, hNb]; exact (leaves s hs).2.trans (le_max_right _ _)
  · refine short s b (fun hb => ?_) hlt
    subst hb
    rw [hEb, hNb] at hlt
    exact absurd hlt (not_lt.2 (le_max_left _ _))

theorem own_choice_facts {Opt : Type*} {lC lL : C.Law} {menuC menuL : Set Opt} {pickC pickL : C.State → Opt} {val : C.State → Opt → ℝ}
    (ht : t ∈ G) (hd : 0 < d) (_sub : menuC ⊆ menuL) (_mem : ∀ s, pickC s ∈ menuC ∧ pickL s ∈ menuL)
    (ownC : ∀ s, C.welfare lC s t = val s (pickC s)) (ownL : ∀ s, C.welfare lL s t = val s (pickL s))
    (better : ∀ s, S s → val s (pickC s) ≤ lo ∧ val s (pickC s) + d ≤ val s (pickL s))
    (errs : ∀ s b, C.welfare lL s b < C.welfare lC s b → E s ∧ b ∈ G ∧ lo ≤ C.welfare lL s b ∧
      C.welfare lC s b ≤ C.welfare lL s b + c s b ∧ lo + d ≤ C.welfare lL s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (cost : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e < often C S * (C.chance t * d)) :
    C.Superior lL lC ∧ (lL ∈ C.feasible → ¬ C.Justified lC) :=
  check_facts ht hd (fun s hs => by rw [ownC, ownL]; exact better s hs) errs hc0 cost total

theorem forfeiture_facts {lF lK : C.Law} (ht : t ∈ G) (hd : 0 < d)
    (innocent : ∀ s, S s → C.welfare lF s t ≤ lo ∧ C.welfare lF s t + d ≤ C.welfare lK s t)
    (less : ∀ s b, C.welfare lK s b < C.welfare lF s b → E s ∧ b ∈ G ∧ lo ≤ C.welfare lK s b ∧
      C.welfare lF s b ≤ C.welfare lK s b + c s b ∧ lo + d ≤ C.welfare lK s b + c s b)
    (hc0 : ∀ s b, 0 ≤ c s b) (cost : ∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e)
    (total : often C E * e < often C S * (C.chance t * d)) :
    C.Superior lK lF ∧ (lK ∈ C.feasible → ¬ C.Justified lF) := check_facts ht hd innocent less hc0 cost total

theorem right_facts {r : W.Right} {l : C.Law} (hj : C.Justified l)
    (grant : ¬ C.holds l t r → ∃ l' ∈ C.feasible, ∃ (S E : C.State → Prop) (G : Finset W.Being) (c : C.State → W.Being → ℝ) (lo d e : ℝ),
      t ∈ G ∧ 0 < d ∧ (∀ s, S s → C.welfare l s t ≤ lo ∧ C.welfare l s t + d ≤ C.welfare l' s t) ∧
      (∀ s b, C.welfare l' s b < C.welfare l s b → E s ∧ b ∈ G ∧ lo ≤ C.welfare l' s b ∧
        C.welfare l s b ≤ C.welfare l' s b + c s b ∧ lo + d ≤ C.welfare l' s b + c s b) ∧
      (∀ s b, 0 ≤ c s b) ∧ (∀ s, E s → ∑ b ∈ G, C.chance b * c s b ≤ e) ∧
      often C E * e < often C S * (C.chance t * d)) : C.holds l t r := by
  by_contra hn
  obtain ⟨l', hf, S, E, G, c, lo, d, e, ht, hd, h1, h2, h3, h4, h5⟩ := grant hn
  exact (check_facts ht hd h1 h2 h3 h4 h5).2 hf hj

theorem facts_of_better {u v : C.State → W.Being → ℝ} (hle : ∀ s b, v s b ≤ u s b) {s₀ : C.State} (hlt : v s₀ t < u s₀ t) :
    0 < u s₀ t - v s₀ t ∧ (∀ s, s = s₀ → v s t ≤ v s₀ t ∧ v s t + (u s₀ t - v s₀ t) ≤ u s t) ∧
      (∀ s b, u s b < v s b → False) ∧
      often C (fun _ => False) * (0 : ℝ) < often C (fun s => s = s₀) * (C.chance t * (u s₀ t - v s₀ t)) := by
  refine ⟨sub_pos.2 hlt, fun s hs => by subst hs; exact ⟨le_rfl, by linarith⟩, fun s b h => absurd h (not_lt.2 (hle s b)), ?_⟩
  rw [mul_zero]
  exact mul_pos (often_pos ⟨s₀, rfl⟩) (mul_pos (C.chance_pos t) (sub_pos.2 hlt))

theorem guardianCheck_gives {k : W.Being} {lU lC : C.Law} (h : GuardianCheck C k t lU lC) (hk : W.actor k) :
    ∃ (S : C.State → Prop) (lo d : ℝ), 0 < d ∧ (∀ s, S s → C.welfare lU s t ≤ lo ∧ C.welfare lU s t + d ≤ C.welfare lC s t) ∧
      (∀ s b, C.welfare lC s b < C.welfare lU s b → False) ∧
      often C (fun _ => False) * (0 : ℝ) < often C S * (C.chance t * d) := by
  obtain ⟨s₀, hs⟩ := exists_bad (C := C) hk
  obtain ⟨h1, h2, h3, h4⟩ := facts_of_better (C := C) (t := t) (u := C.welfare lC) (v := C.welfare lU) (s₀ := s₀)
    (fun s b => by by_cases hb : b = t
                   · subst hb; exact h.ward_le s
                   · exact h.others s b hb) (h.ward_lt s₀ hs)
  exact ⟨_, _, _, h1, h2, h3, h4⟩

theorem runsOn_gives {lP lB : C.Law} {k : W.Being} {dm : C.State → Prop} (h : PersonalRights.RunsOn C lP lB k t dm) :
    ∃ (S : C.State → Prop) (lo d : ℝ), 0 < d ∧ (∀ s, S s → C.welfare lP s t ≤ lo ∧ C.welfare lP s t + d ≤ C.welfare lB s t) ∧
      (∀ s b, C.welfare lB s b < C.welfare lP s b → False) ∧
      often C (fun _ => False) * (0 : ℝ) < often C S * (C.chance t * d) := by
  obtain ⟨s₀, hs⟩ := exists_bad (C := C) h.actor
  obtain ⟨h1, h2, h3, h4⟩ := facts_of_better (C := C) (t := t) (u := C.welfare lB) (v := C.welfare lP) (s₀ := s₀)
    (fun s b => by by_cases hb : b = t
                   · subst hb; exact h.no_gain s
                   · exact h.others s b hb) (h.harm s₀ (h.damage_when_bad s₀ hs))
  exact ⟨_, _, _, h1, h2, h3, h4⟩

theorem exit_gives {lE lN : C.Law} {cp : W.Being} (M : RankedRules.Exit C lE lN t cp) :
    ∃ (S : C.State → Prop) (lo d : ℝ), 0 < d ∧ (∀ s, S s → M.stay s ≤ lo ∧ M.stay s + d ≤ M.exit s - M.dmg s) ∧
      (∀ s b, b ≠ t → C.welfare lN s b < C.welfare lE s b → False) ∧
      often C (fun _ => False) * (0 : ℝ) < often C S * (C.chance t * d) := by
  obtain ⟨s₀, hs⟩ := M.leaves
  refine ⟨fun s => s = s₀, M.stay s₀, M.exit s₀ - M.dmg s₀ - M.stay s₀, by linarith,
    fun s h => by subst h; exact ⟨le_rfl, by linarith⟩, fun s b hb hlt => ?_, ?_⟩
  · by_cases hp : b = cp
    · subst hp; exact absurd hlt (not_lt.2 (M.whole s))
    · exact absurd hlt (not_lt.2 (M.third s b hb hp))
  · rw [mul_zero]
    exact mul_pos (often_pos ⟨s₀, rfl⟩) (mul_pos (C.chance_pos t) (by linarith))

theorem selfKnowledge_gives {lC lL : C.Law} (M : RankedRules.SelfKnowledge C lC lL t) :
    ∃ (S : C.State → Prop) (lo d : ℝ), 0 < d ∧
      (∀ s, S s → M.val s (M.pick lC s) ≤ lo ∧ M.val s (M.pick lC s) + d ≤ M.val s (M.pick lL s)) ∧
      (∀ s b, C.welfare lL s b < C.welfare lC s b → False) ∧
      often C (fun _ => False) * (0 : ℝ) < often C S * (C.chance t * d) := by
  obtain ⟨s₀, o, ho, hlt⟩ := M.worth
  have hb := M.best s₀ o ho
  have hle : ∀ s b, C.welfare lC s b ≤ C.welfare lL s b := fun s b => by
    by_cases hb : b = t
    · subst hb; rw [M.ownC, M.ownL]; exact M.best s _ (M.sub (M.pick_mem s))
    · exact M.others s b hb
  obtain ⟨h1, h2, h3, h4⟩ := facts_of_better (C := C) (t := t) (u := C.welfare lL) (v := C.welfare lC) (s₀ := s₀) hle
    (by rw [M.ownC, M.ownL]; linarith)
  exact ⟨fun s => s = s₀, C.welfare lC s₀ t, C.welfare lL s₀ t - C.welfare lC s₀ t, h1,
    fun s hs => by rw [← M.ownC, ← M.ownL]; exact h2 s hs, h3, h4⟩

end One

section Use

variable {compt : C.State → W.Being → Prop} {b : W.Being} {x : W.Liberty} {G : Finset W.Being} {S E : C.State → Prop} {lo d e : ℝ}
  {c : C.State → W.Being → ℝ}

theorem use_facts {l l' : C.Law} (hb : b ∈ G) (hd : 0 < d)
    (worth : ∀ s, S s → C.welfare l s b ≤ lo ∧ C.welfare l s b + d ≤ C.judged compt l l' b s b)
    (harmed : ∀ s a, C.judged compt l l' b s a < C.welfare l s a → E s ∧ a ∈ G ∧ lo ≤ C.judged compt l l' b s a ∧
      C.welfare l s a ≤ C.judged compt l l' b s a + c s a ∧ lo + d ≤ C.judged compt l l' b s a + c s a)
    (hc0 : ∀ s a, 0 ≤ c s a) (cost : ∀ s, E s → ∑ a ∈ G, C.chance a * c s a ≤ e)
    (total : often C E * e ≤ often C S * (C.chance b * d)) : PrefersP C (C.judged compt l l' b) (C.welfare l) :=
  one_spared hb hd worth harmed hc0 cost total

theorem use_total {l l' : C.Law} (hb : b ∈ G) (hd : 0 ≤ d) (worth : ∀ s, S s → C.welfare l s b + d ≤ C.judged compt l l' b s b)
    (harmed : ∀ s a, C.judged compt l l' b s a < C.welfare l s a →
      E s ∧ a ∈ G ∧ C.welfare l s a ≤ C.judged compt l l' b s a + c s a)
    (hc0 : ∀ s a, 0 ≤ c s a) (cost : ∀ s, E s → ∑ a ∈ G, C.chance a * c s a ≤ e)
    (total : often C E * e ≤ often C S * (C.chance b * d)) :
    ∀ᶠ T in atTop, C.value T id l ≤ valueP C T id (C.judged compt l l' b) := by
  have h := one_sums (S := S) (u := C.judged compt l l' b) (v := C.welfare l) hb hc0 (fun s a h => (harmed s a h).1) cost hd
  refine (total_gain (G := G) (P := fun s a => S s ∧ a = b) (g := fun _ _ => d) (c := c) (u := C.judged compt l l' b)
    (v := C.welfare l) (fun _ _ _ => hd) (fun s a h => by rw [h.2]; exact worth s h.1)
    fun s a h => (harmed s a h).2).mono fun T hT => ?_
  have : valueP C T id (C.welfare l) ≤ valueP C T id (C.judged compt l l' b) := by linarith [h.1, h.2]
  exact this

theorem use_fails_weighed {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (h : ∀ᶠ T in atTop, C.value T id l ≤ valueP C T id (C.judged compt l (lift l b x) b)) :
    ¬ C.WeighedFreedomStrict compt lift l := fun hw => by
  obtain ⟨T, h1, h2⟩ := (h.and (hw b x hx hf)).exists
  exact absurd h1 (not_le.2 h2)

theorem use_fails_test {l l' : C.Law} (hx : ¬ C.free l b x) (hf : l' ∈ C.feasible) (hL : ExactLift C l b x l')
    (h : ∀ᶠ T in atTop, C.value T id l ≤ valueP C T id (C.judged compt l l' b)) : ¬ C.FreedomTest compt l := fun hw => by
  obtain ⟨T, h1, h2⟩ := (h.and (hw b x hx l' hf hL)).exists
  exact absurd h1 (not_le.2 h2)

theorem fails_of_prefers {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (h : PrefersP C (C.judged compt l (lift l b x) b) (C.welfare l)) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l := by
  refine ⟨fun hw => ?_, fun hw => hw b x hx hf h⟩
  obtain ⟨T, h1, h2⟩ := (h.and (hw b x hx hf)).exists
  exact absurd (h1 id chooser_id) (not_le.2 h2)

theorem use_fails {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hb : b ∈ G) (hd : 0 < d) (worth : ∀ s, S s → C.welfare l s b ≤ lo ∧ C.welfare l s b + d ≤ C.judged compt l (lift l b x) b s b)
    (harmed : ∀ s a, C.judged compt l (lift l b x) b s a < C.welfare l s a →
      E s ∧ a ∈ G ∧ lo ≤ C.judged compt l (lift l b x) b s a ∧
      C.welfare l s a ≤ C.judged compt l (lift l b x) b s a + c s a ∧ lo + d ≤ C.judged compt l (lift l b x) b s a + c s a)
    (hc0 : ∀ s a, 0 ≤ c s a) (cost : ∀ s, E s → ∑ a ∈ G, C.chance a * c s a ≤ e)
    (total : often C E * e ≤ often C S * (C.chance b * d)) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  fails_of_prefers hx hf (use_facts hb hd worth harmed hc0 cost total)

theorem protectsNoOne_gives {l l' : C.Law} (h : Lineages.ProtectsNoOne C compt l l' b) (s : C.State) (a : W.Being) :
    ¬ C.judged compt l l' b s a < C.welfare l s a := not_lt.2 (Lineages.judged_ge h s a)

theorem use_not_in_cascade {I : Institutions C} {t : ℝ} (hex : ∃ l' ∈ cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l')
    {l : C.Law} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (h : ∀ᶠ T in atTop, C.value T id l ≤ valueP C T id (C.judged I.competent l (I.lift l b x) b)) : l ∉ Cascade C I t := fun hl =>
  use_fails_weighed hx hf h (cascade_freedom hex hl)

theorem use_not_in_rules {L : Liberties C} {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (h : PrefersP C (C.judged L.competent l (L.lift l b x) b) (C.welfare l)) : l ∉ PaternalismRules C L bySurrender irreversible :=
  fun hl => (fails_of_prefers hx hf h).2 hl.1

theorem use_not_in_order {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {M : Set C.Law} {t : ℝ} {l l' m : C.Law}
    (hx : ¬ C.free l b x) (hf : l' ∈ C.feasible) (hL : ExactLift C l b x l')
    (h : ∀ᶠ T in atTop, C.value T id l ≤ valueP C T id (C.judged compt l l' b)) (hm : m ∈ M) (hmf : C.FreedomTest compt m)
    (h1 : SufferingTest C A M l → SufferingTest C A M m) (h3 : RightsTestR C A l → RightsTestR C A m)
    (h4 : Floor C t l → Floor C t m) : l ∉ OrderOfDecision C A M compt t :=
  BarePaternal.not_in_order (use_fails_test hx hf hL h) hm hmf h1 h3 h4

end Use

theorem idle_facts {permits : C.Law → Prop} {f : C.Law → C.Law} {G : C.Law → Finset W.Being}
    {victim left : C.Law → C.State → W.Being → Prop} {lo h D : C.Law → ℝ}
    (hf : ∀ l ∈ C.feasible, permits l → f l ∈ C.feasible ∧ ¬ permits (f l))
    (pos : ∀ l ∈ C.feasible, permits l → 0 < h l ∧ 0 ≤ D l)
    (hV : ∀ l ∈ C.feasible, permits l → ∀ s b, victim l s b →
      C.welfare l s b ≤ lo l ∧ C.welfare l s b + h l ≤ C.welfare (f l) s b)
    (hE : ∀ l ∈ C.feasible, permits l → ∀ s b, C.welfare (f l) s b < C.welfare l s b → left l s b ∧ b ∈ G l ∧
      lo l ≤ C.welfare (f l) s b ∧ C.welfare l s b ≤ C.welfare (f l) s b + D l ∧ lo l + h l ≤ C.welfare (f l) s b + D l)
    (total : ∀ l ∈ C.feasible, permits l → massOf C (G l) (left l) * D l < massOf C (G l) (victim l) * h l) {l : C.Law} :
    (C.JustifiedWithin {l | ¬ permits l} l ↔ C.Justified l ∧ ¬ permits l) ∧ (C.Justified l → ¬ permits l) := by
  have beat : ∀ l ∈ C.feasible, permits l → C.Superior (f l) l := fun l hl hp =>
    (many_spared_laws (pos l hl hp).1 (pos l hl hp).2 (hV l hl hp) (hE l hl hp) (total l hl hp)).1
  refine ⟨RankedRules.rule_idle fun l hl hS => ?_, fun hj hp => hj.2 (f l) (hf l hj.1 hp).1 (beat l hj.1 hp)⟩
  have hp : permits l := not_not.1 hS
  exact ⟨f l, (hf l hl hp).1, (hf l hl hp).2, RankedRules.verdict_of_superior (beat l hl hp)⟩

theorem menu_facts (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) {unprot : C.Law → Prop} {f : C.Law → C.Law}
    {G : C.Law → Finset W.Being} {victim left : C.Law → C.State → W.Being → Prop} {lo h D : C.Law → ℝ}
    (hf : ∀ l ∈ C.feasible, unprot l → f l ∈ C.feasible) (pos : ∀ l ∈ C.feasible, unprot l → 0 < h l ∧ 0 ≤ D l)
    (hV : ∀ l ∈ C.feasible, unprot l → ∀ s b, victim l s b → C.welfare l s b ≤ lo l ∧ C.welfare l s b + h l ≤ C.welfare (f l) s b)
    (hE : ∀ l ∈ C.feasible, unprot l → ∀ s b, C.welfare (f l) s b < C.welfare l s b → left l s b ∧ b ∈ G l ∧
      lo l ≤ C.welfare (f l) s b ∧ C.welfare l s b ≤ C.welfare (f l) s b + D l ∧ lo l + h l ≤ C.welfare (f l) s b + D l)
    (total : ∀ l ∈ C.feasible, unprot l → massOf C (G l) (left l) * D l < massOf C (G l) (victim l) * h l) :
    (∃ l, C.Justified l ∧ ¬ unprot l) ∧ ∀ l, C.Justified l → ¬ unprot l :=
  (NYDConstMenu.protection_justified_iff hfin hne).2 fun l hl hu =>
    ⟨f l, hf l hl hu, (many_spared_laws (pos l hl hu).1 (pos l hl hu).2 (hV l hl hu) (hE l hl hu) (total l hl hu)).1⟩

theorem facts_of_banded {lS lR : C.Law} {lo hi : ℝ} (hB : Banded C lS lR lo hi) {G : Finset W.Being}
    (ho : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b) :
    (∀ s b, C.welfare lS s b < C.welfare lR s b → b ∈ G ∧ C.welfare lS s b ≤ lo ∧
      C.welfare lS s b + (C.welfare lR s b - C.welfare lS s b) ≤ hi) ∧
    ∀ s b, C.welfare lR s b < C.welfare lS s b → b ∈ G ∧ lo ≤ C.welfare lR s b ∧
      C.welfare lS s b ≤ C.welfare lR s b + (C.welfare lS s b - C.welfare lR s b) ∧
      hi ≤ C.welfare lR s b + (C.welfare lS s b - C.welfare lR s b) := by
  refine ⟨fun s b h => ⟨by_contra fun hb => absurd (ho s b hb) h.ne, ((hB s b).1 h).1, by linarith [((hB s b).1 h).2]⟩,
    fun s b h => ⟨by_contra fun hb => absurd (ho s b hb) h.ne', ((hB s b).2 h).1, by linarith, by linarith [((hB s b).2 h).2]⟩⟩

section Models

open SmallTable

def three (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 then
    (if l then (if b = 2 then 5 else if b = 3 then 5 else if b = 4 then 2 else if b = 1 then 21 else 9)
     else (if b = 2 then 0 else if b = 3 then 6 else if b = 4 then 3 else if b = 1 then 20 else 9))
  else 9

theorem mass_eq {w : Bool → Fin 3 → Fin 5 → ℝ} (P : Fin 3 → Fin 5 → Prop) [∀ s b, Decidable (P s b)] :
    massOf (mk w) Finset.univ P = ∑ s : Fin 3, ∑ b : Fin 5, if P s b then (1 : ℝ) else 0 := by
  unfold BareLifeBans.massOf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : (mk w).prob s * (mk w).chance b = 1 := by show (1 : ℝ) * 1 = 1; norm_num
  rw [h1, one_mul]
  by_cases hc : P s b
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem three_superior : (mk three).Superior true false := by
  classical
  refine (many_spared_laws (C := mk three) (l := false) (l' := true) (G := Finset.univ) (lo := 0) (d := 3) (e := 1)
    (spared := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ b = 2) (pays := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ (b = 3 ∨ b = 4))
    (by norm_num) (by norm_num) (fun s b h => ?_) (fun s b h => ?_) ?_).1
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · show three false 0 2 ≤ 0
      norm_num [three]
    · show three false 0 2 + 3 ≤ three true 0 2
      norm_num [three]
  · have h' : three true s b < three false s b := h
    show (s = 0 ∧ (b = 3 ∨ b = 4)) ∧ b ∈ Finset.univ ∧ 0 ≤ three true s b ∧ three false s b ≤ three true s b + 1 ∧
      0 + 3 ≤ three true s b + 1
    fin_cases s <;> fin_cases b <;>
      first | (exfalso; revert h'; norm_num [three]; done) | norm_num [three]
  · rw [mass_eq, mass_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

theorem facts_not_banded : (mk three).Superior true false ∧ ¬ ∃ lo hi, lo < hi ∧ Banded (mk three) false true lo hi := by
  refine ⟨three_superior, fun ⟨lo, hi, _, hB⟩ => ?_⟩
  have h1 := ((hB (0 : Fin 3) (1 : Fin 5)).1 (by show three false 0 1 < three true 0 1; norm_num [three])).1
  have h2 := ((hB (0 : Fin 3) (4 : Fin 5)).2 (by show three true 0 4 < three false 0 4; norm_num [three])).1
  have e1 : (mk three).welfare false (0 : Fin 3) (1 : Fin 5) = 20 := by show three false 0 1 = 20; norm_num [three]
  have e2 : (mk three).welfare true (0 : Fin 3) (4 : Fin 5) = 2 := by show three true 0 4 = 2; norm_num [three]
  rw [e1] at h1; rw [e2] at h2
  linarith

def court (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l then 5 else 0)
  else if s = 1 ∧ b = 2 then (if l then 5 else 6)
  else if s = 1 ∧ b = 3 then (if l then 8 else 9) else 9

theorem often_eq {w : Bool → Fin 3 → Fin 5 → ℝ} (S : Fin 3 → Prop) [DecidablePred S] :
    often (mk w) S = ∑ s : Fin 3, if S s then (1 : ℝ) else 0 := by
  unfold often
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hc : S s
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem court_superior : (mk court).Superior true false := by
  classical
  refine (check_facts (C := mk court) (lU := false) (lC := true) (t := (2 : Fin 5)) (G := {(2 : Fin 5), (3 : Fin 5)}) (lo := 0) (d := 5)
    (e := 2) (S := fun s : Fin 3 => s = 0) (E := fun s : Fin 3 => s = 1)
    (c := fun (s : Fin 3) (b : Fin 5) => if b = 2 ∨ b = 3 then 1 else 0) (by decide) (by norm_num) (fun s h => ?_) (fun s b h => ?_)
    (fun s b => by split_ifs <;> norm_num) (fun s _ => ?_) ?_).1
  · subst h
    refine ⟨?_, ?_⟩
    · show court false 0 2 ≤ 0
      norm_num [court]
    · show court false 0 2 + 5 ≤ court true 0 2
      norm_num [court]
  · have h' : court true s b < court false s b := h
    show s = 1 ∧ b ∈ ({2, 3} : Finset (Fin 5)) ∧ 0 ≤ court true s b ∧
      court false s b ≤ court true s b + (if b = 2 ∨ b = 3 then 1 else 0) ∧ 0 + 5 ≤ court true s b + (if b = 2 ∨ b = 3 then 1 else 0)
    fin_cases s <;> fin_cases b <;>
      first | (exfalso; revert h'; norm_num [court]; done) | norm_num [court]
  · show ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * (if b = 2 ∨ b = 3 then 1 else 0) ≤ 2
    rw [Finset.sum_pair (by decide)]
    norm_num
  · rw [often_eq, often_eq]
    show (∑ s : Fin 3, if s = 1 then (1 : ℝ) else 0) * 2 < (∑ s : Fin 3, if s = 0 then (1 : ℝ) else 0) * (1 * 5)
    simp only [Fin.sum_univ_three]
    norm_num

def bomb (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if (s = 0 ∨ s = 1) ∧ b = 1 then (if l then 5 else 0) else if s = 0 ∧ b = 2 then (if l then 3 else 9) else 9

theorem bomb_superior : (mk bomb).Superior true false := by
  classical
  refine (ban_facts (C := mk bomb) (lB := true) (lP := false) (G := Finset.univ) (lo := 0) (h := 5) (D := 6) (k := 1) (b := 1)
    (victim := fun (s : Fin 3) (b : Fin 5) => (s = 0 ∨ s = 1) ∧ b = 1) (left := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ b = 2)
    (by norm_num) (by norm_num) (by norm_num) (fun s x h => ?_) (fun s x h => ?_) ⟨(0 : Fin 3), (1 : Fin 5), by decide⟩ ?_
    (by norm_num)).1
  · obtain ⟨hs, rfl⟩ := h
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · show bomb false s 1 ≤ 0
      rcases hs with rfl | rfl <;> norm_num [bomb]
    · show bomb false s 1 + 5 ≤ bomb true s 1
      rcases hs with rfl | rfl <;> norm_num [bomb]
  · have h' : bomb true s x < bomb false s x := h
    show (s = 0 ∧ x = 2) ∧ x ∈ Finset.univ ∧ 0 ≤ bomb true s x ∧ bomb false s x ≤ bomb true s x + 6 ∧ 0 + 5 ≤ bomb true s x + 6
    fin_cases s <;> fin_cases x <;>
      first | (exfalso; revert h'; norm_num [bomb]; done) | norm_num [bomb]
  · rw [mass_eq, mass_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

end Models

end Lex.BareLifeFacts
