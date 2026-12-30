import Lex.RepeatedChecks

namespace Lex.LotsByClass

open Finset Contract FiniteLots OneQuantity DrawRanges

variable {α β : Type*} [Fintype α] [Fintype β] {u h : α → ℝ} {v d : β → ℝ} {g t : ℝ}

def lotVal (g : ℝ) (u h : α → ℝ) (v d : β → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ a, u a * φ (-g - h a * (1 - t)) + ∑ b, v b * φ (-(t * d b))

theorem lotVal_eq : lotVal g u h v d = lineVal univ (Sum.elim u v) (Sum.elim (fun a => -g - h a) fun _ => 0)
    (Sum.elim h fun b => -d b) := by
  funext φ t
  simp only [lotVal, lineVal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_
  · congr 2; ring
  · congr 2; ring

def Up (g : ℝ) (u h : α → ℝ) (v d : β → ℝ) (t : ℝ) : Prop :=
  ∀ c, ∑ b, (if -(t * d b) ≤ c then v b * d b else 0) ≤ ∑ a, if -g - h a * (1 - t) < c then u a * h a else 0

def Down (g : ℝ) (u h : α → ℝ) (v d : β → ℝ) (t : ℝ) : Prop :=
  ∀ c, ∑ a, (if -g - h a * (1 - t) ≤ c then u a * h a else 0) ≤ ∑ b, if -(t * d b) < c then v b * d b else 0

theorem sum_ite_pos {ι : Type*} [Fintype ι] {w r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (p : ι → Prop) [DecidablePred p] :
    ∑ i, (if 0 < r i ∧ p i then w i * r i else 0) = ∑ i, if p i then w i * r i else 0 := by
  refine sum_congr rfl fun i _ => ?_
  rcases (hr i).eq_or_lt with e | e
  · simp [← e]
  · simp [e]

theorem left_iff_up_down (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hh : ∀ a, 0 ≤ h a) (hd : ∀ b, 0 ≤ d b)
    (hm : (∃ a, 0 < u a ∧ 0 < h a) ∨ ∃ b, 0 < v b ∧ 0 < d b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal g u h v d) t ↔ (t = 1 ∨ ¬ Up g u h v d t) ∧ (t = 0 ∨ ¬ Down g u h v d t) := by
  have hw : ∀ i ∈ (univ : Finset (α ⊕ β)), 0 ≤ Sum.elim u v i := fun i _ => by
    rcases i with a | b
    · exact hu a
    · exact hv b
  have hmove : ∃ i ∈ (univ : Finset (α ⊕ β)), 0 < Sum.elim u v i ∧ Sum.elim h (fun b => -d b) i ≠ 0 := by
    rcases hm with ⟨a, h1, h2⟩ | ⟨b, h1, h2⟩
    · exact ⟨Sum.inl a, mem_univ _, h1, h2.ne'⟩
    · exact ⟨Sum.inr b, mem_univ _, h1, (neg_neg_of_pos h2).ne⟩
  have ea : ∀ a, -g - h a + t * h a = -g - h a * (1 - t) := fun a => by ring
  have eb : ∀ b, (0 : ℝ) + t * -d b = -(t * d b) := fun b => by ring
  have na : ∀ a, ¬ h a < 0 := fun a => not_lt.2 (hh a)
  have na' : ∀ a, ¬ 0 < -h a := fun a => by linarith [hh a]
  have nb : ∀ b, ¬ 0 < -d b := fun b => by linarith [hd b]
  rw [lotVal_eq, left_iff hw hmove ht]
  have e1 : Rise univ (Sum.elim u v) (fun i => Sum.elim (fun a => -g - h a) (fun _ => 0) i + t * Sum.elim h (fun b => -d b) i)
      (Sum.elim h fun b => -d b) ↔ Up g u h v d t := by
    unfold Rise Up
    refine forall_congr' fun c => ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ea, eb, na, nb, false_and, ite_false, sum_const_zero,
      zero_add, add_zero, neg_neg, neg_lt_zero, sum_ite_pos hh, sum_ite_pos hd]
  have e2 : Rise univ (Sum.elim u v) (fun i => Sum.elim (fun a => -g - h a) (fun _ => 0) i + t * Sum.elim h (fun b => -d b) i)
      (fun i => -Sum.elim h (fun b => -d b) i) ↔ Down g u h v d t := by
    unfold Rise Down
    refine forall_congr' fun c => ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ea, eb, na', nb, false_and, ite_false, sum_const_zero,
      zero_add, add_zero, neg_neg, neg_lt_zero, sum_ite_pos hh, sum_ite_pos hd]
  rw [e1, e2]

structure Walk (u h : α → ℝ) (v d : β → ℝ) (x : α → β → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ x a b
  row : ∀ a, ∑ b, x a b ≤ u a * h a
  col : ∀ b, ∑ a, x a b ≤ v b * d b
  mono : ∀ a b a' b', 0 < x a b → 0 < x a' b' → h a' < h a → d b' ≤ d b
  topRow : ∀ a a' b', ∑ b, x a b < u a * h a → 0 < x a' b' → h a ≤ h a'
  topCol : ∀ b a' b', ∑ a, x a b < v b * d b → 0 < x a' b' → d b ≤ d b'

noncomputable def pairBound (g h d : ℝ) : ℝ := (g + h) / (d + h)

variable {x : α → β → ℝ}

theorem Walk.pos (hx : Walk u h v d x) (hh : ∀ a, 0 ≤ h a) {a : α} {b : β} (h0 : 0 < x a b) : 0 < h a := by
  have := (single_le_sum (f := fun b => x a b) (fun b _ => hx.nonneg a b) (mem_univ b)).trans (hx.row a)
  rcases (hh a).eq_or_lt with e | e
  · rw [← e, mul_zero] at this; exact absurd (h0.trans_le this) (lt_irrefl _)
  · exact e

theorem pairBound_lt_iff {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) : pairBound g h d < t ↔ -(t * d) < -g - h * (1 - t) := by
  unfold pairBound
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem lt_pairBound_iff {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) : t < pairBound g h d ↔ -g - h * (1 - t) < -(t * d) := by
  unfold pairBound
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem down_iff_walk (hx : Walk u h v d x) (hh : ∀ a, 0 ≤ h a) (hd : ∀ b, 0 ≤ d b)
    (full : ∀ a, ∑ b, x a b = u a * h a) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Down g u h v d t ↔ ∀ a b, 0 < x a b → pairBound g (h a) (d b) < t := by
  constructor
  · intro hD a b h0
    by_contra hlt
    rw [pairBound_lt_iff (hx.pos hh h0) (hd b)] at hlt
    push Not at hlt
    have := hD (-g - h a * (1 - t))
    refine absurd this (not_le.2 ?_)

    calc ∑ b', (if -(t * d b') < -g - h a * (1 - t) then v b' * d b' else 0)
        = ∑ b', ∑ a', (if -(t * d b') < -g - h a * (1 - t) then x a' b' else 0) := sum_congr rfl fun b' _ => by
          split_ifs with hb
          · have hdb : d b < d b' := by
              have h1 : t * d b < t * d b' := by linarith
              exact lt_of_mul_lt_mul_left h1 ht.1
            refine le_antisymm (not_lt.1 fun hs => ?_) (hx.col b')
            exact absurd (hx.topCol b' a b hs h0) (not_le.2 hdb)
          · simp
      _ = ∑ a', ∑ b', (if -(t * d b') < -g - h a * (1 - t) then x a' b' else 0) := sum_comm
      _ < ∑ a', ∑ b', (if -g - h a' * (1 - t) ≤ -g - h a * (1 - t) then x a' b' else 0) := by
          have hle : ∀ a' b', (if -(t * d b') < -g - h a * (1 - t) then x a' b' else 0) ≤
              if -g - h a' * (1 - t) ≤ -g - h a * (1 - t) then x a' b' else 0 := fun a' b' => by
            split_ifs with h1 h2 h2
            · exact le_rfl
            · refine le_of_eq ((hx.nonneg a' b').antisymm' (not_lt.1 fun h3 => ?_))
              have hdb : d b < d b' := by
                have h1 : t * d b < t * d b' := by linarith
                exact lt_of_mul_lt_mul_left h1 ht.1
              have : h a' < h a := by
                by_contra h4
                push Not at h4
                exact h2 (by linarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 ht.2)])
              exact absurd (hx.mono a b a' b' h0 h3 this) (not_le.2 hdb)
            · exact hx.nonneg a' b'
            · exact le_rfl
          refine sum_lt_sum (fun a' _ => sum_le_sum fun b' _ => hle a' b') ⟨a, mem_univ _, ?_⟩
          refine sum_lt_sum (fun b' _ => hle a b') ⟨b, mem_univ _, ?_⟩
          rw [ite_eq_right (not_lt.2 hlt), ite_eq_left le_rfl]; exact h0
      _ = _ := sum_congr rfl fun a' _ => by
          split_ifs
          · exact full a'
          · simp
  · intro H c
    calc ∑ a, (if -g - h a * (1 - t) ≤ c then u a * h a else 0)
        = ∑ a, ∑ b, (if -g - h a * (1 - t) ≤ c then x a b else 0) := sum_congr rfl fun a _ => by
          split_ifs
          · exact (full a).symm
          · simp
      _ ≤ ∑ a, ∑ b, (if -(t * d b) < c then x a b else 0) := sum_le_sum fun a _ => sum_le_sum fun b _ => by
          split_ifs with h1 h2 h2
          · exact le_rfl
          · refine not_lt.1 fun h3 => h2 ?_
            exact ((pairBound_lt_iff (hx.pos hh h3) (hd b)).1 (H a b h3)).trans_le h1
          · exact hx.nonneg a b
          · exact le_rfl
      _ = ∑ b, ∑ a, (if -(t * d b) < c then x a b else 0) := sum_comm
      _ ≤ _ := sum_le_sum fun b _ => by
          split_ifs
          · exact hx.col b
          · simp

theorem up_iff_walk (hx : Walk u h v d x) (hh : ∀ a, 0 ≤ h a) (hd : ∀ b, 0 ≤ d b)
    (full : ∀ b, ∑ a, x a b = v b * d b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Up g u h v d t ↔ ∀ a b, 0 < x a b → t < pairBound g (h a) (d b) := by
  constructor
  · intro hD a b h0
    by_contra hlt
    rw [lt_pairBound_iff (hx.pos hh h0) (hd b)] at hlt
    push Not at hlt
    have := hD (-(t * d b))
    refine absurd this (not_le.2 ?_)
    calc ∑ a', (if -g - h a' * (1 - t) < -(t * d b) then u a' * h a' else 0)
        = ∑ a', ∑ b', (if -g - h a' * (1 - t) < -(t * d b) then x a' b' else 0) := sum_congr rfl fun a' _ => by
          split_ifs with hb
          · have hha : h a < h a' := by
              have h1 : h a * (1 - t) < h a' * (1 - t) := by linarith
              exact lt_of_mul_lt_mul_right h1 (sub_nonneg.2 ht.2)
            refine le_antisymm (not_lt.1 fun hs => ?_) (hx.row a')
            exact absurd (hx.topRow a' a b hs h0) (not_le.2 hha)
          · simp
      _ = ∑ b', ∑ a', (if -g - h a' * (1 - t) < -(t * d b) then x a' b' else 0) := sum_comm
      _ < ∑ b', ∑ a', (if -(t * d b') ≤ -(t * d b) then x a' b' else 0) := by
          have hle : ∀ b' a', (if -g - h a' * (1 - t) < -(t * d b) then x a' b' else 0) ≤
              if -(t * d b') ≤ -(t * d b) then x a' b' else 0 := fun b' a' => by
            split_ifs with h1 h2 h2
            · exact le_rfl
            · refine le_of_eq ((hx.nonneg a' b').antisymm' (not_lt.1 fun h3 => ?_))
              have hha : h a < h a' := by
                have h1 : h a * (1 - t) < h a' * (1 - t) := by linarith
                exact lt_of_mul_lt_mul_right h1 (sub_nonneg.2 ht.2)
              exact h2 (by linarith [mul_le_mul_of_nonneg_left (hx.mono a' b' a b h3 h0 hha) ht.1])
            · exact hx.nonneg a' b'
            · exact le_rfl
          refine sum_lt_sum (fun b' _ => sum_le_sum fun a' _ => hle b' a') ⟨b, mem_univ _, ?_⟩
          refine sum_lt_sum (fun a' _ => hle b a') ⟨a, mem_univ _, ?_⟩
          rw [ite_eq_right (not_lt.2 hlt), ite_eq_left le_rfl]; exact h0
      _ = _ := sum_congr rfl fun b' _ => by
          split_ifs
          · exact full b'
          · simp
  · intro H c
    calc ∑ b, (if -(t * d b) ≤ c then v b * d b else 0)
        = ∑ b, ∑ a, (if -(t * d b) ≤ c then x a b else 0) := sum_congr rfl fun b _ => by
          split_ifs
          · exact (full b).symm
          · simp
      _ ≤ ∑ b, ∑ a, (if -g - h a * (1 - t) < c then x a b else 0) := sum_le_sum fun b _ => sum_le_sum fun a _ => by
          split_ifs with h1 h2 h2
          · exact le_rfl
          · refine not_lt.1 fun h3 => h2 ?_
            exact ((lt_pairBound_iff (hx.pos hh h3) (hd b)).1 (H a b h3)).trans_le h1
          · exact hx.nonneg a b
          · exact le_rfl
      _ = ∑ a, ∑ b, (if -g - h a * (1 - t) < c then x a b else 0) := sum_comm
      _ ≤ _ := sum_le_sum fun a _ => by
          split_ifs
          · exact hx.row a
          · simp

theorem Up.total (hU : Up g u h v d t) : ∑ b, v b * d b ≤ ∑ a, u a * h a := by
  classical
  obtain ⟨c, hc⟩ := (univ.image fun b => -(t * d b)).exists_le
  obtain ⟨c', hc'⟩ := (univ.image fun a => -g - h a * (1 - t)).exists_le
  have := hU (max c c' + 1)
  have e1 : ∀ b, -(t * d b) ≤ max c c' + 1 := fun b => by
    linarith [hc _ (mem_image_of_mem _ (mem_univ b)), le_max_left c c']
  have e2 : ∀ a, -g - h a * (1 - t) < max c c' + 1 := fun a => by
    linarith [hc' _ (mem_image_of_mem _ (mem_univ a)), le_max_right c c']
  simpa only [e1, e2, ite_true] using this

theorem Down.total (hU : Down g u h v d t) : ∑ a, u a * h a ≤ ∑ b, v b * d b := by
  classical
  obtain ⟨c, hc⟩ := (univ.image fun b => -(t * d b)).exists_le
  obtain ⟨c', hc'⟩ := (univ.image fun a => -g - h a * (1 - t)).exists_le
  have := hU (max c c' + 1)
  have e1 : ∀ b, -(t * d b) < max c c' + 1 := fun b => by
    linarith [hc _ (mem_image_of_mem _ (mem_univ b)), le_max_left c c']
  have e2 : ∀ a, -g - h a * (1 - t) ≤ max c c' + 1 := fun a => by
    linarith [hc' _ (mem_image_of_mem _ (mem_univ a)), le_max_right c c']
  simpa only [e1, e2, ite_true] using this

theorem Walk.row_full (hx : Walk u h v d x) (hle : ∑ a, u a * h a ≤ ∑ a, ∑ b, x a b) (a : α) :
    ∑ b, x a b = u a * h a :=
  (sum_eq_sum_iff_of_le fun a _ => hx.row a).1 (le_antisymm (sum_le_sum fun a _ => hx.row a) hle) a (mem_univ a)

theorem Walk.col_full (hx : Walk u h v d x) (hle : ∑ b, v b * d b ≤ ∑ a, ∑ b, x a b) (b : β) :
    ∑ a, x a b = v b * d b :=
  (sum_eq_sum_iff_of_le fun b _ => hx.col b).1 (le_antisymm (sum_le_sum fun b _ => hx.col b) (by rwa [sum_comm] at hle)) b
    (mem_univ b)

theorem mover_of_pos {ι : Type*} [Fintype ι] {w r : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (h : 0 < ∑ i, w i * r i) : ∃ i, 0 < w i ∧ 0 < r i := by
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := (univ : Finset ι)) (f := fun _ => (0 : ℝ)) (by simpa using h)
  refine ⟨i, (hw i).lt_of_ne fun e => ?_, (hr i).lt_of_ne fun e => ?_⟩ <;> simp [← e] at hi

theorem left_iff_walk_less (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hh : ∀ a, 0 ≤ h a) (hd : ∀ b, 0 ≤ d b)
    (hx : Walk u h v d x) (spent : ∑ a, u a * h a ≤ ∑ a, ∑ b, x a b) (less : ∑ a, u a * h a < ∑ b, v b * d b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal g u h v d) t ↔ t = 0 ∨ ∃ a b, 0 < x a b ∧ t ≤ pairBound g (h a) (d b) := by
  have hpos : 0 < ∑ b, v b * d b := (sum_nonneg fun a _ => mul_nonneg (hu a) (hh a)).trans_lt less
  rw [left_iff_up_down hu hv hh hd (Or.inr (mover_of_pos hv hd hpos)) ht, down_iff_walk hx hh hd (hx.row_full spent) ht]
  push Not
  exact ⟨fun h => h.2, fun h => ⟨Or.inr fun hU => absurd hU.total (not_le.2 less), h⟩⟩

theorem left_iff_walk_more (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hh : ∀ a, 0 ≤ h a) (hd : ∀ b, 0 ≤ d b)
    (hx : Walk u h v d x) (spent : ∑ b, v b * d b ≤ ∑ a, ∑ b, x a b) (more : ∑ b, v b * d b < ∑ a, u a * h a)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal g u h v d) t ↔ t = 1 ∨ ∃ a b, 0 < x a b ∧ pairBound g (h a) (d b) ≤ t := by
  have hpos : 0 < ∑ a, u a * h a := (sum_nonneg fun b _ => mul_nonneg (hv b) (hd b)).trans_lt more
  rw [left_iff_up_down hu hv hh hd (Or.inl (mover_of_pos hu hh hpos)) ht, up_iff_walk hx hh hd (hx.col_full spent) ht]
  push Not
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inr fun hU => absurd hU.total (not_le.2 more)⟩⟩

theorem left_iff_walk_equal (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hh : ∀ a, 0 ≤ h a) (hd : ∀ b, 0 ≤ d b)
    (hx : Walk u h v d x) (spent : ∑ a, u a * h a ≤ ∑ a, ∑ b, x a b) (same : ∑ a, u a * h a = ∑ b, v b * d b)
    (some_ : 0 < ∑ a, u a * h a) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal g u h v d) t ↔ (t = 1 ∨ ∃ a b, 0 < x a b ∧ pairBound g (h a) (d b) ≤ t) ∧
      (t = 0 ∨ ∃ a b, 0 < x a b ∧ t ≤ pairBound g (h a) (d b)) := by
  rw [left_iff_up_down hu hv hh hd (Or.inl (mover_of_pos hu hh some_)) ht,
    up_iff_walk hx hh hd (hx.col_full (same ▸ spent)) ht, down_iff_walk hx hh hd (hx.row_full spent) ht]
  push Not
  exact Iff.rfl

theorem repeat_of_walk {a b n m D H : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hn : 0 ≤ n) (hD : 0 ≤ D) (hM : 0 < m * H) (hg : 0 ≤ g)
    (below : b * (m * H) < a * (n * D)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal g (fun _ : Unit => b) (fun _ => m * H) (fun _ : Unit => a) fun _ => n * D) t ↔
      t ≤ (g + m * H) / (n * D + m * H) := by
  have hnD := mul_nonneg hn hD
  have hbM := mul_pos hb hM
  rw [left_iff_walk_less (x := fun _ _ => b * (m * H)) (fun _ => hb.le) (fun _ => ha) (fun _ => hM.le) (fun _ => hnD)
    ⟨fun _ _ => hbM.le, by simp, by simpa using below.le, fun _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ => le_rfl⟩ (by simp) (by simpa using below) ht]
  constructor
  · rintro (h | ⟨-, -, -, h⟩)
    · rw [h]; exact div_nonneg (by linarith) (by linarith)
    · exact h
  · exact fun h => Or.inr ⟨(), (), hbM, h⟩

section Overall

variable {κ : Type*} [Fintype κ] {H D p s c : ℝ} {m q : κ → ℝ}

theorem lotVal_swap (u : α → ℝ) (h : α → ℝ) (v : β → ℝ) (d : β → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    lotVal 0 u h v d φ t = lotVal 0 v d u h φ (1 - t) := by
  unfold lotVal
  rw [add_comm]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> congr 2 <;> ring

theorem slope_line (hH : 0 < H) (hD : 0 < D) (hp : 0 < p) (hp1 : p < 1) (line : (1 - p) * D < p * H) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (b1 : t * D ≤ p * H * (1 - t)) (b2 : (1 - p) * D ≤ p * H * (1 - t)) (c : ℝ) :
    ∃ l : ℝ, ∀ q, 0 ≤ q → q ≤ 1 → l * (q - p) ≤ (if -(H * q * (1 - t)) < c then H * q else 0) -
      if -(t * (D * (1 - q))) < c then D * (1 - q) else 0 := by
  have hx : 0 < 1 - t := by
    by_contra h
    have : 1 - t = 0 := le_antisymm (not_lt.1 h) (by linarith)
    rw [this, mul_zero] at b2
    exact absurd b2 (not_le.2 (mul_pos (by linarith) hD))
  rcases lt_or_ge 0 c with hc | hc
  · refine ⟨H + D, fun q hq hq1 => ?_⟩
    have e1 : -(H * q * (1 - t)) < c := by linarith [mul_nonneg (mul_nonneg hH.le hq) hx.le]
    have e2 : -(t * (D * (1 - q))) < c := by linarith [mul_nonneg h0 (mul_nonneg hD.le (by linarith : 0 ≤ 1 - q))]
    rw [ite_eq_left e1, ite_eq_left e2]
    nlinarith
  rcases le_or_gt (t * D) (-c) with hb | hb
  · refine ⟨0, fun q hq hq1 => ?_⟩
    have e2 : ¬ -(t * (D * (1 - q))) < c := by
      have : 0 ≤ t * D * q := mul_nonneg (mul_nonneg h0 hD.le) hq
      push Not; nlinarith
    rw [ite_eq_right e2]
    have := mul_nonneg hH.le hq
    split_ifs <;> linarith

  have hα : 0 < H * (1 - t) := mul_pos hH hx
  have hβ : 0 < t * D := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r * (H * (1 - t)) = -c := ⟨-c / (H * (1 - t)), div_mul_cancel₀ _ hα.ne'⟩
  obtain ⟨y, hy⟩ : ∃ y, y * (t * D) = -c := ⟨-c / (t * D), div_mul_cancel₀ _ hβ.ne'⟩
  have hr0 : 0 ≤ r := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hα; linarith
  have hy1 : y < 1 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h hβ.le; linarith
  have hrp : r < p := by
    refine lt_of_mul_lt_mul_right (?_ : r * (H * (1 - t)) < p * (H * (1 - t))) hα.le
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = min r (1 - y) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ le_min hr0 (by linarith)
  have hnp : n < p := hn ▸ (min_le_left _ _).trans_lt hrp
  have hnb : n * (H * (1 - t) + t * D) ≤ t * D := by
    rcases le_total r (1 - y) with h | h
    · rw [hn, min_eq_left h]
      have := mul_le_mul_of_nonneg_right h hβ.le
      nlinarith
    · rw [hn, min_eq_right h]
      have := mul_le_mul_of_nonneg_right h hα.le
      nlinarith
  obtain ⟨l, hl⟩ : ∃ l, l * (p - n) = D * (1 - n) := ⟨D * (1 - n) / (p - n), div_mul_cancel₀ _ (by linarith)⟩
  have hl0 : 0 ≤ l := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h (sub_pos.2 hnp)
    have := mul_pos hD (by linarith : 0 < 1 - n)
    linarith
  have hlH : l * (1 - p) ≤ H := by
    have key : D * (1 - n) * (1 - p) ≤ H * (p - n) := by
      rcases le_total H (D * (1 - p)) with h | h
      · have := mul_nonneg hn0 (sub_nonneg.2 h)
        nlinarith
      · have h2 := mul_le_mul_of_nonneg_right hnb (sub_nonneg.2 h)
        have h3 : t * D * (H - D * (1 - p)) ≤ (p * H - (1 - p) * D) * (H * (1 - t) + t * D) := by
          have := mul_le_mul_of_nonneg_left b2 hH.le
          nlinarith
        have h4 : 0 < H * (1 - t) + t * D := by linarith
        have h5 : n * (H - D * (1 - p)) * (H * (1 - t) + t * D) ≤ (p * H - (1 - p) * D) * (H * (1 - t) + t * D) := by linarith
        have := le_of_mul_le_mul_right h5 h4
        linarith
    refine le_of_mul_le_mul_right (?_ : l * (1 - p) * (p - n) ≤ H * (p - n)) (sub_pos.2 hnp)
    calc l * (1 - p) * (p - n) = l * (p - n) * (1 - p) := by ring
      _ = D * (1 - n) * (1 - p) := by rw [hl]
      _ ≤ _ := key
  refine ⟨l, fun q hq hq1 => ?_⟩
  have hA : -(H * q * (1 - t)) < c ↔ r < q := by
    rw [← mul_lt_mul_iff_left₀ (b := r) hα, hr]; constructor <;> intro h <;> linarith
  have hB : -(t * (D * (1 - q))) < c ↔ q < 1 - y := by
    have : q < 1 - y ↔ y < 1 - q := ⟨fun h => by linarith, fun h => by linarith⟩
    rw [this, ← mul_lt_mul_iff_left₀ (b := y) hβ, hy]; constructor <;> intro h <;> linarith
  have hq2 : 0 ≤ 1 - q := by linarith
  by_cases a : r < q <;> by_cases b : q < 1 - y
  · rw [ite_eq_left (hA.2 a), ite_eq_left (hB.2 b)]
    have en : n = r := hn.trans (min_eq_left (a.trans b).le)
    rw [en] at hl
    have f1 := mul_nonneg hq2 (mul_nonneg hH.le hr0)
    have f2 := mul_nonneg (sub_nonneg.2 a.le) (sub_nonneg.2 hlH)
    have f3 : 0 < 1 - r := by linarith
    refine sub_nonneg.1 (le_of_mul_le_mul_left (?_ : (1 - r) * 0 ≤ (1 - r) * _) f3)
    rw [mul_zero]
    have f4 : (1 - r) * (H * q - D * (1 - q) - l * (q - p)) =
        (1 - q) * (H * r) + (q - r) * (H - l * (1 - p)) + (1 - q) * (l * (p - r) - D * (1 - r)) := by ring
    rw [f4, hl]; linarith
  · rw [ite_eq_left (hA.2 a), ite_eq_right (fun h => b (hB.1 h))]
    have f1 := mul_nonneg hq (sub_nonneg.2 hlH)
    have f2 := mul_nonneg (mul_nonneg hl0 hp.le) hq2
    linarith
  · rw [ite_eq_right (fun h => a (hA.1 h)), ite_eq_left (hB.2 b)]
    have hqn : q ≤ n := hn ▸ le_min (not_lt.1 a) b.le
    have f1 := mul_nonneg (mul_nonneg hD.le (sub_nonneg.2 hqn)) (by linarith : 0 ≤ 1 - p)
    have f3 : 0 < p - n := sub_pos.2 hnp
    refine sub_nonneg.1 (le_of_mul_le_mul_left (?_ : (p - n) * 0 ≤ (p - n) * _) f3)
    rw [mul_zero]
    have f4 : (p - n) * (0 - D * (1 - q) - l * (q - p)) =
        D * (n - q) * (1 - p) + (l * (p - n) - D * (1 - n)) * (p - q) := by ring
    rw [f4, hl]; linarith
  · rw [ite_eq_right (fun h => a (hA.1 h)), ite_eq_right (fun h => b (hB.1 h))]
    have := mul_nonneg hl0 (by linarith [not_lt.1 a] : 0 ≤ p - q)
    linarith

theorem overall_chance_sup (hH : 0 < H) (hD : 0 < D) (hp : 0 < p) (hp1 : p < 1) (line : (1 - p) * D < p * H)
    (hm : ∀ k, 0 ≤ m k) (hm1 : ∑ k, m k = 1) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hpq : ∑ k, m k * q k = p) (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ min (p * H / (p * H + D)) (1 - (1 - p) * D / (p * H))) :
    DrawRanges.Beats (lotVal 0 m (fun k => H * q k) m fun k => D * (1 - q k)) t s := by
  have hpH := mul_pos hp hH
  have b1 : t * D ≤ p * H * (1 - t) := by
    have := (le_div_iff₀ (by linarith)).1 (ht.trans (min_le_left _ _)); linarith
  have b2 : (1 - p) * D ≤ p * H * (1 - t) := by
    have h2 : (1 - p) * D / (p * H) ≤ 1 - t := by linarith [ht.trans (min_le_right _ _)]
    rw [div_le_iff₀ hpH] at h2; linarith
  have h1 : t ≤ 1 := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hpH (by linarith : 1 - t < 0)
    have := mul_pos (by linarith : 0 < 1 - p) hD
    linarith

  have e : ∀ (φ : ℝ → ℝ) (r : ℝ), lotVal 0 m (fun k => H * q k) m (fun k => D * (1 - q k)) φ r =
      ∑ i, Sum.elim m m i * φ (Sum.elim (fun k => -(H * q k * (1 - r))) (fun k => -(r * (D * (1 - q k)))) i) := fun φ r => by
    rw [Fintype.sum_sum_type]
    simp only [lotVal, Sum.elim_inl, Sum.elim_inr, neg_zero, zero_sub]
  have hmean : ∑ k, m k * (1 - q k) = 1 - p := by simp only [mul_sub, mul_one, sum_sub_distrib, hm1, hpq]
  have hW : Weak univ (Sum.elim m m) (Sum.elim (fun k => -(H * q k * (1 - t))) fun k => -(t * (D * (1 - q k))))
      (Sum.elim (fun k => -(H * q k * (1 - s))) fun k => -(s * (D * (1 - q k)))) := by
    rw [weak_iff_caps]
    intro c
    obtain ⟨l, hl⟩ := slope_line hH hD hp hp1 line (hs.trans hst.le) h1 b1 b2 c
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sub_nonneg, ← sum_sub_distrib]
    have hz : (0 : ℝ) = ∑ k, m k * ((t - s) * (l * (q k - p))) := by
      have : ∑ k, m k * ((t - s) * (l * (q k - p))) = (t - s) * l * (∑ k, m k * q k - p * ∑ k, m k) := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [this, hpq, hm1]; ring
    rw [hz]
    refine sum_le_sum fun k _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (hl (q k) (hq k).1 (hq k).2) (sub_nonneg.2 hst.le)
    have g1 : (t - s) * (if -(H * q k * (1 - t)) < c then H * q k else 0) ≤
        min (-(H * q k * (1 - t))) c - min (-(H * q k * (1 - s))) c := by
      have hu : -(H * q k * (1 - s)) ≤ -(H * q k * (1 - t)) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 - t ≤ 1 - s) (mul_nonneg hH.le (hq k).1); linarith
      split_ifs with h
      · rw [min_eq_left h.le, min_eq_left (hu.trans h.le)]; linarith
      · rw [mul_zero]; exact sub_nonneg.2 (min_le_min_right c hu)
    have g2 : min (-(s * (D * (1 - q k)))) c - min (-(t * (D * (1 - q k)))) c ≤
        (t - s) * (if -(t * (D * (1 - q k))) < c then D * (1 - q k) else 0) := by
      have h5 := mul_nonneg hD.le (by linarith [(hq k).2] : 0 ≤ 1 - q k)
      split_ifs with h
      · rw [min_eq_left h.le]; linarith [min_le_left (-(s * (D * (1 - q k)))) c]
      · rw [min_eq_right (not_lt.1 h), mul_zero]; linarith [min_le_right (-(s * (D * (1 - q k)))) c]
    have h4 : (t - s) * (l * (q k - p)) ≤ (min (-(H * q k * (1 - t))) c - min (-(H * q k * (1 - s))) c) +
        (min (-(t * (D * (1 - q k)))) c - min (-(s * (D * (1 - q k)))) c) := by
      rw [mul_sub (t - s)] at h3; linarith
    have := mul_le_mul_of_nonneg_left h4 (hm k)
    linarith
  refine ⟨fun φ hφ => by rw [e, e]; exact hW φ hφ, _, chooser_id, ?_⟩
  rw [e, e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id]
  have k1 : ∀ r, ∑ k, m k * -(H * q k * (1 - r)) + ∑ k, m k * -(r * (D * (1 - q k))) = -(p * H * (1 - r)) - r * ((1 - p) * D) :=
    fun r => by
      have a1 : ∑ k, m k * -(H * q k * (1 - r)) = -(H * (1 - r)) * ∑ k, m k * q k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      have a2 : ∑ k, m k * -(r * (D * (1 - q k))) = -(r * D) * ∑ k, m k * (1 - q k) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      rw [a1, a2, hpq, hmean]; ring
  rw [k1, k1]
  have := mul_pos (sub_pos.2 hst) (sub_pos.2 line)
  linarith

theorem overall_chance (hH : 0 < H) (hD : 0 < D) (hp : 0 < p) (hp1 : p < 1) (line : (1 - p) * D < p * H)
    (hm : ∀ k, 0 ≤ m k) (hm1 : ∑ k, m k = 1) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hpq : ∑ k, m k * q k = p)
    (ht : Permitted (lotVal 0 m (fun k => H * q k) m fun k => D * (1 - q k)) t) :
    min (p * H / (p * H + D)) (1 - (1 - p) * D / (p * H)) ≤ t := by
  by_contra h
  push Not at h
  have hpH := mul_pos hp hH
  have h1 : min (p * H / (p * H + D)) (1 - (1 - p) * D / (p * H)) ≤ 1 :=
    (min_le_left _ _).trans ((div_le_one (by linarith)).2 (by linarith))
  exact ht.2 _ ⟨ht.1.1.trans h.le, h1⟩ (overall_chance_sup hH hD hp hp1 line hm hm1 hq hpq ht.1.1 h le_rfl)

theorem overall_chance_below (hH : 0 < H) (hD : 0 < D) (hp : 0 < p) (hp1 : p < 1) (line : p * H < (1 - p) * D)
    (hm : ∀ k, 0 ≤ m k) (hm1 : ∑ k, m k = 1) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hpq : ∑ k, m k * q k = p)
    (ht : Permitted (lotVal 0 m (fun k => H * q k) m fun k => D * (1 - q k)) t) :
    t ≤ max (H / (H + (1 - p) * D)) (p * H / ((1 - p) * D)) := by
  have hpD := mul_pos (sub_pos.2 hp1) hD
  have hsw : Permitted (lotVal 0 m (fun k => D * (1 - q k)) m fun k => H * (1 - (1 - q k))) (1 - t) := by
    refine ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩, fun s hs hb => ht.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ?_⟩
    have e : ∀ φ r, lotVal 0 m (fun k => H * q k) m (fun k => D * (1 - q k)) φ r =
        lotVal 0 m (fun k => D * (1 - q k)) m (fun k => H * q k) φ (1 - r) := fun φ r => lotVal_swap _ _ _ _ _ _
    unfold DrawRanges.Beats at hb ⊢
    simp only [sub_sub_cancel] at hb
    simp only [e, sub_sub_cancel]
    exact hb
  have := overall_chance (p := 1 - p) hD hH (by linarith) (by linarith) (by linarith) hm hm1
    (fun k => ⟨by linarith [(hq k).2], by linarith [(hq k).1]⟩) (by simp only [mul_sub, mul_one, sum_sub_distrib, hm1, hpq]) hsw
  rcases min_le_iff.1 this with h | h
  · refine le_max_of_le_left ?_
    have e : H / (H + (1 - p) * D) = 1 - (1 - p) * D / ((1 - p) * D + H) := by
      field_simp; ring
    rw [e]; linarith
  · refine le_max_of_le_right ?_
    simp only [sub_sub_cancel] at h; linarith

end Overall

section Numbers

example (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal 0 ![1 / 2, 1 / 2] ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] ![3 / 4, 7 / 12]) t ↔ 6 / 13 ≤ t ∧ t ≤ 10 / 17 := by
  have hx : Walk ![1 / 2, 1 / 2] ![1 / 2, 5 / 6] ![1 / 2, 1 / 2] ![3 / 4, 7 / 12] ![![0, 1 / 4], ![3 / 8, 1 / 24]] :=
    { nonneg := fun a b => by fin_cases a <;> fin_cases b <;> norm_num
      row := fun a => by fin_cases a <;> norm_num [Fin.sum_univ_two]
      col := fun b => by fin_cases b <;> norm_num [Fin.sum_univ_two]
      mono := fun a b a' b' => by fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> norm_num
      topRow := fun a a' b' => by fin_cases a <;> norm_num [Fin.sum_univ_two]
      topCol := fun b a' b' => by fin_cases b <;> norm_num [Fin.sum_univ_two] }
  rw [left_iff_walk_equal (fun a => by fin_cases a <;> norm_num) (fun a => by fin_cases a <;> norm_num)
    (fun a => by fin_cases a <;> norm_num) (fun a => by fin_cases a <;> norm_num) hx (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) ht]
  simp only [Fin.exists_fin_two, pairBound]
  norm_num
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rcases h1 with h | h | h | h <;> linarith
    · rcases h2 with h | h | h | h <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inr h2))⟩

example (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal 0 ![1 / 2, 1 / 2] ![1, 0] ![1 / 2, 1 / 2] ![2, 4]) t ↔ t ≤ 1 / 5 := by
  have hx : Walk ![1 / 2, 1 / 2] ![1, 0] ![1 / 2, 1 / 2] ![2, 4] ![![0, 1 / 2], ![0, 0]] :=
    { nonneg := fun a b => by fin_cases a <;> fin_cases b <;> norm_num
      row := fun a => by fin_cases a <;> norm_num [Fin.sum_univ_two]
      col := fun b => by fin_cases b <;> norm_num [Fin.sum_univ_two]
      mono := fun a b a' b' => by fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> norm_num
      topRow := fun a a' b' => by fin_cases a <;> norm_num [Fin.sum_univ_two]
      topCol := fun b a' b' => by fin_cases b <;> fin_cases a' <;> fin_cases b' <;> norm_num [Fin.sum_univ_two] }
  rw [left_iff_walk_less (fun a => by fin_cases a <;> norm_num) (fun a => by fin_cases a <;> norm_num)
    (fun a => by fin_cases a <;> norm_num) (fun a => by fin_cases a <;> norm_num) hx (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) ht]
  simp only [Fin.exists_fin_two, pairBound]
  norm_num
  intro h; rw [h]; norm_num

example (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotVal 0 (fun _ : Fin 2 => 1) ![1, 3] (fun _ : Unit => 1) fun _ => 2) t ↔ 3 / 5 ≤ t := by
  have hx : Walk (fun _ : Fin 2 => 1) ![1, 3] (fun _ : Unit => 1) (fun _ => 2) ![fun _ => 0, fun _ => 2] :=
    { nonneg := fun a b => by fin_cases a <;> norm_num
      row := fun a => by fin_cases a <;> norm_num
      col := fun b => by norm_num [Fin.sum_univ_two]
      mono := fun a b a' b' => by fin_cases a <;> fin_cases a' <;> norm_num
      topRow := fun a a' b' => by fin_cases a <;> fin_cases a' <;> norm_num
      topCol := fun b a' b' => by norm_num [Fin.sum_univ_two] }
  rw [left_iff_walk_more (fun _ => zero_le_one) (fun _ => zero_le_one) (fun a => by fin_cases a <;> norm_num)
    (fun _ => zero_le_two) hx (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) ht]
  simp only [Fin.exists_fin_two, pairBound]
  norm_num
  intro h; rw [h]; norm_num

example (h : Permitted (lotVal 0 (fun _ : Fin 2 => 1 / 2) (fun k => 2 * (![1 / 4, 3 / 4] : Fin 2 → ℝ) k) (fun _ => 1 / 2)
    fun k => 1 * (1 - (![1 / 4, 3 / 4] : Fin 2 → ℝ) k)) t) : 1 / 2 ≤ t := by
  have := overall_chance (p := 1 / 2) two_pos one_pos (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by norm_num) (fun k => by fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two]) h
  norm_num at this
  linarith

example (h : Permitted (lotVal 0 (fun _ : Fin 2 => 1 / 2) (fun k => 1 * (![0, 1 / 2] : Fin 2 → ℝ) k) (fun _ => 1 / 2)
    fun k => 1 * (1 - (![0, 1 / 2] : Fin 2 → ℝ) k)) t) : t ≤ 4 / 7 := by
  have := overall_chance_below (p := 1 / 4) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by norm_num) (fun k => by fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two]) h
  norm_num at this
  rcases this with h | h <;> linarith

end Numbers

end Lex.LotsByClass
