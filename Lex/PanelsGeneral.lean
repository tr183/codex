import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace Lex.Panels

section General

variable {J : Type*} [DecidableEq J]

theorem clash_of_both_gen {C a b z : Finset J} {x y : J} {m : ℕ} (hC : C.card < 2 * m)
    (ha : a ⊆ insert x C) (hb : b ⊆ insert y C) (hac : a.card = m) (hbc : b.card = m)
    (hx : x ∈ z) (hy : y ∈ z) (haz : Disjoint a z) (hbz : Disjoint b z) : ¬ Disjoint a b := by
  intro hab
  have ha' : a ⊆ C := by
    intro j hj
    rcases mem_insert.1 (ha hj) with h | h
    · exact absurd (h ▸ hx) (disjoint_left.1 haz hj)
    · exact h
  have hb' : b ⊆ C := by
    intro j hj
    rcases mem_insert.1 (hb hj) with h | h
    · exact absurd (h ▸ hy) (disjoint_left.1 hbz hj)
    · exact h
  have := card_le_card (union_subset ha' hb')
  rw [card_union_of_disjoint hab] at this
  omega

theorem clash_ge_gen {π : Type*} {P Q R : Finset π} (μ : π × π × π → ℚ) (h0 : ∀ t, 0 ≤ μ t)
    (bad : π → Prop) [DecidablePred bad]
    (clash : π × π × π → Prop) [DecidablePred clash]
    (hbad : ∀ a ∈ P, ∀ b ∈ Q, ∀ z ∈ R, bad z → clash (a, b, z)) :
    ∑ z ∈ R.filter bad, ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z) ≤ ∑ t ∈ (P ×ˢ Q ×ˢ R).filter clash, μ t := by
  calc ∑ z ∈ R.filter bad, ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z)
      = ∑ t ∈ (P ×ˢ Q ×ˢ R).filter (fun t => bad t.2.2), μ t := by
        rw [sum_filter, sum_filter]
        symm
        calc ∑ t ∈ P ×ˢ Q ×ˢ R, (if bad t.2.2 then μ t else 0)
            = ∑ a ∈ P, ∑ b ∈ Q, ∑ z ∈ R, (if bad z then μ (a, b, z) else 0) := by
              simp only [sum_product]
          _ = ∑ a ∈ P, ∑ z ∈ R, ∑ b ∈ Q, (if bad z then μ (a, b, z) else 0) :=
              sum_congr rfl (fun a _ => sum_comm)
          _ = ∑ z ∈ R, ∑ a ∈ P, ∑ b ∈ Q, (if bad z then μ (a, b, z) else 0) := sum_comm
          _ = ∑ z ∈ R, if bad z then ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z) else 0 := by
              refine sum_congr rfl fun z _ => ?_
              split_ifs <;> simp
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [mem_filter, mem_product] at ht ⊢
          exact ⟨ht.1, hbad _ ht.1.1 _ ht.1.2.1 _ ht.1.2.2 ht.2⟩
        · intro t _ _; exact h0 t

theorem card_both {O : Finset J} {x y : J} (hxy : x ≠ y) (hx : x ∉ O) (hy : y ∉ O) {m : ℕ} (hm : 2 ≤ m) :
    ((powersetCard m (insert x (insert y O))).filter (fun s => x ∈ s ∧ y ∈ s)).card = O.card.choose (m - 2) := by
  rw [← card_powersetCard]
  symm
  refine card_bij' (fun t _ => insert x (insert y t)) (fun s _ => (s.erase x).erase y) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_powersetCard] at ht
    have hxt : x ∉ t := fun h => hx (ht.1 h)
    have hyt : y ∉ t := fun h => hy (ht.1 h)
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨insert_subset_insert _ (insert_subset_insert _ ht.1), ?_⟩, mem_insert_self _ _,
      mem_insert_of_mem (mem_insert_self _ _)⟩
    rw [card_insert_of_notMem (by simp [hxy, hxt]), card_insert_of_notMem hyt, ht.2]; omega
  · intro s hs
    rw [mem_filter, mem_powersetCard] at hs
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [mem_erase] at hj
      rcases mem_insert.1 (hs.1.1 hj.2.2) with h | h
      · exact absurd h hj.2.1
      rcases mem_insert.1 h with h' | h'
      · exact absurd h' hj.1
      exact h'
    · rw [card_erase_of_mem (by simp [Ne.symm hxy, hs.2.2]), card_erase_of_mem hs.2.1, hs.1.2]; omega
  · intro t ht
    rw [mem_powersetCard] at ht
    have hxt : x ∉ t := fun h => hx (ht.1 h)
    have hyt : y ∉ t := fun h => hy (ht.1 h)
    rw [erase_insert (by simp [hxy, hxt]), erase_insert hyt]
  · intro s hs
    rw [mem_filter] at hs
    rw [insert_erase (by simp [Ne.symm hxy, hs.2.2]), insert_erase hs.2.1]

theorem card_neither {O : Finset J} {x y : J} (hx : x ∉ O) (hy : y ∉ O) (m : ℕ) :
    ((powersetCard m (insert x (insert y O))).filter (fun s => x ∉ s ∧ y ∉ s)).card = O.card.choose m := by
  rw [← card_powersetCard]
  congr 1
  ext s
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, hxs, hys⟩
    refine ⟨fun j hj => ?_, hc⟩
    rcases mem_insert.1 (hs hj) with h | h
    · exact absurd (h ▸ hj) hxs
    rcases mem_insert.1 h with h' | h'
    · exact absurd (h' ▸ hj) hys
    exact h'
  · rintro ⟨hs, hc⟩
    exact ⟨⟨hs.trans ((subset_insert _ _).trans (subset_insert _ _)), hc⟩,
      fun h => hx (hs h), fun h => hy (hs h)⟩

theorem alpha_eq (k : ℕ) :
    (((2 * k + 2).choose k : ℕ) : ℚ) / ((2 * k + 4).choose (k + 2) : ℕ) = (k + 1) / (2 * (2 * k + 3)) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * k + 3) (k + 1)
  have h2 := Nat.add_one_mul_choose_eq (2 * k + 2) k
  have hpos : 0 < (2 * k + 4).choose (k + 2) := Nat.choose_pos (by omega)
  have key : ((2 * k + 4).choose (k + 2)) * (k + 1) = 2 * (2 * k + 3) * (2 * k + 2).choose k := by
    have e1 : (2 * k + 3 + 1) * (2 * k + 3).choose (k + 1) = (2 * k + 4).choose (k + 2) * (k + 2) := by
      simpa [add_assoc] using h1
    have e2 : (2 * k + 2 + 1) * (2 * k + 2).choose k = (2 * k + 3).choose (k + 1) * (k + 1) := by
      simpa [add_assoc] using h2
    have : ((2 * k + 4).choose (k + 2) * (k + 1)) * (k + 2) = (2 * (2 * k + 3) * (2 * k + 2).choose k) * (k + 2) := by
      calc ((2 * k + 4).choose (k + 2) * (k + 1)) * (k + 2)
          = ((2 * k + 4).choose (k + 2) * (k + 2)) * (k + 1) := by ring
        _ = (2 * k + 3 + 1) * ((2 * k + 3).choose (k + 1) * (k + 1)) := by rw [← e1]; ring
        _ = (2 * k + 3 + 1) * ((2 * k + 2 + 1) * (2 * k + 2).choose k) := by rw [e2]
        _ = (2 * (2 * k + 3) * (2 * k + 2).choose k) * (k + 2) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have keyq : (((2 * k + 4).choose (k + 2) : ℕ) : ℚ) * (k + 1) = 2 * (2 * k + 3) * ((2 * k + 2).choose k : ℕ) := by
    exact_mod_cast key
  have hq : (((2 * k + 4).choose (k + 2) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [div_eq_div_iff hq (by positivity)]
  linarith

theorem both_eq_neither {π : Type*} (R : Finset π) (ν : π → ℚ) (X Y : π → Prop) [DecidablePred X] [DecidablePred Y]
    (htot : ∑ z ∈ R, ν z = 1) (hx : ∑ z ∈ R.filter (fun z => X z), ν z = 1 / 2)
    (hy : ∑ z ∈ R.filter (fun z => Y z), ν z = 1 / 2) :
    ∑ z ∈ R.filter (fun z => X z ∧ Y z), ν z = ∑ z ∈ R.filter (fun z => ¬ X z ∧ ¬ Y z), ν z := by
  have s1 := sum_filter_add_sum_filter_not R (fun z => X z) ν
  have s2 := sum_filter_add_sum_filter_not (R.filter (fun z => X z)) (fun z => Y z) ν
  have s3 := sum_filter_add_sum_filter_not (R.filter (fun z => ¬ X z)) (fun z => Y z) ν
  have s4 := sum_filter_add_sum_filter_not R (fun z => Y z) ν
  have s5 := sum_filter_add_sum_filter_not (R.filter (fun z => Y z)) (fun z => X z) ν
  simp only [filter_filter] at s2 s3 s5
  have e1 : R.filter (fun z => Y z ∧ X z) = R.filter (fun z => X z ∧ Y z) := by
    ext z; simp [and_comm]
  have e2 : R.filter (fun z => Y z ∧ ¬ X z) = R.filter (fun z => ¬ X z ∧ Y z) := by
    ext z; simp [and_comm]
  rw [e1, e2] at s5
  linarith

theorem abs_split {ι : Type*} (S : Finset ι) (f : ι → ℚ) (p : ι → Prop) [DecidablePred p] :
    |∑ i ∈ S.filter p, f i| + ∑ i ∈ S.filter (fun i => ¬ p i), |f i| ≤ ∑ i ∈ S, |f i| := by
  rw [← sum_filter_add_sum_filter_not S p (fun i => |f i|)]
  have := abs_sum_le_sum_abs f (S.filter p)
  linarith

theorem tv_ge {π : Type*} (R : Finset π) (ν U : π → ℚ) (X Y : π → Prop) [DecidablePred X] [DecidablePred Y] (r α : ℚ)
    (hν : ∑ z ∈ R, ν z = 1) (hU : ∑ z ∈ R, U z = 1)
    (hνb : ∑ z ∈ R.filter (fun z => X z ∧ Y z), ν z = r)
    (hνn : ∑ z ∈ R.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z)), ν z = r)
    (hUb : ∑ z ∈ R.filter (fun z => X z ∧ Y z), U z = α)
    (hUn : ∑ z ∈ R.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z)), U z = α) :
    2 * |r - α| ≤ (∑ z ∈ R, |ν z - U z|) / 2 := by
  set f := fun z => ν z - U z
  have g1 := abs_split R f (fun z => X z ∧ Y z)
  have g2 := abs_split (R.filter (fun z => ¬ (X z ∧ Y z))) f (fun z => ¬ X z ∧ ¬ Y z)
  have g3 := abs_sum_le_sum_abs f ((R.filter (fun z => ¬ (X z ∧ Y z))).filter (fun z => ¬ (¬ X z ∧ ¬ Y z)))
  have t1 := sum_filter_add_sum_filter_not R (fun z => X z ∧ Y z) f
  have t2 := sum_filter_add_sum_filter_not (R.filter (fun z => ¬ (X z ∧ Y z))) (fun z => ¬ X z ∧ ¬ Y z) f
  simp only [filter_filter] at g2 g3 t2
  have hb : ∑ z ∈ R.filter (fun z => X z ∧ Y z), f z = r - α := by
    simp only [f, sum_sub_distrib, hνb, hUb]
  have hn : ∑ z ∈ R.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z)), f z = r - α := by
    simp only [f, sum_sub_distrib, hνn, hUn]
  have hall : ∑ z ∈ R, f z = 0 := by simp only [f, sum_sub_distrib, hν, hU]; ring
  rw [hb] at g1 t1; rw [hn] at g2 t2
  have hrest : ∑ z ∈ R.filter (fun z => ¬ (X z ∧ Y z) ∧ ¬ (¬ X z ∧ ¬ Y z)), f z = -2 * (r - α) := by
    linarith
  rw [hrest] at g3
  have : |(-2) * (r - α)| = 2 * |r - α| := by rw [abs_mul]; norm_num
  rw [this] at g3
  simp only [f] at g1
  linarith

theorem least_clash_lower {π : Type*} {P Q R : Finset π} (μ : π × π × π → ℚ)
    (h0 : ∀ t, 0 ≤ μ t) (X Y : π → Prop) [DecidablePred X] [DecidablePred Y] (U : π → ℚ) (α ε : ℚ)
    (clash : π × π × π → Prop) [DecidablePred clash]
    (hbad : ∀ a ∈ P, ∀ b ∈ Q, ∀ z ∈ R, (X z ∧ Y z) → clash (a, b, z))
    (hν : ∑ z ∈ R, ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z) = 1)
    (hx : ∑ z ∈ R.filter (fun z => X z), ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z) = 1 / 2)
    (hy : ∑ z ∈ R.filter (fun z => Y z), ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z) = 1 / 2)
    (hU : ∑ z ∈ R, U z = 1)
    (hUb : ∑ z ∈ R.filter (fun z => X z ∧ Y z), U z = α)
    (hUn : ∑ z ∈ R.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z)), U z = α)
    (hε : (∑ z ∈ R, |(∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z)) - U z|) / 2 ≤ ε) :
    max 0 (α - ε / 2) ≤ ∑ t ∈ (P ×ˢ Q ×ˢ R).filter clash, μ t := by
  set ν := fun z => ∑ a ∈ P, ∑ b ∈ Q, μ (a, b, z)
  have hcl := clash_ge_gen μ h0 (fun z => X z ∧ Y z) clash hbad
  have hbn := both_eq_neither R ν X Y hν hx hy
  have hn' : ∑ z ∈ R.filter (fun z => ¬ (X z ∧ Y z) ∧ (¬ X z ∧ ¬ Y z)), ν z
      = ∑ z ∈ R.filter (fun z => ¬ X z ∧ ¬ Y z), ν z := by
    congr 1; ext z; simp only [mem_filter]; constructor
    · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, fun hh => h'.1 hh.1, h'⟩
  have htv := tv_ge R ν U X Y _ α hν hU rfl (hn'.trans hbn.symm) hUb hUn
  have hpos : 0 ≤ ∑ z ∈ R.filter (fun z => X z ∧ Y z), ν z :=
    sum_nonneg fun z _ => sum_nonneg fun a _ => sum_nonneg fun b _ => h0 _
  have := le_abs_self (α - ∑ z ∈ R.filter (fun z => X z ∧ Y z), ν z)
  rw [abs_sub_comm] at this
  apply max_le
  · exact hpos.trans hcl
  · linarith

end General

section Recovery

variable {J : Type*} [Fintype J] [DecidableEq J]

def wrong (μ : Finset J → ℚ) (n t : ℕ) (E : Finset J) : ℚ :=
  ∑ s ∈ (univ : Finset J).powersetCard n, μ s * (if t ≤ (s ∩ E).card then 1 else 0)

theorem alt_off {s s' : Finset J} {n t : ℕ} (hs : s.card = n) (hs' : s'.card = n) (hne : s' ≠ s) :
    ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * (if t ≤ (s' ∩ E).card then 1 else 0) = 0 := by
  have : ∃ a ∈ s, a ∉ s' := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne (eq_of_subset_of_card_le (fun a ha => h a ha) (by omega)).symm
  obtain ⟨a, ha, ha'⟩ := this
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase a s)]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro E hE
  have haE : a ∉ E := fun h => notMem_erase a s (mem_powerset.1 hE h)
  rw [card_insert_of_notMem haE, inter_insert_of_notMem ha', pow_succ]
  ring

theorem alt_diag {s : Finset J} {n t : ℕ} (hs : s.card = n) (ht : 1 ≤ t) (htn : t ≤ n) :
    ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * (if t ≤ (s ∩ E).card then 1 else 0)
      = -((-1 : ℚ) ^ (t - 1) * ((n - 1).choose (t - 1) : ℕ)) := by
  have e : ∀ E ∈ s.powerset, (-1 : ℚ) ^ E.card * (if t ≤ (s ∩ E).card then 1 else 0)
      = (fun k : ℕ => (-1 : ℚ) ^ k * (if t ≤ k then 1 else 0)) E.card := by
    intro E hE; rw [inter_eq_right.2 (mem_powerset.1 hE)]
  rw [sum_congr rfl e, sum_powerset_apply_card (f := fun k : ℕ => (-1 : ℚ) ^ k * (if t ≤ k then 1 else 0)), hs]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have full : ∑ k ∈ range (n' + 1 + 1), ((-1 : ℤ) ^ k * ((n' + 1).choose k : ℤ)) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have part := @Int.alternating_sum_range_choose_eq_choose n' t'
  have hsplit : ∑ k ∈ range (n' + 1 + 1), ((n' + 1).choose k) • ((-1 : ℚ) ^ k * (if t' + 1 ≤ k then 1 else 0))
      = ∑ k ∈ range (n' + 1 + 1), ((-1 : ℚ) ^ k * ((n' + 1).choose k : ℚ))
        - ∑ k ∈ range (t' + 1), ((-1 : ℚ) ^ k * ((n' + 1).choose k : ℚ)) := by
    have hf : (range (n' + 1 + 1)).filter (fun k => k < t' + 1) = range (t' + 1) := by
      ext k; simp only [mem_filter, mem_range]; omega
    rw [← hf, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h1 h2 h2
    · exfalso; omega
    · rw [nsmul_eq_mul]; ring
    · simp
    · exfalso; omega
  rw [hsplit]
  have fq : ∑ k ∈ range (n' + 1 + 1), ((-1 : ℚ) ^ k * ((n' + 1).choose k : ℚ)) = 0 := by exact_mod_cast full
  have pq : ∑ k ∈ range (t' + 1), ((-1 : ℚ) ^ k * ((n' + 1).choose k : ℚ)) = (-1 : ℚ) ^ t' * (n'.choose t' : ℚ) := by
    exact_mod_cast part
  rw [fq, pq]; ring

theorem recover_formula (μ : Finset J → ℚ) {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {s : Finset J}
    (hs : s.card = n) :
    ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * wrong μ n t E
      = -((-1 : ℚ) ^ (t - 1) * ((n - 1).choose (t - 1) : ℕ)) * μ s := by
  unfold wrong
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [← sum_erase_add _ _ (mem_powersetCard.2 ⟨subset_univ s, hs⟩)]
  rw [sum_eq_zero, zero_add]
  · rw [← alt_diag hs ht htn, sum_mul]
    refine sum_congr rfl fun E _ => ?_
    ring
  · intro s' hs'
    rw [mem_erase, mem_powersetCard] at hs'
    have := alt_off hs hs'.2.2 hs'.1 (t := t)
    calc ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * (μ s' * if t ≤ (s' ∩ E).card then 1 else 0)
        = μ s' * ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * (if t ≤ (s' ∩ E).card then 1 else 0) := by
          rw [mul_sum]; refine sum_congr rfl fun E _ => ?_; ring
      _ = 0 := by rw [this, mul_zero]

theorem recovery (μ ν : Finset J → ℚ) {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (h : ∀ E, wrong μ n t E = wrong ν n t E) : ∀ s : Finset J, s.card = n → μ s = ν s := by
  intro s hs
  have hμ := recover_formula μ ht htn hs
  have hν := recover_formula ν ht htn hs
  have heq : ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * wrong μ n t E
      = ∑ E ∈ s.powerset, (-1 : ℚ) ^ E.card * wrong ν n t E := by
    refine sum_congr rfl fun E _ => ?_; rw [h E]
  rw [hμ, hν] at heq
  have hc : -((-1 : ℚ) ^ (t - 1) * ((n - 1).choose (t - 1) : ℕ)) ≠ 0 := by
    have : (0 : ℚ) < ((n - 1).choose (t - 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (-1 : ℚ) ^ (t - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact neg_ne_zero.mpr (mul_ne_zero h2 this.ne')
  exact mul_left_cancel₀ hc heq

theorem recovery_iff (μ ν : Finset J → ℚ) {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (∀ E, wrong μ n t E = wrong ν n t E) ↔ ∀ s : Finset J, s.card = n → μ s = ν s := by
  refine ⟨recovery μ ν ht htn, fun h E => ?_⟩
  unfold wrong
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_powersetCard.1 hs).2]

theorem recovery_three (μ ν : Finset J → ℚ) :
    (∀ E, wrong μ 3 2 E = wrong ν 3 2 E) ↔ ∀ s : Finset J, s.card = 3 → μ s = ν s :=
  recovery_iff μ ν (by norm_num) (by norm_num)

end Recovery

abbrev Table := Fin 3 → Fin 5 → ℚ

def tL : Table := ![![6, 26, 13, 0, 0], ![0, 10, 24, 26, 0], ![13, 2, 5, 0, 0]]

def tH : Table := ![![6, 26, 0, 0, 13], ![0, 36, 24, 0, 0], ![0, 2, 18, 0, 0]]

def px : ℕ → Fin 3 → ℚ
  | 0 => ![1, 1, 1]
  | 1 => ![0, 1 / 2, 1]
  | 2 => ![0, 0, 1]
  | _ => ![0, 0, 0]

def po : ℕ → Fin 5 → ℚ
  | 0 => ![1, 1, 1, 1, 1]
  | 1 => ![0, 1 / 4, 1 / 2, 3 / 4, 1]
  | 2 => ![0, 0, 1 / 6, 1 / 2, 1]
  | 3 => ![0, 0, 0, 1 / 4, 1]
  | _ => ![0, 0, 0, 0, 1]

theorem px_eq : ∀ k ≤ 2, ∀ a : Fin 3, px k a = ((a : ℕ).choose k : ℚ) / ((2 : ℕ).choose k : ℚ) := by
  intro k hk a
  interval_cases k <;> fin_cases a <;> simp [px, Nat.choose]
theorem po_eq : ∀ k ≤ 4, ∀ b : Fin 5, po k b = ((b : ℕ).choose k : ℚ) / ((4 : ℕ).choose k : ℚ) := by
  intro k hk b
  interval_cases k <;> fin_cases b <;> simp [po, Nat.choose] <;> norm_num

def allWrong (T : Table) (kx ko : ℕ) : ℚ := (∑ a : Fin 3, ∑ b : Fin 5, T a b * px kx a * po ko b) / 125

def eNeither (T : Table) : ℚ := 3 * allWrong T 0 2 - 2 * allWrong T 0 3

def eOne (T : Table) : ℚ := 2 * allWrong T 1 1 + allWrong T 0 2 - 2 * allWrong T 1 2

def eBoth (T : Table) : ℚ := allWrong T 2 0 + 2 * allWrong T 1 1 - 2 * allWrong T 2 1

def eUni (T : Table) : ℚ := (4 * eBoth T + 12 * eOne T + 4 * eNeither T) / 20

def ballot (T : Table) : Fin 8 → ℚ :=
  ![T 0 0 + T 2 4, T 0 1 + T 2 3, T 0 2 + T 2 2, T 0 3 + T 2 1, T 0 4 + T 2 0, T 1 0 + T 1 4, T 1 1 + T 1 3, T 1 2]

def Admissible (T : Table) : Prop :=
  (∀ a b, 0 ≤ T a b) ∧ ballot T = ballot tL ∧ allWrong T 1 0 = 2 / 5 ∧ allWrong T 0 1 = 2 / 5 ∧
    allWrong T 2 0 = 4 / 25 ∧ allWrong T 1 1 = 4 / 25 ∧ allWrong T 0 2 = 4 / 25 ∧ eUni T = 9 / 25

theorem same_ballots : ballot tL = ballot tH := by
  ext i; fin_cases i <;> simp [ballot, tL, tH] <;> norm_num

theorem admissible_L : Admissible tL := by
  refine ⟨?_, rfl, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [tL]
  · simp [eUni, eBoth, eOne, eNeither, allWrong, tL, px, po, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num

theorem admissible_H : Admissible tH := by
  refine ⟨?_, same_ballots.symm, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [tH]
  · simp [eUni, eBoth, eOne, eNeither, allWrong, tH, px, po, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num

theorem errors_L : eOne tL = 124 / 375 ∧ eNeither tL = 47 / 125 ∧ eBoth tL = 54 / 125 ∧
    (eBoth tL + eNeither tL) / 2 = 101 / 250 ∧ eUni tL = 9 / 25 := by
  simp [eUni, eBoth, eOne, eNeither, allWrong, tL, px, po, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num

theorem errors_H : eOne tH = 2 / 5 ∧ eNeither tH = 34 / 125 ∧ eBoth tH = 41 / 125 ∧
    (eBoth tH + eNeither tH) / 2 = 3 / 10 ∧ eUni tH = 9 / 25 := by
  simp [eUni, eBoth, eOne, eNeither, allWrong, tH, px, po, Fin.sum_univ_three, Fin.sum_univ_five]; norm_num

def table (x' z : ℚ) : Table :=
  ![![6, 26, 18 - (z + 7 - x'), 2 - x', z], ![0, x' + 2 * (z + 7 - x') - 2, 24, 38 - x' - 2 * (z + 7 - x'), 0],
    ![13 - z, x', z + 7 - x', 0, 0]]

theorem expand_admissible {T : Table} (h : Admissible T) :
    0 ≤ T 0 0 ∧ 0 ≤ T 0 1 ∧ 0 ≤ T 0 2 ∧ 0 ≤ T 0 3 ∧ 0 ≤ T 0 4 ∧ 0 ≤ T 1 0 ∧ 0 ≤ T 1 1 ∧ 0 ≤ T 1 2 ∧
    0 ≤ T 1 3 ∧ 0 ≤ T 1 4 ∧ 0 ≤ T 2 0 ∧ 0 ≤ T 2 1 ∧ 0 ≤ T 2 2 ∧ 0 ≤ T 2 3 ∧ 0 ≤ T 2 4 ∧
    T 0 0 + T 2 4 = 6 ∧ T 0 1 + T 2 3 = 26 ∧ T 0 2 + T 2 2 = 18 ∧ T 0 3 + T 2 1 = 2 ∧ T 0 4 + T 2 0 = 13 ∧
    T 1 0 + T 1 4 = 0 ∧ T 1 1 + T 1 3 = 36 ∧ T 1 2 = 24 ∧
    (T 1 0 / 2 + T 1 1 / 2 + T 1 2 / 2 + T 1 3 / 2 + T 1 4 / 2 + T 2 0 + T 2 1 + T 2 2 + T 2 3 + T 2 4) = 50 ∧
    (T 0 1 / 4 + T 0 2 / 2 + 3 * T 0 3 / 4 + T 0 4 + T 1 1 / 4 + T 1 2 / 2 + 3 * T 1 3 / 4 + T 1 4
      + T 2 1 / 4 + T 2 2 / 2 + 3 * T 2 3 / 4 + T 2 4) = 50 ∧
    (T 2 0 + T 2 1 + T 2 2 + T 2 3 + T 2 4) = 20 ∧
    (T 1 1 / 8 + T 1 2 / 4 + 3 * T 1 3 / 8 + T 1 4 / 2 + T 2 1 / 4 + T 2 2 / 2 + 3 * T 2 3 / 4 + T 2 4) = 20 ∧
    (T 0 2 / 6 + T 0 3 / 2 + T 0 4 + T 1 2 / 6 + T 1 3 / 2 + T 1 4 + T 2 2 / 6 + T 2 3 / 2 + T 2 4) = 20 ∧
    eUni T = 9 / 25 := by
  obtain ⟨h0, hb, h1, h2, h3, h4, h5, h6⟩ := h
  have b := fun i => congrFun hb i
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5
  have b6 := b 6; have b7 := b 7
  simp [ballot, tL] at b0 b1 b2 b3 b4 b5 b6 b7
  simp [allWrong, px, po, Fin.sum_univ_three, Fin.sum_univ_five] at h1 h2 h3 h4 h5
  refine ⟨h0 0 0, h0 0 1, h0 0 2, h0 0 3, h0 0 4, h0 1 0, h0 1 1, h0 1 2, h0 1 3, h0 1 4, h0 2 0, h0 2 1,
    h0 2 2, h0 2 3, h0 2 4, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, h6⟩

set_option maxHeartbeats 2000000 in

theorem reduction {T : Table} (h : Admissible T) :
    T = table (T 2 1) (T 0 4) ∧ 0 ≤ T 2 1 ∧ T 2 1 ≤ 2 ∧ 0 ≤ T 0 4 ∧ T 0 4 ≤ 11 + T 2 1 ∧
    eOne T = (250 - T 2 1 + 4 * T 0 4) / 750 ∧ eNeither T = (282 - 6 * T 0 4) / 750 ∧
    eBoth T = (318 + 3 * T 2 1 - 6 * T 0 4) / 750 := by
  obtain ⟨n00, n01, n02, n03, n04, n10, n11, n12, n13, n14, n20, n21, n22, n23, n24, c0, c1, c2, c3, c4, c5, c6,
    c7, m1, m2, p1, p2, p3, hu⟩ := expand_admissible h
  simp [eUni, eBoth, eOne, eNeither, allWrong, px, po, Fin.sum_univ_three, Fin.sum_univ_five] at hu ⊢
  have e10 : T 1 0 = 0 := by linarith
  have e14 : T 1 4 = 0 := by linarith
  refine ⟨?_, n21, by linarith, n04, by linarith, by linarith, by linarith, by linarith⟩
  funext a b
  fin_cases a <;> fin_cases b <;> simp [table] <;> linarith

theorem table_admissible {x' z : ℚ} (h1 : 0 ≤ x') (h2 : x' ≤ 2) (h3 : 0 ≤ z) (h4 : z ≤ 11 + x') :
    Admissible (table x' z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [table] <;> linarith
  · ext i; fin_cases i <;> simp [ballot, table, tL] <;> ring
  · simp [eUni, eBoth, eOne, eNeither, allWrong, table, px, po, Fin.sum_univ_three, Fin.sum_univ_five]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem sharp {T : Table} (h : Admissible T) : 124 / 375 ≤ eOne T ∧ eOne T ≤ 2 / 5 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := reduction h
  rw [h5]; constructor <;> linarith

theorem sharp_attained : eOne tL = 124 / 375 ∧ eOne tH = 2 / 5 := ⟨errors_L.1, errors_H.1⟩

theorem switch_xz {T : Table} (h : Admissible T) : 91 / 250 < eOne T ↔ 23 < 4 * T 0 4 - T 2 1 := by
  rw [(reduction h).2.2.2.2.2.1]; constructor <;> intro <;> linarith

theorem interpolation {T : Table} (h : Admissible T) (r : ℚ) :
    r * eBoth T + r * eNeither T + (1 - 2 * r) * eOne T = eOne T + 5 * r * (9 / 25 - eOne T) := by
  have hu := h.2.2.2.2.2.2.2
  unfold eUni at hu
  linear_combination 5 * r * hu

def loss (r e : ℚ) : ℚ := 100 * (e + 5 * r * (9 / 25 - e)) + 2 * r

theorem loss_table : loss 0 (124 / 375) = 496 / 15 ∧ loss (1 / 5) (124 / 375) = 182 / 5 ∧
    loss (1 / 2) (124 / 375) = 207 / 5 ∧ loss 0 (2 / 5) = 40 ∧ loss (1 / 5) (2 / 5) = 182 / 5 ∧
    loss (1 / 2) (2 / 5) = 31 := by
  norm_num [loss]

theorem loss_sub (r e : ℚ) : loss r e - loss 0 e = r * (500 * (9 / 25 - e) + 2) := by unfold loss; ring

theorem loss_lower_iff {r e : ℚ} (hr : 0 < r) : loss r e < loss 0 e ↔ 91 / 250 < e := by
  rw [← sub_neg, loss_sub]
  constructor
  · intro h; by_contra h'; have h'' : e ≤ 91 / 250 := le_of_not_gt h'; nlinarith
  · intro h; nlinarith

theorem minimax_fifth (r : ℚ) :
    182 / 5 ≤ max (loss r (124 / 375)) (loss r (2 / 5)) ∧
    (max (loss r (124 / 375)) (loss r (2 / 5)) = 182 / 5 ↔ r = 1 / 5) := by
  have eL : loss r (124 / 375) = 496 / 15 + 50 / 3 * r := by unfold loss; ring
  have eH : loss r (2 / 5) = 40 - 18 * r := by unfold loss; ring
  rw [eL, eH]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases le_or_gt r (1 / 5) with hr | hr
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  · rcases lt_trichotomy r (1 / 5) with hr | hr | hr
    · have : 182 / 5 < 40 - 18 * r := by linarith
      have := le_max_right (496 / 15 + 50 / 3 * r) (40 - 18 * r); linarith
    · exact hr
    · have : 182 / 5 < 496 / 15 + 50 / 3 * r := by linarith
      have := le_max_left (496 / 15 + 50 / 3 * r) (40 - 18 * r); linarith
  · subst h; norm_num

theorem no_common_rival (r r' : ℚ) (h : loss r' (124 / 375) ≤ loss r (124 / 375) ∧ loss r' (2 / 5) ≤ loss r (2 / 5)) :
    r' = r := by
  obtain ⟨h1, h2⟩ := h
  unfold loss at h1 h2
  linarith

def EU (u : ℚ → ℚ) (r eb en e1 : ℚ) : ℚ :=
  r * eb * u 8 + r * (1 - eb) * u 108 + (r * en + (1 - 2 * r) * e1) * u 10 +
    (r * (1 - en) + (1 - 2 * r) * (1 - e1)) * u 110

theorem L_lower_r_better (u : ℚ → ℚ) (hu : Monotone u) {r r' : ℚ} (h : r ≤ r') :
    EU u r' (54 / 125) (47 / 125) (124 / 375) ≤ EU u r (54 / 125) (47 / 125) (124 / 375) := by
  have a1 := hu (show (8 : ℚ) ≤ 10 by norm_num)
  have a2 := hu (show (10 : ℚ) ≤ 108 by norm_num)
  have a3 := hu (show (108 : ℚ) ≤ 110 by norm_num)
  have hd : 0 ≤ r' - r := by linarith
  have e : EU u r (54 / 125) (47 / 125) (124 / 375) - EU u r' (54 / 125) (47 / 125) (124 / 375)
      = (r' - r) * (162 * (u 10 - u 8) + 55 * (u 110 - u 10) + 213 * (u 110 - u 108)) / 375 := by
    unfold EU; ring
  have : 0 ≤ (r' - r) * (162 * (u 10 - u 8) + 55 * (u 110 - u 10) + 213 * (u 110 - u 108)) :=
    mul_nonneg hd (by linarith)
  linarith

theorem L_strict {r r' : ℚ} (h : r < r') :
    EU id r' (54 / 125) (47 / 125) (124 / 375) < EU id r (54 / 125) (47 / 125) (124 / 375) := by
  unfold EU; simp only [id]; nlinarith

theorem H_split {r r' : ℚ} (h : r < r') :
    EU id r (41 / 125) (34 / 125) (2 / 5) < EU id r' (41 / 125) (34 / 125) (2 / 5) ∧
    EU (fun w => min w 9) r' (41 / 125) (34 / 125) (2 / 5) < EU (fun w => min w 9) r (41 / 125) (34 / 125) (2 / 5) := by
  unfold EU
  simp only [id]
  norm_num [min_def]
  constructor <;> nlinarith

theorem below_ten (r eb en e1 : ℚ) : EU (fun w => if w < 10 then 1 else 0) r eb en e1 = r * eb := by
  unfold EU; norm_num

theorem at_most_ten (r eb en e1 : ℚ) :
    EU (fun w => if w ≤ 10 then 1 else 0) r eb en e1 = r * eb + (r * en + (1 - 2 * r) * e1) := by
  unfold EU; norm_num

theorem guarantee (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (EU (fun w => if w < 10 then 1 else 0) r (54 / 125) (47 / 125) (124 / 375) = 0 ↔ r = 0) ∧
    (EU (fun w => if w < 10 then 1 else 0) r (41 / 125) (34 / 125) (2 / 5) = 0 ↔ r = 0) ∧
    0 < EU (fun w => if w ≤ 10 then 1 else 0) r (54 / 125) (47 / 125) (124 / 375) ∧
    0 < EU (fun w => if w ≤ 10 then 1 else 0) r (41 / 125) (34 / 125) (2 / 5) := by
  rw [below_ten, below_ten, at_most_ten, at_most_ten]
  refine ⟨⟨fun h => by linarith [mul_eq_zero.1 h |>.resolve_right (by norm_num)], fun h => by subst h; ring⟩,
    ⟨fun h => by linarith [mul_eq_zero.1 h |>.resolve_right (by norm_num)], fun h => by subst h; ring⟩,
    by nlinarith, by nlinarith⟩

theorem guarantee_pos (r : ℚ) (hr : 0 < r) :
    0 < EU (fun w => if w < 10 then 1 else 0) r (54 / 125) (47 / 125) (124 / 375) ∧
    0 < EU (fun w => if w < 10 then 1 else 0) r (41 / 125) (34 / 125) (2 / 5) ∧
    EU (fun w => if w < 10 then 1 else 0) 0 (54 / 125) (47 / 125) (124 / 375) = 0 ∧
    EU (fun w => if w < 10 then 1 else 0) 0 (41 / 125) (34 / 125) (2 / 5) = 0 := by
  rw [below_ten, below_ten, below_ten, below_ten]
  refine ⟨by positivity, by positivity, by ring, by ring⟩

end Lex.Panels
