import Lex.WorldsThatEnd

namespace Lex.ThreeGenerations

open Finset Contract BareCounting Catastrophe LongRun Environment

abbrev B := Fin 3 × Bool

abbrev world : World where
  Being := B
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := b.1.val
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨(0, true), trivial⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun _ hb => by simp at hb
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

theorem ends : Ends world 2 := fun b => Nat.lt_succ_iff.1 b.1.isLt

noncomputable abbrev veil : Assemble.Veil world where
  State := Bool
  states := univ
  bad s b := b.2 = s
  some_bad s := ⟨(0, s), rfl⟩
  some_good s := ⟨(0, !s), trivial, by simp⟩
  bad_possible b _ := ⟨⟨b.2, rfl⟩, ⟨!b.2, by simp⟩⟩
  animal_lower _ _ h _ := by simp at h

noncomputable def env (l : Bool) (n : ℕ) : ℝ := if l = true ∨ n = 0 then 1 else 1 / 2

noncomputable def use (l : Bool) (n : ℕ) : ℝ := if l = true then 1 else if n = 0 then 3 / 2 else 1 / 2

theorem use_nonneg (l : Bool) (n : ℕ) : 0 ≤ use l n := by unfold use; split_ifs <;> norm_num

theorem two_at_most {n : ℕ} (g : Finset B) (h : ∀ b ∈ g, (b.1.val : ℕ) = n) : g.card ≤ 2 := by
  have : g.card ≤ (univ : Finset Bool).card := card_le_card_of_injOn (fun b => b.2) (fun _ _ => mem_univ _) fun a ha b hb e =>
    Prod.ext (Fin.ext ((h a ha).trans (h b hb).symm)) e
  simpa using this

noncomputable abbrev con (e u : Bool → ℕ → ℝ) (h1 : ∀ l n, 0 ≤ u l n) (h2 : ∀ l n, 0 ≤ e l n) (h3 : ∀ l n, e l (n + 1) = 2 * e l n - u l n) : Contract world :=
  Assemble.assemble Bool Set.univ veil
    { welfare := fun l _ b => 2 * (u l b.1.val / 2) + e l b.1.val
      suffering := fun _ _ _ => 0
      share := fun l _ b => u l b.1.val / 2
      good := fun _ x e => 2 * x + e
      env := fun l _ _ n => e l n
      use := fun l _ _ n => u l n
      regen := fun _ e => 2 * e
      welfare_eq := fun _ _ _ => (sub_zero _).symm
      good_mono_share := fun _ _ _ _ h => by dsimp only; linarith
      good_mono_env := fun _ _ _ _ h => by dsimp only; linarith
      use_nonneg := fun l _ _ n => h1 l n
      env_nonneg := fun l _ _ n => h2 l n
      env_step := fun l _ _ n => h3 l n
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := fun l _ b => div_nonneg (h1 l _) (by norm_num)
      budget := fun l _ _ n g h => by
        rw [sum_congr rfl fun b hb => by rw [show b.1.val = n from (h b hb).2], sum_const, nsmul_eq_mul]
        have h2 : (g.card : ℝ) ≤ 2 := by exact_mod_cast two_at_most g fun b hb => (h b hb).2
        nlinarith [h1 l n] }

noncomputable abbrev green : Contract world :=
  con env use use_nonneg (fun l n => by unfold env; split_ifs <;> norm_num) fun l n => by
    unfold env use
    cases l <;> by_cases h : n = 0 <;> simp [h] <;> norm_num

theorem members (n : ℕ) (hn : n ≤ 2) : (world.atGen .earth n) = {((⟨n, by omega⟩ : Fin 3), true), (⟨n, by omega⟩, false)} := by
  ext b
  rw [WorldsThatEnd.mem_gen fun _ => rfl, mem_insert, mem_singleton]
  obtain ⟨i, x⟩ := b
  constructor
  · rintro (h : i.val = n)
    subst h
    cases x <;> simp
  · rintro (h | h) <;> exact congrArg (fun b : B => b.1.val) h

theorem weight (n : ℕ) (hn : n ≤ 2) : genWeight green n = 2 := by
  unfold genWeight
  rw [members n hn, sum_pair (by simp)]
  norm_num

theorem tangents : TangentsGen green 1 2 1 1 2 where
  a_nonneg := zero_le_one
  gen_le := fun n x e _ _ => by
    simp only [genWeight, one_mul]
    by_cases hn : n ≤ 2
    · rw [members n hn, sum_pair (by simp), sum_pair (by simp), sum_pair (by simp)]
      linarith
    · have : world.atGen .earth n = ∅ := by
        ext b
        rw [WorldsThatEnd.mem_gen fun _ => rfl]
        have := b.1.isLt
        simp only [notMem_empty, iff_false]
        omega
      rw [this]; simp
  regen_le := fun e _ => by show (2 : ℝ) * e ≤ 2 * 1 + 2 * (e - 1); linarith

theorem sustained_superior : green.Superior true false := by
  have : Nonempty green.State := ⟨true⟩
  refine WorldsThatEnd.lowered_for_good (κ := 2) (δ := 1 / 2) (n0 := 0) (k := 2) two_pos (by norm_num) ends (fun _ => rfl) (fun n hn => weight n hn) tangents
    (fun s n hn => ?_) (fun s n hn _ => ?_) (fun s b => ?_) (by norm_num)
  · show env false n = 1
    simp [env, Nat.le_zero.1 hn]
  · show env false n = 1 - 1 / 2
    have : n ≠ 0 := by omega
    norm_num [env, this]
  · show (2 : ℝ) ≤ 2 * (use true b.1.val / 2) + env true b.1.val
    norm_num [use, env]

noncomputable def env' (l : Bool) (n : ℕ) : ℝ := if l = true ∨ n ≤ 2 then 1 else 0

noncomputable def use' (l : Bool) (n : ℕ) : ℝ := if l = true ∨ n ≤ 1 then 1 else if n = 2 then 2 else 0

noncomputable abbrev last : Contract world :=
  con env' use' (fun l n => by unfold use'; split_ifs <;> norm_num) (fun l n => by unfold env'; split_ifs <;> norm_num) fun l n => by
    unfold env' use'
    rcases l with _ | _
    · rcases lt_trichotomy n 2 with h | rfl | h
      · rw [ite_eq_left (Or.inr (by omega)), ite_eq_left (Or.inr (by omega)), ite_eq_left (Or.inr (by omega))]; norm_num
      · norm_num
      · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by omega)]; norm_num
    · norm_num

theorem used_up_at_the_end : last.Superior false true := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, true, (2, true), ?_⟩
  · show 2 * (use' true b.1.val / 2) + env' true b.1.val ≤ 2 * (use' false b.1.val / 2) + env' false b.1.val
    obtain ⟨i, x⟩ := b
    fin_cases i <;> norm_num [use', env']
  · show 2 * (use' true 2 / 2) + env' true 2 < 2 * (use' false 2 / 2) + env' false 2
    norm_num [use', env']

def after (s : Bool) (b : B) : Bool := s || decide (b.1 ≠ 0)

noncomputable abbrev risky : Contract world :=
  Assemble.assemble Bool Set.univ veil (Assemble.Economy.table (fun l s b => if l = true then 1 / 2 else if after s b then 0 else 1) fun _ _ _ h => absurd trivial h)

noncomputable def q (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

noncomputable def hazard : Hazard risky where
  after := after
  q := q
  uniform := fun b => by
    show ∑ s ∈ univ.filter (fun s : Bool => after s b = true), (1 : ℝ) = q b.1.val * ∑ s : Bool, (1 : ℝ)
    obtain ⟨i, x⟩ := b
    fin_cases i <;> simp [after, q, filter_eq']
  q_mem := fun n => by unfold q; split_ifs <;> norm_num
  inhabited := ⟨true⟩

theorem genW_eq (n : ℕ) (hn : n ≤ 2) : genW risky n = 2 := by
  have : genW risky n = ∑ b ∈ world.atGen .earth n, (1 : ℝ) := by
    unfold genW
    refine sum_congr ?_ fun _ _ => rfl
    ext b
    rw [WorldsThatEnd.mem_gen fun _ => rfl, mem_filter, World.mem_upto]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  rw [this, members n hn, sum_pair (by simp)]
  norm_num

theorem ban_superior : risky.Superior true false := by
  refine WorldsThatEnd.prohibition_from (Z := hazard) (p := 1 / 2) (g := 1) (w := 0) (z := 1 / 2) ends ⟨by norm_num, by norm_num, fun n => ?_⟩ (fun m n _ hn => ?_) (fun s b => ?_) (fun s b => ?_) zero_le_one (by norm_num) ?_ (by norm_num)
  · show 1 - q n ≤ _
    by_cases h : n = 0
    · subst h; norm_num [q]
    · simp only [q, h, ite_false, sub_self]; positivity
  · rw [genW_eq m (by omega), genW_eq n hn]
  · show (if false = true then (1 / 2 : ℝ) else if after s b = true then 0 else 1) = if after s b = true then 0 else 1
    cases h : after s b <;> simp
  · show (if true = true then (1 / 2 : ℝ) else if after s b = true then 0 else 1) = 1 / 2
    exact ite_eq_left rfl
  · unfold exposed
    refine sum_pos (fun n hn => ?_) ⟨0, by simp⟩
    rw [genW_eq n (Nat.lt_succ_iff.1 (mem_range.1 hn))]
    show 0 < 2 * q n
    unfold q; split_ifs <;> norm_num

theorem ban_by_size : risky.Superior true false := by
  have hq : ∀ n, 0 < n → q n = 1 := fun n hn => by unfold q; rw [ite_eq_right (by omega)]
  refine WorldsThatEnd.danger_from (Z := hazard) (n1 := 0) (k := 2) (κ := 2) (m := 1 / 2) (g := 1) (w := 0) (z := 1 / 2) ends (fun s b => ?_) (fun s b => ?_) zero_le_one (by norm_num) ?_ (by norm_num)
    (fun n _ hn => (genW_eq n (by omega)).ge) (fun n hn => ?_) ?_
  · show (if false = true then (1 / 2 : ℝ) else if after s b = true then 0 else 1) = if after s b = true then 0 else 1
    cases h : after s b <;> simp
  · show (if true = true then (1 / 2 : ℝ) else if after s b = true then 0 else 1) = 1 / 2
    exact ite_eq_left rfl
  · unfold exposed
    refine sum_pos (fun n hn => ?_) ⟨0, by simp⟩
    rw [genW_eq n (Nat.lt_succ_iff.1 (mem_range.1 hn))]
    show 0 < 2 * q n
    unfold q; split_ifs <;> norm_num
  · show (1 - q n) * _ ≤ _
    rw [hq n hn]; norm_num
  · unfold Catastrophe.mass
    rw [sum_range_one, genW_eq 0 (by omega)]
    norm_num

noncomputable abbrev loss (P : B → Bool) (g : ℝ) : Contract world :=
  Assemble.assemble Bool Set.univ veil (Assemble.Economy.table (fun l _ b => if l = true then 1 else if P b = true then 1 + g else 0) fun _ _ _ h => absurd trivial h)

theorem groups (P : B → Bool) (g : ℝ) (hg : 0 ≤ g) : Lex.Representation.TwoGroup (loss P g) (fun b => P b = true) false true 1 1 g 1 where
  le := le_rfl
  gain := hg
  loss := one_pos
  law := fun s b => by
    show (if false = true then (1 : ℝ) else if P b = true then 1 + g else 0) = _
    rw [ite_eq_right (by decide)]
    split_ifs <;> norm_num
  alt := fun s b => by
    show (if true = true then (1 : ℝ) else if P b = true then 1 + g else 0) = _
    rw [ite_eq_left rfl, ite_self]

theorem weights (P : B → Bool) (g : ℝ) : Lex.Representation.wIn (loss P g) (fun b => P b = true) 2 = #(univ.filter fun b : B => P b = true) ∧
    Lex.Representation.wOut (loss P g) (fun b => P b = true) 2 = #(univ.filter fun b : B => ¬ P b = true) := by
  have e : world.upto 2 = univ := by ext b; rw [World.mem_upto]; exact iff_of_true (ends b) (mem_univ b)
  have e1 : Lex.Representation.wIn (loss P g) (fun b => P b = true) 2 = ∑ _b ∈ univ.filter (fun b : B => P b = true), (1 : ℝ) := by
    unfold Lex.Representation.wIn
    rw [e]
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  have e2 : Lex.Representation.wOut (loss P g) (fun b => P b = true) 2 = ∑ _b ∈ univ.filter (fun b : B => ¬ P b = true), (1 : ℝ) := by
    unfold Lex.Representation.wOut
    rw [e]
    exact sum_congr (by ext b; simp) fun _ _ => rfl
  rw [e1, e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

def first (b : B) : Bool := decide (b.1 = 0)

def firstTwo (b : B) : Bool := decide (b.1 ≠ 2)

theorem weigh_first (g : ℝ) : Lex.Representation.wIn (loss first g) (fun b => first b = true) 2 = 2 ∧ Lex.Representation.wOut (loss first g) (fun b => first b = true) 2 = 4 := by
  rw [(weights first g).1, (weights first g).2, show #(univ.filter fun b : B => first b = true) = 2 from by decide, show #(univ.filter fun b : B => ¬ first b = true) = 4 from by decide]
  norm_num

theorem lasting_loss : (loss first 2).Superior true false := by
  have : Nonempty (loss first 2).State := ⟨true⟩
  refine (WorldsThatEnd.permanent_loss_iff ends (groups first 2 zero_le_two) ⟨((1, true) : B), by decide⟩).2 ?_
  rw [(weigh_first 2).1, (weigh_first 2).2]; norm_num

theorem lasting_gain : ¬ (loss first 3).Superior true false := by
  have : Nonempty (loss first 3).State := ⟨true⟩
  rw [WorldsThatEnd.permanent_loss_iff ends (groups first 3 zero_le_three) ⟨((1, true) : B), by decide⟩, (weigh_first 3).1, (weigh_first 3).2]
  norm_num

theorem fewer_later : ¬ (loss firstTwo 1).Superior true false := by
  have : Nonempty (loss firstTwo 1).State := ⟨true⟩
  refine WorldsThatEnd.shrinking ends (groups firstTwo 1 zero_le_one) ⟨((2, true) : B), by decide⟩ ?_ le_rfl
  rw [(weights firstTwo 1).1, (weights firstTwo 1).2, show #(univ.filter fun b : B => firstTwo b = true) = 4 from by decide, show #(univ.filter fun b : B => ¬ firstTwo b = true) = 2 from by decide]
  norm_num

theorem no_return : (loss first 1).Superior true false := by
  have e0 : WorldsThatEnd.people (loss first 1) 0 = 2 := by
    show ∑ _b ∈ world.upto 0, (1 : ℝ) = 2
    rw [show world.upto 0 = {(0, true), (0, false)} from by
      ext b
      rw [World.mem_upto]
      show b.1.val ≤ 0 ↔ _
      revert b; decide]
    rw [sum_pair (by decide)]; norm_num
  have e2 : WorldsThatEnd.people (loss first 1) 2 = 6 := by
    show ∑ _b ∈ world.upto 2, (1 : ℝ) = 6
    rw [show world.upto 2 = univ from by ext b; rw [World.mem_upto]; exact iff_of_true (ends b) (mem_univ b), sum_const, show #(univ : Finset B) = 6 from by decide]
    norm_num
  refine WorldsThatEnd.tipping (t := 1) (g := 2) (L := 2) (n0 := 0) ends (by norm_num) (fun s b => ?_) (fun b hb => ?_) (fun b hb => ?_) (by rw [e0, e2]; norm_num)
  · show (1 : ℝ) ≤ if true = true then 1 else if first b = true then 1 + 1 else 0
    rw [ite_eq_left rfl]
  · have h : first b = true := decide_eq_true (Fin.ext (Nat.le_zero.1 hb))
    show ∑ _s : Bool, (1 : ℝ) * ((if false = true then (1 : ℝ) else if first b = true then 1 + 1 else 0) - 1) ≤ 2
    rw [ite_eq_right (by decide), ite_eq_left h]; norm_num
  · have h : ¬ first b = true := fun h => by
      have hb' : 0 < b.1.val := hb
      rw [show b.1 = 0 from of_decide_eq_true h] at hb'; exact absurd hb' (by decide)
    show ∑ _s : Bool, (1 : ℝ) * ((if false = true then (1 : ℝ) else if first b = true then 1 + 1 else 0) - 1) ≤ -2
    rw [ite_eq_right (by decide), ite_eq_right h]; norm_num

def once (s : Bool) (_ : B) : Bool := s

noncomputable abbrev choice : Contract world :=
  Assemble.assemble Bool Set.univ veil (Assemble.Economy.table (fun l s b => if l = true then (if once s b then 0 else 1) else if after s b then 0 else 2) fun _ _ _ h => absurd trivial h)

noncomputable def stays : Hazard choice where
  after := after
  q := q
  uniform := hazard.uniform
  q_mem := hazard.q_mem
  inhabited := ⟨true⟩

noncomputable def ends_soon : Hazard choice where
  after := once
  q := fun _ => 1 / 2
  uniform := fun b => by
    show ∑ s ∈ univ.filter (fun s : Bool => once s b = true), (1 : ℝ) = 1 / 2 * ∑ s : Bool, (1 : ℝ)
    have e : univ.filter (fun s : Bool => once s b = true) = {true} := by
      ext s; rw [mem_filter, mem_singleton]; exact and_iff_right (mem_univ s)
    rw [e, sum_singleton, Fintype.sum_bool]
    norm_num
  q_mem := fun _ => by norm_num
  inhabited := ⟨true⟩

theorem dying_out : choice.Superior true false := by
  have hw : ∀ n, n ≤ 2 → genW choice n = 2 := genW_eq
  refine WorldsThatEnd.dying (Z := stays) (Z' := ends_soon) (gR := 2) (gC := 1) (w := 0) ends (fun s b => ?_) (fun s b => ?_) one_pos one_le_two ?_
  · show (if false = true then (if once s b = true then (0 : ℝ) else 1) else if after s b = true then 0 else 2) = if after s b = true then 0 else 2
    exact ite_eq_right (by decide)
  · show (if true = true then (if once s b = true then (0 : ℝ) else 1) else if after s b = true then 0 else 2) = if once s b = true then 0 else 1
    exact ite_eq_left rfl
  · unfold safe
    rw [sum_range_succ, sum_range_succ, sum_range_one, sum_range_succ, sum_range_succ, sum_range_one, hw 0 (by omega), hw 1 (by omega), hw 2 le_rfl]
    show (2 * (1 - q 0) + 2 * (1 - q 1) + 2 * (1 - q 2)) * (2 - 0) < (2 * (1 - 1 / 2) + 2 * (1 - 1 / 2) + 2 * (1 - 1 / 2)) * (1 - 0)
    norm_num [q]

end Lex.ThreeGenerations
