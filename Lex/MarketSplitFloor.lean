import Lex.Sustainable
import Lex.CounterMarket
import Lex.Insurance

namespace Lex.MarketSplitFloor

open Contract MinCascade CascadePlain

section Generic

variable {α : Type*}

theorem undom_floor_argmax (Ps : List (α → Prop)) {S : Set α} (g : α → ℝ) {a : α}
    (hc : ∀ Q ∈ Ps, ∀ x ∈ S, ∀ y ∈ S, (Q x ↔ Q y)) (ha : a ∈ S) (hmax : ∀ l ∈ S, l ≠ a → g l < g a) :
    undom (Ps ++ [fun l => g a ≤ g l]) S = {a} := by
  rw [undom_eq_step_of_single Ps _ hc]
  ext l
  simp only [step, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, h | h⟩
    · by_contra hne
      exact absurd h (not_le.2 (hmax l hl hne))
    · exact absurd le_rfl (h a ha)
  · rintro rfl
    exact ⟨ha, Or.inl le_rfl⟩

end Generic

section TwoGroup

theorem twoGroup_first_guarantee {a1A a2A a1B a2B : ℝ} (hB : a2A < a2B) (hfirst : a2B ≤ a1B) :
    min a1A a2A < min a1B a2B ∧ min (min a1A a2A) (min a1B a2B) < min a1B a2B := by
  have h1 : min a1B a2B = a2B := min_eq_right hfirst
  have h2 : min a1A a2A < min a1B a2B := by
    rw [h1]; exact lt_of_le_of_lt (min_le_right _ _) hB
  exact ⟨h2, by rw [min_eq_left h2.le]; exact h2⟩

theorem draw_guarantee_lt_iff (gA gB : ℝ) : min gA gB < gA ↔ gB < gA := by
  constructor
  · intro h; by_contra hn; exact absurd (min_eq_left (not_lt.1 hn)) (ne_of_lt h)
  · intro h; rw [min_eq_right h.le]; exact h

end TwoGroup

section Legacy

def legacyG (w d c r x : ℝ) : ℝ := min (w + d - x - r * (c - x)) (w - r * (c - x))

theorem legacy_part_guarantee {w d c r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hxc : x ≤ c)
    (hne : x ≠ min d c) : legacyG w d c r x < legacyG w d c r (min d c) := by
  unfold legacyG
  rcases le_total d c with hdc | hcd
  · rw [min_eq_left hdc] at hne ⊢
    have e : min (w + d - d - r * (c - d)) (w - r * (c - d)) = w - r * (c - d) := by
      rw [min_eq_left (by linarith)]; ring
    rw [e]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
  · rw [min_eq_right hcd] at hne ⊢
    have e : min (w + d - c - r * (c - c)) (w - r * (c - c)) = w := by
      rw [sub_self, mul_zero, sub_zero, sub_zero, min_eq_right (by linarith)]
    rw [e]
    have hlt : x < c := lt_of_le_of_ne hxc hne
    exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)

theorem legacy_od (Ps : List (ℝ → Prop)) {S : Set ℝ} {w d c r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hS : ∀ x ∈ S, x ≤ c) (h0 : min d c ∈ S) (hc : ∀ Q ∈ Ps, ∀ x ∈ S, ∀ y ∈ S, (Q x ↔ Q y)) :
    undom (Ps ++ [fun x => legacyG w d c r (min d c) ≤ legacyG w d c r x]) S = {min d c} :=
  undom_floor_argmax Ps (legacyG w d c r) hc h0 fun x hx hne =>
    legacy_part_guarantee hr0 hr1 (hS x hx) hne

end Legacy

section Subsidy

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

noncomputable def wSub (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![1, 8, 10] b else ![0, 10, 10] b

noncomputable abbrev subC : Contract world := econS Bool Set.univ wSub

theorem sub_J : {l | subC.Justified l} = ({false, true} : Set Bool) := by
  obtain ⟨h1, h2⟩ := CounterMarket.both_of_split (w := wSub) chooser_id (chooser_min 1)
    (by simp only [Fin.sum_univ_three, wSub, id]; norm_num)
    (by simp only [Fin.sum_univ_three, wSub]; norm_num [min_def])
  ext l; cases l <;> simp [h1, h2]

theorem sub_plain : Plain subC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem sub_vp (l : Bool) : VeiledProtects subC l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wSub l s b)) 0 = 0
  cases l <;> fin_cases b <;> norm_num [wSub]

theorem sub_floor_cap (t : ℝ) : Floor subC t false ↔ t ≤ 0 :=
  floor_iff_of_min (C := subC) (l := false)
    (fun s b => by show (0:ℝ) ≤ wSub false s b; fin_cases b <;> norm_num [wSub]) (0 : Fin 3) (0 : B3)
    (by show wSub false 0 0 = 0; norm_num [wSub]) t

theorem sub_floor_sub (t : ℝ) : Floor subC t true ↔ t ≤ 1 :=
  floor_iff_of_min (C := subC) (l := true)
    (fun s b => by show (1:ℝ) ≤ wSub true s b; fin_cases b <;> norm_num [wSub]) (0 : Fin 3) (0 : B3)
    (by show wSub true 0 0 = 1; norm_num [wSub]) t

theorem sub_cascade (I : Institutions subC) :
    Sustainable.SustainableOn subC {false, true} 1 ∧ subC.Cascade I 1 = {true} ∧
      undom (TieBreaks.tests subC I 1) {false, true} = {true} ∧
      ∀ t, 1 < t → ∀ l ∈ ({false, true} : Set Bool), ¬ Floor subC t l :=
  Sustainable.cascade_pair_band_at_sustainable sub_plain I sub_J (iff_of_true (sub_vp _) (sub_vp _))
    sub_floor_cap sub_floor_sub (by norm_num)

end Subsidy

section Equalize

theorem equalize_unique {u U lam x : ℝ} (hlam : 1 ≤ lam) (hne : x ≠ (U - u) / (1 + lam)) :
    min (u + x) (U - lam * x) < u + (U - u) / (1 + lam) := by
  have hpos : 0 < 1 + lam := by linarith
  set xs := (U - u) / (1 + lam) with hxs
  have e : U - lam * xs = u + xs := by
    rw [hxs]; field_simp; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)

end Equalize

section Procurement

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

noncomputable def wProc (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (if l then (if s = 0 then 0 else 2) else 1) else 3

noncomputable abbrev procC : Contract world := econS Bool Set.univ wProc

theorem proc_J : {l | procC.Justified l} = ({false, true} : Set Bool) := by
  obtain ⟨h1, h2⟩ := CounterMarket.both_of_split (w := wProc) (chooser_min 1) chooser_id
    (by simp only [Fin.sum_univ_three, wProc]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wProc, id]; norm_num)
  ext l; cases l <;> simp [h1, h2]

theorem proc_plain : Plain procC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem proc_vp (l : Bool) : VeiledProtects procC l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wProc l s b)) 0 = 0
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [wProc]

theorem proc_floor_disc (t : ℝ) : Floor procC t true ↔ t ≤ 0 :=
  floor_iff_of_min (C := procC) (l := true)
    (fun s b => by show (0:ℝ) ≤ wProc true s b; fin_cases s <;> fin_cases b <;> norm_num [wProc])
    (0 : Fin 3) (0 : B3) (by show wProc true 0 0 = 0; norm_num [wProc]) t

theorem proc_floor_rules (t : ℝ) : Floor procC t false ↔ t ≤ 1 :=
  floor_iff_of_min (C := procC) (l := false)
    (fun s b => by show (1:ℝ) ≤ wProc false s b; fin_cases s <;> fin_cases b <;> norm_num [wProc])
    (0 : Fin 3) (0 : B3) (by show wProc false 0 0 = 1; norm_num [wProc]) t

theorem proc_cascade (I : Institutions procC) :
    Sustainable.SustainableOn procC {true, false} 1 ∧ procC.Cascade I 1 = {false} ∧
      undom (TieBreaks.tests procC I 1) {true, false} = {false} ∧
      ∀ t, 1 < t → ∀ l ∈ ({true, false} : Set Bool), ¬ Floor procC t l :=
  Sustainable.cascade_pair_band_at_sustainable proc_plain I (by rw [proc_J, Set.pair_comm])
    (iff_of_true (proc_vp _) (proc_vp _)) proc_floor_disc proc_floor_rules (by norm_num)

end Procurement

section Deductible

open Insurance.Models

theorem ded_J : {l | c4b.Justified l} = ({L4.ded, L4.flat} : Set L4) := by
  obtain ⟨-, -, hf, hd, -⟩ := m4b_results
  ext l
  cases l
  · simp [hf]
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
    intro h
    have h1 := h.1
    simp at h1
  · simp [hd]

theorem ded_plain : Plain c4b := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ded_vp (l : L4) : VeiledProtects c4b l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(w4b l s b)) 0 = 0
  cases l <;> simp only [w4b] <;> (try split_ifs) <;> norm_num

theorem ded_floor_flat (t : ℝ) : Floor c4b t L4.flat ↔ t ≤ 4 :=
  floor_iff_of_min (C := c4b) (l := L4.flat) (fun s b => by show (4:ℝ) ≤ w4b L4.flat s b; simp [w4b])
    (0 : Fin 3) (0 : Fin 3) (by show w4b L4.flat 0 0 = 4; simp [w4b]) t

theorem ded_floor_ded (t : ℝ) : Floor c4b t L4.ded ↔ t ≤ 2 :=
  floor_iff_of_min (C := c4b) (l := L4.ded)
    (fun s b => by show (2:ℝ) ≤ w4b L4.ded s b; simp only [w4b]; split_ifs <;> norm_num)
    (0 : Fin 3) (0 : Fin 3) (by show w4b L4.ded 0 0 = 2; simp [w4b]) t

theorem ded_cascade (I : Institutions c4b) :
    Sustainable.SustainableOn c4b {L4.ded, L4.flat} 4 ∧ c4b.Cascade I 4 = {L4.flat} ∧
      undom (TieBreaks.tests c4b I 4) {L4.ded, L4.flat} = {L4.flat} ∧
      ∀ t, 4 < t → ∀ l ∈ ({L4.ded, L4.flat} : Set L4), ¬ Floor c4b t l :=
  Sustainable.cascade_pair_band_at_sustainable ded_plain I ded_J (iff_of_true (ded_vp _) (ded_vp _))
    ded_floor_ded ded_floor_flat (by norm_num)

end Deductible

end Lex.MarketSplitFloor
