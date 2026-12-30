import Lex.StandardsBurdens
import Lex.SmallTable

namespace Lex.FinesInFloor

open Finset

variable {W : World}

open Classical in

structure FineCase (C : Contract W) (R : Type) where
  offender : W.Being
  victim : W.Being
  others : Finset W.Being
  ne : offender ≠ victim
  not_o : offender ∉ others
  not_v : victim ∉ others
  law : R → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  wA : ℝ
  wV : ℝ
  pen : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  o : W.Being → ℝ
  g : W.Being → ℝ
  g_nonneg : ∀ b, 0 ≤ g b
  commits : R → C.State → Prop
  convicted : R → C.State → Prop
  welfare_offender : ∀ r s, C.welfare (law r) s offender = wA - if convicted r s then pen else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim = wV - if commits r s then harm else 0
  welfare_others : ∀ r s, ∀ b ∈ others, C.welfare (law r) s b = o b + if convicted r s then g b else 0
  welfare_rest : ∀ r r' s b, b ≠ offender → b ≠ victim → b ∉ others → C.welfare (law r) s b = C.welfare (law r') s b

namespace FineCase

variable {C : Contract W} {R : Type} (D : FineCase C R)

open Classical in

noncomputable def pConv (r : R) : ℝ := ∑ s ∈ C.states, if D.convicted r s then C.prob s else 0
open Classical in
noncomputable def pCommit (r : R) : ℝ := ∑ s ∈ C.states, if D.commits r s then C.prob s else 0

noncomputable def lossA (φ : ℝ → ℝ) : ℝ := φ D.wA - φ (D.wA - D.pen)
noncomputable def lossV (φ : ℝ → ℝ) : ℝ := φ D.wV - φ (D.wV - D.harm)
noncomputable def gain (φ : ℝ → ℝ) : ℝ := ∑ b ∈ D.others, C.chance b * (φ (D.o b + D.g b) - φ (D.o b))

open Classical in
theorem outside (r r' : R) : ∀ s b, b ∉ insert D.offender (insert D.victim D.others) → C.welfare (D.law r) s b = C.welfare (D.law r') s b := by
  intro s b hb
  simp only [mem_insert, not_or] at hb
  exact D.welfare_rest r r' s b hb.1 hb.2.1 hb.2.2

open Classical in

theorem delta_eq (φ : ℝ → ℝ) (r r' : R) :
    Contract.delta C (insert D.offender (insert D.victim D.others)) φ (D.law r) (D.law r') =
      C.chance D.victim * D.lossV φ * (D.pCommit r' - D.pCommit r) - (C.chance D.offender * D.lossA φ - D.gain φ) * (D.pConv r - D.pConv r') := by
  have e1 : D.pCommit r' - D.pCommit r = ∑ s ∈ C.states, ((if D.commits r' s then C.prob s else 0) - if D.commits r s then C.prob s else 0) := by
    unfold pCommit; rw [sum_sub_distrib]
  have e2 : D.pConv r - D.pConv r' = ∑ s ∈ C.states, ((if D.convicted r s then C.prob s else 0) - if D.convicted r' s then C.prob s else 0) := by
    unfold pConv; rw [sum_sub_distrib]
  rw [e1, e2, mul_sum, mul_sum, ← sum_sub_distrib]
  unfold Contract.delta
  refine sum_congr rfl fun s _ => ?_
  have hno : D.offender ∉ insert D.victim D.others := by simp [D.ne, D.not_o]
  rw [sum_insert hno, sum_insert D.not_v, D.welfare_offender, D.welfare_offender, D.welfare_victim, D.welfare_victim]
  have e3 : ∑ b ∈ D.others, C.prob s * C.chance b * (φ (C.welfare (D.law r) s b) - φ (C.welfare (D.law r') s b)) =
      D.gain φ * ((if D.convicted r s then C.prob s else 0) - if D.convicted r' s then C.prob s else 0) := by
    unfold gain
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [D.welfare_others r s b hb, D.welfare_others r' s b hb]
    by_cases h1 : D.convicted r s <;> by_cases h2 : D.convicted r' s <;> simp [h1, h2] <;> ring
  rw [e3]
  unfold lossA lossV
  by_cases h1 : D.convicted r s <;> by_cases h2 : D.convicted r' s <;> by_cases h3 : D.commits r s <;>
    by_cases h4 : D.commits r' s <;> simp [h1, h2, h3, h4] <;> ring

structure Placed : Prop where
  start : D.wA ≤ D.wV
  finish : D.wA - D.pen ≤ D.wV - D.harm
  before : ∀ b ∈ D.others, D.wA - D.pen ≤ D.o b
  after : ∀ b ∈ D.others, D.wA ≤ D.o b + D.g b
  noMore : ∑ b ∈ D.others, C.chance b * D.g b ≤ C.chance D.offender * D.pen

theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ D.lossA φ := sub_nonneg.2 (hφ.1 (by linarith [D.pen_pos]))

theorem lossV_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ D.lossV φ := sub_nonneg.2 (hφ.1 (by linarith [D.harm_pos]))

theorem lossA_id : D.lossA id = D.pen := by simp [lossA]

theorem lossV_id : D.lossV id = D.harm := by simp [lossV]

theorem gain_id : D.gain id = ∑ b ∈ D.others, C.chance b * D.g b := by simp [gain]

theorem gain_le (h : D.Placed) {φ : ℝ → ℝ} (hφ : Chooser φ) : D.pen * D.gain φ ≤ D.gain id * D.lossA φ := by
  rw [gain_id, gain, mul_sum, sum_mul]
  refine sum_le_sum fun b hb => ?_
  have hs := Chooser.secant_le' hφ (x₁ := D.wA - D.pen) (y₁ := D.wA) (x₂ := D.o b) (y₂ := D.o b + D.g b)
    (by linarith [D.pen_pos]) (by linarith [D.g_nonneg b]) (h.before b hb) (h.after b hb)
  have hs' : D.pen * (φ (D.o b + D.g b) - φ (D.o b)) ≤ D.g b * D.lossA φ := by unfold lossA; linarith
  have := mul_le_mul_of_nonneg_left hs' (C.chance_pos b).le
  linarith

theorem floor_fines (h : D.Placed) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.victim * D.harm * (D.pCommit r' - D.pCommit r) < (C.chance D.offender * D.pen - ∑ b ∈ D.others, C.chance b * D.g b) * (D.pConv r - D.pConv r')) :
    C.Superior (D.law r') (D.law r) := by
  classical
  have hχV := C.chance_pos D.victim
  have hΔ : 0 ≤ D.pConv r - D.pConv r' := sub_nonneg.2 hc
  rw [← D.gain_id] at hu
  refine Contract.superior_of_delta _ (D.outside r' r) (fun φ hφ => ?_) ?_
  · rw [delta_eq]
    have hch : D.pen * D.lossV φ ≤ D.harm * D.lossA φ := DueProcess.chord_le hφ D.pen_pos D.harm_pos h.finish h.start
    have hLA := D.lossA_nonneg hφ
    have hLV := D.lossV_nonneg hφ
    have hG := D.gain_le h hφ
    refine le_of_mul_le_mul_left ?_ D.pen_pos
    have a1 : (C.chance D.offender * D.pen - D.gain id) * D.lossA φ * (D.pConv r - D.pConv r') ≤
        D.pen * ((C.chance D.offender * D.lossA φ - D.gain φ) * (D.pConv r - D.pConv r')) := by
      have : (C.chance D.offender * D.pen - D.gain id) * D.lossA φ ≤ D.pen * (C.chance D.offender * D.lossA φ - D.gain φ) := by linarith
      have := mul_le_mul_of_nonneg_right this hΔ
      linarith
    have a2 : D.pen * (C.chance D.victim * D.lossV φ * (D.pCommit r' - D.pCommit r)) ≤
        (C.chance D.offender * D.pen - D.gain id) * D.lossA φ * (D.pConv r - D.pConv r') := by
      rcases le_or_gt (D.pCommit r' - D.pCommit r) 0 with hK | hK
      ·
        have h1 : D.pen * (C.chance D.victim * D.lossV φ * (D.pCommit r' - D.pCommit r)) ≤
            C.chance D.victim * (D.pCommit r' - D.pCommit r) * 0 := by
          rw [mul_zero]
          exact mul_nonpos_of_nonneg_of_nonpos D.pen_pos.le (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hχV.le hLV) hK)
        have h2 : 0 ≤ (C.chance D.offender * D.pen - D.gain id) * D.lossA φ * (D.pConv r - D.pConv r') :=
          mul_nonneg (mul_nonneg (by rw [gain_id]; exact sub_nonneg.2 h.noMore) hLA) hΔ
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg hχV.le hK.le)
        have h2 := mul_le_mul_of_nonneg_left hu.le hLA
        nlinarith
    linarith
  · rw [delta_eq, lossA_id, lossV_id]
    linarith

theorem not_justified (h : D.Placed) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.victim * D.harm * (D.pCommit r' - D.pCommit r) < (C.chance D.offender * D.pen - ∑ b ∈ D.others, C.chance b * D.g b) * (D.pConv r - D.pConv r')) :
    ¬ C.Justified (D.law r) := fun hJ => hJ.2 _ (D.law_feasible r') (D.floor_fines h hc hu)

end FineCase

open Lex.Checks.TwoOffices (world)

def tab (o : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 10 - (if l = true ∧ s ≠ 2 then 4 else 0)
  else if b = 1 then 10 - (if s = 0 ∨ (s = 2 ∧ l = false) then 3 else 0)
  else if b = 2 ∨ b = 3 then o + (if l = true ∧ s ≠ 2 then 1 else 0) else 10

noncomputable abbrev K (o : ℝ) : Contract world := SmallTable.mk (tab o)

def caseOf (o : ℝ) : FineCase (K o) Bool where
  offender := (0 : Fin 5)
  victim := (1 : Fin 5)
  others := ({2, 3} : Finset (Fin 5))
  ne := by decide
  not_o := by decide
  not_v := by decide
  law := id
  law_feasible _ := Set.mem_univ _
  wA := 10
  wV := 10
  pen := 4
  harm := 3
  pen_pos := by norm_num
  harm_pos := by norm_num
  o _ := o
  g _ := 1
  g_nonneg _ := zero_le_one
  commits l s := s = 0 ∨ (s = (2 : Fin 3) ∧ l = false)
  convicted l s := l = true ∧ s ≠ (2 : Fin 3)
  welfare_offender l s := by show tab o l s 0 = _; simp only [tab, ite_true]; congr
  welfare_victim l s := by show tab o l s 1 = _; simp only [tab, one_ne_zero, ite_false, ite_true]; congr
  welfare_others l s b hb := by
    change Fin 5 at b
    have h : b = 2 ∨ b = 3 := by simpa using hb
    show tab o l s b = _
    rcases h with rfl | rfl <;> simp [tab]
  welfare_rest l l' s b h0 h1 h2 := by
    change Fin 5 at b
    have h : b = 4 := by fin_cases b <;> simp_all
    subst h; rfl

theorem rich_recipients : (K 10).Superior false true := by
  classical
  have c1 : ∀ l, (caseOf 10).pConv l = ∑ s : Fin 3, if l = true ∧ s ≠ 2 then (1 : ℝ) else 0 := fun l => by
    refine sum_congr rfl fun s _ => ?_
    congr
  have c2 : ∀ l, (caseOf 10).pCommit l = ∑ s : Fin 3, if s = 0 ∨ (s = 2 ∧ l = false) then (1 : ℝ) else 0 := fun l => by
    refine sum_congr rfl fun s _ => ?_
    congr
  have hP : (caseOf 10).Placed := by
    refine ⟨le_rfl, ?_, fun b _ => ?_, fun b _ => ?_, ?_⟩
    · show (10 : ℝ) - 4 ≤ 10 - 3; norm_num
    · show (10 : ℝ) - 4 ≤ 10; norm_num
    · show (10 : ℝ) ≤ 10 + 1; norm_num
    · show ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 ≤ 1 * 4
      norm_num
  refine (caseOf 10).floor_fines hP (r := true) (r' := false) ?_ ?_
  · rw [c1, c1, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · rw [c1, c1, c2, c2]
    show (1 : ℝ) * 3 * _ < (1 * 4 - ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1) * _
    simp only [Fin.sum_univ_three]
    norm_num

theorem poor_recipients : ¬ (K 0).Superior false true ∧ ¬ (K 0).Superior true false := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h.1).exists
    have := hT (fun x => min x 5) (chooser_min 5)
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp only [Fin.sum_univ_three, Fin.sum_univ_five] at this
    norm_num [tab] at this
  · intro h
    obtain ⟨T, hT⟩ := (h.1).exists
    have := hT id chooser_id
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp only [Fin.sum_univ_three, Fin.sum_univ_five] at this
    norm_num [tab] at this

end Lex.FinesInFloor
