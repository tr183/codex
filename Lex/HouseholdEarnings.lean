import Lex.LevelRange
import Lex.NydMxiTax

namespace Lex.HouseholdEarnings

open Finset Contract FiniteLots

section Tables

variable {p q a b cL cH yL yH : ℝ}

noncomputable def even (p q a b : ℝ) : ℝ := (p / (4 * a) + q / (4 * b)) / (p + q)

theorem even_budget (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    p * (even p q a b + a * (1 / (2 * a)) ^ 2) + q * (even p q a b + b * (1 / (2 * b)) ^ 2) =
      p * (1 / (2 * a)) + q * (1 / (2 * b)) := by
  unfold even; field_simp; ring

theorem even_record (hp : 0 < p) : even p p 1 (1 / 2) = 3 / 8 := by unfold even; field_simp; norm_num

structure Individual (p q b cL cH yL yH : ℝ) : Prop where
  budget : p * cL + q * cH ≤ p * yL + q * yH
  select : cL - b * yL ^ 2 ≤ cH - b * yH ^ 2

theorem net_le (ha : 0 < a) (y : ℝ) : y - a * y ^ 2 ≤ 1 / (4 * a) := by
  rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (2 * a * y - 1)]

theorem tagged_sup_or_same (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hB : p * cL + q * cH ≤ p * yL + q * yH) :
    Sup univ ![p, q] ![even p q a b, even p q a b] ![cL - a * yL ^ 2, cH - b * yH ^ 2] ∨
      (cL - a * yL ^ 2 = even p q a b ∧ cH - b * yH ^ 2 = even p q a b) := by
  have hE : (p + q) * even p q a b = p * (1 / (4 * a)) + q * (1 / (4 * b)) := by unfold even; field_simp
  have hm : ∑ i, (![p, q] : Fin 2 → ℝ) i * (![cL - a * yL ^ 2, cH - b * yH ^ 2] : Fin 2 → ℝ) i ≤
      ∑ i, (![p, q] : Fin 2 → ℝ) i * (![even p q a b, even p q a b] : Fin 2 → ℝ) i := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_le_mul_of_nonneg_left (net_le ha yL) hp.le, mul_le_mul_of_nonneg_left (net_le hb yH) hq.le]
  rcases sup_or_same (LeakyTransfer.weights_nonneg hp hq)
      (fun i _ j _ hij => absurd hij (by fin_cases i <;> fin_cases j <;> exact lt_irrefl _)) hm with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(h 0 (mem_univ _) (by simpa using hp)).symm, (h 1 (mem_univ _) (by simpa using hq)).symm⟩

theorem tagged_sup (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hab : b < a) (h : Individual p q b cL cH yL yH) :
    Sup univ ![p, q] ![even p q a b, even p q a b] ![cL - a * yL ^ 2, cH - b * yH ^ 2] := by
  have ha := hb.trans hab
  refine (tagged_sup_or_same hp hq ha hb h.budget).resolve_right fun ⟨h1, h2⟩ => ?_
  have hE : (p + q) * even p q a b = p * (1 / (4 * a)) + q * (1 / (4 * b)) := by unfold even; field_simp
  have h3 : (a - b) * yL ^ 2 ≤ 0 := by linarith [h.select]
  have h4 : yL = 0 := by
    have : yL ^ 2 ≤ 0 := by by_contra hc; nlinarith [mul_pos (sub_pos.2 hab) (not_le.1 hc)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left (net_le hb yH) hq.le
  have h6 : 0 < p * (1 / (4 * a)) := by positivity
  have h7 := h.budget
  rw [h4] at h1 h7
  nlinarith

end Tables

section InContract

variable {W : World} {C : Contract W} {p q a b cL cH yL yH : ℝ} {tag l : C.Law}

abbrev Against (C : Contract W) (tag l : C.Law) (p q a b cL cH yL yH : ℝ) : Prop :=
  OnLots C (C.welfare tag) (C.welfare l) univ ![p, q] ![even p q a b, even p q a b]
    ![cL - a * yL ^ 2, cH - b * yH ^ 2]

theorem tagged_superior (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hab : b < a) (h : Individual p q b cL cH yL yH)
    (hg : Against C tag l p q a b cL cH yL yH) : C.Superior tag l :=
  (superior_iff hg).2 (tagged_sup hp hq hb hab h)

theorem individual_not_justified (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hab : b < a) (hf : tag ∈ C.feasible)
    (h : Individual p q b cL cH yL yH) (hg : Against C tag l p q a b cL cH yL yH) : ¬ C.Justified l :=
  fun hj => hj.2 _ hf (tagged_superior hp hq hb hab h hg)

end InContract

namespace Example

open Checks.TwoOffices (world)

structure Sched where
  cL : ℝ
  cH : ℝ
  yL : ℝ
  yH : ℝ
  ok : Individual 3 3 (1 / 2) cL cH yL yH

noncomputable def wS : Option Sched → Fin 3 → Fin 5 → ℝ
  | none, _, b => if b = 0 then 3 / 8 else if b = 1 then 3 / 8 else 1
  | some x, _, b => if b = 0 then x.cL - 1 * x.yL ^ 2 else if b = 1 then x.cH - 1 / 2 * x.yH ^ 2 else 1

noncomputable abbrev cS : Contract world := SmallTable.mk wS

theorem against (x : Sched) : Against cS none (some x) 3 3 1 (1 / 2) x.cL x.cH x.yL x.yH := by
  have e := even_record (p := 3) (by norm_num)
  refine LevelRange.Example.small_lots (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) fun s b h0 h1 => ?_
  · rw [e]; show wS none s 0 = _; simp [wS]
  · rw [e]; show wS none s 1 = _; simp [wS]
  · show wS (some x) s 0 = _; simp [wS]
  · show wS (some x) s 1 = _; simp [wS]
  · show wS none s b = wS (some x) s b; simp [wS, h0, h1]

theorem only_tagged (l : Option Sched) : cS.Justified l ↔ l = none := by
  constructor
  · intro h
    rcases l with _ | x
    · rfl
    · exact absurd h (individual_not_justified (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Set.mem_univ _) x.ok (against x))
  · rintro rfl
    refine ⟨Set.mem_univ _, fun l' _ h => ?_⟩
    rcases l' with _ | x
    · exact superior_irrefl _ h
    · have h1 := (superior_iff (against x).symm).1 h
      exact h1.not_symm (tagged_sup (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.ok)

noncomputable def untaxed : Sched := ⟨1 / 2, 1, 1 / 2, 1, by constructor <;> norm_num⟩

end Example

end Lex.HouseholdEarnings
