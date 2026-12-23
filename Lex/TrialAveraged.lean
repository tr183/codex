import Lex.ThresholdAtoms
import Lex.CoreOD

namespace Lex.TrialAveraged

open AlikeReading (RightsTestR)
open Finset DueProcess ThresholdPolicies ThresholdAtoms
open Contract (SuperiorP PrefersP Floor SufferingTest FreedomTest RightsTest negS)

section Value

variable {q : Fin 2 × Fin 2 → ℝ} (hq : ∀ s, 0 < q s)

noncomputable abbrev K (hq : ∀ s, 0 < q s) : Contract world :=
  con q hq (aS := 1) (pen := 1) (vS := 0) (harm := 2) zero_le_one zero_le_one le_rfl zero_le_two

def everyone : world.Being → Prop := fun _ => True

theorem conduct_iff (s s' : (K hq).State) : (K hq).conduct s' = (K hq).conduct s ↔ s'.1 = s.1 := by
  obtain ⟨k, e⟩ := s
  obtain ⟨k', e'⟩ := s'
  constructor
  · intro h
    have h0 := (Contract.bad_iff_of_conduct h (0 : Fin 3))
    have h2 := (Contract.bad_iff_of_conduct h (2 : Fin 3))
    change (linM 0 = k' ↔ linM 0 = k) at h0
    change (linM 2 = k' ↔ linM 2 = k) at h2
    fin_cases k <;> fin_cases k' <;> simp_all [linM]
  · intro h
    refine Contract.conduct_eq_of_bad fun a => ?_
    change (linM a = k' ↔ linM a = k)
    simp only at h
    rw [h]

theorem mean_eq (w : (K hq).State → world.Being → ℝ) (s : (K hq).State) (b : world.Being) :
    (K hq).conductPart w s b = (q (s.1, 0) * w (s.1, 0) b + q (s.1, 1) * w (s.1, 1) b) / (q (s.1, 0) + q (s.1, 1)) := by
  have hf : (K hq).conductClass s = ({(s.1, 0), (s.1, 1)} : Finset (Fin 2 × Fin 2)) := by
    ext ⟨k, e⟩
    refine Contract.mem_conductClass.trans ((conduct_iff hq _ _).trans ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      fin_cases e
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hne : ((s.1, 0) : Fin 2 × Fin 2) ≠ (s.1, 1) := by simp
  rw [Contract.conductPart_eq]
  unfold Contract.classSum Contract.classWeight
  rw [hf]
  have e1 := Finset.sum_pair (f := fun x : Fin 2 × Fin 2 => q x * w x b) hne
  have e2 := Finset.sum_pair (f := fun x : Fin 2 × Fin 2 => q x) hne
  exact congrArg₂ (· / ·) e1 e2

noncomputable def conv (q : Fin 2 × Fin 2 → ℝ) (r : Finset (Fin 2)) (k : Fin 2) : ℝ :=
  ((if (0 : Fin 2) ∈ r then q (k, 0) else 0) + if (1 : Fin 2) ∈ r then q (k, 1) else 0) / (q (k, 0) + q (k, 1))

theorem value_formula (T : ℕ) (φ : ℝ → ℝ) (r : Finset (Fin 2)) :
    (K hq).valueAPG everyone T φ r =
      (q (0, 0) + q (0, 1)) * (1 / 2 * φ (-1 - conv q r 0) + φ (-2 * (1 - conv q r 0))) +
      (q (1, 0) + q (1, 1)) * (1 / 2 * φ (-1 - conv q r 1) + φ 0) +
      1 / 2 * φ 0 * (q (0, 0) + q (0, 1) + q (1, 0) + q (1, 1)) := by
  have h0 : q (0, 0) + q (0, 1) ≠ 0 := (add_pos (hq _) (hq _)).ne'
  have h1 : q (1, 0) + q (1, 1) ≠ 0 := (add_pos (hq _) (hq _)).ne'
  have hu : world.upto T = Finset.univ := by
    ext b; exact iff_of_true (world.mem_upto.2 (Nat.zero_le T)) (Finset.mem_univ _)
  have key : (K hq).valueAPG everyone T φ r =
      ∑ s : Fin 2 × Fin 2, ∑ b : Fin 3, q s * chanceM b *
        φ ((q (s.1, 0) * -σM 1 1 0 2 r (s.1, 0) b + q (s.1, 1) * -σM 1 1 0 2 r (s.1, 1) b) /
          (q (s.1, 0) + q (s.1, 1))) := by
    unfold Contract.valueAPG Contract.valueP Contract.apgProfile
    rw [hu]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ite_eq_left (show everyone b from trivial), mean_eq]
  rw [key, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  have a0 : ∀ k, (q (k, 0) * -σM 1 1 0 2 r (k, 0) 0 + q (k, 1) * -σM 1 1 0 2 r (k, 1) 0) / (q (k, 0) + q (k, 1)) =
      -1 - conv q r k := by
    intro k
    have hk : q (k, 0) + q (k, 1) ≠ 0 := (add_pos (hq _) (hq _)).ne'
    unfold conv σM
    field_simp
    split_ifs <;> simp_all <;> ring
  have a1 : ∀ k, (q (k, 0) * -σM 1 1 0 2 r (k, 0) 1 + q (k, 1) * -σM 1 1 0 2 r (k, 1) 1) / (q (k, 0) + q (k, 1)) =
      0 := by
    intro k; simp [σM]
  have a2 : (q (0, 0) * -σM 1 1 0 2 r (0, 0) 2 + q (0, 1) * -σM 1 1 0 2 r (0, 1) 2) / (q (0, 0) + q (0, 1)) =
      -2 * (1 - conv q r 0) := by
    unfold conv σM
    field_simp
    split_ifs <;> simp_all <;> ring
  have a3 : (q (1, 0) * -σM 1 1 0 2 r (1, 0) 2 + q (1, 1) * -σM 1 1 0 2 r (1, 1) 2) / (q (1, 0) + q (1, 1)) =
      0 := by
    simp [σM]
  simp only [a0, a1, a2, a3]
  have c0 : chanceM 0 = 1 / 2 := rfl
  have c1 : chanceM 1 = 1 / 2 := rfl
  have c2 : chanceM 2 = 1 := rfl
  rw [c0, c1, c2]
  ring

theorem superior_of {r r' : Finset (Fin 2)}
    (h : ∀ φ, Chooser φ → (K hq).valueAPG everyone 0 φ r' ≤ (K hq).valueAPG everyone 0 φ r)
    {ψ : ℝ → ℝ} (hψ : Chooser ψ) (hs : (K hq).valueAPG everyone 0 ψ r' < (K hq).valueAPG everyone 0 ψ r) :
    (K hq).SuperiorAPG everyone r r' := by
  have e : ∀ T φ (x : Finset (Fin 2)), (K hq).valueAPG everyone T φ x = (K hq).valueAPG everyone 0 φ x :=
    fun T φ x => by rw [value_formula, value_formula]
  exact ⟨Filter.Eventually.of_forall fun T φ hφ => by rw [e T φ r, e T φ r']; exact h φ hφ,
    ψ, hψ, Filter.Eventually.of_forall fun T => by rw [e T ψ r, e T ψ r']; exact hs⟩

theorem not_superior_of {r r' : Finset (Fin 2)} {ψ : ℝ → ℝ} (hψ : Chooser ψ)
    (hs : (K hq).valueAPG everyone 0 ψ r' < (K hq).valueAPG everyone 0 ψ r) :
    ¬ (K hq).SuperiorAPG everyone r' r := by
  rintro ⟨h, -⟩
  obtain ⟨T, hT⟩ := h.exists
  have := hT ψ hψ
  rw [value_formula] at this hs
  rw [value_formula] at this hs
  linarith

theorem floor_iff (r : Finset (Fin 2)) (t : ℝ) : Floor (K hq) t r ↔ t ≤ -2 := by
  have ew : ∀ s b, (K hq).welfare r s b = -σM 1 1 0 2 r s b := fun _ _ => rfl
  constructor
  · intro h
    by_cases h0 : (0 : Fin 2) ∈ r
    · have := h ((0 : Fin 2), (0 : Fin 2)) (0 : Fin 3)
      rw [ew] at this
      simp [σM, h0] at this
      linarith
    · have := h ((0 : Fin 2), (0 : Fin 2)) (2 : Fin 3)
      rw [ew] at this
      simp [σM, h0] at this
      linarith
  · intro ht s b
    rw [ew]
    unfold σM
    split_ifs <;> linarith

theorem order_all (A : ((K hq).State → world.Being → ℝ) → (K hq).State → world.Being → ℝ)
    (compt : (K hq).State → world.Being → Prop) (t : ℝ) {S : Set (K hq).Law}
    (hS : ∀ l ∈ S, ∀ l' ∈ S, ¬ SuperiorP (K hq) (A ((K hq).welfare l')) (A ((K hq).welfare l))) :
    (K hq).OrderOfDecision A S compt t = S := by
  have hneg : ∀ l, negS (K hq) l = (K hq).welfare l := fun _ => rfl
  ext l
  refine ⟨fun h => h.1, fun hl => ⟨hl, ?_⟩⟩
  rintro l' - ⟨-, P, hP, hf, hn⟩
  simp only [Contract.odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · refine hn fun m hm hsup => absurd hsup ?_
    rw [hneg, hneg]
    exact hS l hl m hm
  · exact hn (Contract.freedomTest_of_free _ fun _ _ => trivial)
  · exact hn (AlikeReading.rightsTestR_of_same_holds fun _ _ _ _ _ => iff_of_true trivial trivial)
  · exact hn ((floor_iff hq l t).2 ((floor_iff hq l' t).1 hf))

end Value

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) (a b l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (1 - l) * φ a + l * φ b ≤ φ ((1 - l) * a + l * b) := by
  have h := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : (0 : ℝ) ≤ 1 - l) h0 (by ring)
  simpa only [smul_eq_mul] using h

theorem q₁_vals : q₁ (0, 0) = 1 / 20 ∧ q₁ (0, 1) = 1 / 4 ∧ q₁ (1, 0) = 9 / 20 ∧ q₁ (1, 1) = 1 / 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem q₃_vals : q₃ (0, 0) = 1 / 20 ∧ q₃ (0, 1) = 49 / 200 ∧ q₃ (1, 0) = 9 / 20 ∧ q₃ (1, 1) = 51 / 200 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem val₁ (φ : ℝ → ℝ) :
    CM.valueAPG everyone 0 φ (∅ : Finset (Fin 2)) = 3 / 10 * (1 / 2 * φ (-1) + φ (-2)) + 7 / 20 * φ (-1) + 6 / 5 * φ 0 ∧
    CM.valueAPG everyone 0 φ ({0} : Finset (Fin 2)) =
      3 / 10 * (1 / 2 * φ (-7 / 6) + φ (-5 / 3)) + 7 / 20 * φ (-23 / 14) + 6 / 5 * φ 0 ∧
    CM.valueAPG everyone 0 φ ({1} : Finset (Fin 2)) =
      3 / 10 * (1 / 2 * φ (-11 / 6) + φ (-1 / 3)) + 7 / 20 * φ (-19 / 14) + 6 / 5 * φ 0 ∧
    CM.valueAPG everyone 0 φ (univ : Finset (Fin 2)) =
      3 / 10 * (1 / 2 * φ (-2) + φ 0) + 7 / 20 * φ (-2) + 6 / 5 * φ 0 := by
  obtain ⟨a, b, c, d⟩ := q₁_vals
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [value_formula] <;> simp only [conv, a, b, c, d] <;> norm_num <;> ring

theorem val₃ (φ : ℝ → ℝ) :
    CM₃.valueAPG everyone 0 φ (∅ : Finset (Fin 2)) =
      59 / 200 * (1 / 2 * φ (-1) + φ (-2)) + 141 / 400 * φ (-1) + 241 / 200 * φ 0 ∧
    CM₃.valueAPG everyone 0 φ ({0} : Finset (Fin 2)) =
      59 / 200 * (1 / 2 * φ (-69 / 59) + φ (-98 / 59)) + 141 / 400 * φ (-77 / 47) + 241 / 200 * φ 0 ∧
    CM₃.valueAPG everyone 0 φ ({1} : Finset (Fin 2)) =
      59 / 200 * (1 / 2 * φ (-108 / 59) + φ (-20 / 59)) + 141 / 400 * φ (-64 / 47) + 241 / 200 * φ 0 ∧
    CM₃.valueAPG everyone 0 φ (univ : Finset (Fin 2)) =
      59 / 200 * (1 / 2 * φ (-2) + φ 0) + 141 / 400 * φ (-2) + 241 / 200 * φ 0 := by
  obtain ⟨a, b, c, d⟩ := q₃_vals
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [value_formula] <;> simp only [conv, a, b, c, d] <;> norm_num <;> ring

theorem justifiedAPG_iff (r : Finset (Fin 2)) : CM.JustifiedAPG everyone r ↔ r = {0} ∨ r = {1} := by
  constructor
  · intro hj
    rcases rules_four r with rfl | rfl | rfl | rfl
    · refine absurd (superior_of q₁_pos (r := {1}) (r' := ∅) (fun φ hφ => ?_) chooser_id ?_)
        (hj.2 _ (Set.mem_univ _))
      · rw [(val₁ φ).1, (val₁ φ).2.2.1]
        have h1 := chord hφ (-1) (-2) (5 / 6) (by norm_num) (by norm_num)
        have h2 := chord hφ (-1) (-2) (5 / 14) (by norm_num) (by norm_num)
        have h3 := hφ.1 (by norm_num : (-1 : ℝ) ≤ -1 / 3)
        have h4 := hφ.1 (by norm_num : (-2 : ℝ) ≤ -1)
        norm_num at h1 h2
        linarith
      · rw [(val₁ id).1, (val₁ id).2.2.1]; norm_num
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine absurd (superior_of q₁_pos (r := {1}) (r' := univ) (fun φ hφ => ?_) chooser_id ?_)
        (hj.2 _ (Set.mem_univ _))
      · rw [(val₁ φ).2.2.1, (val₁ φ).2.2.2]
        have h1 := hφ.1 (by norm_num : (-2 : ℝ) ≤ -11 / 6)
        have h2 := chord hφ (-2) (0) (9 / 28) (by norm_num) (by norm_num)
        have h3 := chord hφ (-2) (0) (5 / 6) (by norm_num) (by norm_num)
        have h4 := hφ.1 (by norm_num : (-2 : ℝ) ≤ 0)
        norm_num at h2 h3
        linarith
      · rw [(val₁ id).2.2.1, (val₁ id).2.2.2]; norm_num
  · rintro (rfl | rfl)
    · refine ⟨Set.mem_univ _, fun r' _ => ?_⟩
      rcases rules_four r' with rfl | rfl | rfl | rfl
      · refine not_superior_of q₁_pos (chooser_min (-5 / 3)) ?_
        rw [(val₁ _).1, (val₁ _).2.1]; norm_num [min_def]
      · exact CoreOD.superiorP_irrefl _
      · refine not_superior_of q₁_pos (chooser_min (-5 / 3)) ?_
        rw [(val₁ _).2.1, (val₁ _).2.2.1]; norm_num [min_def]
      · refine not_superior_of q₁_pos (chooser_min (-5 / 3)) ?_
        rw [(val₁ _).2.1, (val₁ _).2.2.2]; norm_num [min_def]
    · refine ⟨Set.mem_univ _, fun r' _ => ?_⟩
      rcases rules_four r' with rfl | rfl | rfl | rfl
      · refine not_superior_of q₁_pos chooser_id ?_
        rw [(val₁ _).1, (val₁ _).2.2.1]; norm_num
      · refine not_superior_of q₁_pos chooser_id ?_
        rw [(val₁ _).2.1, (val₁ _).2.2.1]; norm_num
      · exact CoreOD.superiorP_irrefl _
      · refine not_superior_of q₁_pos chooser_id ?_
        rw [(val₁ _).2.2.1, (val₁ _).2.2.2]; norm_num

theorem justifiedAPG₃_iff (r : Finset (Fin 2)) : CM₃.JustifiedAPG everyone r ↔ r = {0} ∨ r = {1} := by
  constructor
  · intro hj
    rcases rules_four r with rfl | rfl | rfl | rfl
    · refine absurd (superior_of q₃_pos (r := {1}) (r' := ∅) (fun φ hφ => ?_) chooser_id ?_)
        (hj.2 _ (Set.mem_univ _))
      · rw [(val₃ φ).1, (val₃ φ).2.2.1]
        have h1 := chord hφ (-1) (-2) (49 / 59) (by norm_num) (by norm_num)
        have h2 := chord hφ (-1) (-2) (17 / 47) (by norm_num) (by norm_num)
        have h3 := hφ.1 (by norm_num : (-1 : ℝ) ≤ -20 / 59)
        have h4 := hφ.1 (by norm_num : (-2 : ℝ) ≤ -1)
        norm_num at h1 h2
        linarith
      · rw [(val₃ id).1, (val₃ id).2.2.1]; norm_num
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine absurd (superior_of q₃_pos (r := {1}) (r' := univ) (fun φ hφ => ?_) chooser_id ?_)
        (hj.2 _ (Set.mem_univ _))
      · rw [(val₃ φ).2.2.1, (val₃ φ).2.2.2]
        have h1 := hφ.1 (by norm_num : (-2 : ℝ) ≤ -108 / 59)
        have h2 := chord hφ (-2) (0) (15 / 47) (by norm_num) (by norm_num)
        have h3 := chord hφ (-2) (0) (49 / 59) (by norm_num) (by norm_num)
        have h4 := hφ.1 (by norm_num : (-2 : ℝ) ≤ 0)
        norm_num at h2 h3
        linarith
      · rw [(val₃ id).2.2.1, (val₃ id).2.2.2]; norm_num
  · rintro (rfl | rfl)
    · refine ⟨Set.mem_univ _, fun r' _ => ?_⟩
      rcases rules_four r' with rfl | rfl | rfl | rfl
      · refine not_superior_of q₃_pos (chooser_min (-98 / 59)) ?_
        rw [(val₃ _).1, (val₃ _).2.1]; norm_num [min_def]
      · exact CoreOD.superiorP_irrefl _
      · refine not_superior_of q₃_pos (chooser_min (-98 / 59)) ?_
        rw [(val₃ _).2.1, (val₃ _).2.2.1]; norm_num [min_def]
      · refine not_superior_of q₃_pos (chooser_min (-98 / 59)) ?_
        rw [(val₃ _).2.1, (val₃ _).2.2.2]; norm_num [min_def]
    · refine ⟨Set.mem_univ _, fun r' _ => ?_⟩
      rcases rules_four r' with rfl | rfl | rfl | rfl
      · refine not_superior_of q₃_pos chooser_id ?_
        rw [(val₃ _).1, (val₃ _).2.2.1]; norm_num
      · refine not_superior_of q₃_pos chooser_id ?_
        rw [(val₃ _).2.1, (val₃ _).2.2.1]; norm_num
      · exact CoreOD.superiorP_irrefl _
      · refine not_superior_of q₃_pos chooser_id ?_
        rw [(val₃ _).2.2.1, (val₃ _).2.2.2]; norm_num

theorem below_floor_justified : TM.Severe ∧ CM.JustifiedAPG everyone (TM.law {0}) ∧
    ¬ CM.Justified (TM.law {0}) ∧ TM.post 0 < TM.tOf id ∧ TM.post 0 < TM.pG 0 + TM.pG 1 := by
  refine ⟨⟨levels.1, levels.2.le⟩, (justifiedAPG_iff _).2 (Or.inl rfl), fun h => ?_, ?_, ?_⟩
  · exact absurd ((justified_iff _).1 h) (by decide)
  · rw [post_zero, tOf_id]; norm_num
  · rw [post_zero, prior]; norm_num

theorem ruleAt₃_eq_one_iff (t : ℝ) : TM₃.ruleAt t = {1} ↔ 1 / 10 ≤ t ∧ t < 49 / 100 := by
  have h0 : (0 : Fin 2) ∈ TM₃.ruleAt t ↔ t < 1 / 10 := by simp [DueProcess.Trial.ruleAt, post₃.1]
  have h1 : (1 : Fin 2) ∈ TM₃.ruleAt t ↔ t < 49 / 100 := by simp [DueProcess.Trial.ruleAt, post₃.2]
  constructor
  · intro h
    have a0 : (0 : Fin 2) ∉ TM₃.ruleAt t := by rw [h]; decide
    have a1 : (1 : Fin 2) ∈ TM₃.ruleAt t := by rw [h]; decide
    exact ⟨not_lt.1 fun h' => a0 (h0.2 h'), h1.1 a1⟩
  · rintro ⟨ha, hb⟩
    ext e
    fin_cases e
    · exact iff_of_false (fun h => absurd (h0.1 h) (not_lt.2 ha)) (by decide)
    · exact iff_of_true (h1.2 hb) (by decide)

theorem ruleAt₃_ne_zero (t : ℝ) : TM₃.ruleAt t ≠ {0} := by
  intro h
  have h0 : (0 : Fin 2) ∈ TM₃.ruleAt t ↔ t < 1 / 10 := by simp [DueProcess.Trial.ruleAt, post₃.1]
  have h1 : (1 : Fin 2) ∈ TM₃.ruleAt t ↔ t < 49 / 100 := by simp [DueProcess.Trial.ruleAt, post₃.2]
  rw [h] at h0 h1
  exact absurd (h1.2 ((h0.1 (by decide)).trans (by norm_num))) (by decide)

theorem ruleAt_ne_zero (t : ℝ) : TM.ruleAt t ≠ {0} := by
  intro h
  have h0 : (0 : Fin 2) ∈ TM.ruleAt t ↔ t < 1 / 10 := by simp [DueProcess.Trial.ruleAt, post_zero]
  have h1 : (1 : Fin 2) ∈ TM.ruleAt t ↔ t < 1 / 2 := by simp [DueProcess.Trial.ruleAt, post_one]
  rw [h] at h0 h1
  exact absurd (h1.2 ((h0.1 (by decide)).trans (by norm_num))) (by decide)

theorem ruleAt_justifiedAPG_iff (t : ℝ) :
    CM.JustifiedAPG everyone (TM.law (TM.ruleAt t)) ↔ 1 / 10 ≤ t ∧ t < 1 / 2 := by
  refine (justifiedAPG_iff _).trans ?_
  rw [← ruleAt_eq_one_iff]
  exact or_iff_right (ruleAt_ne_zero t)

theorem ruleAt₃_justifiedAPG_iff (t : ℝ) :
    CM₃.JustifiedAPG everyone (TM₃.law (TM₃.ruleAt t)) ↔ 1 / 10 ≤ t ∧ t < 49 / 100 := by
  refine (justifiedAPG₃_iff _).trans ?_
  rw [← ruleAt₃_eq_one_iff]
  exact or_iff_right (ruleAt₃_ne_zero t)

theorem common_band_both (t : ℝ) :
    ((CM.Justified (TM.law (TM.ruleAt t)) ∧ CM₃.Justified (TM₃.law (TM₃.ruleAt t))) ∧
      CM.JustifiedAPG everyone (TM.law (TM.ruleAt t)) ∧ CM₃.JustifiedAPG everyone (TM₃.law (TM₃.ruleAt t))) ↔
      1 / 10 ≤ t ∧ t < 49 / 100 := by
  rw [common_band, ruleAt_justifiedAPG_iff, ruleAt₃_justifiedAPG_iff]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · rintro ⟨h, h'⟩
    have h2 : t < 1 / 2 := h'.trans (by norm_num)
    exact ⟨⟨h, h2⟩, ⟨h, h2⟩, h, h'⟩

theorem order_averaged (compt : CM.State → world.Being → Prop) (t : ℝ) :
    CM.OrderOfDecision (CM.apgProfile everyone) {l | CM.JustifiedAPG everyone l} compt t =
      ({{0}, {1}} : Set (Finset (Fin 2))) := by
  have h : ∀ l ∈ ({l | CM.JustifiedAPG everyone l} : Set CM.Law), ∀ l' ∈ ({l | CM.JustifiedAPG everyone l} : Set CM.Law),
      ¬ SuperiorP CM ((CM.apgProfile everyone) (CM.welfare l')) ((CM.apgProfile everyone) (CM.welfare l)) := fun l hl l' hl' => hl.2 l' hl'.1
  rw [order_all q₁_pos (CM.apgProfile everyone) compt t h]
  ext l; exact justifiedAPG_iff l

theorem order_averaged₃ (compt : CM₃.State → world.Being → Prop) (t : ℝ) :
    CM₃.OrderOfDecision (CM₃.apgProfile everyone) {l | CM₃.JustifiedAPG everyone l} compt t =
      ({{0}, {1}} : Set (Finset (Fin 2))) := by
  have h : ∀ l ∈ ({l | CM₃.JustifiedAPG everyone l} : Set CM₃.Law), ∀ l' ∈ ({l | CM₃.JustifiedAPG everyone l} : Set CM₃.Law),
      ¬ SuperiorP CM₃ ((CM₃.apgProfile everyone) (CM₃.welfare l')) ((CM₃.apgProfile everyone) (CM₃.welfare l)) := fun l hl l' hl' => hl.2 l' hl'.1
  rw [order_all q₃_pos (CM₃.apgProfile everyone) compt t h]
  ext l; exact justifiedAPG₃_iff l

theorem order_expost₃ (compt : CM₃.State → world.Being → Prop) (t : ℝ) :
    CM₃.OrderOfDecision id {l | CM₃.Justified l} compt t = ({∅, {1}} : Set (Finset (Fin 2))) := by
  have h : ∀ l ∈ ({l | CM₃.Justified l} : Set CM₃.Law), ∀ l' ∈ ({l | CM₃.Justified l} : Set CM₃.Law),
      ¬ SuperiorP CM₃ (id (CM₃.welfare l')) (id (CM₃.welfare l)) := fun l hl l' hl' => hl.2 l' hl'.1
  rw [order_all q₃_pos id compt t h]
  ext l; exact justified₃_iff l

section General

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] (T : Trial C E)
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

theorem order_single {a : C.Law} (ha : a ∈ S) (hfa : Floor C t a) (hone : ∀ l ∈ S, Floor C t l → l = a)
    (hs : SufferingTest C A S a) (hF : ∀ l ∈ S, FreedomTest C compt l → FreedomTest C compt a)
    (hR : ∀ l ∈ S, RightsTestR C A l → RightsTestR C A a) : C.OrderOfDecision A S compt t = {a} := by
  ext l
  constructor
  · rintro ⟨hl, hnd⟩
    by_contra hne
    have hnf : ¬ Floor C t l := fun h => hne (hone l hl h)
    refine hnd a ha ⟨fun P hP hPl => ?_, Floor C t, by simp [Contract.odTests], hfa, hnf⟩
    simp only [Contract.odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hs
    · exact hF l hl hPl
    · exact hR l hl hPl
    · exact hfa
  · rintro rfl
    refine ⟨ha, fun b hb hd => ?_⟩
    have hfb : Floor C t b := hd.1 _ (by simp [Contract.odTests]) hfa
    obtain ⟨-, P, -, h1, h2⟩ := hd
    rw [hone b hb hfb] at h1
    exact h2 h1

theorem only_acquittal (hrules : ∀ l ∈ S, ∃ r, l = T.law r) (hev : Function.Surjective T.ev)
    (hlow : T.wA - T.pen < t) (h0 : T.law ∅ ∈ S) (hf0 : Floor C t (T.law ∅)) (hs : SufferingTest C A S (T.law ∅))
    (hF : ∀ l ∈ S, FreedomTest C compt l → FreedomTest C compt (T.law ∅))
    (hR : ∀ l ∈ S, RightsTestR C A l → RightsTestR C A (T.law ∅)) :
    C.OrderOfDecision A S compt t = {T.law ∅} := by
  refine order_single h0 hf0 (fun l hl hfl => ?_) hs hF hR
  obtain ⟨r, rfl⟩ := hrules l hl
  rcases r.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · rfl
  · obtain ⟨s, hse⟩ := hev e
    have := hfl s T.accused
    rw [T.welfare_accused, hse, ite_eq_left he] at this
    linarith

theorem only_full [Fintype E] (hrules : ∀ l ∈ S, ∃ r, l = T.law r)
    (hev : ∀ e, ∃ s, T.ev s = e ∧ C.bad s T.accused) (hlow : T.wV - T.harm < t) (h1 : T.law univ ∈ S)
    (hf1 : Floor C t (T.law univ)) (hs : SufferingTest C A S (T.law univ))
    (hF : ∀ l ∈ S, FreedomTest C compt l → FreedomTest C compt (T.law univ))
    (hR : ∀ l ∈ S, RightsTestR C A l → RightsTestR C A (T.law univ)) :
    C.OrderOfDecision A S compt t = {T.law univ} := by
  refine order_single h1 hf1 (fun l hl hfl => ?_) hs hF hR
  obtain ⟨r, rfl⟩ := hrules l hl
  congr 1
  by_contra hne
  obtain ⟨e, he⟩ : ∃ e, e ∉ r := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.2 hall)
  obtain ⟨s, hse, hb⟩ := hev e
  have := hfl s T.victim
  rw [T.welfare_victim, ite_eq_left ⟨hb, by rw [hse]; exact he⟩] at this
  linarith

theorem sufferingTest_of_pain (hneg : ∀ l, negS C l = C.welfare l)
    (hS : ∀ l ∈ S, ∀ l' ∈ S, ¬ SuperiorP C (A (C.welfare l')) (A (C.welfare l))) {l : C.Law} (hl : l ∈ S) :
    SufferingTest C A S l := fun l' hl' h => by
  rw [hneg, hneg] at h
  exact absurd h (hS l hl l' hl')

end General

end Lex.TrialAveraged
