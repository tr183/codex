import Lex.StepOrder

open Finset

namespace Lex.ArchitectureW4

open Lex.Suffering Lex.StepOrder

theorem val_conf (φ : ℝ → ℝ) : Suffering.val W4.spec φ true = 2 * φ (-1) + 2 * φ 2 := by
  simp [Suffering.val, Fin.sum_univ_two]

theorem val_fines (φ : ℝ → ℝ) : Suffering.val W4.spec φ false = φ (-2) + 3 * φ 2 := by
  simp [Suffering.val, Fin.sum_univ_two] <;> norm_num <;> ring

noncomputable def gap (φ : ℝ → ℝ) : ℝ := Suffering.val W4.spec φ true - Suffering.val W4.spec φ false

theorem gap_eq (φ : ℝ → ℝ) : gap φ = 2 * φ (-1) - φ (-2) - φ 2 := by
  rw [gap, val_conf, val_fines]; ring

noncomputable def thr : ℝ → ℝ := fun x => min x (-1)

theorem gap_id : gap id = -2 := by rw [gap_eq]; norm_num

theorem gap_thr : gap thr = 1 := by
  rw [gap_eq]; simp only [thr]; norm_num

theorem gap_affine (φ : ℝ → ℝ) (a c : ℝ) : gap (fun x => a * φ x + c) = a * gap φ := by
  rw [gap_eq, gap_eq]; ring

theorem chooser_const (c : ℝ) : Chooser fun _ => c :=
  ⟨fun _ _ _ => le_rfl, concaveOn_const c convex_univ⟩

theorem chooser_comb {φ ψ : ℝ → ℝ} (hφ : Chooser φ) (hψ : Chooser ψ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Chooser fun x => a * φ x + b * ψ x := by
  refine ⟨fun x y h => add_le_add (mul_le_mul_of_nonneg_left (hφ.1 h) ha) (mul_le_mul_of_nonneg_left (hψ.1 h) hb),
    ?_⟩
  have h1 : ConcaveOn ℝ Set.univ fun x => a • φ x := hφ.2.smul ha
  have h2 : ConcaveOn ℝ Set.univ fun x => b • ψ x := hψ.2.smul hb
  exact h1.add h2

theorem chooser_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (φ : ι → ℝ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hφ : ∀ i ∈ s, Chooser (φ i)) : Chooser fun x => ∑ i ∈ s, w i * φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using chooser_const 0
  | @insert j s hj ih =>
    have ih' := ih (fun i hi => hw i (mem_insert_of_mem hi)) (fun i hi => hφ i (mem_insert_of_mem hi))
    have := chooser_comb (hφ j (mem_insert_self _ _)) ih' (hw j (mem_insert_self _ _)) zero_le_one
    simpa [sum_insert hj] using this

noncomputable def mix (w : ℝ) : ℝ → ℝ := fun x => w * id x + (1 - w) * thr x

theorem mix_chooser {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : Chooser (mix w) :=
  chooser_comb chooser_id (chooser_min (-1)) h0 (by linarith)

theorem gap_mix (w : ℝ) : gap (mix w) = 1 - 3 * w := by
  rw [gap_eq]; simp only [mix, thr, id]; norm_num; ring

theorem mix_conf_iff (w : ℝ) : Suffering.val W4.spec (mix w) false < Suffering.val W4.spec (mix w) true ↔ w < 1 / 3 := by
  have := gap_mix w
  rw [gap] at this
  constructor <;> intro h <;> linarith

theorem mix_fines_iff (w : ℝ) : Suffering.val W4.spec (mix w) true < Suffering.val W4.spec (mix w) false ↔ 1 / 3 < w := by
  have := gap_mix w
  rw [gap] at this
  constructor <;> intro h <;> linarith

theorem rescale_both {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 0 < gap fun x => w * (a * x) + (1 - w) * (b * thr x)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ gap (fun x => w * (a * x) + (1 - w) * (b * thr x)) < 0) := by
  have e : ∀ a b, gap (fun x => w * (a * x) + (1 - w) * (b * thr x)) = -2 * w * a + (1 - w) * b := by
    intro a b; rw [gap_eq]; simp only [thr]; norm_num; ring
  have h1' : 0 < 1 - w := by linarith
  refine ⟨⟨1, 3 * w / (1 - w), one_pos, by positivity, ?_⟩, ⟨1, w / (1 - w), one_pos, by positivity, ?_⟩⟩
  · rw [e]; field_simp; linarith
  · rw [e]; field_simp; linarith

theorem range_norm {φ : ℝ → ℝ} (hφ : Chooser φ) (h0 : φ (-2) = 0) (h1 : φ 2 = 1) :
    Suffering.val W4.spec φ false = 3 ∧ 5 / 2 ≤ Suffering.val W4.spec φ true ∧ Suffering.val W4.spec φ true ≤ 4 := by
  rw [val_fines, val_conf, h0, h1]
  have hc := hφ.2.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (2 : ℝ)) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  simp only [smul_eq_mul, h0, h1] at hc
  norm_num at hc
  have hm : φ (-1) ≤ φ 2 := hφ.1 (by norm_num)
  rw [h1] at hm
  refine ⟨by ring, by linarith, by linarith⟩

theorem range_low : Chooser (fun x => (1 / 4) * x + (1 / 2) * (1 : ℝ)) ∧
    Suffering.val W4.spec (fun x => (1 / 4) * x + (1 / 2) * (1 : ℝ)) true = 5 / 2 := by
  refine ⟨chooser_comb chooser_id (chooser_const 1) (by norm_num) (by norm_num), ?_⟩
  rw [val_conf]; norm_num

theorem range_high : Chooser (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) ∧
    (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) (-2) = 0 ∧ (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) 2 = 1 ∧
    Suffering.val W4.spec (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) true = 4 := by
  refine ⟨chooser_comb (chooser_min (-1)) (chooser_const 1) (by norm_num) (by norm_num), by norm_num, by norm_num, ?_⟩
  rw [val_conf]; norm_num

theorem worst_norm {φ : ℝ → ℝ} (hφ : Chooser φ) (h0 : φ (-2) = 0) (h1 : φ (-1) = 1) :
    4 ≤ Suffering.val W4.spec φ true ∧ 3 ≤ Suffering.val W4.spec φ false := by
  rw [val_fines, val_conf, h0, h1]
  have hm : φ (-1) ≤ φ 2 := hφ.1 (by norm_num)
  rw [h1] at hm
  constructor <;> linarith

theorem worst_low : Chooser (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) ∧
    (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) (-2) = 0 ∧ (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) (-1) = 1 ∧
    Suffering.val W4.spec (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) true = 4 ∧
    Suffering.val W4.spec (fun x => 1 * min x (-1) + 2 * (1 : ℝ)) false = 3 := by
  refine ⟨chooser_comb (chooser_min (-1)) (chooser_const 1) (by norm_num) (by norm_num), by norm_num, by norm_num,
    ?_, ?_⟩
  · rw [val_conf]; norm_num
  · rw [val_fines]; norm_num

theorem second_level_open :
    ((contract W4.spec).Justified true ∧ (contract W4.spec).Justified false) ∧
    Suffering.val W4.spec (mix 0) false < Suffering.val W4.spec (mix 0) true ∧
    Suffering.val W4.spec (mix 1) true < Suffering.val W4.spec (mix 1) false :=
  ⟨⟨W4.justified_all true, W4.justified_all false⟩, (mix_conf_iff 0).2 (by norm_num),
    (mix_fines_iff 1).2 (by norm_num)⟩

end Lex.ArchitectureW4
