import Lex.FiniteLots
import Lex.SmallTable

namespace Lex.GoodsAndPain

open Contract Finset FiniteLots
open Lex.Checks.TwoOffices (world kindT)

variable {Law : Type} {k : ℕ}

structure Table (Law : Type) (k : ℕ) where
  pr : Fin (k + 2) → ℝ
  pr_pos : ∀ s, 0 < pr s
  g : Law → Fin (k + 2) → Fin 5 → ℝ
  g_nonneg : ∀ l s b, 0 ≤ g l s b
  p : Law → Fin (k + 2) → Fin 5 → ℝ
  p_nonneg : ∀ l s b, 0 ≤ p l s b

  fr : Law → Fin 5 → Prop := fun _ _ => True

noncomputable abbrev mk (D : Table Law k) : Contract world :=
  Assemble.assemble Law Set.univ
    { State := Fin (k + 2), states := Finset.univ, prob := D.pr, prob_pos := D.pr_pos, bad := fun s b => (s = 0 ↔ b = (0 : Fin 5))
      some_bad := fun s => by
        by_cases h : s = 0
        · exact ⟨(0 : Fin 5), by simp [h]⟩
        · exact ⟨(1 : Fin 5), by simp [h]⟩
      some_good := fun s => by
        by_cases h : s = 0
        · exact ⟨(1 : Fin 5), trivial, by simp [h]⟩
        · exact ⟨(0 : Fin 5), trivial, by simp [h]⟩
      bad_possible := fun b _ => by
        have h1 : (1 : Fin (k + 2)) ≠ 0 := by simp
        by_cases h : b = (0 : Fin 5)
        · exact ⟨⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩⟩
        · exact ⟨⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩⟩
      animal_lower := fun b _ hb _ => by apply le_of_lt; change Fin 5 at b; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => D.g l s b - D.p l s b
      suffering := D.p
      share := D.g
      good := fun _ g _ => g
      env := fun l s _ _ => ∑ c : Fin 5, D.g l s c
      use := fun l s _ _ => ∑ c : Fin 5, D.g l s c
      regen := fun _ g => 2 * g
      suffering_nonneg := D.p_nonneg
      suffering_sentient := fun _ _ _ h => absurd trivial h
      consents := fun _ _ _ => False
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l s _ _ => sum_nonneg fun b _ => D.g_nonneg l s b
      env_nonneg := fun l s _ _ => sum_nonneg fun b _ => D.g_nonneg l s b
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := D.g_nonneg
      budget := fun l s _ _ G _ => sum_le_sum_of_subset_of_nonneg (subset_univ G) fun b _ _ => D.g_nonneg l s b }
    (N := { free := fun l b _ => D.fr l b })

variable (D : Table Law k)

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (u : Fin (k + 2) → Fin 5 → ℝ) : valueP (mk D) T φ u = ∑ s, ∑ b : Fin 5, D.pr s * φ (u s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by
    show D.pr s * 1 * φ _ = _
    rw [mul_one]

theorem lots (u v : Fin (k + 2) → Fin 5 → ℝ) :
    OnLots (mk D) u v (univ : Finset (Fin (k + 2) × Fin 5)) (fun e => D.pr e.1) (fun e => u e.1 e.2) (fun e => v e.1 e.2) := by
  refine ⟨fun _ => 1, fun _ _ => 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq, Fintype.sum_prod_type]
    exact ((add_zero _).trans (one_mul _)).symm

theorem lots_two {u v : Fin (k + 2) → Fin 5 → ℝ} (h : ∀ s b, b ≠ 0 → b ≠ 1 → u s b = v s b) :
    OnLots (mk D) u v ((univ : Finset (Fin (k + 2))).disjSum (univ : Finset (Fin (k + 2)))) (Sum.elim D.pr D.pr)
      (Sum.elim (fun s => u s 0) fun s => u s 1) (Sum.elim (fun s => v s 0) fun s => v s 1) := by
  have e : ∀ (φ : ℝ → ℝ) (x : Fin (k + 2) → Fin 5 → ℝ), ∑ s, ∑ b : Fin 5, D.pr s * φ (x s b) =
      (∑ s, D.pr s * φ (x s 0) + ∑ s, D.pr s * φ (x s 1)) + ∑ s, D.pr s * (φ (x s 2) + φ (x s 3) + φ (x s 4)) := fun φ x => by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [Fin.sum_univ_five]; ring
  refine ⟨fun _ => 1, fun _ φ => ∑ s, D.pr s * (φ (v s 2) + φ (v s 3) + φ (v s 4)), Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [valueP_eq, e, one_mul, sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    exact sum_congr rfl fun s _ => by rw [h s 2 (by decide) (by decide), h s 3 (by decide) (by decide), h s 4 (by decide) (by decide)]
  · rw [valueP_eq, e, one_mul, sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]

theorem lots_one {u v : Fin (k + 2) → Fin 5 → ℝ} (h : ∀ s b, b ≠ 0 → u s b = v s b) :
    OnLots (mk D) u v (univ : Finset (Fin (k + 2))) D.pr (fun s => u s 0) fun s => v s 0 := by
  have e : ∀ (φ : ℝ → ℝ) (x : Fin (k + 2) → Fin 5 → ℝ), ∑ s, ∑ b : Fin 5, D.pr s * φ (x s b) =
      ∑ s, D.pr s * φ (x s 0) + ∑ s, D.pr s * (φ (x s 1) + φ (x s 2) + φ (x s 3) + φ (x s 4)) := fun φ x => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [Fin.sum_univ_five]; ring
  refine ⟨fun _ => 1, fun _ φ => ∑ s, D.pr s * (φ (v s 1) + φ (v s 2) + φ (v s 3) + φ (v s 4)), Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [valueP_eq, e, one_mul]
    congr 1
    exact sum_congr rfl fun s _ => by rw [h s 1 (by decide), h s 2 (by decide), h s 3 (by decide), h s 4 (by decide)]
  · rw [valueP_eq, e, one_mul]

theorem rights (l : Law) : RightsTest (mk D) l := rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl

theorem free_iff (l : Law) (b : Fin 5) (x : world.Liberty) : (mk D).free l b x ↔ D.fr l b := Iff.rfl

theorem lift {l l' : Law} {b : Fin 5} (h : D.fr l' b) (h' : ∀ c, c ≠ b → (D.fr l' c ↔ D.fr l c)) (x : world.Liberty) : ExactLift (mk D) l b x l' :=
  ⟨h, fun c _ hn => h' c fun e => hn ⟨e, rfl⟩, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem floor_iff (l : Law) (t : ℝ) : Floor (mk D) t l ↔ ∀ (s : Fin (k + 2)) (b : Fin 5), t ≤ D.g l s b - D.p l s b := Iff.rfl

theorem superior_iff (l l' : Law) : (mk D).Superior l l' ↔
    Sup (univ : Finset (Fin (k + 2) × Fin 5)) (fun e => D.pr e.1) (fun e => D.g l e.1 e.2 - D.p l e.1 e.2) (fun e => D.g l' e.1 e.2 - D.p l' e.1 e.2) :=
  FiniteLots.superior_iff (lots D _ _)

theorem prefers_iff (l l' : Law) : (mk D).Prefers l l' ↔
    Weak (univ : Finset (Fin (k + 2) × Fin 5)) (fun e => D.pr e.1) (fun e => D.g l e.1 e.2 - D.p l e.1 e.2) (fun e => D.g l' e.1 e.2 - D.p l' e.1 e.2) :=
  prefersP_iff (lots D _ _)

end Lex.GoodsAndPain
