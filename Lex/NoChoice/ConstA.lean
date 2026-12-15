import Mathlib

namespace NoChoiceConstA

open Finset

section Veil

variable {κ Law : Type*} [Fintype κ]

def value (p : κ → ℝ) (u : ℝ → ℝ) (W : Law → κ → ℝ) (L : Law) : ℝ := ∑ k, p k * u (W L k)

def Superior (C : Set (ℝ → ℝ)) (p : κ → ℝ) (W : Law → κ → ℝ) (L' L : Law) : Prop :=
  (∀ u ∈ C, value p u W L ≤ value p u W L') ∧ ∃ u ∈ C, value p u W L < value p u W L'

def Justified (C : Set (ℝ → ℝ)) (p : κ → ℝ) (W : Law → κ → ℝ) (M : Set Law) (L : Law) : Prop :=
  L ∈ M ∧ ∀ L' ∈ M, ¬ Superior C p W L' L

def Chooser (u : ℝ → ℝ) : Prop := Monotone u ∧ ConcaveOn ℝ Set.univ u

theorem superior_of_pareto {C : Set (ℝ → ℝ)} (hC : ∀ u ∈ C, Monotone u) (hs : ∃ u ∈ C, StrictMono u)
    {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) {W : Law → κ → ℝ} {L L' : Law} (hle : ∀ k, W L k ≤ W L' k)
    (hlt : ∃ k, 0 < p k ∧ W L k < W L' k) : Superior C p W L' L := by
  refine ⟨fun u hu => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hC u hu (hle k)) (hp k), ?_⟩
  obtain ⟨u, hu, hsu⟩ := hs
  obtain ⟨k₀, hp₀, hk₀⟩ := hlt
  refine ⟨u, hu, Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hC u hu (hle k)) (hp k))
    ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hsu hk₀) hp₀⟩⟩

end Veil

section Onset

variable {ι Law : Type*}

def counted (e : Law → ι → ℕ → ℝ) (τ : Law → ι → ℕ∞) (H : ℕ) (L : Law) (i : ι) : ℝ :=
  ∑ t ∈ range H, if τ L i ≤ (t : ℕ∞) then e L i t else 0

def NoExperienceBefore (e : Law → ι → ℕ → ℝ) (s : Law → ι → ℕ∞) : Prop :=
  ∀ L i (t : ℕ), (t : ℕ∞) < s L i → e L i t = 0

theorem counted_eq_of_le_onset {e : Law → ι → ℕ → ℝ} {s τ : Law → ι → ℕ∞} (hW : NoExperienceBefore e s)
    (hτ : ∀ L i, τ L i ≤ s L i) (H : ℕ) : counted e τ H = counted e s H := by
  funext L i
  unfold counted
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : s L i ≤ (t : ℕ∞)
  · simp only [hs, (hτ L i).trans hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte, hW L i t (not_le.mp hs), ite_self]

theorem onset_idle {e q : Law → ι → ℕ → ℝ} {s τ₁ τ₂ : Law → ι → ℕ∞} (hWe : NoExperienceBefore e s)
    (hWq : NoExperienceBefore q s) (h₁ : ∀ L i, τ₁ L i ≤ s L i) (h₂ : ∀ L i, τ₂ L i ≤ s L i) (H : ℕ) :
    counted e τ₁ H = counted e τ₂ H ∧ counted q τ₁ H = counted q τ₂ H :=
  ⟨by rw [counted_eq_of_le_onset hWe h₁, counted_eq_of_le_onset hWe h₂],
   by rw [counted_eq_of_le_onset hWq h₁, counted_eq_of_le_onset hWq h₂]⟩

theorem justified_threshold_indep [Fintype ι] {e : Law → ι → ℕ → ℝ} {s τ₁ τ₂ : Law → ι → ℕ∞}
    (hW : NoExperienceBefore e s) (h₁ : ∀ L i, τ₁ L i ≤ s L i) (h₂ : ∀ L i, τ₂ L i ≤ s L i) (H : ℕ)
    (C : Set (ℝ → ℝ)) (p : ι → ℝ) (M : Set Law) (L : Law) :
    Justified C p (counted e τ₁ H) M L ↔ Justified C p (counted e τ₂ H) M L := by
  rw [counted_eq_of_le_onset hW h₁, counted_eq_of_le_onset hW h₂]

theorem superior_threshold_indep [Fintype ι] {e : Law → ι → ℕ → ℝ} {s τ₁ τ₂ : Law → ι → ℕ∞}
    (hW : NoExperienceBefore e s) (h₁ : ∀ L i, τ₁ L i ≤ s L i) (h₂ : ∀ L i, τ₂ L i ≤ s L i) (H : ℕ)
    (C : Set (ℝ → ℝ)) (p : ι → ℝ) (L L' : Law) :
    Superior C p (counted e τ₁ H) L' L ↔ Superior C p (counted e τ₂ H) L' L := by
  rw [counted_eq_of_le_onset hW h₁, counted_eq_of_le_onset hW h₂]

def lateE : Bool → Unit → ℕ → ℝ := fun L _ _ => if L then -1 else 0

def onsetZero : Bool → Unit → ℕ∞ := fun _ _ => 0

def lateTau : Bool → Unit → ℕ∞ := fun _ _ => 1

theorem late_threshold_drops :
    NoExperienceBefore lateE onsetZero ∧
    (∀ u : ℝ → ℝ, StrictMono u →
      value (fun _ => (1 : ℝ)) u (counted lateE onsetZero 1) true <
        value (fun _ => (1 : ℝ)) u (counted lateE onsetZero 1) false) ∧
    (∀ u : ℝ → ℝ, value (fun _ => (1 : ℝ)) u (counted lateE lateTau 1) true =
        value (fun _ => (1 : ℝ)) u (counted lateE lateTau 1) false) := by
  refine ⟨fun L i t ht => ?_, fun u hu => ?_, fun u => ?_⟩
  · simp [onsetZero] at ht
  · simp [value, counted, lateE, onsetZero]
    exact hu (by norm_num)
  · simp [value, counted, lateE, lateTau]

end Onset

section Uses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def V (d : ι → ℝ) (B : Finset ι) : ℝ := ∑ i ∈ B, d i

def Chosen (d : ι → ℝ) (B : Finset ι) : Prop := ∀ B' : Finset ι, V d B' ≤ V d B

theorem chosen_iff (d : ι → ℝ) (B : Finset ι) :
    Chosen d B ↔ (∀ i ∈ B, 0 ≤ d i) ∧ (∀ i ∉ B, d i ≤ 0) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h' := h (B.erase i)
      unfold V at h'
      rw [← Finset.add_sum_erase B d hi] at h'
      linarith
    · have h' := h (insert i B)
      unfold V at h'
      rw [Finset.sum_insert hi] at h'
      linarith
  · rintro ⟨h1, h2⟩ B'
    unfold V
    have hz : ∀ i ∈ (Finset.univ : Finset ι), i ∉ B → max (d i) 0 = 0 :=
      fun i _ hi => max_eq_right (h2 i hi)
    have hB : ∑ i ∈ B, d i = ∑ i, max (d i) 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ B) hz]
      exact Finset.sum_congr rfl fun i hi => (max_eq_left (h1 i hi)).symm
    calc ∑ i ∈ B', d i ≤ ∑ i ∈ B', max (d i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ ∑ i, max (d i) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => le_max_right _ _)
      _ = ∑ i ∈ B, d i := hB.symm

theorem perUse_chosen (d : ι → ℝ) : Chosen d (Finset.univ.filter fun i => 0 < d i) := by
  rw [chosen_iff]
  refine ⟨fun i hi => le_of_lt (Finset.mem_filter.mp hi).2, fun i hi => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact not_lt.mp hi

theorem not_chosen_of_neg {d : ι → ℝ} {B : Finset ι} {i : ι} (hi : i ∈ B) (hd : d i < 0) : ¬ Chosen d B :=
  fun h => absurd (((chosen_iff d B).1 h).1 i hi) (not_le.mpr hd)

theorem total_chosen_iff (d : ι → ℝ) : Chosen d Finset.univ ↔ ∀ i, 0 ≤ d i := by
  rw [chosen_iff]
  simp

theorem line_idle (d : ι → ℝ) (asSuch : Finset ι → Prop) :
    (∀ B, asSuch B → (∃ i ∈ B, d i < 0) → ¬ Chosen d B) ∧
      (∀ B, ¬ asSuch B → (∃ i ∈ B, d i < 0) → ¬ Chosen d B) :=
  ⟨fun _ _ ⟨_, hi, hd⟩ => not_chosen_of_neg hi hd, fun _ _ ⟨_, hi, hd⟩ => not_chosen_of_neg hi hd⟩

end Uses

section Unions

variable {κ : Type*} [Fintype κ]

def gcW (cons : κ → Prop) [DecidablePred cons] (union alone : κ → ℝ) : Bool → κ → ℝ
  | true, k => if cons k then union k else alone k
  | false, k => alone k

theorem guardian_consent_rejected {C : Set (ℝ → ℝ)} (hC : ∀ u ∈ C, Monotone u) (hs : ∃ u ∈ C, StrictMono u)
    {p : κ → ℝ} (hp : ∀ k, 0 ≤ p k) (cons : κ → Prop) [DecidablePred cons] (union alone : κ → ℝ)
    (bg bp isWard : κ → Prop) (hno : ∀ k, cons k → union k ≤ alone k) (hcol : ∀ k, bg k → cons k)
    (hharm : ∀ k, bp k → isWard k → union k < alone k) (hG : ∃ k, 0 < p k ∧ bg k ∧ bp k ∧ isWard k) :
    Superior C p (gcW cons union alone) false true := by
  refine superior_of_pareto hC hs hp (fun k => ?_) ?_
  · show (if cons k then union k else alone k) ≤ alone k
    split_ifs with h
    · exact hno k h
    · exact le_refl _
  · obtain ⟨k, hpk, hbg, hbp, hw⟩ := hG
    refine ⟨k, hpk, ?_⟩
    show (if cons k then union k else alone k) < alone k
    simp only [hcol k hbg, ↓reduceIte]
    exact hharm k hbp hw

def joinW : Bool → Fin 3 → ℝ
  | true, i => ![2, 2, -1] i
  | false, _ => 0

noncomputable def third : Fin 3 → ℝ := fun _ => 1 / 3

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_min0 : Chooser (fun y => min y 0) :=
  ⟨fun _ _ h => min_le_min_right 0 h, (concaveOn_id convex_univ).inf (concaveOn_const (0 : ℝ) convex_univ)⟩

theorem join_split :
    value third id joinW false < value third id joinW true ∧
      value third (fun y => min y 0) joinW true < value third (fun y => min y 0) joinW false := by
  constructor <;> norm_num [value, joinW, third, Fin.sum_univ_three]

theorem join_both_justified :
    Justified {u | Chooser u} third joinW Set.univ true ∧ Justified {u | Chooser u} third joinW Set.univ false := by
  obtain ⟨h1, h2⟩ := join_split
  refine ⟨⟨Set.mem_univ _, fun L' _ hsup => ?_⟩, ⟨Set.mem_univ _, fun L' _ hsup => ?_⟩⟩
  · cases L'
    · exact absurd (hsup.1 id chooser_id) (not_le.mpr h1)
    · obtain ⟨u, _, hu⟩ := hsup.2
      exact lt_irrefl _ hu
  · cases L'
    · obtain ⟨u, _, hu⟩ := hsup.2
      exact lt_irrefl _ hu
    · exact absurd (hsup.1 (fun y => min y 0) chooser_min0) (not_le.mpr h2)

end Unions

end NoChoiceConstA
