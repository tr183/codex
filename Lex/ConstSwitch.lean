import Lex.Basic

namespace Lex
namespace ConstSwitch

structure SW where
  N : ℕ
  k : ℕ
  D : ℝ
  δ : ℝ
  k_gt : 1 < k
  kN : k + 1 ≤ N
  D_pos : 0 < D
  δ_nonneg : 0 ≤ δ

namespace SW

variable (M : SW)

theorem N_pos : (1 : ℝ) ≤ M.N := by
  have : 1 ≤ M.N := by have := M.kN; omega
  exact_mod_cast this

theorem k_gt' : (1 : ℝ) < M.k := by exact_mod_cast M.k_gt

theorem kN' : (M.k : ℝ) + 1 ≤ M.N := by exact_mod_cast M.kN

noncomputable def vPerm (φ : ℝ → ℝ) : ℝ := φ (-(M.D + M.δ)) + ((M.N : ℝ) - 1) * φ (-M.δ)

noncomputable def vBan (φ : ℝ → ℝ) : ℝ := (M.k : ℝ) * φ (-M.D) + ((M.N : ℝ) - M.k) * φ 0

noncomputable def val (l : Bool) (φ : ℝ → ℝ) : ℝ := if l then M.vPerm φ else M.vBan φ

def Sup (l l' : Bool) : Prop :=
  (∀ φ, Chooser φ → M.val l' φ ≤ M.val l φ) ∧ ∃ φ, Chooser φ ∧ M.val l' φ < M.val l φ

def justified (l : Bool) : Prop := ¬ M.Sup (!l) l

theorem vPerm_id : M.vPerm id = -M.D - M.N * M.δ := by simp [vPerm]; ring

theorem vBan_id : M.vBan id = -(M.k * M.D) := by simp [vBan]

theorem perm_superior_nodread (h0 : M.δ = 0) : M.Sup true false := by
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · simp only [val, vPerm, vBan, h0, add_zero, neg_zero, Bool.false_eq_true, if_false, if_true]
    have h1 : φ (-M.D) ≤ φ 0 := hφ.1 (by linarith [M.D_pos])
    have := M.k_gt'
    nlinarith
  · simp only [val, Bool.false_eq_true, if_false, if_true, vPerm_id, vBan_id, h0, mul_zero, sub_zero]
    nlinarith [M.k_gt', M.D_pos]

theorem perm_not_superior (hδ : 0 < M.δ) : ¬ M.Sup true false := by
  rintro ⟨h, -⟩
  have h0 := h (fun z => min z (-M.D)) (chooser_min _)
  simp only [val, vPerm, vBan, Bool.false_eq_true, if_false, if_true] at h0
  have a1 : min (-(M.D + M.δ)) (-M.D) = -(M.D + M.δ) := min_eq_left (by linarith)
  have a2 : min (-M.δ) (-M.D) ≤ -M.D := min_le_right _ _
  have a3 : min (-M.D) (-M.D) = -M.D := min_self _
  have a4 : min (0 : ℝ) (-M.D) = -M.D := min_eq_right (by linarith [M.D_pos])
  rw [a1, a3, a4] at h0
  have hN := M.N_pos
  have : ((M.N : ℝ) - 1) * min (-M.δ) (-M.D) ≤ ((M.N : ℝ) - 1) * (-M.D) :=
    mul_le_mul_of_nonneg_left a2 (by linarith)
  nlinarith

theorem ban_not_superior (h : (M.k : ℝ) * M.δ < (M.k - 1) * M.D) : ¬ M.Sup false true := by
  rintro ⟨h1, -⟩
  have h0 := h1 (fun z => min z (-M.δ)) (chooser_min _)
  simp only [val, vPerm, vBan, Bool.false_eq_true, if_false, if_true] at h0
  have hk := M.k_gt'
  have hδD : M.δ < M.D := by
    by_contra hc
    push_neg at hc
    nlinarith [M.δ_nonneg]
  have a1 : min (-(M.D + M.δ)) (-M.δ) = -(M.D + M.δ) := min_eq_left (by linarith [M.D_pos])
  have a2 : min (-M.δ) (-M.δ) = -M.δ := min_self _
  have a3 : min (-M.D) (-M.δ) = -M.D := min_eq_left (by linarith)
  have a4 : min (0 : ℝ) (-M.δ) = -M.δ := min_eq_right (by linarith [M.δ_nonneg])
  rw [a1, a2, a3, a4] at h0
  nlinarith

theorem ban_superior_of_dread_ge (h : M.D ≤ M.δ) : M.Sup false true := by
  have hN := M.N_pos
  have hkN := M.kN'
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · simp only [val, vPerm, vBan, Bool.false_eq_true, if_false, if_true]
    have b1 : φ (-(M.D + M.δ)) ≤ φ (-M.D) := hφ.1 (by linarith [M.δ_nonneg])
    have b2 : φ (-M.δ) ≤ φ (-M.D) := hφ.1 (by linarith)
    have b3 : φ (-M.D) ≤ φ 0 := hφ.1 (by linarith [M.D_pos])
    have c2 : ((M.N : ℝ) - 1) * φ (-M.δ) ≤ ((M.N : ℝ) - 1) * φ (-M.D) := mul_le_mul_of_nonneg_left b2 (by linarith)
    have c3 : ((M.N : ℝ) - M.k) * φ (-M.D) ≤ ((M.N : ℝ) - M.k) * φ 0 := mul_le_mul_of_nonneg_left b3 (by linarith)
    nlinarith
  · simp only [val, Bool.false_eq_true, if_false, if_true, vPerm_id, vBan_id]
    nlinarith [M.D_pos]

open Classical in

noncomputable def filterOr (S : Set Bool) (P : Bool → Prop) : Set Bool :=
  if ∃ l ∈ S, P l then {l | l ∈ S ∧ P l} else S

def step2 (l : Bool) : Prop := l = true ∨ M.vPerm id < M.vBan id

def unbeaten (S : Set Bool) (l : Bool) : Prop := ∀ l' ∈ S, ¬ M.val l id < M.val l' id

def S0 : Set Bool := {l | M.justified l}

noncomputable def S1 : Set Bool := filterOr M.S0 M.justified

noncomputable def S2 : Set Bool := filterOr M.S1 M.step2

noncomputable def S6 : Set Bool := filterOr M.S2 (M.unbeaten M.S2)

theorem unbeaten_self (l : Bool) : M.unbeaten {l} l := by
  intro l' hl'
  rw [Set.mem_singleton_iff] at hl'
  subst hl'
  exact lt_irrefl _

theorem S1_eq : M.S1 = M.S0 := by
  unfold S1 filterOr
  split_ifs with h
  · ext l; simp [S0]
  · rfl

theorem justified_true_iff : M.justified true ↔ ¬ M.Sup false true := Iff.rfl
theorem justified_false_iff : M.justified false ↔ ¬ M.Sup true false := Iff.rfl

theorem cascade_nodread (h0 : M.δ = 0) : M.S0 = {true} ∧ M.S6 = {true} := by
  have hsup := M.perm_superior_nodread h0
  have hnot : ¬ M.Sup false true := fun h => by
    obtain ⟨_, φ, hφ, hlt⟩ := hsup
    exact absurd (h.1 φ hφ) (not_le.2 hlt)
  have hS0 : M.S0 = {true} := by
    ext l; cases l
    · simp [S0, justified_false_iff, hsup]
    · simp [S0, justified_true_iff, hnot]
  refine ⟨hS0, ?_⟩
  have hS2 : M.S2 = {true} := by
    unfold S2 filterOr
    rw [S1_eq, hS0]
    split_ifs with h
    · ext l; cases l <;> simp [step2]
    · rfl
  unfold S6 filterOr
  rw [hS2]
  split_ifs with h
  · ext l; cases l <;> simp [M.unbeaten_self]
  · rfl

theorem cascade_step2 (hδ : 0 < M.δ) (h : (M.N : ℝ) * M.δ ≤ (M.k - 1) * M.D) :
    M.S0 = Set.univ ∧ M.S1 = Set.univ ∧ M.S2 = {true} ∧ M.S6 = {true} := by
  have hkN := M.kN'
  have hk : (M.k : ℝ) * M.δ < (M.k - 1) * M.D := by nlinarith
  have hS0 : M.S0 = Set.univ := by
    ext l; cases l
    · simp [S0, justified_false_iff, M.perm_not_superior hδ]
    · simp [S0, justified_true_iff, M.ban_not_superior hk]
  have hno : ¬ M.vPerm id < M.vBan id := by rw [vPerm_id, vBan_id]; nlinarith
  have hS2 : M.S2 = {true} := by
    unfold S2 filterOr
    rw [S1_eq, hS0]
    rw [if_pos ⟨true, Set.mem_univ _, Or.inl rfl⟩]
    ext l; cases l <;> simp [step2, hno]
  refine ⟨hS0, by rw [S1_eq, hS0], hS2, ?_⟩
  unfold S6 filterOr
  rw [hS2]
  split_ifs with h
  · ext l; cases l <;> simp [M.unbeaten_self]
  · rfl

theorem cascade_ban (hδ : 0 < M.δ) (h : (M.k - 1) * M.D < (M.N : ℝ) * M.δ) : M.S6 = {false} := by
  have hlt : M.vPerm id < M.vBan id := by rw [vPerm_id, vBan_id]; nlinarith
  have hf0 : false ∈ M.S0 := M.perm_not_superior hδ
  have hS2f : false ∈ M.S2 := by
    unfold S2 filterOr
    rw [S1_eq]
    rw [if_pos ⟨false, hf0, Or.inr hlt⟩]
    exact ⟨hf0, Or.inr hlt⟩
  have hS2sub : M.S2 ⊆ M.S0 := by
    unfold S2 filterOr
    rw [S1_eq]
    split_ifs
    · exact fun l hl => hl.1
    · exact le_rfl
  have hunb : M.unbeaten M.S2 false := by
    intro l' _ hl'
    cases l'
    · exact lt_irrefl _ hl'
    · simp only [val, if_true, Bool.false_eq_true, if_false] at hl'
      exact absurd hl' (not_lt.2 hlt.le)
  have hnt : ¬ M.unbeaten M.S2 true := fun hu => hu false hS2f (by simpa [val] using hlt)
  unfold S6 filterOr
  rw [if_pos ⟨false, hS2f, hunb⟩]
  ext l; cases l
  · simp [hS2f, hunb]
  · simp [hnt]

theorem switch_kept_iff (hδ : 0 < M.δ) : M.S6 = {true} ↔ (M.N : ℝ) * M.δ ≤ (M.k - 1) * M.D := by
  constructor
  · intro h6
    by_contra hc
    push_neg at hc
    have := M.cascade_ban hδ hc
    rw [h6] at this
    have : (true : Bool) ∈ ({false} : Set Bool) := this ▸ rfl
    simp at this
  · intro h
    exact (M.cascade_step2 hδ h).2.2.2

theorem band_step2 (hk : M.k = 5) (hδ : 0 < M.δ) (hband : (M.N : ℝ) * M.δ ≤ M.D) : M.S2 = {true} ∧ M.S6 = {true} := by
  have h : (M.N : ℝ) * M.δ ≤ (M.k - 1) * M.D := by rw [hk]; push_cast; linarith [M.D_pos]
  exact ⟨(M.cascade_step2 hδ h).2.2.1, (M.cascade_step2 hδ h).2.2.2⟩

end SW

end ConstSwitch
end Lex
