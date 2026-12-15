import Lex.JointAllII

open Finset Filter

namespace Lex.JointAllII

open JointSociety

section General

variable {W : World} {C : Contract W}

open Classical in

theorem copies_not_boundedTransfers {W₂ : World} {C₂ : Contract W₂} (R : Population.Recount C C₂)
    {G : Finset W.Being} (hT : Contract.BoundedTransfers C G) {b c d : W.Being} (hb : b ∈ G) (hd : d ∈ G)
    (hbd : b ≠ d) (hbc : b ≠ c) (hL : W.lineage b = W.lineage c) {l₀ l₁ l₂ : C.Law} (h₀ : l₀ ∈ C.feasible)
    (h₁ : l₁ ∈ C.feasible) (h₂ : l₂ ∈ C.feasible) (s : C.State)
    (hup : C.welfare l₀ s b < C.welfare l₂ s b) (hdown : C.welfare l₁ s d < C.welfare l₀ s d) : False := by
  set δ := min (C.welfare l₂ s b - C.welfare l₀ s b) (C.welfare l₀ s d - C.welfare l₁ s d) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ C.welfare l₂ s b - C.welfare l₀ s b := min_le_left _ _
  have hδ2 : δ ≤ C.welfare l₀ s d - C.welfare l₁ s d := min_le_right _ _
  let t : C.State → ℝ := fun s' => if s' = s then δ else 0
  let τ : C.State → W.Being → ℝ := fun s' a => (if a = b then t s' else 0) - (if a = d then t s' else 0)
  have hsum : ∀ s', ∑ a ∈ G, τ s' a = 0 := fun s' => by
    simp only [τ, Finset.sum_sub_distrib, Finset.sum_ite_eq', hb, hd, ite_true, sub_self]
  have hreach : ∀ s', ∀ a ∈ G, Contract.WithinReach C s' a (C.welfare l₀ s' a + τ s' a) := by
    intro s' a _
    by_cases hs : s' = s
    · subst hs
      by_cases hab : a = b
      · subst hab
        have e : τ s' a = δ := by simp [τ, t, hbd]
        rw [e]
        exact Contract.withinReach_of_between h₀ h₂ (by linarith) (by linarith)
      · by_cases had : a = d
        · subst had
          have e : τ s' a = -δ := by simp [τ, t, hab]
          rw [e]
          exact Contract.withinReach_of_between h₁ h₀ (by linarith) (by linarith)
        · have e : τ s' a = 0 := by simp [τ, hab, had]
          rw [e, add_zero]
          exact Contract.withinReach_of_between h₀ h₀ le_rfl le_rfl
    · have e : τ s' a = 0 := by simp [τ, t, hs]
      rw [e, add_zero]
      exact Contract.withinReach_of_between h₀ h₀ le_rfl le_rfl
  obtain ⟨l'', -, hw⟩ := hT l₀ h₀ τ hsum hreach
  have eb := hw s b
  have ec := hw s c
  rw [if_pos hb] at eb
  have hτb : τ s b = δ := by simp [τ, t, hbd]
  have hτc : (if c ∈ G then τ s c else 0) ≤ 0 := by
    split_ifs
    · have hcb : c ≠ b := fun h => hbc h.symm
      simp only [τ, t, if_neg hcb, if_pos rfl, zero_sub]
      split_ifs <;> linarith
    · exact le_rfl
  have u1 : C.welfare l'' s b = C.welfare l'' s c := by rw [R.uniform₁, R.uniform₁ l'' s c, hL]
  have u0 : C.welfare l₀ s b = C.welfare l₀ s c := by rw [R.uniform₁, R.uniform₁ l₀ s c, hL]
  rw [hτb] at eb
  linarith

open Classical in

theorem not_justified_of_spread {G : Finset W.Being} (hT : Contract.BoundedTransfers C G) {x y : W.Being}
    (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) (hch : C.chance x = C.chance y) {l l₁ l₂ : C.Law}
    (hl : l ∈ C.feasible) (h₁ : l₁ ∈ C.feasible) (h₂ : l₂ ∈ C.feasible) (s : C.State)
    (hle : ∀ s', C.welfare l s' y ≤ C.welfare l s' x) (hlt : C.welfare l s y < C.welfare l s x)
    (hdown : C.welfare l₁ s x < C.welfare l s x) (hup : C.welfare l s y < C.welfare l₂ s y) : ¬ C.Justified l := by
  set δ := min (min (C.welfare l s x - C.welfare l₁ s x) (C.welfare l₂ s y - C.welfare l s y))
    ((C.welfare l s x - C.welfare l s y) / 2) with hδ
  have hδpos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδ1 : δ ≤ C.welfare l s x - C.welfare l₁ s x := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ C.welfare l₂ s y - C.welfare l s y := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (C.welfare l s x - C.welfare l s y) / 2 := min_le_right _ _
  let t : C.State → ℝ := fun s' => if s' = s then δ else 0
  let τ : C.State → W.Being → ℝ := fun s' a => (if a = y then t s' else 0) - (if a = x then t s' else 0)
  have hsum : ∀ s', ∑ a ∈ G, τ s' a = 0 := fun s' => by
    simp only [τ, Finset.sum_sub_distrib, Finset.sum_ite_eq', hx, hy, ite_true, sub_self]
  have hyx : y ≠ x := fun h => hxy h.symm
  have hreach : ∀ s', ∀ a ∈ G, Contract.WithinReach C s' a (C.welfare l s' a + τ s' a) := by
    intro s' a _
    by_cases hs : s' = s
    · subst hs
      by_cases hay : a = y
      · subst hay
        have e : τ s' a = δ := by simp [τ, t, hyx]
        rw [e]
        exact Contract.withinReach_of_between hl h₂ (by linarith) (by linarith)
      · by_cases hax : a = x
        · subst hax
          have e : τ s' a = -δ := by simp [τ, t, hay]
          rw [e]
          exact Contract.withinReach_of_between h₁ hl (by linarith) (by linarith)
        · have e : τ s' a = 0 := by simp [τ, hay, hax]
          rw [e, add_zero]
          exact Contract.withinReach_of_between hl hl le_rfl le_rfl
    · have e : τ s' a = 0 := by simp [τ, t, hs]
      rw [e, add_zero]
      exact Contract.withinReach_of_between hl hl le_rfl le_rfl
  obtain ⟨l'', hl'', hw⟩ := hT l hl τ hsum hreach
  have hτx : ∀ s', τ s' x = -t s' := fun s' => by simp [τ, hxy]
  have hτy : ∀ s', τ s' y = t s' := fun s' => by simp [τ, hyx]
  have ht0 : ∀ s', 0 ≤ t s' := fun s' => by simp only [t]; split_ifs <;> linarith
  have hsup : C.Superior l'' l := by
    refine Contract.transfer_superior (t := t) hxy hch (fun s' => ?_) (fun s' => ?_) ht0 (fun s' => ?_)
      (fun s' a hax hay => ?_) ⟨s, ?_, ?_⟩
    · rw [hw, if_pos hx, hτx]; ring
    · rw [hw, if_pos hy, hτy]
    · by_cases hs : s' = s
      · subst hs; simp only [t, if_pos rfl]; linarith
      · simp only [t, if_neg hs, sub_zero]; exact hle s'
    · rw [hw]
      split_ifs
      · simp [τ, hax, hay]
      · simp
    · simp only [t, if_pos rfl]; exact hδpos
    · simp only [t, if_pos rfl]; linarith
  exact fun hj => hj.2 l'' hl'' hsup

end General

theorem copies_blocked {G : Finset (ℕ × Fin 3)} (h81 : (8, 1) ∈ G) (h30 : (3, 0) ∈ G) :
    ¬ Contract.BoundedTransfers C₃ G := fun hT =>
  copies_not_boundedTransfers recountT hT h81 h30 (by decide) (c := (8, 2)) (by decide) (by simp [linS])
    (l₀ := .inl lNoGuard) (l₁ := .inl lDeplete) (l₂ := .inl lStar)
    (by simp [FeasT, lNoGuard, lStar]) (by simp [FeasT, lDeplete, lStar]) star_feasibleT 2
    (by
      show welS lNoGuard 2 (linS (8, 1)) < welS lStar 2 (linS (8, 1))
      rw [welS_noGuard]; norm_num [linS])
    (by
      show welS lDeplete 2 (linS (3, 0)) < welS lNoGuard 2 (linS (3, 0))
      rw [welS_noGuard]
      have h3 : linS ((3, 0) : ℕ × Fin 3) = (3, false) := by simp [linS]
      rw [h3, welS_deplete_3, welS_star_3]; norm_num)

theorem welS_star_1 (s : Fin 3) : welS lStar s (1, false) = 2 := by
  show envS lStar.check lStar.animal lStar.sustain 1 - sufS lStar s (1, false) = 2
  rw [sufS_star]
  norm_num [envS, useS, lStar]

theorem welS_noCheck_1 : welS lNoCheck 1 (1, false) = 3 := by
  norm_num [welS, sufS, restS, harmS, penS, envS, useS, lNoCheck, lStar]

theorem generation1_blocked {G : Finset (ℕ × Fin 3)} (h10 : (1, 0) ∈ G) (h30 : (3, 0) ∈ G) :
    ¬ Contract.BoundedTransfers C₃ G := fun hT => by
  have h1 : linS ((1, 0) : ℕ × Fin 3) = (1, false) := by simp [linS]
  have h3 : linS ((3, 0) : ℕ × Fin 3) = (3, false) := by simp [linS]
  refine not_justified_of_spread hT h30 h10 (by decide) rfl (l := .inl lStar) (l₁ := .inl lDeplete)
    (l₂ := .inl lNoCheck) star_feasibleT (by simp [FeasT, lDeplete, lStar]) (by simp [FeasT, lNoCheck, lStar]) 1
    (fun s' => ?_) ?_ ?_ ?_ justified_star
  · show welS lStar s' (linS (1, 0)) ≤ welS lStar s' (linS (3, 0))
    rw [h1, h3, welS_star_1, welS_star_3]; norm_num
  · show welS lStar 1 (linS (1, 0)) < welS lStar 1 (linS (3, 0))
    rw [h1, h3, welS_star_1, welS_star_3]; norm_num
  · show welS lDeplete 1 (linS (3, 0)) < welS lStar 1 (linS (3, 0))
    rw [h3, welS_deplete_3, welS_star_3]; norm_num
  · show welS lStar 1 (linS (1, 0)) < welS lNoCheck 1 (linS (1, 0))
    rw [h1, welS_star_1, welS_noCheck_1]; norm_num

end Lex.JointAllII
