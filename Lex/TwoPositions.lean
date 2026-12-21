import Lex.SmallTable
import Lex.CostlyTwoGroup

namespace Lex.TwoPositions

open CostlyTwoGroup Contract Filter

section Levels

variable {x y c w : ℝ}

theorem cheaper_unbeaten (h : c < w) : ¬ CostlyTwoGroup.Beats (x - w, y) (x, y - c) := by
  rw [beats_iff]; rintro ⟨-, h1, -⟩; simp only at h1; linarith

theorem costlier_unbeaten_iff (hc : 0 < c) (h : c < w) : ¬ CostlyTwoGroup.Beats (x, y - c) (x - w, y) ↔ y - c < x - w := by
  rw [beats_iff]
  unfold Cover
  simp only
  constructor
  · intro hn
    by_contra hc'
    refine hn ⟨?_, by linarith, Or.inr (by linarith)⟩
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  · rintro hlt ⟨h1, -, -⟩
    have h2 : min (x - w) y ≤ y - c := h1.trans (min_le_right _ _)
    rcases min_le_iff.1 h2 with h3 | h3 <;> linarith

theorem equal_unbeaten_iff :
    (¬ CostlyTwoGroup.Beats (x, y - c) (x - c, y) ↔ min x (y - c) ≤ min (x - c) y) ∧
      (¬ CostlyTwoGroup.Beats (x - c, y) (x, y - c) ↔ min (x - c) y ≤ min x (y - c)) := by
  constructor
  · rw [beats_iff]
    unfold Cover
    simp only
    constructor
    · intro hn; by_contra hlt
      exact hn ⟨(not_le.1 hlt).le, by linarith, Or.inl (not_le.1 hlt)⟩
    · rintro h ⟨-, -, h1 | h1⟩ <;> linarith
  · rw [beats_iff]
    unfold Cover
    simp only
    constructor
    · intro hn; by_contra hlt
      exact hn ⟨(not_le.1 hlt).le, by linarith, Or.inl (not_le.1 hlt)⟩
    · rintro h ⟨-, -, h1 | h1⟩ <;> linarith

end Levels

section InContract

variable {W : World} {C : Contract W}

def OnPositions (C : Contract W) (a b : C.Law) (p q : ℝ × ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∃ r : ℕ → (ℝ → ℝ) → ℝ, ∀ᶠ T in atTop, ∀ φ,
    C.value T φ a = k * (φ p.1 + φ p.2) + r T φ ∧ C.value T φ b = k * (φ q.1 + φ q.2) + r T φ

theorem OnPositions.symm {a b : C.Law} {p q : ℝ × ℝ} (h : OnPositions C a b p q) : OnPositions C b a q p := by
  obtain ⟨k, hk, r, h⟩ := h
  exact ⟨k, hk, r, h.mono fun T hT φ => (hT φ).symm⟩

theorem superior_iff {a b : C.Law} {p q : ℝ × ℝ} (h : OnPositions C a b p q) : C.Superior a b ↔ CostlyTwoGroup.Beats p q := by
  obtain ⟨k, hk, r, h⟩ := h
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · obtain ⟨T, h1, h2⟩ := (h.and hp).exists
      have := h2 ψ hψ
      rw [(h1 ψ).1, (h1 ψ).2] at this
      exact le_of_mul_le_mul_left (by linarith) hk
    · obtain ⟨T, h1, h2⟩ := (h.and hs).exists
      rw [(h1 φ).1, (h1 φ).2] at h2
      exact lt_of_mul_lt_mul_left (by linarith) hk.le
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨h.mono fun T hT ψ hψ => ?_, φ, hφ, h.mono fun T hT => ?_⟩
    · rw [(hT ψ).1, (hT ψ).2]
      linarith [mul_le_mul_of_nonneg_left (hp ψ hψ) hk.le]
    · rw [(hT φ).1, (hT φ).2]
      linarith [mul_lt_mul_of_pos_left hs hk]

theorem OnPositions.of_groups [Nonempty C.State] {a b : C.Law} {p q : ℝ × ℝ} {G₁ G₂ : Finset W.Being}
    (hd : Disjoint G₁ G₂) (hne : G₁.Nonempty) (hw : ∑ c ∈ G₁, C.chance c = ∑ c ∈ G₂, C.chance c)
    (ha₁ : ∀ s, ∀ c ∈ G₁, C.welfare a s c = p.1) (ha₂ : ∀ s, ∀ c ∈ G₂, C.welfare a s c = p.2)
    (hb₁ : ∀ s, ∀ c ∈ G₁, C.welfare b s c = q.1) (hb₂ : ∀ s, ∀ c ∈ G₂, C.welfare b s c = q.2)
    (ho : ∀ s c, c ∉ G₁ → c ∉ G₂ → C.welfare a s c = C.welfare b s c) : OnPositions C a b p q := by
  classical
  have hP : 0 < ∑ s ∈ C.states, C.prob s :=
    Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩
  have hG : 0 < ∑ c ∈ G₁, C.chance c := Finset.sum_pos (fun c _ => C.chance_pos c) hne
  refine ⟨(∑ s ∈ C.states, C.prob s) * ∑ c ∈ G₁, C.chance c, mul_pos hP hG,
    fun T φ => ∑ c ∈ W.upto T \ (G₁ ∪ G₂), C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.welfare a s c), ?_⟩
  have key : ∀ (l : C.Law) (m : ℝ × ℝ), (∀ s, ∀ c ∈ G₁, C.welfare l s c = m.1) →
      (∀ s, ∀ c ∈ G₂, C.welfare l s c = m.2) →
      ∀ T φ, G₁ ∪ G₂ ⊆ W.upto T → C.value T φ l =
        (∑ s ∈ C.states, C.prob s) * (∑ c ∈ G₁, C.chance c) * (φ m.1 + φ m.2) +
          ∑ c ∈ W.upto T \ (G₁ ∪ G₂), C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s c) := by
    intro l m h1 h2 T φ hT
    have hg : ∀ (G : Finset W.Being) (u : ℝ), (∀ s, ∀ c ∈ G, C.welfare l s c = u) →
        ∑ c ∈ G, C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s c) =
          (∑ s ∈ C.states, C.prob s) * (∑ c ∈ G, C.chance c) * φ u := by
      intro G u hu
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_congr rfl fun s _ => by rw [hu s c hc], ← Finset.sum_mul]; ring
    rw [value_by_being, ← Finset.sum_sdiff hT, Finset.sum_union hd, hg G₁ _ h1, hg G₂ _ h2, ← hw]
    ring
  filter_upwards [(Filter.eventually_all_finset (G₁ ∪ G₂)).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT φ
  have hsub : G₁ ∪ G₂ ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  refine ⟨key a p ha₁ ha₂ T φ hsub, ?_⟩
  rw [key b q hb₁ hb₂ T φ hsub]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := (Finset.mem_sdiff.1 hc).2
  have he : ∀ s, C.welfare b s c = C.welfare a s c := fun s =>
    (ho s c (fun h => hc' (Finset.mem_union_left _ h)) fun h => hc' (Finset.mem_union_right _ h)).symm
  simp only [he]

theorem within_pair {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible) :
    C.JustifiedWithin {a, b} a ↔ ¬ C.Superior b a := by
  constructor
  · exact fun h => h.2.2 b hb (Or.inr rfl)
  · refine fun h => ⟨ha, Or.inl rfl, fun l' _ hl' => ?_⟩
    rcases hl' with e | e
    · rw [e]; exact superior_irrefl _
    · rw [Set.mem_singleton_iff.1 e]; exact h

variable {lC lW : C.Law} {x y c w : ℝ}

theorem cheaper_justified (h : OnPositions C lC lW (x, y - c) (x - w, y)) (hf : lC ∈ C.feasible)
    (hf' : lW ∈ C.feasible) (hcw : c < w) : C.JustifiedWithin {lC, lW} lC := by
  rw [within_pair hf hf', superior_iff h.symm]; exact cheaper_unbeaten hcw

theorem costlier_justified_iff (h : OnPositions C lC lW (x, y - c) (x - w, y)) (hf : lC ∈ C.feasible)
    (hf' : lW ∈ C.feasible) (hc : 0 < c) (hcw : c < w) : C.JustifiedWithin {lC, lW} lW ↔ y - c < x - w := by
  rw [Set.pair_comm lC lW, within_pair hf' hf, superior_iff h]; exact costlier_unbeaten_iff hc hcw

theorem equal_justified_iff (h : OnPositions C lC lW (x, y - c) (x - c, y)) (hf : lC ∈ C.feasible)
    (hf' : lW ∈ C.feasible) :
    (C.JustifiedWithin {lC, lW} lW ↔ min x (y - c) ≤ min (x - c) y) ∧
      (C.JustifiedWithin {lC, lW} lC ↔ min (x - c) y ≤ min x (y - c)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.pair_comm lC lW, within_pair hf' hf, superior_iff h]; exact equal_unbeaten_iff.1
  · rw [within_pair hf hf', superior_iff h.symm]; exact equal_unbeaten_iff.2

end InContract

namespace Example

open Lex.Checks.TwoOffices (world)

noncomputable def lev (x y c w : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then x else x - w) else if b = 1 then (if l then y - c else y) else 0

noncomputable abbrev cP (x y c w : ℝ) : Contract world := SmallTable.mk (lev x y c w)

theorem positions (x y c w : ℝ) : OnPositions (cP x y c w) true false (x, y - c) (x - w, y) := by
  have : Nonempty (cP x y c w).State := ⟨(0 : Fin 3)⟩
  refine OnPositions.of_groups (C := cP x y c w) (G₁ := {(0 : Fin 5)}) (G₂ := {(1 : Fin 5)}) (by decide) (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_
  · show ∑ _c ∈ ({(0 : Fin 5)} : Finset (Fin 5)), (1 : ℝ) = ∑ _c ∈ ({(1 : Fin 5)} : Finset (Fin 5)), (1 : ℝ)
    simp
  · intro s b hb; rw [Finset.mem_singleton.1 hb]; show lev x y c w true s 0 = x; simp [lev]
  · intro s b hb; rw [Finset.mem_singleton.1 hb]; show lev x y c w true s 1 = y - c; simp [lev]
  · intro s b hb; rw [Finset.mem_singleton.1 hb]; show lev x y c w false s 0 = x - w; simp [lev]
  · intro s b hb; rw [Finset.mem_singleton.1 hb]; show lev x y c w false s 1 = y; simp [lev]
  · intro s b h0 h1
    have h0' : b ≠ (0 : Fin 5) := fun e => h0 (by rw [e]; exact Finset.mem_singleton_self _)
    have h1' : b ≠ (1 : Fin 5) := fun e => h1 (by rw [e]; exact Finset.mem_singleton_self _)
    show lev x y c w true s b = lev x y c w false s b
    simp [lev, h0', h1']

theorem both_justified : (cP 5 0 1 2).JustifiedWithin {true, false} true ∧
    (cP 5 0 1 2).JustifiedWithin {true, false} false :=
  ⟨cheaper_justified (positions 5 0 1 2) (Set.mem_univ _) (Set.mem_univ _) (by norm_num),
    (costlier_justified_iff (positions 5 0 1 2) (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)).2
      (by norm_num)⟩

theorem cheaper_alone : (cP 0 5 1 2).JustifiedWithin {true, false} true ∧
    ¬ (cP 0 5 1 2).JustifiedWithin {true, false} false :=
  ⟨cheaper_justified (positions 0 5 1 2) (Set.mem_univ _) (Set.mem_univ _) (by norm_num), fun h => absurd
    ((costlier_justified_iff (positions 0 5 1 2) (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)).1 h)
      (by norm_num)⟩

end Example

end Lex.TwoPositions
