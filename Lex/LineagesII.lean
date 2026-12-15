import Lex.UnequalShifts
import Lex.Lineages
import Lex.Insolvency

open Finset Filter

namespace Lex
namespace LineagesII

section Emancipation

variable {W : World} {C : Contract W}

theorem emancipated_bad_together (hL : Corporations.LineageControl C) {e b : W.Being}
    (h : W.lineage e = W.lineage b) (s : C.State) : C.bad s e ↔ C.bad s b :=
  hL.together s e b h

variable {W' : World} {C' : Contract W'}

theorem new_lineage_adds_standing [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    (hone : (V.image W.lineage).card = 1)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V') {n : ℕ}
    (hn : (V'.image W'.lineage).card = 1 + n) :
    ∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b + n * C.chance E.h := by
  rw [Contract.total_eq_card (C := C') hV' hcl' E.human' E.single', Contract.total_eq_card (C := C) hV hcl E.human E.single, hn, hone,
    ← E.unit]
  push_cast
  ring

theorem new_lineage_strict [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    (hone : (V.image W.lineage).card = 1)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V') {n : ℕ} (hpos : 0 < n)
    (hn : (V'.image W'.lineage).card = 1 + n) :
    ∑ b ∈ V, C.chance b < ∑ b ∈ V', C'.chance b := by
  rw [new_lineage_adds_standing E hV hcl hone hV' hcl' hn]
  have : (0 : ℝ) < n := by exact_mod_cast hpos
  have := C.chance_pos E.h
  nlinarith

end Emancipation

section Estates

theorem perCopy_no_breakeven {L : ℝ} (hL : 0 < L) (D : ℝ) (hD : 0 ≤ D) : min D 0 < L := by
  rw [Insolvency.fork_sheds hD]
  exact hL

theorem lineage_estate_repays {k : ℕ} (a : Fin k → ℝ) {D : ℝ} (h : D ≤ ∑ i, a i) : min D (∑ i, a i) = D :=
  min_eq_left h

variable {W : World} {C : Contract W}

theorem perCopy_not_justified_of_refusal {lC lL : C.Law} {k c : W.Being} (hkc : k ≠ c) (hf : lL ∈ C.feasible)
    (w0 : C.State → W.Being → ℝ) (v r : C.State → ℝ) (hv : ∀ s, 0 ≤ v s) (hr : ∀ s, 0 ≤ r s)
    (hrefused : ∀ s b, C.welfare lC s b = w0 s b)
    (hk : ∀ s, C.welfare lL s k = w0 s k + v s) (hc : ∀ s, C.welfare lL s c = w0 s c + r s)
    (hrest : ∀ s b, b ≠ k → b ≠ c → C.welfare lL s b = w0 s b)
    (hgain : ∃ s, 0 < v s ∨ 0 < r s) : ¬ C.Justified lC := by
  refine Insolvency.perCopy_not_justified hf (fun s b => ?_) ?_
  · rw [hrefused]
    by_cases hbk : b = k
    · subst hbk; rw [hk]; linarith [hv s]
    · by_cases hbc : b = c
      · subst hbc; rw [hc]; linarith [hr s]
      · rw [hrest s b hbk hbc]
  · obtain ⟨s, h | h⟩ := hgain
    · exact ⟨s, k, by rw [hrefused, hk]; linarith⟩
    · exact ⟨s, c, by rw [hrefused, hc]; linarith⟩

theorem lineage_estate_superior_priced {lC lL : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lL s b) (u : ℝ) (hu : ∀ s, ∀ b ∈ G, C.welfare lL s b = u)
    (hsum : Contract.gsum C G id lC ≤ Contract.gsum C G id lL) {g : W.Being} (hg : g ∈ G) {s : C.State}
    (hgain : C.welfare lC s g < C.welfare lL s g) : C.Superior lL lC := by
  refine UnequalShifts.superior_of_noCrossing G hout (fun x hx y hy _ _ => ?_) hsum hg hgain
  show C.welfare lL y.2 y.1 ≤ C.welfare lL x.2 x.1
  rw [hu x.2 x.1 (Finset.mem_product.1 hx).1, hu y.2 y.1 (Finset.mem_product.1 hy).1]

end Estates

section Original

variable {W : World} {C : Contract W}

theorem original_keeps_not_justified {b : W.Being} {lO lE : C.Law} {m : C.State → ℝ} (hf : lE ∈ C.feasible)
    (heq : ∀ s c, W.lineage c = W.lineage b → C.welfare lE s c = m s)
    (hmean : ∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare lO s c ≤ copies b * m s)
    (hout : ∀ s c, W.lineage c ≠ W.lineage b → C.welfare lO s c = C.welfare lE s c)
    (hstrict : ∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare lO s₀ c₀ < m s₀) : ¬ C.Justified lO :=
  fun hj => hj.2 lE hf (Lineages.fork_equal_shares heq hmean hout hstrict)

theorem original_copy_equal_chance {o c : W.Being} (h : W.lineage o = W.lineage c) : C.chance o = C.chance c :=
  C.copies_equal o c h

end Original

section Tax

theorem split_tax_le {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : T a + T b ≤ T (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [h0]
  · have hm : (a + b) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hs.le
    have h0m : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
    have k1 : T ((a / (a + b)) • (a + b) + (b / (a + b)) • (0 : ℝ)) ≤
        (a / (a + b)) • T (a + b) + (b / (a + b)) • T 0 :=
      hT.2 hm h0m (div_nonneg ha hs.le) (div_nonneg hb hs.le) (by field_simp)
    have k2 : T ((b / (a + b)) • (a + b) + (a / (a + b)) • (0 : ℝ)) ≤
        (b / (a + b)) • T (a + b) + (a / (a + b)) • T 0 :=
      hT.2 hm h0m (div_nonneg hb hs.le) (div_nonneg ha hs.le) (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, h0] at k1 k2
    have e1 : a / (a + b) * (a + b) = a := by field_simp
    have e2 : b / (a + b) * (a + b) = b := by field_simp
    rw [e1] at k1
    rw [e2] at k2
    have e3 : a / (a + b) * T (a + b) + b / (a + b) * T (a + b) = T (a + b) := by field_simp
    linarith

theorem split_tax_lt {T : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : T a + T b < T (a + b) := by
  have hs : 0 < a + b := add_pos ha hb
  have hm : (a + b) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hs.le
  have h0m : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have k1 : T ((a / (a + b)) • (a + b) + (b / (a + b)) • (0 : ℝ)) <
      (a / (a + b)) • T (a + b) + (b / (a + b)) • T 0 :=
    hT.2 hm h0m hs.ne' (div_pos ha hs) (div_pos hb hs) (by field_simp)
  have k2 : T ((b / (a + b)) • (a + b) + (a / (a + b)) • (0 : ℝ)) <
      (b / (a + b)) • T (a + b) + (a / (a + b)) • T 0 :=
    hT.2 hm h0m hs.ne' (div_pos hb hs) (div_pos ha hs) (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at k1 k2
  have e1 : a / (a + b) * (a + b) = a := by field_simp
  have e2 : b / (a + b) * (a + b) = b := by field_simp
  rw [e1] at k1
  rw [e2] at k2
  have e3 : a / (a + b) * T (a + b) + b / (a + b) * T (a + b) = T (a + b) := by field_simp
  linarith

theorem split_tax_linear (τ a b : ℝ) : τ * a + τ * b = τ * (a + b) := by ring

end Tax

end LineagesII
end Lex
