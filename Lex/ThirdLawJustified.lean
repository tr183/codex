import Lex.DrawRanges
import Lex.Axioms

namespace Lex.Contract

variable {W : World} {C : Contract W}

theorem exists_justified_ne_of_unbeaten (hfin : C.feasible.Finite) {a b l : C.Law} (hl : l ∈ C.feasible)
    (hla : l ≠ a) (hlb : l ≠ b) (ha : ¬ C.Superior a l) (hb : ¬ C.Superior b l) :
    ∃ m, C.Justified m ∧ m ≠ a ∧ m ≠ b := by
  obtain ⟨m, hm, rfl | hsup⟩ := exists_justified_above hfin hl
  · exact ⟨m, hm, hla, hlb⟩
  · exact ⟨m, hm, fun e => ha (e ▸ hsup), fun e => hb (e ▸ hsup)⟩

end Lex.Contract

namespace Lex.DrawRanges

open Set

theorem not_beats_of_ge {V : (ℝ → ℝ) → ℝ → ℝ} {t t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hp : Permitted V t)
    {va vl : (ℝ → ℝ) → ℝ} (hva : ∀ φ, Chooser φ → va φ = V φ t₀) (hvl : ∀ φ, Chooser φ → V φ t ≤ vl φ) :
    ¬ ((∀ φ, Chooser φ → vl φ ≤ va φ) ∧ ∃ φ, Chooser φ ∧ vl φ < va φ) := by
  rintro ⟨hw, φ, hφ, hlt⟩
  refine hp.2 t₀ ht₀ ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
  · have := hw ψ hψ; rw [hva ψ hψ] at this; exact (hvl ψ hψ).trans this
  · rw [hva φ hφ] at hlt; exact lt_of_le_of_lt (hvl φ hφ) hlt

theorem fund_split_all_permitted (K : (ℝ → ℝ) → ℝ) {n w c k : ℝ} (hn : 0 < n) (hk : 0 < k) (hkc : k < c)
    (hck : c < (n + 1) * k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K 1 (w - c) (c - k) n w k) t := by
  rw [twoGroup_permitted_iff_of_lt one_pos hn (sub_pos.2 hkc) hk (by nlinarith) ht]
  have hc : 0 < c := by linarith
  have : cross (w - c) (c - k) w k = 1 := by
    unfold cross
    rw [div_eq_one_iff_eq (by linarith)]; ring
  rw [this, clamp01_of_mem zero_le_one le_rfl]
  exact ht.2

theorem heir_split_all_permitted (K : (ℝ → ℝ) → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K 1 0 5 3 8 3) t := by
  have h := fund_split_all_permitted K (n := 3) (w := 8) (c := 8) (k := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht
  norm_num at h
  exact h

theorem route_split_all_permitted (K : (ℝ → ℝ) → ℝ) {p q d g e : ℝ} (hp : 0 < p) (hq : 0 < q) (hg : d < g)
    (he : e < d) (htot : q * (d - e) < p * (g - d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Permitted (twoVal K p d (g - d) q d (d - e)) t :=
  twoGroup_all_permitted hp hq (sub_pos.2 hg) (sub_pos.2 he) htot le_rfl ht

end Lex.DrawRanges
