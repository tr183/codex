import Lex.CareErrorsShips

namespace Lex.RangesCivil

open CareErrors CareErrorsShips

theorem proj_between {lo hi a c : ℝ} (h1 : lo ≤ a) (h2 : a ≤ hi) :
    (a ≤ max lo (min hi c) ∧ max lo (min hi c) ≤ c) ∨ (c ≤ max lo (min hi c) ∧ max lo (min hi c) ≤ a) := by
  rcases le_total a c with h | h
  · left
    exact ⟨le_max_of_le_right (le_min h2 h), max_le (h1.trans h) (min_le_right _ _)⟩
  · right
    have hc : min hi c = c := min_eq_right (h.trans h2)
    rw [hc]
    exact ⟨le_max_right _ _, max_le h1 h⟩

section Veil

variable {W : World} {C : Contract W}

def gap (w0 : C.State → W.Being → ℝ) (v j : C.State → W.Being) (L : C.State → ℝ) (x : C.State → ℝ)
    (s : C.State) : ℝ :=
  (w0 s (v s) - x s * L s) - (w0 s (j s) - (1 - x s) * L s)

def Toward (gA gB : ℝ) : Prop := (0 ≤ gB ∧ gB ≤ gA) ∨ (gA ≤ gB ∧ gB ≤ 0)

theorem toward_level_prefers (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a a' : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s))
    (hA : SplitLaw C lA w0 v j L a) (hB : SplitLaw C lB w0 v j L a')
    (hc : ∀ s, Toward (gap w0 v j L a s) (gap w0 v j L a' s)) : C.Prefers lB lA := by
  classical
  let r : C.State → W.Being := fun s => if 0 ≤ gap w0 v j L a s then j s else v s
  let p : C.State → W.Being := fun s => if 0 ≤ gap w0 v j L a s then v s else j s
  let t : C.State → ℝ := fun s => if 0 ≤ gap w0 v j L a s then (a' s - a s) * L s else (a s - a' s) * L s
  refine transfer_prefers S r p t (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s b h1 h2 => ?_) (fun s => ?_) (fun s => ?_)
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, h, ite_true, ite_false] <;>
      first | exact hv s | exact hj s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [p, h, ite_true, ite_false] <;>
      first | exact hv s | exact hj s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, h, ite_true, ite_false]
    · exact (hvj s).symm
    · exact hvj s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, h, ite_true, ite_false]
    · exact (hch s).symm
    · exact hch s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, t, h, ite_true, ite_false]
    · rw [(hB s).2.1, (hA s).2.1]; ring
    · rw [(hB s).1, (hA s).1]; ring
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [p, t, h, ite_true, ite_false]
    · rw [(hB s).1, (hA s).1]; ring
    · rw [(hB s).2.1, (hA s).2.1]; ring
  · have hb : b ≠ v s ∧ b ≠ j s := by
      by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, h, ite_true, ite_false] at h1 h2
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩
    rw [(hB s).2.2 b hb.1 hb.2, (hA s).2.2 b hb.1 hb.2]
  · have hcs := hc s
    unfold Toward gap at hcs
    by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [t, h, ite_true, ite_false] <;> unfold gap at h
    · rcases hcs with hh | hh <;> nlinarith
    · rcases hcs with hh | hh <;> nlinarith
  · have hcs := hc s
    unfold Toward gap at hcs
    by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, t, h, ite_true, ite_false] <;> unfold gap at h
    · rw [(hA s).1, (hA s).2.1]
      rcases hcs with hh | hh <;> nlinarith
    · rw [(hA s).1, (hA s).2.1]
      rcases hcs with hh | hh <;> nlinarith

theorem toward_level_superior (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a a' : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s))
    (hA : SplitLaw C lA w0 v j L a) (hB : SplitLaw C lB w0 v j L a')
    (hc : ∀ s, Toward (gap w0 v j L a s) (gap w0 v j L a' s)) {s0 : C.State} (hL0 : 0 < L s0)
    (ha0 : a s0 ≠ a' s0) (hf : lB ∈ C.feasible) : C.Superior lB lA ∧ ¬ C.Justified lA := by
  classical
  let r : C.State → W.Being := fun s => if 0 ≤ gap w0 v j L a s then j s else v s
  let p : C.State → W.Being := fun s => if 0 ≤ gap w0 v j L a s then v s else j s
  let t : C.State → ℝ := fun s => if 0 ≤ gap w0 v j L a s then (a' s - a s) * L s else (a s - a' s) * L s
  have hd : gap w0 v j L a s0 - gap w0 v j L a' s0 = 2 * (a' s0 - a s0) * L s0 := by unfold gap; ring
  have hne : gap w0 v j L a s0 ≠ gap w0 v j L a' s0 := by
    intro e
    have : 2 * (a' s0 - a s0) * L s0 = 0 := by rw [← hd, e, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact ha0 (by linarith)
    · exact hL0.ne' h
  refine transfer_superior S r p t (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s b h1 h2 => ?_) (fun s => ?_) (fun s => ?_) (s0 := s0) ?_ ?_ hf
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, h, ite_true, ite_false] <;>
      first | exact hv s | exact hj s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [p, h, ite_true, ite_false] <;>
      first | exact hv s | exact hj s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, h, ite_true, ite_false]
    · exact (hvj s).symm
    · exact hvj s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, h, ite_true, ite_false]
    · exact (hch s).symm
    · exact hch s
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, t, h, ite_true, ite_false]
    · rw [(hB s).2.1, (hA s).2.1]; ring
    · rw [(hB s).1, (hA s).1]; ring
  · by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [p, t, h, ite_true, ite_false]
    · rw [(hB s).1, (hA s).1]; ring
    · rw [(hB s).2.1, (hA s).2.1]; ring
  · have hb : b ≠ v s ∧ b ≠ j s := by
      by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, h, ite_true, ite_false] at h1 h2
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩
    rw [(hB s).2.2 b hb.1 hb.2, (hA s).2.2 b hb.1 hb.2]
  · have hcs := hc s
    unfold Toward gap at hcs
    by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [t, h, ite_true, ite_false] <;> unfold gap at h
    · rcases hcs with hh | hh <;> nlinarith
    · rcases hcs with hh | hh <;> nlinarith
  · have hcs := hc s
    unfold Toward gap at hcs
    by_cases h : 0 ≤ gap w0 v j L a s <;> simp only [r, p, t, h, ite_true, ite_false] <;> unfold gap at h
    · rw [(hA s).1, (hA s).2.1]
      rcases hcs with hh | hh <;> nlinarith
    · rw [(hA s).1, (hA s).2.1]
      rcases hcs with hh | hh <;> nlinarith
  · have hcs := hc s0
    unfold Toward at hcs
    by_cases h : 0 ≤ gap w0 v j L a s0 <;> simp only [t, h, ite_true, ite_false]
    · rcases hcs with hh | hh
      · have : gap w0 v j L a' s0 < gap w0 v j L a s0 := lt_of_le_of_ne hh.2 (Ne.symm hne)
        unfold gap at this
        nlinarith
      · exact (hne (le_antisymm (by linarith [hh.1, hh.2]) (by linarith [hh.1, hh.2]))).elim
    · rcases hcs with hh | hh
      · exact absurd (hh.1.trans hh.2) h
      · have : gap w0 v j L a s0 < gap w0 v j L a' s0 := lt_of_le_of_ne hh.1 hne
        unfold gap at this
        nlinarith
  · have hcs := hc s0
    unfold Toward at hcs
    by_cases h : 0 ≤ gap w0 v j L a s0 <;> simp only [r, p, t, h, ite_true, ite_false]
    · rw [(hA s0).1, (hA s0).2.1]
      rcases hcs with hh | hh
      · have : gap w0 v j L a' s0 < gap w0 v j L a s0 := lt_of_le_of_ne hh.2 (Ne.symm hne)
        unfold gap at this hh
        nlinarith
      · exact (hne (le_antisymm (by linarith [hh.1, hh.2]) (by linarith [hh.1, hh.2]))).elim
    · rw [(hA s0).1, (hA s0).2.1]
      rcases hcs with hh | hh
      · exact absurd (hh.1.trans hh.2) h
      · have : gap w0 v j L a s0 < gap w0 v j L a' s0 := lt_of_le_of_ne hh.1 hne
        unfold gap at this hh
        nlinarith

theorem nearest_toward {w0 : C.State → W.Being → ℝ} {v j : C.State → W.Being} {L a c lo hi : C.State → ℝ}
    (hL : ∀ s, 0 ≤ L s) (hlev : ∀ s, 0 < L s → 2 * c s * L s = L s + w0 s (v s) - w0 s (j s))
    (hlo : ∀ s, lo s ≤ a s) (hhi : ∀ s, a s ≤ hi s) (s : C.State) :
    Toward (gap w0 v j L a s) (gap w0 v j L (fun s => max (lo s) (min (hi s) (c s))) s) := by
  unfold Toward gap
  rcases (hL s).lt_or_eq with hpos | h0
  · have e := hlev s hpos
    rcases proj_between (hlo s) (hhi s) (c := c s) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  · rw [← h0]
    simp only [mul_zero, sub_zero]
    rcases le_total 0 (w0 s (v s) - w0 s (j s)) with h | h
    · left; exact ⟨h, le_rfl⟩
    · right; exact ⟨le_rfl, h⟩

theorem nearest_level_prefers (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a c lo hi : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s)) (hL : ∀ s, 0 ≤ L s)
    (hlev : ∀ s, 0 < L s → 2 * c s * L s = L s + w0 s (v s) - w0 s (j s))
    (hlo : ∀ s, lo s ≤ a s) (hhi : ∀ s, a s ≤ hi s) (hA : SplitLaw C lA w0 v j L a)
    (hB : SplitLaw C lB w0 v j L fun s => max (lo s) (min (hi s) (c s))) : C.Prefers lB lA :=
  toward_level_prefers S hv hj hvj hch hA hB (nearest_toward hL hlev hlo hhi)

theorem nearest_level_superior (S : Finset W.Being) {lA lB : C.Law} {w0 : C.State → W.Being → ℝ}
    {v j : C.State → W.Being} {L a c lo hi : C.State → ℝ} (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S)
    (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s)) (hL : ∀ s, 0 ≤ L s)
    (hlev : ∀ s, 0 < L s → 2 * c s * L s = L s + w0 s (v s) - w0 s (j s))
    (hlo : ∀ s, lo s ≤ a s) (hhi : ∀ s, a s ≤ hi s) (hA : SplitLaw C lA w0 v j L a)
    (hB : SplitLaw C lB w0 v j L fun s => max (lo s) (min (hi s) (c s))) {s0 : C.State} (hL0 : 0 < L s0)
    (ha0 : a s0 ≠ max (lo s0) (min (hi s0) (c s0))) (hf : lB ∈ C.feasible) :
    C.Superior lB lA ∧ ¬ C.Justified lA :=
  toward_level_superior S hv hj hvj hch hA hB (nearest_toward hL hlev hlo hhi) hL0 ha0 hf

end Veil

def lenV (se sh s2 k : ℝ) : ℝ := se + (1 - k) ^ 2 * sh + k ^ 2 * s2

noncomputable def surplus (r V b : ℝ) : ℝ := b - b ^ 2 / 2 - r / 2 * b ^ 2 * V

theorem lenV_sub {se sh s2 k : ℝ} (h : 0 < sh + s2) :
    lenV se sh s2 k - lenV se sh s2 (sh / (sh + s2)) = (sh + s2) * (k - sh / (sh + s2)) ^ 2 := by
  unfold lenV
  field_simp
  ring

theorem surplus_le_best {r V b : ℝ} (hr : 0 ≤ r) (hV : 0 ≤ V) : surplus r V b ≤ 1 / (2 * (1 + r * V)) := by
  have hpos : 0 < 1 + r * V := by nlinarith [mul_nonneg hr hV]
  have key : 1 / (2 * (1 + r * V)) - (b - b ^ 2 / 2 - r / 2 * b ^ 2 * V) =
      (1 + r * V) / 2 * (b - 1 / (1 + r * V)) ^ 2 := by
    field_simp
    ring
  unfold surplus
  rw [← sub_nonneg, key]
  positivity

theorem surplus_best {r V : ℝ} (hr : 0 ≤ r) (hV : 0 ≤ V) :
    surplus r V (1 / (1 + r * V)) = 1 / (2 * (1 + r * V)) := by
  have hpos : 0 < 1 + r * V := by nlinarith [mul_nonneg hr hV]
  unfold surplus
  field_simp
  ring

theorem mandated_beaten {r se sh s2 k b : ℝ} (hr : 0 < r) (hse : 0 ≤ se) (hsh : 0 ≤ sh) (hs2 : 0 ≤ s2)
    (h : 0 < sh + s2) (hk : k ≠ sh / (sh + s2)) :
    surplus r (lenV se sh s2 k) b <
      surplus r (lenV se sh s2 (sh / (sh + s2))) (1 / (1 + r * lenV se sh s2 (sh / (sh + s2)))) := by
  set ks := sh / (sh + s2)
  have hV0 : 0 ≤ lenV se sh s2 ks := by
    unfold lenV; positivity
  have hd := lenV_sub (se := se) (k := k) h
  have hsq : 0 < (k - ks) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hk)))
  have hlt : lenV se sh s2 ks < lenV se sh s2 k := by nlinarith
  rw [surplus_best hr.le hV0]
  refine lt_of_le_of_lt (surplus_le_best hr.le (by linarith)) ?_
  have h1 : 0 < 1 + r * lenV se sh s2 ks := by nlinarith [mul_nonneg hr.le hV0]
  have h2 : 1 + r * lenV se sh s2 ks < 1 + r * lenV se sh s2 k := by nlinarith
  apply one_div_lt_one_div_of_lt (by linarith)
  linarith

end Lex.RangesCivil
