import Lex.Population
import Lex.CopiesPair

open Finset Filter

namespace Lex.CoreExtPopulation

open Classical

variable {W : World}

structure Pop (C : Contract W) where
  ex : C.Law → W.Being → Prop
  z : ℝ

namespace Pop

variable {C : Contract W} (P : Pop C)

noncomputable def ew (l : C.Law) (s : C.State) (b : W.Being) : ℝ := if P.ex l b then C.welfare l s b else P.z

noncomputable def value (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (P.ew l s b)

def Prefers (l l' : C.Law) : Prop := ∀ᶠ T in atTop, ∀ φ, Chooser φ → P.value T φ l' ≤ P.value T φ l

def Superior (l l' : C.Law) : Prop :=
  P.Prefers l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, P.value T φ l' < P.value T φ l

def Justified (l : C.Law) : Prop := l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ P.Superior l' l

def withZ (z' : ℝ) : Pop C := ⟨P.ex, z'⟩

theorem value_of_ew {P : Pop C} (h : ∀ l s b, P.ew l s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    P.value T φ l = C.value T φ l := by
  simp only [value, Contract.value, h]

theorem prefers_of_ew {P : Pop C} (h : ∀ l s b, P.ew l s b = C.welfare l s b) (l l' : C.Law) :
    P.Prefers l l' ↔ C.Prefers l l' := by
  simp only [Prefers, Contract.Prefers, value_of_ew h]

theorem superior_of_ew {P : Pop C} (h : ∀ l s b, P.ew l s b = C.welfare l s b) (l l' : C.Law) :
    P.Superior l l' ↔ C.Superior l l' := by
  simp only [Superior, Contract.Superior, prefers_of_ew h, value_of_ew h]

theorem justified_of_ew {P : Pop C} (h : ∀ l s b, P.ew l s b = C.welfare l s b) (l : C.Law) :
    P.Justified l ↔ C.Justified l := by
  simp only [Justified, Contract.Justified, superior_of_ew h]

theorem ew_of_all {P : Pop C} (h : ∀ l b, P.ex l b) (l : C.Law) (s : C.State) (b : W.Being) :
    P.ew l s b = C.welfare l s b := by
  simp [ew, h l b]

theorem value_of_all {P : Pop C} (h : ∀ l b, P.ex l b) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    P.value T φ l = C.value T φ l := value_of_ew (ew_of_all h) T φ l

theorem prefers_of_all {P : Pop C} (h : ∀ l b, P.ex l b) (l l' : C.Law) : P.Prefers l l' ↔ C.Prefers l l' :=
  prefers_of_ew (ew_of_all h) l l'

theorem superior_of_all {P : Pop C} (h : ∀ l b, P.ex l b) (l l' : C.Law) : P.Superior l l' ↔ C.Superior l l' :=
  superior_of_ew (ew_of_all h) l l'

theorem justified_of_all {P : Pop C} (h : ∀ l b, P.ex l b) (l : C.Law) : P.Justified l ↔ C.Justified l :=
  justified_of_ew (ew_of_all h) l

noncomputable def ofNC {z : ℝ} (N : Population.NeverCreated C z) : Pop C := ⟨N.created, z⟩

theorem ew_of_nc {z : ℝ} (N : Population.NeverCreated C z) (l : C.Law) (s : C.State) (b : W.Being) :
    (ofNC N).ew l s b = C.welfare l s b := by
  unfold ew ofNC
  split_ifs with h
  · rfl
  · exact (N.absent l s b h).symm

theorem value_of_nc {z : ℝ} (N : Population.NeverCreated C z) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    (ofNC N).value T φ l = C.value T φ l := value_of_ew (ew_of_nc N) T φ l

theorem justified_of_nc {z : ℝ} (N : Population.NeverCreated C z) (l : C.Law) :
    (ofNC N).Justified l ↔ C.Justified l := justified_of_ew (ew_of_nc N) l

theorem value_eq_cl (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    P.value T φ l = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
        (if P.ex l b then φ (C.welfare l s b) - φ P.z else 0)) +
      (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b) * φ P.z := by
  rw [value, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold ew
  split_ifs <;> ring

theorem sub_indep_level {l l' : C.Law} (hsame : ∀ b, P.ex l b ↔ P.ex l' b) (z' : ℝ) (T : ℕ) (φ : ℝ → ℝ) :
    (P.withZ z').value T φ l - (P.withZ z').value T φ l' = P.value T φ l - P.value T φ l' := by
  simp only [value, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  unfold ew withZ
  by_cases h : P.ex l b
  · rw [if_pos h, if_pos ((hsame b).1 h), if_pos h, if_pos ((hsame b).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((hsame b).2 h')), if_neg h, if_neg (fun h' => h ((hsame b).2 h'))]
    ring

theorem prefers_indep_level {l l' : C.Law} (hsame : ∀ b, P.ex l b ↔ P.ex l' b) (z' : ℝ) :
    (P.withZ z').Prefers l l' ↔ P.Prefers l l' := by
  have k : ∀ T φ, ((P.withZ z').value T φ l' ≤ (P.withZ z').value T φ l ↔ P.value T φ l' ≤ P.value T φ l) :=
    fun T φ => by
      rw [← sub_nonneg, sub_indep_level P hsame z' T φ, sub_nonneg]
  simp only [Prefers, k]

theorem value_le_of_ew {l l' : C.Law} (h : ∀ s b, P.ew l' s b ≤ P.ew l s b) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (T : ℕ) : P.value T φ l' ≤ P.value T φ l :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (Contract.weight_pos s b).le

theorem superior_of_ew_pareto {l l' : C.Law} (h : ∀ s b, P.ew l' s b ≤ P.ew l s b)
    (hlt : ∃ s b, P.ew l' s b < P.ew l s b) : P.Superior l l' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => P.value_le_of_ew h hφ T, id, chooser_id, ?_⟩
  obtain ⟨s, b, hb⟩ := hlt
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h s c) (Contract.weight_pos s c).le) ?_
  exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (Contract.weight_pos s b)⟩

theorem not_justified_of_superior {l l' : C.Law} (hl : l ∈ C.feasible) (h : P.Superior l l') :
    ¬ P.Justified l' := fun hj => hj.2 l hl h

theorem creation_below_rejected {lC lN : C.Law} {b : W.Being} (hN : lN ∈ C.feasible) (hC : P.ex lC b)
    (hnot : ¬ P.ex lN b) (hle : ∀ s, C.welfare lC s b ≤ P.z) (hlt : ∃ s, C.welfare lC s b < P.z)
    (hrest : ∀ s c, c ≠ b → P.ew lC s c ≤ P.ew lN s c) : P.Superior lN lC ∧ ¬ P.Justified lC := by
  have hb : ∀ s, P.ew lC s b = C.welfare lC s b := fun s => by simp [ew, hC]
  have hb' : ∀ s, P.ew lN s b = P.z := fun s => by simp [ew, hnot]
  have hsup : P.Superior lN lC := by
    refine P.superior_of_ew_pareto (fun s c => ?_) ?_
    · by_cases hc : c = b
      · subst hc; rw [hb, hb']; exact hle s
      · exact hrest s c hc
    · obtain ⟨s, hs⟩ := hlt
      exact ⟨s, b, by rw [hb, hb']; exact hs⟩
  exact ⟨hsup, P.not_justified_of_superior hN hsup⟩

theorem ban_rejected_of_never {lA lB : C.Law} {x : W.Being} (hA : lA ∈ C.feasible)
    (hx : ∀ s, P.ew lB s x ≤ P.ew lA s x) (hgain : ∃ s, P.ew lB s x < P.ew lA s x)
    (hrest : ∀ s b, b ≠ x → P.ew lB s b ≤ P.ew lA s b) : P.Superior lA lB ∧ ¬ P.Justified lB := by
  have hsup : P.Superior lA lB := by
    refine P.superior_of_ew_pareto (fun s b => ?_) (hgain.imp fun s hs => ⟨x, hs⟩)
    by_cases hb : b = x
    · subst hb; exact hx s
    · exact hrest s b hb
  exact ⟨hsup, P.not_justified_of_superior hA hsup⟩

theorem ban_rejected_of_cc {lA lB : C.Law} {x j : W.Being} (hA : lA ∈ C.feasible) (hjA : ¬ P.ex lA j)
    (hjB : P.ex lB j) (hx : ∀ s, P.ew lB s x ≤ P.ew lA s x) (hgain : ∃ s, P.ew lB s x < P.ew lA s x)
    (hcc : ∀ s, C.welfare lB s j ≤ P.z) (hrest : ∀ s b, b ≠ x → b ≠ j → P.ew lB s b ≤ P.ew lA s b) :
    P.Superior lA lB ∧ ¬ P.Justified lB := by
  have hjle : ∀ s, P.ew lB s j ≤ P.ew lA s j := fun s => by
    simp only [ew, if_pos hjB, if_neg hjA]; exact hcc s
  refine ban_rejected_of_never P hA hx hgain fun s b hb => ?_
  by_cases hbj : b = j
  · subst hbj; exact hjle s
  · exact hrest s b hb hbj

theorem ban_weakly_preferred {lA lB : C.Law} {x j : W.Being} (hxj : x ≠ j) (hxA : P.ex lA x) (hxB : P.ex lB x)
    (hjA : ¬ P.ex lA j) (hjB : P.ex lB j) {a c u : ℝ} (ha : ∀ s, C.welfare lA s x = a)
    (hc' : ∀ s, C.welfare lB s x = a - c) (hu : ∀ s, C.welfare lB s j = u) (hc : 0 ≤ c) (hza : P.z ≤ a - c)
    (hcu : P.z + c ≤ u) (hch : C.chance x ≤ C.chance j)
    (hrest : ∀ s b, b ≠ x → b ≠ j → P.ew lA s b ≤ P.ew lB s b) : P.Prefers lB lA := by
  have eAx : ∀ s, P.ew lA s x = a := fun s => by simp [ew, hxA, ha s]
  have eBx : ∀ s, P.ew lB s x = a - c := fun s => by simp [ew, hxB, hc' s]
  have eAj : ∀ s, P.ew lA s j = P.z := fun s => by simp [ew, hjA]
  have eBj : ∀ s, P.ew lB s j = u := fun s => by simp [ew, hjB, hu s]
  refine (Contract.eventually_mem_pair x j).mono fun T hT φ hφ => ?_
  refine Finset.sum_le_sum fun s _ => ?_
  have hw : ∀ b, 0 ≤ C.prob s * C.chance b := fun b => (Contract.weight_pos s b).le
  refine CopiesPair.sum_pair_le_w hT.1 hT.2 hxj (fun b => C.prob s * C.chance b) (fun b => φ (P.ew lA s b))
    (fun b => φ (P.ew lB s b)) hw ?_ fun b _ hbx hbj => hφ.1 (hrest s b hbx hbj)
  simp only [eAx, eBx, eAj, eBj]
  have h1 : φ a - φ (a - c) ≤ φ (P.z + c) - φ P.z :=
    Contract.chooser_incr hφ hza (by linarith) (by ring)
  have h2 : φ (P.z + c) ≤ φ u := hφ.1 hcu
  have h3 : 0 ≤ φ a - φ (a - c) := sub_nonneg.2 (hφ.1 (by linarith))
  have hp := C.prob_pos s
  have hcx := C.chance_pos x
  have k1 : C.chance x * (φ a - φ (a - c)) ≤ C.chance j * (φ u - φ P.z) := by
    calc C.chance x * (φ a - φ (a - c)) ≤ C.chance j * (φ a - φ (a - c)) := mul_le_mul_of_nonneg_right hch h3
      _ ≤ C.chance j * (φ u - φ P.z) :=
        mul_le_mul_of_nonneg_left (by linarith) (C.chance_pos j).le
  have k2 := mul_le_mul_of_nonneg_left k1 hp.le
  nlinarith [k2]

end Pop

end Lex.CoreExtPopulation
