import Mathlib

open Finset

namespace NoChoiceCourts

structure Veil (L S B : Type*) [Fintype S] [Fintype B] where
  w : L → S → B → ℝ
  p : S → ℝ
  p_nonneg : ∀ s, 0 ≤ p s

variable {L S B : Type*} [Fintype S] [Fintype B]

def value (V : Veil L S B) (φ : ℝ → ℝ) (l : L) : ℝ := ∑ s, ∑ b, V.p s * φ (V.w l s b)

def Prefers (F : Set (ℝ → ℝ)) (V : Veil L S B) (l m : L) : Prop := ∀ φ ∈ F, value V φ m ≤ value V φ l

def Superior (F : Set (ℝ → ℝ)) (V : Veil L S B) (l m : L) : Prop :=
  Prefers F V l m ∧ ∃ φ ∈ F, value V φ m < value V φ l

def Justified (F : Set (ℝ → ℝ)) (V : Veil L S B) (M : Set L) (l : L) : Prop :=
  l ∈ M ∧ ∀ m ∈ M, ¬ Superior F V m l

theorem value_le_of_pointwise (V : Veil L S B) {φ : ℝ → ℝ} (hφ : Monotone φ) {c o : L}
    (h : ∀ s b, V.w c s b ≤ V.w o s b) : value V φ c ≤ value V φ o :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ (h s b)) (V.p_nonneg s)

theorem superior_transfer {F : Set (ℝ → ℝ)} (hF : ∀ φ ∈ F, Monotone φ) (V : Veil L S B) {c o l : L}
    (hdom : ∀ s b, V.w c s b ≤ V.w o s b) (h : Superior F V c l) : Superior F V o l := by
  refine ⟨fun φ hφ => (h.1 φ hφ).trans (value_le_of_pointwise V (hF φ hφ) hdom), ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := h.2
  exact ⟨φ, hφ, lt_of_lt_of_le hlt (value_le_of_pointwise V (hF φ hφ) hdom)⟩

theorem removal_idle {F : Set (ℝ → ℝ)} (hF : ∀ φ ∈ F, Monotone φ) (V : Veil L S B) {M : Set L} {c o l : L}
    (ho : o ∈ M) (hdom : ∀ s b, V.w c s b ≤ V.w o s b) (hl : l ≠ c) :
    Justified F V (insert c M) l ↔ Justified F V M l := by
  constructor
  · rintro ⟨hlM, hno⟩
    refine ⟨?_, fun m hm => hno m (Set.mem_insert_of_mem c hm)⟩
    rcases hlM with h | h
    · exact absurd h hl
    · exact h
  · rintro ⟨hlM, hno⟩
    refine ⟨Set.mem_insert_of_mem c hlM, fun m hm hsup => ?_⟩
    rcases hm with rfl | hm
    · exact hno o ho (superior_transfer hF V hdom hsup)
    · exact hno m hm hsup

theorem dominated_not_justified {F : Set (ℝ → ℝ)} (hF : ∀ φ ∈ F, Monotone φ) (V : Veil L S B) {M : Set L}
    {c o : L} (ho : o ∈ M) (hdom : ∀ s b, V.w c s b ≤ V.w o s b)
    (hs : ∃ φ ∈ F, value V φ c < value V φ o) : ¬ Justified F V M c :=
  fun h => h.2 o ho ⟨fun φ hφ => value_le_of_pointwise V (hF φ hφ) hdom, hs⟩

theorem superior_of_pointwise {F : Set (ℝ → ℝ)} (hF : ∀ φ ∈ F, Monotone φ) (V : Veil L S B) {l m : L}
    (hle : ∀ s b, V.w m s b ≤ V.w l s b) {φ₀ : ℝ → ℝ} (hφ₀ : φ₀ ∈ F) (hst : StrictMono φ₀)
    {s₀ : S} {b₀ : B} (hp : 0 < V.p s₀) (hlt : V.w m s₀ b₀ < V.w l s₀ b₀) : Superior F V l m := by
  refine ⟨fun φ hφ => value_le_of_pointwise V (hF φ hφ) hle, φ₀, hφ₀, ?_⟩
  unfold value
  apply Finset.sum_lt_sum
  · intro s _
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hst.monotone (hle s b)) (V.p_nonneg s)
  · refine ⟨s₀, Finset.mem_univ _, ?_⟩
    apply Finset.sum_lt_sum
    · intro b _
      exact mul_le_mul_of_nonneg_left (hst.monotone (hle s₀ b)) (V.p_nonneg s₀)
    · exact ⟨b₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hst hlt) hp⟩

structure FeeLevel (S B : Type*) where
  base : S → B → ℝ
  gain : S → B → ℝ
  fee : S → B → ℝ
  answer : S → B → ℝ
  answer_nonneg : ∀ s b, 0 ≤ answer s b

open Classical in

noncomputable def FeeLevel.opened (F : FeeLevel S B) (s : S) (b : B) : ℝ :=
  F.base s b + (if F.fee s b ≤ F.gain s b then F.gain s b - F.fee s b else 0) + F.answer s b

theorem feeLevel_ge_closed (F : FeeLevel S B) (s : S) (b : B) : F.base s b ≤ F.opened s b := by
  unfold FeeLevel.opened
  have h := F.answer_nonneg s b
  split_ifs with hf
  · linarith
  · linarith

theorem feeLevel_gt_closed (F : FeeLevel S B) {s : S} {b : B} (hp : F.fee s b < F.gain s b) :
    F.base s b < F.opened s b := by
  unfold FeeLevel.opened
  have h := F.answer_nonneg s b
  rw [if_pos hp.le]
  linarith

theorem closed_level_idle {Fam : Set (ℝ → ℝ)} (hF : ∀ φ ∈ Fam, Monotone φ) (V : Veil L S B) (F : FeeLevel S B)
    {M : Set L} {c o : L} (hc : ∀ s b, V.w c s b = F.base s b) (hop : ∀ s b, V.w o s b = F.opened s b)
    (ho : o ∈ M) :
    (∀ l, l ≠ c → (Justified Fam V (insert c M) l ↔ Justified Fam V M l)) ∧
    (∀ {φ₀ : ℝ → ℝ}, φ₀ ∈ Fam → StrictMono φ₀ → ∀ {s₀ : S} {b₀ : B}, 0 < V.p s₀ →
      F.fee s₀ b₀ < F.gain s₀ b₀ → Superior Fam V o c) := by
  have hdom : ∀ s b, V.w c s b ≤ V.w o s b := fun s b => by
    rw [hc, hop]; exact feeLevel_ge_closed F s b
  refine ⟨fun l hl => removal_idle hF V ho hdom hl, fun hφ₀ hst s₀ b₀ hp hpay => ?_⟩
  refine superior_of_pointwise hF V hdom hφ₀ hst hp (b₀ := b₀) ?_
  rw [hc, hop]
  exact feeLevel_gt_closed F hpay

def offRecordPay (m u wt : ℝ) : ℝ := m + wt * u

theorem exclusion_pay (m u : ℝ) : offRecordPay m u 0 = m := by simp [offRecordPay]

theorem use_removed_iff {m wt : ℝ} (hw : 0 ≤ wt) : (∀ u, 0 < u → offRecordPay m u wt ≤ m) ↔ wt = 0 := by
  constructor
  · intro h
    have := h 1 one_pos
    simp only [offRecordPay, mul_one] at this
    linarith
  · rintro rfl u _
    simp [offRecordPay]

def usedWeight (recorded : Bool) (wt : ℝ) : ℝ := if recorded then 1 else wt

theorem honest_unaffected (wt wt' : ℝ) : usedWeight true wt = usedWeight true wt' := rfl

structure Interrogation (S B : Type*) where
  honest : S → Prop
  accused : B
  base : S → B → ℝ
  harm : S → ℝ
  harm_nonneg : ∀ s, 0 ≤ harm s

open Classical in

noncomputable def Interrogation.wel (I : Interrogation S B) (wt : ℝ) (s : S) (b : B) : ℝ :=
  I.base s b - (if ¬ I.honest s ∧ b = I.accused then wt * I.harm s else 0)

theorem exclusion_ge (I : Interrogation S B) {wt : ℝ} (hw : 0 ≤ wt) (s : S) (b : B) :
    I.wel wt s b ≤ I.wel 0 s b := by
  unfold Interrogation.wel
  have := I.harm_nonneg s
  split_ifs <;> nlinarith

theorem exclusion_superior {Fam : Set (ℝ → ℝ)} (hF : ∀ φ ∈ Fam, Monotone φ) (V : Veil L S B)
    (I : Interrogation S B) {lE lA : L} {wt : ℝ} (hw : 0 < wt) (hE : ∀ s b, V.w lE s b = I.wel 0 s b)
    (hA : ∀ s b, V.w lA s b = I.wel wt s b) {φ₀ : ℝ → ℝ} (hφ₀ : φ₀ ∈ Fam) (hst : StrictMono φ₀) {s₀ : S}
    (hp : 0 < V.p s₀) (hd : ¬ I.honest s₀) (hh : 0 < I.harm s₀) : Superior Fam V lE lA := by
  refine superior_of_pointwise hF V (fun s b => ?_) hφ₀ hst hp (b₀ := I.accused) ?_
  · rw [hE, hA]; exact exclusion_ge I hw.le s b
  · rw [hE, hA]
    unfold Interrogation.wel
    rw [if_pos ⟨hd, rfl⟩, if_pos ⟨hd, rfl⟩]
    nlinarith

theorem tie_victim_keeps {φ : ℝ → ℝ} (hφ : Monotone φ) {v u x z : ℝ} (hz : 0 ≤ z) (hzx : z ≤ x)
    (htie : min (v + x) u = min v (u + z)) : φ v + φ (u + z) ≤ φ (v + x) + φ u := by
  rcases le_total u (v + x) with hux | hux
  · rw [min_eq_right hux] at htie
    rcases le_total v (u + z) with hv | hv
    · rw [min_eq_left hv] at htie
      subst htie
      have h1 : φ (u + z) ≤ φ (u + x) := hφ (by linarith)
      linarith
    · rw [min_eq_right hv] at htie
      have hz0 : z = 0 := by linarith
      subst hz0
      have h1 : φ v ≤ φ (v + x) := hφ (by linarith)
      simp only [add_zero]
      linarith
  · rw [min_eq_left hux] at htie
    have : v + x ≤ v := htie ▸ min_le_left v (u + z)
    have hx0 : x = 0 := by linarith
    have hz0 : z = 0 := by linarith
    subst hx0; subst hz0
    simp

theorem tie_util_strict {v u x z : ℝ} (hzx : z < x) : v + (u + z) < (v + x) + u := by linarith

theorem equal_levels_tie {v x z : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) : min (v + x) v = min v (v + z) := by
  rw [min_eq_right (by linarith), min_eq_left (by linarith)]

theorem fund_whole_same (H P : ℝ) :
    P + (H - P) = H / 2 + H / 2 ∧ (H - P) - 0 = H / 2 - (P - H / 2) := by
  constructor <;> ring

theorem fund_whole_idle {B : Type*} (f : B → ℝ → ℝ → ℝ → ℝ) (H P : ℝ) (b : B) :
    f b (P + (H - P)) ((H - P) - 0) P = f b (H / 2 + H / 2) (H / 2 - (P - H / 2)) P := by
  rw [(fund_whole_same H P).1, (fund_whole_same H P).2]

open Classical in

noncomputable def review (Sc : Set L) (Te Ta : L → Prop) (l : L) : Prop := if l ∈ Sc then Te l else Ta l

theorem scope_idle (J : L → Prop) (Sc Sc' : Set L) (l : L) : review Sc J J l ↔ review Sc' J J l := by
  unfold review
  split_ifs <;> exact Iff.rfl

end NoChoiceCourts
