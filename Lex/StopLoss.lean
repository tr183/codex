import Lex.Bridges

open Finset Filter

namespace Lex

namespace StopLoss

theorem chooser_repr (φ : ℝ → ℝ) (hφ : Chooser φ) (P : Finset ℝ) :
    ∃ c : ℝ, ∃ a : ℝ → ℝ, (∀ t ∈ P, 0 ≤ a t) ∧
      (∀ x ∈ P, φ x = c + ∑ t ∈ P, a t * min x t) ∧
      (∀ y q, q ∈ P → (∀ q' ∈ P, q ≤ q') → y < q →
        ((∑ t ∈ P, a t) - a q) * (q - y) ≤ φ q - φ y) :=
  Chooser.chooser_repr φ hφ P

theorem sum_repr {ι : Type*} (S : Finset ι) (w : ι → ℝ) (P : Finset ℝ) (c : ℝ) (a : ℝ → ℝ)
    (Z : ι → ℝ) :
    ∑ i ∈ S, w i * (c + ∑ t ∈ P, a t * min (Z i) t) =
      c * ∑ i ∈ S, w i + ∑ t ∈ P, a t * ∑ i ∈ S, w i * min (Z i) t :=
  Chooser.sum_repr S w P c a Z

theorem chooser_le_of_breakpoints {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ)
    (h : ∀ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :
    ∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i) :=
  Chooser.chooser_le_of_breakpoints S w X Y h

theorem chooser_le_iff_stopLoss_of_breakpoints {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :=
  Chooser.chooser_le_iff_stopLoss_of_breakpoints S w X Y

theorem chooser_le_iff_stopLoss {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ t, ∑ i ∈ S, w i * min (Y i) t ≤ ∑ i ∈ S, w i * min (X i) t) :=
  Chooser.chooser_le_iff_stopLoss S w X Y

theorem exists_chooser_lt_iff {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℝ) :
    (∃ φ, Chooser φ ∧ ∑ i ∈ S, w i * φ (Y i) < ∑ i ∈ S, w i * φ (X i)) ↔
    (∃ t ∈ S.image X ∪ S.image Y,
      ∑ i ∈ S, w i * min (Y i) t < ∑ i ∈ S, w i * min (X i) t) :=
  Chooser.exists_chooser_lt_iff S w X Y

end StopLoss

namespace Contract

variable {W : World} {C : Contract W}

noncomputable def breaks (C : Contract W) (T : ℕ) (l l' : C.Law) : Finset ℝ :=
  (C.states ×ˢ W.upto T).image (fun p => C.welfare l p.1 p.2) ∪
    (C.states ×ˢ W.upto T).image (fun p => C.welfare l' p.1 p.2)

theorem value_eq_sum_prod (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ p ∈ C.states ×ˢ W.upto T, C.prob p.1 * C.chance p.2 * φ (C.welfare l p.1 p.2) := by
  rw [Contract.value, Finset.sum_product]

theorem value_le_iff_stopLoss (T : ℕ) (l l' : C.Law) :
    (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔
      ∀ t ∈ C.breaks T l l', C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l := by
  simp only [value_eq_sum_prod]
  exact StopLoss.chooser_le_iff_stopLoss_of_breakpoints _ _ _ _

theorem value_le_iff_stopLoss' (T : ℕ) (l l' : C.Law) :
    (∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) ↔
      ∀ t, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l := by
  simp only [value_eq_sum_prod]
  exact StopLoss.chooser_le_iff_stopLoss _ _ _ _

theorem value_lt_iff_stopLoss (T : ℕ) (l l' : C.Law) :
    (∃ φ, Chooser φ ∧ C.value T φ l' < C.value T φ l) ↔
      ∃ t ∈ C.breaks T l l', C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
  simp only [value_eq_sum_prod]
  exact StopLoss.exists_chooser_lt_iff _ _ _ _

theorem upto_eq_of_gen_le {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {T : ℕ} (hT : T₀ ≤ T) :
    W.upto T = W.upto T₀ := by
  ext b
  simp only [World.mem_upto]
  exact ⟨fun _ => hT₀ b, fun _ => (hT₀ b).trans hT⟩

theorem value_eq_of_gen_le {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {T : ℕ} (hT : T₀ ≤ T) (φ : ℝ → ℝ)
    (l : C.Law) :
    C.value T φ l = C.value T₀ φ l := by
  unfold Contract.value
  rw [upto_eq_of_gen_le hT₀ hT]

theorem exists_gen_bound [Finite W.Being] : ∃ T₀, ∀ b, W.gen b ≤ T₀ := by
  have := Fintype.ofFinite W.Being
  exact ⟨Finset.univ.sup W.gen, fun b => Finset.le_sup (Finset.mem_univ b)⟩

theorem le_at_of_eventually {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {φ ψ : ℝ → ℝ} {l l' : C.Law}
    (h : ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T ψ l) : C.value T₀ φ l' ≤ C.value T₀ ψ l := by
  obtain ⟨T, hT, hle⟩ := ((eventually_ge_atTop T₀).and h).exists
  rwa [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT] at hle

theorem lt_at_of_eventually {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) {φ : ℝ → ℝ} {l l' : C.Law}
    (h : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) : C.value T₀ φ l' < C.value T₀ φ l := by
  obtain ⟨T, hT, hle⟩ := ((eventually_ge_atTop T₀).and h).exists
  rwa [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT] at hle

theorem prefers_iff_stopLoss_at {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) (l l' : C.Law) :
    C.Prefers l l' ↔
      ∀ t ∈ C.breaks T₀ l l', C.value T₀ (fun x => min x t) l' ≤ C.value T₀ (fun x => min x t) l := by
  rw [← value_le_iff_stopLoss]
  refine ⟨fun h φ hφ => le_at_of_eventually hT₀ (h.apply φ hφ), fun h => ?_⟩
  refine (eventually_ge_atTop T₀).mono fun T hT φ hφ => ?_
  rw [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT]
  exact h φ hφ

theorem superior_iff_stopLoss_at {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) (l l' : C.Law) :
    C.Superior l l' ↔
      (∀ t ∈ C.breaks T₀ l l', C.value T₀ (fun x => min x t) l' ≤ C.value T₀ (fun x => min x t) l) ∧
      ∃ t ∈ C.breaks T₀ l l', C.value T₀ (fun x => min x t) l' < C.value T₀ (fun x => min x t) l := by
  unfold Contract.Superior
  rw [prefers_iff_stopLoss_at hT₀, ← value_lt_iff_stopLoss]
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ => ⟨φ, hφ, lt_at_of_eventually hT₀ h⟩,
    fun ⟨φ, hφ, h⟩ => ⟨φ, hφ, (eventually_ge_atTop T₀).mono fun T hT => ?_⟩⟩
  rw [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT]
  exact h

theorem justified_iff_stopLoss_at {T₀ : ℕ} (hT₀ : ∀ b, W.gen b ≤ T₀) (l : C.Law) :
    C.Justified l ↔ l ∈ C.feasible ∧ ∀ l' ∈ C.feasible,
      ¬ ((∀ t ∈ C.breaks T₀ l' l, C.value T₀ (fun x => min x t) l ≤ C.value T₀ (fun x => min x t) l') ∧
        ∃ t ∈ C.breaks T₀ l' l, C.value T₀ (fun x => min x t) l < C.value T₀ (fun x => min x t) l') := by
  unfold Contract.Justified
  simp only [superior_iff_stopLoss_at hT₀]

theorem prefers_iff_stopLoss [Finite W.Being] (l l' : C.Law) :
    C.Prefers l l' ↔
      ∀ t, ∀ᶠ T in atTop, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l := by
  obtain ⟨T₀, hT₀⟩ := exists_gen_bound (W := W)
  refine ⟨fun h t => h.apply _ (chooser_min t), fun h => ?_⟩
  rw [prefers_iff_stopLoss_at hT₀]
  exact fun t _ => le_at_of_eventually hT₀ (h t)

theorem superior_iff_stopLoss [Finite W.Being] (l l' : C.Law) :
    C.Superior l l' ↔
      (∀ t, ∀ᶠ T in atTop, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l) ∧
      ∃ t, ∀ᶠ T in atTop, C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
  obtain ⟨T₀, hT₀⟩ := exists_gen_bound (W := W)
  unfold Contract.Superior
  rw [← prefers_iff_stopLoss]
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, chooser_min t, ht⟩⟩
  obtain ⟨t, -, ht⟩ := (value_lt_iff_stopLoss T₀ l l').1 ⟨φ, hφ, lt_at_of_eventually hT₀ h⟩
  refine ⟨t, (eventually_ge_atTop T₀).mono fun T hT => ?_⟩
  rw [value_eq_of_gen_le hT₀ hT, value_eq_of_gen_le hT₀ hT]
  exact ht

theorem stopLoss_of_prefers {l l' : C.Law} (h : C.Prefers l l') (t : ℝ) :
    ∀ᶠ T in atTop, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l :=
  h.apply _ (chooser_min t)

theorem prefers_of_stopLoss_uniform {l l' : C.Law}
    (h : ∀ᶠ T in atTop, ∀ t, C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l) :
    C.Prefers l l' :=
  h.mono fun T hT φ hφ => (value_le_iff_stopLoss' T l l').2 hT φ hφ

end Contract

namespace StopLoss.Shift

open Bridges

variable {W : World} {C : Contract W} {l l' : C.Law} (H : Bridges.Shift C l l')

theorem rise_eq (φ : ℝ → ℝ) :
    H.rise φ = ∑ b ∈ H.G, C.chance b * φ (H.base b + H.gain b) - ∑ b ∈ H.G, C.chance b * φ (H.base b) := by
  rw [Bridges.Shift.rise, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem prefers_iff_thresholds [Nonempty C.State] :
    C.Prefers l l' ↔ ∀ x, 0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) := by
  rw [H.prefers_iff]
  have k := Chooser.chooser_le_iff_stopLoss H.G C.chance (fun b => H.base b + H.gain b) H.base
  have e : ∀ x, ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) =
      ∑ b ∈ H.G, C.chance b * min (H.base b + H.gain b) x - ∑ b ∈ H.G, C.chance b * min (H.base b) x :=
        fun x => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [rise_eq, e, sub_nonneg]
  exact k

theorem prefers_iff_thresholds_of_breakpoints [Nonempty C.State] :
    C.Prefers l l' ↔ ∀ x ∈ H.G.image (fun b => H.base b + H.gain b) ∪ H.G.image H.base,
      0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) := by
  rw [H.prefers_iff]
  have k := Chooser.chooser_le_iff_stopLoss_of_breakpoints H.G C.chance (fun b => H.base b + H.gain b) H.base
  have e : ∀ x, ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) =
      ∑ b ∈ H.G, C.chance b * min (H.base b + H.gain b) x - ∑ b ∈ H.G, C.chance b * min (H.base b) x :=
        fun x => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [rise_eq, e, sub_nonneg]
  exact k

theorem superior_iff_thresholds [Nonempty C.State] :
    C.Superior l l' ↔
      (∀ x, 0 ≤ ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x)) ∧
      ∃ x, 0 < ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) := by
  unfold Contract.Superior
  rw [prefers_iff_thresholds H]
  have hm := Contract.mass_pos (C := C)
  have e : ∀ x, ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) =
      H.rise (fun y => min y x) := fun x => rfl
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have hpos : 0 < H.rise φ := by
      obtain ⟨T, h1, h2⟩ := (h.and (H.value_sub φ)).exists
      have : 0 < Contract.mass C * H.rise φ := by linarith
      exact pos_of_mul_pos_right this hm.le
    rw [rise_eq] at hpos
    obtain ⟨x, -, hx⟩ := (Chooser.exists_chooser_lt_iff H.G C.chance (fun b => H.base b + H.gain b) H.base).1
      ⟨φ, hφ, by linarith⟩
    refine ⟨x, ?_⟩
    rw [e, rise_eq]
    linarith
  · refine ⟨fun y => min y x, chooser_min x, (H.value_sub (fun y => min y x)).mono fun T hT => ?_⟩
    rw [← e x] at hT
    have : 0 < Contract.mass C * ∑ b ∈ H.G, C.chance b * (min (H.base b + H.gain b) x - min (H.base b) x) :=
      mul_pos hm hx
    linarith

end StopLoss.Shift

namespace StopLoss.Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

noncomputable def w3 (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![1, 2, 4] b else ![0, 3, 3] b

noncomputable abbrev c3 : Contract world := econS Bool Set.univ w3

instance : Finite world.Being := inferInstanceAs (Finite B3)

theorem cutoff_le (t : ℝ) : min 0 t + min 3 t + min 3 t ≤ min 1 t + min 2 t + min 4 t := by
  simp only [min_def]
  split_ifs <;> linarith

theorem three_superior :
    c3.Superior true false ∧ ¬ c3.Justified false ∧ c3.welfare true 0 1 < c3.welfare false 0 1 ∧
      BadMinority c3 := by
  have hsup : c3.Superior true false := by
    rw [Contract.superior_iff_stopLoss]
    refine ⟨fun t => (eventually_ge_atTop 1).mono fun T hT => ?_, 4, (eventually_ge_atTop 1).mono fun T hT => ?_⟩
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, w3]
      norm_num
      linarith [cutoff_le t]
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, w3]
      norm_num
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ?_, econS_badMinority⟩
  show w3 true 0 1 < w3 false 0 1
  norm_num [w3]

end StopLoss.Models

end Lex
