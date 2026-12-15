import Lex.APCommonFactor

open Finset Filter

namespace Lex
namespace NIProjection

open Classical HybridRisk APBridge APBridgeII APCommonFactor

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {K : Type*}

noncomputable def natPart (C : Contract W) (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) :
    C.State → W.Being → ℝ :=
  fun s b => w s b - cmean C κ w s b

theorem decomp (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    w s b = cmean C κ w s b + natPart C κ w s b := by
  unfold natPart; ring

theorem cond_onFactor (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being) :
    OnFactor C κ (fun s a => cmean C κ w s a) b := fun _ _ h => (cmean_congr h.symm).symm

theorem clsS_const {κ : W.Being → C.State → K} {b : W.Being} {f : C.State → ℝ} {s : C.State}
    (hf : ∀ x, κ b x = κ b s → f x = f s) : clsS C κ b f s = f s * clsW C κ b s := by
  unfold clsS clsW
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [hf x (Finset.mem_filter.1 hx).2]; ring

theorem clsS_add (κ : W.Being → C.State → K) (b : W.Being) (f g : C.State → ℝ) (s : C.State) :
    clsS C κ b (fun x => f x + g x) s = clsS C κ b f s + clsS C κ b g s := by
  unfold clsS
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem natPart_cls (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being) (s : C.State) :
    clsS C κ b (fun x => natPart C κ w x b) s = 0 := by
  have hD := (clsW_pos (C := C) κ b s).ne'
  have h1 : clsS C κ b (fun x => natPart C κ w x b) s =
      clsS C κ b (fun x => w x b) s - cmean C κ w s b * clsW C κ b s := by
    unfold clsS clsW natPart
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x hx => by
      dsimp only; rw [cmean_congr (Finset.mem_filter.1 hx).2]; ring
  rw [h1, cmean_eq_cls, div_mul_cancel₀ _ hD, sub_self]

theorem natPart_orth (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being) (g : K → ℝ) :
    ∑ s ∈ C.states, C.prob s * (g (κ b s) * natPart C κ w s b) = 0 := by
  rw [← tower κ b (fun x => g (κ b x) * natPart C κ w x b)]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h : clsS C κ b (fun x => g (κ b x) * natPart C κ w x b) s =
      g (κ b s) * clsS C κ b (fun x => natPart C κ w x b) s := by
    unfold clsS
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by dsimp only; rw [(Finset.mem_filter.1 hx).2]; ring
  rw [h, natPart_cls, mul_zero, zero_div, mul_zero]

theorem decomp_unique {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {c r : C.State → ℝ}
    (hw : ∀ x, w x b = c x + r x) (hc : ∀ x x', κ b x = κ b x' → c x = c x')
    (hr : ∀ x, clsS C κ b r x = 0) (s : C.State) : cmean C κ w s b = c s := by
  have hD := (clsW_pos (C := C) κ b s).ne'
  have e : clsS C κ b (fun x => w x b) s = clsS C κ b (fun x => c x + r x) s := by
    unfold clsS; exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [hw x]
  rw [cmean_eq_cls, e, clsS_add, clsS_const (fun x hx => hc x s hx), hr, add_zero, mul_div_cancel_right₀ _ hD]

theorem natPart_unique {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {c r : C.State → ℝ}
    (hw : ∀ x, w x b = c x + r x) (hc : ∀ x x', κ b x = κ b x' → c x = c x')
    (hr : ∀ x, clsS C κ b r x = 0) (s : C.State) : natPart C κ w s b = r s := by
  unfold natPart; rw [decomp_unique hw hc hr s, hw s]; ring

theorem cmean_add_nat {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {r : C.State → ℝ}
    (hr : ∀ x, clsS C κ b r x = 0) (s : C.State) :
    cmean C κ (fun x a => if a = b then w x a + r x else w x a) s b = cmean C κ w s b := by
  have hD := (clsW_pos (C := C) κ b s).ne'
  have e : clsS C κ b (fun x => (if b = b then w x b + r x else w x b)) s = clsS C κ b (fun x => w x b + r x) s := by
    simp
  rw [cmean_eq_cls, cmean_eq_cls]
  simp only at e ⊢
  rw [e, clsS_add, hr, add_zero]

theorem posF_add_nat {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {r : C.State → ℝ}
    (hb : cap b) (hr : ∀ x, clsS C κ b r x = 0) (φ : ℝ → ℝ) :
    posF C cap κ φ (fun x a => if a = b then w x a + r x else w x a) b = posF C cap κ φ w b := by
  simp only [posF, hb, ite_true, cmean_add_nat hr]

theorem valueF_add_nat {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {r : C.State → ℝ}
    (hb : cap b) (hr : ∀ x, clsS C κ b r x = 0) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap κ T φ (fun x a => if a = b then w x a + r x else w x a) = valueF C cap κ T φ w := by
  unfold valueF
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = b
  · subst ha; rw [posF_add_nat hb hr]
  · have hc : ∀ s, (fun x a' => if a' = b then w x a' + r x else w x a') s a = w s a := fun s => by simp [ha]
    have e : ∀ s, cmean C κ (fun x a' => if a' = b then w x a' + r x else w x a') s a = cmean C κ w s a :=
      fun s => cmean_col (κ := κ) (w := fun x a' => if a' = b then w x a' + r x else w x a') (v := w) (b := a) hc s
    simp only [posF, e, ha, ite_false]

theorem valueF_eq_conduct (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being) (hb : cap b)
    (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap κ T φ (fun x a => if a = b then cmean C κ w x a else w x a) = valueF C cap κ T φ w := by
  have hr' : ∀ x, clsS C κ b (fun y => natPart C κ w y b) x = 0 := natPart_cls κ w b
  have h := valueF_add_nat (cap := cap) (κ := κ) (w := fun x a => if a = b then cmean C κ w x a else w x a)
    (b := b) (r := fun x => natPart C κ w x b) hb hr' T φ
  rw [← h]
  congr 1
  funext x a
  by_cases ha : a = b
  · subst ha; simp [natPart]
  · simp [ha]

structure NICoded (C : Contract W) (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being)
    (c n : C.State → ℝ) (μ : ℝ) : Prop where
  split : ∀ x, w x b = c x + n x
  onFactor : ∀ x x', κ b x = κ b x' → c x = c x'
  indep : ∀ x, clsS C κ b n x = μ * clsW C κ b x

theorem cmean_of_NI {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {c n : C.State → ℝ}
    {μ : ℝ} (h : NICoded C κ w b c n μ) (s : C.State) : cmean C κ w s b = c s + μ := by
  refine decomp_unique (c := fun x => c x + μ) (r := fun x => n x - μ) (fun x => by rw [h.split x]; ring)
    (fun x x' hx => by rw [h.onFactor x x' hx]) (fun x => ?_) s
  have e : clsS C κ b (fun y => n y - μ) x = clsS C κ b n x - μ * clsW C κ b x := by
    unfold clsS clsW; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, h.indep x, sub_self]

theorem natPart_of_NI {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {c n : C.State → ℝ}
    {μ : ℝ} (h : NICoded C κ w b c n μ) (s : C.State) : natPart C κ w s b = n s - μ := by
  unfold natPart; rw [cmean_of_NI h, h.split]; ring

theorem posF_of_NI {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} {c n : C.State → ℝ}
    {μ : ℝ} (hb : cap b) (h : NICoded C κ w b c n μ) (φ : ℝ → ℝ) :
    posF C cap κ φ w b = ∑ s ∈ C.states, C.prob s * φ (c s + μ) := by
  simp only [posF, hb, ite_true, cmean_of_NI h]

theorem sum_cmean (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * cmean C κ w s b = ex C w b := by
  simp only [cmean_eq_cls]
  exact tower κ b (fun x => w x b)

theorem posF_le_mean (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ) (κ : W.Being → C.State → K)
    (w : C.State → W.Being → ℝ) {b : W.Being} (hb : cap b) : posF C cap κ φ w b ≤ φ (ex C w b) := by
  simp only [posF, hb, ite_true]
  have key := hφ.2.le_map_sum (t := C.states) (w := fun s => C.prob s) (p := fun s => cmean C κ w s b)
    (fun i _ => (C.prob_pos i).le) hP (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at key
  rw [sum_cmean] at key
  exact key

theorem mean_sub_le_posF (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) {b : W.Being} (hb : cap b) {Δ : ℝ}
    (hΔ : ∀ s, ex C w b - Δ ≤ cmean C κ w s b) : φ (ex C w b - Δ) ≤ posF C cap κ φ w b := by
  simp only [posF, hb, ite_true]
  calc φ (ex C w b - Δ) = ∑ s ∈ C.states, C.prob s * φ (ex C w b - Δ) := by rw [← Finset.sum_mul, hP, one_mul]
    _ ≤ ∑ s ∈ C.states, C.prob s * φ (cmean C κ w s b) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hΔ s)) (C.prob_pos s).le

theorem chooser_step {φ : ℝ → ℝ} (hφ : Chooser φ) (m : ℝ) {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    φ m - φ (m - Δ) ≤ Δ * (φ m - φ (m - 1)) := by
  have := hφ.2.2 (Set.mem_univ m) (Set.mem_univ (m - 1)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 - Δ) * m + Δ * (m - 1) = m - Δ := by ring
  rw [e] at this
  nlinarith

theorem gap_le (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ) (κ : W.Being → C.State → K)
    (w : C.State → W.Being → ℝ) {b : W.Being} (hb : cap b) {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1)
    (hΔ : ∀ s, |cmean C κ w s b - ex C w b| ≤ Δ) :
    0 ≤ φ (ex C w b) - posF C cap κ φ w b ∧
      φ (ex C w b) - posF C cap κ φ w b ≤ Δ * (φ (ex C w b) - φ (ex C w b - 1)) := by
  refine ⟨sub_nonneg.2 (posF_le_mean hP hφ κ w hb), ?_⟩
  have hlow := mean_sub_le_posF hP hφ κ w hb (Δ := Δ) fun s => by
    have := (abs_le.1 (hΔ s)).1; linarith
  have := chooser_step hφ (ex C w b) h0 h1
  linarith

theorem insurance_gap_le (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (κ : W.Being → C.State → K) {w w' : C.State → W.Being → ℝ} {b : W.Being} (hb : cap b) (hown : OwnPair C b w' w)
    (hsure : ∀ s, w' s b = ex C w b) {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1)
    (hΔ : ∀ s, |cmean C κ w s b - ex C w b| ≤ Δ) {T : ℕ} (hT : W.gen b ≤ T) :
    0 ≤ valueF C cap κ T φ w' - valueF C cap κ T φ w ∧
      valueF C cap κ T φ w' - valueF C cap κ T φ w ≤
        C.chance b * (Δ * (φ (ex C w b) - φ (ex C w b - 1))) := by
  rw [valueF_sub_own hown hT φ]
  have hw' : posF C cap κ φ w' b = φ (ex C w b) := by
    simp only [posF, hb, ite_true]
    have : ∀ s, cmean C κ w' s b = ex C w b := fun s => by
      rw [cmean_of_const_on fun s' _ => by rw [hsure s', hsure s], hsure s]
    simp only [this]
    rw [← Finset.sum_mul, hP, one_mul]
  rw [hw']
  obtain ⟨g0, g1⟩ := gap_le hP hφ κ w hb h0 h1 hΔ
  have hc := (C.chance_pos b).le
  exact ⟨mul_nonneg hc g0, mul_le_mul_of_nonneg_left g1 hc⟩

theorem min_chooser_margin {q : ℝ} (hq : 1 / 2 ≤ q) :
    min (1 : ℝ) 1 - ((1 / 2) * min (2 * q) 1 + (1 / 2) * min (2 - 2 * q) 1) = q - 1 / 2 := by
  rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * q), min_eq_left (by linarith : 2 - 2 * q ≤ (1 : ℝ)), min_self]
  ring

theorem core_margin_knife : min (1 : ℝ) 1 - ((1 / 2) * min (2 : ℝ) 1 + (1 / 2) * min (0 : ℝ) 1) = 1 / 2 := by
  norm_num

noncomputable def kGR (C : Contract W) (R : Set W.Being) : W.Being → C.State → (W.Being → Bool) :=
  fun _ s a => decide (a ∈ R ∧ C.bad s a)

theorem kGR_univ (C : Contract W) : kGR C Set.univ = kG C := by
  funext b s a; simp [kGR, kG]

theorem kGR_empty_const (C : Contract W) (b : W.Being) (s s' : C.State) : kGR C ∅ b s = kGR C ∅ b s' := by
  funext a; simp [kGR]

theorem posF_of_const_factor (hP : ∑ s ∈ C.states, C.prob s = 1) {κ : W.Being → C.State → K}
    {w : C.State → W.Being → ℝ} {b : W.Being} (hb : cap b) (hκ : ∀ s s', κ b s = κ b s') (φ : ℝ → ℝ) :
    posF C cap κ φ w b = φ (ex C w b) := by
  have hall : ∀ s, C.states.filter (fun s' => κ b s' = κ b s) = C.states := fun s => by
    ext x; simp [hκ x s, C.mem_states]
  have hc : ∀ s, cmean C κ w s b = ex C w b := fun s => by
    unfold cmean; rw [hall s, hP, div_one]; rfl
  simp only [posF, hb, ite_true, hc]
  rw [← Finset.sum_mul, hP, one_mul]

end NIProjection
end Lex
