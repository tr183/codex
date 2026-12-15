import Lex.CostlyTransfers

namespace Lex.General.CostlyCover

open Finset Contract

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem max_sub_one_of_one_le (hlam : 1 ≤ lam) : max (lam - 1) 0 = lam - 1 := max_eq_left (sub_nonneg.2 hlam)

theorem max_sub_one_of_le_one (hlam : lam ≤ 1) : max (lam - 1) 0 = 0 := max_eq_right (by linarith)

theorem cover_le_of_bound {M D L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ M) (hcov : max (lam - 1) 0 * M ≤ D) :
    (lam - 1) * L ≤ D :=
  ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL0).trans
    (mul_le_mul_of_nonneg_left hL (le_max_right _ _))).trans hcov

theorem cover_of_bound {M D L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ M) (hcov : max (lam - 1) 0 * M < D) :
    (lam - 1) * L < D :=
  ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL0).trans
    (mul_le_mul_of_nonneg_left hL (le_max_right _ _))).trans_lt hcov

theorem cover_iff_breakpoint {M d : ℝ} (hM : 0 < M) : (lam - 1) * M < d ↔ lam < 1 + d / M := by
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hM]

theorem max_cover_iff_breakpoint {M D : ℝ} (hlam : 1 ≤ lam) (hM : 0 < M) :
    max (lam - 1) 0 * M < D ↔ lam < 1 + D / M := by
  rw [max_sub_one_of_one_le hlam]; exact cover_iff_breakpoint hM

theorem cover_of_le_one {M D : ℝ} (hlam : lam ≤ 1) (hD : 0 < D) : max (lam - 1) 0 * M < D := by
  rw [max_sub_one_of_le_one hlam, zero_mul]; exact hD

theorem holds_on_band {M d : ℝ} (hM : 0 ≤ M) (hd : 3 * M < d) (hlam : lam ≤ 4) : (lam - 1) * M < d := by
  nlinarith

theorem not_justified_rise {Δ : C.State → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hΔ : ∀ s, total C G l' s - total C G l s = Δ s)
    (hcov : ∀ s, (lam - 1) * lossOf C G l l' s ≤ Δ s) (hgt : ∃ s, (lam - 1) * lossOf C G l l' s < Δ s) :
    ¬ C.Justified l :=
  not_justified_of_costly_total hT hlam hl' hout (fun s => by rw [hΔ s]; exact hcov s)
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [hΔ s]; exact hs⟩)

theorem not_justified_bound {Δ L : C.State → ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hΔ : ∀ s, total C G l' s - total C G l s = Δ s) (hL : ∀ s, lossOf C G l l' s ≤ L s)
    (hcov : ∀ s, max (lam - 1) 0 * L s ≤ Δ s) (hgt : ∃ s, max (lam - 1) 0 * L s < Δ s) : ¬ C.Justified l :=
  not_justified_rise hT hlam hl' hout hΔ (fun s => cover_le_of_bound (lossOf_nonneg s) (hL s) (hcov s))
    (let ⟨s, hs⟩ := hgt; ⟨s, cover_of_bound (lossOf_nonneg s) (hL s) hs⟩)

theorem not_justified_bound_of_one_le {Δ L : C.State → ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hΔ : ∀ s, total C G l' s - total C G l s = Δ s) (hL : ∀ s, lossOf C G l l' s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ Δ s) (hgt : ∃ s, (lam - 1) * L s < Δ s) : ¬ C.Justified l :=
  not_justified_bound hT (zero_le_one.trans hlam) hl' hout hΔ hL
    (by rw [max_sub_one_of_one_le hlam]; exact hcov) (by rw [max_sub_one_of_one_le hlam]; exact hgt)

theorem not_justified_gap [Nonempty C.State] {M D : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, D ≤ total C G l' s - total C G l s) (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < D) : ¬ C.Justified l :=
  let ⟨s₀⟩ := ‹Nonempty C.State›
  not_justified_bound (Δ := fun s => total C G l' s - total C G l s) (L := fun _ => M) hT hlam hl' hout
    (fun _ => rfl) hM (fun s => hcov.le.trans (hD s))
    ⟨s₀, hcov.trans_le (hD s₀)⟩

theorem not_justified_upward (hT : CostlyTransfers C G lam) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l :=
  not_justified_bound (Δ := fun s => total C G l' s - total C G l s) (L := lossOf C G l l') hT hlam0 hl' hout
    (fun _ => rfl) (fun _ => le_rfl)
    (fun s => show _ ≤ total C G l' s - total C G l s by
      rw [max_sub_one_of_le_one hlam1, zero_mul]; linarith [hge s])
    (let ⟨s, hs⟩ := hgt; ⟨s, show _ < total C G l' s - total C G l s by
      rw [max_sub_one_of_le_one hlam1, zero_mul]; linarith⟩)

section Pair

variable [DecidableEq W.Being] {x y : W.Being}

theorem total_pair (hxy : x ≠ y) (m : C.Law) (s : C.State) :
    total C {x, y} m s = C.welfare m s x + C.welfare m s y := by
  unfold total; rw [Finset.sum_pair hxy]

theorem out_pair (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) :
    ∀ s b, b ∉ ({x, y} : Finset W.Being) → C.welfare l s b ≤ C.welfare l' s b := fun s b hb => by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact hrest s b hb.1 hb.2

theorem JointCost.rise {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (s : C.State) :
    total C {x, y} l' s - total C {x, y} l s = c s - c' s := by
  rw [total_pair hxy, total_pair hxy, h.pair s, h.pair' s]; ring

theorem not_justified_pair {Δ L : C.State → ℝ} (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hΔ : ∀ s, (C.welfare l' s x + C.welfare l' s y) - (C.welfare l s x + C.welfare l s y) = Δ s)
    (hL : ∀ s, lossOf C {x, y} l l' s ≤ L s)
    (hcov : ∀ s, max (lam - 1) 0 * L s ≤ Δ s) (hgt : ∃ s, max (lam - 1) 0 * L s < Δ s) : ¬ C.Justified l :=
  not_justified_bound hT hlam hl' (out_pair hrest)
    (fun s => by rw [total_pair hxy, total_pair hxy]; exact hΔ s) hL hcov hgt

end Pair

theorem alloc_rise {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ}
    {goX goE : C.State → ι → Prop} (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (s : C.State) :
    total C G lE s - total C G lX s = ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i) := by
  rw [hX.total_eq s, hE.total_eq s]; ring

theorem costly_scheme_sum {τ : C.State → W.Being → ℝ} {s : C.State}
    (hpay : paid C G τ s = lam * received C G τ s) : ∑ b ∈ G, τ s b = (1 - lam) * received C G τ s := by
  rw [← received_sub_paid, hpay]; ring

theorem withTransfers_total {τ : C.State → W.Being → ℝ} {l'' : C.Law} (hw : WithTransfers C G l'' l' τ)
    (s : C.State) : total C G l'' s = total C G l' s + ∑ b ∈ G, τ s b := by
  unfold total; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb => by rw [hw s b, if_pos hb]

theorem balanced_costly_zero (hlam : lam ≠ 1) {τ : C.State → W.Being → ℝ} {s : C.State}
    (hpaid : paid C G τ s = lam * received C G τ s) (hbal : ∑ b ∈ G, τ s b = 0) : ∀ b ∈ G, τ s b = 0 := by
  have hr : received C G τ s = 0 := by
    rw [costly_scheme_sum hpaid] at hbal
    exact (mul_eq_zero.1 hbal).resolve_left (sub_ne_zero.2 (Ne.symm hlam))
  have hp : paid C G τ s = 0 := by rw [hpaid, hr, mul_zero]
  intro b hb
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).1 hr b hb
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).1 hp b hb
  have := max_zero_sub_max_neg_zero (τ s b)
  rw [h1, h2] at this
  linarith

theorem sure_law {lE : C.Law} {c : W.Being → ℝ} (hT : WastefulTransfers C G lam) (hlE : lE ∈ C.feasible)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare lE s b) s ≤
      total C G lE s - ∑ b ∈ G, c b) :
    ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l'' s b = c b) ∧
      ∀ s b, b ∉ G → C.welfare l'' s b = C.welfare lE s b := by
  set τ : C.State → W.Being → ℝ := fun s b => c b - C.welfare lE s b with hτ
  have hpaid : ∀ s, lam * received C G τ s ≤ paid C G τ s := by
    intro s
    have e := received_sub_paid (C := C) (G := G) τ s
    have e2 : ∑ b ∈ G, τ s b = ∑ b ∈ G, c b - total C G lE s := by
      simp only [hτ, total]; rw [Finset.sum_sub_distrib]
    have := hpay s
    linarith
  obtain ⟨l'', hl'', hw⟩ := hT lE hlE τ hpaid fun s b hb => by
    have : C.welfare lE s b + τ s b = c b := by simp only [hτ]; ring
    rw [this]; exact hreach s b hb
  refine ⟨l'', hl'', fun s b hb => ?_, fun s b hb => ?_⟩
  · rw [hw s b, if_pos hb]; simp only [hτ]; ring
  · rw [hw s b, if_neg hb, add_zero]

theorem sure_floor {lE : C.Law} {c : W.Being → ℝ} (hT : WastefulTransfers C G lam) (hlE : lE ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare lE s b) s ≤
      total C G lE s - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) :
    ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l'' s b = c b) ∧
      ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
  obtain ⟨l'', hl'', hin, hext⟩ := sure_law hT hlE hreach hpay
  refine ⟨l'', hl'', hin, fun φ hφ b => ?_⟩
  by_cases hb : b ∈ G
  · exact expect_le_of_floor (x := c b) (fun s => (hin s b hb).ge) (hmean b hb) hφ
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (hφ.1 (by rw [hext s b hb]; exact hout s b hb)) (C.prob_pos s).le

theorem not_justified_of_sure {lE : C.Law} {c : W.Being → ℝ} (hT : WastefulTransfers C G lam)
    (hlE : lE ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare lE s b) s ≤
      total C G lE s - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < mass C * c b₀) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', hin, hle⟩ := sure_floor hT hlE hout hreach hpay hmean
  have hstrict : C.expect id l b₀ < C.expect id l'' b₀ := by
    have e1 : C.expect id l'' b₀ = mass C * c b₀ := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare l'' s b₀) = mass C * c b₀
      rw [mass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by simp only [id, hin s b₀ hb₀]
    rw [e1]; exact hlt
  exact not_justified_of_superior hl'' (superior_of_expect' hle chooser_id hstrict)

theorem exists_below_of_risk {c₀ : ℝ} {b₀ : W.Being}
    (hmean : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ ≤ mass C * c₀) {s₁ s₂ : C.State}
    (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ∃ s, C.welfare l s b₀ < c₀ := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hz : ∑ s ∈ C.states, C.prob s * (C.welfare l s b₀ - c₀) ≤ 0 := by
    have e : ∀ s ∈ C.states, C.prob s * (C.welfare l s b₀ - c₀) = C.prob s * C.welfare l s b₀ - C.prob s * c₀ :=
      fun s _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mass] at hmean
    linarith
  have hnn : ∀ s ∈ C.states, 0 ≤ C.prob s * (C.welfare l s b₀ - c₀) := fun s _ =>
    mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hno s))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hz (Finset.sum_nonneg hnn))
  have q : ∀ s, C.welfare l s b₀ = c₀ := fun s => by
    rcases mul_eq_zero.1 (hall s (C.mem_states s)) with h | h
    · exact absurd h (C.prob_pos s).ne'
    · linarith
  exact hrisk ((q s₁).trans (q s₂).symm)

theorem not_justified_of_risk {lE : C.Law} {c : W.Being → ℝ} (hT : WastefulTransfers C G lam)
    (hlE : lE ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare lE s b) s ≤
      total C G lE s - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', hin, hle⟩ := sure_floor hT hlE hout hreach hpay hmean
  obtain ⟨s₀, hs₀⟩ := exists_below_of_risk (hmean b₀ hb₀) hrisk
  have hstrict : C.expect (fun z => min z (c b₀)) l b₀ < C.expect (fun z => min z (c b₀)) l'' b₀ := by
    unfold Contract.expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · rw [hin s b₀ hb₀]; simp only [min_self]; exact min_le_right _ _
    · rw [hin s₀ b₀ hb₀]; simp only [min_self, min_eq_left hs₀.le]; exact hs₀
  exact not_justified_of_superior hl'' (superior_of_expect' hle (chooser_min _) hstrict)

end Lex.General.CostlyCover
