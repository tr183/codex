import Lex.BenchmarkGaps
import Lex.Simplicity

open Finset Filter Topology

namespace Lex.CareErrors

section Clean

variable {X Y : Type*}

def ceVictim (d : Y → ℝ) (A : X → Y → ℝ) (θ : ℝ) (x : X) (y : Y) : ℝ := d y + θ * A x y

def ceInjurer (c : X → ℝ) (A B : X → Y → ℝ) (θ : ℝ) (x : X) (y : Y) : ℝ := c x + B x y + (1 - θ) * A x y

def ceCost (c : X → ℝ) (d : Y → ℝ) (A B : X → Y → ℝ) (x : X) (y : Y) : ℝ := c x + d y + A x y + B x y

def CeEfficient (c : X → ℝ) (d : Y → ℝ) (A B : X → Y → ℝ) (xs : X) (ys : Y) : Prop :=
  ∀ x y, ceCost c d A B xs ys ≤ ceCost c d A B x y

theorem ce_sum (c : X → ℝ) (d : Y → ℝ) (A B : X → Y → ℝ) (θ : ℝ) (x : X) (y : Y) :
    ceVictim d A θ x y + ceInjurer c A B θ x y = ceCost c d A B x y := by
  unfold ceVictim ceInjurer ceCost; ring

def InjurerOK (c : X → ℝ) (A B : X → Y → ℝ) (θ : ℝ) (xs : X) (ys : Y) : Prop :=
  ∀ x, c xs + B xs ys + (1 - θ) * A xs ys ≤ c x + B x ys + (1 - θ) * A x ys

def VictimOK (d : Y → ℝ) (A : X → Y → ℝ) (θ : ℝ) (xs : X) (ys : Y) : Prop :=
  ∀ y, d ys - d y ≤ θ * (A xs y - A xs ys)

theorem ce_nash_iff {c : X → ℝ} {d : Y → ℝ} {A B : X → Y → ℝ} {θ : ℝ} {xs : X} {ys : Y} :
    Torts.Nash (ceInjurer c A B θ) (ceVictim d A θ) xs ys ↔ InjurerOK c A B θ xs ys ∧ VictimOK d A θ xs ys := by
  unfold Torts.Nash ceInjurer ceVictim InjurerOK VictimOK
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y => ?_⟩
    have := h2 y
    rw [mul_sub]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y => ?_⟩
    have := h2 y
    rw [mul_sub] at this
    linarith

theorem victim_mono {d : Y → ℝ} {A : X → Y → ℝ} {xs : X} {ys : Y} (hA : ∀ y, A xs ys ≤ A xs y) {θ θ' : ℝ}
    (hθ : θ ≤ θ') (h : VictimOK d A θ xs ys) : VictimOK d A θ' xs ys :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right hθ (sub_nonneg.2 (hA y)))

theorem injurer_anti {c : X → ℝ} {A B : X → Y → ℝ} {xs : X} {ys : Y} (hA : ∀ x, A xs ys ≤ A x ys) {θ θ' : ℝ}
    (hθ : θ' ≤ θ) (h : InjurerOK c A B θ xs ys) : InjurerOK c A B θ' xs ys := fun x => by
  have h1 := h x
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - θ ≤ 1 - θ') (sub_nonneg.2 (hA x))
  rw [mul_sub, mul_sub] at h2
  linarith

theorem share_interval {c : X → ℝ} {d : Y → ℝ} {A B : X → Y → ℝ} {xs : X} {ys : Y}
    (hAy : ∀ y, A xs ys ≤ A xs y) (hAx : ∀ x, A xs ys ≤ A x ys) {θ₁ θ θ₂ : ℝ} (h1 : θ₁ ≤ θ) (h2 : θ ≤ θ₂)
    (hN1 : Torts.Nash (ceInjurer c A B θ₁) (ceVictim d A θ₁) xs ys)
    (hN2 : Torts.Nash (ceInjurer c A B θ₂) (ceVictim d A θ₂) xs ys) :
    Torts.Nash (ceInjurer c A B θ) (ceVictim d A θ) xs ys :=
  ce_nash_iff.2 ⟨injurer_anti hAx h2 (ce_nash_iff.1 hN2).1, victim_mono hAy h1 (ce_nash_iff.1 hN1).2⟩

theorem one_victim {c : X → ℝ} {d : Y → ℝ} {A B : X → Y → ℝ} {xs : X} {ys : Y} (hE : CeEfficient c d A B xs ys)
    (hB : ∀ y, B xs y ≤ B xs ys) : VictimOK d A 1 xs ys := fun y => by
  have h1 := hE xs y
  have h2 := hB y
  unfold ceCost at h1
  linarith

theorem zero_injurer {c : X → ℝ} {d : Y → ℝ} {A B : X → Y → ℝ} {xs : X} {ys : Y} (hE : CeEfficient c d A B xs ys) :
    InjurerOK c A B 0 xs ys := fun x => by
  have h1 := hE x ys
  unfold ceCost at h1
  linarith

theorem v57_injurer_iff {c : X → ℝ} {A B : X → Y → ℝ} {xs : X} {ys : Y} :
    InjurerOK c A B 1 xs ys ↔ ∀ x, c xs + B xs ys ≤ c x + B x ys := by
  unfold InjurerOK
  simp

def bA (ε h : ℝ) (q : X → Bool → ℝ) (x : X) (y : Bool) : ℝ := (if y then ε else 1) * (q x false * h)

def bB (ε h : ℝ) (q : X → Bool → ℝ) (x : X) (y : Bool) : ℝ := (if y then 1 - ε else 0) * (q x true * h)

def bd (k : ℝ) (y : Bool) : ℝ := if y then k else 0

theorem bin_victim_iff {ε h k θ : ℝ} {q : X → Bool → ℝ} {xs : X} :
    VictimOK (bd k) (bA ε h q) θ xs true ↔ k ≤ θ * ((1 - ε) * (q xs false * h)) := by
  have e : θ * (bA ε h q xs false - bA ε h q xs true) = θ * ((1 - ε) * (q xs false * h)) := by
    simp only [bA, Bool.false_eq_true, ite_false, ite_true]; ring
  constructor
  · intro H
    have := H false
    simp only [bd, Bool.false_eq_true, ite_false, ite_true, sub_zero] at this
    linarith
  · intro H y
    cases y
    · simp only [bd, Bool.false_eq_true, ite_false, ite_true, sub_zero]
      linarith
    · simp [bd]

theorem bin_least_share {ε h k θ : ℝ} {q : X → Bool → ℝ} {xs : X} (hP : 0 < (1 - ε) * (q xs false * h)) :
    VictimOK (bd k) (bA ε h q) θ xs true ↔ k / ((1 - ε) * (q xs false * h)) ≤ θ := by
  rw [bin_victim_iff, div_le_iff₀ hP]

theorem bin_causal_share {ε h k : ℝ} {q : X → Bool → ℝ} {xs : X} (hq : 0 < q xs false)
    (hHand : k ≤ (1 - ε) * ((q xs false - q xs true) * h)) :
    VictimOK (bd k) (bA ε h q) ((q xs false - q xs true) / q xs false) xs true := by
  rw [bin_victim_iff]
  have e : (q xs false - q xs true) / q xs false * ((1 - ε) * (q xs false * h)) =
      (1 - ε) * ((q xs false - q xs true) * h) := by
    field_simp
  rw [e]; exact hHand

theorem bin_hand_share {ε h k : ℝ} {q : X → Bool → ℝ} {xs : X} (hk : 0 ≤ k) (hq1 : 0 ≤ q xs true) (hh : 0 ≤ h)
    (hε : ε ≤ 1) (hP : 0 < (1 - ε) * ((q xs false - q xs true) * h)) :
    VictimOK (bd k) (bA ε h q) (k / ((1 - ε) * ((q xs false - q xs true) * h))) xs true := by
  rw [bin_victim_iff]
  set P := (1 - ε) * ((q xs false - q xs true) * h) with hPdef
  have hle : P ≤ (1 - ε) * (q xs false * h) := by
    have : 0 ≤ (1 - ε) * (q xs true * h) := mul_nonneg (by linarith) (mul_nonneg hq1 hh)
    rw [hPdef]; nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hP]
  exact mul_le_mul_of_nonneg_left hle hk

theorem bin_hand_share_lt_one {ε h k : ℝ} {q : X → Bool → ℝ} {xs : X}
    (hP : 0 < (1 - ε) * ((q xs false - q xs true) * h)) :
    k / ((1 - ε) * ((q xs false - q xs true) * h)) < 1 ↔ k < (1 - ε) * ((q xs false - q xs true) * h) :=
  div_lt_one hP

theorem bin_causal_lt_one {q : X → Bool → ℝ} {xs : X} (hq : 0 < q xs false) :
    (q xs false - q xs true) / q xs false < 1 ↔ 0 < q xs true := by
  rw [div_lt_one hq]
  constructor <;> intro h <;> linarith

theorem errorFree_costs {c : X → ℝ} {d : Y → ℝ} {A B : X → Y → ℝ} {ys : Y} (h0 : ∀ x, A x ys = 0) (θ θ' : ℝ)
    (x : X) : ceVictim d A θ x ys = ceVictim d A θ' x ys ∧ ceInjurer c A B θ x ys = ceInjurer c A B θ' x ys := by
  unfold ceVictim ceInjurer
  rw [h0 x]
  constructor <;> ring

theorem bin_errorFree {h : ℝ} {q : X → Bool → ℝ} (x : X) : bA 0 h q x true = 0 := by
  simp [bA]

theorem bin_fault_tendsto {h : ℝ} {q : X → Bool → ℝ} (x : X) :
    Tendsto (fun ε => bA ε h q x true) (𝓝 0) (𝓝 0) := by
  have hc : Continuous fun ε : ℝ => ε * (q x false * h) := continuous_id.mul continuous_const
  simpa [bA] using hc.tendsto' 0 0 (by simp)

theorem v57_loses_injurer :
    let c : Bool → ℝ := fun x => if x then 1 / 4 else 0
    let q : Bool → Bool → ℝ := fun x r => if r then 0 else if x then 1 / 2 else 1
    CeEfficient c (bd (1 / 4)) (bA (1 / 2) 4 q) (bB (1 / 2) 4 q) true true ∧
      Torts.Nash (ceInjurer c (bA (1 / 2) 4 q) (bB (1 / 2) 4 q) (1 / 2)) (ceVictim (bd (1 / 4)) (bA (1 / 2) 4 q) (1 / 2))
        true true ∧
      ¬ Torts.Nash (ceInjurer c (bA (1 / 2) 4 q) (bB (1 / 2) 4 q) 1) (ceVictim (bd (1 / 4)) (bA (1 / 2) 4 q) 1)
        true true := by
  intro c q
  refine ⟨fun x y => ?_, ⟨fun x => ?_, fun y => ?_⟩, fun hN => ?_⟩
  · cases x <;> cases y <;> simp [ceCost, c, q, bA, bB, bd] <;> norm_num
  · cases x <;> simp [ceInjurer, c, q, bA, bB] <;> norm_num
  · cases y <;> simp [ceVictim, q, bA, bd] <;> norm_num
  · have h1 := hN.1 false
    simp [ceInjurer, c, q, bA, bB] at h1
    norm_num at h1

end Clean

section Veil

variable {W : World} {C : Contract W}

noncomputable def meanW (C : Contract W) (l : C.Law) (b : W.Being) : ℝ :=
  (∑ t ∈ C.states, C.prob t * C.welfare l t b) / Contract.mass C

def Contraction (C : Contract W) (θ : ℝ) (lA lB : C.Law) : Prop :=
  ∀ s b, C.welfare lB s b = θ * C.welfare lA s b + (1 - θ) * meanW C lA b

theorem mass_mul_meanW (hne : C.states.Nonempty) (l : C.Law) (b : W.Being) :
    Contract.mass C * meanW C l b = ∑ t ∈ C.states, C.prob t * C.welfare l t b := by
  have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  unfold meanW
  field_simp

theorem contraction_expect_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {lA lB : C.Law} (hc : Contraction C θ lA lB)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) : C.expect φ lA b ≤ C.expect φ lB b := by
  unfold Contract.expect
  set m := meanW C lA b with hm
  have hpt : ∀ s, θ * φ (C.welfare lA s b) + (1 - θ) * φ m ≤ φ (C.welfare lB s b) := fun s => by
    rw [hc s b]
    have := hφ.2.2 (Set.mem_univ (C.welfare lA s b)) (Set.mem_univ m) h0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simpa [smul_eq_mul] using this
  have hsum : ∑ s ∈ C.states, C.prob s * (θ * φ (C.welfare lA s b) + (1 - θ) * φ m) ≤
      ∑ s ∈ C.states, C.prob s * φ (C.welfare lB s b) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (C.prob_pos s).le
  have e : ∑ s ∈ C.states, C.prob s * (θ * φ (C.welfare lA s b) + (1 - θ) * φ m) =
      θ * ∑ s ∈ C.states, C.prob s * φ (C.welfare lA s b) + (1 - θ) * (Contract.mass C * φ m) := by
    rw [Contract.mass, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hJ : ∑ s ∈ C.states, C.prob s * φ (C.welfare lA s b) ≤ Contract.mass C * φ m :=
    Contract.jensen_states hφ.2 (fun s => C.welfare lA s b)
  have hJ' := mul_le_mul_of_nonneg_left hJ (by linarith : (0 : ℝ) ≤ 1 - θ)
  linarith

theorem contraction_prefers {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {lA lB : C.Law} (hc : Contraction C θ lA lB) :
    C.Prefers lB lA :=
  Contract.prefers_of_expect fun _ hφ b => contraction_expect_le h0 h1 hc hφ b

theorem contraction_mean_eq {θ : ℝ} {lA lB : C.Law} (hc : Contraction C θ lA lB) (b : W.Being) :
    C.expect id lA b = C.expect id lB b := by
  unfold Contract.expect
  rcases C.states.eq_empty_or_nonempty with he | hne
  · simp [he]
  have e1 : ∀ s, C.prob s * id (C.welfare lB s b) =
      C.prob s * (θ * C.welfare lA s b + (1 - θ) * meanW C lA b) := fun s => by rw [id, hc s b]
  rw [Finset.sum_congr rfl fun s _ => e1 s]
  have e : ∑ s ∈ C.states, C.prob s * (θ * C.welfare lA s b + (1 - θ) * meanW C lA b) =
      θ * ∑ s ∈ C.states, C.prob s * C.welfare lA s b + (1 - θ) * (Contract.mass C * meanW C lA b) := by
    rw [Contract.mass, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, mass_mul_meanW hne]
  simp only [id]
  ring

theorem contraction_meanW {θ : ℝ} {lA lB : C.Law} (hc : Contraction C θ lA lB) (b : W.Being) :
    meanW C lB b = meanW C lA b := by
  have := contraction_mean_eq hc b
  unfold Contract.expect at this
  simp only [id] at this
  unfold meanW
  rw [this]

theorem contraction_superior {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {lA lB : C.Law} (hc : Contraction C θ lA lB)
    {s0 : C.State} {b0 : W.Being} (hr : C.welfare lA s0 b0 < meanW C lA b0) : C.Superior lB lA := by
  refine Contract.superior_of_expect' (fun φ hφ b => contraction_expect_le h0 h1.le hc hφ b)
    (chooser_min (meanW C lA b0)) (b0 := b0) ?_
  unfold Contract.expect
  have h1' : 0 < 1 - θ := by linarith
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · dsimp only
    rw [hc s b0]
    by_cases hw : C.welfare lA s b0 ≤ meanW C lA b0
    · have : C.welfare lA s b0 ≤ θ * C.welfare lA s b0 + (1 - θ) * meanW C lA b0 := by
        nlinarith [mul_nonneg h1'.le (sub_nonneg.2 hw)]
      exact (min_le_left _ _).trans (le_min this hw)
    · have : meanW C lA b0 ≤ θ * C.welfare lA s b0 + (1 - θ) * meanW C lA b0 := by
        nlinarith [mul_nonneg h0 (sub_nonneg.2 (not_le.1 hw).le)]
      exact (min_le_right _ _).trans (le_min this le_rfl)
  · dsimp only
    rw [hc s0 b0, min_eq_left hr.le]
    refine lt_min ?_ hr
    nlinarith [mul_pos h1' (sub_pos.2 hr)]

theorem contraction_not_justified {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {lA lB : C.Law} (hc : Contraction C θ lA lB)
    {s0 : C.State} {b0 : W.Being} (hr : C.welfare lA s0 b0 < meanW C lA b0) (hf : lB ∈ C.feasible) :
    ¬ C.Justified lA :=
  Contract.not_justified_of_superior hf (contraction_superior h0 h1 hc hr)

theorem contraction_mono {θ θ' : ℝ} (h0 : 0 ≤ θ') (hθ : θ' ≤ θ) {lA lB lB' : C.Law} (hc : Contraction C θ lA lB)
    (hc' : Contraction C θ' lA lB') {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ lB b ≤ C.expect φ lB' b := by
  rcases eq_or_lt_of_le (h0.trans hθ) with h | h
  · subst h
    have : θ' = 0 := le_antisymm hθ h0
    subst this
    unfold Contract.expect
    exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hc s b, hc' s b])
  · have hcc : Contraction C (θ' / θ) lB lB' := fun s b => by
      rw [hc' s b, contraction_meanW hc b, hc s b]
      field_simp
      ring
    exact contraction_expect_le (div_nonneg h0 h.le) ((div_le_one h).2 hθ) hcc hφ b

theorem errorFree_same {θ : ℝ} {lA lB : C.Law} (hc : Contraction C θ lA lB)
    (h0 : ∀ s b, C.welfare lA s b = meanW C lA b) : ∀ s b, C.welfare lB s b = C.welfare lA s b := fun s b => by
  rw [hc s b, h0 s b]; ring

theorem errorFree_tie {θ : ℝ} {lA lB : C.Law} (hc : Contraction C θ lA lB)
    (h0 : ∀ s b, C.welfare lA s b = meanW C lA b) : ¬ C.Superior lB lA ∧ ¬ C.Superior lA lB :=
  BenchmarkGaps.samePath_tie (errorFree_same hc h0)

theorem not_simplerSame {θ : ℝ} (h1 : θ < 1) {lA lB : C.Law} (hc : Contraction C θ lA lB) {s0 : C.State}
    {b0 : W.Being} (hr : C.welfare lA s0 b0 < meanW C lA b0) (K : Simplicity.Complexity C) :
    ¬ Simplicity.SimplerSame K lA lB := by
  rintro ⟨hg, hcost, -⟩
  have e1 := K.welfare_eq lA s0 b0
  have e2 := K.welfare_eq lB s0 b0
  have h3 := hcost s0 b0
  have h4 := hg s0 b0
  have h5 : C.welfare lA s0 b0 < C.welfare lB s0 b0 := by
    rw [hc s0 b0]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - θ) (sub_pos.2 hr)]
  linarith

theorem costly_share_not_superior {θ : ℝ} {lA lB lB' : C.Law} (hc : Contraction C θ lA lB')
    {κ : C.State → W.Being → ℝ} (hκ : ∀ s b, 0 ≤ κ s b) (hB : ∀ s b, C.welfare lB s b = C.welfare lB' s b - κ s b)
    {s0 : C.State} {b0 : W.Being} (hκ0 : 0 < κ s0 b0) : ¬ C.Superior lB lA := by
  have hle : ∀ b, C.expect id lB b ≤ C.expect id lA b := fun b => by
    rw [contraction_mean_eq hc b]
    unfold Contract.expect
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by rw [hB s b]; simp only [id]; linarith [hκ s b])
      (C.prob_pos s).le
  have hlt : C.expect id lB b0 < C.expect id lA b0 := by
    rw [contraction_mean_eq hc b0]
    unfold Contract.expect
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
      (by rw [hB s b0]; simp only [id]; linarith [hκ s b0]) (C.prob_pos s).le)
      ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left (by rw [hB s0 b0]; simp only [id]; linarith) (C.prob_pos s0)⟩
  refine Contract.not_superior_of_lt chooser_id ((Filter.eventually_ge_atTop (W.gen b0)).mono fun T hT => ?_)
  rw [Contract.value_eq, Contract.value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
    ⟨b0, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (C.chance_pos b0)⟩

theorem floor_superior {lA lB : C.Law} (hfl : ∀ s b, meanW C lB b ≤ C.welfare lA s b) {b0 : W.Being}
    (hu : C.expect id lB b0 < C.expect id lA b0) : C.Superior lA lB :=
  Contract.superior_of_expect' (fun _ hφ b => Contract.expect_le_of_mean_floor hφ fun s => hfl s b) chooser_id hu

end Veil

section Transfer

theorem pd_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b t : ℝ} (ht : 0 ≤ t) (hab : a ≤ b - t) :
    φ a + φ b ≤ φ (a + t) + φ (b - t) := by
  have c1 := Contract.chord hφ (u := a) (t := a + t) (v := b) (by linarith) (by linarith)
  have c2 := Contract.chord hφ (u := a) (t := b - t) (v := b) (by linarith) (by linarith)
  rcases eq_or_lt_of_le (show a ≤ b by linarith) with h | h
  · have : t = 0 := by linarith
    subst this; simp
  · have hd : 0 < b - a := by linarith
    have : (b - a) * (φ a + φ b) ≤ (b - a) * (φ (a + t) + φ (b - t)) := by
      have e1 : b - (a + t) = b - a - t := by ring
      have e2 : a + t - a = t := by ring
      have e3 : b - (b - t) = t := by ring
      have e4 : b - t - a = b - a - t := by ring
      rw [e1, e2] at c1
      rw [e3, e4] at c2
      nlinarith
    exact le_of_mul_le_mul_left this hd

theorem pd_lt_min {a b t : ℝ} (ht : 0 < t) (hab : a < b - t) :
    let m := min (a + t) (b - t)
    min a m + min b m < min (a + t) m + min (b - t) m := by
  intro m
  have hm1 : m ≤ a + t := min_le_left _ _
  have hm2 : m ≤ b - t := min_le_right _ _
  have ham : a < m := lt_min (by linarith) hab
  rw [min_eq_right hm1, min_eq_right hm2, min_eq_left ham.le]
  have : min b m ≤ m := min_le_right _ _
  linarith

theorem pd_needed {a b t : ℝ} (hab : a ≤ b) (hneg : b - t < a) :
    ∃ φ, Chooser φ ∧ φ (a + t) + φ (b - t) < φ a + φ b := by
  refine ⟨fun x => min x a, chooser_min a, ?_⟩
  simp only
  rw [min_eq_right (by linarith : a ≤ a + t), min_eq_left hneg.le, min_self, min_eq_right hab]
  linarith

variable {W : World} {C : Contract W}

theorem transfer_prefers (S : Finset W.Being) {lA lB : C.Law} (v j : C.State → W.Being) (t : C.State → ℝ)
    (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S) (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s))
    (hwv : ∀ s, C.welfare lB s (v s) = C.welfare lA s (v s) + t s)
    (hwj : ∀ s, C.welfare lB s (j s) = C.welfare lA s (j s) - t s)
    (hrest : ∀ s b, b ≠ v s → b ≠ j s → C.welfare lB s b = C.welfare lA s b)
    (ht : ∀ s, 0 ≤ t s) (hpd : ∀ s, C.welfare lA s (v s) ≤ C.welfare lA s (j s) - t s) :
    C.Prefers lB lA := by
  have hout : ∀ s b, b ∉ S → C.welfare lB s b = C.welfare lA s b := fun s b hb =>
    hrest s b (fun e => hb (e ▸ hv s)) (fun e => hb (e ▸ hj s))
  refine Contract.prefers_of_delta S hout fun φ hφ => ?_
  unfold Contract.delta
  refine Finset.sum_nonneg fun s _ => ?_
  rw [Finset.sum_eq_add_of_mem (v s) (j s) (hv s) (hj s) (hvj s) fun b _ hb => by
    rw [hrest s b hb.1 hb.2, sub_self, mul_zero]]
  rw [hwv s, hwj s, hch s]
  have := pd_le hφ.2 (ht s) (hpd s)
  have hp : 0 ≤ C.prob s * C.chance (j s) := mul_nonneg (C.prob_pos s).le (C.chance_pos _).le
  nlinarith

theorem transfer_superior (S : Finset W.Being) {lA lB : C.Law} (v j : C.State → W.Being) (t : C.State → ℝ)
    (hv : ∀ s, v s ∈ S) (hj : ∀ s, j s ∈ S) (hvj : ∀ s, v s ≠ j s) (hch : ∀ s, C.chance (v s) = C.chance (j s))
    (hwv : ∀ s, C.welfare lB s (v s) = C.welfare lA s (v s) + t s)
    (hwj : ∀ s, C.welfare lB s (j s) = C.welfare lA s (j s) - t s)
    (hrest : ∀ s b, b ≠ v s → b ≠ j s → C.welfare lB s b = C.welfare lA s b)
    (ht : ∀ s, 0 ≤ t s) (hpd : ∀ s, C.welfare lA s (v s) ≤ C.welfare lA s (j s) - t s) {s0 : C.State}
    (ht0 : 0 < t s0) (hpd0 : C.welfare lA s0 (v s0) < C.welfare lA s0 (j s0) - t s0) (hf : lB ∈ C.feasible) :
    C.Superior lB lA ∧ ¬ C.Justified lA := by
  have hout : ∀ s b, b ∉ S → C.welfare lB s b = C.welfare lA s b := fun s b hb =>
    hrest s b (fun e => hb (e ▸ hv s)) (fun e => hb (e ▸ hj s))
  have hpref := transfer_prefers S v j t hv hj hvj hch hwv hwj hrest ht hpd
  set a := C.welfare lA s0 (v s0)
  set b := C.welfare lA s0 (j s0)
  set m := min (a + t s0) (b - t s0)
  have hdelta : 0 < Contract.delta C S (fun x => min x m) lB lA := by
    unfold Contract.delta
    have hsplit : ∀ s, ∑ x ∈ S, C.prob s * C.chance x * (min (C.welfare lB s x) m - min (C.welfare lA s x) m) =
        C.prob s * C.chance (j s) * ((min (C.welfare lA s (v s) + t s) m + min (C.welfare lA s (j s) - t s) m) -
          (min (C.welfare lA s (v s)) m + min (C.welfare lA s (j s)) m)) := fun s => by
      rw [Finset.sum_eq_add_of_mem (v s) (j s) (hv s) (hj s) (hvj s) fun x _ hx => by
        rw [hrest s x hx.1 hx.2, sub_self, mul_zero]]
      rw [hwv s, hwj s, hch s]
      ring
    simp only [hsplit]
    refine Finset.sum_pos' (fun s _ => ?_) ⟨s0, C.mem_states s0, ?_⟩
    · have := pd_le (chooser_min m).2 (ht s) (hpd s)
      have hp : 0 ≤ C.prob s * C.chance (j s) := mul_nonneg (C.prob_pos s).le (C.chance_pos _).le
      exact mul_nonneg hp (by linarith)
    · have := pd_lt_min (a := a) (b := b) ht0 hpd0
      have hp : 0 < C.prob s0 * C.chance (j s0) := mul_pos (C.prob_pos s0) (C.chance_pos _)
      exact mul_pos hp (by simp only at this; linarith)
  have hsup : C.Superior lB lA := ⟨hpref, fun x => min x m, chooser_min m,
    (Contract.eventually_value_sub S hout _).mono fun T hT => by linarith⟩
  exact ⟨hsup, Contract.not_justified_of_superior hf hsup⟩

end Transfer

namespace Models

open Worlds Tab3

noncomputable def wE (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = s then -3 else 0) else (if b = s then -2 else -1 / 2)

theorem wE_nonpos (l : Bool) (s b : Fin 3) : wE l s b ≤ 0 := by
  unfold wE; split_ifs <;> norm_num

theorem wE_contraction : Contraction (mk3 Bool wE wE_nonpos) (1 / 2) true false := fun s b => by
  rw [welfare_mk3, welfare_mk3]
  unfold meanW
  rw [mass_mk3]
  simp only [welfare_mk3, prob_mk3, one_mul]
  fin_cases s <;> fin_cases b <;> simp [wE, Fin.sum_univ_three] <;> norm_num

theorem apportion_wins : (mk3 Bool wE wE_nonpos).Superior false true ∧ ¬ (mk3 Bool wE wE_nonpos).Justified true ∧
    (mk3 Bool wE wE_nonpos).Justified false := by
  have hr : (mk3 Bool wE wE_nonpos).welfare true 0 0 < meanW (mk3 Bool wE wE_nonpos) true 0 := by
    unfold meanW
    rw [mass_mk3]
    simp only [welfare_mk3, prob_mk3, one_mul]
    simp [wE, Fin.sum_univ_three]
  have hsup := contraction_superior (by norm_num) (by norm_num) wE_contraction hr
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    justified_bool (chooser_min (-1)) ?_⟩
  simp [wE, Fin.sum_univ_three]
  norm_num

noncomputable def wS (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = s then -3 else -1 / 2) else (if b = s then -5 / 2 else -1)

theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; split_ifs <;> norm_num

theorem split : (mk3 Bool wS wS_nonpos).Justified true ∧ (mk3 Bool wS wS_nonpos).Justified false := by
  refine ⟨justified_bool chooser_id ?_, justified_bool (chooser_min (-5 / 2)) ?_⟩
  · simp [wS, Fin.sum_univ_three]; norm_num
  · simp [wS, Fin.sum_univ_three]; norm_num

noncomputable def wF (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = s then -3 else 0) else (if b = s then -11 / 4 else -13 / 4)

theorem wF_nonpos (l : Bool) (s b : Fin 3) : wF l s b ≤ 0 := by
  unfold wF; split_ifs <;> norm_num

theorem v57_wins : (mk3 Bool wF wF_nonpos).Superior true false ∧ ¬ (mk3 Bool wF wF_nonpos).Justified false ∧
    (mk3 Bool wF wF_nonpos).Justified true := by
  have hsup : (mk3 Bool wF wF_nonpos).Superior true false := by
    refine floor_superior (b0 := 0) (fun s b => ?_) ?_
    · unfold meanW
      rw [mass_mk3]
      simp only [welfare_mk3, prob_mk3, one_mul]
      fin_cases s <;> fin_cases b <;> simp [wF, Fin.sum_univ_three] <;> norm_num
    · unfold Contract.expect
      simp only [welfare_mk3, prob_mk3, one_mul, id]
      simp [wF, Fin.sum_univ_three]
      norm_num
  exact ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    justified_bool chooser_id (by simp [wF, Fin.sum_univ_three]; norm_num)⟩

theorem g3 : BadMinority (mk3 Bool wE wE_nonpos) ∧ BadMinority (mk3 Bool wS wS_nonpos) ∧
    BadMinority (mk3 Bool wF wF_nonpos) :=
  ⟨badMinority_mk3, badMinority_mk3, badMinority_mk3⟩

end Models

end Lex.CareErrors
