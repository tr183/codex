import Lex.BareLasting
import Lex.Environment
import Lex.FromTheWorstUp
import Lex.Representation

namespace Lex.WorldsThatEnd

open Finset Filter Contract BareCounting BareLasting Catastrophe LongRun Environment Lex.Representation

theorem finite_of_chance {B : Type*} {p : B → ℝ} {q : ℝ} (hq : 0 < q) (h : ∀ b, q ≤ p b) (hs : Summable p) : Finite B := by
  by_contra hB
  have := not_finite_iff_infinite.1 hB
  exact hq.ne' ((summable_const_iff q).1 (Summable.of_nonneg_of_le (fun _ => hq.le) h hs))

variable {W : World} {C : Contract W} {N : ℕ}

theorem ends_of_finite [Finite W.Being] : ∃ N, Ends W N := by
  cases nonempty_fintype W.Being
  exact ⟨univ.sup W.gen, fun b => le_sup (mem_univ b)⟩

def SupAt (C : Contract W) (T : ℕ) (a b : C.Law) : Prop :=
  (∀ φ, Chooser φ → C.value T φ b ≤ C.value T φ a) ∧ ∃ φ, Chooser φ ∧ C.value T φ b < C.value T φ a

theorem superior_iff_dates {a b : C.Law} : C.Superior a b ↔ ∀ᶠ T in atTop, SupAt C T a b := by
  rw [FromTheWorstUp.superior_iff_horizon, ← eventually_and]
  refine eventually_congr (Eventually.of_forall fun T => ?_)
  rw [← FromTheWorstUp.weak_iff fun p _ => FromTheWorstUp.chanceOf_nonneg p, ← FromTheWorstUp.some_iff fun p _ => FromTheWorstUp.chanceOf_nonneg p]
  have e : ∀ φ (l : C.Law), ∑ p ∈ FromTheWorstUp.places C T, FromTheWorstUp.chanceOf C p * φ (FromTheWorstUp.at_ (C.welfare l) p) = C.value T φ l := fun φ l =>
    (FromTheWorstUp.valueP_places T φ (C.welfare l)).symm
  unfold SupAt FiniteLots.Weak
  simp only [e]

theorem upto_eq (hN : Ends W N) {T : ℕ} (hT : N ≤ T) : W.upto T = W.upto N := by
  ext b
  rw [W.mem_upto, W.mem_upto]
  exact ⟨fun _ => hN b, fun h => h.trans hT⟩

theorem superiorP_iff (hN : Ends W N) {u v : C.State → W.Being → ℝ} : SuperiorP C u v ↔
    (∀ φ, Chooser φ → valueP C N φ v ≤ valueP C N φ u) ∧ ∃ φ, Chooser φ ∧ valueP C N φ v < valueP C N φ u := by
  have e : ∀ T, N ≤ T → ∀ φ (x : C.State → W.Being → ℝ), valueP C T φ x = valueP C N φ x := fun T hT φ x => by
    unfold valueP; rw [upto_eq hN hT]
  unfold SuperiorP PrefersP
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    obtain ⟨T, ⟨h3, h4⟩, hT⟩ := ((h1.and h2).and (eventually_ge_atTop N)).exists
    exact ⟨fun ψ hψ => by rw [← e T hT, ← e T hT]; exact h3 ψ hψ, φ, hφ, by rw [← e T hT, ← e T hT]; exact h4⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨(eventually_ge_atTop N).mono fun T hT ψ hψ => by rw [e T hT, e T hT]; exact h1 ψ hψ, φ, hφ, (eventually_ge_atTop N).mono fun T hT => by rw [e T hT, e T hT]; exact h2⟩

theorem superiorAPG_iff (hN : Ends W N) {cap : W.Being → Prop} {a b : C.Law} : C.SuperiorAPG cap a b ↔
    (∀ φ, Chooser φ → valueP C N φ (C.apgProfile cap (C.welfare b)) ≤ valueP C N φ (C.apgProfile cap (C.welfare a))) ∧
      ∃ φ, Chooser φ ∧ valueP C N φ (C.apgProfile cap (C.welfare b)) < valueP C N φ (C.apgProfile cap (C.welfare a)) :=
  superiorP_iff hN

section Burden

variable {P : W.Being → Prop} {l l' : C.Law} {a c g L : ℝ}

theorem wIn_eq (hN : Ends W N) {T : ℕ} (hT : N ≤ T) : wIn C P T = wIn C P N := by unfold wIn; rw [upto_eq hN hT]
theorem wOut_eq (hN : Ends W N) {T : ℕ} (hT : N ≤ T) : wOut C P T = wOut C P N := by unfold wOut; rw [upto_eq hN hT]

theorem permanent_loss_iff [Nonempty C.State] (hN : Ends W N) (h : TwoGroup C P l l' a c g L) (hQ : ∃ b, ¬ P b) : C.Superior l' l ↔ g * wIn C P N ≤ L * wOut C P N := by
  rw [h.superior_iff hQ]
  refine ⟨fun h1 => ?_, fun h1 => (eventually_ge_atTop N).mono fun T hT => by rw [wIn_eq hN hT, wOut_eq hN hT]; exact h1⟩
  obtain ⟨T, h2, hT⟩ := (h1.and (eventually_ge_atTop N)).exists
  rwa [wIn_eq hN hT, wOut_eq hN hT] at h2

theorem permanent_loss [Nonempty C.State] (hN : Ends W N) (h : TwoGroup C P l l' a c g L) (hQ : ∃ b, ¬ P b) {n : ℝ} (hn : n * wIn C P N ≤ wOut C P N) (hg : g ≤ n * L) : C.Superior l' l := by
  refine (permanent_loss_iff hN h hQ).2 ?_
  have h0 : 0 ≤ wIn C P N := sum_nonneg fun b _ => (C.chance_pos b).le
  have h1 := mul_le_mul_of_nonneg_right hg h0
  have h2 := mul_le_mul_of_nonneg_left hn h.loss.le
  linarith

theorem shrinking [Nonempty C.State] (hN : Ends W N) (h : TwoGroup C P l l' a c g L) (hQ : ∃ b, ¬ P b) (hout : wOut C P N < wIn C P N) (hg : L ≤ g) : ¬ C.Superior l' l := fun h1 => by
  have h2 := (permanent_loss_iff hN h hQ).1 h1
  have h0 : 0 ≤ wOut C P N := sum_nonneg fun b _ => (C.chance_pos b).le
  have h3 := mul_le_mul_of_nonneg_right hg (h0.trans hout.le)
  have h4 := mul_lt_mul_of_pos_left hout h.loss
  linarith

theorem halving {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : ∑ k ∈ range n, κ * (1 / 2) ^ (k + 1) < κ := by
  have : ∑ k ∈ range n, κ * (1 / 2 : ℝ) ^ (k + 1) = κ * (1 - (1 / 2) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [this]
  have := pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  nlinarith

end Burden

noncomputable def people (C : Contract W) (T : ℕ) : ℝ := ∑ b ∈ W.upto T, C.chance b

theorem tipping {lc lu : C.Law} {t g L : ℝ} {n0 : ℕ} (hN : Ends W N) (hn : n0 ≤ N) (hfl : ∀ s b, t ≤ C.welfare lc s b)
    (hearly : ∀ b, W.gen b ≤ n0 → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) (hlate : ∀ b, n0 < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L)
    (h : g * people C n0 < L * (people C N - people C n0)) : C.Superior lc lu := by
  classical
  refine sustaining_of_ends hN hfl ?_
  have hsub : W.upto n0 ⊆ W.upto N := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hn)
  have e : people C N - people C n0 = ∑ b ∈ W.upto N \ W.upto n0, C.chance b := by
    unfold people; rw [← sum_sdiff hsub]; ring
  rw [e] at h
  rw [← sum_sdiff hsub]
  have h1 : ∑ b ∈ W.upto n0, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g * people C n0 := by
    unfold people
    rw [mul_sum]
    exact sum_le_sum fun b hb => by rw [mul_comm g]; exact mul_le_mul_of_nonneg_left (hearly b (W.mem_upto.1 hb)) (C.chance_pos b).le
  have h2 : ∑ b ∈ W.upto N \ W.upto n0, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L * ∑ b ∈ W.upto N \ W.upto n0, C.chance b := by
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hb' : n0 < W.gen b := by rw [Finset.mem_sdiff, W.mem_upto, W.mem_upto] at hb; omega
    rw [mul_comm (-L)]
    exact mul_le_mul_of_nonneg_left (hlate b hb') (C.chance_pos b).le
  linarith

section Danger

variable {Z : Hazard C} {lV lP : C.Law} {g w z : ℝ}

theorem prohibition_iff (hN : Ends W N) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z) (hx : 0 < exposed (genW C) Z.q N) :
    C.Superior lP lV ↔ safe (genW C) Z.q N * g + exposed (genW C) Z.q N * w ≤ Catastrophe.mass (genW C) N * z := by
  rw [superior_iff_of_ends hN, prefers_at_iff Z hV hP N]
  exact and_iff_left ⟨_, chooser_min z, min_prefers_sure Z hV hP hwz hx⟩

theorem margin_eq : Catastrophe.mass (genW C) N * z - (safe (genW C) Z.q N * g + exposed (genW C) Z.q N * w) = ∑ n ∈ range (N + 1), genW C n * ((z - w) - (1 - Z.q n) * (g - w)) := by
  unfold Catastrophe.mass safe exposed
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by ring

theorem prohibition_from {p : ℝ} (hN : Ends W N) (hA : Accumulates Z p) (hm : ∀ m n, m ≤ n → n ≤ N → genW C m ≤ genW C n) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g)
    (hwz : w < z) (hx : 0 < exposed (genW C) Z.q N) (h : (1 - p) * (g - w) ≤ p * ((N : ℝ) + 1) * (z - w)) : C.Superior lP lV := by
  rw [prohibition_iff hN hV hP hwz hx]
  let c : ℕ → ℝ := fun n => genW C (min n N)
  have ec : ∀ n ∈ range (N + 1), c n = genW C n := fun n hn => by
    show genW C (min n N) = _
    rw [min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn))]
  have e1 : safe c Z.q N = safe (genW C) Z.q N := sum_congr rfl fun n hn => by rw [ec n hn]
  have e2 : Catastrophe.mass c N = Catastrophe.mass (genW C) N := sum_congr rfl ec
  have hb := safe_bound (c := c) (fun n => genW_nonneg C _) (fun m n hmn => hm _ _ (min_le_min_right N hmn) (min_le_right _ _)) hA.p_pos hA.p_le hA.bound N
  rw [e1, e2] at hb
  have hM := mass_nonneg (genW_nonneg C) N
  have hE := safe_add_exposed (genW C) Z.q N
  have hpT : 0 < p * ((N : ℝ) + 1) := mul_pos hA.p_pos (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hwg)
  have h2 := mul_le_mul_of_nonneg_right h hM
  have h3 : p * ((N : ℝ) + 1) * (safe (genW C) Z.q N * (g - w)) ≤ p * ((N : ℝ) + 1) * (Catastrophe.mass (genW C) N * (z - w)) := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 hpT
  rw [show exposed (genW C) Z.q N = Catastrophe.mass (genW C) N - safe (genW C) Z.q N by linarith]
  linarith

theorem danger_from {n1 k : ℕ} {κ m : ℝ} (hN : Ends W (n1 + k)) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g) (hwz : w < z) (hx : 0 < exposed (genW C) Z.q (n1 + k)) (hm : 0 ≤ m)
    (hκ : ∀ n, n1 < n → n ≤ n1 + k → κ ≤ genW C n) (hq : ∀ n, n1 < n → (1 - Z.q n) * (g - w) ≤ (z - w) - m) (h : Catastrophe.mass (genW C) n1 * (g - z) ≤ κ * m * k) : C.Superior lP lV := by
  rw [prohibition_iff hN hV hP hwz hx, ← sub_nonneg, margin_eq, show n1 + k + 1 = (n1 + 1) + k by ring, sum_range_add]
  have h1 : -(Catastrophe.mass (genW C) n1 * (g - z)) ≤ ∑ n ∈ range (n1 + 1), genW C n * ((z - w) - (1 - Z.q n) * (g - w)) := by
    unfold Catastrophe.mass
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_le_sum fun n _ => ?_
    have := mul_nonneg (genW_nonneg C n) (mul_nonneg (Hazard.q_nonneg Z n) (sub_nonneg.2 hwg))
    nlinarith
  have h2 : κ * m * k ≤ ∑ j ∈ range k, genW C (n1 + 1 + j) * ((z - w) - (1 - Z.q (n1 + 1 + j)) * (g - w)) := by
    have : ∑ _j ∈ range k, κ * m = κ * m * k := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    rw [← this]
    refine sum_le_sum fun j hj => ?_
    have h3 := hκ (n1 + 1 + j) (by omega) (by have := mem_range.1 hj; omega)
    have h4 := hq (n1 + 1 + j) (by omega)
    exact (mul_le_mul_of_nonneg_right h3 hm).trans (mul_le_mul_of_nonneg_left (by linarith) (genW_nonneg C _))
  linarith

theorem dying {Z' : Hazard C} {lR lC : C.Law} {gR gC : ℝ} (hN : Ends W N) (hR : Leaky Z lR gR w) (hC : Leaky Z' lC gC w) (h1 : w < gC) (h2 : gC ≤ gR)
    (h : safe (genW C) Z.q N * (gR - w) < safe (genW C) Z'.q N * (gC - w)) : C.Superior lC lR := by
  have hM : 0 < Contract.mass C := Z.stateMass_pos
  have e1 := safe_add_exposed (genW C) Z.q N
  have e2 := safe_add_exposed (genW C) Z'.q N
  have h0 : 0 ≤ safe (genW C) Z.q N := safe_nonneg (genW_nonneg C) (Hazard.q_le_one Z) N
  rw [superior_iff_of_ends hN]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [Bottlenecks.value_after Z hR, Bottlenecks.value_after Z' hC]
    refine mul_le_mul_of_nonneg_left ?_ hM.le

    have hc : (gC - w) * (φ gR - φ w) ≤ (gR - w) * (φ gC - φ w) := by
      have hd : 0 < gR - w := by linarith
      have h3 := hφ.2.2 (Set.mem_univ gR) (Set.mem_univ w) (div_nonneg (by linarith : 0 ≤ gC - w) hd.le) (div_nonneg (by linarith : 0 ≤ gR - gC) hd.le) (by field_simp; ring)
      simp only [smul_eq_mul] at h3
      rw [show (gC - w) / (gR - w) * gR + (gR - gC) / (gR - w) * w = gC by field_simp; ring] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hd.le
      have h5 : (gR - w) * ((gC - w) / (gR - w) * φ gR + (gR - gC) / (gR - w) * φ w) = (gC - w) * φ gR + (gR - gC) * φ w := by field_simp
      rw [h5] at h4
      linarith
    have h3 : 0 ≤ φ gC - φ w := sub_nonneg.2 (hφ.1 h1.le)
    have h4 := mul_le_mul_of_nonneg_left hc h0
    have h5 := mul_le_mul_of_nonneg_right h.le h3
    have h6 : (gC - w) * (safe (genW C) Z.q N * (φ gR - φ w)) ≤ (gC - w) * (safe (genW C) Z'.q N * (φ gC - φ w)) := by linarith
    have h7 := le_of_mul_le_mul_left h6 (sub_pos.2 h1)
    have h8 : exposed (genW C) Z.q N = Catastrophe.mass (genW C) N - safe (genW C) Z.q N := by linarith
    have h9 : exposed (genW C) Z'.q N = Catastrophe.mass (genW C) N - safe (genW C) Z'.q N := by linarith
    rw [h8, h9]
    linarith
  · rw [Bottlenecks.value_after Z hR, Bottlenecks.value_after Z' hC]
    refine mul_lt_mul_of_pos_left ?_ hM
    simp only [id]
    have h8 : exposed (genW C) Z.q N = Catastrophe.mass (genW C) N - safe (genW C) Z.q N := by linarith
    have h9 : exposed (genW C) Z'.q N = Catastrophe.mass (genW C) N - safe (genW C) Z'.q N := by linarith
    rw [h8, h9]
    linarith

end Danger

section Earth

open World

variable {ê t a c ρ : ℝ} {l lS : C.Law}

def above (C : Contract W) (l : C.Law) (ê : ℝ) (s : C.State) (n : ℕ) : ℝ := C.env l s .earth n - ê

theorem mem_gen (hE : ∀ b, W.place b = .earth) {n : ℕ} {b : W.Being} : b ∈ atGen W .earth n ↔ W.gen b = n := by
  unfold World.atGen
  rw [mem_filter, W.mem_upto]
  exact ⟨fun h => h.2.2, fun h => ⟨h.le, hE b, h⟩⟩

theorem weight_nonneg (n : ℕ) : 0 ≤ genWeight C n := sum_nonneg fun b _ => (C.chance_pos b).le

theorem step (hE : ∀ b, W.place b = .earth) (hT : TangentsGen C ê t a c ρ) (l : C.Law) (s : C.State) (n : ℕ) :
    ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤ genWeight C n * ((a * (ρ - 1) + c) * above C l ê s n + a * (above C l ê s n - above C l ê s (n + 1))) := by
  have h1 : ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤ ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (C.share l s b) (C.env l s .earth n) - t) := by
    refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    have hw := C.welfare_eq l s b
    rw [hE b, (mem_gen hE).1 hb] at hw
    linarith [C.suffering_nonneg l s b]
  have h2 := hT.gen_le n (C.share l s) (C.env l s .earth n) (C.share_nonneg l s) (C.env_nonneg l s .earth n)
  have hbud : ∑ b ∈ atGen W .earth n, C.share l s b ≤ C.use l s .earth n := taken_le_use l s .earth n
  have hstep := C.env_step l s .earth n
  have hr := hT.regen_le _ (C.env_nonneg l s .earth n)
  have h5 : a * (∑ b ∈ atGen W .earth n, C.share l s b - (C.regen .earth ê - ê)) ≤ a * ((ρ - 1) * above C l ê s n + (above C l ê s n - above C l ê s (n + 1))) :=
    mul_le_mul_of_nonneg_left (by unfold above; linarith) hT.a_nonneg
  refine h1.trans (h2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h5 _) (weight_nonneg n)).trans (le_of_eq ?_)))
  unfold above
  ring

theorem running_down (hN : Ends W N) (hE : ∀ b, W.place b = .earth) (hT : TangentsGen C ê t a c ρ) (hS : ∀ s b, t ≤ C.welfare lS s b)
    (h : ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (N + 1), genWeight C n * ((a * (ρ - 1) + c) * above C l ê s n + a * (above C l ê s n - above C l ê s (n + 1))) < 0) : C.Superior lS l := by
  refine sustaining_of_ends hN hS (lt_of_le_of_lt ?_ h)
  have e : ∑ b ∈ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) = ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (N + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_fiberwise_of_maps_to (s := W.upto N) (t := range (N + 1)) (g := W.gen) (fun b hb => mem_range.2 (Nat.lt_succ_of_le (W.mem_upto.1 hb)))]
    refine sum_congr rfl fun n hn => sum_congr ?_ fun b _ => by ring
    have hnN := mem_range.1 hn
    ext b
    rw [mem_filter, W.mem_upto, mem_gen hE]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [e]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => step hE hT l s n) (C.prob_pos s).le

theorem running_down_equal {κ : ℝ} (hκ : 0 < κ) (hN : Ends W N) (hE : ∀ b, W.place b = .earth) (hw : ∀ n ≤ N, genWeight C n = κ) (hT : TangentsGen C ê t a c ρ) (h0 : ∀ s, C.env l s .earth 0 = ê)
    (hS : ∀ s b, t ≤ C.welfare lS s b) (h : a * ∑ s ∈ C.states, C.prob s * (ê - C.env l s .earth (N + 1)) < (a * (ρ - 1) + c) * shortfall C l ê N) : C.Superior lS l := by
  refine running_down hN hE hT hS ?_
  have e : ∀ s, ∑ n ∈ range (N + 1), genWeight C n * ((a * (ρ - 1) + c) * above C l ê s n + a * (above C l ê s n - above C l ê s (n + 1))) =
      κ * (a * (ê - C.env l s .earth (N + 1)) - (a * (ρ - 1) + c) * ∑ n ∈ range (N + 1), (ê - C.env l s .earth n)) := fun s => by
    rw [sum_congr rfl fun n hn => by rw [hw n (Nat.lt_succ_iff.1 (mem_range.1 hn))], ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub' (fun n => above C l ê s n)]
    have h1 : ∑ n ∈ range (N + 1), above C l ê s n = -∑ n ∈ range (N + 1), (ê - C.env l s .earth n) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun n _ => by unfold above; ring
    rw [h1]
    unfold above
    rw [h0 s]
    ring
  simp only [e]
  have h1 : ∑ s ∈ C.states, C.prob s * (κ * (a * (ê - C.env l s .earth (N + 1)) - (a * (ρ - 1) + c) * ∑ n ∈ range (N + 1), (ê - C.env l s .earth n))) =
      κ * (a * ∑ s ∈ C.states, C.prob s * (ê - C.env l s .earth (N + 1)) - (a * (ρ - 1) + c) * shortfall C l ê N) := by
    unfold shortfall
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by simp only [mul_sum, mul_sub]; congr 1; exacts [by ring, sum_congr rfl fun n _ => by ring]
  rw [h1]
  exact mul_neg_of_pos_of_neg hκ (by linarith)

theorem lowered_for_good [Nonempty C.State] {κ δ : ℝ} {n0 k : ℕ} (hκ : 0 < κ) (hδ : 0 < δ) (hN : Ends W (n0 + k)) (hE : ∀ b, W.place b = .earth) (hw : ∀ n ≤ n0 + k, genWeight C n = κ) (hT : TangentsGen C ê t a c ρ)
    (h0 : ∀ s, ∀ n ≤ n0, C.env l s .earth n = ê) (h1 : ∀ s, ∀ n, n0 < n → n ≤ n0 + k + 1 → C.env l s .earth n = ê - δ)
    (hS : ∀ s b, t ≤ C.welfare lS s b) (h : a < (a * (ρ - 1) + c) * k) : C.Superior lS l := by
  refine running_down_equal hκ hN hE hw hT (fun s => h0 s 0 (Nat.zero_le _)) hS ?_
  have hm : 0 < ∑ s ∈ C.states, C.prob s := Representation.mass_pos (C := C)
  have e1 : ∑ s ∈ C.states, C.prob s * (ê - C.env l s .earth (n0 + k + 1)) = δ * ∑ s ∈ C.states, C.prob s := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [h1 s _ (by omega) le_rfl]; ring
  have e2 : shortfall C l ê (n0 + k) = k * δ * ∑ s ∈ C.states, C.prob s := by
    unfold shortfall
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [show n0 + k + 1 = (n0 + 1) + k by ring, sum_range_add, sum_eq_zero fun n hn => by rw [h0 s n (Nat.lt_succ_iff.1 (mem_range.1 hn)), sub_self], zero_add,
      sum_congr rfl fun j hj => by rw [h1 s (n0 + 1 + j) (by omega) (by have := mem_range.1 hj; omega), sub_sub_cancel], sum_const, card_range, nsmul_eq_mul]
    ring
  rw [e1, e2]
  have := mul_lt_mul_of_pos_right h (mul_pos hδ hm)
  linarith

end Earth

end Lex.WorldsThatEnd
