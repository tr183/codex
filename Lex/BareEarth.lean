import Lex.Environment
import Lex.SharesGain

open Finset Filter

namespace Lex.BareEarth

open Contract Environment World

variable {W : World} {C : Contract W}

open Classical in

noncomputable def above (C : Contract W) (l : C.Law) (P : W.Being → Prop) (t : ℝ) (s : C.State) (n : ℕ) : ℝ :=
  ∑ b ∈ (W.upto n).filter (fun b => P b ∧ W.gen b = n), C.chance b * (C.welfare l s b - t)

open Classical in

noncomputable def groupWeight (C : Contract W) (P : W.Being → Prop) (n : ℕ) : ℝ :=
  ∑ b ∈ (W.upto n).filter (fun b => P b ∧ W.gen b = n), C.chance b

theorem groupWeight_nonneg (P : W.Being → Prop) (n : ℕ) : 0 ≤ groupWeight C P n :=
  Finset.sum_nonneg fun b _ => (C.chance_pos b).le

def slack (e : ℕ → ℝ) (ê μ a : ℝ) (n : ℕ) : ℝ := μ * (e n - ê) + a * (e n - e (n + 1))

theorem run_down_le {κ e : ℕ → ℝ} {E : ℝ} (he : ∀ n, 0 ≤ e n) (hE : ∀ n, e n ≤ E) (T : ℕ) :
    ∑ n ∈ range (T + 1), κ n * (e n - e (n + 1)) ≤
      κ 0 * e 0 + E * ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 - κ T * e (T + 1) := by
  induction T with
  | zero => simp; linarith
  | succ T ih =>
    rw [Finset.sum_range_succ (fun n => κ n * (e n - e (n + 1))) (T + 1),
      Finset.sum_range_succ (fun n => max (κ (n + 1) - κ n) 0) T]
    have h1 : (κ (T + 1) - κ T) * e (T + 1) ≤ max (κ (T + 1) - κ T) 0 * E :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (he _)).trans
        (mul_le_mul_of_nonneg_left (hE _) (le_max_right _ _))
    nlinarith

theorem account_falls {κ e : ℕ → ℝ} {ê μ a δ V : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hδ : 0 < δ) (hκ : ∀ n, 0 ≤ κ n)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop) (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (he : ∀ n, 0 ≤ e n) (hlow : ∀ᶠ n in atTop, e n ≤ ê - δ) :
    ∀ᶠ T in atTop, ∑ n ∈ range (T + 1), κ n * slack e ê μ a n < 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlow
  obtain ⟨E, hE0, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ n, e n ≤ E := by
    refine ⟨∑ n ∈ range N, e n + |ê|, add_nonneg (Finset.sum_nonneg fun n _ => he n) (abs_nonneg _), fun n => ?_⟩
    rcases lt_or_ge n N with h | h
    · have := Finset.single_le_sum (f := e) (fun n _ => he n) (Finset.mem_range.2 h)
      linarith [abs_nonneg ê]
    · have h1 := hN n h
      have h2 : 0 ≤ ∑ n ∈ range N, e n := Finset.sum_nonneg fun n _ => he n
      linarith [le_abs_self ê]
  set S : ℕ → ℝ := fun T => ∑ n ∈ range T, κ n * (e n - ê) with hS
  have hfall : ∀ T, N ≤ T → S T ≤ S N - δ * (∑ n ∈ range T, κ n - ∑ n ∈ range N, κ n) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => simp
    | succ T hT ih =>
      have h1 : κ T * (e T - ê) ≤ κ T * (-δ) := mul_le_mul_of_nonneg_left (by linarith [hN T hT]) (hκ T)
      have h2 : S (T + 1) = S T + κ T * (e T - ê) := by rw [hS]; exact Finset.sum_range_succ _ T
      rw [h2, Finset.sum_range_succ (fun n => κ n)]
      linarith
  have hev : ∀ᶠ T in atTop, (μ * S N + μ * δ * ∑ n ∈ range N, κ n + a * (κ 0 * e 0 + E * V)) / (μ * δ) <
      ∑ n ∈ range (T + 1), κ n := (hsum.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop _
  filter_upwards [hev, eventually_ge_atTop N] with T hT hTN
  rw [div_lt_iff₀ (mul_pos hμ hδ)] at hT
  have h1 := mul_le_mul_of_nonneg_left (hfall (T + 1) (by omega)) hμ.le
  have h2 := run_down_le (κ := κ) he hE T
  have h3 : κ 0 * e 0 + E * ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 - κ T * e (T + 1) ≤ κ 0 * e 0 + E * V := by
    have := mul_le_mul_of_nonneg_left (hrise T) hE0
    have := mul_nonneg (hκ T) (he (T + 1))
    linarith
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) ha
  have e1 : ∑ n ∈ range (T + 1), κ n * slack e ê μ a n =
      μ * S (T + 1) + a * ∑ n ∈ range (T + 1), κ n * (e n - e (n + 1)) := by
    rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by unfold slack; ring
  rw [e1]
  nlinarith

theorem total_above (l : C.Law) (P : W.Being → Prop) (t : ℝ) (s : C.State) (T : ℕ) :
    (open Classical in ∑ b ∈ (W.upto T).filter P, C.chance b * (C.welfare l s b - t)) =
      ∑ n ∈ range (T + 1), above C l P t s n := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (W.upto T).filter P) (t := range (T + 1)) (g := W.gen)
    (fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le (W.mem_upto.1 (Finset.mem_filter.1 hb).1)))]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnT : n ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  unfold above
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [Finset.mem_filter, World.mem_upto]
  constructor
  · rintro ⟨⟨-, hP⟩, h⟩; exact ⟨h.le, hP, h⟩
  · rintro ⟨-, hP, h⟩; exact ⟨⟨by omega, hP⟩, h⟩

theorem sustaining_superior [Nonempty C.State] {l lS : C.Law} {P : W.Being → Prop} {p : Place} {ê : C.State → ℝ}
    {t μ a V : ℝ} {κ : ℕ → ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hκ : ∀ n, 0 ≤ κ n)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop) (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s p) (ê s) μ a n)
    (hout : ∀ s b, ¬ P b → C.welfare lS s b = C.welfare l s b) (hS : ∀ s b, P b → t ≤ C.welfare lS s b)
    (hlow : ∀ s, ∃ δ > 0, ∀ᶠ n in atTop, C.env l s p n ≤ ê s - δ) : C.Superior lS l := by
  classical
  refine superior_of_floorWhere (P := P) hout hS ?_
  have h1 : ∀ᶠ T in atTop, ∀ s ∈ C.states, ∑ n ∈ range (T + 1), κ n * slack (C.env l s p) (ê s) μ a n < 0 :=
    (Filter.eventually_all_finset _).2 fun s _ => by
      obtain ⟨δ, hδ, h⟩ := hlow s
      exact account_falls hμ ha hδ hκ hsum hrise (C.env_nonneg l s p) h
  filter_upwards [h1] with T hT
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Finset.sum_neg (fun s hs => ?_) ⟨s₀, C.mem_states s₀⟩
  have e1 : ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (C.welfare l s b - t) =
      C.prob s * ∑ n ∈ range (T + 1), above C l P t s n := by
    rw [← total_above, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun b _ => by ring
    ext b; simp only [Finset.mem_filter]
  rw [e1]
  exact mul_neg_of_pos_of_neg (C.prob_pos s) ((Finset.sum_le_sum fun n _ => hstep s n).trans_lt (hT s hs))

theorem kept_for_good [Nonempty C.State] {l lS : C.Law} {P : W.Being → Prop} {t μ a V : ℝ} {κ : ℕ → ℝ}
    (h : C.Justified l) (hf : lS ∈ C.feasible) (hμ : 0 < μ) (ha : 0 ≤ a) (hκ : ∀ n, 0 ≤ κ n)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop) (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (hout : ∀ s b, ¬ P b → C.welfare lS s b = C.welfare l s b) (hS : ∀ s b, P b → t ≤ C.welfare lS s b) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hlow⟩
  exact h.2 lS hf (sustaining_superior hμ ha hκ hsum hrise hstep hout hS fun s => ⟨δ, hδ, hlow s⟩)

theorem kept_by_floor {l : C.Law} {p : Place} {s : C.State} {ê t μ a : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (hlow : ∀ n, C.env l s p n < ê → slack (C.env l s p) ê μ a n < 0 → ∃ b, C.welfare l s b < t)
    (hfl : ∀ b, t ≤ C.welfare l s b) (n : ℕ) : ê ≤ C.env l s p n := by
  have hstep : ∀ m, C.env l s p m < ê → 0 ≤ slack (C.env l s p) ê μ a m := fun m hm => by
    by_contra hneg
    obtain ⟨b, hb⟩ := hlow m hm (not_le.1 hneg)
    exact absurd (hfl b) (not_le.2 hb)
  by_contra hlt
  push Not at hlt
  unfold slack at hstep
  rcases ha.eq_or_lt with h0 | ha
  · have := hstep n hlt
    rw [← h0] at this
    nlinarith [mul_neg_of_pos_of_neg hμ (sub_neg.2 hlt)]
  · have claim : ∀ m : ℕ, C.env l s p (n + m) ≤ C.env l s p n ∧
        a * (C.env l s p (n + m) - ê) ≤ a * (C.env l s p n - ê) + m * (μ * (C.env l s p n - ê)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨h1, h2⟩ := ih
        have h3 := hstep (n + m) (h1.trans_lt hlt)
        have h4 : μ * (C.env l s p (n + m) - ê) ≤ μ * (C.env l s p n - ê) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ.le
        have h5 : μ * (C.env l s p n - ê) < 0 := mul_neg_of_pos_of_neg hμ (sub_neg.2 hlt)
        rw [show n + (m + 1) = n + m + 1 by ring]
        constructor
        · refine le_of_mul_le_mul_left ?_ ha
          nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
        · push_cast
          nlinarith
    have h5 : 0 < -(μ * (C.env l s p n - ê)) := by nlinarith [mul_neg_of_pos_of_neg hμ (sub_neg.2 hlt)]
    obtain ⟨m, hm⟩ := exists_nat_gt ((a * ê + a * (C.env l s p n - ê)) / (-(μ * (C.env l s p n - ê))))
    rw [div_lt_iff₀ h5] at hm
    have h6 := (claim m).2
    have h7 := mul_nonneg ha.le (C.env_nonneg l s p (n + m))
    nlinarith

theorem low_of_step {l : C.Law} {P : W.Being → Prop} {p : Place} {s : C.State} {ê t μ a : ℝ} {κ : ℕ → ℝ} {n : ℕ}
    (hκ : 0 < κ n) (hstep : above C l P t s n ≤ κ n * slack (C.env l s p) ê μ a n)
    (hneg : slack (C.env l s p) ê μ a n < 0) : ∃ b, P b ∧ W.gen b = n ∧ C.welfare l s b < t := by
  classical
  by_contra hno
  push Not at hno
  have h1 : 0 ≤ above C l P t s n := Finset.sum_nonneg fun b hb => by
    obtain ⟨-, hP, hn⟩ := Finset.mem_filter.1 hb
    exact mul_nonneg (C.chance_pos b).le (by linarith [hno b hP hn])
  linarith [mul_neg_of_pos_of_neg hκ hneg]

theorem protects_of_floor {l : C.Law} {P : W.Being → Prop} {t μ a : ℝ} {κ : ℕ → ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (hκ : ∀ n, 0 < κ n)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (hfl : ∀ s b, t ≤ C.welfare l s b) : C.ProtectsEnv l := fun s n =>
  kept_by_floor hμ ha (fun m _ hneg => (low_of_step (hκ m) (hstep s m) hneg).imp fun _ h => h.2.2) (hfl s) n

theorem no_floor_above_account {l : C.Law} {P : W.Being → Prop} {p : Place} {s : C.State} {ê t μ a ε : ℝ} (hμ : 0 ≤ μ)
    (ha : 0 < a) (hε : 0 < ε) (hw : ∀ n, 0 < groupWeight C P n)
    (hstep : ∀ n, above C l P t s n ≤ groupWeight C P n * slack (C.env l s p) ê μ a n)
    (hfl : ∀ b, P b → t + ε ≤ C.welfare l s b) (h0 : C.env l s p 0 ≤ ê) : False := by
  classical
  have h1 : ∀ n, ε ≤ slack (C.env l s p) ê μ a n := fun n => by
    refine le_of_mul_le_mul_left (le_trans ?_ (hstep n)) (hw n)
    unfold above groupWeight
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    linarith [hfl b (Finset.mem_filter.1 hb).2.1]
  have h2 : ∀ n : ℕ, a * (C.env l s p n - ê) ≤ -(n * ε) := fun n => by
    induction n with
    | zero => simpa using mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.2 h0)
    | succ n ih =>
      have h3 := h1 n
      unfold slack at h3
      have h4 : C.env l s p n - ê ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_pos ha hc, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le]
      push_cast
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ h4]
  obtain ⟨n, hn⟩ := exists_nat_gt (a * ê / ε)
  rw [div_lt_iff₀ hε] at hn
  nlinarith [h2 n, mul_nonneg ha.le (C.env_nonneg l s p n)]

theorem maximin_of_account {lS : C.Law} {P : W.Being → Prop} {p : Place} {s : C.State} {t μ a : ℝ} (hμ : 0 ≤ μ)
    (ha : 0 < a) (hw : ∀ n, 0 < groupWeight C P n) (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b)
    (hstep : ∀ l ∈ C.feasible, ∀ n,
      above C l P t s n ≤ groupWeight C P n * slack (C.env l s p) (C.env l s p 0) μ a n) :
    Environment.MaximinOptimal C lS := by
  refine ⟨hSf, fun l hl v hv s' b' => ?_⟩
  by_contra hlt
  push Not at hlt
  exact no_floor_above_account (ε := v - t) hμ ha (by linarith [hS s' b']) hw (hstep l hl)
    (fun b _ => by linarith [hv s b]) le_rfl

theorem floor_rule_of_account {l : C.Law} {P : W.Being → Prop} {t μ a : ℝ} {κ : ℕ → ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (hκ : ∀ n, 0 < κ n)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  ⟨Contract.justified_of_floor h, protects_of_floor hμ ha hκ hstep h.2.1⟩

theorem groupWeight_earth (n : ℕ) : groupWeight C (fun b => W.place b = .earth) n = genWeight C n := by
  classical
  unfold groupWeight genWeight World.atGen
  exact Finset.sum_congr (by ext b; simp only [Finset.mem_filter]) fun _ _ => rfl

theorem step_of_gen {ê t a c ρ : ℝ} (hT : TangentsGen C ê t a c ρ) (l : C.Law) (s : C.State) (n : ℕ) :
    above C l (fun b => W.place b = .earth) t s n ≤
      genWeight C n * slack (C.env l s .earth) ê (a * (ρ - 1) + c) a n := by
  classical
  have hset : (W.upto n).filter (fun b => W.place b = .earth ∧ W.gen b = n) = atGen W .earth n := rfl
  have h1 : above C l (fun b => W.place b = .earth) t s n ≤
      ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (C.share l s b) (C.env l s .earth n) - t) := by
    unfold above
    refine (Finset.sum_congr (by rw [← hset]; ext b; simp only [Finset.mem_filter]) fun _ _ => rfl).trans_le
      (Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le)
    have hb' := (Finset.mem_filter.1 hb).2
    have hw := C.welfare_eq l s b
    rw [hb'.1, hb'.2] at hw
    linarith [C.suffering_nonneg l s b]
  have h2 := hT.gen_le n (C.share l s) (C.env l s .earth n) (C.share_nonneg l s) (C.env_nonneg l s .earth n)
  have hbud : ∑ b ∈ atGen W .earth n, C.share l s b ≤ C.use l s .earth n := taken_le_use l s .earth n
  have hreg := C.env_step l s .earth n
  have hr := hT.regen_le _ (C.env_nonneg l s .earth n)
  have hw0 : 0 ≤ genWeight C n := Finset.sum_nonneg fun b _ => (C.chance_pos b).le
  have h5 : a * (∑ b ∈ atGen W .earth n, C.share l s b - (C.regen .earth ê - ê)) ≤
      a * ((ρ - 1) * (C.env l s .earth n - ê) + (C.env l s .earth n - C.env l s .earth (n + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT.a_nonneg
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hw0))
  unfold slack
  linarith

theorem step_of_one {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (l : C.Law) (s : C.State) (n : ℕ) :
    above C l (fun b => W.place b = .earth) t s n ≤
      genWeight C n * slack (C.env l s .earth) ê (a * (ρ - 1) + c) a n :=
  step_of_gen hM.toGen.tangents l s n

theorem step_at_place {p : Place} {ê t a c ρ : ℝ} (hT : TangentsAt C p ê t a c ρ) {P : W.Being → Prop}
    (hp : ∀ b, P b → W.place b = p) (hone : ∀ b b', P b → P b' → W.gen b = W.gen b' → b = b') (l : C.Law)
    (s : C.State) (n : ℕ) :
    above C l P t s n ≤ groupWeight C P n * slack (C.env l s p) ê (a * (ρ - 1) + c) a n := by
  classical
  unfold above groupWeight
  rcases ((W.upto n).filter (fun b => P b ∧ W.gen b = n)).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · rw [show (W.upto n).filter (fun b => P b ∧ W.gen b = n) = ∅ from h0] at *
    simp
  · obtain ⟨hbn, hPb, hgb⟩ := Finset.mem_filter.1 hb
    have hs : (W.upto n).filter (fun b => P b ∧ W.gen b = n) = {b} := by
      ext b'
      rw [Finset.mem_singleton]
      constructor
      · intro hb'
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hb'
        exact hone b' b h1 hPb (h2.trans hgb.symm)
      · rintro rfl; exact hb
    have hs' : ∀ (d : DecidablePred fun b => P b ∧ W.gen b = n),
        @Finset.filter _ (fun b => P b ∧ W.gen b = n) d (W.upto n) = {b} := fun d => by
      rw [← hs]; ext b; simp only [Finset.mem_filter]
    rw [hs' _, Finset.sum_singleton, Finset.sum_singleton]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    have hw := C.welfare_eq l s b
    rw [hp b hPb, hgb] at hw
    have h1 := hT.good_le b (hp b hPb) _ _ (C.share_nonneg l s b) (C.env_nonneg l s p n)
    have h2 := C.budget l s p n {b} fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ⟨hp b hPb, hgb⟩
    rw [Finset.sum_singleton] at h2
    have h3 := C.env_step l s p n
    have h4 := hT.regen_le _ (C.env_nonneg l s p n)
    have h5 : a * (C.share l s b - (C.regen p ê - ê)) ≤
        a * ((ρ - 1) * (C.env l s p n - ê) + (C.env l s p n - C.env l s p (n + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hT.a_nonneg
    unfold slack
    linarith [C.suffering_nonneg l s b]

theorem low_of_dependent {l : C.Law} {p : Place} {h : ℝ → ℝ} {P : W.Being → Prop} (hD : Dependent C l p h P) {ê t : ℝ}
    (hh : ∀ e, e < ê → h e < t) (s : C.State) (n : ℕ) (hn : C.env l s p n < ê) : ∃ b, C.welfare l s b < t := by
  obtain ⟨b, -, hp, hg, hb⟩ := hD n
  refine ⟨b, ?_⟩
  have hw := C.welfare_eq l s b
  rw [hp, hg] at hw
  linarith [C.suffering_nonneg l s b, hb s, hh _ hn]

theorem habitat_kept {t ê : ℝ} {l : C.Law} (hF : Floor C t l) {p : Place} {h : ℝ → ℝ} {P : W.Being → Prop}
    (hD : Dependent C l p h P) (hh : ∀ e, e < ê → h e < t) (s : C.State) (n : ℕ) : ê ≤ C.env l s p n :=
  kept_by_floor (μ := 1) (a := 0) one_pos le_rfl (fun m hm _ => low_of_dependent hD hh s m hm) (hF s) n

theorem weights_of_equal (hE : OneEarthGen C) : Tendsto (fun T => ∑ n ∈ range T, genWeight C n) atTop atTop ∧
    ∀ T, ∑ n ∈ range T, max (genWeight C (n + 1) - genWeight C n) 0 ≤ 0 := by
  constructor
  · have e : (fun T : ℕ => ∑ n ∈ range T, genWeight C n) = fun T : ℕ => (T : ℝ) * genWeight C 0 := by
      funext T
      rw [Finset.sum_congr rfl fun n _ => genWeight_eq hE n]
      simp
    rw [e]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (genWeight_pos hE 0)
  · intro T
    refine le_of_eq (Finset.sum_eq_zero fun n _ => ?_)
    rw [genWeight_eq hE (n + 1), genWeight_eq hE n, sub_self, max_self]

theorem waste_not_justified {l l' : C.Law} (hf : l' ∈ C.feasible) (hsh : ∀ s b, C.share l' s b = C.share l s b)
    (hsu : ∀ s b, C.suffering l' s b = C.suffering l s b) (h0 : ∀ s p, C.env l s p 0 ≤ C.env l' s p 0)
    (hu : ∀ s p n, C.use l' s p n ≤ C.use l s p n)
    (hgain : ∃ s b, C.good b (C.share l s b) (C.env l s (W.place b) (W.gen b)) <
      C.good b (C.share l s b) (C.env l' s (W.place b) (W.gen b))) : ¬ C.Justified l := by
  have henv : ∀ s q m, C.env l s q m ≤ C.env l' s q m := fun s q => env_le_of_use_le (h0 s q) fun m => hu s q m
  obtain ⟨s, b, hb⟩ := hgain
  refine fun h => h.2 l' hf (superior_of_paretoBetter ⟨fun s b => ?_, s, b, ?_⟩)
  · rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b]
    exact sub_le_sub_right (C.good_mono_env b _ (henv s _ _)) _
  · rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b]
    exact sub_lt_sub_right hb _

theorem not_transfers_of_ceiling {G : Finset W.Being} {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G) (hac : a ≠ c)
    (hne : C.feasible.Nonempty) {s : C.State} {M : ℝ} (hM : ∀ l ∈ C.feasible, C.welfare l s a ≤ M) :
    ¬ Contract.Transfers C G := by
  intro hT
  obtain ⟨l, hl⟩ := hne
  obtain ⟨l', hf, hw⟩ := hT.exists_welfare_eq ha hc hac hl s (M + 1)
  linarith [hM l' hf]

namespace Models

open Lex.Environment

abbrev fallWorld : World where
  Being := ℕ
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := b - 1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_singleton 0⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (by decide)
  earth_now _ _ := rfl
  finite_upto T := (Set.finite_le_nat (T + 1)).subset fun b (hb : b - 1 ≤ T) => (by omega : b ≤ T + 1)
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

noncomputable def fallShare (l : Bool) (b : ℕ) : ℝ := if l = false ∧ b ≤ 1 then 1 / 2 else 0

def fallEnv (l : Bool) (n : ℕ) : ℝ := if l = false ∧ 1 ≤ n then 1 else 2

def fallUse (l : Bool) (p : Place) (n : ℕ) : ℝ := if p = .earth ∧ l = false ∧ n = 0 then 1 else 0

noncomputable abbrev fallC : Contract fallWorld :=
  Assemble.assemble Bool Set.univ
    { State := Fin 2, states := Finset.univ, bad := fun s b => b % 2 = s.val
      some_bad := fun s => ⟨s.val, Nat.mod_eq_of_lt s.isLt⟩
      some_good := fun s => ⟨s.val + 1, trivial, by
        show ¬ (s.val + 1) % 2 = s.val
        have h := s.isLt
        generalize s.val = k at h ⊢
        omega⟩
      bad_possible := fun b _ => ⟨⟨⟨b % 2, Nat.mod_lt _ (by norm_num)⟩, rfl⟩,
        ⟨⟨(b + 1) % 2, Nat.mod_lt _ (by norm_num)⟩, (fun k : ℕ => show ¬ k % 2 = (k + 1) % 2 by omega) b⟩⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; simp at h }
    { welfare := fun l _ b => (2 * fallShare l b + fallEnv l (b - 1)) - 0, suffering := fun _ _ _ => 0
      share := fun l _ b => fallShare l b, good := fun _ x e => 2 * x + e
      env := fun l _ p n => if p = .earth then fallEnv l n else 2
      use := fun l _ p n => fallUse l p n, regen := fun _ => id
      welfare_eq := fun _ _ _ => by simp
      good_mono_share := fun _ e x y h => by simp only; linarith
      good_mono_env := fun _ x e e' h => by simp only; linarith
      use_nonneg := fun l _ p n => by unfold fallUse; split_ifs <;> norm_num
      env_nonneg := fun l _ p n => by unfold fallEnv; split_ifs <;> norm_num
      env_step := fun l _ p n => by
        unfold fallEnv fallUse
        by_cases hp : p = .earth <;> cases l <;> cases n <;> simp [hp] <;> norm_num
      regen_mono := fun _ => monotone_id
      share_nonneg := fun l _ b => by unfold fallShare; split_ifs <;> norm_num
      budget := fun l _ p n g hg => by
        by_cases h : p = .earth ∧ l = false ∧ n = 0
        · obtain ⟨rfl, rfl, rfl⟩ := h
          have hsub : g ⊆ ({0, 1} : Finset ℕ) := fun b hb => by
            exact (fun (k : ℕ) (h1 : k - 1 = 0) => show k ∈ ({0, 1} : Finset ℕ) by
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega) b (hg b hb).2
          calc ∑ b ∈ g, fallShare false b ≤ ∑ b ∈ ({0, 1} : Finset ℕ), fallShare false b :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by unfold fallShare; split_ifs <;> norm_num
            _ = 1 := by rw [Finset.sum_pair (by norm_num)]; norm_num [fallShare]
            _ ≤ fallUse false .earth 0 := by simp [fallUse]
        · refine (Finset.sum_eq_zero fun b hb => ?_).le.trans (by unfold fallUse; split_ifs <;> norm_num)
          obtain ⟨h1, h2⟩ := hg b hb
          unfold fallShare
          rw [ite_eq_right]
          rintro ⟨rfl, hb1⟩
          exact h ⟨h1.symm, rfl, (fun (k m : ℕ) (h2 : k - 1 = m) (h3 : k ≤ 1) => show m = 0 by omega) b n h2 hb1⟩ }

theorem fall_gen (n : ℕ) : atGen fallWorld .earth n = (if n = 0 then {0, 1} else {n + 1} : Finset ℕ) := by
  unfold World.atGen
  ext b
  rw [Finset.mem_filter, World.mem_upto]
  refine (fun k : ℕ => show (k - 1 ≤ n ∧ Place.earth = .earth ∧ k - 1 = n) ↔
    k ∈ (if n = 0 then {0, 1} else {n + 1} : Finset ℕ) from ?_) b
  split_ifs with h
  · subst h; simp only [Finset.mem_insert, Finset.mem_singleton, true_and]; omega
  · simp only [Finset.mem_singleton, true_and]; omega

theorem fall_weight (n : ℕ) : genWeight fallC n = if n = 0 then 2 else 1 := by
  have h : genWeight fallC n = ∑ b ∈ (if n = 0 then ({0, 1} : Finset ℕ) else {n + 1}), fallC.chance b := by
    rw [← fall_gen n]; rfl
  rw [h]
  split_ifs with h0
  · rw [Finset.sum_pair (by norm_num)]; show (1 : ℝ) + 1 = 2; norm_num
  · rw [Finset.sum_singleton]

theorem fall_matters : MattersEnoughGen fallC 2 2 2 1 1 := by
  refine ⟨⟨by norm_num, fun n x e hx he => ?_, fun e _ => ?_⟩, by norm_num⟩
  · rw [fall_weight, fall_gen n]
    show ∑ b ∈ _, (1 : ℝ) * ((2 * x b + e) - 2) ≤ _ * (2 * (∑ b ∈ _, x b - (2 - 2)) + 1 * (e - 2))
    split_ifs with h0
    · rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
      nlinarith [hx 0, hx 1]
    · rw [Finset.sum_singleton, Finset.sum_singleton]
      linarith
  · show e ≤ 2 + 1 * (e - 2)
    linarith

theorem falling_population :
    ¬ OneEarthGen fallC ∧ fallC.Superior true false ∧ ¬ fallC.Justified false := by
  have hs : fallC.Superior true false := by
    refine sustaining_superior (P := fun b => fallWorld.place b = .earth) (p := .earth) (ê := fun _ => 2) (t := 2)
      (μ := 2 * (1 - 1) + 1) (a := 2) (V := 0) (κ := genWeight fallC) (by norm_num) (by norm_num)
      (fun n => by rw [fall_weight]; split_ifs <;> norm_num) ?_ (fun T => ?_)
      (fun s n => step_of_gen fall_matters.tangents false s n) (fun s b h => absurd rfl h) (fun s b _ => ?_)
      (fun s => ⟨1, one_pos, eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩)
    · refine tendsto_atTop_mono (fun T => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      calc (T : ℝ) = ∑ _n ∈ range T, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ range T, genWeight fallC n :=
          Finset.sum_le_sum fun n _ => by rw [fall_weight]; split_ifs <;> norm_num
    · refine le_of_eq (Finset.sum_eq_zero fun n _ => ?_)
      rw [fall_weight, fall_weight]
      by_cases h : n = 0
      · subst h; norm_num
      · simp [h]
    · show (2 : ℝ) ≤ (2 * fallShare true b + fallEnv true (b - 1)) - 0
      norm_num [fallShare, fallEnv]
    · show (if Place.earth = .earth then fallEnv false n else 2) ≤ (2 : ℝ) - 1
      rw [ite_eq_left rfl]
      unfold fallEnv
      rw [ite_eq_left ⟨rfl, hn⟩]
      norm_num
  refine ⟨fun hE => ?_, hs, fun h => h.2 true (Set.mem_univ _) hs⟩
  have h1 := hE.weight_eq 1
  have h2 : genWeight fallC 1 = genWeight fallC 0 := h1
  rw [fall_weight, fall_weight] at h2
  norm_num at h2

example : fallC.ProtectsEnv true :=
  protects_of_floor (P := fun b => fallWorld.place b = .earth) (t := 2) (μ := 2 * (1 - 1) + 1) (a := 2)
    (κ := genWeight fallC) (by norm_num) (by norm_num) (fun n => by rw [fall_weight]; split_ifs <;> norm_num)
    (fun s n => step_of_gen fall_matters.tangents true s n) fun s b => by
      show (2 : ℝ) ≤ (2 * fallShare true b + fallEnv true (b - 1)) - 0
      norm_num [fallShare, fallEnv]

example : Environment.MaximinOptimal fallC true :=
  maximin_of_account (P := fun b => fallWorld.place b = .earth) (p := .earth) (s := (0 : Fin 2)) (t := 2)
    (μ := 2 * (1 - 1) + 1) (a := 2) (by norm_num) (by norm_num)
    (fun n => by rw [groupWeight_earth, fall_weight]; split_ifs <;> norm_num) (Set.mem_univ _)
    (fun s b => by
      show (2 : ℝ) ≤ (2 * fallShare true b + fallEnv true (b - 1)) - 0
      norm_num [fallShare, fallEnv])
    fun l _ n => by
      have h := step_of_gen fall_matters.tangents l (0 : Fin 2) n
      have h0 : fallC.env l (0 : Fin 2) .earth 0 = 2 := by
        show (if Place.earth = .earth then fallEnv l 0 else 2) = (2 : ℝ)
        simp [fallEnv]
      rw [h0, groupWeight_earth]
      exact h

example (h : fallC.Justified true) : ProtectsEnvForGood fallC true :=
  kept_for_good (P := fun b => fallWorld.place b = .earth) (t := 2) (μ := 2 * (1 - 1) + 1) (a := 2) (V := 0)
    (κ := genWeight fallC) h (Set.mem_univ true) (by norm_num) (by norm_num)
    (fun n => by rw [fall_weight]; split_ifs <;> norm_num)
    (tendsto_atTop_mono (fun T => by
      calc (T : ℝ) = ∑ _n ∈ range T, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ range T, genWeight fallC n :=
          Finset.sum_le_sum fun n _ => by rw [fall_weight]; split_ifs <;> norm_num) (tendsto_natCast_atTop_atTop (R := ℝ)))
    (fun T => le_of_eq (Finset.sum_eq_zero fun n _ => by
      rw [fall_weight, fall_weight]
      by_cases h : n = 0
      · subst h; norm_num
      · simp [h]))
    (fun s n => step_of_gen fall_matters.tangents true s n) (fun s b h => absurd rfl h)
    fun s b _ => by
      show (2 : ℝ) ≤ (2 * fallShare true b + fallEnv true (b - 1)) - 0
      norm_num [fallShare, fallEnv]

example : ¬ (econ (wasteE 1 zero_le_one Set.univ)).Justified false :=
  waste_not_justified (l' := true) (Set.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s p => by show envE _ false p 0 ≤ envE _ true p 0; simp [envE, envPath])
    (fun s p n => by
      show (if p = .earth then useEx true n else 0) ≤ (if p = .earth then useEx false n else 0)
      split_ifs
      · exact (show useEx true n = 0 by simp [useEx]).trans_le (useEx_nonneg false n)
      · exact le_rfl)
    ⟨(0 : Fin 2), (1 : ℕ), by
      show (0 : ℝ) + 1 * envE (wasteE 1 zero_le_one Set.univ) false .earth 1 <
        0 + 1 * envE (wasteE 1 zero_le_one Set.univ) true .earth 1
      simp only [envE, ite_true]
      rw [show envPath (fun e => e) 1 (useEx false) 1 = 0 from envEx_false 0,
        show envPath (fun e => e) 1 (useEx true) 1 = 1 from envEx_true 1]
      norm_num⟩

theorem habitat_needs_dependence : Floor fallC 1 false ∧ fallC.env false 0 .earth 1 < 2 ∧
    ∀ (h : ℝ → ℝ) (P : ℕ → Prop), Dependent fallC false .earth h P → ¬ ∀ e, e < 2 → h e < 1 := by
  have hF : Floor fallC 1 false := fun s b => by
    show (1 : ℝ) ≤ (2 * fallShare false b + fallEnv false (b - 1)) - 0
    have h1 : 0 ≤ fallShare false b := by unfold fallShare; split_ifs <;> norm_num
    have h2 : 1 ≤ fallEnv false (b - 1) := by unfold fallEnv; split_ifs <;> norm_num
    linarith
  have hE : fallC.env false 0 .earth 1 < 2 := by
    show (if Place.earth = .earth then fallEnv false 1 else 2) < (2 : ℝ)
    norm_num [fallEnv]
  exact ⟨hF, hE, fun h P hD hh => absurd (habitat_kept hF hD hh 0 1) (not_le.2 hE)⟩

example : ¬ Contract.Transfers fallC ({0, 1} : Finset ℕ) :=
  not_transfers_of_ceiling (a := (0 : ℕ)) (c := (1 : ℕ)) (by simp) (by simp) (by norm_num) ⟨true, Set.mem_univ _⟩
    (s := (0 : Fin 2)) (M := 3) fun l _ => by
      show (2 * fallShare l 0 + fallEnv l (0 - 1)) - 0 ≤ (3 : ℝ)
      cases l <;> norm_num [fallShare, fallEnv]

end Models

end Lex.BareEarth
