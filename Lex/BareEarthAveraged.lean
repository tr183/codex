import Lex.BareEarth
import Lex.CoreAPG

open Finset Filter

namespace Lex.BareEarthAveraged

open Contract Environment World BareEarth

variable {W : World} {C : Contract W} {l lS : C.Law}

theorem value_floorWhere {v v' : C.State → W.Being → ℝ} {P : W.Being → Prop} [DecidablePred P] {t : ℝ}
    (hout : ∀ s b, ¬ P b → v s b ≤ v' s b) (hfl : ∀ s b, P b → t ≤ v' s b) {T : ℕ}
    (hsh : ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (v s b - t) < 0) :
    (∀ φ, Chooser φ → C.valueP T φ v ≤ C.valueP T φ v') ∧ C.valueP T id v < C.valueP T id v' := by
  have split : ∀ (φ : ℝ → ℝ), Chooser φ → ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P,
      C.prob s * C.chance b * (φ (v' s b) - φ (v s b)) ≤ C.valueP T φ v' - C.valueP T φ v := by
    intro φ hφ
    unfold Contract.valueP
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hb
    · exact le_of_eq (by ring)
    · have h1 := mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.weight_pos s b).le
      linarith
  have bound : ∀ (φ : ℝ → ℝ) (k : ℝ), Chooser φ → 0 ≤ k → (∀ y, φ y ≤ φ t + k * (y - t)) →
      -k * ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (v s b - t) ≤
        C.valueP T φ v' - C.valueP T φ v := by
    intro φ k hφ hk0 hk
    refine le_trans ?_ (split φ hφ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have h1 := hφ.1 (hfl s b (Finset.mem_filter.1 hb).2)
    have h2 := hk (v s b)
    have h3 := mul_le_mul_of_nonneg_left (show -k * (v s b - t) ≤ φ (v' s b) - φ (v s b) by linarith)
      (C.weight_pos s b).le
    linarith
  refine ⟨fun φ hφ => ?_, ?_⟩
  · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
    have := bound φ k hφ hk0 hk
    nlinarith
  · have := bound id 1 chooser_id zero_le_one (fun y => by simp)
    linarith

theorem shortfall_apg (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) (B : Finset W.Being) (t : ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ B, C.prob s * C.chance b * (C.apgProfile cap w s b - t) =
      ∑ s ∈ C.states, ∑ b ∈ B, C.prob s * C.chance b * (w s b - t) := by
  classical
  rw [Finset.sum_comm, Finset.sum_comm (s := C.states) (t := B)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have key : ∑ s ∈ C.states, C.prob s * C.apgProfile cap w s b = ∑ s ∈ C.states, C.prob s * w s b := by
    unfold Contract.apgProfile
    by_cases hb : cap b
    · simp only [hb, ite_true, Contract.conductPart_eq]
      exact Contract.tower (fun x => w x b)
    · simp only [hb, ite_false]
  have e : ∀ f : C.State → ℝ, ∑ s ∈ C.states, C.prob s * C.chance b * (f s - t) =
      C.chance b * (∑ s ∈ C.states, C.prob s * f s) - C.chance b * t * ∑ s ∈ C.states, C.prob s := fun f => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, e, key]

theorem short [Nonempty C.State] {P : W.Being → Prop} [DecidablePred P] {t μ a V δ : ℝ} {κ : ℕ → ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hκ : ∀ n, 0 ≤ κ n)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop) (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n) (hδ : 0 < δ)
    (hlow : ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ C.env l s .earth 0 - δ) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (C.welfare l s b - t) < 0 := by
  classical
  have h1 : ∀ᶠ T in atTop, ∀ s ∈ C.states,
      ∑ n ∈ range (T + 1), κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n < 0 :=
    (Filter.eventually_all_finset _).2 fun s _ => account_falls hμ ha hδ hκ hsum hrise (C.env_nonneg l s .earth) (hlow s)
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

theorem kept_if_others_no_worse [Nonempty C.State] {P : W.Being → Prop} {t μ a V : ℝ} {κ : ℕ → ℝ}
    (h : C.Justified l) (hf : lS ∈ C.feasible) (hμ : 0 < μ) (ha : 0 ≤ a) (hκ : ∀ n, 0 ≤ κ n)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop) (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (hout : ∀ s b, ¬ P b → C.welfare l s b ≤ C.welfare lS s b) (hS : ∀ s b, P b → t ≤ C.welfare lS s b) :
    ProtectsEnvForGood C l := by
  classical
  rintro ⟨δ, hδ, hlow⟩
  have hsh := short hμ ha hκ hsum hrise hstep hδ hlow
  exact h.2 lS hf ⟨hsh.mono fun T hT φ hφ => (value_floorWhere hout hS hT).1 φ hφ, id, chooser_id,
    hsh.mono fun T hT => (value_floorWhere hout hS hT).2⟩

theorem kept_for_good_apg [Nonempty C.State] (cap : W.Being → Prop) {P : W.Being → Prop} {t μ a V : ℝ} {κ : ℕ → ℝ}
    (h : C.JustifiedAPG cap l) (hf : lS ∈ C.feasible) (hμ : 0 < μ) (ha : 0 ≤ a) (hκ : ∀ n, 0 ≤ κ n)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop) (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, above C l P t s n ≤ κ n * slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (hout : ∀ s b, ¬ P b → C.welfare l s b ≤ C.welfare lS s b) (hS : ∀ s b, P b → t ≤ C.welfare lS s b) :
    ProtectsEnvForGood C l := by
  classical
  rintro ⟨δ, hδ, hlow⟩
  have hsh : ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P,
      C.prob s * C.chance b * (C.apgProfile cap (C.welfare l) s b - t) < 0 := by
    filter_upwards [short (P := P) hμ ha hκ hsum hrise hstep hδ hlow] with T hT
    rw [shortfall_apg]
    exact hT
  have hout' : ∀ s b, ¬ P b → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare lS) s b := fun s b hb => by
    unfold Contract.apgProfile
    split_ifs
    · exact Contract.conductPart_le fun x _ => hout x b hb
    · exact hout s b hb
  have hfl' : ∀ s b, P b → t ≤ C.apgProfile cap (C.welfare lS) s b := fun s b hb => by
    unfold Contract.apgProfile
    split_ifs
    · have h2 : C.conductPart (fun _ _ => t) s b ≤ C.conductPart (C.welfare lS) s b :=
        Contract.conductPart_le fun x _ => hS x b hb
      rwa [Contract.conductPart_of_const (fun _ _ _ => rfl)] at h2
    · exact hS s b hb
  exact h.2 lS hf ⟨hsh.mono fun T hT φ hφ => (value_floorWhere hout' hfl' hT).1 φ hφ, id, chooser_id,
    hsh.mono fun T hT => (value_floorWhere hout' hfl' hT).2⟩

theorem kept_where_worth_more [Nonempty C.State] {t a c ρ V : ℝ} (h : C.Justified l) (hf : lS ∈ C.feasible)
    (worth : ∀ s, TangentsGen C (C.env l s .earth 0) t a c ρ) (more : a < a * ρ + c)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, genWeight C n) atTop atTop)
    (hrise : ∀ T, ∑ n ∈ range T, max (genWeight C (n + 1) - genWeight C n) 0 ≤ V)
    (hout : ∀ s b, W.place b ≠ .earth → C.welfare l s b ≤ C.welfare lS s b) (hS : ∀ s b, W.place b = .earth → t ≤ C.welfare lS s b) :
    ProtectsEnvForGood C l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  haveI : Nonempty C.State := ⟨s₀⟩
  exact kept_if_others_no_worse (P := fun b => W.place b = .earth) h hf (by linarith : 0 < a * (ρ - 1) + c) (worth s₀).a_nonneg
    (fun n => Finset.sum_nonneg fun b _ => (C.chance_pos b).le) hsum hrise (fun s n => step_of_gen (worth s) l s n) hout hS

theorem kept_where_worth_more_apg [Nonempty C.State] (cap : W.Being → Prop) {t a c ρ V : ℝ} (h : C.JustifiedAPG cap l) (hf : lS ∈ C.feasible)
    (worth : ∀ s, TangentsGen C (C.env l s .earth 0) t a c ρ) (more : a < a * ρ + c)
    (hsum : Tendsto (fun T => ∑ n ∈ range T, genWeight C n) atTop atTop)
    (hrise : ∀ T, ∑ n ∈ range T, max (genWeight C (n + 1) - genWeight C n) 0 ≤ V)
    (hout : ∀ s b, W.place b ≠ .earth → C.welfare l s b ≤ C.welfare lS s b) (hS : ∀ s b, W.place b = .earth → t ≤ C.welfare lS s b) :
    ProtectsEnvForGood C l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  haveI : Nonempty C.State := ⟨s₀⟩
  exact kept_for_good_apg cap (P := fun b => W.place b = .earth) h hf (by linarith : 0 < a * (ρ - 1) + c) (worth s₀).a_nonneg
    (fun n => Finset.sum_nonneg fun b _ => (C.chance_pos b).le) hsum hrise (fun s n => step_of_gen (worth s) l s n) hout hS

namespace Models

open BareEarth.Models

theorem fall_sum : Tendsto (fun T => ∑ n ∈ range T, genWeight fallC n) atTop atTop := by
  refine tendsto_atTop_mono (fun T => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  calc (T : ℝ) = ∑ _n ∈ range T, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ range T, genWeight fallC n := Finset.sum_le_sum fun n _ => by rw [fall_weight]; split_ifs <;> norm_num

theorem fall_rise (T : ℕ) : ∑ n ∈ range T, max (genWeight fallC (n + 1) - genWeight fallC n) 0 ≤ 0 := by
  refine le_of_eq (Finset.sum_eq_zero fun n _ => ?_)
  rw [fall_weight, fall_weight]
  by_cases h : n = 0
  · subst h; norm_num
  · simp [h]

theorem fall_start (l : Bool) (s : fallC.State) : fallC.env l s .earth 0 = 2 := by
  show (if Place.earth = .earth then fallEnv l 0 else 2) = (2 : ℝ)
  simp [fallEnv]

theorem fall_floor (s : fallC.State) (b : fallWorld.Being) : (2 : ℝ) ≤ fallC.welfare true s b := by
  show (2 : ℝ) ≤ (2 * fallShare true b + fallEnv true (b - 1)) - 0
  norm_num [fallShare, fallEnv]

example (cap : fallWorld.Being → Prop) (hj : fallC.Justified true) (hk : fallC.JustifiedAPG cap true) :
    ProtectsEnvForGood fallC true ∧ ProtectsEnvForGood fallC true := by
  haveI : Nonempty fallC.State := ⟨(0 : Fin 2)⟩
  exact ⟨kept_where_worth_more (lS := true) (t := 2) (a := 2) (c := 1) (ρ := 1) (V := 0) hj (Set.mem_univ _)
      (fun s => by rw [fall_start]; exact fall_matters.tangents) (by norm_num) fall_sum fall_rise (fun _ _ _ => le_rfl) fun s b _ => fall_floor s b,
    kept_where_worth_more_apg cap (lS := true) (t := 2) (a := 2) (c := 1) (ρ := 1) (V := 0) hk (Set.mem_univ _)
      (fun s => by rw [fall_start]; exact fall_matters.tangents) (by norm_num) fall_sum fall_rise (fun _ _ _ => le_rfl) fun s b _ => fall_floor s b⟩

theorem run_down_rejected (cap : fallWorld.Being → Prop) : ¬ fallC.Justified false ∧ ¬ fallC.JustifiedAPG cap false := by
  haveI : Nonempty fallC.State := ⟨(0 : Fin 2)⟩
  have hnot : ¬ ProtectsEnvForGood fallC false := fun hp => hp ⟨1, one_pos, fun s => eventually_atTop.2 ⟨1, fun n hn => by
    rw [fall_start]
    show (if Place.earth = .earth then fallEnv false n else 2) ≤ (2 : ℝ) - 1
    rw [ite_eq_left rfl]
    unfold fallEnv
    rw [ite_eq_left ⟨rfl, hn⟩]
    norm_num⟩⟩
  exact ⟨fun hj => hnot (kept_where_worth_more (lS := true) (t := 2) (a := 2) (c := 1) (ρ := 1) (V := 0) hj (Set.mem_univ _)
      (fun s => by rw [fall_start]; exact fall_matters.tangents) (by norm_num) fall_sum fall_rise (fun s b h => absurd rfl h) fun s b _ => fall_floor s b),
    fun hk => hnot (kept_where_worth_more_apg cap (lS := true) (t := 2) (a := 2) (c := 1) (ρ := 1) (V := 0) hk (Set.mem_univ _)
      (fun s => by rw [fall_start]; exact fall_matters.tangents) (by norm_num) fall_sum fall_rise (fun s b h => absurd rfl h) fun s b _ => fall_floor s b)⟩

end Models

end Lex.BareEarthAveraged
