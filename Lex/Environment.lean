import Lex.Assemble
import Lex.Axioms

open Finset Filter

namespace Lex.Environment

variable {W : World} {C : Contract W}

open Contract (prefers_of_floor value_id_lt_of_floor superior_of_floor not_superior_of_floor justified_of_floor
  taken taken_le_use ProtectsEnvForGood)
open World (atGen)

def Frugal (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∃ l' ∈ C.feasible,
    (∀ s b, C.share l' s b = C.share l s b) ∧ (∀ s b, C.suffering l' s b = C.suffering l s b) ∧
    (∀ s p, C.env l' s p 0 = C.env l s p 0) ∧
    ∀ s p n, C.use l' s p n ≤ C.use l s p n ∧
      (taken C l s p n < C.use l s p n → C.use l' s p n < C.use l s p n)

def LaterGain (C : Contract W) (p : Place) : Prop :=
  ∀ n, ∃ b, W.place b = p ∧ W.gen b = n + 1 ∧ ∀ x, StrictMono (C.good b x)

theorem env_le_of_use_le {l l' : C.Law} {s : C.State} {p : Place}
    (h0 : C.env l s p 0 ≤ C.env l' s p 0) (hu : ∀ n, C.use l' s p n ≤ C.use l s p n) :
    ∀ n, C.env l s p n ≤ C.env l' s p n
  | 0 => h0
  | n + 1 => by
    rw [C.env_step, C.env_step]
    exact sub_le_sub (C.regen_mono p (env_le_of_use_le h0 hu n)) (hu n)

theorem no_waste {l : C.Law} (h : C.Justified l) (hF : Frugal C) {p : Place} (hG : LaterGain C p)
    (s : C.State) (n : ℕ) : C.use l s p n = taken C l s p n := by
  by_contra hne
  have hlt : taken C l s p n < C.use l s p n := lt_of_le_of_ne (taken_le_use l s p n) (Ne.symm hne)
  obtain ⟨l', hl', hsh, hsu, h0, hu⟩ := hF l h.1
  have henv : ∀ s q m, C.env l s q m ≤ C.env l' s q m := fun s q =>
    env_le_of_use_le (h0 s q).ge fun m => (hu s q m).1
  have hwel : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b]
    exact sub_le_sub_right (C.good_mono_env b _ (henv s _ _)) _
  obtain ⟨b, hbp, hbg, hbs⟩ := hG n
  have hstrict : C.env l s p (n + 1) < C.env l' s p (n + 1) := by
    rw [C.env_step, C.env_step]
    have h1 := C.regen_mono p (henv s p n)
    have h2 := (hu s p n).2 hlt
    linarith
  refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨hwel, s, b, ?_⟩)
  rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b, hbp, hbg]
  exact sub_lt_sub_right (hbs _ hstrict) _

structure OneEarth (C : Contract W) : Prop where
  gen_bijective : Function.Bijective W.gen
  on_earth : ∀ b, W.place b = .earth
  chance_eq : ∀ b b', C.chance b = C.chance b'
  nonempty : Nonempty C.State

structure Tangents (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  good_le : ∀ b x e, 0 ≤ x → 0 ≤ e → C.good b x e ≤ t + a * (x - (C.regen .earth ê - ê)) + c * (e - ê)
  regen_le : ∀ e, 0 ≤ e → C.regen .earth e ≤ C.regen .earth ê + ρ * (e - ê)

structure MattersEnough (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  tangents : Tangents C ê t a c ρ
  margin : 0 < a * (ρ - 1) + c

noncomputable def rep (hE : OneEarth C) (n : ℕ) : W.Being :=
  (Equiv.ofBijective W.gen hE.gen_bijective).symm n

theorem gen_rep (hE : OneEarth C) (n : ℕ) : W.gen (rep hE n) = n :=
  Equiv.ofBijective_apply_symm_apply _ _ n

noncomputable def shortfall (C : Contract W) (l : C.Law) (ê : ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)

def RunsDown (C : Contract W) (l : C.Law) (ê : ℝ) : Prop :=
  Tendsto (shortfall C l ê) atTop atTop

structure OneEarthGen (C : Contract W) : Prop where
  on_earth : ∀ b, W.place b = .earth
  gen_surjective : Function.Surjective W.gen
  weight_eq : ∀ n, ∑ b ∈ atGen W .earth n, C.chance b = ∑ b ∈ atGen W .earth 0, C.chance b
  nonempty : Nonempty C.State

noncomputable def genWeight (C : Contract W) (n : ℕ) : ℝ := ∑ b ∈ atGen W .earth n, C.chance b

theorem genWeight_eq (hE : OneEarthGen C) (n : ℕ) : genWeight C n = genWeight C 0 := hE.weight_eq n

theorem mem_atGen_gen (hE : OneEarthGen C) {n : ℕ} {b : W.Being} : b ∈ atGen W .earth n ↔ W.gen b = n := by
  unfold World.atGen
  rw [Finset.mem_filter, World.mem_upto]
  exact ⟨fun h => h.2.2, fun h => ⟨h.le, hE.on_earth b, h⟩⟩

theorem genWeight_pos (hE : OneEarthGen C) (n : ℕ) : 0 < genWeight C n := by
  obtain ⟨b, hb⟩ := hE.gen_surjective n
  unfold genWeight
  exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b, (mem_atGen_gen hE).2 hb⟩

theorem chance_le_genWeight {n : ℕ} {b : W.Being} (hb : b ∈ atGen W .earth n) : C.chance b ≤ genWeight C n := by
  unfold genWeight
  exact Finset.single_le_sum (f := C.chance) (fun b _ => (C.chance_pos b).le) hb

theorem atGen_rep (hE : OneEarth C) (n : ℕ) : atGen W .earth n = {rep hE n} := by
  ext b
  unfold World.atGen
  rw [Finset.mem_filter, World.mem_upto, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, h⟩
    exact hE.gen_bijective.1 (by rw [h, gen_rep])
  · rintro rfl
    exact ⟨(gen_rep hE n).le, hE.on_earth _, gen_rep hE n⟩

theorem OneEarth.toGen (hE : OneEarth C) : OneEarthGen C where
  on_earth := hE.on_earth
  gen_surjective := hE.gen_bijective.2
  weight_eq n := by
    rw [atGen_rep hE n, atGen_rep hE 0, Finset.sum_singleton, Finset.sum_singleton]
    exact hE.chance_eq _ _
  nonempty := hE.nonempty

structure TangentsGen (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  gen_le : ∀ (n : ℕ) (x : W.Being → ℝ) (e : ℝ), (∀ b, 0 ≤ x b) → 0 ≤ e →
    ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (x b) e - t) ≤
      genWeight C n * (a * (∑ b ∈ atGen W .earth n, x b - (C.regen .earth ê - ê)) + c * (e - ê))
  regen_le : ∀ e, 0 ≤ e → C.regen .earth e ≤ C.regen .earth ê + ρ * (e - ê)

structure MattersEnoughGen (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  tangents : TangentsGen C ê t a c ρ
  margin : 0 < a * (ρ - 1) + c

theorem Tangents.toGen {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) :
    TangentsGen C ê t a c ρ where
  a_nonneg := hT.a_nonneg
  regen_le := hT.regen_le
  gen_le n x e hx he := by
    have h1 : ∀ b ∈ atGen W .earth n, C.chance b * (C.good b (x b) e - t) ≤
        genWeight C n * (a * x b) + C.chance b * (c * (e - ê) - a * (C.regen .earth ê - ê)) := by
      intro b hb
      have hg := hT.good_le b (x b) e (hx b) he
      have h2 := mul_le_mul_of_nonneg_left hg (C.chance_pos b).le
      have h3 := mul_le_mul_of_nonneg_right (chance_le_genWeight (C := C) hb) (mul_nonneg hT.a_nonneg (hx b))
      linarith
    calc ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (x b) e - t)
        ≤ ∑ b ∈ atGen W .earth n, (genWeight C n * (a * x b) +
            C.chance b * (c * (e - ê) - a * (C.regen .earth ê - ê))) := Finset.sum_le_sum h1
      _ = genWeight C n * (a * (∑ b ∈ atGen W .earth n, x b - (C.regen .earth ê - ê)) + c * (e - ê)) := by
          have e1 : ∑ b ∈ atGen W .earth n, a * x b = a * ∑ b ∈ atGen W .earth n, x b := by
            rw [Finset.mul_sum]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1]
          unfold genWeight
          ring

theorem MattersEnough.toGen {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) : MattersEnoughGen C ê t a c ρ :=
  ⟨hM.tangents.toGen, hM.margin⟩

theorem sum_upto_gen (hE : OneEarthGen C) (T : ℕ) (f : W.Being → ℝ) :
    ∑ b ∈ W.upto T, f b = ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, f b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := W.upto T) (t := range (T + 1)) (g := W.gen)
    (fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le (W.mem_upto.1 hb))) f]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr ?_ fun _ _ => rfl
  have hnT := Finset.mem_range.1 hn
  ext b
  rw [Finset.mem_filter, World.mem_upto, mem_atGen_gen hE]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem veil_sum_gen (hE : OneEarthGen C) (l : C.Law) (t : ℝ) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) =
      ∑ s ∈ C.states, C.prob s *
        ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_upto_gen hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem step_bound_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : TangentsGen C ê t a c ρ) (l : C.Law)
    (s : C.State) (n : ℕ) :
    ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C n * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) := by
  have h1 : ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (C.share l s b) (C.env l s .earth n) - t) := by
    refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    have hw := C.welfare_eq l s b
    rw [hE.on_earth b, (mem_atGen_gen hE).1 hb] at hw
    linarith [C.suffering_nonneg l s b]
  have h2 := hT.gen_le n (C.share l s) (C.env l s .earth n) (C.share_nonneg l s) (C.env_nonneg l s .earth n)
  have hbud : ∑ b ∈ atGen W .earth n, C.share l s b ≤ C.use l s .earth n := taken_le_use l s .earth n
  have hstep := C.env_step l s .earth n
  have hr := hT.regen_le _ (C.env_nonneg l s .earth n)
  have h5 : a * (∑ b ∈ atGen W .earth n, C.share l s b - (C.regen .earth ê - ê)) ≤
      a * ((ρ - 1) * (C.env l s .earth n - ê) +
        ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT.a_nonneg
  have h6 : genWeight C n * (a * (∑ b ∈ atGen W .earth n, C.share l s b - (C.regen .earth ê - ê)) +
        c * (C.env l s .earth n - ê)) ≤
      genWeight C n * (a * ((ρ - 1) * (C.env l s .earth n - ê) +
        ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) + c * (C.env l s .earth n - ê)) :=
    mul_le_mul_of_nonneg_left (by linarith) (genWeight_pos hE n).le
  exact h1.trans (h2.trans (h6.trans_eq (by ring)))

theorem sum_bound_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : TangentsGen C ê t a c ρ) (l : C.Law)
    (s : C.State) (T : ℕ) :
    ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)) := by
  have h : ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ n ∈ range (T + 1), genWeight C 0 * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) :=
    Finset.sum_le_sum fun n _ => by
      have := step_bound_genM hE hT l s n
      rwa [genWeight_eq hE n] at this
  rw [← Finset.mul_sum] at h
  have htel : ∑ n ∈ range (T + 1), ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) ≤
      a * C.env l s .earth 0 - (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun i => C.env l s .earth i - ê)]
    have he := C.env_nonneg l s .earth (T + 1)
    have hneg : ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) =
        - ∑ n ∈ range (T + 1), (C.env l s .earth n - ê) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hneg]
    nlinarith [mul_nonneg hT.a_nonneg he]
  exact h.trans (mul_le_mul_of_nonneg_left htel (genWeight_pos hE 0).le)

theorem runsDown_of_below_gen (hE : OneEarthGen C) {l : C.Law} {ê δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ) : RunsDown C l ê := by
  have h' : ∀ᶠ n in atTop, ∀ s ∈ C.states, C.env l s .earth n ≤ ê - δ :=
    (Filter.eventually_all_finset _).2 fun s _ => h s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  have hP : 0 < ∑ s ∈ C.states, C.prob s := by
    obtain ⟨s₀⟩ := hE.nonempty
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  have hgrow : ∀ m : ℕ, ∀ s, ∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ ≤
      ∑ n ∈ range (N + m + 1), (ê - C.env l s .earth n) := by
    intro m s
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) + 1 = (N + m + 1) + 1 by ring, Finset.sum_range_succ _ (N + m + 1)]
      have := hN (N + m + 1) (by omega) s (C.mem_states s)
      push_cast
      linarith
  have hf : ∀ m : ℕ, shortfall C l ê N + m * δ * ∑ s ∈ C.states, C.prob s ≤ shortfall C l ê (N + m) := by
    intro m
    have h1 : ∑ s ∈ C.states, C.prob s * (∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ) ≤
        shortfall C l ê (N + m) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hgrow m s) (C.prob_pos s).le
    have h2 : ∑ s ∈ C.states, C.prob s * (∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ) =
        shortfall C l ê N + m * δ * ∑ s ∈ C.states, C.prob s := by
      rw [shortfall, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  rw [RunsDown, Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - shortfall C l ê N) / (δ * ∑ s ∈ C.states, C.prob s))
  refine ⟨N + m, fun T hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hk := hf (m + k)
  rw [div_lt_iff₀ (mul_pos hδ hP)] at hm
  rw [show N + (m + k) = N + m + k by ring] at hk
  have : (0 : ℝ) ≤ k * δ * ∑ s ∈ C.states, C.prob s := by positivity
  push_cast at hk
  nlinarith

theorem shortfall_neg_of_runsDown_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {l : C.Law} (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0 := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hκ : 0 < genWeight C 0 := genWeight_pos hE 0
  refine (hR.eventually_gt_atTop (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) /
    (a * (ρ - 1) + c))).mono fun T hT => ?_
  rw [veil_sum_gen hE l t T]
  have hb : ∑ s ∈ C.states, C.prob s *
        ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ s ∈ C.states, C.prob s * (genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n))) :=
    Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (sum_bound_genM hE hM.tangents l s T) (C.prob_pos s).le
  have heq : ∑ s ∈ C.states, C.prob s * (genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n))) =
      genWeight C 0 * (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) -
        (a * (ρ - 1) + c) * shortfall C l ê T) := by
    rw [shortfall, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [div_lt_iff₀ hμ] at hT
  rw [heq] at hb
  have hin : a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) - (a * (ρ - 1) + c) * shortfall C l ê T < 0 := by
    nlinarith
  have := mul_neg_of_pos_of_neg hκ hin
  linarith

theorem superior_of_runsDown_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) : C.Superior lS l :=
  superior_of_floor hS (shortfall_neg_of_runsDown_genM hE hM hR)

theorem not_runsDown_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDown C l ê :=
  fun hR => h.2 lS hSf (superior_of_runsDown_genM hE hM hS hR)

theorem justified_not_below_for_good_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ :=
  fun ⟨_, hδ, hb⟩ => not_runsDown_genM hE hM hSf hS h (runsDown_of_below_gen hE hδ hb)

theorem justified_protectsEnvForGood_genM (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnoughGen C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  refine justified_not_below_for_good_genM hE hM hSf hS h ⟨δ, hδ, fun s => (hev s).mono fun n hn => ?_⟩
  rwa [hpres] at hn

theorem floor_step_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ) {l : C.Law}
    {ε : ℝ} (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State) (m : ℕ) :
    a * (C.env l s .earth (m + 1) - ê) ≤ (a + (a * (ρ - 1) + c)) * (C.env l s .earth m - ê) - ε := by
  have h1 := step_bound_genM hE hM.tangents l s m
  have h2 : genWeight C m * ε ≤ ∑ b ∈ atGen W .earth m, C.chance b * (C.welfare l s b - t) := by
    unfold genWeight
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (by linarith [hfl s b]) (C.chance_pos b).le
  have h3 := le_of_mul_le_mul_left (h2.trans h1) (genWeight_pos hE m)
  linarith

theorem env_ge_of_floor_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) (s : C.State) (n : ℕ) :
    ê ≤ C.env l s .earth n := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstep := floor_step_genM hE hM (ε := 0) (fun s b => by simpa using hfl s b) s
  by_contra hlt
  push Not at hlt
  set D := C.env l s .earth n - ê with hD
  have hDneg : D < 0 := by linarith
  have claim : ∀ m : ℕ, a * (C.env l s .earth (n + m) - ê) ≤ a * D + m * (a * (ρ - 1) + c) * D := by
    intro m
    induction m with
    | zero => simp [hD]
    | succ m ih =>
      have hmD : (m : ℝ) * (a * (ρ - 1) + c) * D ≤ 0 := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hμ.le
        nlinarith
      have hdle : C.env l s .earth (n + m) - ê ≤ D :=
        le_of_mul_le_mul_left (by linarith) ha
      have h3 := hstep (n + m)
      have h4 : (a * (ρ - 1) + c) * (C.env l s .earth (n + m) - ê) ≤ (a * (ρ - 1) + c) * D :=
        mul_le_mul_of_nonneg_left hdle hμ.le
      rw [show n + (m + 1) = n + m + 1 by ring]
      push_cast
      nlinarith
  have hpos : 0 < -((a * (ρ - 1) + c) * D) := by nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((a * ê + a * D) / (-((a * (ρ - 1) + c) * D)))
  rw [div_lt_iff₀ hpos] at hm
  have h5 := claim m
  have h6 := mul_nonneg ha.le (C.env_nonneg l s .earth (n + m))
  nlinarith

theorem protectsEnv_of_floor_genM (hE : OneEarthGen C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) :
    C.ProtectsEnv l := by
  intro s n
  rw [hpres]
  exact env_ge_of_floor_genM hE hM ha hfl s n

theorem floor_rule_protects_genM (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  ⟨justified_of_floor h, protectsEnv_of_floor_genM hE hpres hM ha h.2.1⟩

theorem sum_bound (hE : OneEarth C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law) (s : C.State)
    (T : ℕ) :
    ∑ n ∈ range (T + 1), (C.welfare l s (rep hE n) - t) ≤
      a * C.env l s .earth 0 - (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) := by
  have h := sum_bound_genM hE.toGen hT.toGen l s T
  simp only [atGen_rep hE, Finset.sum_singleton, genWeight] at h
  have e : ∑ n ∈ range (T + 1), C.chance (rep hE n) * (C.welfare l s (rep hE n) - t) =
      C.chance (rep hE 0) * ∑ n ∈ range (T + 1), (C.welfare l s (rep hE n) - t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [hE.chance_eq (rep hE n) (rep hE 0)]
  rw [e] at h
  exact le_of_mul_le_mul_left h (C.chance_pos _)

theorem shortfall_neg_of_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {l : C.Law} (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0 :=
  shortfall_neg_of_runsDown_genM hE.toGen hM.toGen hR

theorem superior_of_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) : C.Superior lS l :=
  superior_of_runsDown_genM hE.toGen hM.toGen hS hR

theorem utilitarian_rejects_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id lS :=
  (shortfall_neg_of_runsDown hE hM hR).mono fun _ hT => value_id_lt_of_floor hS hT

theorem not_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDown C l ê :=
  not_runsDown_genM hE.toGen hM.toGen hSf hS h

theorem runsDown_of_below (hE : OneEarth C) {l : C.Law} {ê δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ) : RunsDown C l ê :=
  runsDown_of_below_gen hE.toGen hδ h

theorem justified_not_below_for_good (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ :=
  justified_not_below_for_good_genM hE.toGen hM.toGen hSf hS h

theorem protectsEnvForGood_of_protectsEnv (hne : Nonempty C.State) {l : C.Law} (h : C.ProtectsEnv l) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  obtain ⟨s⟩ := hne
  obtain ⟨n, hn⟩ := (hev s).exists
  have := h s n
  linarith

theorem justified_protectsEnvForGood (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ProtectsEnvForGood C l :=
  justified_protectsEnvForGood_genM hE.toGen hpres hM.toGen hSf hS h

theorem floor_step (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) {l : C.Law} {ε : ℝ}
    (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State) (m : ℕ) :
    a * (C.env l s .earth (m + 1) - ê) ≤ (a + (a * (ρ - 1) + c)) * (C.env l s .earth m - ê) - ε :=
  floor_step_genM hE.toGen hM.toGen hfl s m

theorem env_ge_of_floor (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) (s : C.State) (n : ℕ) :
    ê ≤ C.env l s .earth n :=
  env_ge_of_floor_genM hE.toGen hM.toGen ha hfl s n

theorem protectsEnv_of_floor (hE : OneEarth C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) :
    C.ProtectsEnv l :=
  protectsEnv_of_floor_genM hE.toGen hpres hM.toGen ha hfl

theorem no_floor_above (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} {ε : ℝ} (hε : 0 < ε) (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State)
    (h0 : C.env l s .earth 0 ≤ ê) : False := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstep := floor_step hE hM hfl s
  have claim : ∀ m : ℕ, a * (C.env l s .earth m - ê) ≤ a * (C.env l s .earth 0 - ê) - m * ε := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have ha0 : a * (C.env l s .earth 0 - ê) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (sub_nonpos.2 h0) ha.le
        simpa using this
      have hd : C.env l s .earth m - ê ≤ 0 := by
        have hme : (0 : ℝ) ≤ m * ε := mul_nonneg (Nat.cast_nonneg m) hε.le
        exact le_of_mul_le_mul_left (by linarith : a * (C.env l s .earth m - ê) ≤ a * 0) ha
      have h3 := hstep m
      have h4 : (a * (ρ - 1) + c) * (C.env l s .earth m - ê) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hμ.le hd
      push_cast
      nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (a * C.env l s .earth 0 / ε)
  rw [div_lt_iff₀ hε] at hm
  have h5 := claim m
  have h6 := mul_nonneg ha.le (C.env_nonneg l s .earth m)
  nlinarith

def MaximinOptimal (C : Contract W) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ∀ v : ℝ, (∀ s b, v ≤ C.welfare l' s b) → ∀ s b, v ≤ C.welfare l s b

theorem maximinOptimal_of_sustainable (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a)
    {lS : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) : MaximinOptimal C lS := by
  refine ⟨hSf, fun l' _ v hv s b => ?_⟩
  by_contra hlt
  push Not at hlt
  have hvt : t < v := lt_of_le_of_lt (hS s b) hlt
  obtain ⟨s₀⟩ := hE.nonempty
  exact no_floor_above hE hM ha (ε := v - t) (by linarith) (fun s b => by have := hv s b; linarith) s₀
    (hpres l' s₀).le

theorem protectsEnv_of_maximinOptimal (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : MaximinOptimal C l) :
    C.ProtectsEnv l :=
  protectsEnv_of_floor hE hpres hM ha (h.2 lS hSf t hS)

theorem floor_rule_protects (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  floor_rule_protects_genM hE.toGen hpres hM.toGen ha h

def envPath (R : ℝ → ℝ) (e0 : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => e0
  | n + 1 => R (envPath R e0 u n) - u n

structure Economy where
  Law : Type
  feasible : Set Law
  R : ℝ → ℝ
  R_mono : Monotone R
  G : ℝ → ℝ → ℝ
  G_mono_share : ∀ e, Monotone fun x => G x e
  G_mono_env : ∀ x, Monotone (G x)
  e0 : ℝ
  e0_nonneg : 0 ≤ e0
  use : Law → ℕ → ℝ
  share : Law → ℕ → ℝ
  share_nonneg : ∀ l n, 0 ≤ share l n
  share_le_use : ∀ l n, share l n ≤ use l n
  env_nonneg : ∀ l n, 0 ≤ envPath R e0 (use l) n

abbrev earthWorld : World where
  Being := ℕ
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := b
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
  finite_upto T := Set.finite_le_nat T
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

noncomputable def envE (E : Economy) (l : E.Law) (p : Place) (n : ℕ) : ℝ :=
  if p = .earth then envPath E.R E.e0 (E.use l) n else E.e0

noncomputable abbrev econ (E : Economy) : Contract earthWorld :=
  Assemble.assemble E.Law E.feasible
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
    { welfare := fun l _ b => E.G (E.share l b) (envE E l .earth b) - 0, suffering := fun _ _ _ => 0
      share := fun l _ b => E.share l b, good := fun _ x e => E.G x e, env := fun l _ p n => envE E l p n
      use := fun l _ p n => if p = .earth then E.use l n else 0, regen := fun p => if p = .earth then E.R else id
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ e => E.G_mono_share e
      good_mono_env := fun _ x => E.G_mono_env x
      use_nonneg := fun l _ p n => by
        split_ifs
        exacts [(E.share_nonneg l n).trans (E.share_le_use l n), le_rfl]
      env_nonneg := fun l _ p n => by
        unfold envE
        split_ifs
        exacts [E.env_nonneg l n, E.e0_nonneg]
      env_step := fun l _ p n => by
        unfold envE
        split_ifs <;> simp [envPath]
      regen_mono := fun p => by
        split_ifs
        exacts [E.R_mono, monotone_id]
      share_nonneg := fun l _ b => E.share_nonneg l b
      budget := fun l _ p n g hg => by
        split_ifs with hp
        · calc ∑ b ∈ g, E.share l b ≤ ∑ b ∈ ({n} : Finset ℕ), E.share l b :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_singleton.2 (hg b hb).2)
                  (fun b _ _ => E.share_nonneg l b)
            _ = E.share l n := Finset.sum_singleton _ _
            _ ≤ E.use l n := E.share_le_use l n
        · exact (Finset.sum_eq_zero fun b hb => absurd (hg b hb).1.symm hp).le }

theorem econ_env (E : Economy) (l : E.Law) (s : Fin 2) (n : ℕ) :
    (econ E).env l s .earth n = envPath E.R E.e0 (E.use l) n := by
  simp [envE]

theorem econ_welfare (E : Economy) (l : E.Law) (s : Fin 2) (n : ℕ) :
    (econ E).welfare l s n = E.G (E.share l n) (envPath E.R E.e0 (E.use l) n) := by
  simp [envE]

theorem econ_regen (E : Economy) : (econ E).regen .earth = E.R := by simp

theorem econ_present (E : Economy) (l : E.Law) (s : Fin 2) : (econ E).env l s .earth 0 = E.e0 := by
  simp [envE, envPath]

theorem oneEarth_econ (E : Economy) : OneEarth (econ E) :=
  ⟨Function.bijective_id, fun _ => rfl, fun _ _ => rfl, ⟨0⟩⟩

theorem upto_earth (T : ℕ) : earthWorld.upto T = range (T + 1) := by
  ext b
  rw [World.mem_upto, Finset.mem_range]
  exact (fun k : ℕ => show k ≤ T ↔ k < T + 1 by omega) b

theorem econ_value (E : Economy) (T : ℕ) (φ : ℝ → ℝ) (l : E.Law) :
    (econ E).value T φ l = 2 * ∑ n ∈ range (T + 1), φ (E.G (E.share l n) (envPath E.R E.e0 (E.use l) n)) := by
  simp [Contract.value, upto_earth, envE]

def useDip : Bool → ℕ → ℝ
  | true, _ => 1
  | false, 0 => 2
  | false, 1 => 0
  | false, 2 => 0
  | false, _ + 3 => 1

theorem useDip_nonneg (l : Bool) (n : ℕ) : 0 ≤ useDip l n := by
  rcases l with _ | _ <;> rcases n with _ | _ | _ | n <;> norm_num [useDip]

theorem envDip_true (n : ℕ) : envPath (fun e => e + 1) 2 (useDip true) n = 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [envPath, ih]; norm_num [useDip]

theorem envDip_false (n : ℕ) : envPath (fun e => e + 1) 2 (useDip false) (n + 3) = 3 := by
  induction n with
  | zero => norm_num [envPath, useDip]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, envPath, ih]
    norm_num [useDip]

theorem envDip_nonneg (l : Bool) (n : ℕ) : 0 ≤ envPath (fun e => e + 1) 2 (useDip l) n := by
  rcases l with _ | _
  · rcases n with _ | _ | _ | n
    · norm_num [envPath]
    · norm_num [envPath, useDip]
    · norm_num [envPath, useDip]
    · rw [envDip_false]; norm_num
  · rw [envDip_true]; norm_num

noncomputable abbrev dipE : Economy where
  Law := Bool
  feasible := Set.univ
  R e := e + 1
  R_mono _ _ h := by simpa using h
  G x e := x + e
  G_mono_share _ _ _ h := by simpa using h
  G_mono_env _ _ _ h := by simpa using h
  e0 := 2
  e0_nonneg := by norm_num
  use := useDip
  share := useDip
  share_nonneg := useDip_nonneg
  share_le_use _ _ := le_rfl
  env_nonneg := envDip_nonneg

theorem dip_welfare_true (s : Fin 2) (n : ℕ) : (econ dipE).welfare true s n = 3 := by
  rw [econ_welfare]
  show useDip true n + envPath (fun e => e + 1) 2 (useDip true) n = 3
  rw [envDip_true]
  norm_num [useDip]

theorem dip_welfare_false_one (s : Fin 2) : (econ dipE).welfare false s 1 = 1 := by
  rw [econ_welfare]
  show useDip false 1 + envPath (fun e => e + 1) 2 (useDip false) 1 = 1
  norm_num [envPath, useDip]

theorem dip_sum_true (m : ℕ) :
    ∑ n ∈ range m, dipE.G (dipE.share true n) (envPath dipE.R dipE.e0 (dipE.use true) n) = 3 * m := by
  have h : ∀ n, dipE.G (dipE.share true n) (envPath dipE.R dipE.e0 (dipE.use true) n) = 3 := fun n => by
    show useDip true n + envPath (fun e => e + 1) 2 (useDip true) n = 3
    rw [envDip_true]
    norm_num [useDip]
  rw [Finset.sum_congr rfl fun n _ => h n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem dip_sum_false (k : ℕ) :
    ∑ n ∈ range (k + 2 + 1), dipE.G (dipE.share false n) (envPath dipE.R dipE.e0 (dipE.use false) n) =
      4 * k + 7 := by
  induction k with
  | zero =>
    show ∑ n ∈ range 3, (useDip false n + envPath (fun e => e + 1) 2 (useDip false) n) = 4 * ((0 : ℕ) : ℝ) + 7
    norm_num [Finset.sum_range_succ, envPath, useDip]
  | succ k ih =>
    rw [show k + 1 + 2 + 1 = (k + 2 + 1) + 1 by ring, Finset.sum_range_succ, ih]
    show 4 * (k : ℝ) + 7 + (useDip false (k + 3) + envPath (fun e => e + 1) 2 (useDip false) (k + 3)) =
      4 * ((k + 1 : ℕ) : ℝ) + 7
    rw [envDip_false]
    norm_num [useDip]
    ring

theorem dip_utilitarian_prefers_dip :
    ∀ᶠ T in atTop, (econ dipE).value T id true < (econ dipE).value T id false := by
  refine (eventually_ge_atTop 5).mono fun T hT => ?_
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by omega⟩
  rw [econ_value, econ_value]
  simp only [id]
  rw [dip_sum_true, dip_sum_false]
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  push_cast
  linarith

theorem dip_justified : (econ dipE).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup
  · obtain ⟨T, h1, h2⟩ := ((hsup.1.apply id chooser_id).and dip_utilitarian_prefers_dip).exists
    exact absurd h1 (not_le.2 h2)

theorem dip_floor : ∀ s b, (3 : ℝ) ≤ (econ dipE).welfare true s b :=
  fun s b => (dip_welfare_true s b).ge

theorem dip_sustain_justified : (econ dipE).Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact not_superior_of_floor dip_floor ⟨0, 1, by rw [dip_welfare_false_one]; norm_num⟩ hsup
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup

theorem dip_present : ∀ l s, (econ dipE).env l s .earth 0 = 2 := econ_present dipE

theorem dip_mattersEnough : MattersEnough (econ dipE) 2 3 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b x e _ _ => by
        rw [econ_regen]
        show x + e ≤ 3 + 1 * (x - ((2 + 1) - 2)) + 1 * (e - 2)
        linarith
      regen_le := fun e _ => by
        rw [econ_regen]
        show e + 1 ≤ (2 + 1) + 1 * (e - 2)
        linarith }
  margin := by norm_num

theorem dip_not_protectsEnv : ¬ (econ dipE).ProtectsEnv false := by
  intro h
  have h1 := h 0 1
  rw [econ_env, econ_env] at h1
  change envPath (fun e : ℝ => e + 1) 2 (useDip false) 0 ≤ envPath (fun e : ℝ => e + 1) 2 (useDip false) 1 at h1
  norm_num [envPath, useDip] at h1

theorem strong_E4_not_derivable :
    OneEarth (econ dipE) ∧ (∀ l s, (econ dipE).env l s .earth 0 = 2) ∧ MattersEnough (econ dipE) 2 3 1 1 1 ∧
      true ∈ (econ dipE).feasible ∧ (∀ s b, (3 : ℝ) ≤ (econ dipE).welfare true s b) ∧
      (econ dipE).Justified false ∧ ¬ (econ dipE).ProtectsEnv false :=
  ⟨oneEarth_econ _, dip_present, dip_mattersEnough, Set.mem_univ _, dip_floor, dip_justified,
    dip_not_protectsEnv⟩

theorem dip_not_maximinOptimal : ¬ MaximinOptimal (econ dipE) false := fun h =>
  dip_not_protectsEnv (protectsEnv_of_maximinOptimal (oneEarth_econ _) dip_present dip_mattersEnough one_pos
    (Set.mem_univ true) dip_floor h)

theorem premises_consistent :
    OneEarth (econ dipE) ∧ MattersEnough (econ dipE) 2 3 1 1 1 ∧ (econ dipE).Justified true ∧
      (econ dipE).ProtectsEnv true ∧ MaximinOptimal (econ dipE) true :=
  ⟨oneEarth_econ _, dip_mattersEnough, dip_sustain_justified,
    protectsEnv_of_floor (oneEarth_econ _) dip_present dip_mattersEnough one_pos dip_floor,
    maximinOptimal_of_sustainable (oneEarth_econ _) dip_present dip_mattersEnough one_pos (Set.mem_univ _)
      dip_floor⟩

noncomputable def useOnly (n : ℕ) : ℝ := if n = 0 then 2 else 1

theorem envOnly (n : ℕ) : envPath (fun e => e + 1) 2 useOnly (n + 1) = 1 := by
  induction n with
  | zero => norm_num [envPath, useOnly]
  | succ n ih => rw [envPath, ih]; norm_num [useOnly]

noncomputable abbrev onlyE : Economy where
  Law := Unit
  feasible := Set.univ
  R e := e + 1
  R_mono _ _ h := by simpa using h
  G x e := x + e
  G_mono_share _ _ _ h := by simpa using h
  G_mono_env _ _ _ h := by simpa using h
  e0 := 2
  e0_nonneg := by norm_num
  use _ := useOnly
  share _ := useOnly
  share_nonneg _ n := by unfold useOnly; split_ifs <;> norm_num
  share_le_use _ _ := le_rfl
  env_nonneg _ n := by
    rcases n with _ | n
    · norm_num [envPath]
    · rw [envOnly]; norm_num

theorem sustain_needed :
    OneEarth (econ onlyE) ∧ (∀ l s, (econ onlyE).env l s .earth 0 = 2) ∧ MattersEnough (econ onlyE) 2 3 1 1 1 ∧
      (¬ ∃ l ∈ (econ onlyE).feasible, ∀ s b, (3 : ℝ) ≤ (econ onlyE).welfare l s b) ∧
      (econ onlyE).Justified () ∧ ¬ ProtectsEnvForGood (econ onlyE) () := by
  refine ⟨oneEarth_econ _, econ_present onlyE, ⟨⟨zero_le_one, fun b x e _ _ => ?_, fun e _ => ?_⟩, by norm_num⟩,
    fun ⟨l, _, h⟩ => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h ⟨1, one_pos, fun s => ?_⟩⟩
  · rw [econ_regen]
    show x + e ≤ 3 + 1 * (x - ((2 + 1) - 2)) + 1 * (e - 2)
    linarith
  · rw [econ_regen]
    show e + 1 ≤ (2 + 1) + 1 * (e - 2)
    linarith
  · have h1 := h 0 1
    rw [econ_welfare] at h1
    change (3 : ℝ) ≤ useOnly 1 + envPath (fun e => e + 1) 2 useOnly (0 + 1) at h1
    rw [envOnly] at h1
    norm_num [useOnly] at h1
  · cases l'
    exact Contract.not_superior_of_le fun _ _ => le_rfl
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [econ_env, econ_env]
    change envPath (fun e : ℝ => e + 1) 2 useOnly (k + 1) ≤ envPath (fun e : ℝ => e + 1) 2 useOnly 0 - 1
    rw [envOnly]
    norm_num [envPath]

def useFish : Bool → ℕ → ℝ
  | true, _ => 0
  | false, _ => 1

theorem min_two_two : min (2 * (2 : ℝ)) 2 = 2 := by norm_num [min_def]

theorem min_two_one : min (2 * (1 : ℝ)) 2 = 2 := by norm_num [min_def]

theorem envFish_true (n : ℕ) : envPath (fun e => min (2 * e) 2) 2 (useFish true) n = 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [envPath, ih, min_two_two]; norm_num [useFish]

theorem envFish_false (n : ℕ) : envPath (fun e => min (2 * e) 2) 2 (useFish false) (n + 1) = 1 := by
  induction n with
  | zero => rw [envPath, envPath, min_two_two]; norm_num [useFish]
  | succ n ih => rw [envPath, ih, min_two_one]; norm_num [useFish]

theorem envFish_nonneg (l : Bool) (n : ℕ) : 0 ≤ envPath (fun e => min (2 * e) 2) 2 (useFish l) n := by
  rcases l with _ | _
  · rcases n with _ | n
    · norm_num [envPath]
    · rw [envFish_false]; norm_num
  · rw [envFish_true]; norm_num

noncomputable abbrev fishE : Economy where
  Law := Bool
  feasible := Set.univ
  R e := min (2 * e) 2
  R_mono a b h := by dsimp only; exact min_le_min_right 2 (by linarith)
  G x e := x + e / 2
  G_mono_share _ _ _ h := by dsimp only; linarith
  G_mono_env _ _ _ h := by dsimp only; linarith
  e0 := 2
  e0_nonneg := by norm_num
  use := useFish
  share := useFish
  share_nonneg l _ := by cases l <;> norm_num [useFish]
  share_le_use _ _ := le_rfl
  env_nonneg := envFish_nonneg

theorem fish_welfare_true (s : Fin 2) (n : ℕ) : (econ fishE).welfare true s n = 1 := by
  rw [econ_welfare]
  show useFish true n + envPath (fun e => min (2 * e) 2) 2 (useFish true) n / 2 = 1
  rw [envFish_true]
  norm_num [useFish]

theorem fish_welfare_false (s : Fin 2) (n : ℕ) : 3 / 2 ≤ (econ fishE).welfare false s n := by
  rw [econ_welfare]
  show 3 / 2 ≤ useFish false n + envPath (fun e => min (2 * e) 2) 2 (useFish false) n / 2
  rcases n with _ | n
  · norm_num [envPath, useFish]
  · rw [envFish_false]; norm_num [useFish]

theorem fish_paretoBetter : (econ fishE).ParetoBetter false true := by
  refine ⟨fun s b => ?_, 0, 0, ?_⟩
  · rw [fish_welfare_true]; exact (by norm_num : (1 : ℝ) ≤ 3 / 2).trans (fish_welfare_false s b)
  · rw [fish_welfare_true]; exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3 / 2) (fish_welfare_false 0 0)

theorem fish_present : ∀ l s, (econ fishE).env l s .earth 0 = 2 := econ_present fishE

theorem fish_not_forGood : ¬ ProtectsEnvForGood (econ fishE) false := by
  refine fun h => h ⟨1, one_pos, fun s => (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [econ_env, econ_env]
  change envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish false) (k + 1) ≤
    envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish false) 0 - 1
  rw [envFish_false]
  norm_num [envPath]

theorem fish_tangents_two : Tangents (econ fishE) 2 1 1 (1 / 2) 0 ∧ 1 * (0 - 1) + 1 / 2 < (0 : ℝ) := by
  refine ⟨⟨zero_le_one, fun b x e _ _ => ?_, fun e _ => ?_⟩, by norm_num⟩
  · rw [econ_regen]
    show x + e / 2 ≤ 1 + 1 * (x - (min (2 * 2) 2 - 2)) + 1 / 2 * (e - 2)
    rw [min_two_two]
    linarith
  · rw [econ_regen]
    show min (2 * e) 2 ≤ min (2 * 2) 2 + 0 * (e - 2)
    rw [min_two_two]
    have := min_le_right (2 * e) (2 : ℝ)
    linarith

theorem premise_needed_fishery :
    OneEarth (econ fishE) ∧ (∀ l s, (econ fishE).env l s .earth 0 = 2) ∧
      (Tangents (econ fishE) 2 1 1 (1 / 2) 0 ∧ 1 * (0 - 1) + 1 / 2 < (0 : ℝ)) ∧
      (econ fishE).Justified false ∧ ¬ ProtectsEnvForGood (econ fishE) false ∧ ¬ (econ fishE).ProtectsEnv false ∧
      ¬ (econ fishE).Justified true := by
  refine ⟨oneEarth_econ _, fish_present, fish_tangents_two, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩,
    fish_not_forGood, fun h => fish_not_forGood (protectsEnvForGood_of_protectsEnv (oneEarth_econ fishE).nonempty h),
    fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter fish_paretoBetter)⟩
  cases l'
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup
  · exact Contract.not_superior_of_le fish_paretoBetter.1 hsup

theorem fish_mattersEnough_one : MattersEnough (econ fishE) 1 (3 / 2) 1 (1 / 2) 2 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b x e _ _ => by
        rw [econ_regen]
        show x + e / 2 ≤ 3 / 2 + 1 * (x - (min (2 * 1) 2 - 1)) + 1 / 2 * (e - 1)
        rw [min_two_one]
        linarith
      regen_le := fun e _ => by
        rw [econ_regen]
        show min (2 * e) 2 ≤ min (2 * 1) 2 + 2 * (e - 1)
        rw [min_two_one]
        have := min_le_left (2 * e) (2 : ℝ)
        linarith }
  margin := by norm_num

theorem fishery_protected_down_to_one (l : Bool) (h : (econ fishE).Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, (econ fishE).env l s .earth n ≤ 1 - δ :=
  justified_not_below_for_good (oneEarth_econ _) fish_mattersEnough_one (Set.mem_univ false)
    fish_welfare_false h

theorem fishery_E4_constraint_conflicts :
    (econ fishE).JustifiedWithin {l | (econ fishE).ProtectsEnv l} true ∧ ¬ (econ fishE).Justified true := by
  have hprot : (econ fishE).ProtectsEnv true := fun s n => by
    rw [econ_env, econ_env]
    change envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish true) 0 ≤
      envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish true) n
    rw [envFish_true, envFish_true]
  refine ⟨⟨Set.mem_univ _, hprot, fun l' _ hl' => ?_⟩, premise_needed_fishery.2.2.2.2.2.2⟩
  cases l'
  · exact absurd hl' premise_needed_fishery.2.2.2.2.2.1
  · exact Contract.not_superior_of_le fun _ _ => le_rfl

def useEx : Bool → ℕ → ℝ
  | true, _ => 0
  | false, 0 => 1
  | false, _ + 1 => 0

theorem useEx_nonneg (l : Bool) (n : ℕ) : 0 ≤ useEx l n := by
  rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [useEx]

theorem envEx_true (n : ℕ) : envPath (fun e => e) 1 (useEx true) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [envPath, ih]; norm_num [useEx]

theorem envEx_false (n : ℕ) : envPath (fun e => e) 1 (useEx false) (n + 1) = 0 := by
  induction n with
  | zero => norm_num [envPath, useEx]
  | succ n ih => rw [envPath, ih]; norm_num [useEx]

theorem envEx_nonneg (l : Bool) (n : ℕ) : 0 ≤ envPath (fun e => e) 1 (useEx l) n := by
  rcases l with _ | _
  · rcases n with _ | n
    · norm_num [envPath]
    · rw [envEx_false]
  · rw [envEx_true]; norm_num

noncomputable abbrev exE : Economy where
  Law := Bool
  feasible := Set.univ
  R e := e
  R_mono _ _ h := h
  G x _ := x
  G_mono_share _ _ _ h := h
  G_mono_env _ _ _ _ := le_rfl
  e0 := 1
  e0_nonneg := zero_le_one
  use := useEx
  share := useEx
  share_nonneg := useEx_nonneg
  share_le_use _ _ := le_rfl
  env_nonneg := envEx_nonneg

theorem ex_welfare (l : Bool) (s : Fin 2) (n : ℕ) : (econ exE).welfare l s n = useEx l n := by
  rw [econ_welfare]

theorem premise_needed_exhaustible :
    OneEarth (econ exE) ∧ (∀ l s, (econ exE).env l s .earth 0 = 1) ∧
      Tangents (econ exE) 1 0 1 0 1 ∧ (1 : ℝ) * (1 - 1) + 0 = 0 ∧
      (econ exE).Justified false ∧ ¬ ProtectsEnvForGood (econ exE) false ∧ ¬ (econ exE).Justified true := by
  have hle : ∀ s b, (econ exE).welfare true s b ≤ (econ exE).welfare false s b := fun s b => by
    rw [ex_welfare, ex_welfare]
    rcases b with _ | b <;> norm_num [useEx]
  have hpb : (econ exE).ParetoBetter false true :=
    ⟨hle, 0, 0, by rw [ex_welfare, ex_welfare]; norm_num [useEx]⟩
  refine ⟨oneEarth_econ _, econ_present exE, ⟨le_rfl.trans zero_le_one, fun b x e _ _ => ?_, fun e _ => ?_⟩,
    by norm_num, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, fun h => h ⟨1, one_pos, fun s => ?_⟩,
    fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter hpb)⟩
  · rw [econ_regen]
    show x ≤ 0 + 1 * (x - (1 - 1)) + 0 * (e - 1)
    linarith
  · rw [econ_regen]
    show e ≤ 1 + 1 * (e - 1)
    linarith
  · cases l'
    · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup
    · exact Contract.not_superior_of_le hle hsup
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [econ_env, econ_env]
    change envPath (fun e : ℝ => e) 1 (useEx false) (k + 1) ≤ envPath (fun e : ℝ => e) 1 (useEx false) 0 - 1
    rw [envEx_false]
    norm_num [envPath]

noncomputable abbrev wasteE (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) : Economy where
  Law := Bool
  feasible := F
  R e := e
  R_mono _ _ h := h
  G x e := x + k * e
  G_mono_share _ _ _ h := by dsimp only; linarith
  G_mono_env _ _ _ h := by dsimp only; nlinarith
  e0 := 1
  e0_nonneg := zero_le_one
  use := useEx
  share _ _ := 0
  share_nonneg _ _ := le_rfl
  share_le_use := useEx_nonneg
  env_nonneg := envEx_nonneg

theorem waste_taken (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) (l : Bool) (s : Fin 2) (p : Place) (n : ℕ) :
    taken (econ (wasteE k hk F)) l s p n = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

theorem waste_use (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) (s : Fin 2) :
    (econ (wasteE k hk F)).use false s .earth 0 = 1 := by
  show (if Place.earth = Place.earth then useEx false 0 else 0) = 1
  simp [useEx]

theorem waste_wastes (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) (s : Fin 2) :
    taken (econ (wasteE k hk F)) false s .earth 0 < (econ (wasteE k hk F)).use false s .earth 0 := by
  rw [waste_taken, waste_use]
  exact one_pos

theorem waste_frugal (k : ℝ) (hk : 0 ≤ k) : Frugal (econ (wasteE k hk Set.univ)) := by
  intro l _
  refine ⟨true, Set.mem_univ _, fun _ _ => rfl, fun _ _ => rfl, fun s p => ?_, fun s p n => ?_⟩
  · show envE _ true p 0 = envE _ l p 0
    simp [envE, envPath]
  · rw [waste_taken]
    have hu : (econ (wasteE k hk Set.univ)).use true s p n = 0 := by
      show (if p = .earth then useEx true n else 0) = 0
      simp [useEx]
    rw [hu]
    exact ⟨(econ (wasteE k hk Set.univ)).use_nonneg l s p n, id⟩

theorem waste_laterGain (F : Set Bool) : LaterGain (econ (wasteE 1 zero_le_one F)) .earth := fun n =>
  ⟨n + 1, rfl, rfl, fun x a b h => by
    show x + 1 * a < x + 1 * b
    linarith⟩

theorem waste_needs_laterGain :
    Frugal (econ (wasteE 0 le_rfl Set.univ)) ∧ ¬ LaterGain (econ (wasteE 0 le_rfl Set.univ)) .earth ∧
      (econ (wasteE 0 le_rfl Set.univ)).Justified false ∧
      taken (econ (wasteE 0 le_rfl Set.univ)) false 0 .earth 0 <
        (econ (wasteE 0 le_rfl Set.univ)).use false 0 .earth 0 := by
  have hw : ∀ l s b, (econ (wasteE 0 le_rfl Set.univ)).welfare l s b = 0 := fun l s b => by
    rw [econ_welfare]
    show (0 : ℝ) + 0 * _ = 0
    ring
  refine ⟨waste_frugal 0 le_rfl, fun h => ?_, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le
    fun s b => by rw [hw, hw]⟩, waste_wastes _ _ _ 0⟩
  obtain ⟨b, -, -, hb⟩ := h 0
  have := hb 0 (zero_lt_one : (0 : ℝ) < 1)
  change (0 : ℝ) + 0 * 0 < 0 + 0 * 1 at this
  norm_num at this

theorem waste_needs_frugal :
    ¬ Frugal (econ (wasteE 1 zero_le_one {false})) ∧ LaterGain (econ (wasteE 1 zero_le_one {false})) .earth ∧
      (econ (wasteE 1 zero_le_one {false})).Justified false ∧
      taken (econ (wasteE 1 zero_le_one {false})) false 0 .earth 0 <
        (econ (wasteE 1 zero_le_one {false})).use false 0 .earth 0 := by
  refine ⟨fun h => ?_, waste_laterGain _, ⟨rfl, fun l' hl' => ?_⟩, waste_wastes _ _ _ 0⟩
  · obtain ⟨l', hl', -, -, -, hu⟩ := h false rfl
    rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact lt_irrefl _ ((hu 0 .earth 0).2 (waste_wastes _ _ _ 0))
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact Contract.not_superior_of_le fun _ _ => le_rfl

theorem waste_consistent :
    Frugal (econ (wasteE 1 zero_le_one Set.univ)) ∧ LaterGain (econ (wasteE 1 zero_le_one Set.univ)) .earth ∧
      (econ (wasteE 1 zero_le_one Set.univ)).Justified true ∧
      ¬ (econ (wasteE 1 zero_le_one Set.univ)).Justified false := by
  have hle : ∀ l s b, (econ (wasteE 1 zero_le_one Set.univ)).welfare l s b ≤
      (econ (wasteE 1 zero_le_one Set.univ)).welfare true s b := fun l s b => by
    rw [econ_welfare, econ_welfare]
    show (0 : ℝ) + 1 * envPath (fun e => e) 1 (useEx l) b ≤ 0 + 1 * envPath (fun e => e) 1 (useEx true) b
    rw [envEx_true]
    rcases l with _ | _
    · rcases b with _ | b
      · norm_num [envPath]
      · rw [envEx_false]; norm_num
    · rw [envEx_true]
  refine ⟨waste_frugal 1 zero_le_one, waste_laterGain _,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le (hle l')⟩, fun h => ?_⟩
  have := no_waste h (waste_frugal 1 zero_le_one) (waste_laterGain _) 0 0
  rw [waste_use, waste_taken] at this
  norm_num at this

theorem being_bound_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law)
    (s : C.State) (b : W.Being) :
    C.welfare l s b - t ≤
      a * C.share l s b - a * (C.regen .earth ê - ê) + c * (C.env l s .earth (W.gen b) - ê) := by
  have hw := C.welfare_eq l s b
  rw [hE.on_earth b] at hw
  have hg := hT.good_le b _ _ (C.share_nonneg l s b) (C.env_nonneg l s .earth (W.gen b))
  have hsuf := C.suffering_nonneg l s b
  linarith

theorem shortfall_neg_of_runsDown_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {l : C.Law} (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0 :=
  shortfall_neg_of_runsDown_genM hE hM.toGen hR

theorem superior_of_runsDown_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) : C.Superior lS l :=
  superior_of_runsDown_genM hE hM.toGen hS hR

theorem not_runsDown_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDown C l ê :=
  not_runsDown_genM hE hM.toGen hSf hS h

theorem justified_not_below_for_good_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ :=
  justified_not_below_for_good_genM hE hM.toGen hSf hS h

theorem justified_protectsEnvForGood_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ProtectsEnvForGood C l :=
  justified_protectsEnvForGood_genM hE hpres hM.toGen hSf hS h

theorem floor_step_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) {l : C.Law} {ε : ℝ}
    (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State) (m : ℕ) :
    a * (C.env l s .earth (m + 1) - ê) ≤ (a + (a * (ρ - 1) + c)) * (C.env l s .earth m - ê) - ε :=
  floor_step_genM hE hM.toGen hfl s m

theorem env_ge_of_floor_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) (s : C.State) (n : ℕ) :
    ê ≤ C.env l s .earth n :=
  env_ge_of_floor_genM hE hM.toGen ha hfl s n

theorem protectsEnv_of_floor_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) :
    C.ProtectsEnv l :=
  protectsEnv_of_floor_genM hE hpres hM.toGen ha hfl

theorem floor_rule_protects_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  floor_rule_protects_genM hE hpres hM.toGen ha h

theorem no_regrowth_of_two_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {lS : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b)
    {b b' : W.Being} (hne : b ≠ b') (hb : W.gen b = 0) (hb' : W.gen b' = 0) :
    C.regen .earth e0 ≤ e0 := by
  classical
  obtain ⟨s⟩ := hE.nonempty
  have h1 := being_bound_gen hE hM.tangents lS s b
  have h2 := being_bound_gen hE hM.tangents lS s b'
  rw [hb, hpres] at h1
  rw [hb', hpres] at h2
  have hbud := C.budget lS s .earth 0 {b, b'} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hE.on_earth _, hb⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨hE.on_earth _, hb'⟩)
  rw [Finset.sum_pair hne] at hbud
  have hstep := C.env_step lS s .earth 0
  rw [hpres, zero_add] at hstep
  have hge := env_ge_of_floor_gen hE hM ha hS s 1
  have h5 := mul_le_mul_of_nonneg_left hbud ha.le
  have h6 : a * C.use lS s .earth 0 ≤ a * (C.regen .earth e0 - e0) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have h7 : a * (C.regen .earth e0 - e0) ≤ a * 0 := by
    have := hS s b
    have := hS s b'
    linarith
  linarith [le_of_mul_le_mul_left h7 ha]

def kindA : ℕ × Bool → Kind
  | (_, false) => .human
  | (_, true) => .animal

abbrev animalWorld : World where
  Being := ℕ × Bool
  Entity := Unit
  kind := kindA
  substrate _ := .body
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party b := b.2 = false
  actor b := b.2 = false
  members _ := {(0, false)}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Bool
  lineage b := b
  lives b := by rcases b with ⟨n, _ | _⟩ <;> simp [Kind.Lives, kindA]
  entity_backed _ := ⟨(0, false), Set.mem_singleton _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h hp := by rcases b with ⟨n, _ | _⟩ <;> simp_all [kindA]
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_le_nat T).prod Set.finite_univ).subset fun _ hb =>
    Set.mem_prod.2 ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

def useA : Bool → ℕ → ℝ
  | true, _ => 0
  | false, 0 => 1
  | false, _ + 1 => 0

def envA : Bool → ℕ → ℝ
  | true, _ => 2
  | false, 0 => 2
  | false, _ + 1 => 1

noncomputable def envAt (l : Bool) (p : Place) (n : ℕ) : ℝ := if p = .earth then envA l n else 2

def shareA (l : Bool) : ℕ × Bool → ℝ
  | (n, false) => useA l n
  | (_, true) => 0

noncomputable def chanceA : ℕ × Bool → ℝ
  | (_, false) => 2 / 3
  | (_, true) => 1 / 3

theorem useA_nonneg (l : Bool) (n : ℕ) : 0 ≤ useA l n := by
  rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [useA]

theorem shareA_nonneg (l : Bool) (b : ℕ × Bool) : 0 ≤ shareA l b := by
  rcases b with ⟨n, _ | _⟩
  · exact useA_nonneg l n
  · norm_num [shareA]

noncomputable abbrev animalVeil : Assemble.Veil animalWorld where
  State := Fin 2
  states := Finset.univ
  bad s b := b.2 = false ∧ b.1 % 2 = s.val
  bad_actor _ _ h := h.1
  some_bad s := ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨(s.val + 1, false), rfl, fun h => by
    have h2 : (s.val + 1) % 2 = s.val := h.2
    have h3 := s.isLt
    generalize s.val = k at h2 h3
    omega⟩
  bad_possible b hb := ⟨⟨⟨b.1 % 2, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
    ⟨⟨(b.1 + 1) % 2, Nat.mod_lt _ (by norm_num)⟩,
      fun h => (fun k : ℕ => show ¬ k % 2 = (k + 1) % 2 by omega) b.1 h.2⟩⟩
  chance := chanceA
  chance_pos b := by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
  standing := chanceA
  standing_split L := by
    have h : (animalWorld.finite_lineage L).toFinset = {L} := by ext b; simp
    rw [h, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
  animal_lower b b' hb hb' := by
    apply le_of_lt
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
    norm_num [chanceA]

noncomputable abbrev animalC : Contract animalWorld :=
  Assemble.assemble Bool Set.univ animalVeil
    { welfare := fun l _ b => shareA l b + envAt l .earth b.1 - 0, suffering := fun _ _ _ => 0
      share := fun l _ b => shareA l b, good := fun _ x e => x + e, env := fun l _ p n => envAt l p n
      use := fun l _ p n => if p = .earth then useA l n else 0, regen := fun _ e => e
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h
      use_nonneg := fun l _ p n => by
        split_ifs
        exacts [useA_nonneg l n, le_rfl]
      env_nonneg := fun l _ p n => by
        unfold envAt
        split_ifs
        · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envA]
        · norm_num
      env_step := fun l _ p n => by
        unfold envAt
        split_ifs
        · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envA, useA]
        · norm_num
      regen_mono := fun _ => monotone_id, share_nonneg := fun l _ b => shareA_nonneg l b
      budget := fun l _ p n g hg => by
        split_ifs with hp
        · have hsub : g ⊆ {(n, false), (n, true)} := by
            rintro ⟨m, d⟩ hb
            have hm : m = n := (hg _ hb).2
            subst hm
            cases d <;> simp
          calc ∑ b ∈ g, shareA l b ≤ ∑ b ∈ ({(n, false), (n, true)} : Finset (ℕ × Bool)), shareA l b :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => shareA_nonneg l b
            _ = useA l n := by
                rw [Finset.sum_pair (by simp)]
                simp [shareA]
        · exact (Finset.sum_eq_zero fun b hb => absurd (hg b hb).1.symm hp).le }

theorem mem_atGen_animal {n : ℕ} {b : ℕ × Bool} : b ∈ atGen animalWorld .earth n ↔ b.1 = n := by
  unfold World.atGen
  rw [Finset.mem_filter, World.mem_upto]
  exact ⟨fun h => h.2.2, fun h => ⟨h.le, rfl, h⟩⟩

theorem atGen_animal (n : ℕ) : atGen animalWorld .earth n = {(n, false), (n, true)} := by
  ext ⟨m, d⟩
  rw [mem_atGen_animal, Finset.mem_insert, Finset.mem_singleton]
  cases d <;> simp

theorem oneEarthGen_of_chanceA (C : Contract animalWorld) (hc : ∀ b, C.chance b = chanceA b)
    (hne : Nonempty C.State) : OneEarthGen C where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, false), rfl⟩
  weight_eq n := by
    rw [atGen_animal n, atGen_animal 0, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
    simp [hc, chanceA]
  nonempty := hne

theorem animal_genWeight (n : ℕ) : genWeight animalC n = 1 := by
  rw [genWeight, atGen_animal, Finset.sum_pair (by simp)]
  norm_num [chanceA]

theorem oneEarthGen_animal : OneEarthGen animalC := oneEarthGen_of_chanceA animalC (fun _ => rfl) ⟨0⟩

theorem not_oneEarth_animal : ¬ OneEarth animalC := fun h =>
  absurd (h.gen_bijective.1 (show animalWorld.gen (0, false) = animalWorld.gen (0, true) from rfl)) (by simp)

theorem animal_env (l : Bool) (s : Fin 2) (n : ℕ) : animalC.env l s .earth n = envA l n := by
  simp [envAt]

theorem animal_present : ∀ l s, animalC.env l s .earth 0 = 2 := fun l s => by
  rw [animal_env]
  rcases l with _ | _ <;> rfl

theorem animal_mattersEnough : MattersEnough animalC 2 2 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b x e _ _ => by
        show x + e ≤ 2 + 1 * (x - (2 - 2)) + 1 * (e - 2)
        linarith
      regen_le := fun e _ => by
        show e ≤ 2 + 1 * (e - 2)
        linarith }
  margin := by norm_num

theorem animal_floor : ∀ s b, (2 : ℝ) ≤ animalC.welfare true s b := by
  intro s b
  rcases b with ⟨n, _ | _⟩ <;> simp [envAt, envA, shareA, useA]

theorem animal_welfare_false_one (s : Fin 2) : animalC.welfare false s (1, false) = 1 := by
  show useA false 1 + envAt false .earth 1 - 0 = 1
  rw [show useA false 1 = 0 from rfl, show envAt false .earth 1 = 1 by simp [envAt, envA]]
  norm_num

theorem animal_sustain_justified : animalC.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact not_superior_of_floor animal_floor ⟨0, (1, false), by rw [animal_welfare_false_one]; norm_num⟩ hsup
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup

theorem animal_not_forGood : ¬ ProtectsEnvForGood animalC false := by
  refine fun h => h ⟨1, one_pos, fun s => eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  rw [animal_env, animal_env]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  norm_num [envA]

theorem oneEarthGen_with_animal :
    OneEarthGen animalC ∧ (∃ b b', animalWorld.kind b = .animal ∧ animalWorld.kind b' = .human ∧
      animalC.standing (animalWorld.lineage b) < animalC.standing (animalWorld.lineage b')) ∧
    ¬ OneEarth animalC ∧ (∀ l s, animalC.env l s .earth 0 = 2) ∧ MattersEnough animalC 2 2 1 1 1 ∧
    true ∈ animalC.feasible ∧ (∀ s b, (2 : ℝ) ≤ animalC.welfare true s b) ∧
    animalC.Justified true ∧ ProtectsEnvForGood animalC true ∧ animalC.ProtectsEnv true ∧
    ¬ animalC.Justified false :=
  ⟨oneEarthGen_animal, ⟨(0, true), (0, false), rfl, rfl, by norm_num [chanceA]⟩, not_oneEarth_animal,
    animal_present, animal_mattersEnough, Set.mem_univ _, animal_floor, animal_sustain_justified,
    justified_protectsEnvForGood_gen oneEarthGen_animal animal_present animal_mattersEnough (Set.mem_univ true)
      animal_floor animal_sustain_justified,
    protectsEnv_of_floor_gen oneEarthGen_animal animal_present animal_mattersEnough one_pos animal_floor,
    fun h => animal_not_forGood (justified_protectsEnvForGood_gen oneEarthGen_animal animal_present
      animal_mattersEnough (Set.mem_univ true) animal_floor h)⟩

def useR : Bool → ℕ → ℝ
  | true, _ => 1
  | false, 0 => 2
  | false, _ + 1 => 1

def envR : Bool → ℕ → ℝ
  | true, _ => 2
  | false, 0 => 2
  | false, _ + 1 => 1

noncomputable def envRAt (l : Bool) (p : Place) (n : ℕ) : ℝ := if p = .earth then envR l n else 2

noncomputable def shareR (l : Bool) (b : ℕ × Bool) : ℝ := useR l b.1 / 2

theorem useR_nonneg (l : Bool) (n : ℕ) : 0 ≤ useR l n := by
  rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [useR]

theorem shareR_nonneg (l : Bool) (b : ℕ × Bool) : 0 ≤ shareR l b := div_nonneg (useR_nonneg l b.1) (by norm_num)

noncomputable abbrev renewC : Contract animalWorld :=
  Assemble.assemble Bool Set.univ animalVeil
    { welfare := fun l _ b => min (shareR l b) (1 / 2) + envRAt l .earth b.1 - 0, suffering := fun _ _ _ => 0
      share := fun l _ b => shareR l b, good := fun _ x e => min x (1 / 2) + e, env := fun l _ p n => envRAt l p n
      use := fun l _ p n => if p = .earth then useR l n else 0, regen := fun p e => if p = .earth then e + 1 else e
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => by
        show min _ (1 / 2) + _ ≤ min _ (1 / 2) + _
        linarith [min_le_min_right (1 / 2 : ℝ) h]
      good_mono_env := fun _ _ _ _ h => by
        show min _ (1 / 2) + _ ≤ min _ (1 / 2) + _
        linarith
      use_nonneg := fun l _ p n => by
        split_ifs
        exacts [useR_nonneg l n, le_rfl]
      env_nonneg := fun l _ p n => by
        unfold envRAt
        split_ifs
        · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envR]
        · norm_num
      env_step := fun l _ p n => by
        unfold envRAt
        split_ifs
        · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envR, useR]
        · norm_num
      regen_mono := fun p a b h => by
        show (if p = .earth then a + 1 else a) ≤ (if p = .earth then b + 1 else b)
        split_ifs <;> linarith
      share_nonneg := fun l _ b => shareR_nonneg l b
      budget := fun l _ p n g hg => by
        split_ifs with hp
        · have hsub : g ⊆ {(n, false), (n, true)} := by
            rintro ⟨m, d⟩ hb
            have hm : m = n := (hg _ hb).2
            subst hm
            cases d <;> simp
          calc ∑ b ∈ g, shareR l b ≤ ∑ b ∈ ({(n, false), (n, true)} : Finset (ℕ × Bool)), shareR l b :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => shareR_nonneg l b
            _ = useR l n := by
                rw [Finset.sum_pair (by simp)]
                simp only [shareR]
                ring
        · exact (Finset.sum_eq_zero fun b hb => absurd (hg b hb).1.symm hp).le }

theorem renew_genWeight (n : ℕ) : genWeight renewC n = 1 := by
  rw [genWeight, atGen_animal, Finset.sum_pair (by simp)]
  norm_num [chanceA]

theorem oneEarthGen_renew : OneEarthGen renewC := oneEarthGen_of_chanceA renewC (fun _ => rfl) ⟨0⟩

theorem renew_env (l : Bool) (s : Fin 2) (n : ℕ) : renewC.env l s .earth n = envR l n := by
  simp [envRAt]

theorem renew_present : ∀ l s, renewC.env l s .earth 0 = 2 := fun l s => by
  rw [renew_env]
  rcases l with _ | _ <;> rfl

theorem renew_regrows : (2 : ℝ) < renewC.regen .earth 2 := by
  show (2 : ℝ) < if Place.earth = Place.earth then 2 + 1 else 2
  norm_num

theorem renew_floor : ∀ s b, (5 / 2 : ℝ) ≤ renewC.welfare true s b := by
  intro s b
  show (5 / 2 : ℝ) ≤ min (useR true b.1 / 2) (1 / 2) + envRAt true .earth b.1 - 0
  simp [useR, envRAt, envR]
  norm_num

theorem renew_welfare_false_one (s : Fin 2) : renewC.welfare false s (1, false) = 3 / 2 := by
  show min (useR false 1 / 2) (1 / 2) + envRAt false .earth 1 - 0 = 3 / 2
  simp [useR, envRAt, envR]
  norm_num

theorem renew_mattersEnoughGen : MattersEnoughGen renewC 2 (5 / 2) (1 / 3) 1 1 where
  tangents :=
    { a_nonneg := by norm_num
      gen_le := fun n x e hx _ => by
        rw [renew_genWeight, atGen_animal, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
        show chanceA (n, false) * (min (x (n, false)) (1 / 2) + e - 5 / 2) +
            chanceA (n, true) * (min (x (n, true)) (1 / 2) + e - 5 / 2) ≤
          1 * (1 / 3 * (x (n, false) + x (n, true) - ((if Place.earth = Place.earth then 2 + 1 else 2) - 2)) +
            1 * (e - 2))
        simp only [chanceA, ite_true]
        have h0 := hx (n, false)
        have h1 := hx (n, true)
        rcases le_total (x (n, false)) (1 / 2) with ha | ha <;>
          rcases le_total (x (n, true)) (1 / 2) with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]; linarith
        · rw [min_eq_left ha, min_eq_right hb]; linarith
        · rw [min_eq_right ha, min_eq_left hb]; linarith
        · rw [min_eq_right ha, min_eq_right hb]; linarith
      regen_le := fun e _ => by
        show (if Place.earth = Place.earth then e + 1 else e) ≤
          (if Place.earth = Place.earth then 2 + 1 else 2) + 1 * (e - 2)
        simp only [ite_true]
        linarith }
  margin := by norm_num

theorem renew_not_mattersEnough {t a c ρ : ℝ} (ht : t ≤ 5 / 2) (ha : 0 < a) : ¬ MattersEnough renewC 2 t a c ρ :=
  fun hM => absurd (no_regrowth_of_two_gen oneEarthGen_renew renew_present hM ha
    (fun s b => ht.trans (renew_floor s b)) (b := (0, false)) (b' := (0, true)) (by simp) rfl rfl)
    (not_le.2 renew_regrows)

theorem renew_sustain_justified : renewC.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact not_superior_of_floor renew_floor ⟨0, (1, false), by rw [renew_welfare_false_one]; norm_num⟩ hsup
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup

theorem renew_not_forGood : ¬ ProtectsEnvForGood renewC false := by
  refine fun h => h ⟨1, one_pos, fun s => eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  rw [renew_env, renew_env]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  norm_num [envR]

theorem renewable_with_animal :
    OneEarthGen renewC ∧ (2 : ℝ) < renewC.regen .earth 2 ∧
      (∀ t a c ρ : ℝ, t ≤ 5 / 2 → 0 < a → ¬ MattersEnough renewC 2 t a c ρ) ∧
      MattersEnoughGen renewC 2 (5 / 2) (1 / 3) 1 1 ∧ (∀ s b, (5 / 2 : ℝ) ≤ renewC.welfare true s b) ∧
      renewC.Justified true ∧ ProtectsEnvForGood renewC true ∧ renewC.ProtectsEnv true ∧
      ¬ renewC.Justified false :=
  ⟨oneEarthGen_renew, renew_regrows, fun _ _ _ _ ht ha => renew_not_mattersEnough ht ha,
    renew_mattersEnoughGen, renew_floor, renew_sustain_justified,
    justified_protectsEnvForGood_genM oneEarthGen_renew renew_present renew_mattersEnoughGen (Set.mem_univ true)
      renew_floor renew_sustain_justified,
    protectsEnv_of_floor_genM oneEarthGen_renew renew_present renew_mattersEnoughGen (by norm_num) renew_floor,
    fun h => renew_not_forGood (justified_protectsEnvForGood_genM oneEarthGen_renew renew_present
      renew_mattersEnoughGen (Set.mem_univ true) renew_floor h)⟩

end Lex.Environment

namespace Lex.Environment

open Finset Filter
variable {W : World} {C : Contract W}

def NotBelowForGoodAt (C : Contract W) (p : Place) (ê : ℝ) (l : C.Law) : Prop :=
  ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s p n ≤ ê - δ

structure TangentsAt (C : Contract W) (p : Place) (ê t a c ρ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  good_le : ∀ b, W.place b = p → ∀ x e, 0 ≤ x → 0 ≤ e →
    C.good b x e ≤ t + a * (x - (C.regen p ê - ê)) + c * (e - ê)
  regen_le : ∀ e, 0 ≤ e → C.regen p e ≤ C.regen p ê + ρ * (e - ê)

structure MattersEnoughAt (C : Contract W) (p : Place) (ê t a c ρ : ℝ) : Prop where
  tangents : TangentsAt C p ê t a c ρ
  margin : 0 < a * (ρ - 1) + c

theorem MattersEnoughAt.ofEarth {ê t a c ρ : ℝ} (h : MattersEnough C ê t a c ρ) :
    MattersEnoughAt C .earth ê t a c ρ :=
  ⟨⟨h.tangents.a_nonneg, fun b _ x e hx he => h.tangents.good_le b x e hx he, h.tangents.regen_le⟩, h.margin⟩

namespace Line

theorem line_use_nonneg {w : ℕ → ℝ} {B : ℝ} (hw : ∀ n, |w n| ≤ B) (n : ℕ) :
    0 ≤ max (w n) 0 + B - max (w (n + 1)) 0 := by
  have h1 : max (w (n + 1)) 0 ≤ B :=
    max_le ((le_abs_self (w (n + 1))).trans (hw (n + 1))) ((abs_nonneg (w (n + 1))).trans (hw (n + 1)))
  have h2 : 0 ≤ max (w n) 0 := le_max_right _ _
  linarith

def bad3 (s : Fin 3) (b : ℕ) : Prop := b % 3 = s.val

theorem bad3_self (s : Fin 3) : bad3 s s.val := Nat.mod_eq_of_lt s.isLt

theorem not_bad3_succ (s : Fin 3) : ¬ bad3 s (s.val + 1) := by
  unfold bad3
  have := s.isLt
  omega

theorem bad3_mod (b : ℕ) : bad3 ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩ b := rfl

theorem not_bad3_mod_succ (b : ℕ) : ¬ bad3 ⟨(b + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ b := by
  show ¬ b % 3 = (b + 1) % 3
  omega

open Classical in

theorem bad3_sum (b : ℕ) : ∑ _s ∈ (univ : Finset (Fin 3)).filter (fun s => bad3 s b), (1 : ℝ) = 1 := by
  have : (univ : Finset (Fin 3)).filter (fun s => bad3 s b) = {⟨b % 3, Nat.mod_lt _ (by norm_num)⟩} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and, bad3]
    exact eq_comm
  rw [this, Finset.sum_singleton]

noncomputable abbrev lineC (L : Type) (F : Set L) (w : L → Fin 3 → ℕ → ℝ) (B : ℝ)
    (hw : ∀ l s n, |w l s n| ≤ B) : Contract earthWorld :=
  Assemble.assemble L F
    { State := Fin 3, states := univ, bad := bad3, some_bad := fun s => ⟨s.val, bad3_self s⟩
      some_good := fun s => ⟨s.val + 1, trivial, not_bad3_succ s⟩
      bad_possible := fun b _ => ⟨⟨_, bad3_mod b⟩, ⟨_, not_bad3_mod_succ b⟩⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    { welfare := fun l s n => w l s n, suffering := fun l s n => max (-w l s n) 0, share := fun _ _ _ => 0
      good := fun _ x e => x + e, env := fun l s _ n => max (w l s n) 0
      use := fun l s _ n => max (w l s n) 0 + B - max (w l s (n + 1)) 0, regen := fun _ x => x + B
      welfare_eq := fun l s n => by
        show w l s n = 0 + max (w l s n) 0 - max (-w l s n) 0
        rw [zero_add]
        exact (max_zero_sub_max_neg_zero_eq_self _).symm
      good_mono_share := fun _ _ _ _ h => by simpa using h, good_mono_env := fun _ _ _ _ h => by simpa using h
      use_nonneg := fun l s _ n => line_use_nonneg (fun k => hw l s k) n
      env_nonneg := fun _ _ _ _ => le_max_right _ _, regen_mono := fun _ _ _ h => by simpa using h
      budget := fun l s _ n _ _ => by
        simp only [Finset.sum_const_zero]
        exact line_use_nonneg (fun k => hw l s k) n }

theorem lineC_value {L : Type} {F : Set L} {w : L → Fin 3 → ℕ → ℝ} {B : ℝ} {hw : ∀ l s n, |w l s n| ≤ B}
    (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (lineC L F w B hw).value T φ l = ∑ s : Fin 3, ∑ n ∈ range (T + 1), φ (w l s n) := by
  simp only [Contract.value, Environment.upto_earth]
  simp

theorem lineC_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → ℕ → ℝ} {B : ℝ} {hw : ∀ l s n, |w l s n| ≤ B} :
    BadMinority (lineC L F w B hw) := by
  refine ⟨fun b _ => ?_⟩
  have h1 : Contract.pBad (lineC L F w B hw) b = 1 := bad3_sum b
  rw [h1]
  show (2 : ℝ) * 1 < ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  norm_num

end Line

end Lex.Environment
