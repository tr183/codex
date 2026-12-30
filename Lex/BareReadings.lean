import Lex.CoreAPGBridge
import Lex.NatureFreeOrder
import Lex.AlikeReading
import Lex.FiniteLots

open Finset Filter

namespace Lex

namespace BareReadings

open Classical HybridRisk APBridge APBridgeII APCommonFactor Contract

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {K K' : Type*}

structure Meets (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K)
    (R : (C.State → W.Being → ℝ) → (C.State → W.Being → ℝ) → Prop) : Prop where
  refl : ∀ x, R x x
  trans : ∀ x y z, R x y → R y z → R x z
  unanimous : ∀ w w', (∀ s b, w' s b ≤ w s b) → R w w'
  pareto : ∀ w w', (∀ s b, w' s b ≤ w s b) → (∃ s b, w' s b < w s b) → ¬ R w' w
  own : ∀ b, cap b → ∀ w w', OwnPair C b w w' → (∀ s, cmean C κ w s b = cmean C κ w' s b) → R w w'
  shared : ∀ w w', AllOnFactor C cap κ w → AllOnFactor C cap κ w' → (R w w' ↔ Contract.PrefersP C w w')

theorem meets (κ : W.Being → C.State → K) : Meets C cap κ (PrefersF C cap κ) where
  refl := prefersF_isF.1
  trans := prefersF_isF.2.1
  unanimous := fun w w' h => by
    by_cases he : ∃ s b, w' s b < w s b
    · exact (superiorF_of_pareto h he).1
    · push Not at he
      rw [show w = w' from funext fun s => funext fun b => le_antisymm (he s b) (h s b)]
      exact prefersF_refl _
  pareto := fun w w' h he hr => by
    obtain ⟨-, φ, hφ, hlt⟩ := superiorF_of_pareto (cap := cap) (κ := κ) h he
    obtain ⟨T, h1, h2⟩ := (hlt.and hr).exists
    exact absurd (h2 φ hφ) (not_le.2 h1)
  own := prefersF_isF.2.2.1
  shared := prefersF_isF.2.2.2

noncomputable def bet (C : Contract W) (b : W.Being) (s t : C.State) : C.State → W.Being → ℝ :=
  fun x c => if c = b then (if x = s then C.prob t else if x = t then -C.prob s else 0) else 0

theorem bet_other {b c : W.Being} (h : c ≠ b) (s t x : C.State) : bet C b s t x c = 0 := ite_eq_right h

theorem cmean_zero (κ : W.Being → C.State → K) {w : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ x, w x b = 0)
    (s : C.State) : cmean C κ w s b = 0 := by
  rw [cmean_of_const_on (fun x _ => by rw [h, h]), h]

theorem flat_zero (κ : W.Being → C.State → K) : flatF C cap κ (fun _ _ => 0) = fun _ _ => 0 := by
  funext x c
  unfold flatF
  split_ifs
  · exact cmean_zero κ (fun _ => rfl) x
  · rfl

theorem flat_bet {κ : W.Being → C.State → K} {b : W.Being} (hb : cap b) {s t : C.State} (hst : s ≠ t)
    (h : κ b s = κ b t) : flatF C cap κ (bet C b s t) = fun _ _ => 0 := by
  funext x c
  unfold flatF
  by_cases hc : c = b
  · subst hc
    rw [ite_eq_left hb]
    unfold cmean
    rw [div_eq_zero_iff]
    left
    have e : ∀ y ∈ C.states.filter (fun y => κ c y = κ c x), C.prob y * bet C c s t y c =
        (if y = s then C.prob s * C.prob t else 0) + if y = t then -(C.prob s * C.prob t) else 0 := fun y _ => by
      unfold bet
      rw [ite_eq_left rfl]
      by_cases h1 : y = s
      · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hst]; ring
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : y = t
        · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ite_eq_right h2, ite_eq_right h2]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_filter, C.mem_states, true_and, h]
    split_ifs <;> ring
  · split_ifs
    · exact cmean_zero κ (fun y => bet_other hc s t y) x
    · exact bet_other hc s t x

theorem factor_matters {κ : W.Being → C.State → K} {κ' : W.Being → C.State → K'} {b : W.Being} (hb : cap b)
    {s t : C.State} (h : κ b s = κ b t) (h' : κ' b s ≠ κ' b t) :
    PrefersF C cap κ (bet C b s t) (fun _ _ => 0) ∧ PrefersF C cap κ (fun _ _ => 0) (bet C b s t) ∧
      ¬ PrefersF C cap κ' (bet C b s t) (fun _ _ => 0) := by
  have hst : s ≠ t := fun e => h' (by rw [e])
  have hd : flatF C cap κ' (bet C b s t) t b < 0 := by
    unfold flatF
    rw [ite_eq_left hb]
    refine div_neg_of_neg_of_pos ?_ (clsW_pos κ' b t)
    refine Finset.sum_neg' (fun y hy => ?_) ⟨t, Finset.mem_filter.2 ⟨C.mem_states t, rfl⟩, ?_⟩
    · unfold bet
      rw [ite_eq_left rfl]
      split_ifs with h1 h2
      · exact absurd (h1 ▸ (Finset.mem_filter.1 hy).2) h'
      · exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos y).le (neg_nonpos.2 (C.prob_pos s).le)
      · rw [mul_zero]
    · unfold bet
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hst), ite_eq_left rfl]
      exact mul_neg_of_pos_of_neg (C.prob_pos t) (neg_neg_of_pos (C.prob_pos s))
  refine ⟨?_, ?_, ?_⟩
  · rw [prefersF_iff_flat, flat_bet hb hst h, flat_zero]; exact Eventually.of_forall fun _ _ _ => le_rfl
  · rw [prefersF_iff_flat, flat_bet hb hst h, flat_zero]; exact Eventually.of_forall fun _ _ _ => le_rfl
  · rw [prefersF_iff_flat, flat_zero]
    refine post_not_prefers_of_downside (b := b) (w₀ := 0) (fun x c hc => ?_) (fun _ => rfl) hd
    unfold flatF; split_ifs
    · exact cmean_zero κ' (fun y => bet_other hc s t y) x
    · exact bet_other hc s t x

def SameCells (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (κ' : W.Being → C.State → K') : Prop :=
  ∀ b, cap b → ∀ s t, κ b s = κ b t ↔ κ' b s = κ' b t

theorem flatF_congr {κ : W.Being → C.State → K} {κ' : W.Being → C.State → K'} (h : SameCells C cap κ κ')
    (w : C.State → W.Being → ℝ) : flatF C cap κ w = flatF C cap κ' w := by
  funext s b
  unfold flatF
  by_cases hb : cap b
  · rw [ite_eq_left hb, ite_eq_left hb]
    unfold cmean
    rw [Finset.filter_congr fun x _ => h b hb x s]
  · rw [ite_eq_right hb, ite_eq_right hb]

theorem orders_eq_iff (κ : W.Being → C.State → K) (κ' : W.Being → C.State → K') :
    (∀ w w', PrefersF C cap κ w w' ↔ PrefersF C cap κ' w w') ↔ SameCells C cap κ κ' := by
  refine ⟨fun H b hb s t => ⟨fun h => ?_, fun h => ?_⟩, fun h w w' => by
    rw [prefersF_iff_flat, prefersF_iff_flat, flatF_congr h, flatF_congr h]⟩
  · by_contra hn
    obtain ⟨h1, -, h3⟩ := factor_matters hb h hn
    exact h3 ((H _ _).1 h1)
  · by_contra hn
    obtain ⟨h1, -, h3⟩ := factor_matters hb h hn
    exact h3 ((H _ _).2 h1)

theorem post_is_a_factor (w w' : C.State → W.Being → ℝ) :
    PrefersF C cap (fun _ s => s) w w' ↔ Contract.PrefersP C w w' :=
  prefersF_iff_of_onFactor (fun _ _ s s' h => by have h : s = s' := h; rw [h]) fun _ _ s s' h => by
    have h : s = s' := h; rw [h]

theorem symmetric (σ : Equiv.Perm C.State) (hσ : ∀ s a, C.bad (σ s) a ↔ C.bad s a) (b : W.Being) (s t : C.State) :
    (((fun _ _ => ()) : W.Being → C.State → Unit) b (σ s) = ((fun _ _ => ()) : W.Being → C.State → Unit) b (σ t) ↔
      ((fun _ _ => ()) : W.Being → C.State → Unit) b s = ((fun _ _ => ()) : W.Being → C.State → Unit) b t) ∧
    (kG C b (σ s) = kG C b (σ t) ↔ kG C b s = kG C b t) ∧ (σ s = σ t ↔ s = t) := by
  refine ⟨Iff.rfl, ?_, σ.injective.eq_iff⟩
  have e : ∀ x, kG C b (σ x) = kG C b x := fun x => funext fun a => by unfold kG; exact decide_eq_decide.2 (hσ x a)
  rw [e, e]

theorem flat_flat (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) :
    flatF C cap κ (flatF C cap κ w) = flatF C cap κ w := by
  funext s b
  by_cases hb : cap b
  · have e : ∀ x, flatF C cap κ w x b = cmean C κ w x b := fun x => ite_eq_left hb
    rw [show flatF C cap κ (flatF C cap κ w) s b = cmean C κ (flatF C cap κ w) s b from ite_eq_left hb, e]
    rw [cmean_col (v := fun x a => cmean C κ w x a) e, cmean_cmean]
  · show (if cap b then _ else flatF C cap κ w s b) = _
    rw [ite_eq_right hb]

theorem averaged_iff_coarser (κ : W.Being → C.State → K) (κ₀ : W.Being → C.State → K') :
    (∀ w, PrefersF C cap κ w (flatF C cap κ₀ w) ∧ PrefersF C cap κ (flatF C cap κ₀ w) w) ↔
      ∀ b, cap b → ∀ s t, κ₀ b s = κ₀ b t → κ b s = κ b t := by
  constructor
  · intro H b hb s t h
    by_contra hn
    have hst : s ≠ t := fun e => hn (by rw [e])
    have := (H (bet C b s t)).1
    rw [flat_bet hb hst h] at this
    exact (factor_matters hb h hn).2.2 this
  · intro h w
    have e : flatF C cap κ (flatF C cap κ₀ w) = flatF C cap κ w := by
      funext s b
      by_cases hb : cap b
      · rw [show flatF C cap κ (flatF C cap κ₀ w) s b = cmean C κ (flatF C cap κ₀ w) s b from ite_eq_left hb,
          show flatF C cap κ w s b = cmean C κ w s b from ite_eq_left hb,
          cmean_col (v := fun x a => cmean C κ₀ w x a) fun x => show flatF C cap κ₀ w x b = _ from ite_eq_left hb]
        unfold cmean
        congr 1

        let g : C.State → ℝ := fun x => if κ b x = κ b s then 1 else 0
        have hg : ∀ x y, κ₀ b x = κ₀ b y → g x = g y := fun x y hxy => by
          show (if κ b x = κ b s then (1 : ℝ) else 0) = if κ b y = κ b s then 1 else 0
          rw [h b hb x y hxy]
        have h1 := tower (C := C) κ₀ b fun x => g x * w x b
        have h2 : ∀ x ∈ C.states, C.prob x * (clsS C κ₀ b (fun y => g y * w y b) x / clsW C κ₀ b x) =
            C.prob x * (g x * (clsS C κ₀ b (fun y => w y b) x / clsW C κ₀ b x)) := fun x _ => by
          have : clsS C κ₀ b (fun y => g y * w y b) x = g x * clsS C κ₀ b (fun y => w y b) x := by
            unfold clsS
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            show C.prob y * (g y * w y b) = g x * (C.prob y * w y b)
            rw [hg y x (Finset.mem_filter.1 hy).2]; ring
          rw [this]; ring
        rw [Finset.sum_congr rfl h2] at h1
        rw [Finset.sum_filter, Finset.sum_filter]
        refine (Finset.sum_congr rfl fun x _ => ?_).trans (h1.trans (Finset.sum_congr rfl fun x _ => ?_))
        · show _ = C.prob x * ((if κ b x = κ b s then (1 : ℝ) else 0) * _)
          split_ifs
          · rw [one_mul]; rfl
          · ring
        · show C.prob x * ((if κ b x = κ b s then (1 : ℝ) else 0) * _) = _
          split_ifs <;> ring
      · show (if cap b then _ else flatF C cap κ₀ w s b) = if cap b then _ else w s b
        rw [ite_eq_right hb, ite_eq_right hb]
        exact ite_eq_right hb
    constructor <;> rw [prefersF_iff_flat, e] <;> exact Eventually.of_forall fun _ _ _ => le_rfl

theorem select_iff (κ : W.Being → C.State → K) (κ₀ : W.Being → C.State → K') :
    ((∀ w w', AllOnFactor C cap κ₀ w → AllOnFactor C cap κ₀ w' → (PrefersF C cap κ w w' ↔ Contract.PrefersP C w w')) ∧
      ∀ w, PrefersF C cap κ w (flatF C cap κ₀ w) ∧ PrefersF C cap κ (flatF C cap κ₀ w) w) ↔ SameCells C cap κ κ₀ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine (orders_eq_iff κ κ₀).1 fun w w' => ?_
    rw [prefersF_iff_flat (κ := κ₀), ← h1 _ _ (allOnFactor_flatF w) (allOnFactor_flatF w')]
    exact ⟨fun h => prefersF_trans (h2 w).2 (prefersF_trans h (h2 w').1),
      fun h => prefersF_trans (h2 w).1 (prefersF_trans h (h2 w').2)⟩
  · intro h
    have H := (orders_eq_iff (cap := cap) κ κ₀).2 h
    refine ⟨fun w w' hw hw' => (H w w').trans (prefersF_iff_of_onFactor hw hw'), fun w => ?_⟩
    rw [H, H]
    constructor <;> rw [prefersF_iff_flat, flat_flat] <;> exact Eventually.of_forall fun _ _ _ => le_rfl

theorem value_cap_lt {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} (hb : cap b) {s x : C.State}
    (hx : κ b x = κ b s) {k : ℝ} (h1 : w x b < k) (h2 : k ≤ cmean C κ w s b) {T : ℕ} (hT : W.gen b ≤ T) :
    Contract.valueP C T (fun y => min y k) w < Contract.valueP C T (fun y => min y k) (flatF C cap κ w) := by
  rw [← valueF_eq_flat, VeilRobust.valueP_eq_beings]
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (post_le_posF (chooser_min k) w c) (C.chance_pos c).le)
    ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b)⟩
  unfold posF
  rw [ite_eq_left hb, ← tower κ b (fun y => min (w y b) k)]
  refine Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos y).le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left ?_ (C.prob_pos s)⟩
  · rw [cmean_eq_cls]; exact jensen_cls (chooser_min k) κ b (fun y => w y b) y
  · show _ < min (cmean C κ w s b) k
    rw [min_eq_right h2, div_lt_iff₀ (clsW_pos κ b s)]
    unfold clsS clsW
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x, Finset.mem_filter.2 ⟨C.mem_states x, hx⟩, ?_⟩
    · rw [mul_comm k]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (C.prob_pos y).le
    · show C.prob x * min (w x b) k < k * C.prob x
      rw [mul_comm k, min_eq_left h1.le]; exact mul_lt_mul_of_pos_left h1 (C.prob_pos x)

theorem exists_below {κ : W.Being → C.State → K} {w : C.State → W.Being → ℝ} {b : W.Being} (h : ¬ OnFactor C κ w b) :
    ∃ s x, κ b x = κ b s ∧ w x b < cmean C κ w s b := by
  by_contra hn
  push Not at hn
  refine h fun s s' hs => ?_
  have key : ∀ s, w s b = cmean C κ w s b := fun s => by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hn s s rfl)
    have h1 : ∑ y ∈ C.states.filter (fun y => κ b y = κ b s), C.prob y * cmean C κ w s b <
        ∑ y ∈ C.states.filter (fun y => κ b y = κ b s), C.prob y * w y b :=
      Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (hn s y (Finset.mem_filter.1 hy).2) (C.prob_pos y).le)
        ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩
    rw [← Finset.sum_mul] at h1
    have h2 : cmean C κ w s b * ∑ y ∈ C.states.filter (fun y => κ b y = κ b s), C.prob y =
        ∑ y ∈ C.states.filter (fun y => κ b y = κ b s), C.prob y * w y b :=
      div_mul_cancel₀ _ (clsW_pos κ b s).ne'
    linarith
  rw [key s, key s', cmean_congr hs]

theorem beaten_iff (κ : W.Being → C.State → K) (w' : C.State → W.Being → ℝ) :
    (∀ w, Contract.SuperiorP C w w' → SuperiorF C cap κ w w') ↔ AllOnFactor C cap κ w' := by
  refine ⟨fun H => ?_, fun h w hw => superiorF_of_superiorP_onFactor h hw⟩
  by_contra hn
  unfold AllOnFactor at hn
  push Not at hn
  obtain ⟨b, hb, hnb⟩ := hn
  obtain ⟨s, x, hx, hlt⟩ := exists_below hnb
  have hs : Contract.SuperiorP C (flatF C cap κ w') w' :=
    ⟨Eventually.of_forall fun T φ hφ => by rw [← valueF_eq_flat]; exact post_le_valueF hφ T w', _,
      chooser_min (cmean C κ w' s b), (eventually_ge_atTop (W.gen b)).mono fun T hT => value_cap_lt hb hx hlt le_rfl hT⟩
  obtain ⟨-, φ, -, hev⟩ := H _ hs
  obtain ⟨T, hT⟩ := hev.exists
  rw [valueF_eq_flat, valueF_eq_flat, flat_flat] at hT
  exact lt_irrefl _ hT

theorem winner_iff (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) :
    (∀ w', SuperiorF C cap κ w w' → Contract.SuperiorP C w w') ↔ AllOnFactor C cap κ w := by
  constructor
  swap
  · rintro h w' ⟨h1, φ, hφ, h2⟩
    refine ⟨h1.mono fun T hT ψ hψ => ?_, φ, hφ, h2.mono fun T hT => ?_⟩
    · have := hT ψ hψ; rw [valueF_of_onFactor h] at this; exact (post_le_valueF hψ T w').trans this
    · rw [valueF_of_onFactor h] at hT; exact (post_le_valueF hφ T w').trans_lt hT
  intro H
  by_contra hn
  unfold AllOnFactor at hn
  push Not at hn
  obtain ⟨b, hb, hnb⟩ := hn
  obtain ⟨s, x, hx, hlt⟩ := exists_below hnb
  let k : ℝ := (w x b + cmean C κ w s b) / 2
  have hk1 : w x b < k := by show w x b < (w x b + cmean C κ w s b) / 2; linarith
  have hk2 : k < cmean C κ w s b := by show (w x b + cmean C κ w s b) / 2 < _; linarith

  let w' : C.State → W.Being → ℝ := fun y c => if c = b ∧ κ b y = κ b s then k else flatF C cap κ w y c
  have hfl : ∀ y, κ b y = κ b s → flatF C cap κ w y b = cmean C κ w s b := fun y hy => by
    show (if cap b then _ else _) = _
    rw [ite_eq_left hb]; exact cmean_congr hy
  have hle : ∀ y c, w' y c ≤ flatF C cap κ w y c := fun y c => by
    show (if c = b ∧ κ b y = κ b s then k else flatF C cap κ w y c) ≤ _
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h; rw [hfl y h]; exact hk2.le
    · exact le_rfl
  have hstr : w' s b < flatF C cap κ w s b := by
    show (if b = b ∧ κ b s = κ b s then k else _) < _
    rw [ite_eq_left ⟨rfl, rfl⟩, hfl s rfl]; exact hk2
  have hp := superiorF_of_pareto (cap := cap) (κ := κ) hle ⟨s, b, hstr⟩
  have hw : SuperiorF C cap κ w w' := by
    have e : ∀ T φ, valueF C cap κ T φ (flatF C cap κ w) = valueF C cap κ T φ w := fun T φ => by
      rw [valueF_eq_flat, valueF_eq_flat, flat_flat]
    unfold SuperiorF PrefersF at hp ⊢
    simp only [e] at hp
    exact hp
  obtain ⟨h1, -⟩ := H w' hw
  obtain ⟨T, hT, hge⟩ := (h1.and (eventually_ge_atTop (W.gen b))).exists
  have h3 := hT _ (chooser_min k)
  have e : Contract.valueP C T (fun y => min y k) w' = Contract.valueP C T (fun y => min y k) (flatF C cap κ w) := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    show min (if c = b ∧ κ b y = κ b s then k else flatF C cap κ w y c) k = _
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      show _ = min (flatF C cap κ w y c) k
      rw [hfl y h, min_self, min_eq_right hk2.le]
    · rfl
  rw [e] at h3
  exact absurd (value_cap_lt hb hx hk1 hk2.le hge) (not_lt.2 h3)

noncomputable def lift (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : ℝ := valueF C cap κ T φ w - Contract.valueP C T φ w

theorem lift_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (κ : W.Being → C.State → K) (T : ℕ) (w : C.State → W.Being → ℝ) :
    0 ≤ lift C cap κ T φ w := sub_nonneg.2 (post_le_valueF hφ T w)

theorem prefersF_iff_margin (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) :
    PrefersF C cap κ w w' ↔ ∀ᶠ T in atTop, ∀ k : ℝ, lift C cap κ T (fun y => min y k) w' -
      lift C cap κ T (fun y => min y k) w ≤
        Contract.valueP C T (fun y => min y k) w - Contract.valueP C T (fun y => min y k) w' := by
  rw [prefersF_iff_flat]
  refine eventually_congr (Eventually.of_forall fun T => ?_)
  have key : ∀ (φ : ℝ → ℝ) (v : C.State → W.Being → ℝ), Contract.valueP C T φ v =
      ∑ i ∈ C.states ×ˢ W.upto T, (C.prob i.1 * C.chance i.2) * φ (v i.1 i.2) := fun φ v => by
    rw [Finset.sum_product]; rfl
  have h1 : (∀ φ, Chooser φ → Contract.valueP C T φ (flatF C cap κ w') ≤ Contract.valueP C T φ (flatF C cap κ w)) ↔
      ∀ k : ℝ, Contract.valueP C T (fun y => min y k) (flatF C cap κ w') ≤
        Contract.valueP C T (fun y => min y k) (flatF C cap κ w) := by
    simp only [key]
    exact FiniteLots.weak_iff_caps
  rw [h1]
  refine forall_congr' fun k => ?_
  unfold lift
  rw [valueF_eq_flat, valueF_eq_flat]
  constructor <;> intro h <;> linarith

theorem superiorF_iff_margin (κ : W.Being → C.State → K) (w w' : C.State → W.Being → ℝ) :
    SuperiorF C cap κ w w' ↔ PrefersF C cap κ w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop,
      lift C cap κ T φ w' - lift C cap κ T φ w < Contract.valueP C T φ w - Contract.valueP C T φ w' := by
  refine and_congr_right fun _ => exists_congr fun φ => and_congr_right fun _ => eventually_congr
    (Eventually.of_forall fun T => ?_)
  unfold lift
  constructor <;> intro h <;> linarith

def Touched (C : Contract W) (cap : W.Being → Prop) (F : Set C.Law) : Prop :=
  ∀ b, cap b → (∀ l ∈ F, ConductOnly C (C.welfare l) b ∧ ConductOnly C (C.suffering l) b) ∨
    ∀ l ∈ F, ∀ l' ∈ F, ∀ s, C.welfare l s b = C.welfare l' s b ∧ C.suffering l s b = C.suffering l' s b

theorem Touched.welfare {F : Set C.Law} (h : Touched C cap F) {l l' : C.Law} (hl : l ∈ F) (hl' : l' ∈ F) :
    NoOwnRiskF C cap (kG C) (C.welfare l) (C.welfare l') := fun b hb => (h b hb).elim
  (fun h => .inr ⟨onFactorG_of_conduct (h l hl).1, onFactorG_of_conduct (h l' hl').1⟩) fun h => .inl fun s => (h l hl l' hl' s).1

theorem Touched.suffering {F : Set C.Law} (h : Touched C cap F) {l l' : C.Law} (hl : l ∈ F) (hl' : l' ∈ F) :
    NoOwnRiskF C cap (kG C) (negS C l) (negS C l') := fun b hb => (h b hb).elim
  (fun h => .inr ⟨onFactorG_of_conduct fun s s' e => congrArg Neg.neg ((h l hl).2 s s' e),
    onFactorG_of_conduct fun s s' e => congrArg Neg.neg ((h l' hl').2 s s' e)⟩)
  fun h => .inl fun s => congrArg Neg.neg (h l hl l' hl' s).2

theorem justified_eq (h : Touched C cap C.feasible) (l : C.Law) : C.JustifiedAPG cap l ↔ C.Justified l := by
  rw [CoreAPGBridge.justifiedAPG_iff_justifiedF]
  constructor
  · intro hj
    exact (justified_iff_justifiedF fun l' hl' => h.welfare hl' hj.1).2 hj
  · intro hj
    exact (justified_iff_justifiedF fun l' hl' => h.welfare hl' hj.1).1 hj

theorem order_eq {S : Set C.Law} (h : Touched C cap S)
    (hr : ∀ l ∈ S, RightsTestR C (C.apgProfile cap) l → RightsTest C l)
    (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C (C.apgProfile cap) S compt t = OrderOfDecision C id S compt t := by
  unfold OrderOfDecision odTests
  refine NatureFreeOrder.undom_first_third_congr (fun l hl => ?_) fun l hl => ⟨hr l hl, RightsTest.toR⟩
  unfold SufferingTest ExcusedV
  refine forall₂_congr fun l' hl' => ?_
  have h1 := superiorF_iff (h.suffering hl' hl)
  have h2 := prefersF_iff (h.welfare hl hl')
  have e1 : Contract.SuperiorP C (C.apgProfile cap (negS C l')) (C.apgProfile cap (negS C l)) ↔
      SuperiorF C cap (kG C) (negS C l') (negS C l) := by
    unfold SuperiorF Contract.SuperiorP PrefersF Contract.PrefersP
    simp only [valueF_eq_flat]; rfl
  have e2 : Contract.PrefersP C (C.apgProfile cap (C.welfare l)) (C.apgProfile cap (C.welfare l')) ↔
      PrefersF C cap (kG C) (C.welfare l) (C.welfare l') := prefersF_iff_flat.symm
  exact imp_congr (e1.trans h1) (e2.trans h2)

noncomputable abbrev four : Contract Checks.TwoOffices.world :=
  AlikeReading.mk4 (fun _ _ _ => 0) (fun _ _ _ => le_rfl) fun _ _ => True

def flood (s : Fin 4) : Prop := s = 1 ∨ s = 3

instance : DecidablePred flood := fun s => inferInstanceAs (Decidable (s = 1 ∨ s = 3))

def struck : Fin 4 → Fin 5 → ℝ := fun s b => if b = 0 then (if flood s then -4 else 0) else 0

def sure : Fin 4 → Fin 5 → ℝ := fun _ b => if b = 0 then -2 else 0

noncomputable def placeκ : Fin 5 → Fin 4 → (Fin 5 → Bool) × Bool := fun b s => (kG four b s, decide (flood s))

theorem mean_struck (s : Fin 4) : cmean four (kG four) struck s (0 : Fin 5) = -2 := by
  refine (CoreAPGBridge.conductPart_eq_cmean (C := four) struck s (0 : Fin 5)).symm.trans ?_
  refine (AlikeReading.conductPart_mk4 struck s 0).trans ?_
  have e : ∀ x, struck x 0 = if flood x then -4 else 0 := fun x => ite_eq_left rfl
  rw [e, e, e, e]
  split_ifs <;> simp_all [flood] <;> norm_num

theorem own : OwnPair four (0 : Fin 5) struck sure := fun s a ha => by
  show (if a = 0 then _ else (0 : ℝ)) = if a = 0 then _ else 0
  rw [ite_eq_right ha, ite_eq_right ha]

theorem down : struck 1 0 < -2 := by
  show (if (0 : Fin 5) = 0 then (if flood 1 then (-4 : ℝ) else 0) else 0) < -2
  rw [ite_eq_left rfl, ite_eq_left (show flood 1 from .inl rfl)]; norm_num

theorem place :
    (PrefersF four (fun _ => True) (kG four) struck sure ∧ PrefersF four (fun _ => True) (kG four) sure struck) ∧
      ¬ PrefersF four (fun _ => True) placeκ struck sure := by
  have hs : ∀ s, cmean four (kG four) sure s (0 : Fin 5) = -2 := fun s =>
    (cmean_of_const_on (C := four) (κ := kG four) (w := sure) (b := (0 : Fin 5)) (s := s) fun _ _ => rfl).trans
      (ite_eq_left rfl)
  have K1 := (prefersF_isF (C := four) (cap := fun _ => True) (κ := kG four)).2.2.1 (0 : Fin 5) trivial
  refine ⟨⟨K1 _ _ own fun s => (mean_struck s).trans (hs s).symm,
    K1 _ _ own.symm fun s => (hs s).trans (mean_struck s).symm⟩, ?_⟩
  have on1 : AllOnFactor four (fun _ => True) placeκ struck := fun b _ s s' h => by
    have h3 : flood s ↔ flood s' := decide_eq_decide.1 (congrArg Prod.snd h)
    unfold struck
    simp only [h3]
  have on2 : AllOnFactor four (fun _ => True) placeκ sure := fun b _ s s' _ => rfl
  rw [prefersF_iff_of_onFactor on1 on2]
  exact post_not_prefers_of_downside (C := four) (b := (0 : Fin 5)) (w₀ := -2) (s₀ := (1 : Fin 4)) own (fun _ => rfl) down

example : ∃ w, Contract.SuperiorP four w struck ∧ ¬ SuperiorF four (fun _ => True) (kG four) w struck := by
  by_contra hn
  push Not at hn
  have h := (beaten_iff (C := four) (cap := fun _ => True) (kG four) struck).1 hn (0 : Fin 5) trivial
  have h1 := (cmean_of_onFactor h (1 : Fin 4)).symm.trans (mean_struck 1)
  have h2 := down
  rw [show struck 1 0 = -2 from h1] at h2
  exact lt_irrefl _ h2

example : ∃ w', SuperiorF four (fun _ => True) (kG four) struck w' ∧ ¬ Contract.SuperiorP four struck w' := by
  by_contra hn
  push Not at hn
  have h := (winner_iff (C := four) (cap := fun _ => True) (kG four) struck).1 hn (0 : Fin 5) trivial
  have h1 := (cmean_of_onFactor h (1 : Fin 4)).symm.trans (mean_struck 1)
  have h2 := down
  rw [show struck 1 0 = -2 from h1] at h2
  exact lt_irrefl _ h2

example (compt : four.State → (Checks.TwoOffices.world).Being → Prop) (t : ℝ) :
    OrderOfDecision four (four.apgProfile fun _ => True) Set.univ compt t = OrderOfDecision four id Set.univ compt t :=
  order_eq (fun _ _ => .inl fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ _ _ _ _ _ _ => iff_of_true trivial trivial) compt t

end BareReadings

end Lex
