import Lex.AboveOne
import Lex.CostBand
import Lex.AveragedRelief
import Lex.FiniteLots
import Lex.Worlds
import Lex.CrimPairs
import Lex.WithheldPower

namespace Lex.FinesProducersAndCharges

open Finset Filter Contract FiniteLots

section Fine

variable {W : World} {C : Contract W} {fine confine : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem fine_alone (hF : FreedomTest C compt fine) (hR : AlikeReading.RightsTestR C A confine → AlikeReading.RightsTestR C A fine)
    (hs : SuperiorP C (A (negS C fine)) (A (negS C confine))) (hf : Floor C t confine → Floor C t fine)
    (hn : ¬ PrefersP C (A (C.welfare confine)) (A (C.welfare fine))) :
    OrderOfDecision C A {fine, confine} compt t = {fine} := by
  have sa : SufferingTest C A {fine, confine} fine := AveragedRelief.suff_pass (CrossingLottery.superiorP_asymm hs)
  have sb : ¬ SufferingTest C A {fine, confine} confine := fun h => hn (h fine (Or.inl rfl) hs)
  refine CrimPairs.od_eq_left (WithheldPower.mem_od_pair_four.2 (Or.inr ⟨fun _ => sa, fun _ => hF, hR, hf⟩)) fun h => ?_
  rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
  · exact sb h.1
  · exact h.2 hF
  · exact h.2 (hR h.1)
  · exact h.2 (hf h.1)
  · exact sb (h.1 sa)

end Fine

namespace Refusal

noncomputable def lv (q : ℝ) (l : Bool) (s b : Fin 10) : ℝ :=
  if b = 0 then (if l then 2 - q else -1) else if b = 1 then (if l = true ∧ s = 0 then -1 / 2 else 7 / 2)
  else if l = true ∧ s = 0 then 1 else 2

noncomputable abbrev duty (q : ℝ) : Contract (Worlds.pers 10 (fun _ => .human) fun _ => by decide) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit (lv q) (fun _ _ _ => ()) fun l b => b = 0 → l = true

theorem negS_eq (q : ℝ) (l : Bool) : negS (duty q) l = fun s b => min (lv q l s b) 0 := by
  funext s b
  change -max (-(lv q l s b)) 0 = _
  rw [← min_neg_neg, neg_neg, neg_zero]

theorem valueP_eq (q : ℝ) (T : ℕ) (φ : ℝ → ℝ) (v : Fin 10 → Fin 10 → ℝ) :
    valueP (duty q) T φ v = ∑ s : Fin 10, ∑ b : Fin 10, φ (v s b) := by
  unfold Contract.valueP
  simp only [Worlds.upto_pers]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    rw [one_mul, one_mul]

theorem fine_free_of_cost (compt) (t : ℝ) : OrderOfDecision (duty 0) id {true, false} compt t = {true} := by
  have e : ∀ (φ : ℝ → ℝ), (∑ s : Fin 10, ∑ b : Fin 10, φ (min (lv 0 true s b) 0) = φ (-1 / 2) + 99 * φ 0) ∧
      ∑ s : Fin 10, ∑ b : Fin 10, φ (min (lv 0 false s b) 0) = 10 * φ (-1) + 90 * φ 0 := fun φ => by
    constructor <;> simp [lv, Fin.sum_univ_succ] <;> norm_num <;> ring
  refine fine_alone (C := duty 0) (freedomTest_of_free _ fun _ _ _ => rfl)
    (fun _ => rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl) ?_ ?_ ?_
  · change SuperiorP (duty 0) (negS (duty 0) true) (negS (duty 0) false)
    rw [negS_eq, negS_eq]
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [valueP_eq, valueP_eq, (e φ).1, (e φ).2]
      have h1 := hφ.1 (by norm_num : (-1 : ℝ) ≤ -1 / 2)
      have h2 := hφ.1 (by norm_num : (-1 : ℝ) ≤ 0)
      linarith
    · rw [valueP_eq, valueP_eq, (e id).1, (e id).2]; norm_num
  · intro hf
    have h0 : t ≤ -1 := hf (0 : Fin 10) (0 : Fin 10)
    intro s b
    change t ≤ lv 0 true s b
    unfold lv
    split_ifs <;> simp_all <;> linarith
  · intro hp
    obtain ⟨T, hT⟩ := hp.exists
    have := hT id chooser_id
    change valueP (duty 0) T id (lv 0 true) ≤ valueP (duty 0) T id (lv 0 false) at this
    rw [valueP_eq, valueP_eq] at this
    simp [lv, Fin.sum_univ_succ] at this
    norm_num at this

theorem fine_that_hurts : (duty 3).Superior false true ∧ ¬ (duty 3).Justified true ∧
    ¬ SuperiorP (duty 3) (negS (duty 3) true) (negS (duty 3) false) := by
  have le : ∀ s b : Fin 10, lv 3 true s b ≤ lv 3 false s b := fun s b => by
    unfold lv; split_ifs <;> simp_all <;> norm_num
  have hs : (duty 3).Superior false true := superiorP_of_le le ⟨(0 : Fin 10), (1 : Fin 10), by
    change lv 3 true 0 1 < lv 3 false 0 1; norm_num [lv]⟩
  refine ⟨hs, fun h => h.2 false (Set.mem_univ _) hs, ?_⟩
  rw [negS_eq, negS_eq]
  rintro ⟨-, φ, hφ, h⟩
  obtain ⟨T, hT⟩ := h.exists
  rw [valueP_eq, valueP_eq] at hT
  exact absurd hT (not_lt.2 (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => hφ.1 (min_le_min_right 0 (le s b))))

end Refusal

section Producers

variable {p g H1 H2 : ℝ}

def chance (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def one (g H1 : ℝ) (b : Bool) : ℝ := if b then g - H1 else g

def several (H2 : ℝ) (b : Bool) : ℝ := if b then -H2 else 0

theorem chance_nonneg (h0 : 0 < p) (h1 : p < 1) : ∀ b ∈ (univ : Finset Bool), 0 ≤ chance p b := fun b _ => by
  cases b <;> simp [chance] <;> linarith

theorem one_iff_nonneg (h0 : 0 < p) (h1 : p < 1) (hH : 0 ≤ H2) (he : 0 ≤ H1 - H2) :
    Weak univ (chance p) (one g H1) (several H2) ↔ H1 - H2 ≤ g := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := h _ (chooser_min (-H2))
    simp only [Fintype.sum_bool, chance, one, several, ite_true, Bool.false_eq_true, ite_false, min_self,
      min_eq_right (by linarith : -H2 ≤ 0), min_eq_left (by linarith : g - H1 ≤ -H2)] at this
    have h2 := mul_le_mul_of_nonneg_left (min_le_right g (-H2)) (by linarith : (0 : ℝ) ≤ 1 - p)
    nlinarith [mul_pos h0 (by linarith : 0 < -H2 - (g - H1))]
  · intro h φ hφ
    refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hφ.1 ?_) (chance_nonneg h0 h1 b hb)
    cases b <;> simp [one, several] <;> linarith

theorem one_iff_neg (h0 : 0 < p) (h1 : p < 1) (hH : 0 ≤ H1) (he : H1 - H2 < 0) :
    Weak univ (chance p) (one g H1) (several H2) ↔ p * (H1 - H2) ≤ g := by
  constructor
  · intro h
    have := h.mean
    simp only [Fintype.sum_bool, chance, one, several, ite_true, Bool.false_eq_true, ite_false] at this
    nlinarith
  · intro h
    refine (weak_and_sup_or_same (chance_nonneg h0 h1) (fun i _ j _ hij => ?_) ?_).1
    · cases i <;> cases j <;> simp [one, several] at hij ⊢ <;> linarith
    · simp only [Fintype.sum_bool, chance, one, several, ite_true, Bool.false_eq_true, ite_false]
      nlinarith

theorem several_iff_nonneg (h0 : 0 < p) (h1 : p < 1) (hH : 0 ≤ H2) (he : 0 ≤ H1 - H2) :
    Weak univ (chance p) (several H2) (one g H1) ↔ g ≤ p * (H1 - H2) := by
  constructor
  · intro h
    have := h.mean
    simp only [Fintype.sum_bool, chance, one, several, ite_true, Bool.false_eq_true, ite_false] at this
    nlinarith
  · intro h
    refine (weak_and_sup_or_same (chance_nonneg h0 h1) (fun i _ j _ hij => ?_) ?_).1
    · cases i <;> cases j <;> simp [one, several] at hij ⊢ <;> linarith
    · simp only [Fintype.sum_bool, chance, one, several, ite_true, Bool.false_eq_true, ite_false]
      nlinarith

theorem several_iff_neg (h0 : 0 < p) (h1 : p < 1) (hH : 0 ≤ H1) (he : H1 - H2 < 0) :
    Weak univ (chance p) (several H2) (one g H1) ↔ g ≤ H1 - H2 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := h _ (chooser_min (g - H1))
    simp only [Fintype.sum_bool, chance, one, several, ite_true, Bool.false_eq_true, ite_false, min_self,
      min_eq_right (by linarith : g - H1 ≤ g), min_eq_left (by linarith : -H2 ≤ g - H1)] at this
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 (g - H1)) (by linarith : (0 : ℝ) ≤ 1 - p)
    nlinarith [mul_pos h0 (by linarith : 0 < g - H1 - -H2)]
  · intro h φ hφ
    refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hφ.1 ?_) (chance_nonneg h0 h1 b hb)
    cases b <;> simp [one, several] <;> linarith

theorem value_of_bad {W : World} {C : Contract W} {B : C.State → W.Being → Prop} [∀ s b, Decidable (B s b)] {u : C.State → W.Being → ℝ}
    {x y : ℝ} (hu : ∀ s b, u s b = if B s b then x else y)
    (hB : ∀ b, ∑ s ∈ C.states, (if B s b then C.prob s else 0) = p * ∑ s ∈ C.states, C.prob s) (T : ℕ) (φ : ℝ → ℝ) :
    valueP C T φ u = ((∑ b ∈ W.upto T, C.chance b) * ∑ s ∈ C.states, C.prob s) * (p * φ x + (1 - p) * φ y) := by
  unfold Contract.valueP
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ s ∈ C.states, C.prob s * C.chance b * φ (u s b) =
      C.chance b * ((if B s b then C.prob s else 0) * (φ x - φ y) + C.prob s * φ y) := fun s _ => by
    rw [hu]; split_ifs <;> ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hB]
  ring

theorem producers_onLots {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ} {B1 : C.State → Prop} {B2 : C.State → W.Being → Prop}
    (b₀ : W.Being) (s₀ : C.State) (hu : ∀ s b, (B1 s → u s b = g - H1) ∧ (¬ B1 s → u s b = g))
    (hv : ∀ s b, (B2 s b → v s b = -H2) ∧ (¬ B2 s b → v s b = 0))
    (h1 : ∑ s ∈ C.states, (open Classical in if B1 s then C.prob s else 0) = p * ∑ s ∈ C.states, C.prob s)
    (h2 : ∀ b, ∑ s ∈ C.states, (open Classical in if B2 s b then C.prob s else 0) = p * ∑ s ∈ C.states, C.prob s) :
    OnLots C u v univ (chance p) (one g H1) (several H2) := by
  classical
  refine ⟨fun T => (∑ b ∈ W.upto T, C.chance b) * ∑ s ∈ C.states, C.prob s, fun _ _ => 0,
    eventually_atTop.2 ⟨W.gen b₀, fun T hT => ⟨mul_pos ?_ ?_, fun φ => ⟨?_, ?_⟩⟩⟩⟩
  · exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b₀, W.mem_upto.2 hT⟩
  · exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  · rw [value_of_bad (p := p) (B := fun s _ => B1 s) (x := g - H1) (y := g)
      (fun s b => by split_ifs with h; exacts [(hu s b).1 h, (hu s b).2 h]) (fun _ => by convert h1)]
    simp only [Fintype.sum_bool, chance, one, ite_true, Bool.false_eq_true, ite_false]; ring
  · rw [value_of_bad (p := p) (B := B2) (x := -H2) (y := 0)
      (fun s b => by split_ifs with h; exacts [(hv s b).1 h, (hv s b).2 h]) (fun b => by convert h2 b)]
    simp only [Fintype.sum_bool, chance, several, ite_true, Bool.false_eq_true, ite_false]; ring

end Producers

namespace Several

def lv (l : Bool) (s _b : Fin 4) : ℝ := if l then ![-3, -3, 0, 0] s else ![-4, -2, -2, 0] s

noncomputable abbrev market : Contract (Worlds.pers 4 (fun _ => .human) fun _ => by decide) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit lv (fun _ _ _ => ()) fun _ _ => True

theorem harmed_by_two : (0 : ℝ) ≤ 1 / 2 * (3 - 2) ∧ ¬ market.Prefers false true := by
  refine ⟨by norm_num, fun h => ?_⟩
  obtain ⟨T, hT⟩ := h.exists
  have := hT id chooser_id
  change market.value T id true ≤ market.value T id false at this
  rw [Worlds.mkPersOneBad_value, Worlds.mkPersOneBad_value] at this
  simp [lv, Fin.sum_univ_four] at this
  norm_num at this

end Several

section Charge

variable {β h x lam : ℝ}

noncomputable def usersGain (β h x e : ℝ) : ℝ := (β - (h + x - e)) ^ 2 / 2 - (β - (h + x)) ^ 2 / 2

def publicLoss (β h x e : ℝ) : ℝ := x * (β - (h + x)) - (x - e) * (β - (h + x - e))

theorem nearer_iff (hx : 0 < x) (hl : 1 ≤ lam) :
    (∃ e, 0 < e ∧ e ≤ x ∧ LambdaRatios.Passes lam (usersGain β h x e) (publicLoss β h x e)) ↔
      β - h ≤ 2 * x ∨ lam < 1 + x / (β - h - 2 * x) := by
  have key : ∀ e, 0 < e → (LambdaRatios.Passes lam (usersGain β h x e) (publicLoss β h x e) ↔
      (lam - 1) * (β - h - 2 * x) + (lam - 1 / 2) * e < x) := fun e he => by
    unfold LambdaRatios.Passes
    have : usersGain β h x e - lam * publicLoss β h x e = e * (x - ((lam - 1) * (β - h - 2 * x) + (lam - 1 / 2) * e)) := by
      unfold usersGain publicLoss; ring
    rw [← sub_pos, this, mul_pos_iff_of_pos_left he, sub_pos]
  have lim : (∃ e, 0 < e ∧ e ≤ x ∧ LambdaRatios.Passes lam (usersGain β h x e) (publicLoss β h x e)) ↔
      (lam - 1) * (β - h - 2 * x) < x := by
    constructor
    · rintro ⟨e, he, -, hp⟩
      have := (key e he).1 hp
      nlinarith [mul_pos (by linarith : 0 < lam - 1 / 2) he]
    · intro hlt
      set d := x - (lam - 1) * (β - h - 2 * x) with hd
      have hd0 : 0 < d := sub_pos.2 hlt
      have hle : 0 < 2 * lam := by linarith
      have hq : 0 < d / (2 * lam) := div_pos hd0 hle
      refine ⟨min x (d / (2 * lam)), lt_min hx hq, min_le_left _ _, (key _ (lt_min hx hq)).2 ?_⟩
      have h1 : (lam - 1 / 2) * min x (d / (2 * lam)) ≤ (lam - 1 / 2) * (d / (2 * lam)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      have h2 : (lam - 1 / 2) * (d / (2 * lam)) < d := by
        rw [← mul_div_assoc, div_lt_iff₀ hle]; nlinarith
      linarith
  rw [lim]
  rcases le_or_gt (β - h) (2 * x) with hc | hc
  · refine iff_of_true ?_ (Or.inl hc)
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ 2 * x - (β - h))]
  · have hp : 0 < β - h - 2 * x := by linarith
    rw [← lt_div_iff₀ hp]
    constructor
    · intro h; exact Or.inr (by linarith)
    · rintro (h | h)
      · exact absurd h (not_le.2 hc)
      · linarith

theorem every_cost_iff (hx : 0 < x) :
    (∀ lam, CostBand.Wide lam → ∃ e, 0 < e ∧ e ≤ x ∧ LambdaRatios.Passes lam (usersGain β h x e) (publicLoss β h x e)) ↔
      3 * (β - h) / 7 < x := by
  constructor
  · intro H
    rcases (nearer_iff hx (by norm_num)).1 (H 4 ⟨by norm_num, le_rfl⟩) with h1 | h1
    · by_contra hc; push Not at hc; linarith
    · by_contra hc
      push Not at hc
      have hp : 0 < β - h - 2 * x := by linarith
      have : x / (β - h - 2 * x) ≤ 3 := by rw [div_le_iff₀ hp]; linarith
      linarith
  · intro hx' lam hw
    refine (nearer_iff hx hw.1.le).2 ?_
    rcases le_or_gt (β - h) (2 * x) with hc | hc
    · exact Or.inl hc
    · right
      have hp : 0 < β - h - 2 * x := by linarith
      have : 3 < x / (β - h - 2 * x) := by rw [lt_div_iff₀ hp]; linarith
      linarith [hw.2]

end Charge

theorem cost_at_least_one {W R D G : ℝ} (hG : 0 < G) (tax : W - D + R ≤ W) (pay : W - R + G ≤ W) : 1 ≤ D / G := by
  rw [le_div_iff₀ hG]; linarith

theorem cost_above_one_iff {W R D G : ℝ} (hG : 0 < G) (tax : W - D + R ≤ W) (pay : W - R + G ≤ W) :
    1 < D / G ↔ W - D + R < W ∨ W - R + G < W := by
  rw [lt_div_iff₀ hG]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    linarith [hc.1, hc.2]
  · rintro (h | h) <;> linarith

noncomputable def lost (r : ℝ) : ℝ := r + r ^ 2 / 10

theorem cut_pays : (∀ d > 0, -(lost (2 + d) - lost 2) + d < 0) ∧ (lost 2 - lost (2 - 1)) - 1 = 3 / 10 := by
  refine ⟨fun d hd => ?_, by unfold lost; norm_num⟩
  unfold lost
  nlinarith [sq_nonneg d]

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV JointWitnessVI in

theorem exists_contract : ∀ lam : ℝ, 1 < lam → lam ≤ 4 → ∃ C : Contract socWorldM, JointL socWorldM C lam :=
  fun lam h _ => ⟨CX lam, jointL_CX h⟩

end Lex.FinesProducersAndCharges
