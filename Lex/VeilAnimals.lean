import Lex.Application
import Lex.HumansOnly
import Lex.RankedRules
import Lex.StandardsBurdens
import Lex.General.Thresholds

open Finset Filter

namespace VeilAnimals

open Lex

theorem spread_shortfall {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i * d i ≤ 0) (hcom : ∀ i j, 0 < d i → d j < 0 → x j ≤ x i) (t : ℝ) :
    Application.shortfall t p x ≤ Application.shortfall t p (fun i => x i + d i) := by
  have h := Chooser.sum_chooser_le_of_noCross (S := Finset.univ) (w := p) (x := x) (y := fun i => x i + d i)
    (fun i _ => hp i) (fun i _ j _ hi hj => hcom i j (by linarith) (by linarith))
    (by simp only [mul_add, Finset.sum_add_distrib]; linarith) (chooser_min t)
  have e : ∀ z : ℝ, max (t - z) 0 = t - min z t := fun z => by
    rcases le_total z t with hz | hz
    · rw [max_eq_left (by linarith), min_eq_left hz]
    · rw [max_eq_right (by linarith), min_eq_right hz, sub_self]
  unfold Application.shortfall
  simp only [e, mul_sub, Finset.sum_sub_distrib]
  linarith

theorem spread_prefers {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i * d i ≤ 0) (hcom : ∀ i j, 0 < d i → d j < 0 → x j ≤ x i) :
    ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ p (fun i => x i + d i) ≤ Application.EV φ p x := by
  intro φ hφ
  exact Chooser.sum_chooser_le_of_noCross (S := Finset.univ) (w := p) (x := x) (y := fun i => x i + d i)
    (fun i _ => hp i) (fun i _ j _ hi hj => hcom i j (by linarith) (by linarith))
    (by simp only [mul_add, Finset.sum_add_distrib]; linarith) hφ

theorem spread_strict {ι : Type*} [Fintype ι] (p x d : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hcom : ∀ i j, 0 < d i → d j < 0 → x j ≤ x i) (j : ι) (hj : d j < 0) (hpj : 0 < p j) :
    Application.EV (fun y => min y (x j)) p (fun i => x i + d i) < Application.EV (fun y => min y (x j)) p x := by
  exact Chooser.sum_cautious_lt_of_noCross (S := Finset.univ) (w := p) (x := x) (y := fun i => x i + d i)
    (fun i _ => hp i) (fun i _ j' _ hi hj' => hcom i j' (by linarith) (by linarith)) (Finset.mem_univ j) hpj
    (by linarith)

theorem regressive_spread {n : ℕ} (wPerm wBan d : Fin n → ℝ) (hban : ∀ i, wBan i = wPerm i + d i)
    (hsum : ∑ i, d i ≤ 0) (hcom : ∀ i j, 0 < d i → d j < 0 → wPerm j ≤ wPerm i) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∑ i, φ (wBan i) ≤ ∑ i, φ (wPerm i)) ∧
      ∀ j, d j < 0 → ∑ i, min (wBan i) (wPerm j) < ∑ i, min (wPerm i) (wPerm j) := by
  have hsep : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      wPerm i < wBan i → wBan j < wPerm j → wPerm j ≤ wPerm i :=
    fun i _ j _ hi hj => hcom i j (by linarith [hban i]) (by linarith [hban j])
  refine ⟨fun φ hφ => ?_, fun j hj => ?_⟩
  · have := Chooser.sum_chooser_le_of_noCross (S := Finset.univ) (w := fun _ => (1 : ℝ)) (x := wPerm) (y := wBan)
      (fun _ _ => zero_le_one) hsep (by simp only [one_mul, hban, Finset.sum_add_distrib]; linarith) hφ
    simpa only [one_mul] using this
  · have := Chooser.sum_cautious_lt_of_noCross (S := Finset.univ) (w := fun _ => (1 : ℝ)) (x := wPerm) (y := wBan)
      (fun _ _ => zero_le_one) hsep (Finset.mem_univ j) one_pos (by linarith [hban j])
    simpa only [one_mul] using this

section Contract

variable {W : World} {C : Contract W}

theorem sum_pairs (T : ℕ) (f : C.State → W.Being → ℝ) :
    ∑ z : ↥(C.states ×ˢ W.upto T), f z.1.1 z.1.2 = ∑ s ∈ C.states, ∑ b ∈ W.upto T, f s b := by
  rw [Finset.sum_coe_sort (C.states ×ˢ W.upto T) (fun z : C.State × W.Being => f z.1 z.2), Finset.sum_product]

theorem value_eq_EV (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = Application.EV φ (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare l z.1.1 z.1.2) := by
  rw [Contract.value, Application.EV]
  exact (sum_pairs T fun s b => C.prob s * C.chance b * φ (C.welfare l s b)).symm

structure AWL (C : Contract W) (lBan lPerm : C.Law) (cost concern : C.State → W.Being → ℝ) : Prop where
  aw : HumansOnly.AnimalConcern C lBan lPerm cost concern
  aggregate : ∀ᶠ T in atTop,
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (concern s b - cost s b) ≤ 0
  bottom : ∀ s b s' b', cost s b < concern s b → concern s' b' < cost s' b' →
    C.welfare lPerm s' b' ≤ C.welfare lPerm s b
  loser : ∃ s ∈ C.states, ∃ b, concern s b < cost s b

theorem total_ban_rejected {lBan lPerm : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : AWL C lBan lPerm cost concern) : RankedRules.Verdict C lPerm lBan := by
  refine RankedRules.verdict_of_superior ⟨?_, ?_⟩
  · filter_upwards [h.aggregate] with T hT φ hφ
    rw [value_eq_EV, value_eq_EV]
    have hs : ∑ z : ↥(C.states ×ˢ W.upto T), C.prob z.1.1 * C.chance z.1.2 *
        (concern z.1.1 z.1.2 - cost z.1.1 z.1.2) ≤ 0 := by
      rw [sum_pairs T fun s b => C.prob s * C.chance b * (concern s b - cost s b)]; exact hT
    have := spread_prefers (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare lPerm z.1.1 z.1.2) (fun z => concern z.1.1 z.1.2 - cost z.1.1 z.1.2)
      (fun z => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) hs
      (fun i j hi hj => h.bottom _ _ _ _ (by linarith) (by linarith)) φ hφ
    convert this using 3 with z
    rw [h.aw.welfare_eq]; ring
  · obtain ⟨s₀, hs₀, b₀, hlt⟩ := h.loser
    refine ⟨fun y => min y (C.welfare lPerm s₀ b₀), chooser_min _, ?_⟩
    filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
    rw [value_eq_EV, value_eq_EV]
    let j : ↥(C.states ×ˢ W.upto T) := ⟨(s₀, b₀), Finset.mem_product.2 ⟨hs₀, W.mem_upto.2 hT⟩⟩
    have := spread_strict (fun z : ↥(C.states ×ˢ W.upto T) => C.prob z.1.1 * C.chance z.1.2)
      (fun z => C.welfare lPerm z.1.1 z.1.2) (fun z => concern z.1.1 z.1.2 - cost z.1.1 z.1.2)
      (fun z => (mul_pos (C.prob_pos _) (C.chance_pos _)).le)
      (fun i j hi hj => h.bottom _ _ _ _ (by linarith) (by linarith)) j (by simp only [j]; linarith)
      (mul_pos (C.prob_pos _) (C.chance_pos _))
    convert this using 3 with z
    rw [h.aw.welfare_eq]; ring

theorem limit_b_idle {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, AWL C l l' cost concern) {l : C.Law} :
    C.JustifiedWithin {l | ¬ totalBan l} l ↔ C.Justified l ∧ ¬ totalBan l :=
  RankedRules.rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, cost, concern, hA⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, total_ban_rejected hA⟩

end Contract

theorem compensated_ban_chosen {n : ℕ} (wPerm wBan cost concern comp pay : Fin n → ℝ) (lam : ℝ)
    (hban : ∀ i, wBan i = wPerm i - cost i + concern i + comp i - (1 + lam) * pay i)
    (hpay : ∀ i, 0 ≤ pay i) (hbal : ∑ i, comp i = ∑ i, pay i)
    (hfull : ∀ i, pay i = 0 → cost i ≤ concern i + comp i)
    (htop : ∀ i j, 0 < pay i → wPerm j < wBan j → wBan j ≤ wBan i)
    (hagg : lam * ∑ i, pay i ≤ ∑ i, (concern i - cost i)) :
    ∀ φ : ℝ → ℝ, Chooser φ → ∑ i, φ (wPerm i) ≤ ∑ i, φ (wBan i) := by
  intro φ hφ
  set d : Fin n → ℝ := fun i => wPerm i - wBan i with hd
  have hsum : ∑ i, (fun _ => (1 : ℝ)) i * d i ≤ 0 := by
    simp only [one_mul, hd, hban]
    have e : ∑ i, (wPerm i - (wPerm i - cost i + concern i + comp i - (1 + lam) * pay i)) =
        lam * ∑ i, pay i - ∑ i, (concern i - cost i) + (∑ i, pay i - ∑ i, comp i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hbal]
    linarith
  have hcom : ∀ i j, 0 < d i → d j < 0 → wBan j ≤ wBan i := by
    intro i j hi hj
    have hpi : 0 < pay i := by
      rcases (hpay i).lt_or_eq with h | h
      · exact h
      · have := hfull i h.symm
        have hb := hban i
        rw [← h] at hb
        simp only [hd] at hi
        linarith
    exact htop i j hpi (by simp only [hd] at hj; linarith)
  have := spread_prefers (fun _ => (1 : ℝ)) wBan d (fun _ => zero_le_one) hsum hcom φ hφ
  simp only [Application.EV, one_mul, hd] at this
  simpa using this

def permU : Fin 3 → ℝ := ![1, 3, 3]

def banU : Fin 3 → ℝ := ![0, 5, 5]

theorem uncompensated_split :
    (∀ i, banU i = permU i - (![1, 0, 0] : Fin 3 → ℝ) i + (![0, 2, 2] : Fin 3 → ℝ) i) ∧
      ∑ i, id (permU i) < ∑ i, id (banU i) ∧ ∑ i, min (banU i) 1 < ∑ i, min (permU i) 1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [banU, permU]
  · norm_num [Fin.sum_univ_three, permU, banU]
  · norm_num [Fin.sum_univ_three, permU, banU]

section Burden

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] (T : DueProcess.Trial C E)

noncomputable def wts : Fin 2 → ℝ := ![C.chance T.victim, 2 * C.chance T.accused]

def acqW : Fin 2 → ℝ := ![T.wV - T.harm, T.wA]

def convW : Fin 2 → ℝ := ![T.wV, T.wA - T.pen]

theorem net_eq {e : E} (hbal : T.pG e = T.pI e) (φ : ℝ → ℝ) :
    T.net φ e = T.pG e * (Application.EV φ (wts T) (convW T) - Application.EV φ (wts T) (acqW T)) := by
  simp only [DueProcess.Trial.net, DueProcess.Trial.cost₂, DueProcess.Trial.cost₁, Application.EV,
    Fin.sum_univ_two, wts, convW, acqW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hbal]
  ring

def Idle (e : E) : Prop := ∀ φ : ℝ → ℝ, Chooser φ → T.net φ e ≤ 0

def Binds (e : E) : Prop := (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ T.net φ e) ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e

def Split (e : E) : Prop := (∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0) ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e

theorem burden_trichotomy (e : E) :
    (Idle T e ∨ Binds T e ∨ Split T e) ∧ ¬ (Idle T e ∧ Binds T e) ∧ ¬ (Idle T e ∧ Split T e) ∧
      ¬ (Binds T e ∧ Split T e) := by
  refine ⟨?_, fun ⟨hI, _, φ, hφ, hp⟩ => absurd (hI φ hφ) (not_le.2 hp),
    fun ⟨hI, _, φ, hφ, hp⟩ => absurd (hI φ hφ) (not_le.2 hp),
    fun ⟨⟨hB, _⟩, ⟨φ, hφ, hn⟩, _⟩ => absurd (hB φ hφ) (not_le.2 hn)⟩
  by_cases hI : Idle T e
  · exact Or.inl hI
  · simp only [Idle, not_forall, not_le, exists_prop] at hI
    by_cases hN : ∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0
    · exact Or.inr (Or.inr ⟨hN, hI⟩)
    · push Not at hN
      exact Or.inr (Or.inl ⟨hN, hI⟩)

theorem convicts_iff {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    (∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e) ↔
      ∃ t, Application.shortfall t (wts T) (convW T) < Application.shortfall t (wts T) (acqW T) := by
  have h := Application.threshold_criterion (wts T) (acqW T) (wts T) (convW T) rfl
  constructor
  · rintro ⟨φ, hφ, hn⟩
    by_contra hc
    push Not at hc
    have := h.2 hc φ hφ
    rw [net_eq T hbal] at hn
    nlinarith
  · rintro ⟨t, ht⟩
    by_contra hc
    push Not at hc
    have : ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ (wts T) (convW T) ≤ Application.EV φ (wts T) (acqW T) :=
      fun φ hφ => by
        have := hc φ hφ
        rw [net_eq T hbal] at this
        by_contra hlt
        push Not at hlt
        nlinarith
    exact absurd (h.1 this t) (not_le.2 ht)

theorem acquits_iff {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    (∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0) ↔
      ∃ t, Application.shortfall t (wts T) (acqW T) < Application.shortfall t (wts T) (convW T) := by
  have h := Application.threshold_criterion (wts T) (convW T) (wts T) (acqW T) rfl
  constructor
  · rintro ⟨φ, hφ, hn⟩
    by_contra hc
    push Not at hc
    have := h.2 hc φ hφ
    rw [net_eq T hbal] at hn
    nlinarith
  · rintro ⟨t, ht⟩
    by_contra hc
    push Not at hc
    have : ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ (wts T) (acqW T) ≤ Application.EV φ (wts T) (convW T) :=
      fun φ hφ => by
        have := hc φ hφ
        rw [net_eq T hbal] at this
        by_contra hlt
        push Not at hlt
        nlinarith
    exact absurd (h.1 this t) (not_le.2 ht)

theorem burden_partition {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    ((Idle T e ∨ Binds T e ∨ Split T e) ∧ ¬ (Idle T e ∧ Binds T e) ∧ ¬ (Idle T e ∧ Split T e) ∧
      ¬ (Binds T e ∧ Split T e)) ∧
    (Idle T e ↔ ∀ t, Application.shortfall t (wts T) (acqW T) ≤ Application.shortfall t (wts T) (convW T)) ∧
    (Binds T e ↔ (∀ t, Application.shortfall t (wts T) (convW T) ≤ Application.shortfall t (wts T) (acqW T)) ∧
      ∃ t, Application.shortfall t (wts T) (convW T) < Application.shortfall t (wts T) (acqW T)) ∧
    (Split T e ↔ (∃ t, Application.shortfall t (wts T) (acqW T) < Application.shortfall t (wts T) (convW T)) ∧
      ∃ t, Application.shortfall t (wts T) (convW T) < Application.shortfall t (wts T) (acqW T)) := by
  have hc := convicts_iff T hbal hpos
  have ha := acquits_iff T hbal hpos
  have hI : Idle T e ↔ ¬ ∃ φ : ℝ → ℝ, Chooser φ ∧ 0 < T.net φ e := by
    simp only [Idle, not_exists, not_and, not_lt]
  have hB : (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ T.net φ e) ↔ ¬ ∃ φ : ℝ → ℝ, Chooser φ ∧ T.net φ e < 0 := by
    simp only [not_exists, not_and, not_lt]
  refine ⟨burden_trichotomy T e, ?_, ?_, ?_⟩
  · rw [hI, hc]; push Not; exact Iff.rfl
  · rw [Binds, hB, ha, hc]; push Not; exact Iff.rfl
  · rw [Split, ha, hc]

theorem idle_of_severe {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) (hS : T.Severe)
    (hc : T.cost₂ id < T.cost₁ id) : Idle T e := by
  intro φ hφ
  have h1 := T.severe_net hφ hS e
  have h2 := T.lossA_nonneg hφ
  have hid : T.net id e < 0 := by
    simp only [DueProcess.Trial.net, ← hbal]
    nlinarith
  have h3 := mul_nonpos_of_nonneg_of_nonpos h2 hid.le
  have hp := T.pen_pos
  by_contra hn
  push Not at hn
  nlinarith

theorem binds_of_victimSevere {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) (hS : T.VictimSevere)
    (hc : T.cost₁ id < T.cost₂ id) : Binds T e := by
  have hid : 0 < T.net id e := by
    simp only [DueProcess.Trial.net, ← hbal]
    nlinarith
  refine ⟨fun φ hφ => ?_, id, chooser_id, hid⟩
  have h1 := T.victimSevere_net hφ hS e
  have h2 := T.lossA_nonneg hφ
  have h3 := mul_nonneg h2 hid.le
  have hp := T.pen_pos
  by_contra hn
  push Not at hn
  nlinarith

end Burden

theorem two_shortfall (t u v : ℝ) :
    max (t - u) 0 + max (t - v) 0 = max (max 0 (t - min u v)) (2 * t - u - v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    simp only [max_def]
    split_ifs <;> linarith
  · rw [min_eq_right h]
    simp only [max_def]
    split_ifs <;> linarith

theorem two_point_iff (a b : Fin 2 → ℝ) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (b 0) + φ (b 1) ≤ φ (a 0) + φ (a 1)) ↔
      min (b 0) (b 1) ≤ min (a 0) (a 1) ∧ b 0 + b 1 ≤ a 0 + a 1 :=
  Lex.General.Thresholds.pair_iff

def whole (v u x : ℝ) : Fin 2 → ℝ := ![v + x, u]

def capped (v u z : ℝ) : Fin 2 → ℝ := ![v, u + z]

theorem proceeds_choice (v u x z : ℝ) :
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (whole v u x 0) + φ (whole v u x 1) ≤ φ (capped v u z 0) + φ (capped v u z 1)) ↔
      min (v + x) u ≤ min v (u + z) ∧ x ≤ z) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (capped v u z 0) + φ (capped v u z 1) ≤ φ (whole v u x 0) + φ (whole v u x 1)) ↔
      min v (u + z) ≤ min (v + x) u ∧ z ≤ x) := by
  refine ⟨(two_point_iff _ _).trans ?_, (two_point_iff _ _).trans ?_⟩ <;>
    simp only [whole, capped, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    exact and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

theorem proceeds_pigou_dalton (v u x : ℝ) (hx : 0 < x) :
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (whole v u x 0) + φ (whole v u x 1) ≤ φ (capped v u x 0) + φ (capped v u x 1)) ↔
      u ≤ v) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (capped v u x 0) + φ (capped v u x 1) ≤ φ (whole v u x 0) + φ (whole v u x 1)) ↔
      v ≤ u) := by
  obtain ⟨h1, h2⟩ := proceeds_choice v u x x
  rw [h1, h2]
  refine ⟨⟨fun ⟨h, _⟩ => ?_, fun h => ⟨(min_le_right _ _).trans (le_min h (by linarith)), le_rfl⟩⟩,
    ⟨fun ⟨h, _⟩ => ?_, fun h => ⟨(min_le_left _ _).trans (le_min (by linarith) h), le_rfl⟩⟩⟩
  · by_contra hlt
    push Not at hlt
    rw [min_eq_left (by linarith : v ≤ u + x)] at h
    have := lt_min (by linarith : v < v + x) hlt
    linarith
  · by_contra hlt
    push Not at hlt
    rw [min_eq_right (by linarith : u ≤ v + x)] at h
    have := lt_min hlt (by linarith : u < u + x)
    linarith

theorem proceeds_leak (v u x z : ℝ) (hz : z < x) :
    ¬ (∀ φ : ℝ → ℝ, Chooser φ → φ (whole v u x 0) + φ (whole v u x 1) ≤ φ (capped v u z 0) + φ (capped v u z 1)) ∧
    ((∀ φ : ℝ → ℝ, Chooser φ → φ (capped v u z 0) + φ (capped v u z 1) ≤ φ (whole v u x 0) + φ (whole v u x 1)) ↔
      min v (u + z) ≤ min (v + x) u) ∧
    (min (v + x) u < min v (u + z) →
      id (capped v u z 0) + id (capped v u z 1) < id (whole v u x 0) + id (whole v u x 1) ∧
      min (whole v u x 0) (min v (u + z)) + min (whole v u x 1) (min v (u + z)) <
        min (capped v u z 0) (min v (u + z)) + min (capped v u z 1) (min v (u + z))) := by
  obtain ⟨h1, h2⟩ := proceeds_choice v u x z
  refine ⟨fun h => by linarith [(h1.1 h).2], h2.trans ⟨fun h => h.1, fun h => ⟨h, hz.le⟩⟩, fun hs => ⟨?_, ?_⟩⟩
  · simp only [whole, capped, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, id]
    linarith
  · simp only [whole, capped, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set m := min v (u + z)
    rw [min_eq_right (min_le_left v (u + z)), min_eq_right (min_le_right v (u + z))]
    have ha := min_le_right (v + x) m
    have hb := min_le_right u m
    rcases min_lt_iff.1 hs with h | h
    · have : min (v + x) m = v + x := min_eq_left (by linarith)
      linarith
    · have : min u m = u := min_eq_left (by linarith)
      linarith

end VeilAnimals
