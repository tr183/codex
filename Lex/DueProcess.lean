import Lex.Assemble
import Lex.Axioms
import Lex.Worlds

open Finset

namespace Lex.DueProcess

open Contract (superior_irrefl not_superior_of_lt)
open Worlds (humans upto_humans fin2_ne_succ fin2_succ_ne)

variable {W : World} {C : Contract W}

theorem provision_misjudges (P : W.Being → Prop) {b : W.Being} (hb : W.actor b) :
    ∃ s, (P b ∧ ¬ C.bad s b) ∨ (¬ P b ∧ C.bad s b) := by
  obtain ⟨⟨s, hs⟩, s', hs'⟩ := C.bad_possible b hb
  by_cases hP : P b
  · exact ⟨s', Or.inl ⟨hP, hs'⟩⟩
  · exact ⟨s, Or.inr ⟨hP, hs⟩⟩

theorem no_provision_names_bad (P : W.Being → Prop) {b : W.Being} (hb : W.actor b) :
    ¬ ∀ s, P b ↔ C.bad s b := by
  intro h
  obtain ⟨s, h1 | h1⟩ := provision_misjudges (C := C) P hb
  · exact h1.2 ((h s).1 h1.1)
  · exact h1.1 ((h s).2 h1.2)

theorem no_right_names_bad (l : C.Law) (r : W.Right) {b : W.Being} (hb : W.actor b) :
    ¬ ∀ s, ¬ C.holds l b r ↔ C.bad s b :=
  no_provision_names_bad (fun b => ¬ C.holds l b r) hb

theorem no_liberty_names_bad (l : C.Law) (x : W.Liberty) {b : W.Being} (hb : W.actor b) :
    ¬ ∀ s, ¬ C.free l b x ↔ C.bad s b :=
  no_provision_names_bad (fun b => ¬ C.free l b x) hb

theorem observed_errs {E : Type} (obs : C.State → E) (convict : E → Prop) {b : W.Being} {s s' : C.State}
    (he : obs s = obs s') (hs : C.bad s b) (hs' : ¬ C.bad s' b) :
    (¬ convict (obs s) ∧ C.bad s b) ∨ (convict (obs s') ∧ ¬ C.bad s' b) := by
  by_cases h : convict (obs s)
  · exact Or.inr ⟨he ▸ h, hs'⟩
  · exact Or.inl ⟨h, hs⟩

theorem exact_needs_revealing {E : Type} (obs : C.State → E) (convict : E → Prop) {b : W.Being}
    (h : ∀ s, convict (obs s) ↔ C.bad s b) {s s' : C.State} (he : obs s = obs s') :
    C.bad s b ↔ C.bad s' b := by
  rw [← h s, ← h s', he]

section Arithmetic

variable {E : Type} [Fintype E]

theorem sum_le_sum_pos (f : E → ℝ) (r : Finset E) :
    ∑ e ∈ r, f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e := by
  rw [← sum_filter_add_sum_filter_not r (fun e => 0 < f e)]
  have h1 : ∑ e ∈ r.filter (fun e => ¬ 0 < f e), f e ≤ 0 :=
    sum_nonpos fun e he => not_lt.1 (mem_filter.1 he).2
  have h2 : ∑ e ∈ r.filter (fun e => 0 < f e), f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ r))
      fun e he _ => (mem_filter.1 he).2.le
  linarith

theorem sum_lt_sum_pos (f : E → ℝ) (r : Finset E)
    (h : (∃ e ∈ r, f e < 0) ∨ ∃ e, e ∉ r ∧ 0 < f e) :
    ∑ e ∈ r, f e < ∑ e ∈ univ.filter (fun e => 0 < f e), f e := by
  rw [← sum_filter_add_sum_filter_not r (fun e => 0 < f e)]
  have h1 : ∑ e ∈ r.filter (fun e => ¬ 0 < f e), f e ≤ 0 :=
    sum_nonpos fun e he => not_lt.1 (mem_filter.1 he).2
  have h2 : ∑ e ∈ r.filter (fun e => 0 < f e), f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ r))
      fun e he _ => (mem_filter.1 he).2.le
  rcases h with ⟨e, he, hf⟩ | ⟨e, he, hf⟩
  · have h3 : ∑ x ∈ r.filter (fun e => ¬ 0 < f e), f x < ∑ x ∈ r.filter (fun e => ¬ 0 < f e), (0 : ℝ) :=
      sum_lt_sum (fun x hx => not_lt.1 (mem_filter.1 hx).2) ⟨e, mem_filter.2 ⟨he, not_lt.2 hf.le⟩, hf⟩
    rw [sum_const_zero] at h3
    linarith
  · have h3 : ∑ e ∈ r.filter (fun e => 0 < f e), f e < ∑ e ∈ univ.filter (fun e => 0 < f e), f e :=
      sum_lt_sum_of_subset (filter_subset_filter _ (subset_univ r)) (mem_filter.2 ⟨mem_univ e, hf⟩)
        (fun hm => he (mem_filter.1 hm).1) hf fun j hj _ => (mem_filter.1 hj).2.le
    linarith

theorem optimal_iff (f : E → ℝ) (r : Finset E) :
    (∀ r' : Finset E, ∑ e ∈ r', f e ≤ ∑ e ∈ r, f e) ↔
      (∀ e, 0 < f e → e ∈ r) ∧ ∀ e, f e < 0 → e ∉ r := by
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun e he her => ?_⟩
    · by_contra her
      exact absurd (h _) (not_le.2 (sum_lt_sum_pos f r (Or.inr ⟨e, her, he⟩)))
    · exact absurd (h _) (not_le.2 (sum_lt_sum_pos f r (Or.inl ⟨e, her, he⟩)))
  · rintro ⟨h1, h2⟩ r'
    calc ∑ e ∈ r', f e ≤ ∑ e ∈ univ.filter (fun e => 0 < f e), f e := sum_le_sum_pos f r'
      _ ≤ ∑ e ∈ r, f e := sum_le_sum_of_subset_of_nonneg (fun e he => h1 e (mem_filter.1 he).2)
          fun e he _ => not_lt.1 fun h => h2 e h he

end Arithmetic

theorem post_iff {c₁ c₂ g i : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hp : 0 < g + i) :
    0 < c₂ * g - c₁ * i ↔ c₁ / (c₁ + c₂) < g / (g + i) := by
  rw [← Chooser.posterior_lt_iff (by linarith) hp]
  constructor <;> intro h <;> linarith

theorem post_iff_neg {c₁ c₂ g i : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hp : 0 < g + i) :
    c₂ * g - c₁ * i < 0 ↔ g / (g + i) < c₁ / (c₁ + c₂) := by
  rw [Chooser.ratio_lt_ratio_iff hp (by linarith)]
  constructor <;> intro h <;> linarith

theorem blackstone {c₁ c₂ : ℝ} (h₂ : 0 < c₂) (h : c₁ = 10 * c₂) : c₁ / (c₁ + c₂) = 10 / 11 := by
  rw [h, show 10 * c₂ + c₂ = 11 * c₂ by ring, mul_div_mul_right _ _ h₂.ne']

theorem chord_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a c v h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (h1 : a - c ≤ v - h) (h2 : a ≤ v) : c * (φ v - φ (v - h)) ≤ h * (φ a - φ (a - c)) := by
  have := Chooser.secant_le hφ (x₁ := a - c) (y₁ := a) (x₂ := v - h) (y₂ := v) (by linarith) (by linarith) h1 h2
  linarith

section Verdict

open Classical in

theorem verdict_value_eq {E : Type} [DecidableEq E] (ev : C.State → E) (g : C.State → Prop)
    (law : Finset E → C.Law) {a v : W.Being} (hav : a ≠ v)
    (hother : ∀ r s b, b ≠ a → b ≠ v → C.welfare (law r) s b = C.welfare (law ∅) s b) (φ : ℝ → ℝ) (c₁ c₂ : ℝ)
    (hstate : ∀ r s, C.chance a * φ (C.welfare (law r) s a) + C.chance v * φ (C.welfare (law r) s v) -
      (C.chance a * φ (C.welfare (law ∅) s a) + C.chance v * φ (C.welfare (law ∅) s v)) =
        if ev s ∈ r then (if g s then c₂ else -c₁) else 0)
    {n : ℕ} (ha : W.gen a ≤ n) (hv : W.gen v ≤ n) (r : Finset E) :
    C.value n φ (law r) = C.value n φ (law ∅) +
      ∑ e ∈ r, (c₂ * (∑ s ∈ C.states, if ev s = e ∧ g s then C.prob s else 0) -
        c₁ * ∑ s ∈ C.states, if ev s = e ∧ ¬ g s then C.prob s else 0) := by
  set X : C.State → ℝ := fun s => if g s then c₂ * C.prob s else -(c₁ * C.prob s) with hX
  have key : ∀ s, (∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (law r) s b)) -
      ∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (law ∅) s b) =
      if ev s ∈ r then X s else 0 := by
    intro s
    rw [← sum_sub_distrib, sum_eq_add_of_mem a v (W.mem_upto.2 ha) (W.mem_upto.2 hv) hav]
    · have h := hstate r s
      by_cases he : ev s ∈ r <;> by_cases hb : g s <;> simp only [he, hb, ite_true, ite_false, hX] at h ⊢ <;>
        linear_combination (C.prob s) * h
    · intro b _ hb
      simp only [hother r s b hb.1 hb.2, sub_self]
  have hnet : ∀ e, c₂ * (∑ s ∈ C.states, if ev s = e ∧ g s then C.prob s else 0) -
      c₁ * (∑ s ∈ C.states, if ev s = e ∧ ¬ g s then C.prob s else 0) =
        ∑ s ∈ C.states, if ev s = e then X s else 0 := by
    intro e
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h1 : ev s = e <;> by_cases h2 : g s <;> simp [h1, h2, hX]
  have hdiff : C.value n φ (law r) - C.value n φ (law ∅) =
      ∑ e ∈ r, (c₂ * (∑ s ∈ C.states, if ev s = e ∧ g s then C.prob s else 0) -
        c₁ * ∑ s ∈ C.states, if ev s = e ∧ ¬ g s then C.prob s else 0) := by
    simp only [hnet]
    rw [sum_comm]
    unfold Contract.value
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => (key s).trans (sum_ite_eq r (ev s) fun _ => X s).symm
  linarith

variable {E : Type} {law : Finset E → C.Law} {l₀ : C.Law} {net : (ℝ → ℝ) → E → ℝ} {N : ℕ}

theorem gain_eventually_le_iff
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) (φ : ℝ → ℝ)
    (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (law r') ≤ C.value n φ (law r)) ↔
      ∑ e ∈ r', net φ e ≤ ∑ e ∈ r, net φ e := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (Filter.eventually_ge_atTop N)).exists
    rw [hv φ n h2 r, hv φ n h2 r'] at h1
    linarith
  · intro h
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [hv φ n hn r, hv φ n hn r']
    linarith

theorem gain_eventually_lt_iff
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) (φ : ℝ → ℝ)
    (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (law r') < C.value n φ (law r)) ↔
      ∑ e ∈ r', net φ e < ∑ e ∈ r, net φ e := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (Filter.eventually_ge_atTop N)).exists
    rw [hv φ n h2 r, hv φ n h2 r'] at h1
    linarith
  · intro h
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [hv φ n hn r, hv φ n hn r']
    linarith

theorem gain_superior_iff
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) (r r' : Finset E) :
    C.Superior (law r) (law r') ↔
      (∀ φ, Chooser φ → ∑ e ∈ r', net φ e ≤ ∑ e ∈ r, net φ e) ∧
        ∃ φ, Chooser φ ∧ ∑ e ∈ r', net φ e < ∑ e ∈ r, net φ e := by
  have hp : C.Prefers (law r) (law r') ↔ ∀ φ, Chooser φ → ∑ e ∈ r', net φ e ≤ ∑ e ∈ r, net φ e := by
    constructor
    · intro h φ hφ
      exact (gain_eventually_le_iff hv φ r r').1 (h.apply φ hφ)
    · intro h
      refine Contract.Prefers.of_ge N fun n hn φ hφ => ?_
      rw [hv φ n hn r, hv φ n hn r']
      linarith [h φ hφ]
  simp only [Contract.Superior, hp, gain_eventually_lt_iff hv]

theorem gain_threshold_justified [Fintype E] [DecidableEq E]
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e)
    (hall : ∀ l ∈ C.feasible, ∃ r, l = law r) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hf : law (univ.filter fun e => 0 < net φ e) ∈ C.feasible) (hties : ∀ e, net φ e ≠ 0) :
    C.Justified (law (univ.filter fun e => 0 < net φ e)) := by
  refine ⟨hf, fun l hl hsup => ?_⟩
  obtain ⟨r', rfl⟩ := hall l hl
  by_cases hr : r' = univ.filter fun e => 0 < net φ e
  · subst hr
    exact superior_irrefl _ hsup
  · have hle := ((gain_superior_iff hv _ _).1 hsup).1 φ hφ
    have hlt : ∑ e ∈ r', net φ e < ∑ e ∈ univ.filter (fun e => 0 < net φ e), net φ e := by
      apply sum_lt_sum_pos
      obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ r' ↔ e ∈ univ.filter fun e => 0 < net φ e) := by
        by_contra hc
        push Not at hc
        exact hr (Finset.ext hc)
      by_cases her : e ∈ r'
      · left
        refine ⟨e, her, ?_⟩
        have hnp : ¬ 0 < net φ e := fun h => he ⟨fun _ => mem_filter.2 ⟨mem_univ e, h⟩, fun _ => her⟩
        exact lt_of_le_of_ne (not_lt.1 hnp) (hties e)
      · right
        refine ⟨e, her, ?_⟩
        by_contra h
        exact he ⟨fun h' => absurd h' her, fun h' => absurd (mem_filter.1 h').2 h⟩
    linarith

theorem gain_floor [DecidableEq E]
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) {r : Finset E}
    (hj : C.Justified (law r)) {e : E} (he : e ∈ r) (hf : law (r.erase e) ∈ C.feasible)
    (hall : net id e < 0 → ∀ φ, Chooser φ → net φ e ≤ 0) : 0 ≤ net id e := by
  by_contra hneg
  rw [not_le] at hneg
  have hsplit : ∀ φ, ∑ x ∈ r, net φ x = ∑ x ∈ r.erase e, net φ x + net φ e := fun φ =>
    (sum_erase_add r _ he).symm
  refine hj.2 _ hf ((gain_superior_iff hv _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · rw [hsplit φ]
    linarith [hall hneg φ hφ]
  · rw [hsplit id]
    linarith

theorem gain_ceiling [DecidableEq E]
    (hv : ∀ φ n, N ≤ n → ∀ r, C.value n φ (law r) = C.value n φ l₀ + ∑ e ∈ r, net φ e) {r : Finset E}
    (hj : C.Justified (law r)) {e : E} (hf : law (insert e r) ∈ C.feasible)
    (hall : 0 < net id e → ∀ φ, Chooser φ → 0 ≤ net φ e) (hpos : 0 < net id e) : e ∈ r := by
  by_contra he
  have hsplit : ∀ φ, ∑ x ∈ insert e r, net φ x = ∑ x ∈ r, net φ x + net φ e := fun φ => by
    rw [sum_insert he, add_comm]
  refine hj.2 _ hf ((gain_superior_iff hv _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · rw [hsplit φ]
    linarith [hall hpos φ hφ]
  · rw [hsplit id]
    linarith

theorem crim_severe_net {φ : ℝ → ℝ} (hφ : Chooser φ) {χA χV wA pen wV harm pG pI : ℝ} (hpen : 0 < pen)
    (hharm : 0 < harm) (hfin : wA - pen ≤ wV - harm) (hstart : wA ≤ wV) (hχ : 0 ≤ χV) (hG : 0 ≤ pG) :
    pen * ((χV * (φ wV - φ (wV - harm)) - χA * (φ wA - φ (wA - pen))) * pG - χA * (φ wA - φ (wA - pen)) * pI) ≤
      (φ wA - φ (wA - pen)) * ((χV * (id wV - id (wV - harm)) - χA * (id wA - id (wA - pen))) * pG -
        χA * (id wA - id (wA - pen)) * pI) := by
  have hch := chord_le hφ hpen hharm hfin hstart
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hχ hG) (by linarith : pen * (φ wV - φ (wV - harm)) -
    harm * (φ wA - φ (wA - pen)) ≤ 0)
  have key : pen * ((χV * (φ wV - φ (wV - harm)) - χA * (φ wA - φ (wA - pen))) * pG -
      χA * (φ wA - φ (wA - pen)) * pI) - (φ wA - φ (wA - pen)) * ((χV * (wV - (wV - harm)) -
      χA * (wA - (wA - pen))) * pG - χA * (wA - (wA - pen)) * pI) =
        χV * pG * (pen * (φ wV - φ (wV - harm)) - harm * (φ wA - φ (wA - pen))) := by ring
  simp only [id]
  linarith

theorem crim_victimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) {χA χV wA pen wV harm pG pI : ℝ} (hpen : 0 < pen)
    (hharm : 0 < harm) (hfin : wV - harm ≤ wA - pen) (hstart : wV ≤ wA) (hχ : 0 ≤ χV) (hG : 0 ≤ pG) :
    (φ wA - φ (wA - pen)) * ((χV * (id wV - id (wV - harm)) - χA * (id wA - id (wA - pen))) * pG -
        χA * (id wA - id (wA - pen)) * pI) ≤
      pen * ((χV * (φ wV - φ (wV - harm)) - χA * (φ wA - φ (wA - pen))) * pG - χA * (φ wA - φ (wA - pen)) * pI) := by
  have hch := chord_le hφ hharm hpen hfin hstart
  have := mul_nonneg (mul_nonneg hχ hG) (by linarith : 0 ≤ pen * (φ wV - φ (wV - harm)) -
    harm * (φ wA - φ (wA - pen)))
  have key : pen * ((χV * (φ wV - φ (wV - harm)) - χA * (φ wA - φ (wA - pen))) * pG -
      χA * (φ wA - φ (wA - pen)) * pI) - (φ wA - φ (wA - pen)) * ((χV * (wV - (wV - harm)) -
      χA * (wA - (wA - pen))) * pG - χA * (wA - (wA - pen)) * pI) =
        χV * pG * (pen * (φ wV - φ (wV - harm)) - harm * (φ wA - φ (wA - pen))) := by ring
  simp only [id]
  linarith

end Verdict

open Classical in

structure Trial (C : Contract W) (E : Type) [DecidableEq E] where

  ev : C.State → E
  accused : W.Being
  victim : W.Being
  accused_actor : W.actor accused
  accused_ne_victim : accused ≠ victim

  law : Finset E → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible

  wA : ℝ
  pen : ℝ
  wV : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  welfare_accused : ∀ r s, C.welfare (law r) s accused = wA - if ev s ∈ r then pen else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim =
    wV - if C.bad s accused ∧ ev s ∉ r then harm else 0
  welfare_other : ∀ r s b, b ≠ accused → b ≠ victim → C.welfare (law r) s b = C.welfare (law ∅) s b

namespace Trial

variable {E : Type} [DecidableEq E] (T : Trial C E)

open Classical in

noncomputable def pG (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ C.bad s T.accused then C.prob s else 0

open Classical in

noncomputable def pI (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ ¬ C.bad s T.accused then C.prob s else 0

theorem pG_nonneg (e : E) : 0 ≤ T.pG e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem pI_nonneg (e : E) : 0 ≤ T.pI e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

noncomputable def cost₁ (φ : ℝ → ℝ) : ℝ := C.chance T.accused * (φ T.wA - φ (T.wA - T.pen))

noncomputable def cost₂ (φ : ℝ → ℝ) : ℝ := C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) - T.cost₁ φ

noncomputable def net (φ : ℝ → ℝ) (e : E) : ℝ := T.cost₂ φ * T.pG e - T.cost₁ φ * T.pI e

noncomputable def gain (φ : ℝ → ℝ) (r : Finset E) : ℝ := ∑ e ∈ r, T.net φ e

noncomputable def thr [Fintype E] (φ : ℝ → ℝ) : Finset E := univ.filter fun e => 0 < T.net φ e

noncomputable def post (e : E) : ℝ := T.pG e / (T.pG e + T.pI e)

noncomputable def tOf (φ : ℝ → ℝ) : ℝ := T.cost₁ φ / (T.cost₁ φ + T.cost₂ φ)

noncomputable def ruleAt [Fintype E] (t : ℝ) : Finset E := univ.filter fun e => t < T.post e

theorem value_eq (φ : ℝ → ℝ) {n : ℕ} (hA : W.gen T.accused ≤ n) (hV : W.gen T.victim ≤ n)
    (r : Finset E) : C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r := by
  refine verdict_value_eq T.ev (C.bad · T.accused) T.law T.accused_ne_victim T.welfare_other φ (T.cost₁ φ)
    (T.cost₂ φ) (fun r s => ?_) hA hV r
  simp only [T.welfare_accused, T.welfare_victim]
  by_cases he : T.ev s ∈ r <;> by_cases hb : C.bad s T.accused <;> simp [he, hb, cost₁, cost₂] <;> ring

theorem value_eq_max (φ : ℝ → ℝ) (n : ℕ) (hn : max (W.gen T.accused) (W.gen T.victim) ≤ n) (r : Finset E) :
    C.value n φ (T.law r) = C.value n φ (T.law ∅) + ∑ e ∈ r, T.net φ e :=
  T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r

theorem eventually_value_eq (φ : ℝ → ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ r, C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r :=
  Filter.eventually_atTop.2 ⟨_, T.value_eq_max φ⟩

theorem eventually_le_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      T.gain φ r' ≤ T.gain φ r :=
  gain_eventually_le_iff T.value_eq_max φ r r'

theorem eventually_lt_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') < C.value n φ (T.law r)) ↔ T.gain φ r' < T.gain φ r :=
  gain_eventually_lt_iff T.value_eq_max φ r r'

theorem superior_iff (r r' : Finset E) :
    C.Superior (T.law r) (T.law r') ↔
      (∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r) ∧ ∃ φ, Chooser φ ∧ T.gain φ r' < T.gain φ r :=
  gain_superior_iff T.value_eq_max r r'

theorem best [Fintype E] (φ : ℝ → ℝ) (r : Finset E) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law r) ≤ C.value n φ (T.law (T.thr φ)) :=
  (T.eventually_le_iff φ _ r).2 (sum_le_sum_pos _ r)

theorem best_iff [Fintype E] (φ : ℝ → ℝ) (r : Finset E) :
    (∀ r', ∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      (∀ e, 0 < T.net φ e → e ∈ r) ∧ ∀ e, T.net φ e < 0 → e ∉ r := by
  simp only [T.eventually_le_iff]
  exact optimal_iff (T.net φ) r

theorem strictly_worse [Fintype E] (φ : ℝ → ℝ) (r : Finset E)
    (h : (∃ e ∈ r, T.net φ e < 0) ∨ ∃ e, e ∉ r ∧ 0 < T.net φ e) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law r) < C.value n φ (T.law (T.thr φ)) :=
  (T.eventually_lt_iff φ _ r).2 (sum_lt_sum_pos _ r h)

theorem threshold_justified [Fintype E] (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hties : ∀ e, T.net φ e ≠ 0) : C.Justified (T.law (T.thr φ)) :=
  gain_threshold_justified T.value_eq_max hall hφ (T.law_feasible _) hties

theorem cost₁_id : T.cost₁ id = C.chance T.accused * T.pen := by
  simp only [cost₁, id]
  ring

theorem cost₂_id : T.cost₂ id = C.chance T.victim * T.harm - C.chance T.accused * T.pen := by
  simp only [cost₂, cost₁, id]
  ring

theorem cost₁_id_pos : 0 < T.cost₁ id := by
  rw [cost₁_id]
  exact mul_pos (C.chance_pos _) T.pen_pos

theorem tOf_id : T.tOf id = C.chance T.accused * T.pen / (C.chance T.victim * T.harm) := by
  rw [tOf, cost₁_id, cost₂_id]
  congr 1
  ring

theorem tOf_id_eq_blackstone (hχ : C.chance T.accused = C.chance T.victim) :
    T.tOf id = 10 / 11 ↔ 10 * T.harm = 11 * T.pen := by
  rw [tOf_id, hχ, mul_div_mul_left _ _ (C.chance_pos _).ne',
    div_eq_div_iff T.harm_pos.ne' (by norm_num)]
  constructor <;> intro h <;> linarith

theorem possible_of_pos {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) {e : E}
    (he : 0 < T.net φ e) : 0 < T.pG e + T.pI e := by
  have := T.pG_nonneg e
  have := T.pI_nonneg e
  unfold net at he
  nlinarith

theorem possible_of_neg {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) {e : E}
    (he : T.net φ e < 0) : 0 < T.pG e + T.pI e := by
  have := T.pG_nonneg e
  have := T.pI_nonneg e
  unfold net at he
  nlinarith

theorem ruleAt_spec [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) :
    (∀ e, 0 < T.net φ e → e ∈ T.ruleAt (T.tOf φ)) ∧ ∀ e, T.net φ e < 0 → e ∉ T.ruleAt (T.tOf φ) := by
  refine ⟨fun e he => ?_, fun e he hmem => ?_⟩
  · exact mem_filter.2 ⟨mem_univ e, (post_iff h₁ h₂ (T.possible_of_pos h₁ h₂ he)).1 he⟩
  · exact absurd (mem_filter.1 hmem).2
      (not_lt.2 ((post_iff_neg h₁ h₂ (T.possible_of_neg h₁ h₂ he)).1 he).le)

theorem gain_ruleAt [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) :
    T.gain φ (T.ruleAt (T.tOf φ)) = T.gain φ (T.thr φ) :=
  le_antisymm (sum_le_sum_pos _ _) ((optimal_iff _ _).2 (T.ruleAt_spec h₁ h₂) _)

theorem ruleAt_best [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (r : Finset E) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law r) ≤ C.value n φ (T.law (T.ruleAt (T.tOf φ))) :=
  (T.best_iff φ _).2 (T.ruleAt_spec h₁ h₂) r

theorem lower_threshold_worse [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ)
    {t : ℝ} {e : E}
    (hp : 0 < T.pG e + T.pI e) (ht : t < T.post e) (he : T.post e < T.tOf φ) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (T.ruleAt t)) < C.value n φ (T.law (T.ruleAt (T.tOf φ))) := by
  rw [T.eventually_lt_iff, T.gain_ruleAt h₁ h₂]
  exact sum_lt_sum_pos _ _ (Or.inl ⟨e, mem_filter.2 ⟨mem_univ e, ht⟩, (post_iff_neg h₁ h₂ hp).2 he⟩)

theorem higher_threshold_worse [Fintype E] {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ)
    {t : ℝ} {e : E}
    (hp : 0 < T.pG e + T.pI e) (ht : T.post e ≤ t) (he : T.tOf φ < T.post e) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (T.ruleAt t)) < C.value n φ (T.law (T.ruleAt (T.tOf φ))) := by
  rw [T.eventually_lt_iff, T.gain_ruleAt h₁ h₂]
  exact sum_lt_sum_pos _ _ (Or.inr ⟨e, fun hm => absurd (mem_filter.1 hm).2 (not_lt.2 ht),
    (post_iff h₁ h₂ hp).2 he⟩)

structure Severe (T : Trial C E) : Prop where
  start : T.wA ≤ T.wV
  finish : T.wA - T.pen ≤ T.wV - T.harm

structure VictimSevere (T : Trial C E) : Prop where
  start : T.wV ≤ T.wA
  finish : T.wV - T.harm ≤ T.wA - T.pen

theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wA - φ (T.wA - T.pen) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.pen_pos]))

theorem net_compare (φ : ℝ → ℝ) (e : E) :
    T.pen * T.net φ e - (φ T.wA - φ (T.wA - T.pen)) * T.net id e =
      C.chance T.victim * T.pG e *
        (T.pen * (φ T.wV - φ (T.wV - T.harm)) - T.harm * (φ T.wA - φ (T.wA - T.pen))) := by
  simp only [net, cost₁, cost₂, id]
  ring

theorem severe_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.Severe) (e : E) :
    T.pen * T.net φ e ≤ (φ T.wA - φ (T.wA - T.pen)) * T.net id e :=
  crim_severe_net hφ T.pen_pos T.harm_pos hS.finish hS.start (C.chance_pos _).le (T.pG_nonneg e)

theorem victimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.VictimSevere) (e : E) :
    (φ T.wA - φ (T.wA - T.pen)) * T.net id e ≤ T.pen * T.net φ e :=
  crim_victimSevere_net hφ T.pen_pos T.harm_pos hS.finish hS.start (C.chance_pos _).le (T.pG_nonneg e)

theorem thr_subset [Fintype E] (hS : T.Severe) {φ : ℝ → ℝ} (hφ : Chooser φ) : T.thr φ ⊆ T.thr id := by
  intro e he
  have hpos : 0 < T.net φ e := (mem_filter.1 he).2
  refine mem_filter.2 ⟨mem_univ e, ?_⟩
  by_contra hn
  push Not at hn
  have h1 := T.severe_net hφ hS e
  have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hn
  have h3 := mul_pos T.pen_pos hpos
  linarith

theorem severe_raises (hS : T.Severe) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    T.tOf id ≤ T.tOf φ := by
  have hch := chord_le hφ T.pen_pos T.harm_pos hS.finish hS.start
  have hsum : T.cost₁ φ + T.cost₂ φ = C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    simp only [cost₂]
    ring
  have hA : 0 ≤ T.cost₁ φ := mul_nonneg (C.chance_pos _).le (T.lossA_nonneg hφ)
  have hpos : 0 < C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    rw [← hsum]
    linarith
  rw [tOf_id, tOf, hsum, div_le_div_iff₀ (mul_pos (C.chance_pos _) T.harm_pos) hpos]
  simp only [cost₁]
  have hχ : 0 ≤ C.chance T.accused * C.chance T.victim :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hch hχ]

theorem victimSevere_lowers (hS : T.VictimSevere) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    T.tOf φ ≤ T.tOf id := by
  have hch := chord_le hφ T.harm_pos T.pen_pos hS.finish hS.start
  have hsum : T.cost₁ φ + T.cost₂ φ = C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    simp only [cost₂]
    ring
  have hA : 0 ≤ T.cost₁ φ := mul_nonneg (C.chance_pos _).le (T.lossA_nonneg hφ)
  have hpos : 0 < C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    rw [← hsum]
    linarith
  rw [tOf_id, tOf, hsum, div_le_div_iff₀ hpos (mul_pos (C.chance_pos _) T.harm_pos)]
  simp only [cost₁]
  have hχ : 0 ≤ C.chance T.accused * C.chance T.victim :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hch hχ]

theorem floor (hS : T.Severe) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) :
    0 ≤ T.net id e :=
  gain_floor T.value_eq_max hj he (T.law_feasible _) fun hneg φ hφ => by
    have h1 := T.severe_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossA_nonneg hφ) hneg.le
    nlinarith [T.pen_pos]

theorem floor_post (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} (hj : C.Justified (T.law r))
    {e : E} (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) : T.tOf id ≤ T.post e := by
  by_contra hlt
  push Not at hlt
  exact absurd (T.floor hS hj he) (not_le.2 ((post_iff_neg T.cost₁_id_pos h₂ hp).2 hlt))

theorem not_justified_of_post_lt (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {e : E}
    (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) (hlt : T.post e < T.tOf id) : ¬ C.Justified (T.law r) :=
  fun hj => absurd (T.floor_post hS h₂ hj he hp) (not_le.2 hlt)

theorem ceiling (hS : T.VictimSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (hpos : 0 < T.net id e) : e ∈ r :=
  gain_ceiling T.value_eq_max hj (T.law_feasible _) (fun hpos φ hφ => by
    have h1 := T.victimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossA_nonneg hφ) hpos.le
    nlinarith [T.pen_pos]) hpos

open Classical in

theorem sum_pG [Fintype E] : ∑ e, T.pG e = ∑ s ∈ C.states.filter (C.bad · T.accused), C.prob s := by
  simp only [pG]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s T.accused <;> simp [hb]

open Classical in

theorem sum_pI [Fintype E] :
    ∑ e, T.pI e = ∑ s ∈ C.states.filter (fun s => ¬ C.bad s T.accused), C.prob s := by
  simp only [pI]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s T.accused <;> simp [hb]

theorem prior_eq (hE : C.EqualBadChance) [Fintype E] {E' : Type} [DecidableEq E'] [Fintype E'] (T' : Trial C E') :
    ∑ e, T.pG e = ∑ e, T'.pG e := by
  rw [T.sum_pG, T'.sum_pG]
  exact hE _ _ T.accused_actor T'.accused_actor

theorem prior_below_iff [Fintype E] (h₂ : 0 < T.cost₂ id) (hp : 0 < ∑ e, T.pG e + ∑ e, T.pI e) :
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ↔
      (∑ e, T.pG e) / (∑ e, T.pG e + ∑ e, T.pI e) < T.tOf id := by
  rw [← sub_neg]
  exact post_iff_neg T.cost₁_id_pos h₂ hp

theorem needs_evidence [Fintype E] (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e')
    {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hposs : 0 < T.pG e + T.pI e) :
    T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e' := by
  have hf := T.floor hS hj he
  have h₁ := T.cost₁_id_pos
  have hG : 0 ≤ ∑ e', T.pG e' := sum_nonneg fun e' _ => T.pG_nonneg e'
  have hI : 0 ≤ ∑ e', T.pI e' := sum_nonneg fun e' _ => T.pI_nonneg e'
  have hg := T.pG_nonneg e
  unfold net at hf
  rcases (T.pI_nonneg e).eq_or_lt with hi0 | hi0
  · rw [← hi0] at hposs ⊢
    have hIpos : 0 < ∑ e', T.pI e' := by nlinarith
    rw [zero_mul]
    exact mul_pos (by linarith) hIpos
  · nlinarith [mul_lt_mul_of_pos_left hp hi0, mul_le_mul_of_nonneg_left hf hI]

theorem acquits_without_evidence [Fintype E] [Subsingleton E] (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e')
    {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ := by
  rcases r.eq_empty_or_nonempty with h | ⟨e, he⟩
  · exact h
  · exfalso
    have hG : ∑ e', T.pG e' = T.pG e := Fintype.sum_subsingleton _ e
    have hI : ∑ e', T.pI e' = T.pI e := Fintype.sum_subsingleton _ e
    have h₁ := T.cost₁_id_pos
    have hp' := hp
    rw [hG, hI] at hp'
    have hIpos : 0 < T.pI e := by nlinarith [T.pG_nonneg e]
    have := T.needs_evidence hS h₂ hp hj he (by linarith [T.pG_nonneg e])
    rw [hG, hI] at this
    linarith [mul_comm (T.pI e) (T.pG e)]

end Trial

noncomputable def measureThr (φ : ℝ → ℝ) (χA χV wA wV c h : ℝ) : ℝ :=
  χA * (φ wA - φ (wA - c)) / (χV * (φ wV - φ (wV - h)))

theorem tOf_eq {E : Type} [DecidableEq E] (T : Trial C E) (φ : ℝ → ℝ) :
    T.tOf φ = measureThr φ (C.chance T.accused) (C.chance T.victim) T.wA T.wV T.pen T.harm := by
  unfold Trial.tOf Trial.cost₂ measureThr Trial.cost₁
  congr 1
  ring

theorem measureThr_id (χA χV wA wV c h : ℝ) :
    measureThr id χA χV wA wV c h = χA * c / (χV * h) := by
  unfold measureThr
  simp only [id]
  congr 1 <;> ring

theorem measureThr_mono {φ : ℝ → ℝ} (hφ : Monotone φ) {χA χV wA wV c c' h : ℝ} (hχA : 0 ≤ χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) (hcc : c ≤ c') :
    measureThr φ χA χV wA wV c h ≤ measureThr φ χA χV wA wV c' h := by
  unfold measureThr
  rw [div_le_div_iff₀ hD hD]
  have h1 : φ (wA - c') ≤ φ (wA - c) := hφ (by linarith)
  have h2 : χA * (φ wA - φ (wA - c)) ≤ χA * (φ wA - φ (wA - c')) :=
    mul_le_mul_of_nonneg_left (by linarith) hχA
  exact mul_le_mul_of_nonneg_right h2 hD.le

section Prior

variable {E : Type} [DecidableEq E] [Fintype E]

open Classical in

theorem Trial.sum_pG_add_sum_pI (T : Trial C E) :
    ∑ e, T.pG e + ∑ e, T.pI e = ∑ s ∈ C.states, C.prob s := by
  simp only [Trial.pG, Trial.pI, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (T.ev s)]
  · by_cases hb : C.bad s T.accused <;> simp [hb]
  · intro e _ he
    have : ¬ T.ev s = e := fun h => he h.symm
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in

theorem Trial.prior_lt_half (hG : BadMinority C) (T : Trial C E) : ∑ e, T.pG e < ∑ e, T.pI e := by
  have h1 := Trial.sum_pG_add_sum_pI T
  have h2 := hG.lt_half T.accused T.accused_actor
  have h3 : ∑ e, T.pG e = C.pBad T.accused := by
    rw [T.sum_pG]
    rfl
  linarith

theorem Trial.prior_below_of_badMinority (hG : BadMinority C) (T : Trial C E)
    (hc : T.cost₂ id ≤ T.cost₁ id) : T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e := by
  have hlt := Trial.prior_lt_half hG T
  have hG0 : 0 ≤ ∑ e, T.pG e := Finset.sum_nonneg fun e _ => T.pG_nonneg e
  have h₁ := T.cost₁_id_pos
  nlinarith [mul_le_mul_of_nonneg_right hc hG0]

theorem Trial.acquits_of_badMinority [Subsingleton E] (hG : BadMinority C) (T : Trial C E) (hS : T.Severe)
    (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id) {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ :=
  T.acquits_without_evidence hS h₂ (Trial.prior_below_of_badMinority hG T hc) hj

theorem Trial.needs_evidence_of_badMinority (hG : BadMinority C) (T : Trial C E) (hS : T.Severe)
    (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (he : e ∈ r) (hposs : 0 < T.pG e + T.pI e) : T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e' :=
  T.needs_evidence hS h₂ (Trial.prior_below_of_badMinority hG T hc) hj he hposs

end Prior

structure Sanctions (C : Contract W) extends Announcements C where
  sanction : C.Law → C.State → W.Being → ℝ
  prescribed : C.Law → C.State → W.Being → ℝ
  prescribed_ann : ∀ l l' s b, ann l = ann l' → C.act l s = C.act l' s →
    prescribed l s b = prescribed l' s b
  prosp : C.Law → C.Law
  prosp_feasible : ∀ l ∈ C.feasible, prosp l ∈ C.feasible
  ann_prosp : ∀ l, ann (prosp l) = ann l
  sanction_prosp : ∀ l s b, sanction (prosp l) s b = min (sanction l s b) (prescribed l s b)

def Sanctions.Retroactive (S : Sanctions C) (l : C.Law) : Prop := ∃ s b, S.prescribed l s b < S.sanction l s b

structure Announced (S : Sanctions C) : Prop where
  conduct : ∀ l l', S.ann l = S.ann l' → C.act l = C.act l'

structure CostOnly (S : Sanctions C) : Prop where
  outcome : ∃ out : C.State → (W.Being → C.Action) → W.Being → ℝ,
    ∀ l s b, C.welfare l s b = out s (C.act l s) b - S.sanction l s b

theorem deters_nothing {S : Sanctions C} (hA : Announced S) (l : C.Law) : C.act (S.prosp l) = C.act l :=
  hA.conduct _ _ (S.ann_prosp l)

theorem prosp_superior {S : Sanctions C} (hA : Announced S) (hC : CostOnly S) {l : C.Law}
    (hr : S.Retroactive l) : C.Superior (S.prosp l) l := by
  apply Contract.superior_of_paretoBetter
  obtain ⟨out, hout⟩ := hC.outcome
  have hw : ∀ s b, C.welfare (S.prosp l) s b =
      C.welfare l s b + (S.sanction l s b - S.sanction (S.prosp l) s b) := by
    intro s b
    rw [hout, hout, deters_nothing hA l]
    ring
  refine ⟨fun s b => ?_, ?_⟩
  · rw [hw, S.sanction_prosp]
    have := min_le_left (S.sanction l s b) (S.prescribed l s b)
    linarith
  · obtain ⟨s, b, hlt⟩ := hr
    refine ⟨s, b, ?_⟩
    rw [hw, S.sanction_prosp, min_eq_right hlt.le]
    linarith

theorem nulla_poena {S : Sanctions C} (hA : Announced S) (hC : CostOnly S) {l : C.Law} (h : C.Justified l) :
    ∀ s b, S.sanction l s b ≤ S.prescribed l s b := by
  intro s b
  by_contra hlt
  push Not at hlt
  exact h.2 _ (S.prosp_feasible l h.1) (prosp_superior hA hC ⟨s, b, hlt⟩)

noncomputable def _root_.Lex.Contract.Ledger.ofCostOnly {S : Sanctions C} (h : CostOnly S) : Contract.Ledger C where
  out := h.outcome.choose
  burden := S.sanction
  receipt _ _ _ := 0
  welfare_eq l s b := by rw [h.outcome.choose_spec l s b]; ring

open Classical in

structure Verdicts (C : Contract W) (l l' : C.Law) where
  accused : W.Being
  victim : W.Being
  ne : accused ≠ victim
  off : C.State → Prop
  off' : C.State → Prop
  conv : C.State → Prop
  conv' : C.State → Prop
  wA : ℝ
  pen : ℝ
  wV : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  acc : ∀ s, C.welfare l s accused = wA - if conv s then pen else 0
  acc' : ∀ s, C.welfare l' s accused = wA - if conv' s then pen else 0
  vic : ∀ s, C.welfare l s victim = wV - if off s ∧ ¬ conv s then harm else 0
  vic' : ∀ s, C.welfare l' s victim = wV - if off' s ∧ ¬ conv' s then harm else 0
  other : ∀ s b, b ≠ accused → b ≠ victim → C.welfare l' s b = C.welfare l s b

namespace Verdicts

open Classical

variable {l l' : C.Law} (V : Verdicts C l l')

noncomputable def dConv : ℝ :=
  ∑ s ∈ C.states, C.prob s * ((if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0))

noncomputable def dHarm : ℝ :=
  ∑ s ∈ C.states, C.prob s *
    ((if V.off s ∧ ¬ V.conv s then 1 else 0) - (if V.off' s ∧ ¬ V.conv' s then 1 else 0))

noncomputable def lossA (φ : ℝ → ℝ) : ℝ := φ V.wA - φ (V.wA - V.pen)

noncomputable def lossV (φ : ℝ → ℝ) : ℝ := φ V.wV - φ (V.wV - V.harm)

noncomputable def D (φ : ℝ → ℝ) : ℝ :=
  C.chance V.accused * V.lossA φ * V.dConv + C.chance V.victim * V.lossV φ * V.dHarm

noncomputable def U : ℝ := C.chance V.accused * V.pen * V.dConv + C.chance V.victim * V.harm * V.dHarm

theorem D_id : V.D id = V.U := by
  simp only [D, U, lossA, lossV, id, sub_sub_cancel]

theorem outside {s : C.State} {b : W.Being} (hb : b ∉ ({V.accused, V.victim} : Finset W.Being)) :
    C.welfare l' s b = C.welfare l s b := by
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact V.other s b hb.1 hb.2

theorem delta_eq (φ : ℝ → ℝ) : C.delta {V.accused, V.victim} φ l' l = V.D φ := by
  unfold Contract.delta D dConv dHarm lossA lossV
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair V.ne, V.acc, V.acc', V.vic, V.vic']
  by_cases h1 : V.conv s <;> by_cases h2 : V.conv' s <;> by_cases h3 : V.off s <;>
    by_cases h4 : V.off' s <;> simp [h1, h2, h3, h4] <;> ring

theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ V.lossA φ :=
  sub_nonneg.2 (hφ.1 (by linarith [V.pen_pos]))

theorem lossV_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ V.lossV φ :=
  sub_nonneg.2 (hφ.1 (by linarith [V.harm_pos]))

theorem superior_of_D (h : ∀ φ, Chooser φ → 0 ≤ V.D φ) (hU : 0 < V.U) : C.Superior l' l :=
  Contract.superior_of_delta _ (fun _ _ hb => V.outside hb) (fun φ hφ => by rw [delta_eq]; exact h φ hφ)
    (by rw [delta_eq, D_id]; exact hU)

theorem prefers_of_D (h : ∀ φ, Chooser φ → 0 ≤ V.D φ) : C.Prefers l' l :=
  Contract.prefers_of_delta _ (fun _ _ hb => V.outside hb) (fun φ hφ => by rw [delta_eq]; exact h φ hφ)

theorem not_superior_of_D {φ : ℝ → ℝ} (hφ : Chooser φ) (h : V.D φ < 0) : C.Superior l' l → False :=
  Contract.not_superior_of_delta (S := {V.accused, V.victim}) (fun _ _ hb => (V.outside hb).symm) hφ
    (by rw [Contract.delta_swap, delta_eq]; linarith)

theorem not_superior_of_U (hU : V.U < 0) : C.Superior l' l → False :=
  V.not_superior_of_D chooser_id (by rw [D_id]; exact hU)

theorem superior_of_both (hC : 0 ≤ V.dConv) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) : C.Superior l' l :=
  V.superior_of_D (fun φ hφ => by
    unfold D
    have := C.chance_pos V.accused
    have := C.chance_pos V.victim
    have := V.lossA_nonneg hφ
    have := V.lossV_nonneg hφ
    positivity) hU

structure Severe (V : Verdicts C l l') : Prop where
  start : V.wA ≤ V.wV
  finish : V.wA - V.pen ≤ V.wV - V.harm

structure VictimSevere (V : Verdicts C l l') : Prop where
  start : V.wV ≤ V.wA
  finish : V.wV - V.harm ≤ V.wA - V.pen

theorem bound_identity (φ : ℝ → ℝ) :
    V.pen * V.D φ - V.lossA φ * V.U =
      C.chance V.victim * (V.dHarm * (V.pen * V.lossV φ - V.harm * V.lossA φ)) := by
  simp only [D, U]
  ring

theorem bound_severe (hS : V.Severe) (hH : V.dHarm ≤ 0) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    V.lossA φ * V.U ≤ V.pen * V.D φ := by
  have hch := DueProcess.chord_le hφ V.pen_pos V.harm_pos hS.finish hS.start
  have := mul_nonneg (C.chance_pos V.victim).le (mul_nonneg_of_nonpos_of_nonpos hH
    (by unfold lossV lossA; linarith : V.pen * V.lossV φ - V.harm * V.lossA φ ≤ 0))
  linarith [V.bound_identity φ]

theorem bound_victimSevere (hS : V.VictimSevere) (hH : 0 ≤ V.dHarm) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    V.lossA φ * V.U ≤ V.pen * V.D φ := by
  have hch := DueProcess.chord_le hφ V.harm_pos V.pen_pos hS.finish hS.start
  have := mul_nonneg (C.chance_pos V.victim).le (mul_nonneg hH
    (by unfold lossV lossA; linarith : 0 ≤ V.pen * V.lossV φ - V.harm * V.lossA φ))
  linarith [V.bound_identity φ]

theorem D_nonneg_of_bound {φ : ℝ → ℝ} (hφ : Chooser φ) (hb : V.lossA φ * V.U ≤ V.pen * V.D φ)
    (hU : 0 ≤ V.U) : 0 ≤ V.D φ := by
  have := mul_nonneg (V.lossA_nonneg hφ) hU
  by_contra h
  have := mul_neg_of_pos_of_neg V.pen_pos (not_le.1 h)
  linarith

theorem superior_of_severe (hS : V.Severe) (hH : V.dHarm ≤ 0) (hU : 0 < V.U) : C.Superior l' l :=
  V.superior_of_D (fun _ hφ => V.D_nonneg_of_bound hφ (V.bound_severe hS hH hφ) hU.le) hU

theorem superior_of_victimSevere (hS : V.VictimSevere) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) :
    C.Superior l' l :=
  V.superior_of_D (fun _ hφ => V.D_nonneg_of_bound hφ (V.bound_victimSevere hS hH hφ) hU.le) hU

theorem prefers_iff_of_severe (hS : V.Severe) (hH : V.dHarm ≤ 0) : C.Prefers l' l ↔ 0 ≤ V.U := by
  constructor
  · intro hp
    obtain ⟨n, h1, h2⟩ := ((hp.apply id chooser_id).and
      (Contract.eventually_value_sub {V.accused, V.victim} (fun _ _ hb => V.outside hb) id)).exists
    rw [delta_eq, D_id] at h2
    linarith
  · intro hU
    exact V.prefers_of_D fun φ hφ => V.D_nonneg_of_bound hφ (V.bound_severe hS hH hφ) hU

noncomputable def dG : ℝ :=
  ∑ s ∈ C.states, if C.bad s V.accused then
    C.prob s * ((if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0)) else 0

noncomputable def dI : ℝ :=
  ∑ s ∈ C.states, if C.bad s V.accused then 0 else
    C.prob s * ((if V.conv s then 1 else 0) - (if V.conv' s then 1 else 0))

def OffBad : Prop := (∀ s, V.off s ↔ C.bad s V.accused) ∧ ∀ s, V.off' s ↔ C.bad s V.accused

theorem dConv_eq : V.dConv = V.dI + V.dG := by
  unfold dConv dI dG
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem dHarm_eq (h : V.OffBad) : V.dHarm = -V.dG := by
  unfold dHarm dG
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s V.accused
  · have h1 := (h.1 s).2 hb
    have h2 := (h.2 s).2 hb
    by_cases c1 : V.conv s <;> by_cases c2 : V.conv' s <;> simp [hb, h1, h2, c1, c2]
  · have h1 : ¬ V.off s := fun h' => hb ((h.1 s).1 h')
    have h2 : ¬ V.off' s := fun h' => hb ((h.2 s).1 h')
    simp [hb, h1, h2]

theorem U_eq (h : V.OffBad) :
    V.U = C.chance V.accused * V.pen * V.dI -
      (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG := by
  rw [U, dConv_eq, V.dHarm_eq h]
  ring

theorem silence_superior (V : Verdicts C l l') (hO : V.OffBad) (hS : V.Severe) (hG : 0 ≤ V.dG)
    (hw : (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG <
      C.chance V.accused * V.pen * V.dI) : C.Superior l' l :=
  V.superior_of_severe hS (by rw [V.dHarm_eq hO]; linarith) (by rw [V.U_eq hO]; linarith)

theorem silence_not_superior (V : Verdicts C l l') (hO : V.OffBad)
    (hw : C.chance V.accused * V.pen * V.dI <
      (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG) : C.Superior l' l → False :=
  V.not_superior_of_U (by rw [V.U_eq hO]; linarith)

theorem liability_beats_exclusion (V : Verdicts C l l') (hO : V.OffBad) (hS : V.VictimSevere)
    (hI : V.dI = 0) (hG : V.dG < 0) (hgain : C.chance V.accused * V.pen < C.chance V.victim * V.harm) :
    C.Superior l' l :=
  V.superior_of_victimSevere hS (by rw [V.dHarm_eq hO]; linarith)
    (by rw [V.U_eq hO, hI]; nlinarith)

theorem privilege_superior (V : Verdicts C l l') (hC : 0 ≤ V.dConv) (hH : 0 ≤ V.dHarm) (hU : 0 < V.U) :
    C.Superior l' l :=
  V.superior_of_both hC hH hU

end Verdicts

section Models

open Classical in

noncomputable abbrev mk {n : ℕ} (L S A : Type) [Fintype S] [Nonempty S] [DecidableEq A]
    (prob : S → ℝ) (prob_pos : ∀ s, 0 < prob s) (bad : S → Fin n → Prop)
    (some_bad : ∀ s, ∃ b, bad s b) (some_good : ∀ s, ∃ b, ¬ bad s b)
    (bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s)
    (σ : L → S → Fin n → ℝ) (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → S → Fin n → A) :
    Contract (humans n) :=
  Assemble.assemble L Set.univ
    { State := S, states := univ, prob := prob, prob_pos := prob_pos, bad := bad, some_bad := some_bad
      some_good := fun s => (some_good s).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => bad_possible b
      standing_split := fun L => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
        exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.pain σ σ_nonneg fun _ _ _ h => absurd trivial h)
    { Action := A, act := act
      payoffIf := fun l s b x => if x = act l s b then -σ l s b else -σ l s b - 1
      malice := fun _ _ _ => 0, malice_nonneg := fun _ _ _ => le_rfl, malice_good := fun _ _ _ _ => rfl
      payoff_act := fun _ _ _ => by simp, selfish := fun _ _ => True
      self_interest := fun l s b _ _ x => by
        have e : (if act l s b = act l s b then -σ l s b else -σ l s b - 1) = -σ l s b := by simp
        rw [e]
        split_ifs <;> linarith
      mostly_selfish := fun b hb => Assemble.Veil.lt_two_mul_filter _ b hb _ fun _ => trivial }
    (.basic (chk := False) (nd := ∅))

open Classical in

theorem mk_equalBadChance {n : ℕ} {L S A : Type} [Fintype S] [Nonempty S] [DecidableEq A] {prob : S → ℝ} {prob_pos : ∀ s, 0 < prob s} {bad : S → Fin n → Prop} {some_bad : ∀ s, ∃ b, bad s b} {some_good : ∀ s, ∃ b, ¬ bad s b} {bad_possible : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b} {bad_chance_eq : ∀ b b', ∑ s ∈ univ.filter (bad · b), prob s = ∑ s ∈ univ.filter (bad · b'), prob s} {σ : L → S → Fin n → ℝ} {σ_nonneg : ∀ l s b, 0 ≤ σ l s b} {act : L → S → Fin n → A} :
    (mk L S A prob prob_pos bad some_bad some_good bad_possible bad_chance_eq σ σ_nonneg act).EqualBadChance := fun b b' _ _ => bad_chance_eq b b'

noncomputable abbrev mk2 (L A : Type) [DecidableEq A] (σ : L → Fin 2 → Fin 2 → ℝ)
    (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin 2 → Fin 2 → A) : Contract (humans 2) :=
  mk L (Fin 2) A (fun _ => 1) (fun _ => one_pos) (fun s b => s = b) (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, fin2_ne_succ s⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp)
    σ σ_nonneg act

theorem mk2_value {L A : Type} [DecidableEq A] (σ : L → Fin 2 → Fin 2 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (act : L → Fin 2 → Fin 2 → A) (n : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk2 L A σ hσ act).value n φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

section Court

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]

noncomputable abbrev court (q : Fin 2 → E → ℝ) (hq : ∀ k e, 0 < q k e) (hsym : ∑ e, q 0 e = ∑ e, q 1 e)
    {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (hv : v ≤ 0) (hh : 0 ≤ h) : Contract (humans 2) :=
  mk (Finset E) (Fin 2 × E) Unit (fun s => q s.1 s.2) (fun s => hq s.1 s.2) (fun s b => s.1 = b)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fin2_ne_succ s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary E), rfl⟩, (b + 1, Classical.arbitrary E), fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp [hsym])
    (fun r s b => if b = 0 then -a + (if s.2 ∈ r then c else 0)
      else -v + (if s.1 = 0 ∧ s.2 ∉ r then h else 0))
    (fun r s b => by split_ifs <;> linarith) (fun _ _ _ => ())

noncomputable def courtTrial (q : Fin 2 → E → ℝ) (hq : ∀ k e, 0 < q k e) (hsym : ∑ e, q 0 e = ∑ e, q 1 e)
    {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h) :
    Trial (court q hq hsym ha hc.le hv hh.le) E where
  ev s := s.2
  accused := 0
  victim := 1
  accused_actor := trivial
  accused_ne_victim := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := a
  pen := c
  wV := v
  harm := h
  pen_pos := hc
  harm_pos := hh
  welfare_accused r s := by
    by_cases h2 : s.2 ∈ r <;> simp [h2]
    ring
  welfare_victim r s := by
    by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2 ∈ r <;> simp [h1, h2]
    ring
  welfare_other r s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

variable (q : Fin 2 → E → ℝ) (hq : ∀ k e, 0 < q k e) (hsym : ∑ e, q 0 e = ∑ e, q 1 e)
  {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h)

theorem courtTrial_pG (e : E) : (courtTrial q hq hsym ha hc hv hh).pG e = q 0 e := by
  simp [Trial.pG, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem courtTrial_pI (e : E) : (courtTrial q hq hsym ha hc hv hh).pI e = q 1 e := by
  simp [Trial.pI, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem courtTrial_cost₁ (φ : ℝ → ℝ) : (courtTrial q hq hsym ha hc hv hh).cost₁ φ = φ a - φ (a - c) := by
  simp [Trial.cost₁, courtTrial]

theorem courtTrial_cost₂ (φ : ℝ → ℝ) :
    (courtTrial q hq hsym ha hc hv hh).cost₂ φ = (φ v - φ (v - h)) - (φ a - φ (a - c)) := by
  simp [Trial.cost₂, Trial.cost₁, courtTrial]

end Court

noncomputable abbrev C1 : Contract (humans 2) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl zero_le_one le_rfl (by norm_num)

noncomputable abbrev T1 : Trial C1 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl one_pos le_rfl (by norm_num)

theorem T1_net (φ : ℝ → ℝ) : T1.net φ () = (φ 0 - φ (0 - 3 / 2)) - 2 * (φ 0 - φ (0 - 1)) := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂]
  ring

theorem T1_justified : C1.Justified (T1.law univ) := by
  refine ⟨T1.law_feasible _, fun l _ hsup => ?_⟩
  rcases Finset.eq_empty_or_nonempty l with h | ⟨u, hu⟩
  · subst h
    have := ((T1.superior_iff ∅ univ).1 hsup).1 _ (chooser_min (-1))
    simp only [Trial.gain, sum_empty, univ_unique, sum_singleton] at this
    rw [T1_net] at this
    norm_num [min_def] at this
  · have : l = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst this
    exact superior_irrefl _ hsup

theorem severe_needed : ∃ (C : Contract (humans 2)) (T : Trial C Unit) (r : Finset Unit),
    T.VictimSevere ∧ ¬ T.Severe ∧ 0 < T.cost₂ id ∧
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r ≠ ∅ ∧ ∃ e ∈ r, T.net id e < 0 := by
  refine ⟨C1, T1, univ, ⟨le_rfl, by norm_num [courtTrial]⟩, fun h => ?_, ?_, ?_, T1_justified,
    univ_nonempty.ne_empty, (), mem_univ _, ?_⟩
  · have := h.finish
    norm_num [courtTrial] at this
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁,
      courtTrial_cost₂]
    norm_num
  · rw [T1_net]
    norm_num

noncomputable abbrev C2 : Contract (humans 2) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := -2) (c := 1) (v := 0) (h := 3)
    (by norm_num) zero_le_one le_rfl (by norm_num)

noncomputable abbrev T2 : Trial C2 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl (a := -2) (c := 1) (v := 0) (h := 3)
    (by norm_num) one_pos le_rfl (by norm_num)

theorem T2_net : T2.net id () = 1 := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

theorem prior_needed : ∃ (C : Contract (humans 2)) (T : Trial C Unit) (r : Finset Unit),
    T.Severe ∧ 0 < T.cost₂ id ∧ ¬ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r ≠ ∅ := by
  have hthr : T2.thr id = univ := eq_univ_of_forall fun e => by
    cases e
    exact mem_filter.2 ⟨mem_univ _, by rw [T2_net]; norm_num⟩
  refine ⟨C2, T2, univ, ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩, ?_, ?_, ?_,
    univ_nonempty.ne_empty⟩
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁,
      courtTrial_cost₂, id]
    norm_num
  · rw [← hthr]
    exact T2.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      cases e
      rw [T2_net]
      norm_num

noncomputable def q3 (k : Fin 2) (e : Bool) : ℝ := if k = 0 then (if e then 9 else 1) else (if e then 1 else 9)

theorem q3_pos (k : Fin 2) (e : Bool) : 0 < q3 k e := by
  unfold q3
  split_ifs <;> norm_num

theorem q3_sym : ∑ e, q3 0 e = ∑ e, q3 1 e := by
  simp [q3]
  norm_num

noncomputable abbrev C3 : Contract (humans 2) :=
  court q3 q3_pos q3_sym (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

noncomputable abbrev T3 : Trial C3 Bool :=
  courtTrial q3 q3_pos q3_sym (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

theorem T3_net_true : T3.net id true = 7 := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

theorem T3_net_false : T3.net id false = -17 := by
  simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

theorem T3_thr : T3.thr id = {true} := by
  ext e
  cases e <;> simp [Trial.thr, T3_net_true, T3_net_false]

theorem T3_tOf : T3.tOf id = 2 / 3 := by
  simp only [Trial.tOf, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

theorem T3_post_true : T3.post true = 9 / 10 := by
  simp only [Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

theorem T3_post_false : T3.post false = 1 / 10 := by
  simp only [Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

theorem T3_severe : T3.Severe := ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩

theorem T3_justified : C3.Justified (T3.law {true}) := by
  rw [← T3_thr]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
    cases e
    · rw [T3_net_false]; norm_num
    · rw [T3_net_true]; norm_num

theorem trial_consistent : ∃ (C : Contract (humans 2)) (T : Trial C Bool) (r : Finset Bool),
    T.Severe ∧ 0 < T.cost₂ id ∧ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r = {true} ∧ T.tOf id = 2 / 3 ∧ T.post true = 9 / 10 ∧
    T.post false = 1 / 10 := by
  refine ⟨C3, T3, {true}, T3_severe, ?_, ?_, T3_justified, rfl, T3_tOf, T3_post_true, T3_post_false⟩
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [Fintype.sum_bool, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
    norm_num

theorem T3_net_min (e : Bool) : T3.net (fun x => min x (-4)) e < 0 := by
  cases e <;>
    simp only [Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, q3] <;>
    norm_num [min_def]

theorem T3_acquit_justified : C3.Justified (T3.law ∅) := by
  have h : T3.thr (fun x => min x (-4)) = ∅ := filter_false_of_mem fun e _ => not_lt.2 (T3_net_min e).le
  rw [← h]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) (chooser_min (-4)) fun e => (T3_net_min e).ne

theorem T3_justified_iff (r : Finset Bool) : C3.Justified (T3.law r) ↔ r = ∅ ∨ r = {true} := by
  constructor
  · intro hj
    have hf : false ∉ r := fun he => by
      have := T3.floor T3_severe hj he
      rw [T3_net_false] at this
      norm_num at this
    refine subset_singleton_iff.1 fun e he => ?_
    cases e
    · exact absurd he hf
    · exact mem_singleton_self _
  · rintro (rfl | rfl)
    · exact T3_acquit_justified
    · exact T3_justified

def actR0 (l : Bool × Bool) (s b : Fin 2) : Bool := decide (b = s ∧ l.1 = false)

noncomputable def sanR0 (l : Bool × Bool) (s b : Fin 2) : ℝ :=
  if l.2 = true ∧ l.1 = false ∧ b = s then 1 else 0

noncomputable def σR0 (l : Bool × Bool) (s b : Fin 2) : ℝ :=
  (if b ≠ s ∧ l.1 = false then 4 else 0) + sanR0 l s b

theorem sanR0_nonneg (l : Bool × Bool) (s b : Fin 2) : 0 ≤ sanR0 l s b := by
  unfold sanR0
  split_ifs <;> norm_num

theorem σR0_nonneg (l : Bool × Bool) (s b : Fin 2) : 0 ≤ σR0 l s b := by
  have := sanR0_nonneg l s b
  unfold σR0
  split_ifs <;> linarith

noncomputable abbrev CR0 : Contract (humans 2) := mk2 (Bool × Bool) Bool σR0 σR0_nonneg actR0

noncomputable def SR0 : Sanctions CR0 where
  Ann := Bool
  ann l := l.1
  sanction := sanR0
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp l := (l.1, false)
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR0_nonneg l s b)]
    simp [sanR0]

noncomputable def outR (_ : Fin 2) (f : Fin 2 → Bool) (b : Fin 2) : ℝ := if f (b + 1) = true then -4 else 0

theorem retro_consistent : ∃ (C : Contract (humans 2)) (S : Sanctions C), Announced S ∧ CostOnly S ∧
    (∃ l, C.Justified l ∧ ∀ s b, S.sanction l s b ≤ S.prescribed l s b) ∧
    ∃ l, S.Retroactive l ∧ ¬ C.Justified l := by
  have hA : Announced SR0 := ⟨fun l l' h => by
    change l.1 = l'.1 at h
    funext s b
    change actR0 l s b = actR0 l' s b
    simp only [actR0, h]⟩
  have hC : CostOnly SR0 := ⟨⟨outR, fun l s b => by
    change -σR0 l s b = outR s (actR0 l s) b - sanR0 l s b
    rcases l with ⟨x, y⟩
    fin_cases s <;> fin_cases b <;> cases x <;> cases y <;> simp [σR0, sanR0, actR0, outR]⟩⟩
  refine ⟨CR0, SR0, hA, hC, ⟨(true, false), ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le
    fun s b => ?_⟩, fun s b => ?_⟩, (false, true), ⟨0, 0, ?_⟩, fun hj => ?_⟩
  · change -σR0 l' s b ≤ -σR0 (true, false) s b
    have h1 : σR0 (true, false) s b = 0 := by simp [σR0, sanR0]
    have h2 := σR0_nonneg l' s b
    linarith
  · change sanR0 (true, false) s b ≤ 0
    simp [sanR0]
  · change (0 : ℝ) < sanR0 (false, true) 0 0
    simp [sanR0]
  · have := nulla_poena hA hC hj 0 0
    change sanR0 (false, true) 0 0 ≤ 0 at this
    norm_num [sanR0] at this

def actR1 (l : Bool) (s b : Fin 2) : Bool := decide (b = s ∧ (l = false ∨ s = 0))

noncomputable def sanR1 (l : Bool) (s b : Fin 2) : ℝ := if l = true ∧ s = 0 ∧ b = 0 then 1 else 0

noncomputable def σR1 (l : Bool) (s b : Fin 2) : ℝ :=
  (if b ≠ s ∧ (l = false ∨ s = 0) then 4 else 0) + sanR1 l s b

theorem sanR1_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ sanR1 l s b := by
  unfold sanR1
  split_ifs <;> norm_num

theorem σR1_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ σR1 l s b := by
  have := sanR1_nonneg l s b
  unfold σR1
  split_ifs <;> linarith

noncomputable abbrev CR1 : Contract (humans 2) := mk2 Bool Bool σR1 σR1_nonneg actR1

noncomputable def SR1 : Sanctions CR1 where
  Ann := Unit
  ann _ := ()
  sanction := sanR1
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp _ := false
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR1_nonneg l s b)]
    simp [sanR1]

theorem announced_needed : ∃ (C : Contract (humans 2)) (S : Sanctions C) (l : C.Law),
    CostOnly S ∧ ¬ Announced S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR1, SR1, true, ⟨⟨outR, fun l s b => ?_⟩⟩, fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    0, 0, ?_⟩
  · change -σR1 l s b = outR s (actR1 l s) b - sanR1 l s b
    fin_cases s <;> fin_cases b <;> cases l <;> simp [σR1, sanR1, actR1, outR]
  · have := congrFun (congrFun (h.conduct true false rfl) 1) 1
    change actR1 true 1 1 = actR1 false 1 1 at this
    exact absurd this (by decide)
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk2_value, mk2_value]
      norm_num [Fin.sum_univ_two, σR1, sanR1]
    · exact superior_irrefl _
  · change (0 : ℝ) < sanR1 true 0 0
    simp [sanR1]

def actR2 (_ : Bool) (s b : Fin 2) : Bool := decide (b = s)

noncomputable def sanR2 (l : Bool) (s b : Fin 2) : ℝ := if l = true ∧ b = s then 1 else 0

noncomputable def σR2 (l : Bool) (s b : Fin 2) : ℝ :=
  (if b ≠ s then (if l = true then 4 else 8) else 0) + sanR2 l s b

theorem sanR2_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ sanR2 l s b := by
  unfold sanR2
  split_ifs <;> norm_num

theorem σR2_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ σR2 l s b := by
  have := sanR2_nonneg l s b
  unfold σR2
  split_ifs <;> linarith

noncomputable abbrev CR2 : Contract (humans 2) := mk2 Bool Bool σR2 σR2_nonneg actR2

noncomputable def SR2 : Sanctions CR2 where
  Ann := Unit
  ann _ := ()
  sanction := sanR2
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp _ := false
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR2_nonneg l s b)]
    simp [sanR2]

theorem costOnly_needed : ∃ (C : Contract (humans 2)) (S : Sanctions C) (l : C.Law),
    Announced S ∧ ¬ CostOnly S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR2, SR2, true, ⟨fun _ _ _ => rfl⟩, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, 0, 0, ?_⟩
  · rintro ⟨⟨out, hout⟩⟩
    have h1 := hout true 0 1
    have h2 := hout false 0 1
    change -σR2 true 0 1 = out 0 (actR2 true 0) 1 - sanR2 true 0 1 at h1
    change -σR2 false 0 1 = out 0 (actR2 true 0) 1 - sanR2 false 0 1 at h2
    simp [σR2, sanR2] at h1 h2
    linarith
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk2_value, mk2_value]
      simp [Fin.sum_univ_two, σR2, sanR2]
      norm_num
    · exact superior_irrefl _
  · change (0 : ℝ) < sanR2 true 0 0
    simp [sanR2]

end Models

end Lex.DueProcess
