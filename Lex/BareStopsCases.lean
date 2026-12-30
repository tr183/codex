import Lex.BareStops
import Lex.Accountability
import Lex.Subsidiarity

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law} {E : C.State → Prop} {V Q : Finset W.Being} {h : W.Being → ℝ}
  {m : C.State → W.Being → ℝ}

theorem level_reaches (hj : C.Justified l) {reach G : Set W.Being} (hfacts : ∀ x ∈ G, x ∉ reach →
    ∃ l' ∈ C.feasible, ∃ (E : C.State → Prop) (V Q : Finset W.Being) (h : W.Being → ℝ) (m : C.State → W.Being → ℝ),
      x ∈ V ∧ Stops C l l' E V Q h m ∧ cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : G ⊆ reach := by
  intro x hx
  by_contra hn
  obtain ⟨l', hf, E, V, Q, h, m, -, hS, hlt⟩ := hfacts x hx hn
  exact stops_not_justified hf hS hlt hj

theorem level_in_time (hj : C.Justified l) (hf : l' ∈ C.feasible) {delay resp : ℝ} (hlate : resp < delay → Stops C l l' E V Q h m)
    (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : delay ≤ resp := by
  by_contra hn
  exact stops_not_justified hf (hlate (not_le.1 hn)) hlt hj

theorem mars_not_justified (hf : l' ∈ C.feasible) {d resp : ℝ} (hd : 5.46e10 ≤ d) (hr : resp ≤ 180)
    (hlate : resp < d / Subsidiarity.lightSpeed → Stops C l l' E V Q h m)
    (hlt : cost C Q m < Checks.mass C E * BareChecks.harmAt C h V) : ¬ C.Justified l :=
  stops_not_justified hf (hlate (hr.trans_lt (Subsidiarity.delay_gt_180 hd))) hlt

theorem keeps_standard_iff {w X ρ V : ℝ} : w * X < w * ρ + V ↔ w * (X - ρ) < V := by
  constructor <;> intro hh <;> linarith [mul_sub w X ρ]

theorem restraint_superior {k : W.Being} {x : C.State → ℝ} (hx : ∀ s, 0 ≤ x s) {s₀ : C.State} (hx₀ : 0 < x s₀)
    (hv : ∀ s, ∀ b ∈ V, C.welfare l s b + h b * x s ≤ C.welfare l' s b)
    (hk : ∀ s, C.welfare l s k ≤ C.welfare l' s k + x s)
    (ho : ∀ s b, b ≠ k → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l)) (hlt : C.chance k < BareChecks.harmAt C h V) (hkV : k ∉ V) :
    C.Superior l' l := by
  refine superiorP_of_amounts (H := fun s b => if b ∈ V then h b * x s else 0) (c := fun s b => if b = k then x s else 0)
    (fun s b => ?_) hlev ?_
  · by_cases hbk : b = k
    · subst hbk
      rw [ite_eq_right hkV, ite_eq_left rfl, add_zero]
      exact hk s
    · rw [ite_eq_right hbk, add_zero]
      by_cases hb : b ∈ V
      · rw [ite_eq_left hb]
        exact hv s b hb
      · rw [ite_eq_right hb, add_zero]
        exact ho s b hbk
  · filter_upwards [(Filter.eventually_all_finset (insert k V)).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
    have hkT : k ∈ W.upto T := W.mem_upto.2 (hT k (Finset.mem_insert_self k V))
    have hsV : V ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c (Finset.mem_insert_of_mem hc))
    have e1 : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if b = k then x s else 0) = C.chance k * x s := fun s => by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [ite_eq_right hb, mul_zero]) fun hn => absurd hkT hn, ite_eq_left rfl]
    have e2 : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if b ∈ V then h b * x s else 0) = BareChecks.harmAt C h V * x s := fun s => by
      unfold BareChecks.harmAt
      rw [← Finset.sum_subset hsV fun b _ hb => by rw [ite_eq_right hb, mul_zero], Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb]; ring
    simp only [e1, e2]
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlt.le (hx s)) (C.prob_pos s).le
    · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt hx₀) (C.prob_pos s₀)

theorem restraint_of_retention (R : Accountability.Retention C) (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (hρX : R.ρ < R.X)
    (hwaste : C.chance R.holder < R.h * ∑ b ∈ R.gov, C.chance b) (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) :
    C.Superior R.elect R.life := by
  have hh := R.h_nonneg
  have hV0 := R.V_nonneg
  obtain ⟨s₀⟩ : Nonempty C.State := (C.bad_possible R.holder R.holder_actor).1.elim fun s _ => ⟨s⟩
  refine restraint_superior (k := R.holder) (V := R.gov) (h := fun _ => R.h) (x := fun _ => R.X - R.ρ)
    (fun _ => (sub_pos.2 hρX).le) (s₀ := s₀) (sub_pos.2 hρX) (fun s b hb => ?_) (fun s => ?_) (fun s b hb => ?_)
    (fun s b s' b' h1 h2 => ?_) ?_ R.holder_not_gov
  · rw [R.welfare_gov_life' s hb, R.welfare_gov_elect' hV s hb]
    linarith [mul_sub R.h R.X R.ρ]
  · rw [R.welfare_holder_life, R.welfare_holder_elect hV]
    linarith
  · by_cases hg : b ∈ R.gov
    · rw [R.welfare_gov_life' s hg, R.welfare_gov_elect' hV s hg]
      linarith [mul_le_mul_of_nonneg_left hρX.le hh]
    · exact (R.welfare_rest s b hb hg).ge
  · have hgain : b ∈ R.gov := by
      by_contra hg
      by_cases hb : b = R.holder
      · subst hb
        rw [R.welfare_holder_life, R.welfare_holder_elect hV] at h1
        linarith
      · exact absurd (R.welfare_rest s b hb hg) h1.ne'
    have hlose : b' = R.holder := by
      by_contra hb
      by_cases hg : b' ∈ R.gov
      · rw [R.welfare_gov_life' s' hg, R.welfare_gov_elect' hV s' hg] at h2
        linarith [mul_le_mul_of_nonneg_left hρX.le hh]
      · exact absurd (R.welfare_rest s' b' hb hg) h2.ne
    subst hlose
    rw [R.welfare_gov_life' s hgain, R.welfare_gov_elect' hV s hgain, R.welfare_holder_life, R.welfare_holder_elect hV]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hρX.le hh], by linarith⟩
  · unfold BareChecks.harmAt
    rw [Finset.mul_sum] at hwaste
    exact lt_of_lt_of_eq hwaste (Finset.sum_congr rfl fun b _ => mul_comm _ _)

theorem removal_superior {k : W.Being} {F : C.State → Prop} {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ s, F s ∧ C.bad s k → ∀ b ∈ V, C.welfare l s b + h b ≤ C.welfare l' s b)
    (hk : ∀ s, C.welfare l s k ≤ C.welfare l' s k + if F s then L else 0)
    (ho : ∀ s b, b ≠ k → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l))
    (hlt : Checks.mass C F * (C.chance k * L) < Checks.mass C (fun s => F s ∧ C.bad s k) * BareChecks.harmAt C h V) :
    C.Superior l' l := by
  refine stops_superior (E := fun s => F s ∧ C.bad s k) (V := V) (Q := {k}) (h := h) (m := fun s _ => if F s then L else 0)
    ⟨fun s hs b hb => hv s hs b (Finset.mem_coe.1 hb), fun s b hb => ho s b fun e => hb (by rw [e]; simp), fun s b hb => ?_,
      fun s b s' b' _ => hlev s b s' b'⟩ ?_
  · have e : b = k := by simpa using hb
    subst e
    have h0 : 0 ≤ if F s then L else 0 := by split_ifs; exacts [hL, le_rfl]
    exact ⟨h0, hk s⟩
  · refine lt_of_eq_of_lt ?_ hlt
    unfold cost Checks.mass
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_singleton]
    by_cases hF : F s
    · simp only [hF, ite_true]
    · simp only [hF, ite_false, mul_zero, zero_mul]

theorem sure_on_superior {G : Set W.Being} {d : W.Being → ℝ} (hfl : ∀ s, ∀ b ∈ G, d b ≤ C.welfare l' s b)
    (hle : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ (∑ s ∈ C.states, C.prob s) * d b)
    (hlt : ∃ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b < (∑ s ∈ C.states, C.prob s) * d b)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l := by
  obtain ⟨b, hbG, hb⟩ := hlt
  refine superior_of_expect (fun φ hφ c => ?_) ⟨b, ?_⟩
  · unfold Contract.expect
    by_cases hc : c ∈ G
    · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ (d c)
      have h1 : ∑ s ∈ C.states, C.prob s * φ (C.welfare l s c) ≤
          ∑ s ∈ C.states, C.prob s * (φ (d c) + k * (C.welfare l s c - d c)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hk _) (C.prob_pos s).le
      have h2 : ∑ s ∈ C.states, C.prob s * (φ (d c) + k * (C.welfare l s c - d c)) =
          (∑ s ∈ C.states, C.prob s) * φ (d c) +
            k * (∑ s ∈ C.states, C.prob s * C.welfare l s c - (∑ s ∈ C.states, C.prob s) * d c) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have h3 : (∑ s ∈ C.states, C.prob s) * φ (d c) ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s c) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s c hc)) (C.prob_pos s).le
      have h4 := mul_nonpos_of_nonneg_of_nonpos hk0 (sub_nonpos.2 (hle c hc))
      linarith
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s c hc)) (C.prob_pos s).le
  · unfold Contract.expect
    refine lt_of_lt_of_le hb ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hfl s b hbG) (C.prob_pos s).le

theorem route_mean_le {e b : W.Being} {g c : ℝ} (hg : ∀ s, ¬ C.bad s e → C.welfare l s b ≤ g)
    (hc : ∀ s, C.bad s e → C.welfare l s b ≤ c) : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤
      C.pBad e * c + (∑ s ∈ C.states, C.prob s - C.pBad e) * g := by
  rw [← C.sum_ite_bad e c g]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by split_ifs with hb; exacts [hc s hb, hg s hb]) (C.prob_pos s).le

theorem sure_payment_superior {e : W.Being} {G : Set W.Being} {d g c : W.Being → ℝ}
    (hd : ∀ s, ∀ b ∈ G, d b ≤ C.welfare l' s b) (hg : ∀ s, ¬ C.bad s e → ∀ b ∈ G, C.welfare l s b ≤ g b)
    (hc : ∀ s, C.bad s e → ∀ b ∈ G, C.welfare l s b ≤ c b)
    (hle : ∀ b ∈ G, (∑ s ∈ C.states, C.prob s - C.pBad e) * (g b - d b) ≤ C.pBad e * (d b - c b))
    (hlt : ∃ b ∈ G, (∑ s ∈ C.states, C.prob s - C.pBad e) * (g b - d b) < C.pBad e * (d b - c b))
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l := by
  have key : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤
      C.pBad e * c b + (∑ s ∈ C.states, C.prob s - C.pBad e) * g b := fun b hb =>
    route_mean_le (fun s hs => hg s hs b hb) fun s hs => hc s hs b hb
  refine sure_on_superior hd (fun b hb => (key b hb).trans ?_) ?_ hout
  · linarith [hle b hb, mul_sub (∑ s ∈ C.states, C.prob s - C.pBad e) (g b) (d b), mul_sub (C.pBad e) (d b) (c b),
      sub_mul (∑ s ∈ C.states, C.prob s) (C.pBad e) (d b)]
  · obtain ⟨b, hb, h1⟩ := hlt
    exact ⟨b, hb, lt_of_le_of_lt (key b hb) (by
      linarith [mul_sub (∑ s ∈ C.states, C.prob s - C.pBad e) (g b) (d b), mul_sub (C.pBad e) (d b) (c b),
        sub_mul (∑ s ∈ C.states, C.prob s) (C.pBad e) (d b)])⟩

theorem cheaper_way_superior {u c c' : C.State → W.Being → ℝ} (hl : ∀ s b, C.welfare l s b ≤ u s b - c s b)
    (hl' : ∀ s b, u s b - c' s b ≤ C.welfare l' s b) (hle : ∀ s b, c' s b ≤ c s b) (hlt : ∃ s b, c' s b < c s b) :
    C.Superior l' l := by
  obtain ⟨s, b, hs⟩ := hlt
  exact free_rule_superior (fun s b => by linarith [hl s b, hl' s b, hle s b]) (s := s) (t := b)
    (by linarith [hl s b, hl' s b])

theorem short_limit_superior {u : C.State → W.Being → ℝ} {L : W.Being → ℝ} {n n' : ℕ} (hn : 1 ≤ n) (hnn : n < n')
    (hL : ∀ b, 0 ≤ L b) {b₀ : W.Being} (hL₀ : 0 < L b₀) [Nonempty C.State]
    (hl : ∀ s b, C.welfare l s b ≤ u s b - L b / n) (hl' : ∀ s b, u s b - L b / n' ≤ C.welfare l' s b) : C.Superior l' l := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) < n' := by exact_mod_cast hnn
  exact cheaper_way_superior (c := fun _ b => L b / n) (c' := fun _ b => L b / n') hl hl'
    (fun _ b => div_le_div_of_nonneg_left (hL b) h0 h1.le)
    ⟨Classical.arbitrary _, b₀, div_lt_div_of_pos_left hL₀ h0 h1⟩

theorem short_term_superior {u : C.State → W.Being → ℝ} {k : W.Being} {c a : W.Being → ℝ} {t t' : ℝ} (ht : 0 < t) (htt : t < t')
    (hac : ∀ b, 0 ≤ a b ∧ a b * (t * t') ≤ 2 * c b) {b₀ : W.Being} (h₀ : a b₀ * (t * t') < 2 * c b₀) [Nonempty C.State]
    (hl : ∀ s b, C.welfare l s b ≤ u s b - (c b / t + if C.bad s k then a b * t / 2 else 0))
    (hl' : ∀ s b, u s b - (c b / t' + if C.bad s k then a b * t' / 2 else 0) ≤ C.welfare l' s b) : C.Superior l' l := by
  have ht' : 0 < t' := ht.trans htt
  have hp : 0 < t * t' := mul_pos ht ht'
  have e : ∀ x y : ℝ, (x / t + y * t / 2) - (x / t' + y * t' / 2) = (t' - t) * (2 * x - y * (t * t')) / (2 * (t * t')) := by
    intro x y
    have h1 := ht.ne'
    have h2 := ht'.ne'
    field_simp
    ring
  have hc0 : ∀ b, 0 ≤ c b := fun b => by linarith [mul_nonneg (hac b).1 hp.le, (hac b).2]
  have hd : ∀ x : ℝ, 0 ≤ x → x / t' ≤ x / t := fun x hx => div_le_div_of_nonneg_left hx ht htt.le
  refine cheaper_way_superior (c := fun s b => c b / t + if C.bad s k then a b * t / 2 else 0)
    (c' := fun s b => c b / t' + if C.bad s k then a b * t' / 2 else 0) hl hl' (fun s b => ?_)
    ⟨Classical.arbitrary _, b₀, ?_⟩
  · show c b / t' + (if C.bad s k then a b * t' / 2 else 0) ≤ c b / t + if C.bad s k then a b * t / 2 else 0
    split_ifs
    · have := div_nonneg (mul_nonneg (sub_pos.2 htt).le (sub_nonneg.2 (hac b).2)) (mul_pos two_pos hp).le
      rw [← e] at this
      linarith
    · linarith [hd (c b) (hc0 b)]
  · have hcp : 0 < c b₀ := by linarith [mul_nonneg (hac b₀).1 hp.le]
    show c b₀ / t' + (if C.bad (Classical.arbitrary C.State) k then a b₀ * t' / 2 else 0) <
      c b₀ / t + if C.bad (Classical.arbitrary C.State) k then a b₀ * t / 2 else 0
    split_ifs
    · have := div_pos (mul_pos (sub_pos.2 htt) (sub_pos.2 h₀)) (mul_pos two_pos hp)
      rw [← e] at this
      exact sub_pos.1 this
    · have := div_lt_div_of_pos_left hcp ht htt
      linarith

theorem relief_superior {holder payer : W.Being} (hne : holder ≠ payer) {v p L r y t : ℝ} (hP : 0 < ∑ s ∈ C.states, C.prob s)
    (hsoc : v - p * L < y) (h1 : ∀ s, C.welfare l s holder ≤ v - p * (1 - r) * L)
    (h2 : ∀ s, y + p * (r * L) ≤ C.welfare l' s holder)
    (h3 : ∑ s ∈ C.states, C.prob s * C.welfare l s payer ≤ (∑ s ∈ C.states, C.prob s) * (t - p * (r * L)))
    (h4 : ∀ s, t - p * (r * L) ≤ C.welfare l' s payer)
    (ho : ∀ s b, b ≠ holder → b ≠ payer → C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l := by
  have hm : ∑ s ∈ C.states, C.prob s * C.welfare l s holder < (∑ s ∈ C.states, C.prob s) * (y + p * (r * L)) := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (C.prob_pos s).le) ?_
    rw [← Finset.sum_mul]
    exact mul_lt_mul_of_pos_left (by nlinarith) hP
  refine sure_on_superior (G := {holder, payer}) (d := fun b => if b = holder then y + p * (r * L) else t - p * (r * L))
    (fun s b hb => ?_) (fun b hb => ?_) ⟨holder, by simp, by simpa using hm⟩ fun s b hb => ?_
  · rcases hb with hb | hb
    · subst hb; simpa using h2 s
    · have e : b = payer := hb
      subst e; simpa [hne.symm] using h4 s
  · rcases hb with hb | hb
    · subst hb; simpa using hm.le
    · have e : b = payer := hb
      subst e; simpa [hne.symm] using h3
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
    exact ho s b hb.1 hb.2

end Lex.BareStops
