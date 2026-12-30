import Lex.BareAnyTwo

namespace Lex.BareHarm

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being}

theorem better_superiorP_iff {u v : C.State → W.Being → ℝ} (h : ∀ s b, v s b ≤ u s b) :
    SuperiorP C u v ↔ ∃ s b, v s b < u s b := by
  constructor
  · rintro ⟨-, φ, hφ, hev⟩
    by_contra hn
    push Not at hn
    obtain ⟨T, hT⟩ := hev.exists
    have e : u = v := funext fun s => funext fun b => le_antisymm (hn s b) (h s b)
    rw [e] at hT
    exact lt_irrefl _ hT
  · rintro ⟨s, b, hb⟩
    exact superiorP_of_le h ⟨s, b, hb⟩

theorem better_superior_iff (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) :
    C.Superior l' l ↔ ∃ s b, C.welfare l s b < C.welfare l' s b :=
  better_superiorP_iff h

theorem harm_not_justified (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s b, C.welfare l s b < C.welfare l' s b) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf ((better_superior_iff h).2 hs)

theorem bad_harm_superior {k : W.Being} (hk : W.actor k) (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hbad : ∀ s, C.bad s k → ∃ b, C.welfare l s b < C.welfare l' s b) : C.Superior l' l := by
  obtain ⟨s, hs⟩ := (C.bad_possible k hk).1
  exact (better_superior_iff h).2 ⟨s, hbad s hs⟩

theorem bad_harm_not_justified {k : W.Being} (hk : W.actor k) (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hbad : ∀ s, C.bad s k → ∃ b, C.welfare l s b < C.welfare l' s b) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (bad_harm_superior hk h hbad)

theorem harm_with_gain_not_justified (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (h : 0 < net C S (C.welfare l') (C.welfare l))
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => absurd (net_nonpos_of_justified hj hf ho hb) (not_le.2 h)

theorem same_justified_iff (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  ⟨fun hj => justified_congr hj hf' h, fun hj => justified_congr hj hf fun s b => (h s b).symm⟩

theorem sure_prefersP {u v : C.State → W.Being → ℝ} {d : W.Being → ℝ} (hfl : ∀ s b, d b ≤ u s b)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * v s b ≤ (∑ s ∈ C.states, C.prob s) * d b) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (b : W.Being) : ∑ s ∈ C.states, C.prob s * φ (v s b) ≤ ∑ s ∈ C.states, C.prob s * φ (u s b) := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ (d b)
  have h1 : ∑ s ∈ C.states, C.prob s * φ (v s b) ≤ ∑ s ∈ C.states, C.prob s * (φ (d b) + k * (v s b - d b)) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hk _) (C.prob_pos s).le
  have h2 : ∑ s ∈ C.states, C.prob s * (φ (d b) + k * (v s b - d b)) = (∑ s ∈ C.states, C.prob s) * φ (d b) +
      k * (∑ s ∈ C.states, C.prob s * v s b - (∑ s ∈ C.states, C.prob s) * d b) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : (∑ s ∈ C.states, C.prob s) * φ (d b) ≤ ∑ s ∈ C.states, C.prob s * φ (u s b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s b)) (C.prob_pos s).le
  have h4 := mul_nonpos_of_nonneg_of_nonpos hk0 (sub_nonpos.2 (hle b))
  linarith

theorem sure_superior {d : W.Being → ℝ} (hfl : ∀ s b, d b ≤ C.welfare l' s b)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ (∑ s ∈ C.states, C.prob s) * d b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b < (∑ s ∈ C.states, C.prob s) * d b) : C.Superior l' l := by
  obtain ⟨b, hb⟩ := hlt
  refine superior_of_expect (fun φ hφ b => sure_prefersP hfl hle hφ b) ⟨b, ?_⟩
  unfold Contract.expect
  refine lt_of_lt_of_le hb ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hfl s b) (C.prob_pos s).le

theorem mean_of_justified {d : W.Being → ℝ} (hj : C.Justified l) (hf : l' ∈ C.feasible)
    (hfl : ∀ s b, d b ≤ C.welfare l' s b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b < (∑ s ∈ C.states, C.prob s) * d b) :
    ∃ b, (∑ s ∈ C.states, C.prob s) * d b < ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
  by_contra hn
  push Not at hn
  exact hj.2 l' hf (sure_superior hfl hn hlt)

theorem capture_mean {r b : W.Being} {g c : ℝ} (h : ∀ s, C.welfare l s b = if C.bad s r then c else g) :
    ∑ s ∈ C.states, C.prob s * C.welfare l s b = pBad C r * c + (∑ s ∈ C.states, C.prob s - pBad C r) * g := by
  rw [← sum_ite_bad]
  exact Finset.sum_congr rfl fun s _ => by rw [h]

theorem gain_of_justified (hj : C.Justified l) (hf : l' ∈ C.feasible) (hs : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    ∃ s b, C.welfare l' s b < C.welfare l s b := by
  by_contra hn
  push Not at hn
  exact harm_not_justified hn hs hf hj

theorem failure_of_justified {lf lr : C.Law} {r : W.Being} (hr : W.actor r) (hj : C.Justified lr) (hf : lf ∈ C.feasible)
    (hcap : ∀ s, C.bad s r → ∃ b, C.welfare lr s b < C.welfare lf s b) :
    ∃ s b, C.welfare lf s b < C.welfare lr s b := by
  obtain ⟨s, hs⟩ := (C.bad_possible r hr).1
  exact gain_of_justified hj hf ⟨s, hcap s hs⟩

theorem neither_superior {lf lr : C.Law} {t : ℝ} (ho : ∀ s b, b ∉ S → C.welfare lr s b = C.welfare lf s b)
    (hgt : 0 < net C S (C.welfare lr) (C.welfare lf)) (hfl : ∀ s, ∀ b ∈ S, t ≤ C.welfare lf s b)
    (hlow : ∃ s, ∃ b ∈ S, C.welfare lr s b < t) : ¬ C.Superior lf lr ∧ ¬ C.Superior lr lf := by
  refine ⟨not_superior_of_net_neg (S := S) (fun s b hb => (ho s b hb).symm) ?_,
    not_superior_of_floorOn ho (fun s b hb => hfl s b hb) hlow⟩
  have : net C S (C.welfare lf) (C.welfare lr) = -net C S (C.welfare lr) (C.welfare lf) := by
    unfold net
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  linarith

theorem both_justified_iff {lf lr : C.Law} {t : ℝ} (ho : ∀ s b, b ∉ S → C.welfare lr s b = C.welfare lf s b)
    (hgt : 0 < net C S (C.welfare lr) (C.welfare lf)) (hfl : ∀ s, ∀ b ∈ S, t ≤ C.welfare lf s b)
    (hlow : ∃ s, ∃ b ∈ S, C.welfare lr s b < t) (hf : lf ∈ C.feasible) (hr : lr ∈ C.feasible) :
    (C.Justified lf ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ C.Superior l lf) ∧
      (C.Justified lr ↔ ∀ l ∈ C.feasible, l ≠ lf → l ≠ lr → ¬ C.Superior l lr) := by
  obtain ⟨h1, h2⟩ := neither_superior ho hgt hfl hlow
  have hself : ∀ l : C.Law, ¬ C.Superior l l := fun l ⟨_, φ, _, h⟩ => by
    obtain ⟨T, hT⟩ := h.exists
    exact lt_irrefl _ hT
  refine ⟨⟨fun hj l hl _ _ => hj.2 l hl, fun h => ⟨hf, fun l hl => ?_⟩⟩,
    ⟨fun hj l hl _ _ => hj.2 l hl, fun h => ⟨hr, fun l hl => ?_⟩⟩⟩
  · by_cases e1 : l = lf
    · rw [e1]; exact hself lf
    by_cases e2 : l = lr
    · rw [e2]; exact h2
    exact h l hl e1 e2
  · by_cases e1 : l = lf
    · rw [e1]; exact h1
    by_cases e2 : l = lr
    · rw [e2]; exact hself lr
    exact h l hl e1 e2

variable {compt : C.State → W.Being → Prop} {b : W.Being}

noncomputable def worth (C : Contract W) (l l' : C.Law) (b : W.Being) : ℝ :=
  C.chance b * ∑ s ∈ C.states, C.prob s * max (C.welfare l' s b - C.welfare l s b) 0

theorem weighing_eq (hb : b ∈ S) (hc : ∀ s, compt s b) (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c) :
    ∀ᶠ T in atTop, C.valueP T id (C.judged compt l l' b) - C.value T id l =
      worth C l l' b - net C (S.erase b) (C.welfare l) (C.welfare l') := by
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : S ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  unfold valueP Contract.value net worth
  rw [← Finset.sum_sub_distrib, Finset.sum_product, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset hsub fun c _ hcS => ?_, ← Finset.add_sum_erase S _ hb]
  · have h1 : C.prob s * C.chance b * id (C.judged compt l l' b s b) - C.prob s * C.chance b * id (C.welfare l s b) =
        C.chance b * (C.prob s * max (C.welfare l' s b - C.welfare l s b) 0) := by
      unfold judged
      rw [ite_eq_left ⟨rfl, hc s⟩, ← sub_self (C.welfare l s b), max_sub_sub_right]
      simp only [id]
      ring
    have h2 : ∑ c ∈ S.erase b, (C.prob s * C.chance c * id (C.judged compt l l' b s c) -
        C.prob s * C.chance c * id (C.welfare l s c)) =
        -∑ c ∈ S.erase b, C.prob s * C.chance c * (C.welfare l s c - C.welfare l' s c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hcS => ?_
      unfold judged
      rw [ite_eq_right (fun h => (Finset.ne_of_mem_erase hcS) h.1)]
      simp only [id]
      ring
    rw [h1, h2]
    ring
  · have hne : c ≠ b := fun e => hcS (e ▸ hb)
    unfold judged
    rw [ite_eq_right (fun h => hne h.1), ho s c hcS, sub_self]

theorem weighing_iff (hb : b ∈ S) (hc : ∀ s, compt s b) (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c) :
    (∀ᶠ T in atTop, C.valueP T id (C.judged compt l l' b) < C.value T id l) ↔
      worth C l l' b < net C (S.erase b) (C.welfare l) (C.welfare l') := by
  have he := weighing_eq (compt := compt) hb hc ho
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and he).exists
    linarith
  · intro h
    filter_upwards [he] with T hT
    linarith

theorem weighed_iff {lift : C.Law → W.Being → W.Liberty → C.Law} {S : W.Being → W.Liberty → Finset W.Being}
    (hS : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → b ∈ S b x ∧ (∀ s, compt s b) ∧
      ∀ s c, c ∉ S b x → C.welfare (lift l b x) s c = C.welfare l s c) :
    WeighedFreedomStrict C compt lift l ↔ ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
      worth C l (lift l b x) b < net C ((S b x).erase b) (C.welfare l) (C.welfare (lift l b x)) := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hf => ?_
  obtain ⟨h1, h2, h3⟩ := hS b x hx hf
  exact weighing_iff h1 h2 h3

theorem sole_fails (hc : ∀ s, compt s b) (ho : ∀ s c, c ≠ b → C.welfare l' s c = C.welfare l s c) :
    ¬ ∀ᶠ T in atTop, C.valueP T id (C.judged compt l l' b) < C.value T id l := by
  rw [weighing_iff (S := {b}) (Finset.mem_singleton_self b) hc fun s c h => ho s c fun e => h (Finset.mem_singleton.2 e),
    not_lt]
  have h1 : net C (({b} : Finset W.Being).erase b) (C.welfare l) (C.welfare l') = 0 := by
    unfold net
    rw [Finset.erase_singleton, Finset.product_empty, Finset.sum_empty]
  rw [h1]
  exact mul_nonneg (C.chance_pos b).le
    (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (le_max_right _ _))

theorem lift_fails (hb : b ∈ S) (hc : ∀ s, compt s b) (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c)
    (h : net C (S.erase b) (C.welfare l) (C.welfare l') ≤ 0) :
    ¬ ∀ᶠ T in atTop, C.valueP T id (C.judged compt l l' b) < C.value T id l := by
  rw [weighing_iff hb hc ho, not_lt]
  exact h.trans (mul_nonneg (C.chance_pos b).le
    (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (le_max_right _ _)))

theorem outside_passes (hb : b ∈ S) (hc : ∀ s, compt s b) (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c)
    (hn : ∀ s, C.welfare l' s b ≤ C.welfare l s b)
    (h : 0 < net C (S.erase b) (C.welfare l) (C.welfare l')) :
    ∀ᶠ T in atTop, C.valueP T id (C.judged compt l l' b) < C.value T id l := by
  rw [weighing_iff hb hc ho]
  have : worth C l l' b = 0 := by
    unfold worth
    rw [Finset.sum_eq_zero fun s _ => by rw [max_eq_right (sub_nonpos.2 (hn s)), mul_zero], mul_zero]
  rwa [this]

section Example

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l = 0 then 5 else if l = 1 then (if s = 0 then 5 else 2) else (if s = 0 then 11 else 4)) else 5

example : ¬ (mk tab).Justified (1 : Fin 3) := by
  refine bad_harm_not_justified (C := mk tab) (l' := (0 : Fin 3)) (k := (1 : Fin 5)) trivial (fun s b => ?_)
    (fun s hs => ⟨(2 : Fin 5), ?_⟩) trivial
  · show tab 1 s b ≤ tab 0 s b
    unfold tab
    by_cases h : b = 2 <;> by_cases h' : s = 0 <;> simp [h, h']
    norm_num
  · have h : s ≠ (0 : Fin 3) := by
      rintro rfl
      revert hs
      show ¬ GroupLift.Example.badE 0 1
      decide
    show tab 1 s 2 < tab 0 s 2
    simp [tab, h]
    norm_num

example : ¬ (mk tab).Superior (0 : Fin 3) (2 : Fin 3) ∧ ¬ (mk tab).Superior (2 : Fin 3) (0 : Fin 3) := by
  refine neither_superior (C := mk tab) (S := ({2} : Finset (Fin 5))) (t := 5) (fun s b hb => ?_) ?_ (fun s b hb => ?_)
    ⟨(1 : Fin 3), (2 : Fin 5), Finset.mem_singleton_self _, ?_⟩
  · have h : b ≠ (2 : Fin 5) := fun e => hb (Finset.mem_singleton.2 e)
    show tab 2 s b = tab 0 s b
    simp [tab, h]
  · unfold net
    rw [Finset.sum_product]
    show 0 < ∑ s : Fin 3, ∑ b ∈ ({2} : Finset (Fin 5)), (1 : ℝ) * 1 * (tab 2 s b - tab 0 s b)
    simp only [Finset.sum_singleton, Fin.sum_univ_three, tab]
    norm_num [Fin.ext_iff]
  · rw [Finset.mem_singleton.1 hb]
    show (5 : ℝ) ≤ tab 0 s 2
    simp [tab]
  · show tab 2 1 2 < 5
    simp [tab]
    norm_num

end Example

end Lex.BareHarm
