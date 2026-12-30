import Lex.BareProperty

namespace Lex.BareHolding

open Finset Contract Filter NoProperty BareProperty

variable {W : World} {C : Contract W} {lA lB : C.Law} {z : W.Being}

section Leave

variable {free claim : C.State → ℝ}

theorem leave_le (hz : ∀ s, C.welfare lB s z = max (C.welfare lA s z) (free s - claim s))
    (ho : ∀ s b, b ≠ z → C.welfare lA s b ≤ C.welfare lB s b) (s : C.State) (b : W.Being) :
    C.welfare lA s b ≤ C.welfare lB s b := by
  by_cases e : b = z
  · subst e; rw [hz]; exact le_max_left _ _
  · exact ho s b e

theorem leave_prefers (hz : ∀ s, C.welfare lB s z = max (C.welfare lA s z) (free s - claim s))
    (ho : ∀ s b, b ≠ z → C.welfare lA s b ≤ C.welfare lB s b) : C.Prefers lB lA :=
  PrefersP.of_forall fun _ _ hφ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (leave_le hz ho s b)) (C.weight_pos s b).le

theorem leave_superior (hz : ∀ s, C.welfare lB s z = max (C.welfare lA s z) (free s - claim s))
    (ho : ∀ s b, b ≠ z → C.welfare lA s b ≤ C.welfare lB s b) (hg : ∃ s, C.welfare lA s z < free s - claim s) :
    C.Superior lB lA :=
  superiorP_of_le (leave_le hz ho) (hg.imp fun s hs => ⟨z, by rw [hz]; exact lt_max_of_lt_right hs⟩)

theorem leave_superiorAPG (cap : W.Being → Prop)
    (hz : ∀ s, C.welfare lB s z = max (C.welfare lA s z) (free s - claim s))
    (ho : ∀ s b, b ≠ z → C.welfare lA s b ≤ C.welfare lB s b) (hg : ∃ s, C.welfare lA s z < free s - claim s) :
    C.SuperiorAPG cap lB lA := by
  refine superiorAPG_of_prefersAPG_of_id (prefersAPG_of_le (leave_le hz ho)) ?_
  obtain ⟨s, hs⟩ := hg
  refine eventually_atTop.2 ⟨W.gen z, fun T hT => ?_⟩
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (leave_le hz ho s' b) (C.weight_pos s' b).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (leave_le hz ho s b) (C.weight_pos s b).le)
    ⟨z, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.weight_pos s _)⟩
  show C.welfare lA s z < C.welfare lB s z
  rw [hz]; exact lt_max_of_lt_right hs

end Leave

structure Shared (lA lB : C.Law) (z : W.Being) (P : Finset W.Being) (a h : ℝ) (d : C.State → ℝ) (y t : W.Being → ℝ) : Prop where
  out : z ∉ P
  held : ∀ s, C.welfare lA s z = a - d s
  freed : ∀ s, C.welfare lB s z = a + h
  payA : ∀ s, ∀ p ∈ P, C.welfare lA s p = y p
  payB : ∀ s, ∀ p ∈ P, C.welfare lB s p = y p - t p
  rest : ∀ s b, b ≠ z → b ∉ P → C.welfare lB s b = C.welfare lA s b
  chance : ∀ p ∈ P, C.chance p = C.chance z
  gain : 0 ≤ h
  harm : ∀ s, 0 ≤ d s
  share : ∀ p ∈ P, 0 ≤ t p
  before : ∀ p ∈ P, a + h ≤ y p
  after : ∀ p ∈ P, a ≤ y p - t p

variable {P : Finset W.Being} {a h : ℝ} {d : C.State → ℝ} {y t : W.Being → ℝ}

theorem Shared.relief (H : Shared lA lB z P a h d y t) : Relief lA lB P z (fun s => h + d s) fun _ p => t p where
  out := H.out
  human s := by rw [H.held, H.freed]; ring
  payer s p hp := by rw [H.payA s p hp, H.payB s p hp]
  rest := H.rest
  gain s := add_nonneg H.gain (H.harm s)
  pay _ p hp := H.share p hp
  above s s' p hp _ _ := by
    rw [H.held, H.payA s' p hp]
    exact ⟨by linarith [H.after p hp, H.harm s], by linarith [H.before p hp]⟩

theorem Shared.cost (H : Shared lA lB z P a h d y t) {T : ℝ} (ht : ∑ p ∈ P, t p = T) :
    ∑ s ∈ C.states, C.prob s * ∑ p ∈ P, C.chance p * t p = C.chance z * (T * ∑ s ∈ C.states, C.prob s) := by
  have e : ∑ p ∈ P, C.chance p * t p = C.chance z * T := by
    rw [← ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by rw [H.chance p hp]
  rw [e, ← Finset.sum_mul]; ring

theorem gain_eq (h : ℝ) (d : C.State → ℝ) : ∑ s ∈ C.states, C.prob s * (C.chance z * (h + d s)) =
    C.chance z * (h * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * d s) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem public_money_iff {lam u : ℝ} (H : Shared lA lB z P a h d y t) (ht : ∑ p ∈ P, t p = lam * u) : C.Prefers lB lA ↔
    lam * u * ∑ s ∈ C.states, C.prob s ≤ h * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * d s := by
  rw [relief_prefers_iff H.relief, H.cost ht, gain_eq, mul_le_mul_iff_right₀ (C.chance_pos z)]

theorem mass_pos [Nonempty C.State] : 0 < ∑ s ∈ C.states, C.prob s :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩

theorem public_money_superior [Nonempty C.State] {lam u : ℝ} (H : Shared lA lB z P a h d y t) (ht : ∑ p ∈ P, t p = lam * u)
    (hc : lam * u * ∑ s ∈ C.states, C.prob s ≤ h * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * d s)
    (hs : lam * u * ∑ s ∈ C.states, C.prob s < h * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * d s ∨
      ∃ p ∈ P, 0 < t p ∧ a < y p - t p) : C.Superior lB lA := by
  classical
  have hz := C.chance_pos z
  refine relief_superior H.relief (by rw [H.cost ht, gain_eq]; exact mul_le_mul_of_nonneg_left hc hz.le) ?_
  rcases hs with hs | ⟨p, hp, h1, h2⟩
  · exact Or.inl (by rw [H.cost ht, gain_eq]; exact mul_lt_mul_of_pos_left hs hz)
  · by_cases hd : ∃ s, 0 < d s
    · obtain ⟨s, hs⟩ := hd
      refine Or.inr ⟨s, by linarith [H.gain], fun s' q hq _ => ?_⟩
      rw [H.held, H.payA s' q hq]; linarith [H.after q hq]
    · push Not at hd
      have hd0 : ∀ s, d s = 0 := fun s => le_antisymm (hd s) (H.harm s)
      obtain ⟨s₀⟩ := ‹Nonempty C.State›
      have hM : 0 < ∑ s ∈ C.states, C.prob s := mass_pos
      have hle : ∑ q ∈ P, t q ≤ h := by
        simp only [hd0, mul_zero, Finset.sum_const_zero, add_zero] at hc
        rw [ht]; exact le_of_mul_le_mul_right hc hM
      have h3 : t p ≤ h := (Finset.single_le_sum (fun q hq => H.share q hq) hp).trans hle
      refine Or.inr ⟨s₀, by rw [hd0]; linarith, fun s' q hq hq0 => ?_⟩
      rw [H.held, H.payA s' q hq, hd0, sub_zero]
      by_cases e : q = p
      · subst e; exact h2
      · have h4 : t q + t p ≤ ∑ r ∈ P, t r := by
          rw [← Finset.sum_pair e]
          exact Finset.sum_le_sum_of_subset_of_nonneg (by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption) fun r hr _ => H.share r hr
        linarith [H.before q hq]

theorem turns_iff {c : ℝ} (H : Shared lA lB z P a (h - (h + c) / (P.card + 1)) d y fun _ => (h + c) / (P.card + 1)) :
    C.Prefers lB lA ↔ c * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * d s := by
  have hn : ((P.card : ℝ) + 1) ≠ 0 := by positivity
  have ht : ∑ _p ∈ P, (h + c) / ((P.card : ℝ) + 1) = 1 * (h + c - (h + c) / (P.card + 1)) := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp; ring
  rw [public_money_iff H ht]
  constructor <;> intro h1 <;> nlinarith

theorem turns_superior [Nonempty C.State] {c : ℝ} (H : Shared lA lB z P a (h - (h + c) / (P.card + 1)) d y fun _ => (h + c) / (P.card + 1))
    (hh : 0 < h) (hc0 : 0 ≤ c) (hP : P.Nonempty)
    (high : ∀ p ∈ P, a + h ≤ y p) (hc : c * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * d s) :
    C.Superior lB lA := by
  have hn : (0 : ℝ) < (P.card : ℝ) + 1 := by positivity
  have ht : ∑ _p ∈ P, (h + c) / ((P.card : ℝ) + 1) = 1 * (h + c - (h + c) / (P.card + 1)) := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp; ring
  have hsh : 0 < (h + c) / ((P.card : ℝ) + 1) := div_pos (by linarith) hn
  by_cases hlt : (h + c) / ((P.card : ℝ) + 1) < h
  · obtain ⟨p, hp⟩ := hP
    exact public_money_superior H ht (by nlinarith) (Or.inr ⟨p, hp, hsh, by linarith [high p hp]⟩)
  · have h1 : (h + c) / ((P.card : ℝ) + 1) = h := le_antisymm (by linarith [H.gain]) (not_lt.1 hlt)
    have hcard : (1 : ℝ) ≤ P.card := by exact_mod_cast hP.card_pos
    have hc1 : 0 < c := by
      rw [div_eq_iff hn.ne'] at h1; nlinarith
    have hM : 0 < ∑ s ∈ C.states, C.prob s := mass_pos
    obtain ⟨s, hs⟩ : ∃ s, 0 < d s := by
      by_contra hno
      push Not at hno
      have : ∑ s ∈ C.states, C.prob s * d s ≤ 0 :=
        Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (hno s)
      nlinarith [mul_pos hc1 hM]
    have hz := C.chance_pos z
    refine relief_superior H.relief ((relief_prefers_iff H.relief).1 ((turns_iff H).2 hc))
      (Or.inr ⟨s, by linarith [H.gain], fun s' q hq _ => ?_⟩)
    rw [H.held, H.payA s' q hq]; linarith [H.after q hq]

structure One (lA lB : C.Law) (z y₀ : W.Being) (a h H u : ℝ) (d : C.State → ℝ) : Prop where
  ne : z ≠ y₀
  chance : C.chance y₀ = C.chance z
  held : ∀ s, C.welfare lA s z = a - d s
  freed : ∀ s, C.welfare lB s z = a + h
  holderA : ∀ s, C.welfare lA s y₀ = H
  holderB : ∀ s, C.welfare lB s y₀ = H - u
  rest : ∀ s b, b ≠ z → b ≠ y₀ → C.welfare lB s b = C.welfare lA s b
  harm : ∀ s, 0 ≤ d s
  loss : u ≤ h

variable {y₀ : W.Being} {H₀ u : ℝ}

open Classical in
theorem One.same (O : One lA lB z y₀ a h H₀ u d) (s : C.State) (b : W.Being) (hb : b ∉ ({z, y₀} : Finset W.Being)) :
    C.welfare lA s b = C.welfare lB s b := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; exact (O.rest s b hb.1 hb.2).symm

open Classical in
theorem One.net (O : One lA lB z y₀ a h H₀ u d) : BareAnyTwo.net C {z, y₀} (C.welfare lA) (C.welfare lB) =
    - (C.chance z * ((h - u) * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * d s)) := by
  unfold BareAnyTwo.net
  rw [Finset.sum_product, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [Finset.sum_pair O.ne, O.held, O.freed, O.holderA, O.holderB, O.chance]; ring

theorem util_le_iff {S : Finset W.Being} {u v : C.State → W.Being → ℝ} (ho : ∀ s b, b ∉ S → u s b = v s b) :
    (∀ᶠ T in atTop, valueP C T id u ≤ valueP C T id v) ↔ BareAnyTwo.net C S u v ≤ 0 := by
  obtain ⟨κ, r, h⟩ := BareAnyTwo.onLots (C := C) S ho
  have key : ∀ᶠ T in atTop, (valueP C T id u ≤ valueP C T id v ↔ BareAnyTwo.net C S u v ≤ 0) := by
    filter_upwards [h] with T hT
    rw [(hT.2 id).1, (hT.2 id).2, BareAnyTwo.net_eq, sub_nonpos, add_le_add_iff_right, mul_le_mul_iff_right₀ hT.1]
    simp only [id]
  rw [eventually_congr key, eventually_const]

theorem total_le (O : One lA lB z y₀ a h H₀ u d) : ∀ᶠ T in atTop, C.value T id lA ≤ C.value T id lB := by
  classical
  refine (util_le_iff O.same).2 ?_
  rw [O.net, neg_nonpos]
  exact mul_nonneg (C.chance_pos z).le (add_nonneg (mul_nonneg (sub_nonneg.2 O.loss)
    (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)) (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (O.harm s)))

theorem fails_freedom {compt : C.State → W.Being → Prop} {x : W.Liberty} (O : One lA lB z y₀ a h H₀ u d)
    (hx : ¬ C.free lA z x) (hB : lB ∈ C.feasible) (he : ExactLift C lA z x lB) : ¬ FreedomTest C compt lA :=
  Ownership.fails_freedom hx hB he (total_le O)

theorem not_superior [Nonempty C.State] (O : One lA lB z y₀ a h H₀ u d) (hs : u < h ∨ ∃ s, 0 < d s) : ¬ C.Superior lA lB := by
  classical
  refine BareAnyTwo.not_superior_of_net_neg O.same ?_
  rw [O.net, neg_lt_zero]
  have hM : 0 < ∑ s ∈ C.states, C.prob s := mass_pos
  have hd : 0 ≤ ∑ s ∈ C.states, C.prob s * d s := Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (O.harm s)
  refine mul_pos (C.chance_pos z) ?_
  rcases hs with hs | ⟨s, hs⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs) hM) hd
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 O.loss) hM.le)
      (Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (O.harm s)) ⟨s, C.mem_states s, mul_pos (C.prob_pos s) hs⟩)

theorem hired_prefers (O : One lA lB z y₀ a h H₀ u d) (hu : 0 ≤ u) (hend : a ≤ H₀ - u) : C.Prefers lB lA := by
  classical
  show PrefersP C (C.welfare lB) (C.welfare lA)
  rw [FiniteLots.prefersP_iff (BareAnyTwo.onLots {z, y₀} fun s b hb => (O.same s b hb).symm)]
  intro φ hφ
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_le_sum fun s _ => ?_
  dsimp only
  rw [Finset.sum_pair O.ne, Finset.sum_pair O.ne, O.held, O.freed, O.holderA, O.holderB, O.chance, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (C.weight_pos s z).le
  refine (General.Thresholds.pair_iff (a := a - d s) (b := H₀) (a' := a + h) (b' := H₀ - u)).2 ⟨?_, ?_⟩ φ hφ
  · exact (min_le_left _ _).trans (le_min (by linarith [O.harm s, O.loss]) (by linarith [O.harm s]))
  · linarith [O.harm s, O.loss]

theorem idle_of_replacements (σ : HoldMap C) (hfin : C.feasible.Finite)
    (h : ∀ l ∈ C.feasible, Owned σ l → ∃ l' ∈ C.feasible, C.Superior l' l) (l : C.Law) :
    (limitNP σ).Justified l ↔ C.Justified l :=
  idle_of_rejected σ hfin (fun l hl ho => let ⟨l', h', hs⟩ := h l hl.1 ho; hl.2 l' h' hs) l

open Lex.Checks.TwoOffices (world)
open SmallTable (mk)

theorem corner : (cR ![3, 3, 2, 3, 20] ![0, 0, 9, 0, 20]).Superior false true := by
  refine table_superior (w := fun (l : Bool) _ => if l then ![0, 0, 9, 0, 20] else ![3, 3, 2, 3, 20]) (fun c => ?_) ?_
  · simp [Fin.sum_univ_five]
    simp only [min_def]
    split_ifs <;> linarith
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_five]

theorem idle_payer : ¬ (cR ![5, 1, 0, 5, 5] ![5, 0, 1, 5, 5]).Superior true false := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  rw [SmallTable.value_eq, SmallTable.value_eq] at hT
  simp [Fin.sum_univ_five] at hT
  linarith

theorem idle_payer_shared : Shared (C := cR ![5, 1, 0, 5, 5] ![5, 0, 1, 5, 5]) false true (2 : Fin 5)
    ({0, 1} : Finset (Fin 5)) 0 1 (fun _ => 0) (fun p : Fin 5 => if p = 1 then 1 else 5)
    fun p : Fin 5 => if p = 1 then 1 else 0 where
  out := by decide
  held s := by show (0 : ℝ) = 0 - 0; norm_num
  freed s := by show (1 : ℝ) = 0 + 1; norm_num
  payA s p hp := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rfl
    · rw [Finset.mem_singleton.1 hp]; rfl
  payB s p hp := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · show (5 : ℝ) = (if (0 : Fin 5) = 1 then 1 else 5) - if (0 : Fin 5) = 1 then 1 else 0; norm_num
    · rw [Finset.mem_singleton.1 hp]
      show (0 : ℝ) = (if (1 : Fin 5) = 1 then 1 else 5) - if (1 : Fin 5) = 1 then 1 else 0; norm_num
  rest s b h1 h2 := by
    change Fin 5 at b
    fin_cases b
    · exact absurd (by decide) h2
    · exact absurd (by decide) h2
    · exact absurd rfl h1
    · rfl
    · rfl
  chance _ _ := rfl
  gain := by norm_num
  harm _ := le_rfl
  share p _ := by change Fin 5 at p; split_ifs <;> norm_num
  before p _ := by change Fin 5 at p; split_ifs <;> norm_num
  after p _ := by change Fin 5 at p; split_ifs <;> norm_num

example : (cR ![9, 9, 2, 3, 3] ![9 - 7 / 3, 9 - 7 / 3, 9 - 7 / 3, 3, 3]).Superior true false := by
  have hcard : ((({0, 1} : Finset (Fin 5)).card : ℕ) : ℝ) = 2 := by norm_num
  refine turns_superior (P := ({0, 1} : Finset (Fin 5))) (z := (2 : Fin 5)) (a := 2) (h := 7) (c := 0) (d := fun _ => 0)
    (y := fun _ => 9) ⟨by decide, fun s => ?_, fun s => ?_, fun s p hp => ?_, fun s p hp => ?_, fun s b h1 h2 => ?_,
      fun _ _ => rfl, ?_, fun _ => le_rfl, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ (by norm_num) le_rfl
    ⟨(0 : Fin 5), by decide⟩ (fun _ _ => by norm_num) (by simp)
  · show (2 : ℝ) = 2 - 0; norm_num
  · rw [hcard]; show (9 - 7 / 3 : ℝ) = _; norm_num
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · rfl
    · rw [Finset.mem_singleton.1 hp]; rfl
  · rw [hcard]
    rcases Finset.mem_insert.1 hp with rfl | hp
    · show (9 - 7 / 3 : ℝ) = _; norm_num
    · rw [Finset.mem_singleton.1 hp]; show (9 - 7 / 3 : ℝ) = _; norm_num
  · change Fin 5 at b
    fin_cases b
    · exact absurd (by decide) h2
    · exact absurd (by decide) h2
    · exact absurd rfl h1
    · rfl
    · rfl
  all_goals rw [hcard]; norm_num

example : (cR ![9, 5, 1, 5, 5] ![9, 5, 3, 5, 5]).Superior true false := by
  refine leave_superior (z := (2 : Fin 5)) (free := fun _ => 5) (claim := fun _ => 2) (fun s => ?_) (fun s b hb => ?_)
    ⟨(0 : Fin 3), show (1 : ℝ) < 5 - 2 by norm_num⟩
  · show (3 : ℝ) = max 1 (5 - 2); norm_num
  · change Fin 5 at b
    fin_cases b
    · exact le_rfl
    · exact le_rfl
    · exact absurd rfl hb
    · exact le_rfl
    · exact le_rfl

example : (cR ![3, 20, 2, 20, 20] ![3, 33 / 2, 9, 33 / 2, 20]).Superior true false := by
  refine public_money_superior (P := ({1, 3} : Finset (Fin 5))) (z := (2 : Fin 5)) (a := 2) (h := 7) (d := fun _ => 0)
    (y := fun _ => 20) (t := fun _ => 7 / 2) (lam := 7 / 3) (u := 3)
    ⟨by decide, fun s => show (2 : ℝ) = 2 - 0 by norm_num, fun s => show (9 : ℝ) = 2 + 7 by norm_num, fun s p hp => ?_,
      fun s p hp => ?_, fun s b h1 h2 => ?_, fun _ _ => rfl, by norm_num, fun _ => le_rfl, fun _ _ => by norm_num,
      fun _ _ => by norm_num, fun _ _ => by norm_num⟩ ?_ ?_
    (Or.inr ⟨(1 : Fin 5), by decide, by norm_num, by norm_num⟩)
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · rfl
    · rw [Finset.mem_singleton.1 hp]; rfl
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · show (33 / 2 : ℝ) = 20 - 7 / 2; norm_num
    · rw [Finset.mem_singleton.1 hp]; show (33 / 2 : ℝ) = 20 - 7 / 2; norm_num
  · change Fin 5 at b
    fin_cases b
    · rfl
    · exact absurd (by decide) h2
    · exact absurd rfl h1
    · exact absurd (by decide) h2
    · rfl
  · show ∑ _p ∈ ({1, 3} : Finset (Fin 5)), (7 / 2 : ℝ) = 7 / 3 * 3; norm_num [Finset.sum_const]
  · simp only [mul_zero, Finset.sum_const_zero, add_zero]
    exact le_of_eq (by norm_num)

theorem one : One (C := cR ![3, 5, 2, 5, 5] ![0, 5, 9, 5, 5]) false true (2 : Fin 5) (0 : Fin 5) 2 7 3 3 fun _ => 0 where
  ne := by decide
  chance := rfl
  held s := by show (2 : ℝ) = 2 - 0; norm_num
  freed s := by show (9 : ℝ) = 2 + 7; norm_num
  holderA s := rfl
  holderB s := by show (0 : ℝ) = 3 - 3; norm_num
  rest s b h1 h2 := by
    change Fin 5 at b
    fin_cases b
    · exact absurd rfl h2
    · rfl
    · exact absurd rfl h1
    · rfl
    · rfl
  harm _ := le_rfl
  loss := by norm_num

example : ¬ (cR ![3, 5, 2, 5, 5] ![0, 5, 9, 5, 5]).Superior false true := not_superior one (Or.inl (by norm_num))

#print axioms leave_superior
#print axioms leave_superiorAPG
#print axioms public_money_iff
#print axioms public_money_superior
#print axioms idle_payer
#print axioms turns_iff
#print axioms turns_superior
#print axioms total_le
#print axioms fails_freedom
#print axioms not_superior
#print axioms hired_prefers
#print axioms idle_of_replacements
#print axioms corner

end Lex.BareHolding
