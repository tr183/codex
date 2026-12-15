import Lex.QuickWins
import Lex.Bottlenecks
import Lex.Employment
import Lex.BoundedTransfers

open Finset Filter

namespace Lex.MarketGapsII

open Contract

variable {W : World} {C : Contract W}

section EqualSplit

variable {G : Finset W.Being}

theorem justified_of_equal_split {l : C.Law} {m : C.State → ℝ} {w0 : ℝ} (hl : l ∈ C.feasible)
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l s b = m s)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, ∑ b ∈ G, C.welfare l' s b ≤ G.card * m s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b) : C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  obtain ⟨-, φ, hφ, hlt⟩ := hsup
  have hp := prefers_of_equalize_ge hch heq (hbound l' hl') (hout l' hl') |>.apply φ hφ
  obtain ⟨T, h1, h2⟩ := (hp.and hlt).exists
  linarith

theorem equal_split_of_largest_justified {lmax : C.Law} {w0 : ℝ} (hT : Contract.Transfers C G)
    (hG : G.Nonempty) (hch : ∀ b ∈ G, C.chance b = w0) (hmax : lmax ∈ C.feasible)
    (htot : ∀ l' ∈ C.feasible, ∀ s, Contract.total C G l' s ≤ Contract.total C G lmax s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare lmax s b) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = Contract.total C G lmax s / G.card) ∧
      (∀ s b, b ∉ G → C.welfare l s b = C.welfare lmax s b) ∧ C.Justified l := by
  classical
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  set τ : C.State → W.Being → ℝ := fun s b => Contract.total C G lmax s / G.card - C.welfare lmax s b with hτ
  have hbal : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    simp only [hτ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold Contract.total
    field_simp
    ring
  obtain ⟨l, hl, hw⟩ := hT lmax hmax τ hbal
  have heq : ∀ s, ∀ b ∈ G, C.welfare l s b = Contract.total C G lmax s / G.card := by
    intro s b hb
    rw [hw s b, ite_eq_left hb, hτ]
    ring
  have hsame : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lmax s b := by
    intro s b hb
    rw [hw s b, ite_eq_right hb, add_zero]
  refine ⟨l, hl, heq, hsame, justified_of_equal_split hl hch heq (fun l' hl' s => ?_) fun l' hl' s b hb => ?_⟩
  · rw [mul_div_cancel₀ _ hn]
    exact htot l' hl' s
  · rw [hsame s b hb]
    exact hout l' hl' s b hb

end EqualSplit

section Kind

open Classical

variable {x y : W.Being} {lK lN lC : C.Law} {g H c : ℝ}

theorem kind_rule_not_superior_none (hx : W.actor x)
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hN : ∀ s b, C.welfare lN s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hc : 0 < c) (hH : 0 ≤ H) : ¬ C.Superior lK lN := by
  obtain ⟨s0, hs0⟩ := (C.bad_possible x hx).1
  refine not_superior_of_lt (chooser_min (g + c - H)) ?_
  filter_upwards [eventually_ge_atTop (W.gen x)] with T hT
  have hle : ∀ s b, min (C.welfare lK s b) (g + c - H) ≤ min (C.welfare lN s b) (g + c - H) := by
    intro s b
    have hNs : min (C.welfare lN s b) (g + c - H) = g + c - H := by
      rw [hN s b]
      split_ifs <;> simp <;> linarith
    rw [hNs]
    exact min_le_right _ _
  have hlt : min (C.welfare lK s0 x) (g + c - H) < min (C.welfare lN s0 x) (g + c - H) := by
    rw [hK s0 x, hN s0 x, ite_eq_left hs0, ite_eq_left (Or.inl hs0), min_eq_left (by linarith), min_self]
    linarith
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hle s b) (weight_pos s b).le) ⟨s0, C.mem_states s0, ?_⟩
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s0 b) (weight_pos s0 b).le)
    ⟨x, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (weight_pos s0 x)⟩

theorem kind_rule_not_superior_cap (hx : W.actor x)
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hC : ∀ s b, C.welfare lC s b = g - c) (hcH : c < H) : ¬ C.Superior lK lC := by
  obtain ⟨s0, hs0⟩ := (C.bad_possible x hx).1
  refine not_superior_of_lt (chooser_min (g - c)) ?_
  filter_upwards [eventually_ge_atTop (W.gen x)] with T hT
  have hle : ∀ s b, min (C.welfare lK s b) (g - c) ≤ min (C.welfare lC s b) (g - c) := by
    intro s b
    rw [hC s b, min_self]
    exact min_le_right _ _
  have hlt : min (C.welfare lK s0 x) (g - c) < min (C.welfare lC s0 x) (g - c) := by
    rw [hK s0 x, hC s0 x, ite_eq_left hs0, min_eq_left (by linarith), min_self]
    linarith
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hle s b) (weight_pos s b).le) ⟨s0, C.mem_states s0, ?_⟩
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s0 b) (weight_pos s0 b).le)
    ⟨x, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (weight_pos s0 x)⟩

end Kind

section Prudence

theorem no_chooser_negative_third {φ : ℝ → ℝ} (hφ : Chooser φ) (h1 : Differentiable ℝ φ)
    (h2 : Differentiable ℝ (deriv φ)) : ¬ ∀ x, deriv (deriv (deriv φ)) x < 0 := by
  intro h3
  have hanti : StrictAnti (deriv (deriv φ)) := strictAnti_of_deriv_neg h3
  have hA : Antitone (deriv φ) := fun a b hab =>
    hφ.2.antitoneOn_deriv (fun z _ => h1 z) (Set.mem_univ a) (Set.mem_univ b) hab

  have hneg : deriv (deriv φ) 1 < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨c, hc01, hcd⟩ := exists_deriv_eq_slope (deriv φ) (zero_lt_one' ℝ)
      h2.continuous.continuousOn h2.differentiableOn
    have hpos : 0 < deriv (deriv φ) c := lt_of_le_of_lt hc (hanti hc01.2)
    rw [hcd, sub_zero, div_one] at hpos
    have := hA (zero_le_one' ℝ)
    linarith
  set ε := -deriv (deriv φ) 1 with hε
  have hε0 : 0 < ε := by linarith
  set X := 1 + (|deriv φ 1| + 1) / ε with hX
  have hX1 : 1 < X := by
    have : 0 < (|deriv φ 1| + 1) / ε := div_pos (by positivity) hε0
    linarith

  have hslope : deriv φ X < 0 := by
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (deriv φ) hX1 h2.continuous.continuousOn h2.differentiableOn
    have hlt : deriv (deriv φ) c < -ε := by rw [hε, neg_neg]; exact hanti hc.1
    rw [hcd, div_lt_iff₀ (by linarith)] at hlt
    have e : ε * (X - 1) = |deriv φ 1| + 1 := by
      rw [hX, add_sub_cancel_left, mul_div_cancel₀ _ hε0.ne']
    have := le_abs_self (deriv φ 1)
    nlinarith

  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ (lt_add_one X) h1.continuous.continuousOn h1.differentiableOn
  have hdc : deriv φ c < 0 := lt_of_le_of_lt (hA hc.1.le) hslope
  rw [hcd, add_sub_cancel_left, div_one] at hdc
  have := hφ.1 (le_of_lt (lt_add_one X))
  linarith

noncomputable def smoothMin (x : ℝ) : ℝ := x - Real.sqrt (1 + x ^ 2)

theorem smoothMin_chooser : Chooser smoothMin := by
  have key : ∀ a : ℝ, 0 ≤ Real.sqrt (1 + a ^ 2) ∧ Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := fun a =>
    ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have ge : ∀ a : ℝ, a ≤ Real.sqrt (1 + a ^ 2) ∧ -a ≤ Real.sqrt (1 + a ^ 2) := by
    intro a
    obtain ⟨h0, h2⟩ := key a
    constructor <;> nlinarith [sq_nonneg (Real.sqrt (1 + a ^ 2) - a), sq_nonneg (Real.sqrt (1 + a ^ 2) + a)]
  refine ⟨fun a b hab => ?_, ⟨convex_univ, fun a _ b _ t s ht hs hts => ?_⟩⟩
  · unfold smoothMin
    obtain ⟨hA0, hA2⟩ := key a
    obtain ⟨hB0, hB2⟩ := key b
    obtain ⟨ha1, ha2⟩ := ge a
    obtain ⟨hb1, hb2⟩ := ge b
    set A := Real.sqrt (1 + a ^ 2)
    set B := Real.sqrt (1 + b ^ 2)
    have hAB : 0 < A + B := by nlinarith
    have hprod : (B - A) * (A + B) = (b - a) * (b + a) := by nlinarith
    have hle : (b - a) * (b + a) ≤ (b - a) * (A + B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : B - A ≤ b - a := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  · simp only [smul_eq_mul, smoothMin]
    obtain ⟨hA0, hA2⟩ := key a
    obtain ⟨hB0, hB2⟩ := key b
    set A := Real.sqrt (1 + a ^ 2)
    set B := Real.sqrt (1 + b ^ 2)
    have hAB : 1 + a * b ≤ A * B := by
      have h1 : (1 + a * b) ^ 2 ≤ (A * B) ^ 2 := by
        rw [mul_pow, hA2, hB2]
        nlinarith [sq_nonneg (a - b)]
      exact abs_le_of_sq_le_sq' h1 (mul_nonneg hA0 hB0) |>.2
    have hsq : Real.sqrt (1 + (t * a + s * b) ^ 2) ≤ t * A + s * B := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have e1 : (t * A + s * B) ^ 2 = t ^ 2 * A ^ 2 + s ^ 2 * B ^ 2 + 2 * (t * s) * (A * B) := by ring
      rw [e1, hA2, hB2]
      have hts0 : 0 ≤ t * s := mul_nonneg ht hs
      have e2 : (1 : ℝ) = (t + s) ^ 2 := by rw [hts]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hAB hts0]
    nlinarith

theorem smoothMin_not_prudent : ¬ QuickWins.Prudent smoothMin := by
  intro h
  have h0 := h 0 (91 / 60) (209 / 120) (by norm_num) (by norm_num)
  have s : ∀ x q : ℝ, 0 ≤ q → 1 + x ^ 2 = q ^ 2 → smoothMin x = x - q := fun x q hq e => by
    rw [smoothMin, e, Real.sqrt_sq hq]
  rw [s 0 1 (by norm_num) (by norm_num), s (0 - 91 / 60 + 209 / 120) (41 / 40) (by norm_num) (by norm_num),
    s (0 - 91 / 60 - 209 / 120) (409 / 120) (by norm_num) (by norm_num),
    s (0 - 91 / 60) (109 / 60) (by norm_num) (by norm_num), s (0 + 209 / 120) (241 / 120) (by norm_num) (by norm_num),
    s (0 - 209 / 120) (241 / 120) (by norm_num) (by norm_num)] at h0
  norm_num at h0

theorem smooth_choosers_split_on_prudence :
    (Chooser id ∧ QuickWins.Prudent id) ∧ (Chooser smoothMin ∧ ¬ QuickWins.Prudent smoothMin) :=
  ⟨⟨chooser_id, QuickWins.id_prudent⟩, smoothMin_chooser, smoothMin_not_prudent⟩

end Prudence

namespace Models

open Classical Worlds

theorem cT_equal_split : Employment.Models.cT.Justified (Employment.Models.LM.free, Employment.Models.eqT) := by
  refine justified_of_equal_split (G := univ) (m := fun _ => 4 / 3) (w0 := 1)
    ⟨Set.mem_univ _, fun s => ?_⟩ (fun _ _ => rfl) (fun s b _ => ?_) ?_ (fun _ _ _ b hb => absurd (mem_univ b) hb)
  · show ∑ b, (4 / 3 - Employment.Models.wM .free s b) = 0
    norm_num [Employment.Models.wM, Fin.sum_univ_three]
  · show Employment.Models.wM .free s b + (4 / 3 - Employment.Models.wM .free s b) = 4 / 3
    ring
  · rintro ⟨l, τ⟩ ⟨-, hτ⟩ s
    show ∑ b ∈ univ, (Employment.Models.wM l s b + τ s b) ≤ ((univ : Finset (Fin 3)).card : ℝ) * (4 / 3)
    rw [Finset.sum_add_distrib, hτ s]
    cases l <;> norm_num [Employment.Models.wM, Fin.sum_univ_three]

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wk (l : Fin 4) (s : Fin 3 × Unit) (_ : Fin 3) : ℝ :=
  if l = 0 then (if s.1 = 0 then -6 else 0)
  else if l = 1 then (if s.1 = 1 then -6 else 0)
  else if l = 2 then (if s.1 = 2 then 5 / 2 else -7 / 2)
  else -5 / 2

noncomputable abbrev cK : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit (Fin 4) Unit wk (fun _ _ _ => ()) (fun _ _ => True)

theorem nsupK {l' l : Fin 4} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∑ s : Fin 3 × Unit, (φ (wk l' s 0) + φ (wk l' s 1) + φ (wk l' s 2)) <
      ∑ s : Fin 3 × Unit, (φ (wk l s 0) + φ (wk l s 1) + φ (wk l s 2))) :
    ¬ (cK (kd := kd) (hna := hna)).Superior l' l :=
  not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by rw [mk3_value, mk3_value]; exact h)

theorem mirrorK (T : ℕ) (φ : ℝ → ℝ) :
    (cK (kd := kd) (hna := hna)).value T φ 0 = (cK (kd := kd) (hna := hna)).value T φ 1 := by
  rw [mk3_value, mk3_value]
  simp [wk, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem kindMenu :
    (∀ s b, (cK (kd := kd) (hna := hna)).welfare 0 s b =
        if (cK (kd := kd) (hna := hna)).bad s 0 then 0 - 6 else 0) ∧
      (∀ s b, (cK (kd := kd) (hna := hna)).welfare 2 s b =
        if (cK (kd := kd) (hna := hna)).bad s 0 ∨ (cK (kd := kd) (hna := hna)).bad s 1 then 0 + 5 / 2 - 6
          else 0 + 5 / 2) ∧
      (∀ s b, (cK (kd := kd) (hna := hna)).welfare 3 s b = 0 - 5 / 2) ∧
      (∀ l, (cK (kd := kd) (hna := hna)).Justified l) ∧ BadMinority (cK (kd := kd) (hna := hna)) ∧
      (∀ T φ, (cK (kd := kd) (hna := hna)).value T φ 0 = (cK (kd := kd) (hna := hna)).value T φ 1) ∧
      (∀ T, (cK (kd := kd) (hna := hna)).value T (fun z => min z 0) 2 <
        (cK (kd := kd) (hna := hna)).value T (fun z => min z 0) 0) ∧
      (∀ T, (cK (kd := kd) (hna := hna)).value T id 0 < (cK (kd := kd) (hna := hna)).value T id 2) := by
  refine ⟨fun s b => ?_, fun s b => ?_, fun s b => ?_, fun l => ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3_badMinority _ _ _, mirrorK, fun T => ?_, fun T => ?_⟩
  · obtain ⟨j, u⟩ := s
    show wk 0 (j, u) b = _
    split_ifs with h
    · have h' : (0 : Fin 3) = j := h
      subst h'
      norm_num [wk]
    · have h' : j ≠ 0 := fun e => h (show (0 : Fin 3) = j from e.symm)
      simp [wk, h']
  · obtain ⟨j, u⟩ := s
    show wk 2 (j, u) b = _
    split_ifs with h
    · have h' : (0 : Fin 3) = j ∨ (1 : Fin 3) = j := h
      rcases h' with e | e <;> subst e <;> norm_num [wk]
    · have h' : ¬ ((0 : Fin 3) = j ∨ (1 : Fin 3) = j) := h
      fin_cases j
      · exact absurd (Or.inl rfl) h'
      · exact absurd (Or.inr rfl) h'
      · norm_num [wk]
  · show wk 3 s b = 0 - 5 / 2
    norm_num [wk]
  · have hfour : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
    have hmirror : ∀ {l l' : Fin 4}, (∀ T φ, (cK (kd := kd) (hna := hna)).value T φ l =
        (cK (kd := kd) (hna := hna)).value T φ l') → ¬ (cK (kd := kd) (hna := hna)).Superior l' l := by
      intro l l' he h
      obtain ⟨-, φ, -, hlt⟩ := h
      obtain ⟨T, hT⟩ := hlt.exists
      rw [he T φ] at hT
      exact lt_irrefl _ hT
    have hid : ∀ {l l' : Fin 4}, ∑ s : Fin 3 × Unit, (id (wk l' s 0) + id (wk l' s 1) + id (wk l' s 2)) <
        ∑ s : Fin 3 × Unit, (id (wk l s 0) + id (wk l s 1) + id (wk l s 2)) →
        ¬ (cK (kd := kd) (hna := hna)).Superior l' l := nsupK chooser_id
    rcases hfour l with rfl | rfl | rfl | rfl <;> rcases hfour l' with rfl | rfl | rfl | rfl
    · exact Contract.superior_irrefl _
    · exact hmirror (mirrorK)
    · exact nsupK (chooser_min 0) (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three, min_def])
    · exact hid (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three])
    · exact hmirror fun T φ => (mirrorK T φ).symm
    · exact Contract.superior_irrefl _
    · exact nsupK (chooser_min 0) (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three, min_def])
    · exact hid (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three])
    · exact hid (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three])
    · exact hid (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three])
    · exact Contract.superior_irrefl _
    · exact hid (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three])
    · exact nsupK (chooser_min (-5 / 2)) (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three, min_def])
    · exact nsupK (chooser_min (-5 / 2)) (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three, min_def])
    · exact nsupK (chooser_min (-5 / 2)) (by norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _
  · rw [mk3_value, mk3_value]
    norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three, min_def]
  · rw [mk3_value, mk3_value]
    norm_num [wk, Fintype.sum_prod_type, Fin.sum_univ_three]

end Models

end Lex.MarketGapsII

namespace Lex.MarketGapsII
open Contract

variable {W : World} {C : Contract W}

variable {G : Finset W.Being}

theorem equal_split_of_largest_justified_of_boundedTransfers {lmax : C.Law} {w0 : ℝ} (hT : Contract.BoundedTransfers C G)
    (hG : G.Nonempty) (hch : ∀ b ∈ G, C.chance b = w0) (hmax : lmax ∈ C.feasible)
    (htot : ∀ l' ∈ C.feasible, ∀ s, Contract.total C G l' s ≤ Contract.total C G lmax s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare lmax s b)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.total C G lmax s / G.card)) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = Contract.total C G lmax s / G.card) ∧
      (∀ s b, b ∉ G → C.welfare l s b = C.welfare lmax s b) ∧ C.Justified l := by
  classical
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  set τ : C.State → W.Being → ℝ := fun s b => Contract.total C G lmax s / G.card - C.welfare lmax s b with hτ
  have hbal : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    simp only [hτ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold Contract.total
    field_simp
    ring
  obtain ⟨l, hl, hw⟩ := hT lmax hmax τ hbal fun s b hb => by
    rw [show C.welfare lmax s b + τ s b = Contract.total C G lmax s / G.card by simp only [hτ]; ring]
    exact hreach s b hb
  have heq : ∀ s, ∀ b ∈ G, C.welfare l s b = Contract.total C G lmax s / G.card := by
    intro s b hb
    rw [hw s b, ite_eq_left hb, hτ]
    ring
  have hsame : ∀ s b, b ∉ G → C.welfare l s b = C.welfare lmax s b := by
    intro s b hb
    rw [hw s b, ite_eq_right hb, add_zero]
  refine ⟨l, hl, heq, hsame, justified_of_equal_split hl hch heq (fun l' hl' s => ?_) fun l' hl' s b hb => ?_⟩
  · rw [mul_div_cancel₀ _ hn]
    exact htot l' hl' s
  · rw [hsame s b hb]
    exact hout l' hl' s b hb

end Lex.MarketGapsII
