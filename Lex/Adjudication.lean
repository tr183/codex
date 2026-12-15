import Lex.Evidence
import Lex.Accountability
import Lex.Lineages
import Lex.ThreeActors

open Finset

namespace Lex.Adjudication

variable {W : World} {C : Contract W}

noncomputable def termErr (e : ℕ → ℝ) (T : ℕ) : ℝ := (∑ k ∈ range T, e k) / T

variable {e : ℕ → ℝ}

theorem termErr_succ (e : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    termErr e (T + 1) = (T * termErr e T + e T) / (T + 1) := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  simp only [termErr, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp

theorem termErr_succ_lt_iff {T : ℕ} (hT : 0 < T) : termErr e (T + 1) < termErr e T ↔ e T < termErr e T := by
  have hpos : (0 : ℝ) < T + 1 := by positivity
  rw [termErr_succ e hT, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

theorem avg_gt {a x y : ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : a ≤ x) (hy : a < y) : a < (T * x + y) / (T + 1) := by
  rw [lt_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx hT
  linarith

theorem longer_term_worse {K : ℕ} (hK : 0 < K) (h : ∀ k, K ≤ k → termErr e K < e k) (n : ℕ) :
    termErr e K < termErr e (K + n + 1) := by
  induction n with
  | zero =>
    rw [add_zero, termErr_succ e hK]
    exact avg_gt (Nat.cast_nonneg K) le_rfl (h K le_rfl)
  | succ n ih =>
    show termErr e K < termErr e (K + n + 1 + 1)
    rw [termErr_succ e (by omega)]
    exact avg_gt (Nat.cast_nonneg _) ih.le (h _ (by omega))

theorem exists_best_term {K : ℕ} (hK : 0 < K) (h : ∀ k, K ≤ k → termErr e K < e k) :
    ∃ T, 0 < T ∧ T ≤ K ∧ ∀ T', 0 < T' → termErr e T ≤ termErr e T' := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 K) (termErr e)
    ⟨K, Finset.mem_Icc.2 ⟨hK, le_rfl⟩⟩
  obtain ⟨hT1, hTK⟩ := Finset.mem_Icc.1 hT
  refine ⟨T, hT1, hTK, fun T' hT' => ?_⟩
  rcases le_or_gt T' K with hle | hlt
  · exact hmin T' (Finset.mem_Icc.2 ⟨hT', hle⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact (hmin K (Finset.mem_Icc.2 ⟨hK, le_rfl⟩)).trans (longer_term_worse hK h n).le

theorem learning_longer_better (he : StrictAnti e) {T : ℕ} (hT : 0 < T) : termErr e (T + 1) < termErr e T := by
  rw [termErr_succ_lt_iff hT]
  unfold termErr
  rw [lt_div_iff₀ (by exact_mod_cast hT)]
  have h : ∑ k ∈ range T, e T < ∑ k ∈ range T, e k :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hT.ne') fun k hk => he (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

theorem term_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {T T' : ℕ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = termErr e T * case b ∧
      Courts.mass C R.wrong' b = termErr e T' * case b)
    (hE : termErr e T' ≤ termErr e T) (hlt : R.burden < (termErr e T - termErr e T') * R.stake case) :
    C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h hE hlt

theorem longer_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {K : ℕ} (hK : 0 < K)
    (hD : ∀ k, K ≤ k → termErr e K < e k) (n : ℕ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = termErr e K * case b ∧
      Courts.mass C R.wrong' b = termErr e (K + n + 1) * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (longer_term_worse hK hD n) hs

theorem postTerm_gap (e₀ β d T : ℝ) : (e₀ + β * (1 - e₀) * (d / T)) - e₀ = β * (1 - e₀) * d / T := by
  ring

theorem pension_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β d T : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀) * (d / T)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * d / T * R.stake case) : C.Superior l' l := by
  have h0 : 0 ≤ β * (1 - e₀) * (d / T) := mul_nonneg (mul_nonneg hβ (by linarith)) (div_nonneg hd hT)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

alias nonrenewable_superior := Courts.insulation_superior

theorem concurrence_gap (e₀ β p : ℝ) :
    (e₀ + p * β * (1 - e₀)) - (e₀ + p ^ 2 * β * (1 - e₀)) = p * (1 - p) * β * (1 - e₀) := by
  ring

theorem concurrence_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b)
    (hlt : R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have h0 : 0 ≤ p * (1 - p) * β * (1 - e₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ) (by linarith)
  have hg := concurrence_gap e₀ β p
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [hg]))

open Classical in

theorem same_control_concur {K : Control C} (h : Corporations.ControlTogether C K) {a b : W.Being}
    (hab : K.Same a b) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s a ∧ C.bad s b then 1 else 0) = C.pBad a := by
  have key : ∀ s, (if C.bad s a ∧ C.bad s b then (1 : ℝ) else 0) = if C.bad s a then 1 else 0 := by
    intro s
    by_cases ha : C.bad s a
    · have hb := (h s a b hab).1 ha
      simp [ha, hb]
    · simp [ha]
  rw [Finset.sum_congr rfl fun s _ => by rw [key s], Contract.sum_ite_bad]
  ring

open Classical in

theorem controlled_pBad {K : Control C} (h : Corporations.ControlTogether C K) {j p : W.Being}
    (hjp : K.Same j p) :
    C.pBad j = C.pBad p := by
  unfold Contract.pBad
  rw [Finset.filter_congr fun s _ => h s j p hjp]

open Classical in

theorem controlled_judge_rate {K : Control C} (h : Corporations.ControlTogether C K) {j p : W.Being}
    (hjp : K.Same j p)
    (e₀ : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s j then 1 else e₀) =
      C.pBad p + (∑ s ∈ C.states, C.prob s - C.pBad p) * e₀ := by
  rw [Contract.sum_ite_bad, controlled_pBad h hjp, mul_one]

theorem point_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N j : ℕ) : 0 ≤ Majority.point p N j := by
  unfold Majority.point
  have := sub_nonneg.2 hp1
  positivity

theorem capture_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N j : ℕ) :
    Majority.tail p N (j + 1) ≤ Majority.tail p N j := by
  have h := Majority.tail_sub_succ p N j
  have := point_nonneg hp0 hp1 N j
  linarith

theorem capture_strict {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N j : ℕ} (hj : j ≤ N) :
    Majority.tail p N (j + 1) < Majority.tail p N j := by
  have h := Majority.tail_sub_succ p N j
  have hc : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h1 : 0 < 1 - p := by linarith
  have : 0 < Majority.point p N j := by
    unfold Majority.point
    positivity
  linarith

theorem supermajority_lowers {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) {j j' : ℕ} (hjj : j ≤ j') :
    Majority.tail p N j' ≤ Majority.tail p N j :=
  (antitone_nat_of_succ_le fun j => capture_antitone hp0 hp1 N j) hjj

theorem stall_monotone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) {j j' : ℕ} (hjj : j ≤ j') :
    1 - Majority.tail (1 - p) N j ≤ 1 - Majority.tail (1 - p) N j' := by
  have := supermajority_lowers (p := 1 - p) (by linarith) (by linarith) N hjj
  linarith

theorem threshold_step (p β δ : ℝ) (N j : ℕ) :
    (Majority.tail p N j * β + (1 - Majority.tail (1 - p) N j) * δ) -
      (Majority.tail p N (j + 1) * β + (1 - Majority.tail (1 - p) N (j + 1)) * δ) =
      Majority.point p N j * β - Majority.point (1 - p) N j * δ := by
  have h1 := Majority.tail_sub_succ p N j
  have h2 := Majority.tail_sub_succ (1 - p) N j
  linear_combination β * h1 - δ * h2

theorem lot_gap (e₀ β κ p δ : ℝ) : (e₀ + κ * β) - (e₀ + δ + p * β) = (κ - p) * β - δ := by
  ring

theorem lot_better_iff {e₀ β κ p δ : ℝ} : e₀ + δ + p * β < e₀ + κ * β ↔ δ < (κ - p) * β := by
  constructor <;> intro h <;> linarith

theorem lot_worse_of_no_capture {e₀ β κ p δ : ℝ} (hβ : 0 ≤ β) (hκ : κ ≤ p) (hδ : 0 < δ) :
    e₀ + κ * β < e₀ + δ + p * β := by
  have := mul_le_mul_of_nonneg_right hκ hβ
  linarith

theorem lot_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β κ p δ : ℝ} (hgap : δ ≤ (κ - p) * β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + δ + p * β) * case b)
    (hlt : R.burden < ((κ - p) * β - δ) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

theorem lot_panel_beats_body {ρ κ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hκ : ρ ≤ κ) :
    1 - Majority.jury (1 - ρ) 1 < κ := by
  rw [Majority.lot_panel_err]
  exact (Lineages.three_independent_lt h0 h1).trans_le hκ

theorem elected_panders {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {merits popular : C.Action} (h : C.payoffIf l s j merits < C.payoffIf l s j popular) :
    C.act l s j ≠ merits :=
  Contract.act_ne_of_lt hj hs h

noncomputable def electedErr (σ α E : ℝ) : ℝ := σ * (1 - α) + (1 - σ) * E

theorem electedErr_sub (σ α E : ℝ) : electedErr σ α E - E = σ * ((1 - α) - E) := by
  unfold electedErr
  ring

theorem review_lowers_iff {σ α E : ℝ} (hσ : 0 < σ) : E < electedErr σ α E ↔ E < 1 - α := by
  have h := electedErr_sub σ α E
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    have := mul_nonpos_of_nonneg_of_nonpos hσ.le (by linarith : (1 - α) - E ≤ 0)
    linarith
  · intro h1
    have := mul_pos hσ (by linarith : 0 < (1 - α) - E)
    linarith

theorem election_better_of_informed {σ α E : ℝ} (hσ : 0 < σ) (h : 1 - α < E) : electedErr σ α E < E := by
  have h1 := electedErr_sub σ α E
  have := mul_pos hσ (by linarith : 0 < E - (1 - α))
  linarith

theorem review_beats_election {σ α q : ℝ} (hσ : 0 < σ) (hα : α ≤ 1 / 2) (hq : 1 / 2 < q) (hq1 : q ≤ 1) :
    1 - Majority.jury q 1 < electedErr σ α (1 - Majority.jury q 1) := by
  rw [review_lowers_iff hσ]
  have := Majority.jury_ge hq.le hq1 1
  linarith

theorem review_beats_election_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) {σ α : ℝ}
    (hσ : 0 < σ) (hα : α ≤ 1 / 2) :
    1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) 1 <
      electedErr σ α (1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) 1) :=
  review_beats_election hσ hα (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj).le

theorem review_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {σ α E : ℝ} (hσ : 0 ≤ σ) (hE : E ≤ 1 - α)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = electedErr σ α E * case b ∧
      Courts.mass C R.wrong' b = E * case b)
    (hlt : R.burden < σ * ((1 - α) - E) * R.stake case) : C.Superior l' l := by
  have h1 := electedErr_sub σ α E
  have h0 := mul_nonneg hσ (by linarith : 0 ≤ (1 - α) - E)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

theorem review_not_superior_of_informed {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    {σ α E : ℝ} (hσ : 0 < σ) (hinf : 1 - α < E)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = electedErr σ α E * case b ∧
      Courts.mass C R.wrong' b = E * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (election_better_of_informed hσ hinf) hs

theorem mixed_gap (εP εM κ π β : ℝ) :
    (εP + κ * β) - (εM + κ * π * β) = κ * (1 - π) * β - (εM - εP) := by
  ring

theorem lay_lowers_iff {εP εM κ π β : ℝ} : εM + κ * π * β < εP + κ * β ↔ εM - εP < κ * (1 - π) * β := by
  have := mixed_gap εP εM κ π β
  constructor <;> intro h <;> linarith

theorem lay_raises_of {εP εM κ π β : ℝ} (h : κ * (1 - π) * β < εM - εP) : εP + κ * β < εM + κ * π * β := by
  have := mixed_gap εP εM κ π β
  linarith

theorem placement_best {ι : Type*} (S : Finset ι) (EP EM w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, w i * min (EP i) (EM i) ≤ ∑ i ∈ S, w i * EP i ∧
      ∑ i ∈ S, w i * min (EP i) (EM i) ≤ ∑ i ∈ S, w i * EM i :=
  ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi),
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)⟩

theorem lay_panel_capture {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) : 1 - Majority.jury (1 - ρ) 1 < ρ :=
  lot_panel_beats_body h0 h1 le_rfl

theorem lay_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {εP εM κ π β : ℝ} (hgap : εM - εP ≤ κ * (1 - π) * β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (εP + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (εM + κ * π * β) * case b)
    (hlt : R.burden < (κ * (1 - π) * β - (εM - εP)) * R.stake case) : C.Superior l' l := by
  have h1 := mixed_gap εP εM κ π β
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

noncomputable def corrRight (ρ q : ℝ) (m : ℕ) : ℝ := ρ * q + (1 - ρ) * Majority.jury q m

theorem corrRight_one (q : ℝ) (m : ℕ) : corrRight 1 q m = Majority.jury q 0 := by
  simp [corrRight, Majority.jury_zero]

theorem corrRight_zero (q : ℝ) (m : ℕ) : corrRight 0 q m = Majority.jury q m := by
  simp [corrRight]

theorem corrRight_sub (ρ q : ℝ) (m : ℕ) : corrRight ρ q m - q = (1 - ρ) * (Majority.jury q m - q) := by
  unfold corrRight
  ring

theorem corrRight_strictAnti {q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    StrictAnti fun ρ => corrRight ρ q m := by
  intro ρ ρ' hρ
  have hj : q < Majority.jury q m := by
    have := Majority.jury_strictMono hq hq1 (show 0 < m by omega)
    rwa [Majority.jury_zero] at this
  show ρ' * q + (1 - ρ') * Majority.jury q m < ρ * q + (1 - ρ) * Majority.jury q m
  nlinarith

theorem diverse_beats_copies {q ρ : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) (hρ : ρ < 1) :
    corrRight 1 q m < corrRight ρ q m :=
  corrRight_strictAnti hq hq1 hm hρ

theorem copy_review_useless {e e' : ℝ} (he1 : e ≤ 1) (he' : 0 ≤ e') :
    ¬ Courts.errAfter e 0 e' 1 < Courts.errAfter e 0 e' 0 := by
  rw [Courts.appeal_lowers_iff]
  have := mul_nonneg (sub_nonneg.2 he1) he'
  intro h
  linarith

theorem corr_review_value (e r e' ρ : ℝ) :
    Courts.drop (Courts.errAfter e ((1 - ρ) * r) e') 0 = e * (1 - ρ) * r - (1 - e) * e' := by
  rw [Courts.drop_errAfter_zero]
  ring

theorem ai_bar_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  Courts.Reform.not_justified_of_rates R hp hc h hE hlt hf

theorem undisclosed_any_weight {PG PI π : ℝ} (hG : 0 < PG) (hI : 0 < PI) (h0 : 0 < π) (h1 : π < 1) :
    ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Evidence.reportPost PG PI α β = π :=
  Evidence.uncalibrated_any_posterior hG hI h0 h1

theorem publicity_gap (p d d' : ℝ) : p * (1 - d) - p * (1 - d') = p * (d' - d) := by
  ring

theorem publicity_deters {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {wrong merits : C.Action} {b₀ μ d V : ℝ} (hw : C.payoffIf l s j wrong = b₀ + μ - d * V)
    (hm : C.payoffIf l s j merits = b₀) (hμ : μ < d * V) : C.act l s j ≠ wrong :=
  Contract.act_ne_of_lt (a := wrong) (a' := merits) hj hs (by rw [hw, hm]; linarith)

theorem publicity_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' : ℝ} (hp0 : 0 ≤ p) (hd : d ≤ d')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - d) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - d') * case b)
    (hlt : R.burden < p * (d' - d) * R.stake case) : C.Superior l' l := by
  have h0 := mul_nonneg hp0 (sub_nonneg.2 hd)
  have h1 := publicity_gap p d d'
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

theorem reasons_gap (e r r' e' : ℝ) :
    Courts.errAfter e r e' 1 - Courts.errAfter e r' e' 1 = e * (r' - r) := by
  simp only [Courts.errAfter]
  ring

theorem reasons_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' e' : ℝ} (he : 0 ≤ e) (hr : r ≤ r')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e r e' 1 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e r' e' 1 * case b)
    (hlt : R.burden < e * (r' - r) * R.stake case) : C.Superior l' l := by
  have h0 := mul_nonneg he (sub_nonneg.2 hr)
  have h1 := reasons_gap e r r' e'
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

theorem publication_gap (v k k' : ℝ) : (1 - k) * v - (1 - k') * v = (k' - k) * v := by
  ring

theorem inconsistency_eq (e : ℝ) : e * (1 - e) + (1 - e) * e = 2 * e * (1 - e) := by
  ring

theorem inconsistency_pos {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : 0 < 2 * e * (1 - e) := by
  have := mul_pos h0 (by linarith : 0 < 1 - e)
  linarith

theorem precedent_same_rate (e : ℝ) : e * 1 + (1 - e) * 0 = e ∧ e * 0 + (1 - e) * 0 = 0 := by
  constructor <;> ring

theorem precedent_superior {l l' : C.Law} (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) : C.Superior l' l :=
  Contract.superior_of_paretoBetter ⟨hle, hlt⟩

theorem overrule_gain (π N L R : ℝ) : N * L * π - (N * L * (1 - π) + R) = (2 * π - 1) * N * L - R := by
  ring

theorem overrule_needs_doubt {π N L R : ℝ} (hNL : 0 ≤ N * L) (hR : 0 ≤ R) (h : R < (2 * π - 1) * N * L) :
    1 / 2 < π := by
  by_contra hπ
  push Not at hπ
  have : (2 * π - 1) * (N * L) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hNL
  nlinarith

theorem prospective_better_iff (π N L R : ℝ) :
    (2 * π - 1) * N * L - R < (2 * π - 1) * (N - 1) * L ↔ (2 * π - 1) * L < R := by
  constructor <;> intro h <;> nlinarith

theorem overrule_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {π : ℝ} (hπ : 1 / 2 ≤ π)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = π * case b ∧ Courts.mass C R.wrong' b = (1 - π) * case b)
    (hlt : R.burden < (2 * π - 1) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

theorem deviation_final (Eprec Edev : ℝ) : 1 * Eprec + (1 - 1) * Edev = Eprec := by
  ring

theorem deviation_pays_iff (a Eprec Edev L cA : ℝ) :
    (a * Eprec + (1 - a) * Edev) * L + cA < Eprec * L ↔ cA < (1 - a) * (Eprec - Edev) * L := by
  constructor <;> intro h <;> nlinarith

theorem special_gap (eG eS κG κS β r : ℝ) :
    (eG + κG * β) - (eS + κS * β * (1 - r)) = (eG - eS) - (κS * (1 - r) - κG) * β := by
  ring

theorem special_lowers_iff {eG eS κG κS β r : ℝ} :
    eS + κS * β * (1 - r) < eG + κG * β ↔ (κS * (1 - r) - κG) * β < eG - eS := by
  have := special_gap eG eS κG κS β r
  constructor <;> intro h <;> linarith

theorem review_widens {eS κS β r r' : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κS) (hr : r ≤ r') :
    eS + κS * β * (1 - r') ≤ eS + κS * β * (1 - r) := by
  have := mul_nonneg hκ hβ
  nlinarith

theorem special_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eG eS κG κS β r : ℝ} (hgap : (κS * (1 - r) - κG) * β ≤ eG - eS)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (eG + κG * β) * case b ∧
      Courts.mass C R.wrong' b = (eS + κS * β * (1 - r)) * case b)
    (hlt : R.burden < ((eG - eS) - (κS * (1 - r) - κG) * β) * R.stake case) : C.Superior l' l := by
  have h1 := special_gap eG eS κG κS β r
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

section Models

open ThreeActors.Courts3

noncomputable abbrev CM : Contract (Worlds.humans 3) := CD (1 / 8) (by norm_num) Set.univ

noncomputable abbrev RM : Courts.Reform CM 0 1 := RD (1 / 8) (by norm_num) Set.univ

theorem model_badMinority : BadMinority CM :=
  court_badMinority 3 Courts.luck4 Courts.luck4_pos (Fin 3) Set.univ (σD (1 / 8)) (σD_nonneg (by norm_num))

theorem RM_progressive : RM.Progressive := RD_progressive (by norm_num) (by norm_num) Set.univ

theorem RM_facts : (∀ b ∈ RM.parties, Courts.mass CM RM.wrong b = 1 / 2 * 1 ∧
      Courts.mass CM RM.wrong' b = 1 / 4 * 1) ∧ RM.burden = 1 / 8 ∧ RM.stake (fun _ => 1) = 1 :=
  ⟨RD_rates (by norm_num) Set.univ, RD_burden _ _, RD_stake _ _⟩

theorem RM_case : ∀ b ∈ RM.parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b := fun _ _ => zero_le_one

theorem RM_rates {E E' : ℝ} (hE : E = 1 / 2) (hE' : E' = 1 / 4) :
    ∀ b ∈ RM.parties, Courts.mass CM RM.wrong b = E * (fun _ => (1 : ℝ)) b ∧
      Courts.mass CM RM.wrong' b = E' * (fun _ => (1 : ℝ)) b := by
  intro b hb
  rw [(RM_facts.1 b hb).1, (RM_facts.1 b hb).2, hE, hE']
  constructor <;> norm_num

theorem RM_worth {g : ℝ} (hg : g = 1 / 4) : RM.burden < g * RM.stake (fun _ => 1) := by
  rw [RM_facts.2.1, RM_facts.2.2, hg]
  norm_num

noncomputable def eM : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else if k = 1 then 0 else 1

theorem term_model : termErr eM 1 = 1 / 2 ∧ termErr eM 2 = 1 / 4 ∧
    ∀ n, termErr eM 2 < termErr eM (2 + n + 1) := by
  have h1 : termErr eM 1 = 1 / 2 := by simp [termErr, eM]
  have h2 : termErr eM 2 = 1 / 4 := by simp [termErr, eM, Finset.sum_range_succ]; norm_num
  refine ⟨h1, h2, longer_term_worse (by norm_num) (fun k hk => ?_)⟩
  rw [h2]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have : eM k = 1 := by simp [eM, hk0, hk1]
  rw [this]
  norm_num

theorem consistent :
    BadMinority CM ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      ¬ CM.Justified 0 := by
  have hp := RM_progressive
  refine ⟨model_badMinority, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact term_superior RM hp RM_case (RM_rates term_model.1 term_model.2.1)
      (by rw [term_model.1, term_model.2.1]; norm_num) (RM_worth (by rw [term_model.1, term_model.2.1]; norm_num))
  ·
    exact pension_superior (e₀ := 1 / 4) (β := 1 / 3) (d := 1) (T := 1) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (RM_rates (by norm_num) rfl) (RM_worth (by norm_num))
  ·
    exact concurrence_superior (e₀ := 0) (β := 1) (p := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact lot_superior (e₀ := 0) (β := 1) (κ := 1 / 2) (p := 1 / 8) (δ := 1 / 8) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact review_superior (σ := 1) (α := 1 / 2) (E := 1 / 4) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num [electedErr]) rfl) (RM_worth (by norm_num))
  ·
    exact lay_superior (εP := 0) (εM := 0) (κ := 1 / 2) (π := 1 / 2) (β := 1) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact publicity_superior (p := 3 / 4) (d := 1 / 3) (d' := 2 / 3) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact reasons_superior (e := 1 / 2) (r := 0) (r' := 1 / 2) (e' := 0) RM hp RM_case (by norm_num)
      (by norm_num) (RM_rates (by norm_num [Courts.errAfter]) (by norm_num [Courts.errAfter]))
      (RM_worth (by norm_num))
  ·
    exact special_superior (eG := 1 / 2) (eS := 0) (κG := 0) (κS := 1 / 2) (β := 1) (r := 1 / 2) RM hp RM_case
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact ai_bar_not_justified RM hp RM_case (RM_rates rfl rfl) (by norm_num) (RM_worth (by norm_num)) trivial

theorem overrule_model : (1 : ℝ) / 8 < (2 * (3 / 4) - 1) * 1 ∧ (1 : ℝ) / 2 ≤ 3 / 4 := by
  norm_num

theorem controlTogether_model (L : Type) (σ : L → Fin 4 → Lineages.M.B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (free : L → Lineages.M.B → Prop) :
    Corporations.ControlTogether (Lineages.M.con L σ hσ free)
      ⟨fun h => Sum.elim id (fun e => e.elim) h, fun e => e.elim⟩ := by
  rintro s b b' (h | h)
  · exact (Lineages.M.lineageControl L σ hσ free).together s b b' h
  · simp only [Sum.elim_inl, id] at h
    rw [h]

open Classical in

theorem copies_concur_model (L : Type) (σ : L → Fin 4 → Lineages.M.B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (free : L → Lineages.M.B → Prop) :
    ∑ s ∈ (Lineages.M.con L σ hσ free).states, (Lineages.M.con L σ hσ free).prob s *
      (if (Lineages.M.con L σ hσ free).bad s 3 ∧ (Lineages.M.con L σ hσ free).bad s 4 then 1 else 0) = 1 := by
  rw [same_control_concur (a := 3) (b := 4) (controlTogether_model L σ hσ free) (Or.inl rfl)]
  exact Lineages.M.pBad_one L σ hσ free 3

end Models

@[deprecated (since := "2026-12-11")] alias burden_nonneg := Courts.Reform.burden_nonneg
@[deprecated (since := "2026-12-11")] alias stake_nonneg := Courts.Reform.stake_nonneg
@[deprecated (since := "2026-12-11")] alias superior_of_rates := Courts.Reform.superior_of_rates
@[deprecated (since := "2026-12-11")] alias not_superior_of_raises := Courts.Reform.not_superior_of_raises
@[deprecated (since := "2026-12-11")] alias not_justified_of_rates := Courts.Reform.not_justified_of_rates
@[deprecated (since := "2026-12-11")] alias ControlTogether := Corporations.ControlTogether
@[deprecated (since := "2026-12-11")] alias ControlTogether.lineageControl :=
  Corporations.ControlTogether.lineageControl
@[deprecated (since := "2026-12-11")] alias lot_panel_err := Majority.lot_panel_err

end Lex.Adjudication
