import Lex.Adjudication
import Lex.Transitions

open Finset

namespace Lex.Interpretation

variable {W : World} {C : Contract W}

theorem canon_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' g : ℝ} (hg : E - E' = g) (hg0 : 0 ≤ g)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hlt : R.burden < g * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h hg0 hg.ge hlt

theorem canon_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E < E') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h hE hs

theorem superior_gap_zero (e₀ β : ℝ) : (0 : ℝ) * (1 - 0) * β * (1 - e₀) = 0 ∧
    (1 : ℝ) * (1 - 1) * β * (1 - e₀) = 0 := by
  constructor <;> ring

theorem lexSuperior_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b)
    (hlt : R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  Adjudication.concurrence_superior R hp hc hp0 hp1 hβ he₀ h hlt

theorem amend_ge_override {Vh Vs A κ : ℝ} (hA : A ≤ κ) : Vs - κ ≤ max Vh (Vs - A) :=
  le_max_of_le_right (by linarith)

theorem posterior_gap (e₀ d τ τ' : ℝ) : (e₀ + d * τ) - (e₀ + d * τ') = d * (τ - τ') := by
  ring

theorem lexPosterior_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ d τ τ' : ℝ} (hd : 0 ≤ d) (hτ : τ' ≤ τ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + d * τ) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + d * τ') * case b)
    (hlt : R.burden < d * (τ - τ') * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc (posterior_gap e₀ d τ τ') (mul_nonneg hd (by linarith)) h hlt

theorem prior_kept_if_worse {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E < E') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  canon_not_superior R h hE hs

theorem finer_rule_ge {ι α : Type*} (S : Finset ι) (v : ι → α → ℝ) (f : ι → ℝ) (hf : ∀ i x, v i x ≤ f i) (x : α) :
    ∑ i ∈ S, v i x ≤ ∑ i ∈ S, f i :=
  Finset.sum_le_sum fun i _ => hf i x

theorem finer_rule_gt {ι α : Type*} (S : Finset ι) (v : ι → α → ℝ) (f : ι → ℝ) (hf : ∀ i x, v i x ≤ f i) (x : α)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hlt : v i₀ x < f i₀) : ∑ i ∈ S, v i x < ∑ i ∈ S, f i :=
  Finset.sum_lt_sum (fun i _ => hf i x) ⟨i₀, hi₀, hlt⟩

theorem specialis_iff (eG eS d τ : ℝ) : eS + d * τ < eG ↔ d * τ < eG - eS := by
  constructor <;> intro h <;> linarith

theorem generalis_if_drifted {eG eS d τ : ℝ} (h : eG - eS < d * τ) : eG < eS + d * τ := by
  linarith

theorem specialis_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eG eS d τ : ℝ} (hle : d * τ ≤ eG - eS)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = eG * case b ∧
      Courts.mass C R.wrong' b = (eS + d * τ) * case b)
    (hlt : R.burden < (eG - (eS + d * τ)) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

theorem silence_posterior_lt_half {ρ m : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) :
    ρ * m / (ρ * m + (1 - ρ)) < 1 / 2 ↔ ρ * m < 1 - ρ := by
  have hpos : 0 < ρ * m + (1 - ρ) := by
    have := mul_nonneg hρ0 hm
    linarith
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

theorem express_gap (u m : ℝ) : u - m * u = u * (1 - m) := by
  ring

theorem express_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {u m : ℝ} (hu : 0 ≤ u) (hm : m ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = u * case b ∧ Courts.mass C R.wrong' b = (m * u) * case b)
    (hlt : R.burden < u * (1 - m) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc (express_gap u m) (mul_nonneg hu (by linarith)) h hlt

theorem lenity {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S) {l : C.Law}
    (h : C.Justified l) {s : C.State} {b : W.Being} {narrow broad : ℝ}
    (hpre : S.prescribed l s b = min narrow broad) : S.sanction l s b ≤ narrow := by
  have := DueProcess.nulla_poena hA hC h s b
  rw [hpre] at this
  exact this.trans (min_le_left _ _)

theorem broad_reading_not_justified {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} {s : C.State} {b : W.Being} {narrow broad : ℝ}
    (hpre : S.prescribed l s b = min narrow broad) (hlt : narrow < S.sanction l s b) : ¬ C.Justified l :=
  fun h => absurd (lenity hA hC h hpre) (not_le.2 hlt)

theorem lenity_needs_ambiguity {narrow broad : ℝ} (h : narrow < broad) :
    broad ≤ max narrow broad ∧ ¬ broad ≤ min narrow broad := by
  refine ⟨le_max_right _ _, fun h' => ?_⟩
  have := min_le_left narrow broad
  linarith

theorem lenity_threshold {π Lc La : ℝ} (hc : 0 < Lc) (ha : 0 < La) :
    (1 - π) * Lc < π * La ↔ Lc / (Lc + La) < π :=
  Chooser.two_error_lt_iff (by linarith)

theorem lenity_half {Lc La : ℝ} (ha : 0 < La) (hle : La ≤ Lc) : 1 / 2 ≤ Lc / (Lc + La) :=
  (Chooser.half_le_ratio_iff (by linarith)).2 hle

theorem contra_proferentem_clarifies {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {ambig clear : C.Action} {b₀ loss c : ℝ} (hw : C.payoffIf l s j ambig = b₀ - loss)
    (hcl : C.payoffIf l s j clear = b₀ - c) (hlt : c < loss) : C.act l s j ≠ ambig :=
  Contract.act_ne_of_lt (a := ambig) (a' := clear) hj hs (by rw [hw, hcl]; linarith)

theorem pro_drafter_obscures {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {ambig clear : C.Action} {b₀ g c : ℝ} (hw : C.payoffIf l s j ambig = b₀ + g)
    (hcl : C.payoffIf l s j clear = b₀ - c) (hg : 0 ≤ g) (hc : 0 < c) : C.act l s j ≠ clear :=
  Contract.act_ne_of_lt (a := clear) (a' := ambig) hj hs (by rw [hw, hcl]; linarith)

theorem purpose_gap (e r r' : ℝ) : e * (1 - r) - e * (1 - r') = e * (r' - r) := by
  ring

theorem purpose_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' : ℝ} (he : 0 ≤ e) (hr : r ≤ r')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e * (1 - r)) * case b ∧
      Courts.mass C R.wrong' b = (e * (1 - r')) * case b)
    (hlt : R.burden < e * (r' - r) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc (purpose_gap e r r') (mul_nonneg he (by linarith)) h hlt

theorem lex_order_optimal {X : Type*} {a b : X → ℝ} {x : X} (hax : ∀ y, a x ≤ a y)
    (hbx : ∀ y, a y = a x → b x ≤ b y) (hdom : ∀ y z, a y < a z → a y + b y ≤ a z + b z) (y : X) :
    a x + b x ≤ a y + b y := by
  rcases (hax y).lt_or_eq with h | h
  · exact hdom x y h
  · have := hbx y h.symm
    linarith

theorem dominance_of_bounds {X : Type*} {a b : X → ℝ} {δ : ℝ} (ha : ∀ y z, a y < a z → a y + δ ≤ a z)
    (hb : ∀ y z, b y - b z ≤ δ) : ∀ y z, a y < a z → a y + b y ≤ a z + b z := by
  intro y z h
  have h1 := ha y z h
  have h2 := hb y z
  linarith

theorem lex_order_needs_dominance : ∃ a b : Bool → ℝ, (∀ y, a true ≤ a y) ∧ (∀ y, a y = a true → b true ≤ b y) ∧
    a false + b false < a true + b true := by
  refine ⟨fun y => if y then 0 else 1, fun y => if y then 10 else 0, ?_, ?_, ?_⟩
  · intro y; cases y <;> norm_num
  · intro y hy; cases y <;> simp_all
  · norm_num

theorem conforming_tiebreak {π lx ly : ℝ} (hπ : 0 < π) (h : ly < lx) : π * ly < π * lx :=
  mul_lt_mul_of_pos_left h hπ

theorem conforming_needs_presumption {π lx ly : ℝ} (hπ : 0 < π) (h : lx < ly) : π * lx < π * ly :=
  mul_lt_mul_of_pos_left h hπ

theorem clear_text_bars {πx πy lx ly : ℝ} (hπy : πy = 0) (hπx : 0 ≤ πx) (hlx : 0 ≤ lx) :
    πy * ly ≤ πx * lx := by
  rw [hπy, zero_mul]
  exact mul_nonneg hπx hlx

theorem conforming_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {px py : ℝ} (hpy : py ≤ px)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = px * case b ∧ Courts.mass C R.wrong' b = py * case b)
    (hlt : R.burden < (px - py) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

theorem delegation_best {ι : Type*} (S : Finset ι) (k e : ι → ℝ) (L : ℝ) :
    ∑ i ∈ S, min (k i) (e i * L) ≤ ∑ i ∈ S, k i ∧ ∑ i ∈ S, min (k i) (e i * L) ≤ ∑ i ∈ S, e i * L :=
  ⟨Finset.sum_le_sum fun _ _ => min_le_left _ _, Finset.sum_le_sum fun _ _ => min_le_right _ _⟩

def estimateErr (q : ℝ) : ℝ := 1 - q

def penaltyErr (σ q : ℝ) : ℝ := (1 - σ) * q

theorem penalty_better_iff {σ q : ℝ} : penaltyErr σ q < estimateErr q ↔ 2 * q - 1 < σ * q := by
  unfold penaltyErr estimateErr
  constructor <;> intro h <;> linarith

theorem penalty_worse_if_unresponsive {q : ℝ} (hq : 1 / 2 < q) : estimateErr q < penaltyErr 0 q := by
  unfold penaltyErr estimateErr
  linarith

theorem penalty_better_if_responsive {q : ℝ} (hq : q < 1) : penaltyErr 1 q < estimateErr q := by
  unfold penaltyErr estimateErr
  linarith

theorem penalty_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {σ q : ℝ} (hle : penaltyErr σ q ≤ estimateErr q)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = estimateErr q * case b ∧
      Courts.mass C R.wrong' b = penaltyErr σ q * case b)
    (hlt : R.burden < (estimateErr q - penaltyErr σ q) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

def histErr (g qg qp : ℝ) : ℝ := g * (1 - qg) + (1 - g) * (1 - qp)

theorem history_useful_iff {q g qg qp : ℝ} : histErr g qg qp < 1 - q ↔ (1 - g) * (q - qp) < g * (qg - q) := by
  unfold histErr
  constructor <;> intro h <;> linarith

theorem history_useful_mono {q g g' qg qp : ℝ} (hg : g ≤ g') (hqg : q ≤ qg) (hqp : qp ≤ q)
    (h : (1 - g) * (q - qp) < g * (qg - q)) : (1 - g') * (q - qp) < g' * (qg - q) := by
  have h1 : (1 - g') * (q - qp) ≤ (1 - g) * (q - qp) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : g * (qg - q) ≤ g' * (qg - q) := mul_le_mul_of_nonneg_right hg (by linarith)
  linarith

theorem planted_harms {q qg qp : ℝ} (h : qp < q) : 1 - q < histErr 0 qg qp := by
  unfold histErr
  linarith

theorem planting_deterred {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {plant abstain : C.Action} {b₀ ω gain c : ℝ} (hpl : C.payoffIf l s j plant = b₀ + ω * gain - c)
    (hn : C.payoffIf l s j abstain = b₀) (hlt : ω * gain < c) : C.act l s j ≠ plant :=
  Contract.act_ne_of_lt (a := plant) (a' := abstain) hj hs (by rw [hpl, hn]; linarith)

theorem history_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {q g qg qp : ℝ} (hle : histErr g qg qp ≤ 1 - q)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - q) * case b ∧
      Courts.mass C R.wrong' b = histErr g qg qp * case b)
    (hlt : R.burden < ((1 - q) - histErr g qg qp) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

section Models

open Adjudication

theorem consistent :
    BadMinority CM ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 := by
  have hp := RM_progressive
  refine ⟨model_badMinority, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact lexSuperior_superior (e₀ := 0) (β := 1) (p := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact lexPosterior_superior (e₀ := 0) (d := 1 / 4) (τ := 2) (τ' := 1) RM hp RM_case (by norm_num)
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact specialis_superior (eG := 1 / 2) (eS := 0) (d := 1 / 4) (τ := 1) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact express_superior (u := 1 / 2) (m := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact purpose_superior (e := 1) (r := 1 / 2) (r' := 3 / 4) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact conforming_superior (px := 1 / 2) (py := 1 / 4) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  ·
    exact penalty_superior (σ := 1 / 2) (q := 1 / 2) RM hp RM_case (by norm_num [penaltyErr, estimateErr])
      (RM_rates (by norm_num [estimateErr]) (by norm_num [penaltyErr]))
      (RM_worth (by norm_num [penaltyErr, estimateErr]))
  ·
    exact history_superior (q := 1 / 2) (g := 1 / 2) (qg := 1) (qp := 1 / 2) RM hp RM_case
      (by norm_num [histErr]) (RM_rates (by norm_num) (by norm_num [histErr]))
      (RM_worth (by norm_num [histErr]))

theorem lenity_premises_consistent : ∃ (C : Contract (Worlds.humans 2)) (S : DueProcess.Sanctions C),
    DueProcess.Announced S ∧ DueProcess.CostOnly S ∧ ∃ l, S.Retroactive l ∧ ¬ C.Justified l := by
  obtain ⟨C, S, hA, hC, -, l, hr, hn⟩ := DueProcess.retro_consistent
  exact ⟨C, S, hA, hC, l, hr, hn⟩

theorem lenity_bites : ∃ (C : Contract (Worlds.humans 2)) (S : DueProcess.Sanctions C) (l : C.Law) (s : C.State)
    (b : (Worlds.humans 2).Being), DueProcess.Announced S ∧ DueProcess.CostOnly S ∧
      S.prescribed l s b = min (S.prescribed l s b) (S.prescribed l s b) ∧
      S.prescribed l s b < S.sanction l s b ∧ ¬ C.Justified l := by
  obtain ⟨C, S, hA, hC, l, ⟨s, b, hlt⟩, -⟩ := lenity_premises_consistent
  exact ⟨C, S, l, s, b, hA, hC, (min_self _).symm, hlt,
    broad_reading_not_justified hA hC (min_self _).symm hlt⟩

end Models

@[deprecated (since := "2026-12-11")] alias superior_gap := Adjudication.concurrence_gap
@[deprecated (since := "2026-12-11")] alias fidelity_gap := Adjudication.concurrence_gap
@[deprecated (since := "2026-12-11")] alias unpublished_not_applied := Transitions.unpublished_sanction_not_justified

end Lex.Interpretation
