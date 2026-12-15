import Lex.ThreeActors
import Lex.Subsidiarity

open Finset Filter

namespace Lex.FederalCourts

open Contract (superior_irrefl OperatesAs superior_of_operatesAs)
open Subsidiarity (Reassign DevolutionC UnableC)

variable {W : World} {C : Contract W}

section Supremacy

variable {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

theorem overreach_superior (hH : DevolutionC C move can) {l : C.Law} (hl : l ∈ C.feasible) {t : C.Task}
    {j k : C.Level} (hjk : C.smaller j k) (hj : Contract.Capable C move can j t) (hk : can k t) :
    C.Superior (move l t j) (move l t k) := by
  obtain ⟨φ, hφ, hev⟩ := hH.gain l hl t j k hjk hj hk
  exact ⟨hj.2.2 l hl k hjk hk, φ, hφ, hev⟩

theorem overreach_not_justified (hR : Reassign C move can) (hH : DevolutionC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) {t : C.Task} {j k : C.Level} (hjk : C.smaller j k) (hj : Contract.Capable C move can j t)
    (hk : can k t) {l' : C.Law} (ho : OperatesAs C l' (move l t k)) : ¬ C.Justified l' := fun hJ =>
  hJ.2 _ (hR.feasible l hl t j hj.2.1) (superior_of_operatesAs (overreach_superior hH hl hjk hj hk) ho)

theorem nullification_not_justified (hR : Reassign C move can) (hU : UnableC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) {t : C.Task} {j : C.Level} (hcj : can j t) (hnot : ¬ Contract.Capable C move can j t)
    {l' : C.Law} (ho : OperatesAs C l' (move l t j)) : ¬ C.Justified l' := by
  intro hJ
  obtain ⟨l'', hl'', hs⟩ := hU.costly (move l t j) (hR.feasible l hl t j hcj) t (by rw [hR.assigned]; exact hnot)
  exact hJ.2 l'' hl'' (superior_of_operatesAs hs ho)

theorem lower_yields_within_task (hR : Reassign C move can) (hU : UnableC C move can) {l : C.Law}
    (hl : l ∈ C.feasible) (hsub : C.SubsidiaryCapable move can l) {t : C.Task} {j : C.Level}
    (hj : C.smaller j (C.assigned l t)) (hcj : can j t) {l' : C.Law} (ho : OperatesAs C l' (move l t j)) :
    ¬ C.Justified l' :=
  nullification_not_justified hR hU hl hcj ((hsub t).2 j hj) ho

theorem taskBound_justified {l l' : C.Law} (hJ : C.Justified l) (hf : l' ∈ C.feasible) (ho : OperatesAs C l' l) :
    C.Justified l' :=
  Contract.justified_congr hJ hf ho

theorem supremacy_within_task (hR : Reassign C move can) (hH : DevolutionC C move can) (hU : UnableC C move can)
    {l : C.Law} (hJ : C.Justified l) (t : C.Task) :
    (∀ k, C.smaller (C.assigned l t) k → can k t → ∀ l', OperatesAs C l' (move l t k) → ¬ C.Justified l') ∧
      (∀ j, C.smaller j (C.assigned l t) → can j t → ∀ l', OperatesAs C l' (move l t j) → ¬ C.Justified l') := by
  have hsub := Subsidiarity.Justified.subsidiaryCapable hJ hR hH hU
  exact ⟨fun k hk hck l' ho => overreach_not_justified hR hH hJ.1 hk (hsub t).1 hck ho,
    fun j hj hcj l' ho => lower_yields_within_task hR hU hJ.1 hsub hj hcj ho⟩

end Supremacy

def pay (Δ γ σ : ℝ) (x y : Bool) : ℝ := (if x then Δ else γ) - (if y then 0 else σ)

theorem low_dominant_iff {Δ γ σ : ℝ} : (∀ y, pay Δ γ σ true y < pay Δ γ σ false y) ↔ Δ < γ := by
  constructor
  · intro h
    have := h true
    simp only [pay] at this
    norm_num at this
    linarith
  · intro h y
    cases y <;> simp only [pay] <;> norm_num <;> linarith

theorem floor_beats_race_iff {Δ γ σ : ℝ} : pay Δ γ σ false false < pay Δ γ σ true true ↔ γ - σ < Δ := by
  simp only [pay]
  norm_num

theorem race_to_bottom {Δ γ σ : ℝ} (h1 : Δ < γ) (h2 : γ < Δ + σ) :
    (∀ y, pay Δ γ σ true y < pay Δ γ σ false y) ∧ pay Δ γ σ false false < pay Δ γ σ true true :=
  ⟨low_dominant_iff.2 h1, floor_beats_race_iff.2 (by linarith)⟩

theorem floor_needs_spillover {Δ γ σ : ℝ} (hσ : σ ≤ 0) (h : Δ < γ) :
    pay Δ γ σ true true < pay Δ γ σ false false := by
  simp only [pay]
  norm_num
  linarith

def driftDep (μ e₀ β : ℝ) : ℝ := (1 - μ) * (e₀ + β * (1 - e₀)) - μ * e₀

def driftInd (μ e₀ : ℝ) : ℝ := (1 - μ) * e₀ - μ * e₀

theorem drift_gap (μ e₀ β : ℝ) : driftDep μ e₀ β - driftInd μ e₀ = (1 - μ) * β * (1 - e₀) := by
  unfold driftDep driftInd
  ring

theorem drift_unbounded {μ e₀ β : ℝ} (hμ : μ < 1) (hβ : 0 < β) (he₀ : e₀ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (driftDep μ e₀ β - driftInd μ e₀)) atTop atTop := by
  rw [drift_gap]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const
    (mul_pos (mul_pos (by linarith) hβ) (by linarith))

theorem bilateral_gap (p : ℝ) : p - p ^ 2 = p * (1 - p) := by ring

theorem together_no_gain (p : ℝ) : p - p = 0 := sub_self p

def appealCost (N e a r cA L : ℝ) : ℝ := N * (a * cA + e * (1 - a * r) * L)

def referCost (N eH cR L : ℝ) : ℝ := cR + N * (eH * L)

theorem refer_wins_eventually {e a r cA L eH cR : ℝ} (h : eH * L < a * cA + e * (1 - a * r) * L) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → referCost N eH cR L < appealCost N e a r cA L := by
  set m := a * cA + e * (1 - a * r) * L - eH * L with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (cR / m)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNr : cR / m < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have h1 : cR < N * m := by rwa [div_lt_iff₀ hm0] at hNr
  unfold referCost appealCost
  rw [hm] at h1
  nlinarith

theorem refer_needs_better_answer {e a r cA L eH cR : ℝ} (h : a * cA + e * (1 - a * r) * L ≤ eH * L) (hc : 0 < cR)
    {N : ℝ} (hN : 0 ≤ N) : appealCost N e a r cA L < referCost N eH cR L := by
  unfold referCost appealCost
  nlinarith [mul_le_mul_of_nonneg_left h hN]

theorem reference_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e a r eH : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e * (1 - a * r) * case b ∧
      Courts.mass C R.wrong' b = eH * case b)
    (hE : eH ≤ e * (1 - a * r)) (hlt : R.burden < (e * (1 - a * r) - eH) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h hE hlt

theorem audited_judge_complies {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {dev comply : C.Action} {g ρ P : ℝ}
    (hpay : C.payoffIf l s b dev = C.payoffIf l s b comply + g - ρ * P) (hlt : g < ρ * P) :
    C.act l s b ≠ dev :=
  Contract.act_ne_of_lt hb hs (a' := comply) (by rw [hpay]; linarith)

theorem audit_rate_below_one {g P : ℝ} (hg : 0 ≤ g) (hgP : g < P) : ∃ ρ, ρ < 1 ∧ g < ρ * P := by
  have hP : 0 < P := lt_of_le_of_lt hg hgP
  refine ⟨(g / P + 1) / 2, ?_, ?_⟩
  · have : g / P < 1 := (div_lt_one hP).2 hgP
    linarith
  · have h1 : (g / P + 1) / 2 * P = (g + P) / 2 := by field_simp
    rw [h1]
    linarith

theorem audit_fails {g ρ P x : ℝ} (hlt : ρ * P < g) : x < x + g - ρ * P := by linarith

theorem audit_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < p * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have h0 : 0 ≤ p * (1 - e₀) := mul_nonneg hp0 (by linarith)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

def collateralRate (p β q r : ℝ) : ℝ := p * β * (1 - (1 - q) * r)

theorem collateral_gap (p β q r : ℝ) : p * β - collateralRate p β q r = p * β * (1 - q) * r := by
  unfold collateralRate
  ring

theorem same_level_no_gain (p β r : ℝ) : collateralRate p β 1 r = p * β := by
  unfold collateralRate
  ring

theorem collateral_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β q r : ℝ} (hp0 : 0 ≤ p) (hβ : 0 ≤ β) (hq : q ≤ 1) (hr : 0 ≤ r)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * β * case b ∧
      Courts.mass C R.wrong' b = collateralRate p β q r * case b)
    (hlt : R.burden < p * β * (1 - q) * r * R.stake case) : C.Superior l' l := by
  have hg := collateral_gap p β q r
  have h0 : 0 ≤ p * β * (1 - q) * r := mul_nonneg (mul_nonneg (mul_nonneg hp0 hβ) (by linarith)) hr
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [hg]))

theorem standardless_lowers_iff {e x : ℝ} (hx : 0 < x) :
    Courts.errAfter e x x 1 < Courts.errAfter e x x 0 ↔ 1 / 2 < e := by
  rw [Courts.appeal_lowers_iff]
  constructor
  · intro h
    have := lt_of_mul_lt_mul_right h hx.le
    linarith
  · intro h
    nlinarith

theorem standardless_raises {e x : ℝ} (hx : 0 < x) (he : e < 1 / 2) :
    Courts.errAfter e x x 0 < Courts.errAfter e x x 1 := by
  simp only [Courts.errAfter]
  nlinarith

theorem standardless_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e x : ℝ}
    (hx : 0 < x) (he : e < 1 / 2)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e x x 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e x x 1 * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (standardless_raises hx he) hs

theorem exemption_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r e' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e r e' 0 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e r e' 1 * case b)
    (hD : 0 ≤ e * r - (1 - e) * e') (hlt : R.burden < (e * r - (1 - e) * e') * R.stake case)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  have e1 : Courts.errAfter e r e' 0 - Courts.errAfter e r e' 1 = e * r - (1 - e) * e' := by
    simp only [Courts.errAfter]; ring
  exact Courts.Reform.not_justified_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [e1])) hf

theorem advisory_better_iff {eA eC H v h D : ℝ} : eA * H < eC * H + v * h * D ↔ (eA - eC) * H < v * h * D := by
  constructor <;> intro k <;> linarith

theorem advisory_worse_without_delay {eA eC H : ℝ} (he : eC < eA) (hH : 0 < H) : eC * H + 0 < eA * H := by
  nlinarith

theorem abstract_review_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eA eC w : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (eC + w) * case b ∧ Courts.mass C R.wrong' b = eA * case b)
    (hE : eA ≤ eC + w) (hlt : R.burden < (eC + w - eA) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h hE hlt

theorem moot_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hs : R.stake case = 0) (hb : 0 < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [hs, mul_zero]; exact hb)

theorem repetition_worth_iff {c k E E' s : ℝ} : 0 < k * (E - E') * s - c ↔ c < k * (E - E') * s := by
  constructor <;> intro h <;> linarith

namespace Models

open Subsidiarity.Models (mk mv mk_welfare het het_premises het_premisesC het_result tie tie_needs_devolution scale
  scale_result lt_two fin2_cases)

theorem overreach_model :
    Reassign het mv (fun _ _ => True) ∧ DevolutionC het mv (fun _ _ => True) ∧ ¬ het.Justified 1 := by
  obtain ⟨hR, hH, -, -⟩ := het_premisesC (fun _ _ => True) fun _ _ => trivial
  obtain ⟨-, hA, -, -⟩ := het_premises (fun _ _ => True) fun _ _ => trivial
  refine ⟨hR, hH, overreach_not_justified (l := 0) (t := ()) (j := 0) (k := 1) hR hH (Set.mem_univ _)
    (by decide) ((hA.able_iff 0 ()).1 trivial) trivial (l' := 1) fun _ _ => rfl⟩

theorem overreach_needs_devolution : tie.Justified 1 :=
  (tie_needs_devolution (fun _ _ => True) fun _ _ => trivial).2.2.2.2.1

theorem nullification_model :
    Reassign scale mv (fun _ _ => True) ∧ UnableC scale mv (fun _ _ => True) ∧ scale.Justified 1 ∧
      ¬ scale.Justified 0 := by
  obtain ⟨hR, hA, -, hU, hJ, -, -⟩ := scale_result (fun _ _ => True) fun _ _ => trivial
  have hU' := Subsidiarity.Unable.toC hA hU
  refine ⟨hR, hU', hJ, nullification_not_justified (l := 1) (t := ()) (j := 0) hR hU' (Set.mem_univ _) trivial
    (fun hc => ?_) (l' := 0) fun _ _ => rfl⟩
  have := (hA.able_iff 0 ()).2 hc
  exact absurd this (by decide)

noncomputable def splitF (l s : Fin 2) : ℝ := if l = 1 then (if s = 0 then 3 else 0) else 1

theorem splitF_nonneg (l s : Fin 2) : 0 ≤ splitF l s := by
  unfold splitF; split_ifs <;> norm_num

noncomputable abbrev split := mk (fun l s _ => splitF l s) (fun l s _ => splitF_nonneg l s) (fun _ => Set.univ)
  subset_rfl (fun j => j = 1)

theorem split_value (T : ℕ) (φ : ℝ → ℝ) (l : Fin 2) :
    split.value T φ l = ((World.upto (W := Subsidiarity.Models.world) T).card : ℝ) *
      (φ (splitF l 0) + φ (splitF l 1)) := by
  unfold Contract.value
  rw [Fin.sum_univ_two]
  simp only [Finset.sum_const, nsmul_eq_mul, zero_add, sub_zero, one_mul]
  ring

theorem split_card_pos (T : ℕ) : (0 : ℝ) < (World.upto (W := Subsidiarity.Models.world) T).card := by
  have : (0 : Fin 2) ∈ World.upto (W := Subsidiarity.Models.world) T := Subsidiarity.Models.world.mem_upto.2 (by simp)
  exact_mod_cast Finset.card_pos.2 ⟨0, this⟩

theorem split_not_prefers01 : ¬ split.Prefers 0 1 := by
  intro h
  obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
  rw [split_value, split_value] at hT
  have := split_card_pos T
  simp only [splitF, id] at hT
  norm_num at hT
  nlinarith

theorem split_not_prefers10 : ¬ split.Prefers 1 0 := by
  intro h
  obtain ⟨T, hT⟩ := (h.apply (fun x => min x 1) (chooser_min 1)).exists
  rw [split_value, split_value] at hT
  have := split_card_pos T
  simp only [splitF] at hT
  norm_num at hT
  nlinarith

theorem split_needs_unable :
    Reassign split mv (fun _ _ => True) ∧ ¬ Contract.Capable split mv (fun _ _ => True) 0 () ∧
      ¬ UnableC split mv (fun _ _ => True) ∧ OperatesAs split 0 (mv 1 () 0) ∧ split.Justified 0 := by
  have hnc : ¬ Contract.Capable split mv (fun _ _ => True) 0 () := fun h =>
    split_not_prefers01 (h.2.2 0 (Set.mem_univ _) 1 (by decide) trivial)
  have hJ : split.Justified 0 := ⟨Set.mem_univ _, fun l' _ hs => by
    rcases fin2_cases l' with rfl | rfl
    · exact superior_irrefl _ hs
    · exact split_not_prefers10 hs.1⟩
  refine ⟨Subsidiarity.Models.reassign _, hnc, fun hU => ?_, fun _ _ => rfl, hJ⟩
  obtain ⟨l'', -, hs⟩ := hU.costly 0 (Set.mem_univ _) () hnc
  exact hJ.2 l'' (Set.mem_univ _) hs

open ThreeActors.Courts3 (CD RD RD_progressive RD_rates RD_burden RD_stake)

theorem consistent :
    (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      ¬ (CD (1 / 8) (by norm_num) Set.univ).Justified 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine reference_superior (e := 1) (a := 1) (r := 1 / 2) (eH := 1 / 4) _ hp hc (fun b hb' => ?_)
      (by norm_num) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine audit_superior (e₀ := 1 / 4) (p := 1 / 3) _ hp hc (by norm_num) (by norm_num) (fun b hb' => ?_)
      (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine collateral_superior (p := 1 / 2) (β := 1) (q := 1 / 2) (r := 1) _ hp hc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun b hb' => ?_) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num [collateralRate]
  · refine abstract_review_superior (eA := 1 / 4) (eC := 1 / 4) (w := 1 / 4) _ hp hc (fun b hb' => ?_)
      (by norm_num) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine exemption_not_justified (e := 1 / 2) (r := 1 / 2) (e' := 0) _ hp hc (fun b hb' => ?_) (by norm_num)
      (by rw [hb, hs]; norm_num) (Set.mem_univ _)
    rw [(hr b hb').1, (hr b hb').2]; norm_num [Courts.errAfter]

theorem clean_consistent :
    ((∀ y, pay 1 2 2 true y < pay 1 2 2 false y) ∧ pay 1 2 2 false false < pay 1 2 2 true true) ∧
      pay 1 2 0 true true < pay 1 2 0 false false ∧
      Courts.errAfter (1 / 4) (1 / 2) (1 / 2) 0 < Courts.errAfter (1 / 4) (1 / 2) (1 / 2) 1 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → referCost N (1 / 4) 1 1 < appealCost N 1 1 (1 / 2) 0 1 :=
  ⟨race_to_bottom (by norm_num) (by norm_num), floor_needs_spillover le_rfl (by norm_num),
    standardless_raises (by norm_num) (by norm_num), refer_wins_eventually (by norm_num)⟩

end Models

@[deprecated (since := "2026-12-11")] alias burden_nonneg := Courts.Reform.burden_nonneg
@[deprecated (since := "2026-12-11")] alias superior_of_rates := Courts.Reform.superior_of_rates
@[deprecated (since := "2026-12-11")] alias not_superior_of_raises := Courts.Reform.not_superior_of_raises
@[deprecated (since := "2026-12-11")] alias not_justified_of_rates := Courts.Reform.not_justified_of_rates
@[deprecated (since := "2026-12-11")] alias OperatesAs := Contract.OperatesAs
@[deprecated (since := "2026-12-11")] alias superior_of_operatesAs := Contract.superior_of_operatesAs

end Lex.FederalCourts
