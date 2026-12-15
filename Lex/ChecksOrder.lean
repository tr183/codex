import Lex.Checks
import Lex.Concentration
import Lex.Courts
import Lex.Joint

open Finset

namespace Lex.ChecksOrder

open Contract (superior_irrefl)

variable {W : World} {C : Contract W}

namespace EventRemedy

variable {l l' : C.Law}

noncomputable def ofRemedy {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l') : EventRemedy C l l' :=
  R.toEvent

theorem ofRemedy_prevented {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l') (s : C.State)
    (b : W.Being) : (ofRemedy R).prevented s b = R.prevented s b :=
  R.toEvent_prevented s b

theorem ofRemedy_worth {holder : C.Office → W.Being} {R : Checks.Remedy C holder l l'} (h : R.Worth) :
    (ofRemedy R).Worth :=
  R.toEvent_worth.2 h

theorem ofRemedy_progressive {holder : C.Office → W.Being} {R : Checks.Remedy C holder l l'}
    (h : R.Progressive) : (ofRemedy R).Progressive :=
  R.toEvent_progressive h

end EventRemedy

def EventRemedy.ByBodies {l l' : C.Law} (R : EventRemedy C l l') (B : Bodies C) (acting checking : C.Office) :
    Prop :=
  ∀ s, R.stops s ↔ B.Errs acting s ∧ ¬ B.Errs checking s

structure CheckPremiseBodies (C : Contract W) (B : Bodies C) (K : Control C) : Prop where
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', B.Separate K o' o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ o', ∃ R : EventRemedy C l l',
      R.ByBodies B o o' ∧ C.checks l' o' o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a →
    (¬ ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ o o', ∃ R : EventRemedy C l l',
      R.ByBodies B o o' ∧ o ∈ C.needs l' a ∧ o' ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

theorem justified_checkedBodies {B : Bodies C} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : CheckPremiseBodies C B K) : B.CheckedBodies K l := by
  refine ⟨fun o => ?_, fun a ha => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', -, R, -, -, hw, hp⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', -, -, R, -, -, -, hw, hp⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.superior hp hw)

theorem byBodies_ofHolders (H : Holders C) {l l' : C.Law} (R : Checks.Remedy C H.holder l l') :
    (EventRemedy.ofRemedy R).ByBodies (Bodies.ofHolders H) R.acting R.checking := fun s => by
  rw [Bodies.ofHolders_errs_iff, Bodies.ofHolders_errs_iff]
  exact Iff.rfl

theorem checkPremiseBodies_ofHolders (H : Holders C) {K : Control C} (P : Checks.CheckPremiseC C H.holder K) :
    CheckPremiseBodies C (Bodies.ofHolders H) K where
  office l hl o hn := by
    have hsep : ∀ o', (Bodies.ofHolders H).Separate K o' o ↔ ¬ K.Same (H.holder o') (H.holder o) :=
      fun o' => by simp [Bodies.Separate, Bodies.ofHolders]
    obtain ⟨l', hl', R, hR, hc, hw, hp⟩ := P.office l hl o fun ⟨o', h1, h2⟩ => hn ⟨o', (hsep o').2 h1, h2⟩
    refine ⟨l', hl', R.checking, EventRemedy.ofRemedy R, ?_, hc, EventRemedy.ofRemedy_worth hw,
      EventRemedy.ofRemedy_progressive hp⟩
    rw [← hR]
    exact byBodies_ofHolders H R
  act l hl a ha hn := by
    have hsep : ∀ o o', (Bodies.ofHolders H).Separate K o o' ↔ ¬ K.Same (H.holder o) (H.holder o') :=
      fun o o' => by simp [Bodies.Separate, Bodies.ofHolders]
    obtain ⟨l', hl', R, h1, h2, hw, hp⟩ :=
      P.act l hl a ha fun ⟨o, o', h0, h1, h2⟩ => hn ⟨o, o', (hsep o o').2 h0, h1, h2⟩
    exact ⟨l', hl', R.acting, R.checking, EventRemedy.ofRemedy R, byBodies_ofHolders H R, h1, h2,
      EventRemedy.ofRemedy_worth hw, EventRemedy.ofRemedy_progressive hp⟩

namespace EventRemedy

variable {l lS lP : C.Law}

noncomputable def upgrade (RS : EventRemedy C l lS) (RP : EventRemedy C l lP) (haff : RS.affected = RP.affected)
    (hharm : ∀ b, RS.harm b = RP.harm b) (hnest : ∀ s, RS.stops s → RP.stops s)
    (hcost : ∀ s b, RS.cost s b ≤ RP.cost s b) : EventRemedy C lS lP where
  stops s := RP.stops s ∧ ¬ RS.stops s
  affected := RP.affected
  harm := RP.harm
  cost s b := RP.cost s b - RS.cost s b
  harm_nonneg := RP.harm_nonneg
  cost_nonneg s b := sub_nonneg.2 (hcost s b)
  harm_out := RP.harm_out
  cost_out s b hb := by rw [RP.cost_out s b hb, RS.cost_out s b (haff ▸ hb), sub_self]
  welfare_eq s b := by
    classical
    rw [RP.welfare_eq s b, RS.welfare_eq s b, hharm b]
    by_cases hS : RS.stops s
    · rw [ite_eq_left hS, ite_eq_left (hnest s hS), ite_eq_right (fun h => h.2 hS)]
      ring
    · rw [ite_eq_right hS]
      by_cases hP : RP.stops s
      · rw [ite_eq_left hP, ite_eq_left ⟨hP, hS⟩]; ring
      · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1)]; ring

theorem upgrade_superior (RS : EventRemedy C l lS) (RP : EventRemedy C l lP) (haff : RS.affected = RP.affected)
    (hharm : ∀ b, RS.harm b = RP.harm b) (hnest : ∀ s, RS.stops s → RP.stops s)
    (hcost : ∀ s b, RS.cost s b ≤ RP.cost s b) (hp : (upgrade RS RP haff hharm hnest hcost).Progressive)
    (hw : (upgrade RS RP haff hharm hnest hcost).Worth) : C.Superior lP lS :=
  (upgrade RS RP haff hharm hnest hcost).superior hp hw

theorem upgrade_value_id_sub (RS : EventRemedy C l lS) (RP : EventRemedy C l lP)
    (haff : RS.affected = RP.affected) (hharm : ∀ b, RS.harm b = RP.harm b) {T : ℕ}
    (hT : RP.affected ⊆ W.upto T) :
    C.value T id lP - C.value T id lS =
      (Checks.mass C RP.stops - Checks.mass C RS.stops) * RP.harmMass - (RP.burden - RS.burden) := by
  have h1 := RP.value_id_sub hT
  have h2 := RS.value_id_sub (haff ▸ hT)
  have hm : RS.harmMass = RP.harmMass := by
    unfold harmMass; rw [haff]; exact Finset.sum_congr rfl fun b _ => by rw [hharm b]
  rw [RP.gain_eq] at h1
  rw [RS.gain_eq, hm] at h2
  linarith

theorem upgrade_util_better (RS : EventRemedy C l lS) (RP : EventRemedy C l lP)
    (haff : RS.affected = RP.affected) (hharm : ∀ b, RS.harm b = RP.harm b)
    (hlt : RP.burden - RS.burden < (Checks.mass C RP.stops - Checks.mass C RS.stops) * RP.harmMass) :
    ∀ᶠ T in Filter.atTop, C.value T id lS < C.value T id lP := by
  filter_upwards [RP.eventually_affected] with T hT
  have := upgrade_value_id_sub RS RP haff hharm hT
  linarith

end EventRemedy

theorem lot_panel_stops_more (hG : BadMinority C) {j : W.Being} (hj : W.actor j) :
    let p := C.pBad j / ∑ s ∈ C.states, C.prob s
    p * (1 - p) < p * (1 - Majority.panelErr p) := by
  intro p
  have hpos : 0 < p := by
    have h1 : 0 < C.pBad j := Contract.pBad_pos hj
    obtain ⟨s₀, -⟩ := Contract.exists_bad (C := C) hj
    have hm : 0 < ∑ s ∈ C.states, C.prob s :=
      Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
    exact div_pos h1 hm
  have hlt : Majority.panelErr p < p := Majority.lot_panel_of_badMinority hG hj
  have := mul_lt_mul_of_pos_left hlt hpos
  linarith

section CapsAndChecks

open Concentration

theorem harmCut_check_prefers_iff (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) :
    C.Prefers lK lX ↔ κ ≤ Gx - Gc := by
  rw [E.prefers_iff hK hX]
  constructor
  · intro h
    have := h id chooser_id
    simp only [lv, id] at this
    linarith
  · intro h φ hφ
    exact lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith)

theorem harmCut_check_superior (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) (hlt : κ < Gx - Gc) :
    C.Superior lK lX := by
  rw [E.superior_iff hK hX]
  refine ⟨fun φ hφ => lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith), id, chooser_id, ?_⟩
  simp only [lv, id]
  linarith

theorem harmCut_cap_superior (E : Exposure C) {lK lX : C.Law} {Gx Gc D κ : ℝ}
    (hK : E.Gives lK (Gx - κ) (Gx - κ - D)) (hX : E.Gives lX Gc (Gc - D)) (hlt : Gx - Gc < κ) :
    C.Superior lX lK := by
  rw [E.superior_iff hX hK]
  refine ⟨fun φ hφ => lv_mono hφ.1 E.p_mem.1 E.p_mem.2 (by linarith) (by linarith), id, chooser_id, ?_⟩
  simp only [lv, id]
  linarith

theorem stop_check_prefers (E E' : Exposure C) {lK lX : C.Law} {Gx Gc Dx Dc κ : ℝ}
    (hK : E'.Gives lK (Gx - κ) (Gx - κ - Dx)) (hX : E.Gives lX Gc (Gc - Dc)) (hp : E'.p ≤ E.p)
    (hD : 0 ≤ Dx) (hg : Gc ≤ Gx - κ) (hw : Gc - Dc ≤ Gx - κ - Dx) : C.Prefers lK lX :=
  prefers_of_lv E' E hK hX fun φ hφ =>
    lv_dominance hφ.1 E'.p_mem.1 hp E.p_mem.2 (by linarith) hg hw

theorem stop_check_not_prefers (E E' : Exposure C) {lK lX : C.Law} {Gx Gc Dx Dc κ : ℝ}
    (hK : E'.Gives lK (Gx - κ) (Gx - κ - Dx)) (hX : E.Gives lX Gc (Gc - Dc)) (hDc : 0 ≤ Dc)
    (hp' : 0 < E'.p) (hw : Gx - κ - Dx < Gc - Dc) : ¬ C.Prefers lK lX := by
  intro h
  set t := Gc - Dc
  have hlt : lv (fun x => min x t) E'.p (Gx - κ) (Gx - κ - Dx) < lv (fun x => min x t) E.p Gc t := by
    unfold lv
    beta_reduce
    have h1 : min Gc t = t := min_eq_right (by simp only [t]; linarith)
    have h2 : min t t = t := min_self t
    have h3 : min (Gx - κ - Dx) t = Gx - κ - Dx := min_eq_left hw.le
    have h4 : min (Gx - κ) t ≤ t := min_le_right _ _
    rw [h1, h2, h3]
    have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 E'.p_mem.2)
    have := mul_lt_mul_of_pos_left hw hp'
    nlinarith
  obtain ⟨T, hT, hpos⟩ := ((h.apply _ (chooser_min t)).and E.eventually_weight_pos).exists
  rw [E.value_eq hX, E'.value_eq hK] at hT
  have := mul_lt_mul_of_pos_left hlt hpos
  linarith

end CapsAndChecks

theorem official_rates (q eL eS : ℝ) : ((1 - q) * eL + q * eS) - eL = q * (eS - eL) := by ring

theorem lot_beats_official {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {q eL eS : ℝ} (hq : 0 ≤ q) (he : eL ≤ eS)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = ((1 - q) * eL + q * eS) * case b ∧
      Courts.mass C R.wrong' b = eL * case b)
    (hlt : R.burden < q * (eS - eL) * R.stake case) : C.Superior l' l := by
  refine R.superior_rates hp h ?_ hc (by rw [official_rates]; exact hlt)
  have := mul_nonneg hq (sub_nonneg.2 he)
  linarith

theorem official_rates_G (p e₀ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    ((1 - p) * (p / N + (1 - p / N) * e₀) + p * (p + (1 - p) * e₀)) - (p / N + (1 - p / N) * e₀) =
      p * (p * (1 - 1 / N) * (1 - e₀)) := by
  rw [official_rates, (Courts.assignment_rates p e₀ hN).1]

theorem lot_beats_official_G {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b =
        ((1 - p) * (p / N + (1 - p / N) * e₀) + p * (p + (1 - p) * e₀)) * case b ∧
      Courts.mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hlt : R.burden < p * (p * (1 - 1 / N) * (1 - e₀)) * R.stake case) : C.Superior l' l := by
  have hN0 : (0 : ℝ) < N := by linarith
  have k1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  refine R.superior_rates hp h ?_ hc (by rw [official_rates_G p e₀ hN0.ne']; exact hlt)
  have := official_rates_G p e₀ hN0.ne'
  have := mul_nonneg hp0 (mul_nonneg (mul_nonneg hp0 k1) (sub_nonneg.2 he₀))
  linarith

theorem filterOr_eq_of_const {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, ∀ l' ∈ S, P l → P l') :
    Contract.filterOr C S P = S := by
  ext l
  refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_⟩⟩
  by_cases hP : P l
  · exact Or.inl hP
  · exact Or.inr fun l' hl' hP' => hP (h l' hl' l hl hP')

theorem checkedC_congr {holder : C.Office → W.Being} {K : Control C} {l l' : C.Law} (hl' : C.Justified l') (hc : C.checks l = C.checks l') (hn : C.needs l = C.needs l') :
    C.CheckedC holder K l → C.CheckedC holder K l' := by
  intro h
  refine ⟨?_, ?_, (Contract.Justified.not_too_concentratedC (K := K) hl').1,
    (Contract.Justified.not_too_concentratedC (K := K) hl').2⟩
  · rw [← hc]; exact h.1
  · rw [← hn]; exact h.2.1

theorem ladder_stepChecks_eq (Lad : Courts.Ladder C) (I : Institutions C) {n₀ : ℕ}
    (hJ : ∀ n ≤ Lad.K, C.Justified (Lad.lay n) → n₀ ≤ n)
    (hc : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ Lad.K → m ≤ Lad.K → C.checks (Lad.lay n) = C.checks (Lad.lay m))
    (hn : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ Lad.K → m ≤ Lad.K → C.needs (Lad.lay n) = C.needs (Lad.lay m)) :
    Contract.cascadeChecks C I = Contract.cascadeFreedom C I := by
  unfold Contract.cascadeChecks Contract.cascadeFreedom Contract.stepChecks
  refine filterOr_eq_of_const fun l hl l' hl' hP => ?_
  have j : C.Justified l := Contract.filterOr_subset _ _ (Contract.filterOr_subset _ _ hl)
  have j' : C.Justified l' := Contract.filterOr_subset _ _ (Contract.filterOr_subset _ _ hl')
  obtain ⟨n, hnK, rfl⟩ := Lad.only_lay l j.1
  obtain ⟨m, hmK, rfl⟩ := Lad.only_lay l' j'.1
  exact checkedC_congr j' (hc n m (hJ n hnK j) (hJ m hmK j') hnK hmK)
    (hn n m (hJ n hnK j) (hJ m hmK j') hnK hmK) hP

theorem ladder_protects_of_eq (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ Lad.K → m ≤ Lad.K → C.suffering (Lad.lay n) = C.suffering (Lad.lay m)) {n : ℕ}
    (hn : n ≤ Lad.K) : Contract.ProtectsExAnte C (Lad.lay n) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  rw [hs m n hm hn] at hlt
  exact absurd hlt (lt_irrefl _)

theorem ladder_veiled_of_eq (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ Lad.K → m ≤ Lad.K → C.suffering (Lad.lay n) = C.suffering (Lad.lay m)) {n : ℕ}
    (hn : n ≤ Lad.K) : Contract.VeiledProtects C (Lad.lay n) := by
  refine Contract.veiledProtects_of_not fun l' hl' => ?_
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  exact Contract.not_vSuperior_of_eq fun s b => by rw [hs m n hm hn]

theorem ladder_cascadeSuffering_eq (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ Lad.K → m ≤ Lad.K → C.suffering (Lad.lay n) = C.suffering (Lad.lay m)) :
    Contract.cascadeSuffering C = {l | C.Justified l} := by
  unfold Contract.cascadeSuffering Contract.stepSuffering
  refine filterOr_eq_of_const fun l hl l' hl' _ => ?_
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'.1
  exact ladder_veiled_of_eq Lad hs hm

theorem ladder_top_protects (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ m → m ≤ Lad.K → ∀ s b, C.suffering (Lad.lay m) s b ≤ C.suffering (Lad.lay n) s b) :
    Contract.ProtectsExAnte C (Lad.lay Lad.K) := by
  intro s b l' hl' hlt
  obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
  exact absurd hlt (not_lt.2 (hs m Lad.K hm le_rfl s b))

theorem ladder_top_veiled (Lad : Courts.Ladder C)
    (hs : ∀ n m, n ≤ m → m ≤ Lad.K → ∀ s b, C.suffering (Lad.lay m) s b ≤ C.suffering (Lad.lay n) s b) :
    Contract.VeiledProtects C (Lad.lay Lad.K) :=
  Contract.veiledProtects_of_le fun l' hl' s b => by
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    exact hs m Lad.K hm le_rfl s b

theorem not_assigned_of_not_reach {l : C.Law} (hS : C.Subsidiary l) {t : C.Task} {j : C.Level} {b : W.Being}
    (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : C.assigned l t ≠ j := by
  intro h
  have := C.able_scope _ _ (hS t).1
  rw [h] at this
  exact hj (this hb)

theorem review_level {l : C.Law} (hS : C.Subsidiary l) (t : C.Task) :
    C.affected t ⊆ C.scope (C.assigned l t) ∧ (∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t) ∧
      ∀ N : C.Level, (∃ b ∈ C.affected t, b ∉ C.scope N) → C.assigned l t ≠ N :=
  ⟨C.able_scope _ _ (hS t).1, (hS t).2, fun _ ⟨_, hb, hN⟩ => not_assigned_of_not_reach hS hb hN⟩

theorem dispute_level {l : C.Law} (hS : C.Subsidiary l) {t : C.Task} {A B : C.Level} {a b : W.Being}
    (ha : a ∈ C.affected t) (haB : a ∉ C.scope B) (hb : b ∈ C.affected t) (hbA : b ∉ C.scope A) :
    C.assigned l t ≠ A ∧ C.assigned l t ≠ B ∧ C.affected t ⊆ C.scope (C.assigned l t) ∧
      ∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t :=
  ⟨not_assigned_of_not_reach hS hb hbA, not_assigned_of_not_reach hS ha haB, C.able_scope _ _ (hS t).1, (hS t).2⟩

namespace Models

theorem checkPremiseBodies_consistent :
    CheckPremiseBodies Joint.V3.contractV (Bodies.ofHolders Joint.V3.instV.toHolders) Joint.V3.instV.toControl :=
  checkPremiseBodies_ofHolders Joint.V3.instV.toHolders Joint.V3.checkPremiseC

theorem checkedBodies_of_justified {l : Joint.V3.contractV.Law} (h : Joint.V3.contractV.Justified l) :
    (Bodies.ofHolders Joint.V3.instV.toHolders).CheckedBodies Joint.V3.instV.toControl l :=
  justified_checkedBodies h checkPremiseBodies_consistent

noncomputable abbrev capModel : Contract Concentration.Models.world :=
  Concentration.Models.contract (Set.univ : Set Bool) (fun l => if l then 2 else 1) (fun l => if l then 1 else 0)
    (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (1 / 2) ⟨by norm_num, by norm_num⟩

theorem check_before_cap_model :
    capModel.Superior true false ∧ ¬ capModel.Justified false ∧ capModel.Justified true := by
  let E := Concentration.Models.exposure (Set.univ : Set Bool) (fun l => if l then 2 else 1)
    (fun l => if l then 1 else 0) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (1 / 2) ⟨by norm_num, by norm_num⟩
  have gives := Concentration.Models.gives (Set.univ : Set Bool) (fun l => if l then 2 else 1)
    (fun l => if l then 1 else 0) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hK : E.Gives true ((3 : ℝ) - 1) (3 - 1 - 1) := by
    have := gives true; simp only [ite_true] at this; norm_num; exact this
  have hX : E.Gives false (1 : ℝ) (1 - 1) := by
    have := gives false; simp only [Bool.false_eq_true, ite_false] at this; norm_num; exact this
  have hs : capModel.Superior true false := harmCut_check_superior E hK hX (by norm_num)
  refine ⟨hs, fun hJ => hJ.2 true (Set.mem_univ _) hs, Set.mem_univ _, fun l' _ hl' => ?_⟩
  cases l'
  · exact Contract.superior_asymm hs hl'
  · exact superior_irrefl _ hl'

end Models

end Lex.ChecksOrder
