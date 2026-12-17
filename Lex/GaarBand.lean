import Lex.CascadeRemedies
import Lex.PairModels

namespace Lex.GaarBand

open Contract MinCascade Worlds Finset

set_option linter.unusedVariables false

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wB (S w U : ℝ) (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![0, -U, 0] else ![-S, 0, S - w]

theorem record_eq (U : ℝ) : wB 3 1 U = TaxAdmin.wGA U := by
  funext l s
  cases l <;> norm_num [wB, TaxAdmin.wGA]

noncomputable abbrev cB (S w U : ℝ) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit (wB S w U) (fun _ _ _ => ()) (fun _ _ => True)

theorem value_rule (S w U : ℝ) (T : ℕ) (φ : ℝ → ℝ) :
    (cB (kd := kd) (hna := hna) S w U).value T φ true = 3 * (φ 0 + φ (-U) + φ 0) := by
  rw [mk3_value]
  simp [wB]
  ring

theorem value_specific (S w U : ℝ) (T : ℕ) (φ : ℝ → ℝ) :
    (cB (kd := kd) (hna := hna) S w U).value T φ false = 3 * (φ (-S) + φ 0 + φ (S - w)) := by
  rw [mk3_value]
  simp [wB]
  ring

variable {S w U : ℝ}

theorem rule_superior (hU : 0 ≤ U) (hUw : U ≤ w) (hwS : w < S) :
    (cB (kd := kd) (hna := hna) S w U).Superior true false := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, fun x => min x (-U), chooser_min (-U),
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_rule, value_specific]
    have hs := Contract.spread_le hφ (a := 0) (b := -U) (a' := -S) (b' := S - w) (by linarith) (by linarith)
      (by linarith)
    linarith
  · rw [value_rule, value_specific]
    simp only [min_eq_right (show -U ≤ (0 : ℝ) by linarith), min_self,
      min_eq_left (show -S ≤ -U by linarith), min_eq_right (show -U ≤ S - w by linarith)]
    linarith

theorem specific_superior (hw : 0 ≤ w) (hwS : w < S) (hSU : S ≤ U) :
    (cB (kd := kd) (hna := hna) S w U).Superior false true := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_rule, value_specific]
    have hs := Contract.spread_le hφ (a := -S) (b := S - w) (a' := -U) (b' := 0) (by linarith) (by linarith)
      (by linarith)
    linarith
  · rw [value_rule, value_specific]
    simp only [id]
    linarith

theorem util_specific (hwU : w < U) (T : ℕ) :
    (cB (kd := kd) (hna := hna) S w U).value T id true < (cB (kd := kd) (hna := hna) S w U).value T id false := by
  rw [value_rule, value_specific]; simp only [id]; linarith

theorem cap_rule (hU : 0 ≤ U) (hUS : U < S) (hwS : w < S) (T : ℕ) :
    (cB (kd := kd) (hna := hna) S w U).value T (fun x => min x (-U)) false <
      (cB (kd := kd) (hna := hna) S w U).value T (fun x => min x (-U)) true := by
  rw [value_rule, value_specific]
  simp only [min_eq_right (show -U ≤ (0 : ℝ) by linarith), min_self,
    min_eq_left (show -S ≤ -U by linarith), min_eq_right (show -U ≤ S - w by linarith)]
  linarith

theorem justified_rule_iff (hU : 0 ≤ U) (hw : 0 ≤ w) (hwS : w < S) :
    (cB (kd := kd) (hna := hna) S w U).Justified true ↔ U < S := by
  constructor
  · intro hj
    by_contra h
    exact hj.2 false (Set.mem_univ _) (specific_superior hw hwS (not_lt.1 h))
  · intro hUS
    exact (mk3_justified_iff _ _ _ true).2
      (not_superior_of_lt (chooser_min (-U)) (Filter.Eventually.of_forall (cap_rule hU hUS hwS)))

theorem justified_specific_iff (hU : 0 ≤ U) (hwS : w < S) :
    (cB (kd := kd) (hna := hna) S w U).Justified false ↔ w < U := by
  constructor
  · intro hj
    by_contra h
    exact hj.2 true (Set.mem_univ _) (rule_superior hU (not_lt.1 h) hwS)
  · intro hwU
    exact (mk3_justified_iff _ _ _ false).2
      (not_superior_of_lt chooser_id (Filter.Eventually.of_forall (util_specific hwU)))

theorem both_iff (hU : 0 ≤ U) (hw : 0 ≤ w) (hwS : w < S) :
    ((cB (kd := kd) (hna := hna) S w U).Justified true ∧ (cB (kd := kd) (hna := hna) S w U).Justified false) ↔
      w < U ∧ U < S := by
  rw [justified_rule_iff hU hw hwS, justified_specific_iff hU hwS]
  exact And.comm

theorem J_band (hw : 0 ≤ w) (hwU : w < U) (hUS : U < S) :
    {l | (cB (kd := kd) (hna := hna) S w U).Justified l} = ({true, false} : Set Bool) := by
  have hU : 0 ≤ U := by linarith
  have hwS : w < S := by linarith
  ext l
  cases l
  · simp [(justified_specific_iff (kd := kd) (hna := hna) hU hwS).2 hwU]
  · simp [(justified_rule_iff (kd := kd) (hna := hna) hU hw hwS).2 hUS]

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 × Unit → Fin 3 → ℝ) :
    valueP (cB (kd := kd) (hna := hna) S w U) T φ v =
      ∑ s : Fin 3 × Unit, (φ (v s 0) + φ (v s 1) + φ (v s 2)) := by
  simp only [valueP, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by simp

theorem negS_specific (hw : w ≤ S) (hS : 0 ≤ S) (s : Fin 3 × Unit) :
    negS (cB (kd := kd) (hna := hna) S w U) false s 0 = -S ∧ negS (cB (kd := kd) (hna := hna) S w U) false s 1 = 0 ∧
      negS (cB (kd := kd) (hna := hna) S w U) false s 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> show -max (-(wB S w U false s _)) 0 = _ <;> simp [wB]
  · exact hS
  · linarith

theorem negS_rule (hU : 0 ≤ U) (s : Fin 3 × Unit) :
    negS (cB (kd := kd) (hna := hna) S w U) true s 0 = 0 ∧ negS (cB (kd := kd) (hna := hna) S w U) true s 1 = -U ∧
      negS (cB (kd := kd) (hna := hna) S w U) true s 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> show -max (-(wB S w U true s _)) 0 = _ <;> simp [wB]
  exact hU

theorem vSuperior_band (hU : 0 ≤ U) (hUS : U < S) (hwS : w < S) :
    VSuperior (cB (kd := kd) (hna := hna) S w U) true false := by
  have hS : 0 ≤ S := by linarith
  refine ⟨PrefersP.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [valueP_eq, valueP_eq]
    refine sum_le_sum fun s _ => ?_
    obtain ⟨a0, a1, a2⟩ := negS_specific (kd := kd) (hna := hna) (U := U) hwS.le hS s
    obtain ⟨b0, b1, b2⟩ := negS_rule (kd := kd) (hna := hna) (S := S) (w := w) hU s
    rw [a0, a1, a2, b0, b1, b2]
    have := hφ.1 (show -S ≤ -U by linarith)
    linarith
  · rw [valueP_eq, valueP_eq]
    refine sum_lt_sum_of_nonempty univ_nonempty fun s _ => ?_
    obtain ⟨a0, a1, a2⟩ := negS_specific (kd := kd) (hna := hna) (U := U) hwS.le hS s
    obtain ⟨b0, b1, b2⟩ := negS_rule (kd := kd) (hna := hna) (S := S) (w := w) hU s
    rw [a0, a1, a2, b0, b1, b2]
    simp only [id]
    linarith

theorem suffering_rule (hU : 0 ≤ U) (hUS : U < S) (hwS : w < S) :
    SufferingTest (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) true := by
  intro l' _ hs
  cases l'
  · exact absurd hs (vSuperior_asymm (vSuperior_band hU hUS hwS))
  · exact absurd hs (vSuperior_irrefl _)

theorem not_suffering_specific (hU : 0 ≤ U) (hUS : U < S) (hwS : w < S) :
    ¬ SufferingTest (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) false := by
  intro h
  have hex := h true (by simp) (vSuperior_band hU hUS hwS)
  obtain ⟨T, hT⟩ := (hex.and (Filter.Eventually.of_forall (cap_rule (kd := kd) (hna := hna) hU hUS hwS))).exists
  have h1 := hT.1 _ (chooser_min (-U))
  simp only [id_eq] at h1
  rw [← PairModels.value_eq_valueP, ← PairModels.value_eq_valueP] at h1
  linarith [hT.2]

theorem floor_mono (hU : 0 ≤ U) (hUS : U ≤ S) (t : ℝ) :
    Floor (cB (kd := kd) (hna := hna) S w U) t false → Floor (cB (kd := kd) (hna := hna) S w U) t true := by
  intro h s b
  have h0 := h s 0
  show t ≤ wB S w U true s b
  have : t ≤ -S := by simpa [wB] using h0
  fin_cases b <;> simp [wB] <;> linarith

theorem free_all (l : Bool) (x : Fin 3) (y : Unit) : (cB (kd := kd) (hna := hna) S w U).free l x y := trivial

theorem holds_all (l : Bool) (x : Fin 3) (r : Unit) : (cB (kd := kd) (hna := hna) S w U).holds l x r := trivial

theorem freedom_rule (compt : Fin 3 × Unit → Fin 3 → Prop) (lift : Bool → Fin 3 → Unit → Bool) :
    WeighedFreedomStrict (cB (kd := kd) (hna := hna) S w U) compt lift true :=
  Contract.weighedFreedomStrict_of_free (C := cB (kd := kd) (hna := hna) S w U) (l := true) fun _ _ => trivial

theorem rights_rule : RightsTest (cB (kd := kd) (hna := hna) S w U) true :=
  PairModels.rights_all (C := cB (kd := kd) (hna := hna) S w U) (l := true) fun _ _ => trivial

theorem od_eq (hw : 0 ≤ w) (hwU : w < U) (hUS : U < S) (compt : Fin 3 × Unit → Fin 3 → Prop)
    (lift : Bool → Fin 3 → Unit → Bool) (t : ℝ) :
    OrderOfDecision (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) compt lift t = {true} := by
  have hU : 0 ≤ U := by linarith
  have hwS : w < S := by linarith
  have hmem : SufferingTest (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) ∈
      odTests (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) compt lift t :=
    (PairModels.mem_odTests _).2 (Or.inl rfl)
  have hd : Dom (odTests (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) compt lift t) false true := by
    refine ⟨fun P hP hPb => ?_, _, hmem, suffering_rule hU hUS hwS, not_suffering_specific hU hUS hwS⟩
    rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
    · exact absurd hPb (not_suffering_specific hU hUS hwS)
    · exact freedom_rule compt lift
    · exact rights_rule
    · exact floor_mono hU hUS.le t hPb
  exact PairModels.od_left hd

theorem rule_mem_od (hw : 0 ≤ w) (hwU : w < U) (hUS : U < S) (compt : Fin 3 × Unit → Fin 3 → Prop)
    (lift : Bool → Fin 3 → Unit → Bool) (t : ℝ) :
    true ∈ OrderOfDecision (cB (kd := kd) (hna := hna) S w U) id ({true, false} : Set Bool) compt lift t := by
  rw [od_eq hw hwU hUS]; rfl

theorem record_band (hU : 0 ≤ U) :
    ((cB (kd := kd) (hna := hna) 3 1 U).Justified true ∧ (cB (kd := kd) (hna := hna) 3 1 U).Justified false) ↔
      1 < U ∧ U < 3 :=
  both_iff hU zero_le_one (by norm_num)

end Lex.GaarBand
