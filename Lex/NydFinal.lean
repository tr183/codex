import Lex.ArchIILoose
import Lex.Transitions
import Lex.WeightedSupermajority
import Lex.BurdensFunds

open Filter Finset

namespace Lex.NydFinal

section AccrualSection

variable {W : World}

open Transitions

open Classical in

structure Accrual (C : Contract W) where
  holder : W.Being
  payer : W.Being
  ne : holder ≠ payer
  relief : C.Law
  none : C.Law
  reform : C.State → Prop
  v : ℝ
  p : ℝ
  L : ℝ
  r : ℝ
  y : ℝ
  t : ℝ
  p_eq : p * ∑ s ∈ C.states, C.prob s = ∑ s ∈ C.states, if reform s then C.prob s else 0
  wel_holder_relief : ∀ s, C.welfare relief s holder = max (privX v p L r) y
  wel_holder_none : ∀ s, C.welfare none s holder = max (socX v p L) y + p * paid v p L r y
  wel_payer_relief : ∀ s, C.welfare relief s payer = t - if reform s then paid v p L r y else 0
  wel_payer_none : ∀ s, C.welfare none s payer = t - p * paid v p L r y
  other : ∀ s b, b ≠ holder → b ≠ payer → C.welfare none s b = C.welfare relief s b

namespace Accrual

variable {C : Contract W} (A : Accrual C)

noncomputable def P (_A : Accrual C) : ℝ := ∑ s ∈ C.states, C.prob s

open Classical in

noncomputable def Q : ℝ := ∑ s ∈ C.states, if A.reform s then C.prob s else 0

theorem Q_eq : A.Q = A.p * A.P := by rw [Q, P, A.p_eq]

theorem Q_nonneg : 0 ≤ A.Q :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> first | exact (C.prob_pos s).le | exact le_rfl

theorem Q_le : A.Q ≤ A.P :=
  Finset.sum_le_sum fun s _ => by split_ifs <;> first | exact le_rfl | exact (C.prob_pos s).le

theorem p_nonneg (hP : 0 < A.P) : 0 ≤ A.p := by
  have h := A.Q_nonneg
  rw [A.Q_eq] at h
  exact (mul_nonneg_iff_of_pos_right hP).1 h

theorem p_le_one (hP : 0 < A.P) : A.p ≤ 1 := by
  have h := A.Q_le
  rw [A.Q_eq] at h
  nlinarith

open Classical in
theorem outside : ∀ s b, b ∉ ({A.holder, A.payer} : Finset W.Being) →
    C.welfare A.none s b = C.welfare A.relief s b := by
  intro s b hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact A.other s b hb.1 hb.2

open Classical in

theorem delta_eq (φ : ℝ → ℝ) :
    Contract.delta C {A.holder, A.payer} φ A.none A.relief =
      C.chance A.holder * A.P * (φ (max (socX A.v A.p A.L) A.y + A.p * paid A.v A.p A.L A.r A.y) -
          φ (max (privX A.v A.p A.L A.r) A.y)) +
        C.chance A.payer * (A.P * φ (A.t - A.p * paid A.v A.p A.L A.r A.y) -
          (A.Q * φ (A.t - paid A.v A.p A.L A.r A.y) + (A.P - A.Q) * φ A.t)) := by
  unfold Contract.delta
  have hs : ∀ s, ∑ b ∈ ({A.holder, A.payer} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare A.none s b) - φ (C.welfare A.relief s b)) =
      (C.chance A.holder * (φ (max (socX A.v A.p A.L) A.y + A.p * paid A.v A.p A.L A.r A.y) -
          φ (max (privX A.v A.p A.L A.r) A.y)) +
        C.chance A.payer * (φ (A.t - A.p * paid A.v A.p A.L A.r A.y) - φ A.t)) * C.prob s +
      C.chance A.payer * (φ A.t - φ (A.t - paid A.v A.p A.L A.r A.y)) *
        (if A.reform s then C.prob s else 0) := by
    intro s
    rw [Finset.sum_pair A.ne, A.wel_holder_none, A.wel_holder_relief, A.wel_payer_none, A.wel_payer_relief]
    by_cases hr : A.reform s
    · simp only [hr, ↓reduceIte]
      ring
    · simp only [hr, ↓reduceIte, sub_zero]
      ring
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold P Q
  ring

open Classical in

theorem prefers_none (hP : 0 < A.P) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    0 ≤ Contract.delta C {A.holder, A.payer} φ A.none A.relief := by
  rw [A.delta_eq]
  have hh : φ (max (privX A.v A.p A.L A.r) A.y) ≤
      φ (max (socX A.v A.p A.L) A.y + A.p * paid A.v A.p A.L A.r A.y) := hφ.1 (holder_le _ _ _ _ _)
  have hj := Contract.jensen2 hφ (a := A.t - paid A.v A.p A.L A.r A.y) (b := A.t) (A.p_nonneg hP) (A.p_le_one hP)
  have e : A.p * (A.t - paid A.v A.p A.L A.r A.y) + (1 - A.p) * A.t = A.t - A.p * paid A.v A.p A.L A.r A.y := by
    ring
  rw [e] at hj
  have hpay : A.Q * φ (A.t - paid A.v A.p A.L A.r A.y) + (A.P - A.Q) * φ A.t ≤
      A.P * φ (A.t - A.p * paid A.v A.p A.L A.r A.y) := by
    rw [A.Q_eq]
    have e2 : A.p * A.P * φ (A.t - paid A.v A.p A.L A.r A.y) + (A.P - A.p * A.P) * φ A.t =
        A.P * (A.p * φ (A.t - paid A.v A.p A.L A.r A.y) + (1 - A.p) * φ A.t) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hj hP.le
  have c1 := C.chance_pos A.holder
  have c2 := C.chance_pos A.payer
  have k1 := mul_nonneg (mul_nonneg c1.le hP.le) (sub_nonneg.2 hh)
  have k2 := mul_nonneg c2.le (sub_nonneg.2 hpay)
  linarith

open Classical in

theorem superior_none (hP : 0 < A.P) (hsoc : socX A.v A.p A.L < A.y) (hpriv : A.y ≤ privX A.v A.p A.L A.r) :
    C.Superior A.none A.relief := by
  rw [BurdensFunds.superior_iff_delta _ A.outside]
  refine ⟨fun φ hφ => A.prefers_none hP φ hφ, id, chooser_id, ?_⟩
  rw [A.delta_eq]
  simp only [id]
  have hpd : paid A.v A.p A.L A.r A.y = A.r * A.L := by unfold paid; simp only [hpriv, ↓reduceIte]
  rw [hpd, max_eq_left hpriv, max_eq_right hsoc.le, privX_eq, A.Q_eq]
  have c1 := C.chance_pos A.holder
  have hpos : 0 < C.chance A.holder * A.P * (A.y + A.p * (A.r * A.L) - (socX A.v A.p A.L + A.p * A.r * A.L)) :=
    mul_pos (mul_pos c1 hP) (by nlinarith)
  nlinarith

theorem relief_not_justified (hP : 0 < A.P) (hsoc : socX A.v A.p A.L < A.y) (hpriv : A.y ≤ privX A.v A.p A.L A.r)
    (hN : A.none ∈ C.feasible) : ¬ C.Justified A.relief :=
  fun hJ => hJ.2 _ hN (A.superior_none hP hsoc hpriv)

end Accrual

end AccrualSection

section Entrench

variable {W : World} {C : Contract W} (Q : WeightedSupermajority.WVote C)

open WeightedSupermajority

theorem felt_cut_le {c x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) : Contract.felt (fun z => min z (-c)) x = 0 := by
  show min (0 : ℝ) (-c) - min (-x) (-c) = 0
  rw [min_eq_right (by linarith : -c ≤ 0), min_eq_right (by linarith : -c ≤ -x)]
  ring

theorem felt_cut_ge {c x : ℝ} (hc : 0 ≤ c) (hxc : c ≤ x) : Contract.felt (fun z => min z (-c)) x = x - c := by
  show min (0 : ℝ) (-c) - min (-x) (-c) = x - c
  rw [min_eq_right (by linarith : -c ≤ 0), min_eq_left (by linarith : -x ≤ -c)]
  ring

theorem never_justified_of_deep (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hbF : Q.b < Q.F₁) (hm : 0 < Q.m)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) : C.Justified (Q.law θ₀) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  have hφ : Chooser fun z => min z (-Q.b) := chooser_min _
  have fb : Contract.felt (fun z => min z (-Q.b)) Q.b = 0 := felt_cut_le hb le_rfl
  have fF : Contract.felt (fun z => min z (-Q.b)) Q.F₁ = Q.F₁ - Q.b := felt_cut_ge hb hbF.le
  have fa : 0 ≤ Contract.felt (fun z => min z (-Q.b)) Q.a := Contract.felt_nonneg hφ.1 ha
  by_cases hd : ∃ s, Q.pass θ' s
  · obtain ⟨s₀, hs₀⟩ := hd
    have key : ∀ s, Q.pass θ' s → Q.sc (fun z => min z (-Q.b)) θ₀ s < Q.sc (fun z => min z (-Q.b)) θ' s := by
      intro s hp
      rw [Q.sc_fail (hnever s), Q.sc_pass hp, Q.E_of_F₂ hF₂, fb, fF]
      have k1 := mul_nonneg fa (sub_nonneg.2 (Q.fv_le s))
      have k2 := mul_pos hm (sub_pos.2 hbF)
      linarith
    refine Q.not_superior_of_sc hφ (fun s => ?_) (key s₀ hs₀) hsup
    by_cases hp : Q.pass θ' s
    · exact (key s hp).le
    · exact (Q.sc_congr (θ := θ') (θ' := θ₀) ⟨fun h => absurd h (hnever s), fun h => absurd h hp⟩).le
  · push_neg at hd
    exact Q.not_superior_of_agree (fun s => ⟨fun h => absurd h (hd s), fun h => absurd h (hnever s)⟩) hsup

theorem never_not_superior_util (hF₂ : Q.F₂ = 0) (hless : Q.m * Q.F₁ < Q.b * Q.tot) {s₁ : C.State}
    (hs₁ : Q.fv s₁ = Q.tot) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s) : ¬ C.Superior (Q.law θ₀) (Q.law 1) := by
  have key : ∀ s, Q.pass 1 s → Q.sc id 1 s < Q.sc id θ₀ s := by
    intro s hp
    rw [Q.sc_pass hp, Q.sc_fail (hnever s), Q.E_of_F₂ hF₂, (Q.pass_one_iff s).1 hp, sub_self, mul_zero,
      zero_add]
    simp only [Contract.felt_id]
    linarith
  refine Q.not_superior_of_sc chooser_id (fun s => ?_) (key s₁ ((Q.pass_one_iff s₁).2 hs₁))
  by_cases hp : Q.pass 1 s
  · exact (key s hp).le
  · exact (Q.sc_congr (θ := 1) (θ' := θ₀) ⟨fun h => absurd h (hnever s), fun h => absurd h hp⟩).ge

theorem never_not_superior_caut (hF₂ : Q.F₂ = 0) (hF0 : 0 ≤ Q.F₁) (hFb : Q.F₁ < Q.b) (hW : 0 < Q.tot)
    {s₁ : C.State} (hs₁ : Q.fv s₁ = Q.tot) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s) :
    ¬ C.Superior (Q.law θ₀) (Q.law 1) := by
  have hφ : Chooser fun z => min z (-Q.F₁) := chooser_min _
  have fF : Contract.felt (fun z => min z (-Q.F₁)) Q.F₁ = 0 := felt_cut_le hF0 le_rfl
  have fb : Contract.felt (fun z => min z (-Q.F₁)) Q.b = Q.b - Q.F₁ := felt_cut_ge hF0 hFb.le
  have key : ∀ s, Q.pass 1 s →
      Q.sc (fun z => min z (-Q.F₁)) 1 s < Q.sc (fun z => min z (-Q.F₁)) θ₀ s := by
    intro s hp
    rw [Q.sc_pass hp, Q.sc_fail (hnever s), Q.E_of_F₂ hF₂, (Q.pass_one_iff s).1 hp, sub_self, mul_zero,
      zero_add, fF, fb, mul_zero]
    exact mul_pos (sub_pos.2 hFb) hW
  refine Q.not_superior_of_sc hφ (fun s => ?_) (key s₁ ((Q.pass_one_iff s₁).2 hs₁))
  by_cases hp : Q.pass 1 s
  · exact (key s hp).le
  · exact (Q.sc_congr (θ := 1) (θ' := θ₀) ⟨fun h => absurd h (hnever s), fun h => absurd h hp⟩).ge

theorem deep_split (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hbF : Q.b < Q.F₁) (hm : 0 < Q.m)
    (hless : Q.m * Q.F₁ < Q.b * Q.tot) {s₁ : C.State} (hs₁ : Q.fv s₁ = Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) :
    C.Justified (Q.law θ₀) ∧ ¬ C.Superior (Q.law θ₀) (Q.law 1) :=
  ⟨never_justified_of_deep Q hF₂ ha hb hbF hm honly hnever hfeas, never_not_superior_util Q hF₂ hless hs₁ hnever⟩

end Entrench

namespace I53

open Contract Suffering StepOrder MinCascade Step1DefaultsA.Thr

variable {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)

noncomputable abbrev soc : Contract (world (spec D H hD hH).kind) :=
  { contract (spec D H hD hH) with free := fun l c _ => l = false ∨ c ≠ .inr 0 }

noncomputable def inst : Institutions (soc hD hH) where
  lift _ _ _ := false
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    cases l
    · exact absurd (Or.inl rfl) hx
    · obtain rfl : b = .inr 0 := by by_contra h; exact hx (Or.inr h)
      exact ⟨Or.inl rfl, fun c y h => iff_of_true (Or.inl rfl) (Or.inr fun e => h ⟨e, Subsingleton.elim _ _⟩),
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
  competent _ _ := True
  holder _ := .inl 0
  holder_actor _ := by simp [kindX]
  move l _ _ := l
  move_assigned _ t _ := t.elim
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner _ := .inl 0
  owner_member _ := trivial

theorem welfare_neg (l : Bool) (s : Fin 2) (b : Fin 2 ⊕ Fin 2) :
    (soc hD hH).welfare l s b = 0 - (soc hD hH).suffering l s b := by
  change (contract (spec D H hD hH)).welfare l s b = 0 - (contract (spec D H hD hH)).suffering l s b
  rcases b with i | x
  · simp
  · simp

theorem veiled_of_justified {l : Bool} (hj : (soc hD hH).Justified l) : VeiledProtects (soc hD hH) l :=
  veiledProtects_of_justified_of_const 0 (welfare_neg hD hH) hj

theorem narrow_passes2 : WeighedFreedomStrict (soc hD hH) (inst hD hH).competent (inst hD hH).lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem status_fails2 (hle : H ≤ 2 * D) :
    ¬ WeighedFreedomStrict (soc hD hH) (inst hD hH).competent (inst hD hH).lift true := by
  refine not_wfs_of_util (b := .inr 0) (x := ()) (by simp) (Set.mem_univ _) ?_
  refine (Eventually.of_forall fun T => ?_).frequently
  change (contract (spec D H hD hH)).value T id true ≤ (contract (spec D H hD hH)).value T id false
  rw [Suffering.value_eq, Suffering.value_eq, val_true, val_false]
  simp only [id]; linarith

theorem status_floor_iff {t : ℝ} (ht0 : t ≤ 0) : Floor (soc hD hH) t true ↔ t ≤ -D := by
  constructor
  · intro hf
    have := hf 0 (.inr 0)
    change t ≤ (contract (spec D H hD hH)).welfare true 0 (.inr 0) at this
    rw [welfare_inr] at this
    simpa using this
  · intro ht s b
    change t ≤ (contract (spec D H hD hH)).welfare true s b
    rcases b with i | x
    · simpa using ht0
    · rw [welfare_inr]; fin_cases x <;> simp <;> linarith

theorem narrow_floor_iff {t : ℝ} (ht0 : t ≤ 0) : Floor (soc hD hH) t false ↔ t ≤ -H := by
  constructor
  · intro hf
    have := hf 0 (.inr 1)
    change t ≤ (contract (spec D H hD hH)).welfare false 0 (.inr 1) at this
    rw [welfare_inr] at this
    simpa using this
  · intro ht s b
    change t ≤ (contract (spec D H hD hH)).welfare false s b
    rcases b with i | x
    · simpa using ht0
    · rw [welfare_inr]; fin_cases x <;> fin_cases s <;> simp <;> linarith

theorem J_split (h1 : H < 2 * D) (h2 : D < H) : J (soc hD hH) = {true, false} := by
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro _; cases l <;> simp
  · intro _; exact both_justified hD hH h1 h2 l

theorem i53_narrow (h1 : H < 2 * D) (h2 : D < H) {t : ℝ} (ht0 : t ≤ 0) (hfl : -D < t ∨ t ≤ -H) :
    undom [VeiledProtects (soc hD hH), WeighedFreedomStrict (soc hD hH) (inst hD hH).competent (inst hD hH).lift,
      Floor (soc hD hH) t] (J (soc hD hH)) = {false} := by
  rw [J_split hD hH h1 h2]
  have hperm : ∀ P, P ∈ [VeiledProtects (soc hD hH),
      WeighedFreedomStrict (soc hD hH) (inst hD hH).competent (inst hD hH).lift, Floor (soc hD hH) t] ↔
      P ∈ [VeiledProtects (soc hD hH), Floor (soc hD hH) t] ++
        [WeighedFreedomStrict (soc hD hH) (inst hD hH).competent (inst hD hH).lift] := by
    intro P
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    tauto
  rw [undom_congr hperm, undom_eq_step_of_single]
  · ext l
    constructor
    · rintro ⟨_, hp | hall⟩
      · cases l
        · exact Set.mem_singleton _
        · exact absurd hp (status_fails2 hD hH h1.le)
      · exact absurd (narrow_passes2 hD hH) (hall false (by simp))
    · intro hl
      rw [Set.mem_singleton_iff.1 hl]
      exact ⟨by simp, Or.inl (narrow_passes2 hD hH)⟩
  · intro Q hQ a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    have hJ : ∀ l ∈ ({true, false} : Set Bool), (soc hD hH).Justified l := fun l _ =>
      both_justified hD hH h1 h2 l
    rcases hQ with rfl | rfl
    · exact ⟨fun _ => veiled_of_justified hD hH (hJ b hb), fun _ => veiled_of_justified hD hH (hJ a ha)⟩
    · have hall : ∀ l : Bool, (Floor (soc hD hH) t l ↔ t ≤ -H) := by
        intro l
        cases l
        · exact narrow_floor_iff hD hH ht0
        · rw [status_floor_iff hD hH ht0]
          constructor
          · intro h; rcases hfl with hf | hf
            · linarith
            · exact hf
          · intro h; linarith
      rw [hall a, hall b]

theorem i53_band (h1 : H < 2 * D) (h2 : D < H) {t : ℝ} (ht0 : t ≤ 0) (hlo : -H < t) (hhi : t ≤ -D) :
    undom [VeiledProtects (soc hD hH), WeighedFreedomStrict (soc hD hH) (inst hD hH).competent (inst hD hH).lift,
      Floor (soc hD hH) t] (J (soc hD hH)) = {true, false} := by
  rw [J_split hD hH h1 h2]
  exact undom_conflict _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ((status_floor_iff hD hH ht0).2 hhi)
    (fun h => absurd ((narrow_floor_iff hD hH ht0).1 h) (not_le.2 hlo)) (narrow_passes2 hD hH)
    (status_fails2 hD hH h1.le)

end I53

namespace Appeal

open Contract Suffering StepOrder MinCascade Step1DefaultsA.Prot ArchIILoose.K56

variable {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)

theorem appeal_band (hd' : 0 < d) (hcd : c < d) (hu : d < 2 * c) :
    J (soc0 hd hc) = {true, false} ∧
      undom [VeiledProtects (soc0 hd hc), WeighedFreedomStrict (soc0 hd hc) (inst0 hd hc).competent
        (inst0 hd hc).lift, Floor (soc0 hd hc) 0] {true, false} = {true} := by
  refine ⟨?_, k56_band_no_liberty hd hc hd'⟩
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, or_true, iff_true]
    exact justified_false .human hd hc (by rw [wt_human]; linarith)
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    exact justified_true .human hd hc hcd

theorem appeal_stands (hd' : 0 < d) (hcd : 2 * c ≤ d) : ¬ (contract (spec .human d c hd hc)).Justified false :=
  negl_not_justified hd hc hd' hcd

theorem appeal_lift (hd' : 0 < d) (hdc : d ≤ c) : ¬ (contract (spec .human d c hd hc)).Justified true :=
  not_justified_true .human hd hc hd' hdc

end Appeal

end Lex.NydFinal
