import Lex.CriminalGaps
import Lex.StopLoss
import Lex.Step1Veiled

namespace Lex
namespace NydKrCriminal

open Finset Filter Contract

section Raise

variable {W : World} {C : Contract W} (P : CriminalGaps.FundN C)

open Classical in

noncomputable def posW (F : ℝ) (p : C.State × W.Being) : ℝ :=
  if p.2 = P.offender then P.off F p.1 else P.pay F p.1 p.2

open Classical in

theorem sum_posW (F : ℝ) (f : ℝ → ℝ) :
    ∑ p ∈ C.states ×ˢ insert P.offender P.payers, C.prob p.1 * f (posW P F p) =
      ∑ s ∈ C.states, C.prob s * (f (P.off F s) + ∑ j ∈ P.payers, f (P.pay F s j)) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_insert P.off_not_mem, mul_add, Finset.mul_sum]
  congr 1
  · simp [posW]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ P.offender := fun h => P.off_not_mem (h ▸ hj)
    simp [posW, hne]

open Classical in

theorem raise_prefers_iff_states {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) :
    C.Prefers (P.law F') (P.law F) ↔ ∀ φ, Chooser φ →
      ∑ s ∈ C.states, C.prob s * (φ (P.off F s) + ∑ j ∈ P.payers, φ (P.pay F s j)) ≤
        ∑ s ∈ C.states, C.prob s * (φ (P.off F' s) + ∑ j ∈ P.payers, φ (P.pay F' s j)) := by
  rw [BurdensFunds.prefers_iff_delta _ (P.outside hF hF')]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  rw [P.delta_eq hF hF' φ]
  have hc := C.chance_pos P.offender
  have e : ∑ s ∈ C.states, C.prob s * ((φ (P.off F' s) - φ (P.off F s)) +
        ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j))) =
      ∑ s ∈ C.states, C.prob s * (φ (P.off F' s) + ∑ j ∈ P.payers, φ (P.pay F' s j)) -
        ∑ s ∈ C.states, C.prob s * (φ (P.off F s) + ∑ j ∈ P.payers, φ (P.pay F s j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_sub_distrib]
    ring
  rw [e, mul_nonneg_iff_of_pos_left hc, sub_nonneg]

open Classical in

theorem raise_prefers_iff_states_cutoffs {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) :
    C.Prefers (P.law F') (P.law F) ↔
      ∀ t ∈ (C.states ×ˢ insert P.offender P.payers).image (posW P F') ∪
          (C.states ×ˢ insert P.offender P.payers).image (posW P F),
        ∑ p ∈ C.states ×ˢ insert P.offender P.payers, C.prob p.1 * min (posW P F p) t ≤
          ∑ p ∈ C.states ×ˢ insert P.offender P.payers, C.prob p.1 * min (posW P F' p) t := by
  rw [raise_prefers_iff_states P hF hF', ← StopLoss.chooser_le_iff_stopLoss_of_breakpoints]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  rw [sum_posW, sum_posW]

end Raise

section Passengers

open Step1Veiled Suffering

theorem R28_6_passengers (M : TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x) :
    ((M.m : ℝ) * M.x < M.n * M.y →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}) ∧
    ((M.n : ℝ) * M.y ≤ M.m * M.x →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false}) :=
  M.order_veiled ht0 htx hyx

theorem R28_6_passengers_certain (M : TGData) (hxy : M.x = M.y) (hmn : M.m < M.n) (t : ℝ) :
    CascadeV (contract M.spec) (StepOrder.instOf M.spec) t = {true} :=
  (M.danger hxy hmn (StepOrder.instOf M.spec) t).2.2.2

variable {W : World} {C : Contract W}

open Classical in

structure ProtocolCase (C : Contract W) where
  proto : C.Law
  disc : C.Law
  d : W.Being
  V : Finset W.Being
  A : ℝ
  A_pos : 0 < A
  V_ne : V.Nonempty

  wel : ∀ s b, C.welfare proto s b = C.welfare disc s b + (if C.bad s d ∧ b ∈ V then A else 0)

open Classical in

theorem protocol_superior (K : ProtocolCase C) (hG : ∃ s, C.bad s K.d) (hp : K.proto ∈ C.feasible) :
    C.Superior K.proto K.disc ∧ ¬ C.Justified K.disc := by
  have hle : ∀ s b, C.welfare K.disc s b ≤ C.welfare K.proto s b := fun s b => by
    rw [K.wel s b]
    split_ifs
    · linarith [K.A_pos]
    · linarith
  obtain ⟨s₀, hs₀⟩ := hG
  obtain ⟨b₀, hb₀⟩ := K.V_ne
  have hlt : ∃ s b, C.welfare K.disc s b < C.welfare K.proto s b :=
    ⟨s₀, b₀, by rw [K.wel s₀ b₀, if_pos ⟨hs₀, hb₀⟩]; linarith [K.A_pos]⟩
  exact ⟨superior_of_paretoBetter ⟨hle, hlt⟩, not_justified_of_better hp hle hlt⟩

end Passengers

section Bind

variable {W : World} {C : Contract W}

open Classical in

theorem margin_single {V : Finset W.Being} {l l' : C.Law} {b₀ : W.Being} (hb₀ : b₀ ∈ V)
    (hrest : ∀ b ∈ V, b ≠ b₀ → C.expWelfare l b = C.expWelfare l' b)
    (hlt : C.expWelfare l' b₀ < C.expWelfare l b₀) : margin C V l l' = C.chance b₀ := by
  unfold margin
  have h1 : V.filter (fun b => C.expWelfare l' b < C.expWelfare l b) = {b₀} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hl⟩
      by_contra hne
      rw [hrest b hb hne] at hl
      exact lt_irrefl _ hl
    · rintro rfl
      exact ⟨hb₀, hlt⟩
  have h2 : V.filter (fun b => C.expWelfare l b < C.expWelfare l' b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b hb hl
    by_cases hne : b = b₀
    · subst hne; exact lt_asymm hl hlt
    · rw [hrest b hb hne] at hl; exact lt_irrefl _ hl
  rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero]

structure BindData where
  a : ℝ
  b : ℝ
  d : ℝ
  g : ℝ
  a_nonneg : 0 ≤ a
  a_lt_d : a < d
  d_lt_b : d < b
  g_nonneg : 0 ≤ g

namespace BindData

open Suffering Step1Veiled

variable (M : BindData)

noncomputable abbrev spec : Spec (Fin 1) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := M.g
  suffering l s _ := if l = true then M.d else (if s = 0 then M.a else M.b)
  animalChance := 1 / 2
  cap := M.g
  goods_nonneg _ _ _ := M.g_nonneg
  suffering_nonneg l s _ := by
    have := M.a_nonneg; have := M.a_lt_d; have := M.d_lt_b
    split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := le_of_eq (by simp)

theorem sval_true (φ : ℝ → ℝ) : Step1Veiled.sval M.spec φ true = 2 * φ (-M.d) := by
  simp [Step1Veiled.sval, Fin.sum_univ_two]

theorem sval_false (φ : ℝ → ℝ) : Step1Veiled.sval M.spec φ false = φ (-M.a) + φ (-M.b) := by
  simp [Step1Veiled.sval, Fin.sum_univ_two]

theorem goods_const : ∀ l s x, M.spec.goods l s x = M.g := fun _ _ _ => rfl

theorem not_vSuperior_false : ¬ Step1Veiled.VSuperior (contract M.spec) false true := by
  rw [Step1Veiled.vSuperior_iff_sval]
  rintro ⟨h, -⟩
  have h0 := h (fun z => min z (-M.d)) (chooser_min _)
  rw [M.sval_true, M.sval_false] at h0
  have h1 : min (-M.a) (-M.d) = -M.d := min_eq_right (by linarith [M.a_lt_d])
  have h2 : min (-M.b) (-M.d) = -M.b := min_eq_left (by linarith [M.d_lt_b])
  have h3 : min (-M.d) (-M.d) = -M.d := min_self _
  rw [h1, h2, h3] at h0
  linarith [M.d_lt_b]

theorem not_vSuperior_true (h : M.a + M.b < 2 * M.d) : ¬ Step1Veiled.VSuperior (contract M.spec) true false := by
  rw [Step1Veiled.vSuperior_iff_sval]
  rintro ⟨h0, -⟩
  have h1 := h0 id chooser_id
  rw [M.sval_true, M.sval_false] at h1
  simp only [id] at h1
  linarith

theorem vSuperior_true (h : 2 * M.d ≤ M.a + M.b) : Step1Veiled.VSuperior (contract M.spec) true false := by
  rw [Step1Veiled.vSuperior_iff_sval]
  refine ⟨fun φ hφ => ?_, fun z => min z (-M.d), chooser_min _, ?_⟩
  · rw [M.sval_true, M.sval_false]
    have hc := hφ.2.2 (Set.mem_univ (-M.a)) (Set.mem_univ (-M.b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have hm := hφ.1 (show 1 / 2 * -M.a + 1 / 2 * -M.b ≤ -M.d by linarith)
    linarith
  · rw [M.sval_true, M.sval_false]
    have h1 : min (-M.a) (-M.d) = -M.d := min_eq_right (by linarith [M.a_lt_d])
    have h2 : min (-M.b) (-M.d) = -M.b := min_eq_left (by linarith [M.d_lt_b])
    have h3 : min (-M.d) (-M.d) = -M.d := min_self _
    rw [h1, h2, h3]
    linarith [M.d_lt_b]

theorem bind_split_justified (h : M.a + M.b < 2 * M.d) :
    (∀ l, (contract M.spec).Justified l) ∧ (∀ l, Step1Veiled.VeiledProtects (contract M.spec) l) := by
  have hJ : ∀ l, (contract M.spec).Justified l := by
    intro l
    refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
    rw [← Step1Veiled.vSuperior_iff_superior M.spec M.g M.goods_const] at hs
    cases l <;> cases l'
    · exact Step1Veiled.vSuperior_irrefl _ hs
    · exact M.not_vSuperior_true h hs
    · exact M.not_vSuperior_false hs
    · exact Step1Veiled.vSuperior_irrefl _ hs
  exact ⟨hJ, fun l => Step1Veiled.veiledProtects_of_justified M.spec M.g M.goods_const (hJ l)⟩

theorem J_true (h : 2 * M.d ≤ M.a + M.b) :
    {l | (contract M.spec).Justified l} = ({true} : Set Bool) :=
  General.Cascade.justified_eq_single (fun k _ => General.Cascade.bool_cover true k) (Set.mem_univ _)
    ((Step1Veiled.vSuperior_iff_superior M.spec M.g M.goods_const).1 (M.vSuperior_true h))

theorem floor_all {t : ℝ} (ht0 : t ≤ 0) (htb : t ≤ M.g - M.b) (l : Bool) : Floor (contract M.spec) t l := by
  refine (StepOrder.floor_iff M.spec l t).2 ⟨ht0, fun s x => ?_⟩
  have := M.a_lt_d; have := M.d_lt_b; have := M.a_nonneg
  simp only
  split_ifs <;> linarith

theorem expW (l : Bool) (i : Fin 1) :
    (contract M.spec).expWelfare l (Sum.inr i) = 2 * M.g - (if l = true then 2 * M.d else M.a + M.b) := by
  cases l <;> simp [Fin.sum_univ_two] <;> ring

open Classical in

theorem margin_eq (h : M.a + M.b < 2 * M.d) :
    margin (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ Fin 1)) false true = 1 := by
  rw [margin_single (b₀ := Sum.inr 0) (Finset.mem_univ _)]
  · simp
  · intro b _ hb
    cases b with
    | inl i => simp [Contract.expWelfare]
    | inr i => exact absurd (by rw [Subsingleton.elim i 0]) hb
  · rw [M.expW, M.expW]
    simp only [Bool.false_eq_true, if_false, if_true]
    linarith

theorem bind_order {t : ℝ} (ht0 : t ≤ 0) (htb : t ≤ M.g - M.b) :
    (M.a + M.b < 2 * M.d →
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ Fin 1))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false}) ∧
    (2 * M.d ≤ M.a + M.b →
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ Fin 1))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}) := by
  constructor
  · intro h
    obtain ⟨hJ, -⟩ := M.bind_split_justified h
    rw [cascadeV_univ M.spec M.g M.goods_const t hJ (M.floor_all ht0 htb)]
    refine step6_pair (C := contract M.spec) (l := false) (l' := true) (fun k => by cases k <;> simp) ?_
    rw [M.margin_eq h]
    norm_num
  · intro h
    rw [cascadeV_single M.spec t (M.J_true h)]
    unfold step6
    exact StepOrder.filterOr_singleton _ _

end BindData

end Bind

section Presumption

variable {E : Type*} [Fintype E]

noncomputable def errCost (p a b : ℝ) (f1 f0 : E → ℝ) (δ : E → Bool) : ℝ :=
  ∑ e, (if δ e then (1 - p) * b * f0 e else p * a * f1 e)

open Classical in

noncomputable def bayesRule (q a b : ℝ) (f1 f0 : E → ℝ) : E → Bool :=
  fun e => decide ((1 - q) * b * f0 e ≤ q * a * f1 e)

theorem presume_rebut_le (p a b : ℝ) (f1 f0 : E → ℝ) (δ : E → Bool) :
    errCost p a b f1 f0 (bayesRule p a b f1 f0) ≤ errCost p a b f1 f0 δ := by
  unfold errCost bayesRule
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : (1 - p) * b * f0 e ≤ p * a * f1 e
  · simp only [h, decide_true, if_true]
    cases δ e
    · simp only [Bool.false_eq_true, if_false]; exact h
    · simp
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    cases δ e
    · simp
    · simp only [if_true]; linarith [not_le.1 h]

theorem classPrior_le_otherPrior (p q a b : ℝ) (f1 f0 : E → ℝ) :
    errCost p a b f1 f0 (bayesRule p a b f1 f0) ≤ errCost p a b f1 f0 (bayesRule q a b f1 f0) :=
  presume_rebut_le p a b f1 f0 _

theorem presumption_iff {p a b : ℝ} (hab : 0 < a + b) :
    (1 - p) * b ≤ p * a ↔ b / (a + b) ≤ p := by
  rw [div_le_iff₀ hab]
  constructor <;> intro h <;> linarith

theorem errCost_excuse (p a b : ℝ) (f1 f0 : E → ℝ) (h0 : ∑ e, f0 e = 1) :
    errCost p a b f1 f0 (fun _ => true) = (1 - p) * b := by
  unfold errCost
  simp only [if_true]
  rw [← Finset.mul_sum, h0, mul_one]

theorem errCost_convict (p a b : ℝ) (f1 f0 : E → ℝ) (h1 : ∑ e, f1 e = 1) :
    errCost p a b f1 f0 (fun _ => false) = p * a := by
  unfold errCost
  simp only [Bool.false_eq_true, if_false]
  rw [← Finset.mul_sum, h1, mul_one]

theorem rebut_le_presumption (p a b : ℝ) (f1 f0 : E → ℝ) (h1 : ∑ e, f1 e = 1) (h0 : ∑ e, f0 e = 1) :
    errCost p a b f1 f0 (bayesRule p a b f1 f0) ≤ min ((1 - p) * b) (p * a) := by
  refine le_min ?_ ?_
  · rw [← errCost_excuse p a b f1 f0 h0]; exact presume_rebut_le p a b f1 f0 _
  · rw [← errCost_convict p a b f1 f0 h1]; exact presume_rebut_le p a b f1 f0 _

end Presumption

end NydKrCriminal
end Lex
