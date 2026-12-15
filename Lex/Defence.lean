import Lex.Peace
import Lex.Organs

open Finset Filter

namespace Lex.Defence

variable {W : World} {C : Contract W}

section Civilian

alias civilian_check_superior := Checks.Remedy.superior

theorem military_self_check_void {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  R.same_holder_not_superior h

theorem civilian_incompatible {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (hj : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {oM oC : C.Office} (honly : ∀ o', C.checks l o' oM → o' = oC) :
    ¬ K.Same (holder oC) (holder oM) ∧ holder oC ≠ holder oM :=
  Organs.justified_incompatible hj P honly

theorem armed_checker_not_justified {k t : W.Being} {lA lU : C.Law} (h : Contract.Harms C k t lA lU)
    (hk : W.actor k) (hU : lU ∈ C.feasible) : C.Superior lU lA ∧ ¬ C.Justified lA :=
  ⟨h.superior hk, h.not_justified hk hU⟩

theorem coup_needs {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) (s : C.State)
    (S : Finset (W.Being ⊕ W.Entity)) {F : ℝ} (hF : F ≤ ∑ x ∈ S, C.power l s .force x) :
    F ≤ S.card * κ .force :=
  Peace.pool_needs h s S hF

theorem coup_chance_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (hm : m ≠ 0) : p ^ m ≤ p :=
  pow_le_of_le_one h0 h1 hm

theorem coup_chance_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {m : ℕ} (hm : 2 ≤ m) : p ^ m < p := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : p ^ (k + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
  have e : p ^ (k + 2) = p * p ^ (k + 1) := by ring
  rw [e]
  have hpk : p ^ (k + 1) ≤ p := pow_le_of_le_one h0.le h1.le (by omega)
  nlinarith [mul_le_mul_of_nonneg_left hpk h0.le]

theorem internal_use_not_justified {k t : W.Being} {lI lP : C.Law} (h : Contract.Harms C k t lI lP)
    (hk : W.actor k) (hP : lP ∈ C.feasible) : C.Superior lP lI ∧ ¬ C.Justified lI :=
  ⟨h.superior hk, h.not_justified hk hP⟩

end Civilian

section Deployment

def prior (p aR H D : ℝ) : ℝ := Peace.concur2 p aR H - D

def expost (p θ aR H : ℝ) : ℝ := (1 - p) ^ 2 * aR + p * (1 - p) * θ * aR - p * (1 - p) * θ * H - p ^ 2 * H

theorem expost_sub_solo (p θ aR H : ℝ) :
    expost p θ aR H - Peace.ivalue p aR H = p * (1 - p) * (1 - θ) * (H - aR) := by
  unfold expost Peace.ivalue
  ring

theorem prior_sub_expost (p θ aR H D : ℝ) :
    prior p aR H D - expost p θ aR H = p * (1 - p) * θ * (H - aR) - D := by
  unfold prior expost Peace.concur2
  ring

theorem expost_beats_solo_iff {p θ aR H : ℝ} (h0 : 0 < p) (h1 : p < 1) (hθ : θ < 1) :
    Peace.ivalue p aR H < expost p θ aR H ↔ aR < H := by
  have e := expost_sub_solo p θ aR H
  have hp : 0 < p * (1 - p) * (1 - θ) := mul_pos (mul_pos h0 (by linarith)) (by linarith)
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
  · intro h
    nlinarith [mul_pos hp (sub_pos.2 h)]

theorem prior_beats_expost_iff {p θ aR H D : ℝ} :
    expost p θ aR H < prior p aR H D ↔ D < p * (1 - p) * θ * (H - aR) := by
  have e := prior_sub_expost p θ aR H D
  constructor <;> intro h <;> linarith

theorem immediate_defence_expost {p θ aR H D : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hθ : 0 ≤ θ) (haR : 0 ≤ aR)
    (hD : p * (1 - p) * θ * H ≤ D) : prior p aR H D ≤ expost p θ aR H := by
  have e := prior_sub_expost p θ aR H D
  have : 0 ≤ p * (1 - p) * θ * aR := mul_nonneg (mul_nonneg (mul_nonneg h0 (by linarith)) hθ) haR
  nlinarith

theorem deployment_concurrence {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (hj : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  (Checks.justified_checkedC hj P).2.1 a ha

theorem deployment_two_offices {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.CheckedC holder K l) {a : C.Act} (ha : C.coercive a) {oE oL : C.Office}
    (honly : ∀ o, o ∈ C.needs l a → o = oE ∨ o = oL) : ¬ K.Same (holder oE) (holder oL) :=
  Organs.concurrence_incompatible h ha honly

end Deployment

section Pooled

theorem national_vetoes_coalition {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) {k : ℝ} (hk1 : k ≤ 1) :
    k * ∏ i ∈ S, π i ≤ π j := by
  have hP : 0 ≤ ∏ i ∈ S, π i := Finset.prod_nonneg h0
  calc k * ∏ i ∈ S, π i ≤ 1 * ∏ i ∈ S, π i := mul_le_mul_of_nonneg_right hk1 hP
    _ = ∏ i ∈ S, π i := one_mul _
    _ ≤ π j := Peace.volunteers_less_credible h0 h1 hj

theorem national_vetoes_undeter {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) {k g k' : ℝ} (hk1 : k ≤ 1)
    (hgk : 0 < g + k') (hw : π j < g / (g + k')) : 0 < International.attackGain (k * ∏ i ∈ S, π i) g k' :=
  International.undeterred hgk (lt_of_le_of_lt (national_vetoes_coalition h0 h1 hj hk1) hw)

theorem accession_more_credible {ι : Type*} {S : Finset ι} {π : ι → ℝ} (h0 : ∀ i ∈ S, 0 ≤ π i)
    (h1 : ∀ i ∈ S, π i ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (1 - Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Majority.maj3 p := by
  have hm : Majority.maj3 p < p := Majority.maj3_lt hp0 hp1
  have hle : ∏ i ∈ S, π i ≤ 1 := Finset.prod_le_one₀ h0 h1
  have hpos : 0 ≤ 1 - Majority.maj3 p := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hle hpos]

end Pooled

section Conscription

theorem oi_total {ι : Type*} [DecidableEq ι] {S S' : Finset ι} {c : ι → ℝ} {w0 : ℝ}
    (hS : ∀ i ∈ S, c i ≤ w0) (hS' : ∀ j ∈ S', j ∉ S → w0 ≤ c j) (hcard : S.card = S'.card) :
    ∑ i ∈ S, c i ≤ ∑ j ∈ S', c j := by
  have hIS : S ∩ S' ⊆ S := Finset.inter_subset_left
  have hIS' : S ∩ S' ⊆ S' := Finset.inter_subset_right
  rw [← Finset.sum_sdiff hIS, ← Finset.sum_sdiff hIS']
  have hc1 := Finset.card_sdiff_add_card_eq_card hIS
  have hc2 := Finset.card_sdiff_add_card_eq_card hIS'
  have hcd : (S \ (S ∩ S')).card = (S' \ (S ∩ S')).card := by omega
  have a1 : ∑ i ∈ S \ (S ∩ S'), c i ≤ (S \ (S ∩ S')).card • w0 :=
    Finset.sum_le_card_nsmul _ _ _ fun i hi => hS i (Finset.mem_sdiff.1 hi).1
  have a2 : (S' \ (S ∩ S')).card • w0 ≤ ∑ j ∈ S' \ (S ∩ S'), c j :=
    Finset.card_nsmul_le_sum _ _ _ fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
      exact hS' j h1 fun hjS => h2 (Finset.mem_inter.2 ⟨hjS, h1⟩)
  rw [hcd] at a1
  linarith

theorem oi_each {π w c : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) : π * w - max (w - c) 0 ≤ π * c := by
  rcases le_total c w with h | h
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h h0]

theorem draft_not_justified {lD lP : C.Law} {w V c : W.Being → ℝ} (h : International.SureLoss C lD lP w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b))
    (hP : lP ∈ C.feasible) : ¬ C.Justified lD :=
  fun hj => hj.2 lP hP (h.superior hstrict)

theorem buyout_gains {cd cv x : ℝ} (hv : cv ≤ x) (hd : x ≤ cd) (hlt : cv < cd) :
    0 ≤ cd - x ∧ 0 ≤ x - cv ∧ 0 < (cd - x) + (x - cv) :=
  ⟨by linarith, by linarith, by linarith⟩

theorem buyout_not_justified {lD lB : C.Law} (hB : lB ∈ C.feasible) (hle : ∀ s b, C.welfare lD s b ≤ C.welfare lB s b)
    (hlt : ∃ s b, C.welfare lD s b < C.welfare lB s b) : ¬ C.Justified lD :=
  Contract.not_justified_of_better hB hle hlt

theorem lottery_beats_discretion {k t : W.Being} {lS lF : C.Law} (h : Contract.Harms C k t lS lF)
    (hk : W.actor k) (hF : lF ∈ C.feasible) : C.Superior lF lS ∧ ¬ C.Justified lS :=
  ⟨h.superior hk, h.not_justified hk hF⟩

theorem forceStrike_not_justified {lS lA : C.Law} {pay sol : C.State → W.Being}
    (h : Contract.PairShift C lS lA pay sol) (hA : lA ∈ C.feasible) : C.Superior lA lS ∧ ¬ C.Justified lS :=
  ⟨h.superior, h.not_justified hA⟩

end Conscription

section Objection

theorem sincere_claims_iff {a c m : ℝ} : -(c + m) < -a ↔ a < c + m := by
  constructor <;> intro h <;> linarith

theorem insincere_no_gain {a c : ℝ} (h : c ≤ a) : -a ≤ -(c + 0) := by linarith

theorem only_sincere_claim {a c m : ℝ} (hca : c ≤ a) (h : -(c + m) < -a) : 0 < m := by linarith

theorem objection_superior {lN lE : C.Law} {sub obj : C.State → W.Being}
    (h : Contract.PairShift C lN lE sub obj) (hE : lE ∈ C.feasible) : C.Superior lE lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hE⟩

end Objection

section Resistance

def rvalue (μ R q ρ P : ℝ) : ℝ := μ * R - (1 - μ) * q * ρ * P

theorem lastResort_ge_broad {μ R q ρ P : ℝ} (hρ : ρ ≤ 1) (hμ : μ ≤ 1) (hq : 0 ≤ q) (hP : 0 ≤ P) :
    rvalue μ R q 1 P ≤ rvalue μ R q ρ P := by
  unfold rvalue
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hμ) hq) (sub_nonneg.2 hρ)) hP]

theorem resistance_pays_iff {μ R q ρ P : ℝ} : 0 < rvalue μ R q ρ P ↔ (1 - μ) * q * ρ * P < μ * R := by
  unfold rvalue
  constructor <;> intro h <;> linarith

theorem reviewed_pays {μ R q P : ℝ} (h : 0 < μ * R) : 0 < rvalue μ R q 0 P := by
  unfold rvalue
  simpa using h

theorem no_capture_no_gain {R q ρ P : ℝ} (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hP : 0 ≤ P) : rvalue 0 R q ρ P ≤ 0 := by
  unfold rvalue
  have : 0 ≤ q * ρ * P := mul_nonneg (mul_nonneg hq hρ) hP
  nlinarith

structure LastResort (C : Contract W) (lN lR : C.Law) (captured : C.State → Prop) (u v : C.State → W.Being) :
    Prop where
  ne : ∀ s, u s ≠ v s
  alike : ∀ s, C.chance (u s) = C.chance (v s)
  inside : ∀ s, captured s → C.welfare lN s (v s) ≤ C.welfare lR s (u s) ∧
    C.welfare lN s (v s) ≤ C.welfare lR s (v s) ∧
    C.welfare lN s (u s) + C.welfare lN s (v s) ≤ C.welfare lR s (u s) + C.welfare lR s (v s)
  others : ∀ s, captured s → ∀ b, b ≠ u s → b ≠ v s → C.welfare lN s b ≤ C.welfare lR s b
  outside : ∀ s b, ¬ captured s → C.welfare lR s b = C.welfare lN s b
  saves : ∃ s, captured s ∧ (C.welfare lN s (u s) + C.welfare lN s (v s) <
    C.welfare lR s (u s) + C.welfare lR s (v s) ∨ ∃ b, b ≠ u s ∧ b ≠ v s ∧ C.welfare lN s b < C.welfare lR s b)

theorem LastResort.toPairShift {lN lR : C.Law} {captured : C.State → Prop} {u v : C.State → W.Being}
    (h : LastResort C lN lR captured u v) : Contract.PairShift C lN lR u v := by
  classical
  refine ⟨h.ne, h.alike, fun s => ?_, fun s b hu hv => ?_, ?_⟩
  · by_cases hc : captured s
    · exact Or.inr (h.inside s hc)
    · exact Or.inl ⟨(h.outside s _ hc).ge, (h.outside s _ hc).ge⟩
  · by_cases hc : captured s
    · exact h.others s hc b hu hv
    · exact (h.outside s b hc).ge
  · obtain ⟨s, -, hs⟩ := h.saves
    exact ⟨s, hs⟩

theorem resistance_superior {lN lR : C.Law} {captured : C.State → Prop} {u v : C.State → W.Being}
    (h : LastResort C lN lR captured u v) (hR : lR ∈ C.feasible) : C.Superior lR lN ∧ ¬ C.Justified lN :=
  ⟨h.toPairShift.superior, h.toPairShift.not_justified hR⟩

theorem broad_right_not_justified {k t : W.Being} {lG lR : C.Law} (h : Contract.Harms C k t lG lR)
    (hk : W.actor k) (hR : lR ∈ C.feasible) : C.Superior lR lG ∧ ¬ C.Justified lG :=
  ⟨h.superior hk, h.not_justified hk hR⟩

end Resistance

namespace Models

open Worlds.Tab3

def wA (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 1 ∧ b = 2 then -3 else -1

theorem wA_le (l : Bool) (s b : Fin 3) : wA l s b ≤ 0 := by
  unfold wA; split_ifs <;> norm_num

theorem armed_model :
    Contract.Harms (mk3 Bool wA wA_le) 1 2 false true ∧ ¬ (mk3 Bool wA wA_le).Justified false ∧
      (mk3 Bool wA wA_le).Justified true := by
  have h : Contract.Harms (mk3 Bool wA wA_le) 1 2 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wA]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wA]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wA]
  refine ⟨h, h.not_justified trivial (Set.mem_univ _), justified_bool (φ := id) chooser_id ?_⟩
  norm_num [Fin.sum_univ_three, wA]

def cC (b : Fin 3) : ℝ := if b = 0 then 1 else if b = 1 then 2 else 3

noncomputable def wC (l : Bool) (s b : Fin 3) : ℝ :=
  if l = true then (if b = 0 then 0 else -1 / 2) else (if b = s then -cC b else 0)

theorem wC_le (l : Bool) (s b : Fin 3) : wC l s b ≤ 0 := by
  unfold wC cC; split_ifs <;> norm_num

theorem draft_model :
    International.SureLoss (mk3 Bool wC wC_le) false true (fun _ => 0) cC
      (fun b => if b = 0 then 0 else 1 / 2) ∧ ¬ (mk3 Bool wC wC_le).Justified false := by
  have h : International.SureLoss (mk3 Bool wC wC_le) false true (fun _ => 0) cC
      (fun b => if b = 0 then 0 else 1 / 2) := by
    refine ⟨fun s b => ?_, fun b => by unfold cC; split_ifs <;> norm_num, fun s b => ?_, fun b => ?_, fun b => ?_⟩
    · rw [welfare_mk3]
      unfold wC
      by_cases e : b = s
      · right; simp [e]
      · left; simp [e]
    · rw [welfare_mk3]
      fin_cases b <;> simp (config := {decide := true}) [wC] <;> norm_num
    · fin_cases b <;> simp (config := {decide := true}) [cC] <;> norm_num
    · show ∑ s : Fin 3, 1 * -(-wC false s b) ≤ ∑ s : Fin 3, 1 * (0 - (if b = 0 then 0 else 1 / 2))
      fin_cases b <;> simp (config := {decide := true}) [wC, cC] <;> norm_num
  refine ⟨h, draft_not_justified h ⟨1, ?_⟩ (Set.mem_univ _)⟩
  show ∑ s : Fin 3, 1 * -(-wC false s 1) < ∑ s : Fin 3, 1 * (0 - (if (1 : Fin 3) = 0 then 0 else 1 / 2))
  simp (config := {decide := true}) [wC, cC]
  norm_num

noncomputable def wO (l : Bool) (_s b : Fin 3) : ℝ :=
  if l = true then (if b = 1 then -1 else if b = 2 then -3 / 2 else 0) else (if b = 2 then -3 else 0)

theorem wO_le (l : Bool) (s b : Fin 3) : wO l s b ≤ 0 := by
  unfold wO; split_ifs <;> norm_num

theorem objection_model :
    Contract.PairShift (mk3 Bool wO wO_le) false true (fun _ => 1) (fun _ => 2) ∧
      ¬ (mk3 Bool wO wO_le).Justified false := by
  have h : Contract.PairShift (mk3 Bool wO wO_le) false true (fun _ => 1) (fun _ => 2) := by
    refine ⟨fun s => by decide, fun s => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_, ⟨0, Or.inl ?_⟩⟩
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      norm_num [wO]
    · rw [welfare_mk3, welfare_mk3]
      simp [wO, h1, h2]
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      norm_num [wO]
  exact ⟨h, (objection_superior h (Set.mem_univ _)).2⟩

def wR (l s b : Fin 3) : ℝ :=
  if s = 0 then (if l = 0 then (if b = 0 then -1 else -3) else (if b = 0 then -2 else -1))
  else if l = 2 ∧ s = 1 ∧ b = 2 then -5 else -1

theorem wR_le (l s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; split_ifs <;> norm_num

theorem resistance_model :
    LastResort (mk3 (Fin 3) wR wR_le) 0 1 (fun s => s = 0) (fun s => s) (fun s => s + 1) ∧
      Contract.Harms (mk3 (Fin 3) wR wR_le) 1 2 2 1 ∧ (mk3 (Fin 3) wR wR_le).Justified 1 ∧
      ¬ (mk3 (Fin 3) wR wR_le).Justified 0 ∧ ¬ (mk3 (Fin 3) wR wR_le).Justified 2 := by
  have hL : LastResort (mk3 (Fin 3) wR wR_le) 0 1 (fun s => s = 0) (fun s => s) (fun s => s + 1) := by
    refine ⟨fun s => ?_, fun s => rfl, fun s hs => ?_, fun s hs b h1 h2 => ?_, fun s b hs => ?_, ⟨0, rfl, Or.inl ?_⟩⟩
    · fin_cases s <;> decide
    · subst hs
      norm_num [wR]
    · subst hs
      rw [welfare_mk3, welfare_mk3]
      fin_cases b <;> simp_all [wR]
    · rw [welfare_mk3, welfare_mk3]
      fin_cases s <;> fin_cases b <;> simp_all [wR]
    · norm_num [wR]
  have hH : Contract.Harms (mk3 (Fin 3) wR wR_le) 1 2 2 1 := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wR]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wR]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wR]
  have s10 := (resistance_superior hL (Set.mem_univ _)).1
  have s12 := hH.superior trivial
  refine ⟨hL, hH, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, (resistance_superior hL (Set.mem_univ _)).2,
    hH.not_justified trivial (Set.mem_univ _)⟩
  fin_cases l'
  · exact Contract.superior_asymm s10 hs
  · exact Contract.superior_irrefl _ hs
  · exact Contract.superior_asymm s12 hs

def wR' (l : Bool) (s b : Fin 3) : ℝ := if l = true then wR 2 s b else wR 0 s b

theorem wR'_le (l : Bool) (s b : Fin 3) : wR' l s b ≤ 0 := by
  unfold wR'; split_ifs <;> exact wR_le _ _ _

theorem review_needed : (mk3 Bool wR' wR'_le).Justified false := by
  refine justified_bool (φ := id) chooser_id ?_
  norm_num [Fin.sum_univ_three, wR', wR]

end Models

@[deprecated (since := "2026-12-11")] alias Draft := International.SureLoss
@[deprecated (since := "2026-12-11")] alias Draft.expect_le := International.SureLoss.expect_le
@[deprecated (since := "2026-12-11")] alias Draft.prefers := International.SureLoss.prefers
@[deprecated (since := "2026-12-11")] alias Draft.superior := International.SureLoss.superior

end Lex.Defence
