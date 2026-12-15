import Lex.Checks
import Lex.WeightedVoting
import Lex.Worlds

open Finset

namespace Lex.Organs

variable {W : World} {C : Contract W}

open Checks (Chamber mass_mono)

theorem separation_sub (hE : C.EqualBadChance) {holder : C.Office → W.Being} {l l₁ l₂ : C.Law} (R₁ : Chamber C holder l l₁)
    (R₂ : Chamber C holder l l₂) (ha : W.actor (holder R₁.acting)) (hc₁ : W.actor (holder R₁.checking))
    (hc₂ : W.actor (holder R₂.checking)) (hact : R₂.acting = R₁.acting)
    (hH : R₂.harmMass = R₁.harmMass) (hL : R₂.lostMass = R₁.lostMass) (hD : R₂.delayMass = R₁.delayMass) :
    ∀ᶠ T in Filter.atTop, C.value T id l₁ - C.value T id l₂ =
      (Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₂.checking)) -
        Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₁.checking))) *
        (R₁.harmMass - R₁.lostMass) := by
  have ha₂ : W.actor (holder R₂.acting) := hact ▸ ha
  filter_upwards [R₁.eventually_affected, R₂.eventually_affected] with T h1 h2
  have e1 := R₁.value_id_sub hE ha hc₁ h1
  have e2 := R₂.value_id_sub hE ha₂ hc₂ h2
  rw [Checks.Remedy.mass_stops] at e1 e2
  rw [hact, hH, hL, hD] at e2
  have : C.value T id l₁ - C.value T id l₂ = (C.value T id l₁ - C.value T id l) -
      (C.value T id l₂ - C.value T id l) := by ring
  rw [this, e1, e2]
  ring

theorem separation_better (hE : C.EqualBadChance) {holder : C.Office → W.Being} {l l₁ l₂ : C.Law} (R₁ : Chamber C holder l l₁)
    (R₂ : Chamber C holder l l₂) (ha : W.actor (holder R₁.acting)) (hc₁ : W.actor (holder R₁.checking))
    (hc₂ : W.actor (holder R₂.checking)) (hact : R₂.acting = R₁.acting)
    (hH : R₂.harmMass = R₁.harmMass) (hL : R₂.lostMass = R₁.lostMass) (hD : R₂.delayMass = R₁.delayMass)
    (hq : Checks.jointBad C (holder R₁.acting) (holder R₁.checking) ≤
      Checks.jointBad C (holder R₁.acting) (holder R₂.checking))
    (hstakes : R₁.lostMass ≤ R₁.harmMass) :
    ∀ᶠ T in Filter.atTop, C.value T id l₂ ≤ C.value T id l₁ := by
  have hZ := Checks.total_pos (C := C) ha
  filter_upwards [separation_sub hE R₁ R₂ ha hc₁ hc₂ hact hH hL hD] with T hT
  unfold Checks.jointBad at hq
  rw [div_le_div_iff_of_pos_right hZ] at hq
  nlinarith

theorem fusion_better (hE : C.EqualBadChance) {holder : C.Office → W.Being} {l l₁ l₂ : C.Law} (R₁ : Chamber C holder l l₁)
    (R₂ : Chamber C holder l l₂) (ha : W.actor (holder R₁.acting)) (hc₁ : W.actor (holder R₁.checking))
    (hc₂ : W.actor (holder R₂.checking)) (hact : R₂.acting = R₁.acting)
    (hH : R₂.harmMass = R₁.harmMass) (hL : R₂.lostMass = R₁.lostMass) (hD : R₂.delayMass = R₁.delayMass)
    (hq : Checks.jointBad C (holder R₁.acting) (holder R₁.checking) ≤
      Checks.jointBad C (holder R₁.acting) (holder R₂.checking))
    (hstakes : R₁.harmMass ≤ R₁.lostMass) :
    ∀ᶠ T in Filter.atTop, C.value T id l₁ ≤ C.value T id l₂ := by
  have hZ := Checks.total_pos (C := C) ha
  filter_upwards [separation_sub hE R₁ R₂ ha hc₁ hc₂ hact hH hL hD] with T hT
  unfold Checks.jointBad at hq
  rw [div_le_div_iff_of_pos_right hZ] at hq
  nlinarith

theorem incompatible {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.CheckedC holder K l) {oE oL : C.Office} (honly : ∀ o', C.checks l o' oE → o' = oL) :
    ¬ K.Same (holder oL) (holder oE) ∧ holder oL ≠ holder oE := by
  obtain ⟨o', hs, hc⟩ := h.1 oE
  rw [honly o' hc] at hs
  exact ⟨hs, K.ne_of_not_same hs⟩

theorem justified_incompatible {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (hj : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {oE oL : C.Office} (honly : ∀ o', C.checks l o' oE → o' = oL) :
    ¬ K.Same (holder oL) (holder oE) ∧ holder oL ≠ holder oE :=
  incompatible (Checks.justified_checkedC hj P) honly

theorem concurrence_incompatible {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.CheckedC holder K l) {a : C.Act} (ha : C.coercive a) {o₁ o₂ : C.Office}
    (honly : ∀ o, o ∈ C.needs l a → o = o₁ ∨ o = o₂) :
    ¬ K.Same (holder o₁) (holder o₂) := by
  obtain ⟨o, o', hs, h1, h2⟩ := h.2.1 a ha
  intro hsame
  rcases honly o h1 with rfl | rfl <;> rcases honly o' h2 with rfl | rfl
  · exact hs (K.same_refl _)
  · exact hs hsame
  · exact hs (K.same_symm hsame)
  · exact hs (K.same_refl _)

def Passes (Q present yes : ℕ) : Prop := Q ≤ present ∧ yes ≤ present ∧ present < 2 * yes

theorem bloc_carries_iff {n Q k : ℕ} (hk : k ≤ n) (hQ : Q ≤ n) :
    (∃ present, present ≤ n ∧ Passes Q present k) ↔ Q < 2 * k := by
  constructor
  · rintro ⟨present, -, h1, -, h3⟩
    omega
  · intro h
    exact ⟨max Q k, by omega, by unfold Passes; omega⟩

theorem full_attendance {n Q k : ℕ} (h : Passes Q n k) : n < 2 * k := h.2.2

theorem quorum_mono {n Q Q' k : ℕ} (hQQ' : Q ≤ Q') (h : ∃ present, present ≤ n ∧ Passes Q' present k) :
    ∃ present, present ≤ n ∧ Passes Q present k := by
  obtain ⟨present, hp, h1, h2, h3⟩ := h
  exact ⟨present, hp, by omega, h2, h3⟩

theorem smallest_bloc (Q : ℕ) : Q < 2 * (Q / 2 + 1) ∧ ¬ Q < 2 * (Q / 2) := by omega

theorem quorums_meet {n Q : ℕ} (hQ : n < 2 * Q) {A B : Finset ℕ} (hA : A ⊆ Finset.range n)
    (hB : B ⊆ Finset.range n) (hAQ : Q ≤ A.card) (hBQ : Q ≤ B.card) : (A ∩ B).Nonempty := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ n := (Finset.card_le_card (Finset.union_subset hA hB)).trans (by simp)
  rw [← Finset.card_pos]
  omega

theorem quorums_split {n Q : ℕ} (hQ : 2 * Q ≤ n) :
    ∃ A B : Finset ℕ, A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧ A.card = Q ∧ B.card = Q ∧ Disjoint A B := by
  refine ⟨Finset.range Q, Finset.Ico Q (2 * Q), fun x hx => ?_, fun x hx => ?_, by simp, by simp; omega, ?_⟩
  · simp only [Finset.mem_range] at hx ⊢; omega
  · simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'
    omega

theorem bad_bloc_anti {n Q Q' : ℕ} (nBad : C.State → ℕ) (hQQ' : Q ≤ Q') :
    Checks.mass C (fun s => ∃ present, present ≤ n ∧ Passes Q' present (nBad s)) ≤
      Checks.mass C (fun s => ∃ present, present ≤ n ∧ Passes Q present (nBad s)) :=
  mass_mono fun _ h => quorum_mono hQQ' h

noncomputable def detect (δ : ℝ) (m : ℕ) : ℝ := 1 - (1 - δ) ^ m

theorem detect_zero (δ : ℝ) : detect δ 0 = 0 := by simp [detect]

theorem detect_mono {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Monotone (detect δ) := fun m m' h => by
  unfold detect
  have := pow_le_pow_of_le_one (by linarith : (0 : ℝ) ≤ 1 - δ) (by linarith) h
  linarith

theorem detect_strictMono {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : StrictMono (detect δ) := fun m m' h => by
  unfold detect
  have := pow_lt_pow_right_of_lt_one₀ (by linarith : (0 : ℝ) < 1 - δ) (by linarith) h
  linarith

theorem detect_tendsto {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Filter.Tendsto (detect δ) Filter.atTop (nhds 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - δ) (by linarith)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  change Filter.Tendsto (fun m => 1 - (1 - δ) ^ m) Filter.atTop (nhds 1)
  simpa using this

theorem prevented_mono {δ p H : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) {m m' : ℕ}
    (h : m ≤ m') : p * detect δ m * H ≤ p * detect δ m' * H :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (detect_mono h0 h1 h) hp) hH

open Classical in

structure Threatened (C : Contract W) (lN lI : C.Law) where
  member : W.Being
  exec : W.Being
  member_actor : W.actor member
  member_selfish : ∀ s, C.selfish s member
  veto : C.Action
  approve : C.Action
  veto_ne : veto ≠ approve
  twoN : ∀ s, C.act lN s member = veto ∨ C.act lN s member = approve
  twoI : ∀ s, C.act lI s member = veto ∨ C.act lI s member = approve
  harm : W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  punish : ℝ
  punish_nonneg : 0 ≤ punish
  base : C.State → W.Being → ℝ
  welfare_N : ∀ s b, C.welfare lN s b = base s b -
    (if C.bad s exec ∧ C.act lN s member = approve then harm b else 0) -
    (if C.bad s exec ∧ C.act lN s member = veto ∧ b = member then punish else 0)
  welfare_I : ∀ s b, C.welfare lI s b = base s b -
    (if C.bad s exec ∧ C.act lI s member = approve then harm b else 0)
  threat : ∀ s, C.bad s exec → C.payoffIf lN s member veto < C.payoffIf lN s member approve
  free : ∀ s, C.bad s exec → ¬ C.bad s member → C.payoffIf lI s member approve < C.payoffIf lI s member veto

namespace Threatened

variable {lN lI : C.Law} (R : Threatened C lN lI)
include R

theorem approves {s : C.State} (he : C.bad s R.exec) : C.act lN s R.member = R.approve :=
  (R.twoN s).resolve_left (Contract.act_ne_of_lt R.member_actor (R.member_selfish s) (R.threat s he))

theorem vetoes {s : C.State} (he : C.bad s R.exec) (hm : ¬ C.bad s R.member) : C.act lI s R.member = R.veto :=
  (R.twoI s).resolve_right (Contract.act_ne_of_lt R.member_actor (R.member_selfish s) (R.free s he hm))

theorem check_void {s : C.State} (he : C.bad s R.exec) (b : W.Being) :
    C.welfare lN s b = R.base s b - R.harm b := by
  rw [R.welfare_N, ite_eq_left ⟨he, R.approves he⟩, ite_eq_right]
  · ring
  · rintro ⟨-, hv, -⟩
    exact R.veto_ne (hv.symm.trans (R.approves he))

theorem le (s : C.State) (b : W.Being) : C.welfare lN s b ≤ C.welfare lI s b := by
  by_cases he : C.bad s R.exec
  · rw [R.check_void he, R.welfare_I]
    have := R.harm_nonneg b
    split_ifs <;> linarith
  · rw [R.welfare_N, R.welfare_I, ite_eq_right (fun h => he h.1), ite_eq_right (fun h => he h.1),
      ite_eq_right (fun h => he h.1)]
    simp

theorem superior (hs : ∃ s b, C.bad s R.exec ∧ ¬ C.bad s R.member ∧ 0 < R.harm b) : C.Superior lI lN := by
  obtain ⟨s, b, he, hm, hh⟩ := hs
  refine Contract.superior_of_paretoBetter ⟨R.le, s, b, ?_⟩
  rw [R.check_void he, R.welfare_I, ite_eq_right (fun h => R.veto_ne ((R.vetoes he hm).symm.trans h.2))]
  linarith

theorem not_justified (hI : lI ∈ C.feasible) (hs : ∃ s b, C.bad s R.exec ∧ ¬ C.bad s R.member ∧ 0 < R.harm b) :
    ¬ C.Justified lN :=
  fun hj => hj.2 lI hI (R.superior hs)

end Threatened

open Classical in

structure Shielded (C : Contract W) (lV lF : C.Law) where
  member : W.Being
  member_actor : W.actor member
  member_selfish : ∀ s, C.selfish s member
  crime : C.Action
  abstain : C.Action
  crime_ne : crime ≠ abstain
  twoV : ∀ s, C.act lV s member = crime ∨ C.act lV s member = abstain
  harm : W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  sanction : ℝ
  base : C.State → W.Being → ℝ
  welfare_V : ∀ s b, C.welfare lV s b = base s b - (if C.act lV s member = crime then harm b else 0) -
    (if C.act lV s member = crime ∧ b = member then sanction else 0)
  welfare_F : ∀ s b, C.welfare lF s b = base s b - (if C.act lF s member = crime then harm b else 0)
  deter : ∀ s, C.payoffIf lV s member crime < C.payoffIf lV s member abstain

namespace Shielded

variable {lV lF : C.Law} (R : Shielded C lV lF)
include R

theorem abstains (s : C.State) : C.act lV s R.member = R.abstain :=
  (R.twoV s).resolve_left (Contract.act_ne_of_lt R.member_actor (R.member_selfish s) (R.deter s))

theorem le (s : C.State) (b : W.Being) : C.welfare lF s b ≤ C.welfare lV s b := by
  have h := R.abstains s
  have h1 : ¬ (C.act lV s R.member = R.crime) := fun e => R.crime_ne (e.symm.trans h)
  have h2 : ¬ (C.act lV s R.member = R.crime ∧ b = R.member) := fun e => h1 e.1
  rw [R.welfare_V, R.welfare_F, ite_eq_right h1, ite_eq_right h2]
  have := R.harm_nonneg b
  split_ifs <;> linarith

theorem superior (htempt : ∃ s, C.payoffIf lF s R.member R.abstain < C.payoffIf lF s R.member R.crime ∧
      (C.act lF s R.member = R.crime ∨ C.act lF s R.member = R.abstain))
    (hharm : ∃ b, 0 < R.harm b) : C.Superior lV lF := by
  obtain ⟨s, hp, htwo⟩ := htempt
  obtain ⟨b, hb⟩ := hharm
  have hc : C.act lF s R.member = R.crime :=
    htwo.resolve_right (Contract.act_ne_of_lt R.member_actor (R.member_selfish s) hp)
  refine Contract.superior_of_paretoBetter ⟨R.le, s, b, ?_⟩
  have h := R.abstains s
  have h1 : ¬ (C.act lV s R.member = R.crime) := fun e => R.crime_ne (e.symm.trans h)
  have h2 : ¬ (C.act lV s R.member = R.crime ∧ b = R.member) := fun e => h1 e.1
  rw [R.welfare_V, R.welfare_F, ite_eq_left hc, ite_eq_right h1, ite_eq_right h2]
  linarith

end Shielded

theorem votes_only {lN lI lF : C.Law} (R : Threatened C lN lI) (S : Shielded C lI lF)
    (hs : ∃ s b, C.bad s R.exec ∧ ¬ C.bad s R.member ∧ 0 < R.harm b)
    (htempt : ∃ s, C.payoffIf lF s S.member S.abstain < C.payoffIf lF s S.member S.crime ∧
      (C.act lF s S.member = S.crime ∨ C.act lF s S.member = S.abstain))
    (hharm : ∃ b, 0 < S.harm b) (hI : lI ∈ C.feasible) :
    C.Superior lI lN ∧ C.Superior lI lF ∧ ¬ C.Justified lN ∧ ¬ C.Justified lF :=
  ⟨R.superior hs, S.superior htempt hharm, R.not_justified hI hs,
    fun hj => hj.2 lI hI (S.superior htempt hharm)⟩

open Classical in

structure NoConfidence (C : Contract W) (lC lD : C.Law) where
  remove : C.State → Prop
  named : C.State → Prop
  vacuum : W.Being → ℝ
  vacuum_nonneg : ∀ b, 0 ≤ vacuum b
  kept : C.State → W.Being → ℝ
  after : C.State → W.Being → ℝ
  welfare_C : ∀ s b, C.welfare lC s b = if remove s ∧ named s then after s b else kept s b
  welfare_D : ∀ s b, C.welfare lD s b = if remove s then after s b - vacuum b else kept s b

namespace NoConfidence

variable {lC lD : C.Law} (R : NoConfidence C lC lD)
include R

theorem le (hready : ∀ s, R.remove s → R.named s) (s : C.State) (b : W.Being) :
    C.welfare lD s b ≤ C.welfare lC s b := by
  rw [R.welfare_C, R.welfare_D]
  by_cases h : R.remove s
  · rw [ite_eq_left h, ite_eq_left ⟨h, hready s h⟩]
    linarith [R.vacuum_nonneg b]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]

theorem superior (hready : ∀ s, R.remove s → R.named s) (hv : ∃ s b, R.remove s ∧ 0 < R.vacuum b) :
    C.Superior lC lD := by
  obtain ⟨s, b, hs, hb⟩ := hv
  refine Contract.superior_of_paretoBetter ⟨R.le hready, s, b, ?_⟩
  rw [R.welfare_C, R.welfare_D, ite_eq_left hs, ite_eq_left ⟨hs, hready s hs⟩]
  linarith

theorem not_justified (hC : lC ∈ C.feasible) (hready : ∀ s, R.remove s → R.named s)
    (hv : ∃ s b, R.remove s ∧ 0 < R.vacuum b) : ¬ C.Justified lD :=
  fun hj => hj.2 lC hC (R.superior hready hv)

theorem negative_majority {s : C.State} (hr : R.remove s) (hn : ¬ R.named s) (b : W.Being) :
    C.welfare lD s b - C.welfare lC s b = R.after s b - R.vacuum b - R.kept s b := by
  rw [R.welfare_C, R.welfare_D, ite_eq_left hr, ite_eq_right (fun h => hn h.2)]

end NoConfidence

open Classical in

structure Succession (C : Contract W) (lF lA : C.Law) where
  decider : W.Being
  affected : Finset W.Being
  harm : W.Being → ℝ
  gain : W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  gain_nonneg : ∀ b, 0 ≤ gain b
  harm_out : ∀ b, b ∉ affected → harm b = 0
  gain_out : ∀ b, b ∉ affected → gain b = 0
  base : C.State → W.Being → ℝ
  welfare_F : ∀ s b, C.welfare lF s b = base s b
  welfare_A : ∀ s b, C.welfare lA s b = base s b + (if C.bad s decider then - harm b else gain b)

namespace Succession

variable {lF lA : C.Law} (R : Succession C lF lA)
include R

open Classical in

theorem value_id_sub {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    C.value T id lF - C.value T id lA =
      Checks.mass C (C.bad · R.decider) * (∑ b ∈ R.affected, C.chance b * R.harm b) -
        Checks.mass C (fun s => ¬ C.bad s R.decider) * (∑ b ∈ R.affected, C.chance b * R.gain b) := by
  unfold Contract.value Checks.mass
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  have hz : ∀ b ∈ W.upto T, b ∉ R.affected →
      C.prob s * C.chance b * id (C.welfare lF s b) - C.prob s * C.chance b * id (C.welfare lA s b) = 0 := by
    intro b _ hb
    rw [R.welfare_F, R.welfare_A, R.harm_out b hb, R.gain_out b hb]
    simp
  rw [← Finset.sum_subset hT hz]
  by_cases h : C.bad s R.decider
  · rw [ite_eq_left h, ite_eq_right (not_not.2 h), zero_mul, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [R.welfare_F, R.welfare_A, ite_eq_left h]
    simp only [id]
    ring
  · rw [ite_eq_right h, ite_eq_left h, zero_mul, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [R.welfare_F, R.welfare_A, ite_eq_right h]
    simp only [id]
    ring

theorem superior (hg : ∀ b, R.gain b = 0) (hs : ∃ s b, C.bad s R.decider ∧ 0 < R.harm b) : C.Superior lF lA := by
  obtain ⟨s, b, hs, hb⟩ := hs
  refine Contract.superior_of_paretoBetter ⟨fun s' b' => ?_, s, b, ?_⟩
  · rw [R.welfare_F, R.welfare_A]
    split_ifs
    · linarith [R.harm_nonneg b']
    · rw [hg]; linarith
  · rw [R.welfare_F, R.welfare_A, ite_eq_left hs]
    linarith

theorem util_fixed_better (h : Checks.mass C (fun s => ¬ C.bad s R.decider) * (∑ b ∈ R.affected, C.chance b * R.gain b) <
      Checks.mass C (C.bad · R.decider) * (∑ b ∈ R.affected, C.chance b * R.harm b)) :
    ∀ᶠ T in Filter.atTop, C.value T id lA < C.value T id lF := by
  refine Filter.eventually_atTop.2 ⟨R.affected.sup W.gen, fun T hT => ?_⟩
  have := R.value_id_sub fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  linarith

end Succession

open Classical in

structure FormCheck (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) where
  acting : C.Office
  checking : C.Office
  harm : W.Being → ℝ
  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  defect : C.State → Prop
  welfare_eq : ∀ s b, C.welfare l' s b = C.welfare l s b +
    (if C.bad s (holder acting) ∧ ¬ C.bad s (holder checking) ∧ defect s then harm b else 0) - cost s b

theorem FormCheck.not_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : FormCheck C holder l l')
    (hforms : ∀ s, C.bad s (holder R.acting) → ¬ R.defect s) : C.Prefers l l' ∧ ¬ C.Superior l' l := by
  have h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b := fun s b => by
    rw [R.welfare_eq, ite_eq_right (fun h => hforms s h.1 h.2.2)]
    linarith [R.cost_nonneg s b]
  exact ⟨Contract.prefers_of_le h, Contract.not_superior_of_le h⟩

open Classical in

structure Delegation (C : Contract W) (lS lB lD : C.Law) where
  agent : W.Being
  affected : Finset W.Being
  ideal : C.State → ℝ
  lo : ℝ
  hi : ℝ
  extra : ℝ
  x0 : ℝ
  extra_nonneg : 0 ≤ extra
  ideal_le : ∀ s, ideal s ≤ hi
  k : W.Being → ℝ
  k_nonneg : ∀ b, 0 ≤ k b
  k_out : ∀ b, b ∉ affected → k b = 0
  base : C.State → W.Being → ℝ
  welfare_S : ∀ s b, C.welfare lS s b = base s b - k b * |x0 - ideal s|
  welfare_B : ∀ s b, C.welfare lB s b = base s b - (if C.bad s agent then k b * (hi - ideal s) else 0)
  welfare_D : ∀ s b, C.welfare lD s b = base s b - (if C.bad s agent then k b * (hi + extra - ideal s) else 0)

namespace Delegation

variable {lS lB lD : C.Law} (R : Delegation C lS lB lD)
include R

theorem bounded_le (s : C.State) (b : W.Being) : C.welfare lD s b ≤ C.welfare lB s b := by
  rw [R.welfare_B, R.welfare_D]
  split_ifs
  · nlinarith [R.k_nonneg b, R.extra_nonneg]
  · exact le_rfl

theorem bounded_superior (hx : 0 < R.extra) (hs : ∃ s b, C.bad s R.agent ∧ 0 < R.k b) : C.Superior lB lD := by
  obtain ⟨s, b, hs, hb⟩ := hs
  refine Contract.superior_of_paretoBetter ⟨R.bounded_le, s, b, ?_⟩
  rw [R.welfare_B, R.welfare_D, ite_eq_left hs, ite_eq_left hs]
  nlinarith

theorem open_not_justified (hB : lB ∈ C.feasible) (hx : 0 < R.extra) (hs : ∃ s b, C.bad s R.agent ∧ 0 < R.k b) :
    ¬ C.Justified lD :=
  fun hj => hj.2 lB hB (R.bounded_superior hx hs)

noncomputable def kMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.k b

open Classical in

theorem value_id_sub {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    C.value T id lB - C.value T id lS = R.kMass * ∑ s ∈ C.states,
      C.prob s * (|R.x0 - R.ideal s| - if C.bad s R.agent then R.hi - R.ideal s else 0) := by
  unfold Contract.value kMass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  have hz : ∀ b ∈ W.upto T, b ∉ R.affected →
      C.prob s * C.chance b * id (C.welfare lB s b) - C.prob s * C.chance b * id (C.welfare lS s b) = 0 := by
    intro b _ hb
    rw [R.welfare_B, R.welfare_S, R.k_out b hb]
    simp
  rw [← Finset.sum_subset hT hz, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [R.welfare_B, R.welfare_S]
  split_ifs <;> simp only [id] <;> ring

end Delegation

theorem no_core_endless {α : Type*} (M : α → α → Prop) (h : ∀ x, ∃ y, M y x) (x0 : α) :
    ∃ f : ℕ → α, f 0 = x0 ∧ ∀ n, M (f (n + 1)) (f n) := by
  choose g hg using h
  refine ⟨fun n => g^[n] x0, rfl, fun n => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hg _

theorem no_core_cycle {α : Type*} [Finite α] (M : α → α → Prop) (h : ∀ x, ∃ y, M y x) (x0 : α) :
    ∃ f : ℕ → α, f 0 = x0 ∧ (∀ n, M (f (n + 1)) (f n)) ∧ ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨f, h0, hf⟩ := no_core_endless M h x0
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases hij.lt_or_gt with hlt | hlt
  · exact ⟨f, h0, hf, i, j, hlt, he⟩
  · exact ⟨f, h0, hf, j, i, hlt, he.symm⟩

def mcK : Fin 3 → Fin 4 → ℤ := ![![3, 2, 0, 1], ![0, 3, 1, 2], ![1, 0, 2, 3]]

theorem mckelvey_finite :
    (∀ x : Fin 4, ∃ y, Beats mcK y x) ∧ (∀ i, mcK i 2 < mcK i 3) ∧
      Beats mcK 1 3 ∧ Beats mcK 0 1 ∧ Beats mcK 2 0 := by
  decide

section SIE

variable {ι α β : Type*} [Fintype ι]

def Separable (p : WeightedVoting.Pref (α × β)) (p1 : WeightedVoting.Pref α) (p2 : WeightedVoting.Pref β) : Prop :=
  (∀ x x' y, p.rel (x, y) (x', y) ↔ p1.rel x x') ∧ (∀ x y y', p.rel (x, y) (x, y') ↔ p2.rel y y')

open Classical in

theorem wfor_fst {w : ι → ℝ} {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α}
    {P2 : WeightedVoting.Profile ι β} (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) (x x' : α) (y : β) :
    WeightedVoting.wfor w P (x, y) (x', y) = WeightedVoting.wfor w P1 x x' := by
  unfold WeightedVoting.wfor
  exact Finset.sum_congr (Finset.filter_congr fun i _ => (hs i).1 x x' y) fun _ _ => rfl

open Classical in

theorem wfor_snd {w : ι → ℝ} {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α}
    {P2 : WeightedVoting.Profile ι β} (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) (x : α) (y y' : β) :
    WeightedVoting.wfor w P (x, y) (x, y') = WeightedVoting.wfor w P2 y y' := by
  unfold WeightedVoting.wfor
  exact Finset.sum_congr (Finset.filter_congr fun i _ => (hs i).2 x y y') fun _ _ => rfl

theorem wmaj_fst {w : ι → ℝ} {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α}
    {P2 : WeightedVoting.Profile ι β} (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) (x x' : α) (y : β) :
    WeightedVoting.WMaj w P (x, y) (x', y) ↔ WeightedVoting.WMaj w P1 x x' := by
  unfold WeightedVoting.WMaj
  rw [wfor_fst hs, wfor_fst hs]

theorem wmaj_snd {w : ι → ℝ} {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α}
    {P2 : WeightedVoting.Profile ι β} (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) (x : α) (y y' : β) :
    WeightedVoting.WMaj w P (x, y) (x, y') ↔ WeightedVoting.WMaj w P2 y y' := by
  unfold WeightedVoting.WMaj
  rw [wfor_snd hs, wfor_snd hs]

theorem sie_unbeaten [LinearOrder α] [LinearOrder β] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α} {P2 : WeightedVoting.Profile ι β}
    (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) {pk1 : ι → α} {pk2 : ι → β}
    (hsp1 : ∀ i, WeightedVoting.SinglePeaked (P1 i) (pk1 i)) (hsp2 : ∀ i, WeightedVoting.SinglePeaked (P2 i) (pk2 i))
    {m1 : α} {m2 : β} (hm1 : WeightedVoting.IsWMedian w pk1 m1) (hm2 : WeightedVoting.IsWMedian w pk2 m2) :
    (∀ x, ¬ WeightedVoting.WMaj w P (x, m2) (m1, m2)) ∧ ∀ y, ¬ WeightedVoting.WMaj w P (m1, y) (m1, m2) :=
  ⟨fun x h => WeightedVoting.wmedian_unbeaten hw hsp1 hm1 x ((wmaj_fst hs x m1 m2).1 h),
    fun y h => WeightedVoting.wmedian_unbeaten hw hsp2 hm2 y ((wmaj_snd hs m1 y m2).1 h)⟩

theorem sie_beats [LinearOrder α] [LinearOrder β] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α} {P2 : WeightedVoting.Profile ι β}
    (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) {pk1 : ι → α} {pk2 : ι → β}
    (hsp1 : ∀ i, WeightedVoting.SinglePeaked (P1 i) (pk1 i)) (hsp2 : ∀ i, WeightedVoting.SinglePeaked (P2 i) (pk2 i))
    {m1 : α} {m2 : β} (hm1 : WeightedVoting.IsStrictWMedian w pk1 m1)
    (hm2 : WeightedVoting.IsStrictWMedian w pk2 m2) :
    (∀ x y, x ≠ m1 → WeightedVoting.WMaj w P (m1, y) (x, y)) ∧
      ∀ x y, y ≠ m2 → WeightedVoting.WMaj w P (x, m2) (x, y) :=
  ⟨fun x y hx => (wmaj_fst hs m1 x y).2 (WeightedVoting.wmedian_beats hw hsp1 hm1 hx),
    fun x y hy => (wmaj_snd hs x m2 y).2 (WeightedVoting.wmedian_beats hw hsp2 hm2 hy)⟩

open Classical in

noncomputable def vote1 (w : ι → ℝ) (P : WeightedVoting.Profile ι (α × β)) (a : α) (q : α × β) : α × β :=
  if WeightedVoting.WMaj w P (a, q.2) q then (a, q.2) else q

open Classical in

noncomputable def vote2 (w : ι → ℝ) (P : WeightedVoting.Profile ι (α × β)) (b : β) (q : α × β) : α × β :=
  if WeightedVoting.WMaj w P (q.1, b) q then (q.1, b) else q

theorem order_free {w : ι → ℝ} {P : WeightedVoting.Profile ι (α × β)} {P1 : WeightedVoting.Profile ι α}
    {P2 : WeightedVoting.Profile ι β} (hs : ∀ i, Separable (P i) (P1 i) (P2 i)) (a : α) (b : β) (q : α × β) :
    vote1 w P a (vote2 w P b q) = vote2 w P b (vote1 w P a q) := by
  obtain ⟨x, y⟩ := q
  by_cases h1 : WeightedVoting.WMaj w P1 a x <;> by_cases h2 : WeightedVoting.WMaj w P2 b y <;>
    simp [vote1, vote2, wmaj_fst hs, wmaj_snd hs, h1, h2]

end SIE

def euclid (i : Fin 3) (p : Fin 5 × Fin 5) : ℤ :=
  -(((p.1.val : ℤ) - ![0, 4, 2] i) * ((p.1.val : ℤ) - ![0, 4, 2] i) +
    ((p.2.val : ℤ) - ![0, 0, 4] i) * ((p.2.val : ℤ) - ![0, 0, 4] i))

theorem sie_needs_structure :
    (∀ x : Fin 5, ¬ Beats euclid (x, 0) (2, 0)) ∧ (∀ y : Fin 5, ¬ Beats euclid (2, y) (2, 0)) ∧
      Beats euclid (1, 1) (2, 0) := by
  decide

def nonsep : Fin 3 → Bool × Bool → ℤ := fun i q =>
  ![![1, 2, 3, 0], ![0, 2, 3, 1], ![3, 1, 0, 2]] i ((if q.1 then 2 else 0) + (if q.2 then 1 else 0) : Fin 4)

def flip1 (u : Fin 3 → Bool × Bool → ℤ) (q : Bool × Bool) : Bool × Bool :=
  if Beats u (!q.1, q.2) q then (!q.1, q.2) else q

def flip2 (u : Fin 3 → Bool × Bool → ℤ) (q : Bool × Bool) : Bool × Bool :=
  if Beats u (q.1, !q.2) q then (q.1, !q.2) else q

theorem order_matters : flip2 nonsep (flip1 nonsep (false, false)) = (true, false) ∧
    flip1 nonsep (flip2 nonsep (false, false)) = (false, true) := by
  decide

def btU : Fin 3 → Bool × Bool → ℤ := fun i q =>
  let a : ℤ := if q.1 then 1 else 0
  let b : ℤ := if q.2 then 1 else 0
  ![3 * a - b, 3 * b - a, -a - b] i

theorem buchanan_tullock :
    Beats btU (false, false) (true, false) ∧ Beats btU (false, false) (false, true) ∧
      Beats btU (true, true) (false, false) ∧
      ∑ i, btU i (false, false) < ∑ i, btU i (true, true) ∧ btU 2 (true, true) < btU 2 (false, false) := by
  decide

def rbU : Fin 3 → Bool × Bool × Bool → ℤ := fun i q =>
  let x : Fin 3 → ℤ := ![if q.1 then 1 else 0, if q.2.1 then 1 else 0, if q.2.2 then 1 else 0]
  4 * x i - 3 * (x 0 + x 1 + x 2 - x i)

theorem riker_brams :
    Beats rbU (true, true, false) (false, false, false) ∧ Beats rbU (true, false, false) (true, true, false) ∧
      Beats rbU (true, true, true) (true, false, false) ∧ ∀ i, rbU i (true, true, true) < rbU i (false, false, false) := by
  decide

theorem vote_purchase {n k : ℕ} {G h : ℝ} (hk : k < n) (hh : 0 < h) (hbuy : (k : ℝ) * h < G)
    (hloss : G < (n : ℝ) * h) : 0 < G - k * h ∧ 0 < ((n : ℝ) - k) * h ∧ G - n * h < 0 := by
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  exact ⟨by linarith, mul_pos (by linarith) hh, by linarith⟩

open Classical in

theorem wmaj_iff_margin {V : Finset W.Being} (P : WeightedVoting.Profile V C.Law)
    (hP : ∀ (i : V) (x y : C.Law), (P i).rel x y ↔ C.expWelfare y i.1 < C.expWelfare x i.1) (l l' : C.Law) :
    WeightedVoting.WMaj (fun i : V => C.chance i.1) P l l' ↔ 0 < Contract.margin C V l l' := by
  have key : ∀ x y : C.Law, WeightedVoting.wfor (fun i : V => C.chance i.1) P x y =
      ∑ b ∈ V.filter (fun b => C.expWelfare y b < C.expWelfare x b), C.chance b := by
    intro x y
    unfold WeightedVoting.wfor
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [hP]
    exact Finset.sum_coe_sort V (fun b => if C.expWelfare y b < C.expWelfare x b then C.chance b else 0)
  unfold WeightedVoting.WMaj Contract.margin
  rw [key, key]
  constructor <;> intro h <;> linarith

namespace Models

open Worlds

open Worlds.Free (pay pay_act pay_best mk mk2 mk_badMinority mk2_badMinority value_mk value_mk2)

noncomputable def bicamσ (H L d : ℝ) (l : Bool) (s b : Fin 4) : ℝ :=
  if l then (if s = 1 ∧ (b = 2 ∨ b = 3) then L else 0) + d else if s = 0 ∧ (b = 2 ∨ b = 3) then H else 0

theorem bicamσ_nonneg {H L d : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) (hd : 0 ≤ d) (l : Bool) (s b : Fin 4) :
    0 ≤ bicamσ H L d l s b := by
  unfold bicamσ
  split_ifs <;> linarith

theorem bicamσ_true (H L d : ℝ) (s b : Fin 4) :
    bicamσ H L d true s b = (if s = 1 ∧ (b = 2 ∨ b = 3) then L else 0) + d := by
  simp [bicamσ]

noncomputable abbrev bicam (H L d : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hd : 0 ≤ d) : Contract (humans 4) :=
  mk2 (by norm_num) Bool Unit (bicamσ H L d) (bicamσ_nonneg hH hL hd) (fun _ _ _ => ())

def holderB (o : Bool) : Fin 4 := if o then 1 else 0

variable {H L d : ℝ} {hH : 0 ≤ H} {hL : 0 ≤ L} {hd : 0 ≤ d}

noncomputable def chamberA (H L d : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    Chamber (bicam H L d hH hL hd) holderB false true where
  acting := false
  checking := true
  distinct := fun h => Bool.noConfusion h
  affected := Finset.univ
  harm b := if b = 2 ∨ b = 3 then H else 0
  cost s b := (if s = (1 : Fin 4) then (if b = 2 ∨ b = 3 then L else 0) else 0) + d
  harm_nonneg b := by dsimp only; split_ifs <;> linarith
  cost_nonneg s b := by dsimp only; split_ifs <;> linarith
  harm_out b hb := absurd (Finset.mem_univ b) hb
  cost_out _ b hb := absurd (Finset.mem_univ b) hb
  welfare_eq s b := by
    fin_cases s <;> fin_cases b <;> simp [bicamσ, holderB, Worlds.oneBad]
  lost b := if b = 2 ∨ b = 3 then L else 0
  delay _ := d
  lost_nonneg b := by dsimp only; split_ifs <;> linarith
  delay_nonneg _ := hd
  lost_out b hb := absurd (Finset.mem_univ b) hb
  delay_out b hb := absurd (Finset.mem_univ b) hb
  cost_eq s b := by
    fin_cases s <;> simp [holderB, Worlds.oneBad]

theorem chamberA_gain : (chamberA H L d hH hL hd).gain = 2 * H := by
  simp [Checks.Remedy.gain, Checks.Remedy.prevented, chamberA, holderB, Fin.sum_univ_four, Worlds.oneBad]
  ring

theorem chamberA_burden : (chamberA H L d hH hL hd).burden = 2 * L + 16 * d := by
  simp [Checks.Remedy.burden, chamberA, Fin.sum_univ_four]
  ring

theorem chamberA_restore (s b : Fin 4) :
    (bicam H L d hH hL hd).welfare false s b + (chamberA H L d hH hL hd).prevented s b = 0 := by
  fin_cases s <;> fin_cases b <;>
    simp [bicamσ, holderB, Worlds.oneBad, Checks.Remedy.prevented, chamberA]

theorem chamberA_floor (s b : Fin 4) : -(L + d) ≤ (bicam H L d hH hL hd).welfare true s b := by
  show -(L + d) ≤ -bicamσ H L d true s b
  rw [bicamσ_true]
  split_ifs <;> linarith

theorem chamberA_prevented (s b : Fin 4) :
    (chamberA H L d hH hL hd).prevented s b = 0 ∨ (chamberA H L d hH hL hd).prevented s b = H := by
  have hr := chamberA_restore (hH := hH) (hL := hL) (hd := hd) s b
  have e : (bicam H L d hH hL hd).welfare false s b = -(if s = 0 ∧ (b = 2 ∨ b = 3) then H else 0) := by
    show -bicamσ H L d false s b = _
    simp [bicamσ]
  rw [e] at hr
  split_ifs at hr
  · right; linarith
  · left; linarith

theorem chamberA_progressive (h : L + d ≤ H) : (chamberA H L d hH hL hd).Progressive := by
  intro s b s' b' hpos _
  have hr := chamberA_restore (hH := hH) (hL := hL) (hd := hd) s b
  have hr' := chamberA_restore (hH := hH) (hL := hL) (hd := hd) s' b'
  have hf := chamberA_floor (hH := hH) (hL := hL) (hd := hd) s' b'
  rcases chamberA_prevented (hH := hH) (hL := hL) (hd := hd) s b with h0 | h0
  · rw [h0] at hpos; exact absurd hpos (lt_irrefl 0)
  · constructor <;> linarith

theorem bicam_justified (hp : L + d ≤ H) (hw : 2 * L + 16 * d < 2 * H) :
    (bicam H L d hH hL hd).Superior true false ∧ (bicam H L d hH hL hd).Justified true ∧
      ¬ (bicam H L d hH hL hd).Justified false := by
  have hs : (bicam H L d hH hL hd).Superior true false := by
    refine (chamberA H L d hH hL hd).superior (chamberA_progressive hp) ?_
    unfold Checks.Remedy.Worth
    rw [chamberA_gain, chamberA_burden]
    exact hw
  refine ⟨hs, ⟨Set.mem_univ _, fun l' _ hl' => ?_⟩, fun hj => hj.2 true (Set.mem_univ _) hs⟩
  cases l'
  · exact Contract.superior_asymm hs hl'
  · exact Contract.superior_irrefl _ hl'

theorem unicam_justified (h : H < L + 8 * d) : (bicam H L d hH hL hd).Justified false := by
  refine Checks.justified_of_util_best (Set.mem_univ _) fun l' _ hne => ?_
  cases l'
  · exact absurd rfl hne
  · refine Filter.Eventually.of_forall fun T => ?_
    rw [value_mk2, value_mk2]
    simp [bicamσ, Fin.sum_univ_four]
    linarith

def idl : Fin 3 → ℝ := ![0, 0, 2]

noncomputable def delσ (l s _b : Fin 3) : ℝ :=
  if l = 0 then |1 - idl s| else if l = 1 then (if s = 0 then 2 - idl s else 0) else (if s = 0 then 3 - idl s else 0)

theorem delσ_nonneg (l s b : Fin 3) : 0 ≤ delσ l s b := by
  unfold delσ
  split_ifs with h1 h2 h3 h4 <;> first | exact abs_nonneg _ | exact le_rfl | (subst_vars; simp [idl])

noncomputable abbrev delC : Contract (humans 3) :=
  mk (by norm_num) (Fin 3) Unit delσ delσ_nonneg (fun _ _ _ => ())

noncomputable def delegB : Delegation delC 0 1 2 where
  agent := 0
  affected := Finset.univ
  ideal := idl
  lo := 0
  hi := 2
  extra := 1
  x0 := 1
  extra_nonneg := zero_le_one
  ideal_le s := by fin_cases s <;> simp [idl]
  k _ := 1
  k_nonneg _ := zero_le_one
  k_out b hb := absurd (Finset.mem_univ b) hb
  base _ _ := 0
  welfare_S s b := by
    show -delσ 0 s b = 0 - 1 * |1 - idl s|
    simp [delσ]
  welfare_B s b := by
    fin_cases s <;> simp [delσ, Worlds.oneBad]
  welfare_D s b := by
    fin_cases s <;> norm_num [delσ, Worlds.oneBad]

theorem deleg_open_not_justified : ¬ delC.Justified 2 :=
  delegB.open_not_justified (Set.mem_univ _) one_pos ⟨0, 0, rfl, one_pos⟩

theorem deleg_bounded_justified : delC.Justified 1 := by
  refine Checks.justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
  rw [value_mk, value_mk]
  fin_cases l'
  · simp [delσ, idl, Fin.sum_univ_three]; norm_num
  · exact absurd rfl hne
  · simp [delσ, idl]; norm_num

theorem deleg_statute_justified : delC.Justified 0 := by
  refine Checks.justified_of_best_for (Set.mem_univ _) (chooser_min (-1)) fun l' _ hne =>
    Filter.Eventually.of_forall fun T => ?_
  rw [value_mk, value_mk]
  fin_cases l'
  · exact absurd rfl hne
  · simp [delσ, idl, Fin.sum_univ_three]; norm_num
  · simp [delσ, idl, Fin.sum_univ_three]; norm_num

def ncσ (nm l : Bool) (s b : Fin 3) : ℝ :=
  if s = 0 then (if l then (if nm then 0 else if b = 0 then 0 else 3) else 1) else 0

theorem ncσ_nonneg (nm l : Bool) (s b : Fin 3) : 0 ≤ ncσ nm l s b := by
  unfold ncσ
  split_ifs <;> norm_num

noncomputable abbrev ncC (nm : Bool) : Contract (humans 3) :=
  mk (by norm_num) Bool Unit (ncσ nm) (ncσ_nonneg nm) (fun _ _ _ => ())

def noConf (nm : Bool) : NoConfidence (ncC nm) true false where
  remove s := s = 0
  named _ := nm = true
  vacuum _ := 1
  vacuum_nonneg _ := zero_le_one
  kept s b := if s = 0 ∧ b ≠ 0 then -3 else 0
  after _ _ := 0
  welfare_C s b := by
    show -ncσ nm true s b = _
    cases nm <;> fin_cases s <;> fin_cases b <;> simp [ncσ]
  welfare_D s b := by
    show -ncσ nm false s b = _
    fin_cases s <;> fin_cases b <;> simp [ncσ]

theorem nc_ready : (ncC true).Superior true false ∧ ¬ (ncC true).Justified false :=
  ⟨(noConf true).superior (fun _ _ => rfl) ⟨0, 0, rfl, one_pos⟩,
    (noConf true).not_justified (Set.mem_univ _) (fun _ _ => rfl) ⟨0, 0, rfl, one_pos⟩⟩

theorem nc_negative : (ncC false).Superior false true ∧ ¬ (ncC false).Justified true := by
  have hs : (ncC false).Superior false true := by
    refine Contract.superior_of_equalize (G := Finset.univ) (w0 := 1) (m := fun s => if s = 0 then -1 else 0)
      (fun _ _ => rfl) (fun s b _ => ?_) (fun s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb)
      ⟨0, 1, Finset.mem_univ _, ?_⟩
    · show -ncσ false false s b = _
      fin_cases s <;> simp [ncσ]
    · show ∑ b, -ncσ false true s b ≤ _
      fin_cases s <;> simp [ncσ, Fin.sum_univ_three]
    · show -ncσ false true 0 1 < _
      simp [ncσ]
  exact ⟨hs, fun hj => hj.2 false (Set.mem_univ _) hs⟩

theorem rbU_le (i : Fin 3) (q : Bool × Bool × Bool) : rbU i q ≤ 4 := by
  revert i q; decide

def rbσ (q : Bool × Bool × Bool) (_s b : Fin 3) : ℝ := 4 - (rbU b q : ℝ)

theorem rbσ_nonneg (q : Bool × Bool × Bool) (s b : Fin 3) : 0 ≤ rbσ q s b := by
  unfold rbσ
  have : (rbU b q : ℝ) ≤ 4 := by exact_mod_cast rbU_le b q
  linarith

noncomputable abbrev rbC : Contract (humans 3) :=
  mk (by norm_num) (Bool × Bool × Bool) Unit rbσ rbσ_nonneg (fun _ _ _ => ())

theorem rb_all_not_justified : ¬ rbC.Justified (true, true, true) := by
  refine Contract.not_justified_of_better (l' := (false, false, false)) (Set.mem_univ _) (fun s b => ?_)
    ⟨0, 0, ?_⟩
  · show -rbσ (true, true, true) s b ≤ -rbσ (false, false, false) s b
    have : (rbU b (true, true, true) : ℝ) < rbU b (false, false, false) := by
      exact_mod_cast riker_brams.2.2.2 b
    unfold rbσ; linarith
  · show -rbσ (true, true, true) 0 0 < -rbσ (false, false, false) 0 0
    have : (rbU 0 (true, true, true) : ℝ) < rbU 0 (false, false, false) := by
      exact_mod_cast riker_brams.2.2.2 0
    unfold rbσ; linarith

def immAct (l : Bool) (s b : Fin 3) : Bool := l && s = 0 && b = 1

def immσ (H : ℝ) (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 0 ∧ b = 2 then H else 0

theorem immσ_nonneg {H : ℝ} (hH : 0 ≤ H) (l : Bool) (s b : Fin 3) : 0 ≤ immσ H l s b := by
  unfold immσ; split_ifs <;> linarith

noncomputable abbrev immC (H : ℝ) (hH : 0 ≤ H) : Contract (humans 3) :=
  mk (by norm_num) Bool Bool (immσ H) (immσ_nonneg hH) immAct

noncomputable def threatened (H : ℝ) (hH : 0 ≤ H) : Threatened (immC H hH) false true where
  member := 1
  exec := 0
  member_actor := trivial
  member_selfish _ := trivial
  veto := true
  approve := false
  veto_ne := fun h => Bool.noConfusion h
  twoN s := by cases h : immAct false s 1 <;> simp_all
  twoI s := by cases h : immAct true s 1 <;> simp_all
  harm b := if b = 2 then H else 0
  harm_nonneg b := by dsimp only; split_ifs <;> linarith
  punish := 1
  punish_nonneg := zero_le_one
  base _ _ := 0
  welfare_N s b := by
    show -immσ H false s b = _
    fin_cases s <;> fin_cases b <;> simp [immσ, immAct, Worlds.oneBad]
  welfare_I s b := by
    show -immσ H true s b = _
    fin_cases s <;> fin_cases b <;> simp [immσ, immAct, Worlds.oneBad]
  threat s _ := by
    show pay (immσ H) immAct false s 1 true < pay (immσ H) immAct false s 1 false
    simp [pay, immAct]
  free s he _ := by
    have hs : s = 0 := he.symm
    subst hs
    show pay (immσ H) immAct true 0 1 false < pay (immσ H) immAct true 0 1 true
    simp [pay, immAct]

theorem immunity_model {H : ℝ} (hH : 0 < H) :
    (immC H hH.le).Superior true false ∧ ¬ (immC H hH.le).Justified false := by
  have hs : ∃ s b, (immC H hH.le).bad s (threatened H hH.le).exec ∧ ¬ (immC H hH.le).bad s (threatened H hH.le).member ∧
      0 < (threatened H hH.le).harm b :=
    ⟨0, 2, rfl, by simp [threatened, Worlds.oneBad], by simp [threatened, hH]⟩
  exact ⟨(threatened H hH.le).superior hs, (threatened H hH.le).not_justified (Set.mem_univ _) hs⟩

def shieldAct (l : Bool) (s b : Fin 3) : Bool := !l && s = 0 && b = 0

def shieldσ (H : ℝ) (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 0 ∧ b = 2 then H else 0

theorem shieldσ_nonneg {H : ℝ} (hH : 0 ≤ H) (l : Bool) (s b : Fin 3) : 0 ≤ shieldσ H l s b := by
  unfold shieldσ; split_ifs <;> linarith

noncomputable abbrev shieldC (H : ℝ) (hH : 0 ≤ H) : Contract (humans 3) :=
  mk (by norm_num) Bool Bool (shieldσ H) (shieldσ_nonneg hH) shieldAct

noncomputable def shielded (H : ℝ) (hH : 0 ≤ H) : Shielded (shieldC H hH) true false where
  member := 0
  member_actor := trivial
  member_selfish _ := trivial
  crime := true
  abstain := false
  crime_ne := fun h => Bool.noConfusion h
  twoV s := by cases h : shieldAct true s 0 <;> simp_all
  harm b := if b = 2 then H else 0
  harm_nonneg b := by dsimp only; split_ifs <;> linarith
  sanction := 1
  base _ _ := 0
  welfare_V s b := by
    show -shieldσ H true s b = _
    fin_cases s <;> fin_cases b <;> simp [shieldσ, shieldAct]
  welfare_F s b := by
    show -shieldσ H false s b = _
    fin_cases s <;> fin_cases b <;> simp [shieldσ, shieldAct]
  deter s := by
    show pay (shieldσ H) shieldAct true s 0 true < pay (shieldσ H) shieldAct true s 0 false
    simp [pay, shieldAct]

theorem shield_model {H : ℝ} (hH : 0 < H) :
    (shieldC H hH.le).Superior true false ∧ ¬ (shieldC H hH.le).Justified false := by
  have ht : ∃ s, (shieldC H hH.le).payoffIf false s (shielded H hH.le).member (shielded H hH.le).abstain <
      (shieldC H hH.le).payoffIf false s (shielded H hH.le).member (shielded H hH.le).crime ∧
      ((shieldC H hH.le).act false s (shielded H hH.le).member = (shielded H hH.le).crime ∨
        (shieldC H hH.le).act false s (shielded H hH.le).member = (shielded H hH.le).abstain) := by
    refine ⟨0, ?_, Or.inl ?_⟩
    · show pay (shieldσ H) shieldAct false 0 0 false < pay (shieldσ H) shieldAct false 0 0 true
      simp [pay, shieldAct]
    · show shieldAct false 0 0 = true
      rfl
  have hb : ∃ b, 0 < (shielded H hH.le).harm b := ⟨2, by simp [shielded, hH]⟩
  have hs := (shielded H hH.le).superior ht hb
  exact ⟨hs, fun hj => hj.2 true (Set.mem_univ _) hs⟩

def succσ (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 0 ∧ b ≠ 0 then 2 else 0

theorem succσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ succσ l s b := by
  unfold succσ; split_ifs <;> norm_num

noncomputable abbrev succC : Contract (humans 3) :=
  mk (by norm_num) Bool Unit succσ succσ_nonneg (fun _ _ _ => ())

noncomputable def succession : Succession succC true false where
  decider := 0
  affected := Finset.univ
  harm b := if b ≠ 0 then 2 else 0
  gain _ := 0
  harm_nonneg b := by dsimp only; split_ifs <;> norm_num
  gain_nonneg _ := le_rfl
  harm_out b hb := absurd (Finset.mem_univ b) hb
  gain_out _ _ := rfl
  base _ _ := 0
  welfare_F s b := by
    show -succσ true s b = 0
    simp [succσ]
  welfare_A s b := by
    show -succσ false s b = _
    fin_cases s <;> fin_cases b <;> simp [succσ, Worlds.oneBad]

theorem succession_model : succC.Superior true false ∧ ¬ succC.Justified false := by
  have hs : succC.Superior true false :=
    succession.superior (fun _ => rfl) ⟨0, 1, rfl, by simp [succession]⟩
  exact ⟨hs, fun hj => hj.2 true (Set.mem_univ _) hs⟩

end Models

@[deprecated (since := "2026-12-11")] alias Chamber := Checks.Chamber
@[deprecated (since := "2026-12-11")] alias Chamber.lost := Checks.Chamber.lost
@[deprecated (since := "2026-12-11")] alias Chamber.delay := Checks.Chamber.delay
@[deprecated (since := "2026-12-11")] alias Chamber.lost_nonneg := Checks.Chamber.lost_nonneg
@[deprecated (since := "2026-12-11")] alias Chamber.delay_nonneg := Checks.Chamber.delay_nonneg
@[deprecated (since := "2026-12-11")] alias Chamber.lost_out := Checks.Chamber.lost_out
@[deprecated (since := "2026-12-11")] alias Chamber.delay_out := Checks.Chamber.delay_out
@[deprecated (since := "2026-12-11")] alias Chamber.cost_eq := Checks.Chamber.cost_eq
@[deprecated (since := "2026-12-11")] alias Chamber.obstructs := Checks.Chamber.obstructs
@[deprecated (since := "2026-12-11")] alias Chamber.lostMass := Checks.Chamber.lostMass
@[deprecated (since := "2026-12-11")] alias Chamber.delayMass := Checks.Chamber.delayMass
@[deprecated (since := "2026-12-11")] alias Chamber.delayMass_nonneg := Checks.Chamber.delayMass_nonneg
@[deprecated (since := "2026-12-11")] alias Chamber.harmMass_nonneg := Checks.Chamber.harmMass_nonneg
@[deprecated (since := "2026-12-11")] alias Chamber.burden_eq := Checks.Chamber.burden_eq
@[deprecated (since := "2026-12-11")] alias Chamber.mass_obstructs := Checks.Chamber.mass_obstructs
@[deprecated (since := "2026-12-11")] alias Chamber.mass_obstructs_eq := Checks.Chamber.mass_obstructs_eq
@[deprecated (since := "2026-12-11")] alias Chamber.value_id_sub := Checks.Chamber.value_id_sub
@[deprecated (since := "2026-12-11")] alias Chamber.gain_sub_burden := Checks.Chamber.gain_sub_burden
@[deprecated (since := "2026-12-11")] alias Chamber.worth_iff := Checks.Chamber.worth_iff
@[deprecated (since := "2026-12-11")] alias Chamber.worth_iff_indep := Checks.Chamber.worth_iff_indep
@[deprecated (since := "2026-12-11")] alias Chamber.not_worth_of_le := Checks.Chamber.not_worth_of_le
@[deprecated (since := "2026-12-11")] alias Chamber.not_superior_of_lt := Checks.Chamber.not_superior_of_lt
@[deprecated (since := "2026-12-11")] alias Chamber.equal_stakes_not_superior := Checks.Chamber.equal_stakes_not_superior
@[deprecated (since := "2026-12-11")] alias Chamber.superior := Checks.Chamber.superior
@[deprecated (since := "2026-12-11")] alias Chamber.not_justified := Checks.Chamber.not_justified
@[deprecated (since := "2026-12-11")] alias Chamber.alike_prefers_without := Checks.Chamber.alike_prefers_without
@[deprecated (since := "2026-12-11")] alias Chamber.alike_not_superior := Checks.Chamber.alike_not_superior
@[deprecated (since := "2026-12-11")] alias mass_mono := Checks.mass_mono
@[deprecated (since := "2026-12-11")] alias Beats := Lex.Beats
@[deprecated (since := "2026-12-11")] alias not_mem_order_of_better := Contract.not_mem_order_of_better
@[deprecated (since := "2026-12-11")] alias not_mem_decision_of_better := Contract.not_mem_decision_of_better
@[deprecated (since := "2026-12-11")] alias Models.pay := Worlds.Free.pay
@[deprecated (since := "2026-12-11")] alias Models.pay_act := Worlds.Free.pay_act
@[deprecated (since := "2026-12-11")] alias Models.pay_best := Worlds.Free.pay_best
@[deprecated (since := "2026-12-11")] alias Models.mk := Worlds.Free.mk
@[deprecated (since := "2026-12-11")] alias Models.mk2 := Worlds.Free.mk2
@[deprecated (since := "2026-12-11")] alias Models.mk_badMinority := Worlds.Free.mk_badMinority
@[deprecated (since := "2026-12-11")] alias Models.mk2_badMinority := Worlds.Free.mk2_badMinority
@[deprecated (since := "2026-12-11")] alias Models.value_mk := Worlds.Free.value_mk
@[deprecated (since := "2026-12-11")] alias Models.value_mk2 := Worlds.Free.value_mk2

end Lex.Organs
