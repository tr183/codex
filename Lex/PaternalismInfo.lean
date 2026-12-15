import Lex.Step1Veiled
import Lex.RulesAbove

namespace Lex
namespace PaternalismInfo

set_option linter.unusedSectionVars false

open Finset

section Decision

variable {S X Y A : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype A]

def val (q : S → X → ℝ) (u : A → S → ℝ) (r : X → A) : ℝ := ∑ s, ∑ x, q s x * u (r x) s

def score (q : S → X → ℝ) (u : A → S → ℝ) (x : X) (a : A) : ℝ := ∑ s, q s x * u a s

theorem val_eq_sum_score (q : S → X → ℝ) (u : A → S → ℝ) (r : X → A) :
    val q u r = ∑ x, score q u x (r x) := by
  unfold val score
  exact Finset.sum_comm

structure Garbling (G : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ G x y
  sum_one : ∀ x, ∑ y, G x y = 1

def valO (q : S → X → ℝ) (G : X → Y → ℝ) (u : A → S → ℝ) (d : Y → A) : ℝ :=
  ∑ s, ∑ x, ∑ y, q s x * G x y * u (d y) s

theorem valO_eq (q : S → X → ℝ) (G : X → Y → ℝ) (u : A → S → ℝ) (d : Y → A) :
    valO q G u d = ∑ x, ∑ y, G x y * score q u x (d y) := by
  unfold valO score
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

def Optimal (q : S → X → ℝ) (u : A → S → ℝ) (r : X → A) : Prop := ∀ r' : X → A, val q u r' ≤ val q u r

theorem optimal_of_pointwise {q : S → X → ℝ} {u : A → S → ℝ} {r : X → A}
    (h : ∀ x a, score q u x a ≤ score q u x (r x)) : Optimal q u r := fun r' => by
  rw [val_eq_sum_score, val_eq_sum_score]
  exact Finset.sum_le_sum fun x _ => h x (r' x)

theorem Optimal.score_le [DecidableEq X] {q : S → X → ℝ} {u : A → S → ℝ} {r : X → A} (hr : Optimal q u r)
    (x : X) (a : A) : score q u x a ≤ score q u x (r x) := by
  have h := hr (Function.update r x a)
  rw [val_eq_sum_score, val_eq_sum_score] at h
  have e : ∀ x', score q u x' (Function.update r x a x') =
      score q u x' (r x') + (if x' = x then score q u x a - score q u x (r x) else 0) := by
    intro x'
    by_cases hx : x' = x
    · subst hx; simp [Function.update_self]
    · simp [hx]
  simp only [e, Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ, ite_true] at h
  linarith

theorem exists_optimal [Nonempty A] (q : S → X → ℝ) (u : A → S → ℝ) : ∃ r : X → A, Optimal q u r := by
  have h : ∀ x, ∃ a, ∀ b, score q u x b ≤ score q u x a := fun x => by
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (score q u x) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose r hr using h
  exact ⟨r, optimal_of_pointwise hr⟩

theorem official_le [DecidableEq X] {q : S → X → ℝ} {G : X → Y → ℝ} {u : A → S → ℝ} {r : X → A}
    (hG : Garbling G) (hr : Optimal q u r) (d : Y → A) : valO q G u d ≤ val q u r := by
  rw [valO_eq, val_eq_sum_score]
  refine Finset.sum_le_sum fun x _ => ?_
  calc ∑ y, G x y * score q u x (d y) ≤ ∑ y, G x y * score q u x (r x) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hr.score_le x (d y)) (hG.nonneg x y)
    _ = score q u x (r x) := by rw [← Finset.sum_mul, hG.sum_one, one_mul]

theorem official_lt [DecidableEq X] {q : S → X → ℝ} {G : X → Y → ℝ} {u : A → S → ℝ} {r : X → A}
    (hG : Garbling G) (hr : Optimal q u r) (d : Y → A) {x : X} {y : Y} (hxy : 0 < G x y)
    (hlt : score q u x (d y) < score q u x (r x)) : valO q G u d < val q u r := by
  rw [valO_eq, val_eq_sum_score]
  have hle : ∀ x', ∑ y', G x' y' * score q u x' (d y') ≤ score q u x' (r x') := fun x' => by
    calc ∑ y', G x' y' * score q u x' (d y') ≤ ∑ y', G x' y' * score q u x' (r x') :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hr.score_le x' (d y')) (hG.nonneg x' y')
      _ = score q u x' (r x') := by rw [← Finset.sum_mul, hG.sum_one, one_mul]
  refine Finset.sum_lt_sum (fun x' _ => hle x') ⟨x, Finset.mem_univ x, ?_⟩
  calc ∑ y', G x y' * score q u x (d y') < ∑ y', G x y' * score q u x (r x) :=
        Finset.sum_lt_sum (fun y' _ => mul_le_mul_of_nonneg_left (hr.score_le x (d y')) (hG.nonneg x y'))
          ⟨y, Finset.mem_univ y, mul_lt_mul_of_pos_left hlt hxy⟩
    _ = score q u x (r x) := by rw [← Finset.sum_mul, hG.sum_one, one_mul]

theorem official_lt_of_merge [DecidableEq X] {q : S → X → ℝ} {G : X → Y → ℝ} {u : A → S → ℝ} {r : X → A}
    (hG : Garbling G) (hr : Optimal q u r) {x₁ x₂ : X} {y : Y} (h₁ : 0 < G x₁ y) (h₂ : 0 < G x₂ y)
    (hsep : ∀ a, score q u x₁ a < score q u x₁ (r x₁) ∨ score q u x₂ a < score q u x₂ (r x₂)) (d : Y → A) :
    valO q G u d < val q u r :=
  (hsep (d y)).elim (fun h => official_lt hG hr d h₁ h) (fun h => official_lt hG hr d h₂ h)

def idK [DecidableEq X] (x y : X) : ℝ := if x = y then 1 else 0

theorem garbling_idK [DecidableEq X] : Garbling (idK (X := X)) :=
  ⟨fun x y => by unfold idK; split_ifs <;> norm_num, fun x => by simp [idK]⟩

theorem valO_idK [DecidableEq X] (q : S → X → ℝ) (u : A → S → ℝ) (d : X → A) : valO q idK u d = val q u d := by
  rw [valO_eq, val_eq_sum_score]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [idK, ite_mul]

def detK [DecidableEq Y] (g : X → Y) (x : X) (y : Y) : ℝ := if g x = y then 1 else 0

theorem garbling_detK [DecidableEq Y] (g : X → Y) : Garbling (detK g) :=
  ⟨fun x y => by unfold detK; split_ifs <;> norm_num, fun x => by simp [detK]⟩

theorem valO_detK [DecidableEq Y] (q : S → X → ℝ) (u : A → S → ℝ) (g : X → Y) (d : Y → A) :
    valO q (detK g) u d = val q u (d ∘ g) := by
  rw [valO_eq, val_eq_sum_score]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [detK, ite_mul]

theorem optimal_iff_beats_officials [DecidableEq X] (q : S → X → ℝ) (u : A → S → ℝ) (r : X → A) :
    Optimal q u r ↔ ∀ G : X → X → ℝ, Garbling G → ∀ d : X → A, valO q G u d ≤ val q u r := by
  refine ⟨fun hr G hG d => official_le hG hr d, fun h r' => ?_⟩
  have := h idK garbling_idK r'
  rwa [valO_idK] at this

theorem nonoptimal_beaten [DecidableEq X] {q : S → X → ℝ} {u : A → S → ℝ} {r : X → A} (hr : ¬ Optimal q u r) :
    ∃ d : X → A, val q u r < valO q idK u d := by
  unfold Optimal at hr
  push Not at hr
  obtain ⟨d, hd⟩ := hr
  exact ⟨d, by rwa [valO_idK]⟩

end Decision

section Disclosure

variable {S X Y A : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype A]

theorem disclosure_beats_official {q : S → X × Y → ℝ} {u : A → S → ℝ} {r : X × Y → A} (hr : Optimal q u r)
    (d : Y → A) : val q u (fun p => d p.2) ≤ val q u r :=
  hr _

theorem disclosure_beats_alone {q : S → X × Y → ℝ} {u : A → S → ℝ} {r : X × Y → A} (hr : Optimal q u r)
    (r₁ : X → A) : val q u (fun p => r₁ p.1) ≤ val q u r :=
  hr _

theorem disclosure_strict [DecidableEq X] [DecidableEq Y] {q : S → X × Y → ℝ} {u : A → S → ℝ} {r : X × Y → A}
    (hr : Optimal q u r) (d : Y → A) {p : X × Y} (hlt : score q u p (d p.2) < score q u p (r p)) :
    val q u (fun p => d p.2) < val q u r := by
  rw [val_eq_sum_score, val_eq_sum_score]
  exact Finset.sum_lt_sum (fun p' _ => hr.score_le p' (d p'.2)) ⟨p, Finset.mem_univ p, hlt⟩

theorem inform_then_choose {q : S → X × Y → ℝ} {u : A → S → ℝ} {r : X × Y → A} (d : Y → A) {c : ℝ}
    (hc : c ≤ val q u r - val q u (fun p => d p.2)) : val q u (fun p => d p.2) ≤ val q u r - c := by
  linarith

theorem official_better_without_disclosure :
    ∀ r₁ : Unit → Bool,
      val (fun s (p : Unit × Bool) => if p.2 = s then (1 / 2 : ℝ) else 0) (fun a s => if a = s then (1 : ℝ) else 0)
          (fun p => r₁ p.1) <
        val (fun s (p : Unit × Bool) => if p.2 = s then (1 / 2 : ℝ) else 0) (fun a s => if a = s then (1 : ℝ) else 0)
          (fun p => p.2) := by
  intro r₁
  unfold val
  cases h : r₁ () <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, h]

end Disclosure

section Residue

variable {S X Y A : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype A]

def Capable (q : S → X → ℝ) (u : A → S → ℝ) (r : X → A) : Prop := Optimal q u r

theorem capable_rejects_paternalism [DecidableEq X] {q : S → X → ℝ} {G : X → Y → ℝ} {u : A → S → ℝ} {r : X → A}
    (hG : Garbling G) (hr : Capable q u r) (d : Y → A) : valO q G u d ≤ val q u r :=
  official_le hG hr d

def lossU (a s : Bool) : ℝ := if a then (if s then -100 else 10) else 0

noncomputable def trueQ (_ : Bool) (_ : Unit) : ℝ := 1 / 2
noncomputable def optimistQ (s : Bool) (_ : Unit) : ℝ := if s then 1 / 100 else 99 / 100

theorem bias_counterexample :
    Optimal optimistQ lossU (fun _ => true) ∧ ¬ Optimal trueQ lossU (fun _ => true) ∧
      Garbling (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) ∧
      val trueQ lossU (fun _ => true) < valO trueQ (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) lossU (fun _ => false) := by
  refine ⟨optimal_of_pointwise fun x a => ?_, fun h => ?_, ⟨fun _ _ => by norm_num, fun _ => by simp⟩, ?_⟩
  · cases a <;> norm_num [score, optimistQ, lossU, Fintype.sum_bool]
  · have := h (fun _ => false)
    norm_num [val, trueQ, lossU, Fintype.sum_bool] at this
  · norm_num [val, valO, trueQ, lossU, Fintype.sum_bool]

def riskU (a s : Bool) : ℝ := if a then (if s then -5 else 10) else 0

theorem risk_attitude_split :
    Optimal trueQ riskU (fun _ => true) ∧
      val trueQ (fun a s => min (riskU a s) 0) (fun _ => true) <
        val trueQ (fun a s => min (riskU a s) 0) (fun _ => false) := by
  refine ⟨optimal_of_pointwise fun x a => ?_, ?_⟩
  · cases a <;> norm_num [score, trueQ, riskU, Fintype.sum_bool]
  · norm_num [val, trueQ, riskU, Fintype.sum_bool]

end Residue

section Core

variable {W : World} {C : Contract W}

structure Delegation (C : Contract W) (lC lL : C.Law) (b : W.Being) where
  X : Type
  Y : Type
  A : Type
  u : A → C.State → ℝ
  sigA : C.State → X
  sigO : C.State → Y
  official : Y → A
  own : X → A
  welfC : ∀ s, C.welfare lC s b = u (official (sigO s)) s
  welfL : ∀ s, C.welfare lL s b = u (own (sigA s)) s
  others : ∀ s c, c ≠ b → C.welfare lC s c = C.welfare lL s c

namespace Delegation

variable {lC lL : C.Law} {b : W.Being} (D : Delegation C lC lL b)

def Garbled : Prop := ∃ g : D.X → D.Y, ∀ s, D.sigO s = g (D.sigA s)

def OwnOptimal (φ : ℝ → ℝ) : Prop :=
  ∀ r : D.X → D.A, ∑ s ∈ C.states, C.prob s * φ (D.u (r (D.sigA s)) s) ≤
    ∑ s ∈ C.states, C.prob s * φ (D.u (D.own (D.sigA s)) s)

theorem expect_le {φ : ℝ → ℝ} (hg : D.Garbled) (ho : D.OwnOptimal φ) :
    Contract.expect C φ lC b ≤ Contract.expect C φ lL b := by
  obtain ⟨g, hg⟩ := hg
  have h := ho (fun x => D.official (g x))
  unfold Contract.expect
  simp only [D.welfC, D.welfL, hg]
  exact h

theorem expWelfare_le (hg : D.Garbled) (ho : D.OwnOptimal id) : C.expWelfare lC b ≤ C.expWelfare lL b := by
  have := D.expect_le hg ho
  simpa [Contract.expect, Contract.expWelfare] using this

theorem value_le {φ : ℝ → ℝ} (hg : D.Garbled) (ho : D.OwnOptimal φ) (T : ℕ) :
    C.value T φ lC ≤ C.value T φ lL := by
  rw [Contract.value_eq (C := C), Contract.value_eq (C := C)]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos c).le
  by_cases hc : c = b
  · rw [hc]; exact D.expect_le hg ho
  · exact le_of_eq (by simp only [Contract.expect, fun s => D.others s c hc])

theorem prefers_of_delegation (hg : D.Garbled) (hall : ∀ φ, Chooser φ → D.OwnOptimal φ) : C.Prefers lL lC :=
  Contract.prefers_of_expect (C := C) fun φ hφ c => by
    by_cases hc : c = b
    · rw [hc]; exact D.expect_le hg (hall φ hφ)
    · exact le_of_eq (by simp only [Contract.expect, fun s => D.others s c hc])

theorem superior_of_delegation (hg : D.Garbled) (hall : ∀ φ, Chooser φ → D.OwnOptimal φ)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) : C.Superior lL lC :=
  Contract.superior_of_expect (C := C)
    (fun φ hφ c => by
      by_cases hc : c = b
      · rw [hc]; exact D.expect_le hg (hall φ hφ)
      · exact le_of_eq (by simp only [Contract.expect, fun s => D.others s c hc]))
    ⟨b, hs⟩

theorem not_justified_curtailment (hg : D.Garbled) (hall : ∀ φ, Chooser φ → D.OwnOptimal φ)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) (hL : lL ∈ C.feasible) : ¬ C.Justified lC :=
  fun h => h.2 lL hL (D.superior_of_delegation hg hall hs)

theorem value_lt (hg : D.Garbled) (ho : D.OwnOptimal id)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T id lC < C.value T id lL := by
  rw [Contract.value_eq (C := C), Contract.value_eq (C := C)]
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos c).le)
    ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hs (C.chance_pos b)⟩
  by_cases hc : c = b
  · rw [hc]; exact D.expect_le hg ho
  · exact le_of_eq (by simp only [Contract.expect, fun s => D.others s c hc])

theorem curtailment_not_superior (hg : D.Garbled) (ho : D.OwnOptimal id)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) : ¬ C.Superior lC lL := by
  rintro ⟨hpref, -⟩
  obtain ⟨T, hT, hge⟩ := ((hpref.apply id chooser_id).and (Filter.eventually_ge_atTop (W.gen b))).exists
  exact absurd hT (not_le.2 (D.value_lt hg ho hs hge))

end Delegation

end Core

section Population

variable {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]

theorem val_lt_of_optimal {q : S → X → ℝ} {u : A → S → ℝ} {c : X → A} (hc : Optimal q u c) (d : X → A) {x : X}
    (hx : score q u x (d x) < score q u x (c x)) : val q u d < val q u c := by
  rw [val_eq_sum_score, val_eq_sum_score]
  exact Finset.sum_lt_sum (fun x' _ => hc.score_le x' (d x')) ⟨x, Finset.mem_univ x, hx⟩

theorem help_biased_harms_different {q : S → X → ℝ} {uB uD : A → S → ℝ} {c d : X → A}
    (hD : Optimal q uD c) (huniq : ∀ x a, a ≠ c x → score q uD x a < score q uD x (c x))
    (hhelp : val q uB c < val q uB d) : val q uD d < val q uD c := by
  have hne : ∃ x, d x ≠ c x := by
    by_contra h
    push Not at h
    have : d = c := funext h
    rw [this] at hhelp
    exact lt_irrefl _ hhelp
  obtain ⟨x, hx⟩ := hne
  exact val_lt_of_optimal hD d (huniq x (d x) hx)

def pval (w : ℝ) (φ : ℝ → ℝ) (wB wD : ℝ) : ℝ := w * φ wB + (1 - w) * φ wD

theorem freedom_all {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {bF dF g h k : ℝ} (hgk : g ≤ k) (hhk : 0 ≤ h + k)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : pval w φ (bF + g - k) (dF - h - k) ≤ pval w φ bF dF := by
  unfold pval
  have h1 := hφ.1 (show bF + g - k ≤ bF by linarith)
  have h2 := hφ.1 (show dF - h - k ≤ dF by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hw0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hw1)]

theorem split {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {bF dF g h k : ℝ}
    (hutil : w * (g - k) < (1 - w) * (h + k))
    (hlow : bF < min (bF + g - k) (dF - h - k)) :
    pval w id (bF + g - k) (dF - h - k) < pval w id bF dF ∧
      pval w (fun z => min z (min (bF + g - k) (dF - h - k))) bF dF <
        pval w (fun z => min z (min (bF + g - k) (dF - h - k))) (bF + g - k) (dF - h - k) := by
  refine ⟨by simp only [pval, id]; nlinarith, ?_⟩
  simp only [pval]
  set t := min (bF + g - k) (dF - h - k) with ht
  have e1 : min (bF + g - k) t = t := min_eq_right (min_le_left _ _)
  have e2 : min (dF - h - k) t = t := min_eq_right (min_le_right _ _)
  have e3 : min bF t = bF := min_eq_left hlow.le
  have e4 : min dF t ≤ t := min_le_right _ _
  rw [e1, e2, e3]
  nlinarith [mul_le_mul_of_nonneg_left e4 (sub_nonneg.2 hw1.le), mul_lt_mul_of_pos_left hlow hw0]

theorem slope_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (φ d - φ c) / (d - c) ≤ (φ b - φ a) / (b - a) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact Chooser.secant_le hφ hab hcd (hab.le.trans hbc) (hbc.trans hcd.le)

theorem override_all {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {bF bO dO dF : ℝ} (h1 : bF ≤ bO) (h2 : bO ≤ dO)
    (h3 : dO ≤ dF) (hw : (1 - w) * (dF - dO) ≤ w * (bO - bF)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    pval w φ bF dF ≤ pval w φ bO dO := by
  unfold pval
  have hmB : φ bF ≤ φ bO := hφ.1 h1
  rcases h3.eq_or_lt with h3e | h3l
  · rw [h3e]; nlinarith [mul_le_mul_of_nonneg_left hmB hw0]
  rcases h1.eq_or_lt with h1e | h1l
  ·
    rw [h1e, sub_self, mul_zero] at hw
    have hz : 1 - w ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc (sub_pos.2 h3l)]
    have hw' : w = 1 := by linarith
    subst hw'
    linarith [hmB]
  · have hs := slope_le hφ h1l h2 h3l
    have hD1 : (0 : ℝ) < bO - bF := sub_pos.2 h1l
    have hD2 : (0 : ℝ) < dF - dO := sub_pos.2 h3l
    set s1 := (φ bO - φ bF) / (bO - bF) with hs1
    set s2 := (φ dF - φ dO) / (dF - dO) with hs2
    have e1 : φ bO - φ bF = s1 * (bO - bF) := (div_mul_cancel₀ _ hD1.ne').symm
    have e2 : φ dF - φ dO = s2 * (dF - dO) := (div_mul_cancel₀ _ hD2.ne').symm
    have hs1n : 0 ≤ s1 := div_nonneg (sub_nonneg.2 hmB) hD1.le
    have k1 : (1 - w) * (dF - dO) * s2 ≤ (1 - w) * (dF - dO) * s1 :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.2 hw1) hD2.le)
    have k2 : (1 - w) * (dF - dO) * s1 ≤ w * (bO - bF) * s1 := mul_le_mul_of_nonneg_right hw hs1n
    nlinarith [e1, e2, k1, k2]

end Population

section Step1

variable {W : World} {C : Contract W}

theorem veiled_step1_drops_liberty {S : Set C.Law} {lC lL : C.Law} (hC : lC ∈ C.feasible) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering lL s b = C.suffering lC s b)
    (hle : ∀ s b, C.suffering lC s b ≤ C.suffering lL s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lC s₀ x < C.suffering lL s₀ x) (hex : ∃ l ∈ S, Step1Veiled.VeiledProtects C l) :
    lL ∉ Step1Veiled.stepVeiled C S :=
  fun h => Step1Veiled.bystander_fails hC hA hle hx (Contract.filterOr_of_exists hex h)

theorem core_step1_keeps_consented_liberty {S : Set C.Law} {lL : C.Law} (hL : lL ∈ S)
    (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l' s b < C.suffering lL s b → C.consents lL s b) :
    lL ∈ Contract.stepSuffering C S :=
  Contract.mem_filterOr hL (Contract.veiledProtects_of_consent h)

end Step1

end PaternalismInfo
end Lex
