import Lex.CriminalGaps
import Lex.Bridges
import Lex.ConstGapsIII
import Lex.ConstGaps
import Lex.VotingMath
import Lex.Cyberspace
import Lex.Polities
import Lex.VeilCheck
import Lex.FoundationAxioms

open Finset Filter

namespace Lex.DerivedConstCourts

open Contract

section Tools

variable {W : World} {C : Contract W}

theorem not_justified_of_pointwise_max {l₁ l₂ lM : C.Law} (hM : lM ∈ C.feasible)
    (h₁ : ∀ s b, C.welfare l₁ s b ≤ C.welfare lM s b) (h₂ : ∀ s b, C.welfare l₂ s b ≤ C.welfare lM s b)
    (s₁ : ∃ s b, C.welfare l₁ s b < C.welfare lM s b) (s₂ : ∃ s b, C.welfare l₂ s b < C.welfare lM s b) :
    ¬ C.Justified l₁ ∧ ¬ C.Justified l₂ :=
  ⟨Contract.not_justified_of_better hM h₁ s₁, Contract.not_justified_of_better hM h₂ s₂⟩

theorem not_superior_of_floor {l l' : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b) {s₀ : C.State}
    {b₀ : W.Being} (hlt : C.welfare l s₀ b₀ < t) : ¬ C.Superior l l' := by
  refine Contract.not_superior_of_lt (chooser_min t) ((eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_)
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · beta_reduce
    rw [min_eq_right (hfl s b)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Contract.weight_pos s b).le
  · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, W.mem_upto.2 hT, ?_⟩
    · beta_reduce
      rw [min_eq_right (hfl s₀ b)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Contract.weight_pos s₀ b).le
    · beta_reduce
      rw [min_eq_right (hfl s₀ b₀), min_eq_left hlt.le]
      exact mul_lt_mul_of_pos_left hlt (Contract.weight_pos s₀ b₀)

theorem sum_le_of_le {f g : C.State → W.Being → ℝ} (h : ∀ s b, f s b ≤ g s b) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (T : ℕ) : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (f s b) ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (g s b) :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (Contract.weight_pos s b).le

theorem sum_lt_of_le_of_lt {f g : C.State → W.Being → ℝ} (h : ∀ s b, f s b ≤ g s b) {s₀ : C.State} {b₀ : W.Being}
    (hlt : f s₀ b₀ < g s₀ b₀) {T : ℕ} (hT : W.gen b₀ ≤ T) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (f s b) <
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (g s b) := by
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h s₀ b) (Contract.weight_pos s₀ b).le) ?_
  exact ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (Contract.weight_pos s₀ b₀)⟩

end Tools

section Request

variable {W : World} {C : Contract W}

theorem request_dissolves_band {lN lH lR : C.Law} (d : C.State → W.Being → ℝ)
    (hH : ∀ s b, C.welfare lH s b = C.welfare lN s b + d s b)
    (hR : ∀ s b, C.welfare lR s b = C.welfare lN s b + max (d s b) 0)
    (hRf : lR ∈ C.feasible) (hgain : ∃ s b, 0 < d s b) (hloss : ∃ s b, d s b < 0) :
    ¬ C.Justified lN ∧ ¬ C.Justified lH := by
  refine not_justified_of_pointwise_max hRf (fun s b => ?_) (fun s b => ?_) ?_ ?_
  · rw [hR]; linarith [le_max_right (d s b) 0]
  · rw [hR, hH]; linarith [le_max_left (d s b) 0]
  · obtain ⟨s, b, h⟩ := hgain
    exact ⟨s, b, by rw [hR, max_eq_left h.le]; linarith⟩
  · obtain ⟨s, b, h⟩ := hloss
    exact ⟨s, b, by rw [hR, hH, max_eq_right h.le]; linarith⟩

theorem request_not_beaten {lN lH lR : C.Law} (d : C.State → W.Being → ℝ)
    (hH : ∀ s b, C.welfare lH s b = C.welfare lN s b + d s b)
    (hR : ∀ s b, C.welfare lR s b = C.welfare lN s b + max (d s b) 0) :
    ¬ C.Superior lN lR ∧ ¬ C.Superior lH lR :=
  ⟨Contract.not_superior_of_le fun s b => by rw [hR]; linarith [le_max_right (d s b) 0],
    Contract.not_superior_of_le fun s b => by rw [hR, hH]; linarith [le_max_left (d s b) 0]⟩

end Request

section Fine

variable {W : World} {C : Contract W}

structure ImpossibleFine (C : Contract W) (lD lN : C.Law) where
  G : Finset W.Being
  fine : C.State → W.Being → ℝ
  recv : C.State → W.Being → ℝ
  enf : C.State → W.Being → ℝ
  enf_nonneg : ∀ s b, 0 ≤ enf s b
  wel : ∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - fine s b + recv s b - enf s b
  out : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b
  zero_sum : ∀ s, ∑ b ∈ G, C.chance b * (recv s b - fine s b) = 0

namespace ImpossibleFine

variable {lD lN : C.Law} (F : ImpossibleFine C lD lN)

theorem levy_rejects {lL : C.Law} (hLf : lL ∈ C.feasible)
    (hL : ∀ s, ∀ b ∈ F.G, C.welfare lL s b = C.welfare lN s b - F.fine s b + F.recv s b)
    (hLout : ∀ s b, b ∉ F.G → C.welfare lL s b = C.welfare lN s b)
    (henf : ∃ s, ∃ b ∈ F.G, 0 < F.enf s b) : ¬ C.Justified lD := by
  refine Contract.not_justified_of_better hLf (fun s b => ?_) ?_
  · by_cases hb : b ∈ F.G
    · rw [F.wel s b hb, hL s b hb]; linarith [F.enf_nonneg s b]
    · rw [F.out s b hb, hLout s b hb]
  · obtain ⟨s, b, hb, h⟩ := henf
    exact ⟨s, b, by rw [F.wel s b hb, hL s b hb]; linarith⟩

theorem netGain_eq : ∀ᶠ T in atTop, Contract.netGain C lD lN T =
    - ∑ s ∈ C.states, C.prob s * ∑ b ∈ F.G, C.chance b * F.enf s b := by
  refine (Contract.netGain_eq_group F.G F.out).mono fun T hT => ?_
  rw [hT, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∑ b ∈ F.G, C.chance b * (C.welfare lD s b - C.welfare lN s b) =
      ∑ b ∈ F.G, C.chance b * (F.recv s b - F.fine s b) - ∑ b ∈ F.G, C.chance b * F.enf s b := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [F.wel s b hb]; ring
  rw [e, F.zero_sum s]
  ring

theorem netGain_neg (henf : ∃ s, ∃ b ∈ F.G, 0 < F.enf s b) : ∀ᶠ T in atTop, Contract.netGain C lD lN T < 0 := by
  obtain ⟨s₀, b₀, hb₀, h⟩ := henf
  have hpos : 0 < ∑ s ∈ C.states, C.prob s * ∑ b ∈ F.G, C.chance b * F.enf s b := by
    refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (Finset.sum_nonneg fun b _ =>
      mul_nonneg (C.chance_pos b).le (F.enf_nonneg s b))) ⟨s₀, C.mem_states s₀, ?_⟩
    refine mul_pos (C.prob_pos s₀) (Finset.sum_pos' (fun b _ =>
      mul_nonneg (C.chance_pos b).le (F.enf_nonneg s₀ b)) ⟨b₀, hb₀, mul_pos (C.chance_pos b₀) h⟩)
  exact F.netGain_eq.mono fun T hT => by rw [hT]; linarith

theorem impossible_fine_rejected (hNf : lN ∈ C.feasible) {lo hi : ℝ} (hB : Contract.Banded C lD lN lo hi)
    (hlh : lo < hi) (henf : ∃ s, ∃ b ∈ F.G, 0 < F.enf s b) : ¬ C.Justified lD :=
  Contract.not_justified_of_banded hNf hB hlh (F.netGain_neg henf)

end ImpossibleFine

end Fine

section Presumption

variable {W : World} {C : Contract W}

theorem hybrid_dominates {lAge lTest lHyb : C.Law} (X : Elections.Proxy C lAge lTest)
    (hH : ∀ s b, C.welfare lTest s b + X.c b - min (X.c b) (X.m b) ≤ C.welfare lHyb s b)
    (hf : lHyb ∈ C.feasible) [Nonempty C.State] :
    ((∃ b, X.c b < X.m b) → ¬ C.Justified lAge) ∧ ((∃ b, X.m b < X.c b) → ¬ C.Justified lTest) := by
  have s₀ : C.State := Classical.arbitrary _
  constructor
  · rintro ⟨b₀, hb⟩
    refine Contract.not_justified_of_better hf (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · rw [X.wel]; linarith [hH s b, min_le_right (X.c b) (X.m b)]
    · rw [X.wel]; linarith [hH s₀ b₀, min_eq_left hb.le]
  · rintro ⟨b₀, hb⟩
    refine Contract.not_justified_of_better hf (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · linarith [hH s b, min_le_left (X.c b) (X.m b)]
    · linarith [hH s₀ b₀, min_eq_right hb.le]

theorem hybrid_not_beaten {lAge lTest lHyb : C.Law} (X : Elections.Proxy C lAge lTest)
    (hH : ∀ s b, C.welfare lTest s b + X.c b - min (X.c b) (X.m b) ≤ C.welfare lHyb s b) :
    ¬ C.Superior lAge lHyb ∧ ¬ C.Superior lTest lHyb :=
  ⟨Contract.not_superior_of_le fun s b => by rw [X.wel]; linarith [hH s b, min_le_right (X.c b) (X.m b)],
    Contract.not_superior_of_le fun s b => by linarith [hH s b, min_le_left (X.c b) (X.m b)]⟩

end Presumption

section Panel

variable {W : World} {C : Contract W}

open ConstPremises

open Classical in

structure CostlyPanel (C : Contract W) (lS lP : C.Law) where
  ES : C.State → Prop
  EP : C.State → Prop
  x : W.Being → ℝ
  y : W.Being → ℝ
  kS : W.Being → ℝ
  kP : W.Being → ℝ
  welS : ∀ s b, C.welfare lS s b = (if ES s then x b else y b) - kS b
  welP : ∀ s b, C.welfare lP s b = (if EP s then x b else y b) - kP b
  x_le_y : ∀ b, x b ≤ y b

open Classical in

theorem sum_twoOutcome (E : C.State → Prop) (x y : W.Being → ℝ) (T : ℕ) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (if E s then x b else y b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (y b) + evMass C E * gap C φ x y T := by
  unfold evMass gap
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hs : E s <;> simp only [hs, ↓reduceIte] <;> ring

theorem gap_nonpos {x y : W.Being → ℝ} (hxy : ∀ b, x b ≤ y b) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    gap C φ x y T ≤ 0 :=
  Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le (sub_nonpos.2 (hφ.1 (hxy b)))

namespace CostlyPanel

variable {lS lP : C.Law} (P : CostlyPanel C lS lP)

open Classical in

theorem value_S (T : ℕ) (φ : ℝ → ℝ) : C.value T φ lS =
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (P.y b - P.kS b) +
      evMass C P.ES * gap C φ (fun b => P.x b - P.kS b) (fun b => P.y b - P.kS b) T := by
  rw [← sum_twoOutcome]
  unfold Contract.value
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [P.welS]
  by_cases hs : P.ES s <;> simp [hs]

open Classical in

theorem value_P_le {φ : ℝ → ℝ} (hφ : Chooser φ) (hk : ∀ b, P.kP b ≤ P.kS b) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (P.y b - P.kS b) +
      evMass C P.EP * gap C φ (fun b => P.x b - P.kS b) (fun b => P.y b - P.kS b) T ≤ C.value T φ lP := by
  rw [← sum_twoOutcome]
  unfold Contract.value
  refine sum_le_of_le (fun s b => ?_) hφ T
  rw [P.welP]
  by_cases hs : P.EP s <;> simp [hs] <;> linarith [hk b]

theorem panel_superior_of_cheaper (hk : ∀ b, P.kP b ≤ P.kS b) (hlt : ∃ b, P.x b < P.y b)
    (hm : evMass C P.EP < evMass C P.ES) : C.Superior lP lS := by
  have hxy : ∀ b, P.x b - P.kS b ≤ P.y b - P.kS b := fun b => by linarith [P.x_le_y b]
  refine ⟨Prefers.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [P.value_S]
    have h1 := P.value_P_le hφ hk T
    have h2 := gap_nonpos (C := C) hxy hφ T
    nlinarith [mul_le_mul_of_nonpos_right hm.le h2]
  · obtain ⟨b₀, hb₀⟩ := hlt
    refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
    rw [P.value_S]
    have h1 := P.value_P_le chooser_id hk T
    have h2 : gap C id (fun b => P.x b - P.kS b) (fun b => P.y b - P.kS b) T < 0 := by
      refine Finset.sum_neg' (fun b _ => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le
        (sub_nonpos.2 (hxy b))) ⟨b₀, W.mem_upto.2 hT, mul_neg_of_pos_of_neg (C.chance_pos b₀) ?_⟩
      simp only [id]; linarith
    nlinarith [mul_lt_mul_of_neg_right hm h2]

theorem panel_superior_of_cost_saving (hk : ∀ b, P.kP b ≤ P.kS b) {b₀ : W.Being} (hk' : P.kP b₀ < P.kS b₀)
    (hm : evMass C P.EP ≤ evMass C P.ES) [Nonempty C.State] : C.Superior lP lS := by
  classical
  have hxy : ∀ b, P.x b - P.kS b ≤ P.y b - P.kS b := fun b => by linarith [P.x_le_y b]
  refine ⟨Prefers.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [P.value_S]
    have h1 := P.value_P_le hφ hk T
    have h2 := gap_nonpos (C := C) hxy hφ T
    nlinarith [mul_le_mul_of_nonpos_right hm h2]
  · have s₀ : C.State := Classical.arbitrary _
    refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
    rw [P.value_S]
    have h2 := gap_nonpos (C := C) hxy chooser_id T
    have h3 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
        id (if P.EP s then P.x b - P.kS b else P.y b - P.kS b) < C.value T id lP := by
      unfold Contract.value
      refine sum_lt_of_le_of_lt (s₀ := s₀) (b₀ := b₀) (fun s b => ?_) ?_ hT
      · rw [P.welP]; by_cases hs : P.EP s <;> simp [hs] <;> linarith [hk b]
      · rw [P.welP]; by_cases hs : P.EP s₀ <;> simp [hs] <;> linarith
    rw [sum_twoOutcome] at h3
    nlinarith [mul_le_mul_of_nonpos_right hm h2]

theorem panel_not_superior_of_dearer_at_floor {b₀ : W.Being}
    (hfloor : ∀ s b, P.x b₀ - P.kS b₀ ≤ C.welfare lS s b) (hk : P.kS b₀ < P.kP b₀) (hEP : ∃ s, P.EP s) :
    ¬ C.Superior lP lS := by
  classical
  obtain ⟨s₀, hs₀⟩ := hEP
  refine not_superior_of_floor hfloor (s₀ := s₀) (b₀ := b₀) ?_
  rw [P.welP]
  simp only [hs₀, ↓reduceIte]
  linarith

end CostlyPanel

theorem panel_prefers_iff_of_banded {lS lP : C.Law} {lo hi : ℝ} (hB : Contract.Banded C lS lP lo hi)
    (hlh : lo < hi) : C.Prefers lP lS ↔ ∀ᶠ T in atTop, 0 ≤ Contract.netGain C lP lS T := by
  constructor
  · intro h
    exact (Contract.netGain_nonpos_of_prefers h).mono fun T hT => by
      rw [Contract.netGain_swap]; linarith
  · intro h
    exact Contract.prefers_of_banded hB hlh (h.mono fun T hT => by rw [Contract.netGain_swap]; linarith)

theorem panel_superior_of_banded {lS lP : C.Law} {lo hi : ℝ} (hB : Contract.Banded C lS lP lo hi)
    (hlh : lo < hi) (hnet : ∀ᶠ T in atTop, 0 < Contract.netGain C lP lS T) : C.Superior lP lS :=
  ⟨(panel_prefers_iff_of_banded hB hlh).2 (hnet.mono fun _ h => h.le), id, chooser_id, hnet.mono fun T hT => by
    have := Contract.value_id_sub (C := C) lP lS T
    linarith⟩

end Panel

section Publicity

variable {W : World} {C : Contract W}

theorem publicity_superior_iff {lC lP : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lC lP o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lC lP lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lC lP lo) (hA : 0 < A) :
    C.Superior lP lC ↔ Contract.honestTotal C o hon ≤ Contract.pBad C o * A :=
  CriminalGaps.rule_superior_iff hE hB hlh hd hA

theorem publicity_two_law_menu {lC lP : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lC lP o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lC lP lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lC lP lo) (hA : 0 < A) (hmenu : C.feasible = {lC, lP}) :
    C.Justified lP ∧ (C.Justified lC ↔ Contract.pBad C o * A < Contract.honestTotal C o hon) := by
  refine ⟨(General.justified_iff_of_eq_pair hmenu).2.2
    (CriminalGaps.rule_never_rejected hE (CriminalGaps.gainsFrom_of_banded hB) hd hA), ?_⟩
  rw [← CriminalGaps.standard_not_rejected_iff hE hB hlh hd hA]
  exact (General.justified_iff_of_eq_pair hmenu).1

end Publicity

section Covers

variable {W : World} {C : Contract W}

abbrev onMenu (C : Contract W) (S : Set C.Law) : Contract W :=
  { C with feasible := S, without := fun l _ => l, without_feasible := fun _ _ h _ => h }

theorem justifiedWithin_of_onMenu {F : Set C.Law} {l : C.Law}
    (h : (onMenu C {l | l ∈ C.feasible ∧ l ∈ F}).Justified l) : C.JustifiedWithin F l :=
  ⟨h.1.1, h.1.2, fun l' hl' hF => h.2 l' ⟨hl', hF⟩⟩

def expOn (E : Concentration.Exposure C) (S : Set C.Law) : Concentration.Exposure (onMenu C S) :=
  ⟨E.exposed, E.p, E.uniform, E.inhabited⟩

def capOn {E : Concentration.Exposure C} (K : Concentration.CapLaws E) (S : Set C.Law)
    (hS : ∀ x ∈ K.grid, K.law x ∈ S) : Concentration.CapLaws (expOn E S) :=
  ⟨K.d, K.grid, K.grid_nonempty, K.law, K.gain, K.harm, hS, K.gives, K.capped, K.binds⟩

def capMenu {E : Concentration.Exposure C} (K : Concentration.CapLaws E) : Set C.Law :=
  {l | l ∈ C.feasible ∧ l ∈ {l | ∃ x ∈ K.grid, l = K.law x}}

theorem cap_justified_of_covers {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hP : Concentration.ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (hcov : Bridges.Covers C {l | ∃ x ∈ K.grid, l = K.law x}) {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) :
    C.Justified (K.law (Concentration.lowCap (Concentration.capValue φ E.p K.gain K.harm) K.grid
      K.grid_nonempty)) := by
  have hS : ∀ x ∈ K.grid, K.law x ∈ capMenu K := fun x hx => ⟨K.feasible x hx, x, hx, rfl⟩
  have h := (capOn K (capMenu K) hS).lowCap_justified ⟨hP.gain_mono, hP.harm_nonneg⟩ hp hp1
    (fun l (hl : l ∈ C.feasible ∧ _) => hl.2) hφ hs
  exact Bridges.justified_of_family hcov (justifiedWithin_of_onMenu h)

theorem maximinCap_justified_of_covers {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hD : ∀ x ∈ K.grid, 0 ≤ K.harm x)
    (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ)) (hp : 0 < E.p)
    (hcov : Bridges.Covers C {l | ∃ x ∈ K.grid, l = K.law x}) :
    C.Justified (K.law (K.grid.min' K.grid_nonempty)) := by
  have hS : ∀ x ∈ K.grid, K.law x ∈ capMenu K := fun x hx => ⟨K.feasible x hx, x, hx, rfl⟩
  have h := (capOn K (capMenu K) hS).maximinCap_justified hD hL hp (fun l (hl : l ∈ C.feasible ∧ _) => hl.2)
  exact Bridges.justified_of_family hcov (justifiedWithin_of_onMenu h)

theorem natural_monopoly_of_covers {E : Concentration.Exposure C} {lM lN : C.Law} {B₁ r Bₘ D₁ Dₘ : ℝ}
    (hM : E.Gives lM (B₁ - r) (B₁ - r - D₁)) (hN : E.Gives lN Bₘ (Bₘ - Dₘ)) (hMf : lM ∈ C.feasible)
    (hNf : lN ∈ C.feasible) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁) (hΔ : 0 ≤ B₁ - r - Bₘ) (hp : 0 < E.p)
    (hlo : E.p * (D₁ - Dₘ) < B₁ - r - Bₘ) (hhi : B₁ - r - Bₘ < D₁ - Dₘ)
    (hcov : Bridges.Covers C {lM, lN}) : C.Justified lM ∧ C.Justified lN := by
  set S : Set C.Law := {l | l ∈ C.feasible ∧ l ∈ ({lM, lN} : Set C.Law)}
  have h := ((expOn E S).natural_monopoly (lM := lM) (lN := lN) hM hN ⟨hMf, Or.inl rfl⟩ ⟨hNf, Or.inr rfl⟩ hDm hDD
    hΔ hp).2.2 (fun l (hl : l ∈ C.feasible ∧ _) => hl.2) hlo hhi
  exact ⟨Bridges.justified_of_family hcov (justifiedWithin_of_onMenu h.1),
    Bridges.justified_of_family hcov (justifiedWithin_of_onMenu h.2)⟩

theorem derogation_justified_of_covers {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being}
    {A : ℝ} {hon : C.State → ℝ} (hD : Contract.Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : ConstGapsIII.BelowIndep C o d E A hon) (hfe : lD ∈ C.feasible)
    (hcov : ∀ l ∈ C.feasible, C.Prefers lR l ∨ C.Prefers lD l) : C.Justified lD := by
  refine ⟨hfe, fun l hl hsup => ?_⟩
  rcases hcov l hl with h | h
  · exact hD.not_rejected hA hgt (Contract.superior_of_prefers_of_superior h hsup)
  · exact Contract.superior_irrefl lD (Contract.superior_of_prefers_of_superior h hsup)

end Covers

section Apportionment

open VotingMath Elections

variable {ι : Type*} [Fintype ι]

noncomputable def padPop (e : Fin 4 ↪ ι) (h : ℕ) (p : Fin 4 → ℝ) : ι → ℝ :=
  Function.extend e p fun _ => (∑ i, p i) / h

open Classical in

noncomputable def extra (e : Fin 4 ↪ ι) : ℕ := ((Finset.univ.map e)ᶜ).card

noncomputable def restrict (e : Fin 4 ↪ ι) (f : Method ι) : Method (Fin 4) :=
  fun h p i => if h = 0 then 0 else f (h + extra e) (padPop e h p) (e i)

omit [Fintype ι] in
theorem padPop_e (e : Fin 4 ↪ ι) (h : ℕ) (p : Fin 4 → ℝ) (i : Fin 4) : padPop e h p (e i) = p i :=
  e.injective.extend_apply _ _ i

open Classical in
theorem padPop_out (e : Fin 4 ↪ ι) (h : ℕ) (p : Fin 4 → ℝ) {j : ι} (hj : j ∈ (Finset.univ.map e)ᶜ) :
    padPop e h p j = (∑ i, p i) / h := by
  refine Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => ?_
  rw [Finset.mem_compl] at hj
  exact hj (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)

open Classical in

theorem sum_split (e : Fin 4 ↪ ι) {M : Type*} [AddCommMonoid M] (F : ι → M) :
    ∑ j, F j = ∑ i, F (e i) + ∑ j ∈ (Finset.univ.map e)ᶜ, F j := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e) F, Finset.sum_map]

open Classical in
theorem padPop_sum (e : Fin 4 ↪ ι) (h : ℕ) (p : Fin 4 → ℝ) :
    ∑ j, padPop e h p j = ∑ i, p i + extra e * ((∑ i, p i) / h) := by
  rw [sum_split e, Finset.sum_congr rfl fun i _ => padPop_e e h p i,
    Finset.sum_congr rfl fun j hj => padPop_out e h p hj, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem restrict_quota (e : Fin 4 ↪ ι) {f : Method ι} (hQ : SatisfiesQuota f) : SatisfiesQuota (restrict e f) := by
  classical
  intro h p hp
  by_cases h0 : h = 0
  · subst h0
    refine ⟨by simp [restrict], fun i => ?_⟩
    simp [restrict]
  set S := ∑ i, p i with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hh : (0 : ℝ) < h := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
  have hpad : ∀ j, 0 < padPop e h p j := by
    intro j
    by_cases hj : j ∈ (Finset.univ.map e)ᶜ
    · rw [padPop_out e h p hj]; exact div_pos hSpos hh
    · rw [Finset.mem_compl, not_not, Finset.mem_map] at hj
      obtain ⟨i, -, rfl⟩ := hj
      rw [padPop_e]; exact hp i
  obtain ⟨hsum, hq⟩ := hQ (h + extra e) (padPop e h p) hpad
  have htot : ∑ j, padPop e h p j = S * (h + extra e) / h := by
    rw [padPop_sum, ← hS]; field_simp

  have hone : ∀ j ∈ (Finset.univ.map e)ᶜ, f (h + extra e) (padPop e h p) j = 1 := by
    intro j hj
    refine quota_exact hq j 1 ?_
    rw [htot, padPop_out e h p hj, ← hS]
    have : (0 : ℝ) < h + extra e := by positivity
    push_cast
    field_simp
  refine ⟨?_, fun i => ?_⟩
  · have e1 := sum_split e (f (h + extra e) (padPop e h p))
    rw [hsum, Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one] at e1
    have e2 : ∑ i, restrict e f h p i = ∑ i, f (h + extra e) (padPop e h p) (e i) :=
      Finset.sum_congr rfl fun i _ => by simp [restrict, h0]
    rw [e2]
    unfold extra at e1 ⊢
    omega
  · have := hq (e i)
    rw [htot, padPop_e] at this
    have e3 : ((h + extra e : ℕ) : ℝ) * p i / (S * (h + extra e) / h) = h * p i / S := by
      have : (0 : ℝ) < h + extra e := by positivity
      push_cast
      field_simp
    rw [e3] at this
    simpa [restrict, h0] using this

theorem restrict_unchanged (e : Fin 4 ↪ ι) {f : Method ι} (hn : NoUnchangedTransfer f) :
    NoUnchangedTransfer (restrict e f) := by
  intro h h' p p' i j hij hi hj ⟨h1, h2⟩
  by_cases h0 : h = 0
  · simp [restrict, h0] at h1
  by_cases h0' : h' = 0
  · simp [restrict, h0'] at h2
  simp only [restrict, h0, h0', ↓reduceIte] at h1 h2
  exact hn (h + extra e) (h' + extra e) (padPop e h p) (padPop e h' p') (e i) (e j) (e.injective.ne hij)
    (by rw [padPop_e, padPop_e, hi]) (by rw [padPop_e, padPop_e, hj]) ⟨h1, h2⟩

theorem no_quota_and_monotone_of_embedding (e : Fin 4 ↪ ι) (f : Method ι) (hQ : SatisfiesQuota f)
    (hn : NoUnchangedTransfer f) : False :=
  no_quota_and_monotone (restrict e f) (restrict_quota e hQ) (restrict_unchanged e hn)

theorem no_quota_and_monotone_of_card (hcard : 4 ≤ Fintype.card ι) (f : Method ι) (hQ : SatisfiesQuota f) :
    ¬ NoUnchangedTransfer f ∧ ¬ PopMonotone f ∧ ¬ RelMonotone f := by
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  exact ⟨no_quota_and_monotone_of_embedding e f hQ, fun hm => no_quota_and_monotone_of_embedding e f hQ hm.unchanged,
    fun hm => no_quota_and_monotone_of_embedding e f hQ hm.unchanged⟩

end Apportionment

section Levels

variable {W : World} {C : Contract W}

noncomputable def groupShortfall (C : Contract W) (G : Finset W.Being) (t : ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * max (t - C.welfare l s b) 0

theorem sum_group (G : Finset W.Being) (f : C.State → W.Being → ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ G, f s b = ∑ q : {q // q ∈ C.states ×ˢ G}, f q.1.1 q.1.2 := by
  rw [← Finset.sum_product', ← Finset.sum_coe_sort]

theorem delta_nonneg_iff_levels (G : Finset W.Being) (l l' : C.Law) :
    (∀ φ, Chooser φ → 0 ≤ Contract.delta C G φ l l') ↔
      ∀ s ∈ C.states, ∀ b ∈ G, groupShortfall C G (C.welfare l' s b) l ≤ groupShortfall C G (C.welfare l' s b) l' := by
  have hw : ∀ q : {q // q ∈ C.states ×ˢ G}, 0 ≤ C.prob q.1.1 * C.chance q.1.2 := fun q =>
    mul_nonneg (C.prob_pos _).le (C.chance_pos _).le
  have key := VeilCheck.weak_iff_levels (a := fun q : {q // q ∈ C.states ×ˢ G} => C.welfare l q.1.1 q.1.2)
    (b := fun q : {q // q ∈ C.states ×ˢ G} => C.welfare l' q.1.1 q.1.2) hw hw rfl
  have e : ∀ φ, Contract.delta C G φ l l' = Application.EV φ (fun q : {q // q ∈ C.states ×ˢ G} =>
      C.prob q.1.1 * C.chance q.1.2) (fun q => C.welfare l q.1.1 q.1.2) - Application.EV φ
      (fun q : {q // q ∈ C.states ×ˢ G} => C.prob q.1.1 * C.chance q.1.2) (fun q => C.welfare l' q.1.1 q.1.2) := by
    intro φ
    unfold Contract.delta Application.EV
    rw [← Finset.sum_sub_distrib, ← sum_group G fun s b => C.prob s * C.chance b * φ (C.welfare l s b) -
      C.prob s * C.chance b * φ (C.welfare l' s b)]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
  have e' : ∀ t (m : C.Law), groupShortfall C G t m = Application.shortfall t (fun q : {q // q ∈ C.states ×ˢ G} =>
      C.prob q.1.1 * C.chance q.1.2) fun q => C.welfare m q.1.1 q.1.2 := fun t m =>
    sum_group G fun s b => C.prob s * C.chance b * max (t - C.welfare m s b) 0
  simp only [e, e', sub_nonneg]
  rw [key]
  constructor
  · exact fun h s hs b hb => h ⟨(s, b), Finset.mem_product.2 ⟨hs, hb⟩⟩
  · exact fun h q => h _ (Finset.mem_product.1 q.2).1 _ (Finset.mem_product.1 q.2).2

theorem delta_pos_iff_levels (G : Finset W.Being) (l l' : C.Law) :
    (∃ φ, Chooser φ ∧ 0 < Contract.delta C G φ l l') ↔
      ∃ s ∈ C.states, ∃ b ∈ G, groupShortfall C G (C.welfare l s b) l < groupShortfall C G (C.welfare l s b) l' := by
  have hw : ∀ q : {q // q ∈ C.states ×ˢ G}, 0 ≤ C.prob q.1.1 * C.chance q.1.2 := fun q =>
    mul_nonneg (C.prob_pos _).le (C.chance_pos _).le
  have key := VeilCheck.strict_iff_levels (a := fun q : {q // q ∈ C.states ×ˢ G} => C.welfare l q.1.1 q.1.2)
    (b := fun q : {q // q ∈ C.states ×ˢ G} => C.welfare l' q.1.1 q.1.2) hw hw rfl
  have e : ∀ φ, Contract.delta C G φ l l' = Application.EV φ (fun q : {q // q ∈ C.states ×ˢ G} =>
      C.prob q.1.1 * C.chance q.1.2) (fun q => C.welfare l q.1.1 q.1.2) - Application.EV φ
      (fun q : {q // q ∈ C.states ×ˢ G} => C.prob q.1.1 * C.chance q.1.2) (fun q => C.welfare l' q.1.1 q.1.2) := by
    intro φ
    unfold Contract.delta Application.EV
    rw [← Finset.sum_sub_distrib, ← sum_group G fun s b => C.prob s * C.chance b * φ (C.welfare l s b) -
      C.prob s * C.chance b * φ (C.welfare l' s b)]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
  have e' : ∀ t (m : C.Law), groupShortfall C G t m = Application.shortfall t (fun q : {q // q ∈ C.states ×ˢ G} =>
      C.prob q.1.1 * C.chance q.1.2) fun q => C.welfare m q.1.1 q.1.2 := fun t m =>
    sum_group G fun s b => C.prob s * C.chance b * max (t - C.welfare m s b) 0
  simp only [e, e', sub_pos]
  rw [key]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, (Finset.mem_product.1 q.2).1, _, (Finset.mem_product.1 q.2).2, hq⟩
  · rintro ⟨s, hs, b, hb, h⟩
    exact ⟨⟨(s, b), Finset.mem_product.2 ⟨hs, hb⟩⟩, h⟩

theorem superior_iff_group_levels {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔
      (∀ s ∈ C.states, ∀ b ∈ G, groupShortfall C G (C.welfare l' s b) l ≤ groupShortfall C G (C.welfare l' s b) l') ∧
      ∃ s ∈ C.states, ∃ b ∈ G, groupShortfall C G (C.welfare l s b) l < groupShortfall C G (C.welfare l s b) l' := by
  rw [← delta_nonneg_iff_levels, ← delta_pos_iff_levels]
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · obtain ⟨T, h1, h2⟩ := ((hp.apply ψ hψ).and (Contract.eventually_value_sub G hout ψ)).exists
      linarith
    · obtain ⟨T, h1, h2⟩ := (hs.and (Contract.eventually_value_sub G hout φ)).exists
      linarith
  · rintro ⟨h, φ, hφ, hpos⟩
    exact ⟨Contract.prefers_of_delta G hout h, φ, hφ,
      (Contract.eventually_value_sub G hout φ).mono fun T hT => by linarith⟩

theorem renewal_superior_iff_levels (R : ExportRenewal.RenewalCost C) :
    C.Superior R.concur R.solo ↔
      (∀ s ∈ C.states, ∀ b ∈ R.S, groupShortfall C R.S (C.welfare R.solo s b) R.concur ≤
          groupShortfall C R.S (C.welfare R.solo s b) R.solo) ∧
      ∃ s ∈ C.states, ∃ b ∈ R.S, groupShortfall C R.S (C.welfare R.concur s b) R.concur <
          groupShortfall C R.S (C.welfare R.concur s b) R.solo :=
  superior_iff_group_levels R.concur_out

end Levels

section Domicile

variable {W : World} {C : Contract W}

open Cyberspace

theorem hardware_vote {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) {lvl : G.Polity → C.Level}
    (hR : Reach C G lvl) (task : C.Task) (E : Finset W.Being) {j : G.Polity} (hjt : (G.terr j).Nonempty) :
    ¬ C.Justified lU ∧
      (k ∈ Contract.electorate C task (lvl j) E ↔ k ∈ E ∧ k ∈ C.affected task ∧ pol x = j ∧ W.party k) := by
  refine ⟨hardware_rule hP hk hj harm hf, ?_⟩
  simp only [Contract.electorate, Finset.mem_filter]
  rw [reach_iff_hardware hR hP hjt, hk]
  simp only [Set.mem_singleton_iff, exists_eq_left]

theorem distributed_vote {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) {lvl : G.Polity → C.Level}
    (hR : Reach C G lvl) (task : C.Task) (E : Finset W.Being) {j : G.Polity} (hjt : (G.terr j).Nonempty) :
    ¬ C.Justified lU ∧
      (k ∈ Contract.electorate C task (lvl j) E ↔
        k ∈ E ∧ k ∈ C.affected task ∧ (∃ y ∈ G.hw k, pol y = j) ∧ W.party k) := by
  refine ⟨unreached_rule_rejected hP hjU hx harm hf, ?_⟩
  simp only [Contract.electorate, Finset.mem_filter]
  rw [reach_iff_hardware hR hP hjt]

end Domicile

section Procedure

open Majority

variable {V : Type*} [Fintype V]

theorem procedure_choice_majority {D : Rule V} :
    (Anonymous D ∧ Neutral D ∧ PositivelyResponsive D) ↔ D = majority :=
  Majority.may

end Procedure

section FinalTie

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [Fintype τ] in

theorem final_tie_no_pick {pick : τ} (hfix : ∀ σ : Equiv.Perm τ, σ pick = pick) {l l' : τ} (hne : l ≠ l') :
    False := by
  have h1 := hfix (Equiv.swap pick l)
  have h2 := hfix (Equiv.swap pick l')
  rw [Equiv.swap_apply_left] at h1 h2
  exact hne (h1.trans h2.symm)

theorem final_tie_draw (ν : τ → ℝ) (hν : ∀ (σ : Equiv.Perm τ) (l : τ), ν (σ l) = ν l) (hsum : ∑ l, ν l = 1)
    (l : τ) : ν l = 1 / Fintype.card τ :=
  FoundationAxioms.fair_draw_perm ν hν hsum l

end FinalTie

end Lex.DerivedConstCourts
