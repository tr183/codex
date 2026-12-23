import Lex.Axioms
import Lex.Assemble
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Simplicity

variable {W : World} {C : Contract W}

noncomputable def uval (C : Contract W) (A : Finset W.Being) (f : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ A, C.prob s * C.chance b * f s b

theorem uval_sub (A : Finset W.Being) (f g : C.State → W.Being → ℝ) :
    uval C A (fun s b => f s b - g s b) = uval C A f - uval C A g := by
  unfold uval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem uval_le (A : Finset W.Being) {f g : C.State → W.Being → ℝ} (h : ∀ s b, f s b ≤ g s b) :
    uval C A f ≤ uval C A g :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h s b) (Contract.weight_pos s b).le

theorem uval_congr (A : Finset W.Being) {f g : C.State → W.Being → ℝ} (h : ∀ s b, f s b = g s b) :
    uval C A f = uval C A g := by
  simp only [uval, h]

theorem eventually_covers (A : Finset W.Being) : ∀ᶠ T in atTop, A ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨A.sup W.gen, fun _ hT _ hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

theorem value_id_sub {l l' : C.Law} (A : Finset W.Being)
    (hout : ∀ s b, b ∉ A → C.welfare l s b = C.welfare l' s b) {T : ℕ} (hT : A ⊆ W.upto T) :
    C.value T id l - C.value T id l' = uval C A (C.welfare l) - uval C A (C.welfare l') := by
  rw [Contract.value_sub_eq_delta A hout id fun b hb => W.mem_upto.1 (hT hb), ← uval_sub]
  simp only [Contract.delta, uval, id]

structure Complexity (C : Contract W) where

  gross : C.Law → C.State → W.Being → ℝ

  cost : C.Law → C.State → W.Being → ℝ
  cost_nonneg : ∀ l s b, 0 ≤ cost l s b
  welfare_eq : ∀ l s b, C.welfare l s b = gross l s b - cost l s b

def Complexity.zero (C : Contract W) : Complexity C where
  gross := C.welfare
  cost _ _ _ := 0
  cost_nonneg _ _ _ := le_rfl
  welfare_eq _ _ _ := (sub_zero _).symm

def SimplerSame (K : Complexity C) (l' l : C.Law) : Prop :=
  (∀ s b, K.gross l' s b = K.gross l s b) ∧ (∀ s b, K.cost l' s b ≤ K.cost l s b) ∧
    ∃ s b, K.cost l' s b < K.cost l s b

def SimplerWeak (K : Complexity C) (l' l : C.Law) : Prop :=
  (∀ s b, K.gross l' s b = K.gross l s b) ∧ ∀ s b, K.cost l' s b ≤ K.cost l s b

def UnnecessarilyComplex (K : Complexity C) (l : C.Law) : Prop :=
  ∃ l' ∈ C.feasible, SimplerSame K l' l

variable {K : Complexity C} {l l' : C.Law}

theorem SimplerWeak.welfare_le (h : SimplerWeak K l' l) (s : C.State) (b : W.Being) :
    C.welfare l s b ≤ C.welfare l' s b := by
  rw [K.welfare_eq, K.welfare_eq, h.1 s b]
  linarith [h.2 s b]

theorem SimplerSame.toWeak (h : SimplerSame K l' l) : SimplerWeak K l' l := ⟨h.1, h.2.1⟩

theorem SimplerSame.paretoBetter (h : SimplerSame K l' l) : C.ParetoBetter l' l := by
  refine ⟨h.toWeak.welfare_le, ?_⟩
  obtain ⟨s, b, hb⟩ := h.2.2
  exact ⟨s, b, by rw [K.welfare_eq, K.welfare_eq, h.1 s b]; linarith⟩

theorem SimplerSame.superior (h : SimplerSame K l' l) : C.Superior l' l :=
  Contract.superior_of_paretoBetter h.paretoBetter

theorem SimplerWeak.prefers (h : SimplerWeak K l' l) : C.Prefers l' l :=
  Contract.prefers_of_le h.welfare_le

theorem not_efficient_of_unnecessarilyComplex (h : UnnecessarilyComplex K l) : ¬ C.Efficient l :=
  fun he => he (h.imp fun _ ⟨hl', hs⟩ => ⟨hl', hs.paretoBetter⟩)

theorem unnecessary_complexity_never_justified (h : UnnecessarilyComplex K l) : ¬ C.Justified l :=
  fun hj => not_efficient_of_unnecessarilyComplex h hj.efficient

theorem justified_not_unnecessarilyComplex (hj : C.Justified l) (K : Complexity C) :
    ¬ UnnecessarilyComplex K l :=
  fun h => unnecessary_complexity_never_justified h hj

theorem justified_of_simplerWeak (hj : C.Justified l) (hf : l' ∈ C.feasible) (h : SimplerWeak K l' l) :
    C.Justified l' :=
  ⟨hf, fun l'' h'' hs => hj.2 l'' h'' (Contract.superior_of_superior_of_prefers hs h.prefers)⟩

structure Detail (C : Contract W) (l l' : C.Law) where
  affected : Finset W.Being
  gain : C.State → W.Being → ℝ
  cost : C.State → W.Being → ℝ
  gain_nonneg : ∀ s b, 0 ≤ gain s b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  gain_out : ∀ s b, b ∉ affected → gain s b = 0
  cost_out : ∀ s b, b ∉ affected → cost s b = 0
  welfare_eq : ∀ s b, C.welfare l' s b = C.welfare l s b + gain s b - cost s b

theorem not_superior_simpler_of_progressive {m : ℝ} (hR : Contract.Regressive C l l' m) {s₀ : C.State}
    {b₀ : W.Being} (h₀ : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) : ¬ C.Superior l l' :=
  Contract.not_superior_of_lt (chooser_min m) (Contract.value_min_lt_of_regressive hR h₀)

theorem not_superior_detailed_of_regressive {m : ℝ} (hR : Contract.Regressive C l' l m) {s₀ : C.State}
    {b₀ : W.Being} (h₀ : C.welfare l' s₀ b₀ < C.welfare l s₀ b₀) : ¬ C.Superior l' l :=
  Contract.not_superior_of_lt (chooser_min m) (Contract.value_min_lt_of_regressive hR h₀)

namespace Detail

variable (D : Detail C l l')

noncomputable def accuracy : ℝ := uval C D.affected D.gain

noncomputable def burden : ℝ := uval C D.affected D.cost

theorem welfare_out {s : C.State} {b : W.Being} (hb : b ∉ D.affected) : C.welfare l s b = C.welfare l' s b := by
  rw [D.welfare_eq, D.gain_out s b hb, D.cost_out s b hb]
  ring

theorem count_sub : uval C D.affected (C.welfare l') - uval C D.affected (C.welfare l) = D.accuracy - D.burden := by
  rw [← uval_sub, accuracy, burden, ← uval_sub]
  exact uval_congr _ fun s b => by rw [D.welfare_eq]; ring

theorem value_sub {T : ℕ} (hT : D.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l = D.accuracy - D.burden := by
  rw [value_id_sub D.affected (fun s b hb => (D.welfare_out hb).symm) hT, D.count_sub]

theorem eventually_value_sub : ∀ᶠ T in atTop, C.value T id l' - C.value T id l = D.accuracy - D.burden :=
  (eventually_covers D.affected).mono fun _ hT => D.value_sub hT

theorem eventually_netGain : ∀ᶠ T in atTop, Contract.netGain C l l' T = D.burden - D.accuracy :=
  D.eventually_value_sub.mono fun T hT => by rw [← Contract.value_id_sub]; linarith

theorem eventually_netGain' : ∀ᶠ T in atTop, Contract.netGain C l' l T = D.accuracy - D.burden :=
  D.eventually_value_sub.mono fun T hT => by rw [← Contract.value_id_sub]; exact hT

theorem util_prefers_iff : (∀ᶠ T in atTop, C.value T id l ≤ C.value T id l') ↔ D.burden ≤ D.accuracy :=
  General.eventually_le_iff_of_sub D.eventually_value_sub

theorem util_strict_iff : (∀ᶠ T in atTop, C.value T id l < C.value T id l') ↔ D.burden < D.accuracy :=
  General.eventually_lt_iff_of_sub D.eventually_value_sub

theorem not_superior_simpler (h : D.burden < D.accuracy) : ¬ C.Superior l l' :=
  Contract.not_superior_of_lt chooser_id (D.util_strict_iff.2 h)

theorem not_superior_detailed (h : D.accuracy < D.burden) : ¬ C.Superior l' l :=
  Contract.not_superior_of_lt chooser_id (D.eventually_value_sub.mono fun T hT => by linarith)

theorem superior_iff {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : C.Superior l' l ↔ D.burden ≤ D.accuracy := by
  rw [Contract.superior_iff_of_regressive hR hg]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and D.eventually_netGain).exists
    linarith
  · intro h
    exact D.eventually_netGain.mono fun T hT => by linarith

theorem simpler_superior_iff {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : C.Superior l l' ↔ D.accuracy ≤ D.burden := by
  rw [Contract.superior_iff_of_regressive hR hc]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and D.eventually_netGain').exists
    linarith
  · intro h
    exact D.eventually_netGain'.mono fun T hT => by linarith

theorem not_justified_simpler {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) (hw : D.burden ≤ D.accuracy) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf ((D.superior_iff hR hg).2 hw)

theorem not_justified_detailed {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) (hw : D.accuracy ≤ D.burden) (hf : l ∈ C.feasible) :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hf ((D.simpler_superior_iff hR hc).2 hw)

theorem two_laws_progressive {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (htwo : ∀ x ∈ C.feasible, x = l ∨ x = l') :
    (C.Justified l ↔ D.accuracy < D.burden) ∧ C.Justified l' := by
  refine ⟨(General.justified_iff_of_pair hl hl' htwo).trans ((not_congr (D.superior_iff hR hg)).trans not_le),
    (General.justified_iff_of_pair hl' hl fun x hx => (htwo x hx).symm).2 ?_⟩
  obtain ⟨s, b, h⟩ := hg
  exact not_superior_simpler_of_progressive hR h

theorem two_laws_regressive {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (htwo : ∀ x ∈ C.feasible, x = l ∨ x = l') :
    (C.Justified l' ↔ D.burden < D.accuracy) ∧ C.Justified l := by
  refine ⟨(General.justified_iff_of_pair hl' hl fun x hx => (htwo x hx).symm).trans
    ((not_congr (D.simpler_superior_iff hR hc)).trans not_le), (General.justified_iff_of_pair hl hl' htwo).2 ?_⟩
  obtain ⟨s, b, h⟩ := hc
  exact not_superior_detailed_of_regressive hR h

theorem paretoBetter_of_no_gain (h0 : ∀ s b, D.gain s b = 0) (hc : ∃ s b, 0 < D.cost s b) :
    C.ParetoBetter l l' := by
  refine ⟨fun s b => by rw [D.welfare_eq, h0]; linarith [D.cost_nonneg s b], ?_⟩
  obtain ⟨s, b, h⟩ := hc
  exact ⟨s, b, by rw [D.welfare_eq, h0]; linarith⟩

end Detail

structure Ladder (C : Contract W) where
  lvl : ℕ → C.Law
  affected : Finset W.Being
  gain : ℕ → C.State → W.Being → ℝ
  cost : ℕ → C.State → W.Being → ℝ
  gain_nonneg : ∀ n s b, 0 ≤ gain n s b
  cost_nonneg : ∀ n s b, 0 ≤ cost n s b
  gain_out : ∀ n s b, b ∉ affected → gain n s b = 0
  cost_out : ∀ n s b, b ∉ affected → cost n s b = 0
  welfare_succ : ∀ n s b, C.welfare (lvl (n + 1)) s b = C.welfare (lvl n) s b + gain n s b - cost n s b

namespace Ladder

variable (L : Ladder C)

def step (n : ℕ) : Detail C (L.lvl n) (L.lvl (n + 1)) where
  affected := L.affected
  gain := L.gain n
  cost := L.cost n
  gain_nonneg := L.gain_nonneg n
  cost_nonneg := L.cost_nonneg n
  gain_out := L.gain_out n
  cost_out := L.cost_out n
  welfare_eq := L.welfare_succ n

noncomputable def U (n : ℕ) : ℝ := uval C L.affected (C.welfare (L.lvl n))

theorem U_succ (n : ℕ) : L.U (n + 1) - L.U n = (L.step n).accuracy - (L.step n).burden :=
  (L.step n).count_sub

theorem welfare_out (n : ℕ) {s : C.State} {b : W.Being} (hb : b ∉ L.affected) :
    C.welfare (L.lvl n) s b = C.welfare (L.lvl 0) s b := by
  induction n with
  | zero => rfl
  | succ k ih => rw [← ih]; exact ((L.step k).welfare_out hb).symm

theorem value_sub {T : ℕ} (hT : L.affected ⊆ W.upto T) (m n : ℕ) :
    C.value T id (L.lvl m) - C.value T id (L.lvl n) = L.U m - L.U n :=
  value_id_sub L.affected (fun s b hb => by rw [L.welfare_out m hb, L.welfare_out n hb]) hT

theorem util_best {K q : ℕ} (hq : IsBest L.U K q) :
    ∀ᶠ T in atTop, ∀ m ≤ K, C.value T id (L.lvl m) ≤ C.value T id (L.lvl q) :=
  (eventually_covers L.affected).mono fun T hT m hm => by
    have h1 := L.value_sub hT m q
    have h2 := hq.2 m hm
    linarith

def Diminishing : Prop :=
  Antitone (fun n => (L.step n).accuracy) ∧ Monotone (fun n => (L.step n).burden)

theorem net_antitone (hD : L.Diminishing) : Antitone fun n => L.U (n + 1) - L.U n := by
  intro a b hab
  show L.U (b + 1) - L.U b ≤ L.U (a + 1) - L.U a
  rw [L.U_succ, L.U_succ]
  have h1 : (L.step b).accuracy ≤ (L.step a).accuracy := hD.1 hab
  have h2 : (L.step a).burden ≤ (L.step b).burden := hD.2 hab
  linarith

theorem best_of_crossing (hD : L.Diminishing) {K q : ℕ} (hqK : q ≤ K)
    (hbefore : 0 < q → (L.step (q - 1)).burden ≤ (L.step (q - 1)).accuracy)
    (hat : (L.step q).accuracy ≤ (L.step q).burden) : IsBest L.U K q := by
  refine isBest_of_crossing (L.net_antitone hD) hqK (fun hq => ?_) ?_
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have h := L.U_succ k
    have h2 : (L.step k).burden ≤ (L.step k).accuracy := hbefore hq
    show L.U k ≤ L.U (k + 1)
    linarith
  · have h := L.U_succ q
    linarith

theorem best_interior {K p : ℕ} (hK : 1 ≤ K) (hfirst : (L.step 0).burden < (L.step 0).accuracy)
    (hlast : (L.step (K - 1)).accuracy < (L.step (K - 1)).burden) (hp : IsBest L.U K p) : 0 < p ∧ p < K := by
  refine isBest_interior hK ?_ ?_ hp
  · have h : L.U 1 - L.U 0 = (L.step 0).accuracy - (L.step 0).burden := L.U_succ 0
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have h := L.U_succ k
    have h2 : (L.step k).accuracy < (L.step k).burden := hlast
    show L.U (k + 1) < L.U k
    linarith

theorem exists_interior_best {K : ℕ} (hK : 1 ≤ K) (hfirst : (L.step 0).burden < (L.step 0).accuracy)
    (hlast : (L.step (K - 1)).accuracy < (L.step (K - 1)).burden) : ∃ q, IsBest L.U K q ∧ 0 < q ∧ q < K := by
  obtain ⟨q, hq⟩ := exists_isLargestBest L.U K
  exact ⟨q, hq.1, L.best_interior hK hfirst hlast hq.1⟩

theorem not_justified_below {q : ℕ} (hfeas : ∀ n ≤ q, L.lvl n ∈ C.feasible)
    (hprog : ∀ n < q, ∃ m, Contract.Regressive C (L.lvl n) (L.lvl (n + 1)) m)
    (hworth : ∀ n < q, (L.step n).burden ≤ (L.step n).accuracy)
    (hgain : ∀ n < q, ∃ s b, C.welfare (L.lvl n) s b < C.welfare (L.lvl (n + 1)) s b)
    {n : ℕ} (hn : n < q) : ¬ C.Justified (L.lvl n) := by
  obtain ⟨m, hR⟩ := hprog n hn
  exact (L.step n).not_justified_simpler hR (hgain n hn) (hworth n hn) (hfeas (n + 1) hn)

theorem not_justified_above {q K : ℕ} (hfeas : ∀ n ≤ K, L.lvl n ∈ C.feasible)
    (hreg : ∀ n, q ≤ n → n < K → ∃ m, Contract.Regressive C (L.lvl (n + 1)) (L.lvl n) m)
    (hnot : ∀ n, q ≤ n → n < K → (L.step n).accuracy ≤ (L.step n).burden)
    (hcost : ∀ n, q ≤ n → n < K → ∃ s b, C.welfare (L.lvl (n + 1)) s b < C.welfare (L.lvl n) s b)
    {n : ℕ} (hqn : q ≤ n) (hnK : n < K) : ¬ C.Justified (L.lvl (n + 1)) := by
  obtain ⟨m, hR⟩ := hreg n hqn hnK
  exact (L.step n).not_justified_detailed hR (hcost n hqn hnK) (hnot n hqn hnK) (hfeas n hnK.le)

end Ladder

structure Drag (C : Contract W) (lvl : ℕ → C.Law) where
  affected : Finset W.Being
  base : ℕ → C.State → W.Being → ℝ
  drag : ℕ → C.State → W.Being → ℝ
  drag_mono : ∀ n s b, drag n s b ≤ drag (n + 1) s b
  welfare_eq : ∀ n s b, C.welfare (lvl n) s b = base n s b - drag n s b
  welfare_out : ∀ n s b, b ∉ affected → C.welfare (lvl n) s b = C.welfare (lvl 0) s b

namespace Drag

variable {lvl : ℕ → C.Law} (D : Drag C lvl)

noncomputable def Ub (n : ℕ) : ℝ := uval C D.affected (D.base n)

noncomputable def Dg (n : ℕ) : ℝ := uval C D.affected (D.drag n)

noncomputable def U (n : ℕ) : ℝ := uval C D.affected (C.welfare (lvl n))

theorem U_eq (n : ℕ) : D.U n = D.Ub n - D.Dg n := by
  unfold U Ub Dg
  rw [← uval_sub]
  exact uval_congr _ fun s b => D.welfare_eq n s b

theorem Dg_mono : Monotone D.Dg :=
  monotone_nat_of_le_succ fun n => uval_le _ fun s b => D.drag_mono n s b

theorem step_le (n : ℕ) : D.U (n + 1) - D.U n ≤ D.Ub (n + 1) - D.Ub n := by
  rw [D.U_eq, D.U_eq]
  have := D.Dg_mono (Nat.le_succ n)
  linarith

theorem value_sub {T : ℕ} (hT : D.affected ⊆ W.upto T) (m n : ℕ) :
    C.value T id (lvl m) - C.value T id (lvl n) = D.U m - D.U n :=
  value_id_sub D.affected (fun s b hb => by rw [D.welfare_out m s b hb, D.welfare_out n s b hb]) hT

theorem lower {K q : ℕ} (hq : IsLargestBest D.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ∀ᶠ T in atTop, C.value T id (lvl m) < C.value T id (lvl q) :=
  (eventually_covers D.affected).mono fun T hT => by
    have h1 := D.value_sub hT m q
    have h2 := sub_lt_of_isLargestBest hq D.Dg_mono hqm hmK
    rw [D.U_eq, D.U_eq] at h1
    linarith

theorem not_superior_above {K q : ℕ} (hq : IsLargestBest D.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ¬ C.Superior (lvl m) (lvl q) :=
  Contract.not_superior_of_lt chooser_id (D.lower hq hqm hmK)

theorem best_le {K p q : ℕ} (hp : IsBest D.U K p) (hq : IsLargestBest D.Ub K q) : p ≤ q := by
  refine le_of_isBest_sub (h := D.Dg) ⟨hp.1, fun m hm => ?_⟩ hq D.Dg_mono
  show D.Ub m - D.Dg m ≤ D.Ub p - D.Dg p
  rw [← D.U_eq, ← D.U_eq]
  exact hp.2 m hm

theorem lt_of_step {q : ℕ} (h : D.Ub q - D.Ub (q - 1) < D.Dg q - D.Dg (q - 1)) : D.U q < D.U (q - 1) := by
  rw [D.U_eq, D.U_eq]
  linarith

theorem not_justified_of_useless {n : ℕ} (huse : ∀ s b, D.base (n + 1) s b ≤ D.base n s b)
    (hrise : ∃ s b, D.drag n s b < D.drag (n + 1) s b) (hf : lvl n ∈ C.feasible) :
    ¬ C.Justified (lvl (n + 1)) := by
  refine Contract.not_justified_of_better hf (fun s b => ?_) ?_
  · rw [D.welfare_eq, D.welfare_eq]
    linarith [huse s b, D.drag_mono n s b]
  · obtain ⟨s, b, h⟩ := hrise
    exact ⟨s, b, by rw [D.welfare_eq, D.welfare_eq]; linarith [huse s b]⟩

end Drag

open Classical in

structure Loopholes (C : Contract W) (lvl : ℕ → C.Law) where
  affected : Finset W.Being
  actors : Finset W.Being
  actor_mem : ∀ a ∈ actors, W.actor a
  honest : ℕ → C.State → W.Being → ℝ
  harm : ℕ → W.Being → W.Being → ℝ
  harm_nonneg : ∀ n a b, 0 ≤ harm n a b
  harm_mono : ∀ n a b, harm n a b ≤ harm (n + 1) a b
  welfare_eq : ∀ n s b, C.welfare (lvl n) s b = honest n s b - ∑ a ∈ actors, if C.bad s a then harm n a b else 0
  welfare_out : ∀ n s b, b ∉ affected → C.welfare (lvl n) s b = C.welfare (lvl 0) s b

namespace Loopholes

variable {lvl : ℕ → C.Law} (X : Loopholes C lvl)

open Classical in

noncomputable def exploit (n : ℕ) (s : C.State) (b : W.Being) : ℝ :=
  ∑ a ∈ X.actors, if C.bad s a then X.harm n a b else 0

theorem exploit_mono (n : ℕ) (s : C.State) (b : W.Being) : X.exploit n s b ≤ X.exploit (n + 1) s b :=
  Finset.sum_le_sum fun a _ => by
    split_ifs
    · exact X.harm_mono n a b
    · exact le_rfl

noncomputable def toDrag : Drag C lvl where
  affected := X.affected
  base := X.honest
  drag := X.exploit
  drag_mono := X.exploit_mono
  welfare_eq := X.welfare_eq
  welfare_out := X.welfare_out

noncomputable def potential (n : ℕ) : ℝ := ∑ a ∈ X.actors, ∑ b ∈ X.affected, C.chance b * X.harm n a b

theorem potential_mono : Monotone X.potential :=
  monotone_nat_of_le_succ fun n => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (X.harm_mono n a b) (C.chance_pos b).le

open Classical in

theorem expected_exploit {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.Dg n = p * X.potential n := by
  calc X.toDrag.Dg n
      = ∑ s ∈ C.states, ∑ b ∈ X.affected, ∑ a ∈ X.actors,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) := by
        simp only [Drag.Dg, uval, toDrag, exploit, Finset.mul_sum]
    _ = ∑ b ∈ X.affected, ∑ s ∈ C.states, ∑ a ∈ X.actors,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) := Finset.sum_comm
    _ = ∑ b ∈ X.affected, ∑ a ∈ X.actors, ∑ s ∈ C.states,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ X.actors, ∑ b ∈ X.affected, ∑ s ∈ C.states,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) := Finset.sum_comm
    _ = ∑ a ∈ X.actors, ∑ b ∈ X.affected, p * (C.chance b * X.harm n a b) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
        have h := Contract.sum_ite_bad (C := C) a (X.harm n a b) 0
        rw [hp a ha] at h
        calc ∑ s ∈ C.states, C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0)
            = C.chance b * ∑ s ∈ C.states, C.prob s * (if C.bad s a then X.harm n a b else 0) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = p * (C.chance b * X.harm n a b) := by rw [h]; ring
    _ = p * X.potential n := by simp only [potential, Finset.mul_sum]

theorem pBad_eq (hE : C.EqualBadChance) {a₀ : W.Being} (ha₀ : a₀ ∈ X.actors) : ∀ a ∈ X.actors, Contract.pBad C a = Contract.pBad C a₀ :=
  fun a ha => hE a a₀ (X.actor_mem a ha) (X.actor_mem a₀ ha₀)

theorem step_exploit {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.Dg (n + 1) - X.toDrag.Dg n = p * (X.potential (n + 1) - X.potential n) := by
  rw [X.expected_exploit hp, X.expected_exploit hp]
  ring

theorem step_exploit_pos (hE : C.EqualBadChance) {a₀ : W.Being} (ha₀ : a₀ ∈ X.actors) {n : ℕ} (hpot : X.potential n < X.potential (n + 1)) :
    X.toDrag.Dg n < X.toDrag.Dg (n + 1) := by
  have h := X.step_exploit (X.pBad_eq hE ha₀) n
  have hpos := mul_pos (Contract.pBad_pos (C := C) (X.actor_mem a₀ ha₀)) (sub_pos.2 hpot)
  linarith

theorem step_value {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.U (n + 1) - X.toDrag.U n =
      (X.toDrag.Ub (n + 1) - X.toDrag.Ub n) - p * (X.potential (n + 1) - X.potential n) := by
  rw [Drag.U_eq, Drag.U_eq]
  have := X.step_exploit hp n
  linarith

theorem potential_nonneg (n : ℕ) : 0 ≤ X.potential n :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (C.chance_pos b).le (X.harm_nonneg n a b)

theorem simpler_when_likelier {p p' : ℝ} (hpp : p ≤ p') {K q r : ℕ}
    (hq : IsLargestBest (fun n => X.toDrag.Ub n - p * X.potential n) K q)
    (hr : IsBest (fun n => X.toDrag.Ub n - p' * X.potential n) K r) : r ≤ q := by
  refine le_of_isBest_sub (h := fun n => (p' - p) * X.potential n) ⟨hr.1, fun m hm => ?_⟩ hq
    fun a b hab => mul_le_mul_of_nonneg_left (X.potential_mono hab) (sub_nonneg.2 hpp)
  have := hr.2 m hm
  simp only at this ⊢
  linarith

theorem U_eq_sub {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.U n = X.toDrag.Ub n - p * X.potential n := by
  rw [Drag.U_eq, X.expected_exploit hp]

theorem step_le (n : ℕ) : X.toDrag.U (n + 1) - X.toDrag.U n ≤ X.toDrag.Ub (n + 1) - X.toDrag.Ub n :=
  X.toDrag.step_le n

theorem lower {K q : ℕ} (hq : IsLargestBest X.toDrag.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ∀ᶠ T in atTop, C.value T id (lvl m) < C.value T id (lvl q) :=
  X.toDrag.lower hq hqm hmK

theorem best_le {K p q : ℕ} (hp : IsBest X.toDrag.U K p) (hq : IsLargestBest X.toDrag.Ub K q) : p ≤ q :=
  X.toDrag.best_le hp hq

theorem useless_branch_rejected {n : ℕ} (huse : ∀ s b, X.honest (n + 1) s b ≤ X.honest n s b) {a b : W.Being}
    (ha : a ∈ X.actors) (hab : X.harm n a b < X.harm (n + 1) a b) (hf : lvl n ∈ C.feasible) :
    ¬ C.Justified (lvl (n + 1)) := by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) (X.actor_mem a ha)
  refine X.toDrag.not_justified_of_useless huse ⟨s, b, ?_⟩ hf
  show X.exploit n s b < X.exploit (n + 1) s b
  unfold exploit
  refine Finset.sum_lt_sum (fun a' _ => ?_) ⟨a, ha, ?_⟩
  · split_ifs
    · exact X.harm_mono n a' b
    · exact le_rfl
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact hab

end Loopholes

open Classical in

structure CourtErrors (C : Contract W) (lvl : ℕ → C.Law) where
  affected : Finset W.Being
  acc : ℕ → W.Being → ℝ
  loss : W.Being → ℝ
  cost : ℕ → C.State → W.Being → ℝ
  wrong : ℕ → C.State → W.Being → Prop
  wrong_mono : ∀ n s b, wrong n s b → wrong (n + 1) s b
  acc_mono : ∀ n b, acc n b ≤ acc (n + 1) b
  stake_nonneg : ∀ b, 0 ≤ acc 0 b + loss b
  welfare_eq : ∀ n s b, C.welfare (lvl n) s b = (if wrong n s b then -loss b else acc n b) - cost n s b
  welfare_out : ∀ n s b, b ∉ affected → C.welfare (lvl n) s b = C.welfare (lvl 0) s b

namespace CourtErrors

variable {lvl : ℕ → C.Law} (E : CourtErrors C lvl)

theorem wrong_of_le {n n' : ℕ} (h : n ≤ n') {s : C.State} {b : W.Being} (hw : E.wrong n s b) :
    E.wrong n' s b := by
  induction n', h using Nat.le_induction with
  | base => exact hw
  | succ k _ ih => exact E.wrong_mono k s b ih

theorem acc_le {n n' : ℕ} (h : n ≤ n') (b : W.Being) : E.acc n b ≤ E.acc n' b :=
  monotone_nat_of_le_succ (fun k => E.acc_mono k b) h

theorem stake_nonneg' (n : ℕ) (b : W.Being) : 0 ≤ E.acc n b + E.loss b := by
  have := E.acc_le (Nat.zero_le n) b
  linarith [E.stake_nonneg b]

open Classical in

noncomputable def errRate (n : ℕ) (b : W.Being) : ℝ := ∑ s ∈ C.states with E.wrong n s b, C.prob s

open Classical in

theorem errRate_mono (b : W.Being) : Monotone fun n => E.errRate n b :=
  monotone_nat_of_le_succ fun n => Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, E.wrong_mono n s b (Finset.mem_filter.1 hs).2⟩)
    (fun s _ _ => (C.prob_pos s).le)

open Classical in

noncomputable def base (n : ℕ) (s : C.State) (b : W.Being) : ℝ :=
  (if E.wrong 0 s b then -E.loss b else E.acc n b) - E.cost n s b

open Classical in

noncomputable def drag (n : ℕ) (s : C.State) (b : W.Being) : ℝ :=
  if E.wrong n s b ∧ ¬ E.wrong 0 s b then E.acc n b + E.loss b else 0

theorem welfare_eq_drag (n : ℕ) (s : C.State) (b : W.Being) :
    C.welfare (lvl n) s b = E.base n s b - E.drag n s b := by
  rw [E.welfare_eq]
  unfold base drag
  by_cases h0 : E.wrong 0 s b
  · rw [ite_eq_left (E.wrong_of_le (Nat.zero_le n) h0), ite_eq_left h0, ite_eq_right fun h => h.2 h0]
    ring
  · by_cases hn : E.wrong n s b
    · rw [ite_eq_left hn, ite_eq_right h0, ite_eq_left ⟨hn, h0⟩]
      ring
    · rw [ite_eq_right hn, ite_eq_right h0, ite_eq_right fun h => hn h.1]
      ring

theorem drag_mono (n : ℕ) (s : C.State) (b : W.Being) : E.drag n s b ≤ E.drag (n + 1) s b := by
  unfold drag
  by_cases h : E.wrong n s b ∧ ¬ E.wrong 0 s b
  · rw [ite_eq_left h, ite_eq_left ⟨E.wrong_mono n s b h.1, h.2⟩]
    linarith [E.acc_mono n b]
  · rw [ite_eq_right h]
    split_ifs
    · exact E.stake_nonneg' (n + 1) b
    · exact le_rfl

noncomputable def toDrag : Drag C lvl where
  affected := E.affected
  base := E.base
  drag := E.drag
  drag_mono := E.drag_mono
  welfare_eq := E.welfare_eq_drag
  welfare_out := E.welfare_out

theorem step_le (n : ℕ) : E.toDrag.U (n + 1) - E.toDrag.U n ≤ E.toDrag.Ub (n + 1) - E.toDrag.Ub n :=
  E.toDrag.step_le n

theorem lower {K q : ℕ} (hq : IsLargestBest E.toDrag.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ∀ᶠ T in atTop, C.value T id (lvl m) < C.value T id (lvl q) :=
  E.toDrag.lower hq hqm hmK

theorem best_le {K p q : ℕ} (hp : IsBest E.toDrag.U K p) (hq : IsLargestBest E.toDrag.Ub K q) : p ≤ q :=
  E.toDrag.best_le hp hq

end CourtErrors

def Dead (K : Complexity C) (l : C.Law) (m : C.Measure) : Prop := SimplerSame K (C.without l m) l

theorem Dead.superior {m : C.Measure} (h : Dead K l m) : C.Superior (C.without l m) l :=
  SimplerSame.superior h

theorem Dead.not_suitable {m : C.Measure} (h : Dead K l m) : ¬ Contract.Suitable C l m := by
  rintro ⟨s, b, hb⟩
  exact absurd (SimplerWeak.welfare_le (SimplerSame.toWeak h) s b) (not_le.2 hb)

theorem justified_no_dead (hj : C.Justified l) (K : Complexity C) (m : C.Measure) (hm : C.inForce l m) :
    ¬ Dead K l m :=
  fun hd => hj.2 _ (C.without_feasible l m hj.1 hm) hd.superior

theorem delete_dead (hl : l ∈ C.feasible) {m : C.Measure} (hm : C.inForce l m) (hd : Dead K l m) :
    C.without l m ∈ C.feasible ∧ C.Superior (C.without l m) l :=
  ⟨C.without_feasible l m hl hm, hd.superior⟩

theorem proportionateV_no_dead (hp : C.ProportionateV l) (K : Complexity C) (m : C.Measure) (hm : C.inForce l m) :
    ¬ Dead K l m :=
  fun hd => hd.not_suitable (hp m hm).1

theorem justified_delete_of_same (hj : C.Justified l) {m : C.Measure} (hm : C.inForce l m)
    (h : ∀ s b, C.welfare (C.without l m) s b = C.welfare l s b) : C.Justified (C.without l m) :=
  Contract.justified_congr hj (C.without_feasible l m hj.1 hm) h

theorem foc_needs_diminishing :
    ∃ g : ℕ → ℝ, g 0 ≤ g 1 ∧ g 2 ≤ g 1 ∧ ¬ IsBest g 3 1 :=
  ⟨fun n => if n = 3 then 5 else if n = 1 then 1 else 0, by norm_num, by norm_num,
    fun h => by have := h.2 3 le_rfl; norm_num at this⟩

theorem rising_drag_needed :
    ∃ g h : ℕ → ℝ, Antitone h ∧ IsLargestBest g 1 0 ∧ IsBest (fun n => g n - h n) 1 1 := by
  refine ⟨fun n => if n = 0 then 0 else -1, fun n => if n = 0 then 2 else 0, ?_, ⟨⟨le_rfl.trans zero_le_one,
    fun m hm => ?_⟩, fun m h1 h2 => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩⟩
  · intro a b hab
    simp only
    split_ifs <;> first | omega | norm_num
  · interval_cases m <;> norm_num
  · interval_cases m
    norm_num
  · interval_cases m <;> norm_num

namespace Models

open Classical

abbrev world : World where
  Being := Fin 2
  Entity := Empty
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party _ h := by cases h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

theorem upto_eq (T : ℕ) : world.upto T = univ :=
  eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le T)

noncomputable abbrev mk (L : Type) (F : Set L) (w : L → Fin 2 → Fin 2 → ℝ) (hw : ∀ l s b, w l s b ≤ 0)
    (inF : L → Prop) (wo : L → L) (hwo : ∀ l, l ∈ F → inF l → wo l ∈ F) : Contract world :=
  Assemble.assemble L F
    { State := Fin 2, states := univ, bad := fun s b => b = s, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨s + 1, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨b + 1, by fin_cases b <;> decide⟩⟩
      standing_split := fun x => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
        exact Finset.card_eq_one.2 ⟨x, by ext; simp⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    { welfare := fun l s b => w l s b, suffering := fun l s b => -w l s b, share := fun _ _ _ => 0
      good := fun _ x e => x + e, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 0, regen := fun _ x => x
      suffering_nonneg := fun l s b => by show 0 ≤ -w l s b; linarith [hw l s b]
      welfare_eq := fun _ _ _ => by simp, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, env_step := fun _ _ _ _ => by simp
      regen_mono := fun _ _ _ h => h, budget := fun _ _ _ _ _ _ => by simp }
    (N := { inForce := fun l _ => inF l, without := fun l _ => wo l
            without_feasible := fun l _ hl hm => hwo l hl hm, checks := fun _ _ _ => False
            needs := fun _ _ => ∅ })

theorem value_mk {L : Type} {F : Set L} {w : L → Fin 2 → Fin 2 → ℝ} {hw : ∀ l s b, w l s b ≤ 0}
    {inF : L → Prop} {wo : L → L} {hwo : ∀ l, l ∈ F → inF l → wo l ∈ F} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk L F w hw inF wo hwo).value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) := by
  simp [Contract.value, upto_eq]

theorem uval_mk {L : Type} {F : Set L} {w : L → Fin 2 → Fin 2 → ℝ} {hw : ∀ l s b, w l s b ≤ 0}
    {inF : L → Prop} {wo : L → L} {hwo : ∀ l, l ∈ F → inF l → wo l ∈ F} (f : Fin 2 → Fin 2 → ℝ) :
    uval (mk L F w hw inF wo hwo) univ f = ∑ s : Fin 2, ∑ b : Fin 2, f s b := by
  simp [uval]

namespace ModelA

inductive Law
  | complex
  | simple
  | shifted
  | crude
  deriving DecidableEq

open Law

noncomputable def gross : Law → Fin 2 → Fin 2 → ℝ
  | crude, s, b => if s = 0 ∧ b = 0 then -3 else 0
  | _, _, _ => 0

noncomputable def cost : Law → Fin 2 → Fin 2 → ℝ
  | complex, _, _ => 1
  | simple, _, _ => 0
  | shifted, _, b => if b = 1 then 3 / 2 else 0
  | crude, _, _ => 0

noncomputable def w (l : Law) (s b : Fin 2) : ℝ := gross l s b - cost l s b

theorem cost_nonneg (l : Law) (s b : Fin 2) : 0 ≤ cost l s b := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [cost]

theorem w_nonpos (l : Law) (s b : Fin 2) : w l s b ≤ 0 := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [w, gross, cost]

noncomputable abbrev c (F : Set Law) : Contract world :=
  mk Law F w w_nonpos (fun _ => False) id (fun _ h _ => h)

theorem value_c (F : Set Law) (T : ℕ) (φ : ℝ → ℝ) (l : Law) :
    (c F).value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) :=
  value_mk T φ l

noncomputable def KA (F : Set Law) : Complexity (c F) where
  gross := gross
  cost := cost
  cost_nonneg := cost_nonneg
  welfare_eq _ _ _ := rfl

theorem simple_simpler (F : Set Law) : SimplerSame (KA F) simple complex :=
  ⟨fun _ _ => rfl, fun s b => by show cost simple s b ≤ cost complex s b; norm_num [cost],
    0, 0, by show cost simple 0 0 < cost complex 0 0; norm_num [cost]⟩

theorem complex_rejected : ¬ (c Set.univ).Justified complex :=
  unnecessary_complexity_never_justified ⟨simple, Set.mem_univ _, simple_simpler _⟩

theorem simple_justified : (c Set.univ).Justified simple :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => by
    show w l s b ≤ w simple s b
    have h : w simple s b = 0 := by simp [w, gross, cost]
    rw [h]
    exact w_nonpos l s b⟩

theorem shift_needed :
    (∀ s b, gross shifted s b = gross complex s b) ∧
    (∑ s : Fin 2, ∑ b : Fin 2, cost shifted s b < ∑ s : Fin 2, ∑ b : Fin 2, cost complex s b) ∧
    cost complex 0 1 < cost shifted 0 1 ∧ (c {complex, shifted}).Justified complex := by
  refine ⟨fun _ _ => rfl, by norm_num [cost, Fin.sum_univ_two], by norm_num [cost], by simp, fun l hl hs => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl
  · exact Contract.superior_irrefl _ hs
  · refine Contract.not_superior_of_lt (chooser_min (-1)) (Eventually.of_forall fun T => ?_) hs
    rw [value_c, value_c]
    norm_num [w, gross, cost, Fin.sum_univ_two, min_def]

theorem effects_needed :
    (∀ s b, cost crude s b < cost complex s b) ∧ gross crude 0 0 < gross complex 0 0 ∧
    (c {complex, crude}).Justified complex := by
  refine ⟨fun _ _ => by norm_num [cost], by norm_num [gross], by simp, fun l hl hs => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl
  · exact Contract.superior_irrefl _ hs
  · refine Contract.not_superior_of_lt (chooser_min (-1)) (Eventually.of_forall fun T => ?_) hs
    rw [value_c, value_c]
    norm_num [w, gross, cost, Fin.sum_univ_two, min_def]

theorem strict_needed :
    SimplerWeak (KA {complex}) complex complex ∧ ¬ SimplerSame (KA {complex}) complex complex ∧
    (c {complex}).Justified complex :=
  ⟨⟨fun _ _ => rfl, fun _ _ => le_rfl⟩, fun h => by obtain ⟨s, b, hb⟩ := h.2.2; exact lt_irrefl _ hb,
    Contract.justified_of_feasible_eq_singleton rfl⟩

theorem feasible_needed : SimplerSame (KA {complex}) simple complex ∧ (c {complex}).Justified complex :=
  ⟨simple_simpler _, Contract.justified_of_feasible_eq_singleton rfl⟩

end ModelA

namespace ModelB1

noncomputable def w (n : ℕ) (s b : Fin 2) : ℝ :=
  if b = 0 then (if n = 0 then -2 else if s = 0 then 0 else -3) else 0

theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  unfold w
  split_ifs <;> norm_num

noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 1) w w_nonpos (fun _ => False) id (fun _ h _ => h)

theorem value_c (T : ℕ) (φ : ℝ → ℝ) (l : ℕ) : c.value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) :=
  value_mk T φ l

noncomputable def gain (n : ℕ) (s b : Fin 2) : ℝ := if n = 0 ∧ s = 0 ∧ b = 0 then 2 else 0

noncomputable def cost (n : ℕ) (s b : Fin 2) : ℝ := if n = 0 ∧ s = 1 ∧ b = 0 then 1 else 0

noncomputable def L : Ladder c where
  lvl n := n
  affected := univ
  gain := gain
  cost := cost
  gain_nonneg n s b := by unfold gain; split_ifs <;> norm_num
  cost_nonneg n s b := by unfold cost; split_ifs <;> norm_num
  gain_out _ _ b hb := absurd (mem_univ b) hb
  cost_out _ _ b hb := absurd (mem_univ b) hb
  welfare_succ n s b := by
    show w (n + 1) s b = w n s b + gain n s b - cost n s b
    rcases n with _ | n <;> fin_cases s <;> fin_cases b <;> norm_num [w, gain, cost]

theorem worth : (L.step 0).burden < (L.step 0).accuracy := by
  show uval c univ (cost 0) < uval c univ (gain 0)
  rw [uval_mk, uval_mk]
  simp only [Fin.sum_univ_two]
  norm_num [gain, cost]

theorem not_progressive : ¬ ∃ m, Contract.Regressive c (L.lvl 0) (L.lvl 1) m := by
  rintro ⟨m, hR⟩
  have h1 := (hR 1 0).1
  have h2 := (hR 0 0).2
  have e1 : c.welfare (L.lvl 0) 1 0 = -2 := by show w 0 1 0 = -2; norm_num [w]
  have e2 : c.welfare (L.lvl 1) 1 0 = -3 := by show w 1 1 0 = -3; norm_num [w]
  have e3 : c.welfare (L.lvl 0) 0 0 = -2 := by show w 0 0 0 = -2; norm_num [w]
  have e4 : c.welfare (L.lvl 1) 0 0 = 0 := by show w 1 0 0 = 0; norm_num [w]
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have h3 := h1 (by norm_num)
  have h4 := h2 (by norm_num)
  linarith

theorem progressive_needed : (L.step 0).burden < (L.step 0).accuracy ∧ c.Justified (L.lvl 0) := by
  refine ⟨worth, show (0 : ℕ) ≤ 1 by norm_num, fun l hl hs => ?_⟩
  have hl1 : l ≤ 1 := hl
  interval_cases l
  · exact Contract.superior_irrefl _ hs
  · refine Contract.not_superior_of_lt (chooser_min (-2)) (Eventually.of_forall fun T => ?_) hs
    rw [value_c, value_c]
    norm_num [w, L, Fin.sum_univ_two, min_def]

end ModelB1

namespace ModelB2

noncomputable def e (n : ℕ) : ℝ := (1 / 2) ^ n

theorem e_succ (n : ℕ) : e (n + 1) = e n / 2 := by
  unfold e
  rw [pow_succ]
  ring

theorem e_pos (n : ℕ) : 0 < e n := by
  unfold e
  positivity

theorem e_anti : Antitone e :=
  antitone_nat_of_succ_le fun n => by rw [e_succ]; linarith [e_pos n]

noncomputable def w (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then -10 - 8 * e n else -(3 / 2) * n

theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  unfold w
  split_ifs
  · linarith [e_pos n]
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 3) w w_nonpos (fun _ => False) id (fun _ h _ => h)

theorem value_c (T : ℕ) (φ : ℝ → ℝ) (l : ℕ) : c.value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) :=
  value_mk T φ l

noncomputable def gain (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then 4 * e n else 0

noncomputable def cost (_n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then 0 else 3 / 2

noncomputable def L : Ladder c where
  lvl n := n
  affected := univ
  gain := gain
  cost := cost
  gain_nonneg n s b := by
    unfold gain
    split_ifs
    · linarith [e_pos n]
    · exact le_rfl
  cost_nonneg n s b := by unfold cost; split_ifs <;> norm_num
  gain_out _ _ b hb := absurd (mem_univ b) hb
  cost_out _ _ b hb := absurd (mem_univ b) hb
  welfare_succ n s b := by
    show w (n + 1) s b = w n s b + gain n s b - cost n s b
    unfold w gain cost
    split_ifs
    · rw [e_succ]
      ring
    · push_cast
      ring

theorem accuracy_eq (n : ℕ) : (L.step n).accuracy = 8 * e n := by
  show uval c univ (gain n) = 8 * e n
  rw [uval_mk]
  simp only [gain, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

theorem burden_eq (n : ℕ) : (L.step n).burden = 3 := by
  show uval c univ (cost n) = 3
  rw [uval_mk]
  norm_num [cost, Fin.sum_univ_two]

theorem diminishing : L.Diminishing := by
  refine ⟨fun a b hab => ?_, fun a b _ => ?_⟩
  · show (L.step b).accuracy ≤ (L.step a).accuracy
    rw [accuracy_eq, accuracy_eq]
    have := e_anti hab
    linarith
  · show (L.step a).burden ≤ (L.step b).burden
    rw [burden_eq, burden_eq]

theorem best : IsBest L.U 3 2 :=
  L.best_of_crossing diminishing (by norm_num)
    (fun _ => by rw [accuracy_eq, burden_eq]; norm_num [e])
    (by rw [accuracy_eq, burden_eq]; norm_num [e])

theorem interior {p : ℕ} (hp : IsBest L.U 3 p) : 0 < p ∧ p < 3 :=
  L.best_interior (by norm_num) (by rw [accuracy_eq, burden_eq]; norm_num [e])
    (by rw [accuracy_eq, burden_eq]; norm_num [e]) hp

theorem progressive (n : ℕ) (hn : n ≤ 1) : Contract.Regressive c (L.lvl n) (L.lvl (n + 1)) (-5) := by
  intro s b
  show Contract.Sorted (-5) (w n s b) (w (n + 1) s b)
  interval_cases n <;> fin_cases b <;> norm_num [Contract.Sorted, w, e]

theorem two_justified : c.Justified (2 : ℕ) := by
  refine ⟨show (2 : ℕ) ≤ 3 by norm_num, fun l hl hs => ?_⟩
  have hl3 : l ≤ 3 := hl
  interval_cases l
  all_goals first
    | exact Contract.superior_irrefl _ hs
    | exact Contract.not_superior_of_lt chooser_id (Eventually.of_forall fun T => by
        rw [value_c, value_c]; norm_num [w, e, Fin.sum_univ_two]) hs

theorem three_justified : c.Justified (3 : ℕ) := by
  refine ⟨show (3 : ℕ) ≤ 3 by norm_num, fun l hl hs => ?_⟩
  have hl3 : l ≤ 3 := hl
  interval_cases l
  all_goals first
    | exact Contract.superior_irrefl _ hs
    | exact Contract.not_superior_of_lt (chooser_min (-5)) (Eventually.of_forall fun T => by
        rw [value_c, value_c]; norm_num [w, e, Fin.sum_univ_two, min_def]) hs

theorem justified_iff (n : ℕ) (hn : n ≤ 3) : c.Justified n ↔ 2 ≤ n := by
  have below : ∀ k < 2, ¬ c.Justified (L.lvl k) := fun k hk =>
    L.not_justified_below (q := 2) (fun j hj => show j ≤ 3 by omega)
      (fun j hj => ⟨-5, progressive j (by omega)⟩)
      (fun j hj => by rw [accuracy_eq, burden_eq]; interval_cases j <;> norm_num [e])
      (fun j hj => ⟨0, 0, by show w j 0 0 < w (j + 1) 0 0; interval_cases j <;> norm_num [w, e]⟩) hk
  interval_cases n
  · exact iff_of_false (below 0 (by norm_num)) (by norm_num)
  · exact iff_of_false (below 1 (by norm_num)) (by norm_num)
  · exact iff_of_true two_justified (by norm_num)
  · exact iff_of_true three_justified (by norm_num)

end ModelB2

namespace ModelC

noncomputable def hv : ℕ → ℝ
  | 0 => -8
  | 1 => -3
  | 2 => -2
  | _ => -3

theorem hv_nonpos (n : ℕ) : hv n ≤ 0 := by
  rcases n with _ | _ | _ | n <;> norm_num [hv]

noncomputable def honest (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then hv n else 0

noncomputable def harm (n : ℕ) (a b : Fin 2) : ℝ := if b = a then 0 else 3 * n

noncomputable def w (n : ℕ) (s b : Fin 2) : ℝ := honest n s b - harm n s b

theorem honest_nonpos (n : ℕ) (s b : Fin 2) : honest n s b ≤ 0 := by
  unfold honest
  split_ifs
  · exact hv_nonpos n
  · exact le_rfl

theorem harm_nonneg (n : ℕ) (a b : Fin 2) : 0 ≤ harm n a b := by
  unfold harm
  split_ifs
  · exact le_rfl
  · positivity

theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  unfold w
  linarith [honest_nonpos n s b, harm_nonneg n s b]

noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 3) w w_nonpos (fun _ => False) id (fun _ h _ => h)

noncomputable def X : Loopholes c (fun n => n) where
  affected := univ
  actors := univ
  actor_mem _ _ := trivial
  honest := honest
  harm := harm
  harm_nonneg := harm_nonneg
  harm_mono n a b := by
    unfold harm
    split_ifs
    · exact le_rfl
    · push_cast
      linarith
  welfare_eq n s b := by
    rw [Fin.sum_univ_two]
    fin_cases s <;> fin_cases b <;> simp [w, honest, harm]
  welfare_out _ _ b hb := absurd (mem_univ b) hb

theorem pBad_one (a : Fin 2) : Contract.pBad c a = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases a <;> simp

theorem Dg_eq (n : ℕ) : X.toDrag.Dg n = 6 * n := by
  rw [X.expected_exploit (p := 1) fun a _ => pBad_one a]
  simp [Loopholes.potential, X, harm, Fin.sum_univ_two]
  ring

theorem Ub_eq (n : ℕ) : X.toDrag.Ub n = 2 * hv n := by
  show uval c univ (honest n) = 2 * hv n
  rw [uval_mk]
  simp [honest]

theorem U_eq' (n : ℕ) : X.toDrag.U n = 2 * hv n - 6 * n := by
  rw [Drag.U_eq, Ub_eq, Dg_eq]

theorem honest_best : IsLargestBest X.toDrag.Ub 3 2 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, fun m h1 h2 => ?_⟩
  · rw [Ub_eq, Ub_eq]
    interval_cases m <;> norm_num [hv]
  · rw [Ub_eq, Ub_eq]
    interval_cases m
    norm_num [hv]

theorem G_best : IsBest X.toDrag.U 3 1 ∧ X.toDrag.U 2 < X.toDrag.U 1 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, ?_⟩
  · rw [U_eq', U_eq']
    interval_cases m <;> norm_num [hv]
  · rw [U_eq', U_eq']
    norm_num [hv]

theorem three_rejected : ¬ c.Justified (3 : ℕ) :=
  X.useless_branch_rejected (n := 2)
    (fun s b => by
      show honest 3 s b ≤ honest 2 s b
      unfold honest
      split_ifs <;> norm_num [hv])
    (a := 0) (b := 1) (mem_univ 0) (by show harm 2 0 1 < harm 3 0 1; norm_num [harm])
    (show (2 : ℕ) ≤ 3 by norm_num)

end ModelC

namespace ModelD

noncomputable def av : ℕ → ℝ
  | 0 => -8
  | 1 => -4
  | 2 => -2
  | _ => -1

theorem av_nonpos (n : ℕ) : av n ≤ 0 := by
  rcases n with _ | _ | _ | n <;> norm_num [av]

theorem av_mono (n : ℕ) : av n ≤ av (n + 1) := by
  rcases n with _ | _ | _ | n <;> norm_num [av]

def wrongM (n : ℕ) (s b : Fin 2) : Prop := b = 0 ∧ s = 0 ∧ 2 ≤ n

noncomputable def accM (n : ℕ) (b : Fin 2) : ℝ := if b = 0 then av n else 0

noncomputable def lossM (b : Fin 2) : ℝ := if b = 0 then 8 else 0

noncomputable def costM (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then 0 else 3 / 2 * n

noncomputable def w (n : ℕ) (s b : Fin 2) : ℝ :=
  (if b = 0 ∧ s = 0 ∧ 2 ≤ n then -lossM b else accM n b) - costM n s b

theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  have h1 : 0 ≤ costM n s b := by
    unfold costM
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : accM n b ≤ 0 := by
    unfold accM
    split_ifs
    · exact av_nonpos n
    · exact le_rfl
  have h3 : 0 ≤ lossM b := by unfold lossM; split_ifs <;> norm_num
  unfold w
  split_ifs <;> linarith

noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 3) w w_nonpos (fun _ => False) id (fun _ h _ => h)

noncomputable def E : CourtErrors c (fun n => n) where
  affected := univ
  acc := accM
  loss := lossM
  cost := costM
  wrong := wrongM
  wrong_mono _ _ _ h := ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩
  acc_mono n b := by
    unfold accM
    split_ifs
    · exact av_mono n
    · exact le_rfl
  stake_nonneg b := by unfold accM lossM; split_ifs <;> norm_num [av]
  welfare_eq n s b := by
    show w n s b = _
    unfold w
    by_cases h : b = 0 ∧ s = 0 ∧ 2 ≤ n
    · rw [ite_eq_left h, ite_eq_left (show wrongM n s b from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ wrongM n s b from h)]
  welfare_out _ _ b hb := absurd (mem_univ b) hb

theorem errRate_rises : E.errRate 1 0 < E.errRate 2 0 := by
  unfold CourtErrors.errRate
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [E, wrongM]

theorem Ub_eq (n : ℕ) : E.toDrag.Ub n = 2 * av n - 3 * n := by
  show uval c univ (E.base n) = 2 * av n - 3 * n
  rw [uval_mk]
  simp [CourtErrors.base, E, wrongM, accM, costM, Fin.sum_univ_two]
  ring

theorem U_formula (n : ℕ) : E.toDrag.U n = ∑ s : Fin 2, ∑ b : Fin 2, w n s b := by
  show uval c univ (fun s b => w n s b) = _
  rw [uval_mk]

theorem fixed_best : IsLargestBest E.toDrag.Ub 3 2 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, fun m h1 h2 => ?_⟩
  · rw [Ub_eq, Ub_eq]
    interval_cases m <;> norm_num [av]
  · rw [Ub_eq, Ub_eq]
    interval_cases m
    norm_num [av]

theorem rising_best : IsBest E.toDrag.U 3 1 ∧ E.toDrag.U 2 < E.toDrag.U 1 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, ?_⟩
  · rw [U_formula, U_formula]
    interval_cases m <;> norm_num [w, wrongM, accM, lossM, costM, av, Fin.sum_univ_two]
  · rw [U_formula, U_formula]
    norm_num [w, wrongM, accM, lossM, costM, av, Fin.sum_univ_two]

end ModelD

namespace ModelE

noncomputable def w (l : Bool) (_s _b : Fin 2) : ℝ := if l then -1 else 0

theorem w_nonpos (l : Bool) (s b : Fin 2) : w l s b ≤ 0 := by
  unfold w
  split_ifs <;> norm_num

noncomputable abbrev c : Contract world :=
  mk Bool Set.univ w w_nonpos (fun l => l = true) (fun _ => false) (fun _ _ _ => Set.mem_univ _)

noncomputable def KE : Complexity c where
  gross _ _ _ := 0
  cost l _ _ := if l then 1 else 0
  cost_nonneg l _ _ := by split_ifs <;> norm_num
  welfare_eq l s b := by
    show w l s b = 0 - (if l then 1 else 0)
    unfold w
    split_ifs <;> norm_num

theorem dead : Dead KE true () := by
  refine ⟨fun _ _ => rfl, fun s b => ?_, 0, 0, ?_⟩
  · show KE.cost false s b ≤ KE.cost true s b
    simp [KE]
  · show KE.cost false 0 0 < KE.cost true 0 0
    simp [KE]

theorem dead_rejected : ¬ c.Justified true ∧ ¬ c.ProportionateV true ∧ c.Justified false :=
  ⟨fun hj => justified_no_dead hj KE () rfl dead, fun hp => proportionateV_no_dead hp KE () rfl dead,
    ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => by
      show w l s b ≤ w false s b
      have h : w false s b = 0 := rfl
      rw [h]
      exact w_nonpos l s b⟩⟩

end ModelE

end Models

@[deprecated (since := "2026-12-11")] alias IsBest := Lex.IsBest
@[deprecated (since := "2026-12-11")] alias IsLargestBest := Lex.IsLargestBest
@[deprecated (since := "2026-12-11")] alias exists_isLargestBest := Lex.exists_isLargestBest
@[deprecated (since := "2026-12-11")] alias sub_lt_of_isLargestBest := Lex.sub_lt_of_isLargestBest
@[deprecated (since := "2026-12-11")] alias le_of_isBest_sub := Lex.le_of_isBest_sub
@[deprecated (since := "2026-12-11")] alias foc_of_isBest := Lex.foc_of_isBest
@[deprecated (since := "2026-12-11")] alias isBest_of_crossing := Lex.isBest_of_crossing
@[deprecated (since := "2026-12-11")] alias isBest_interior := Lex.isBest_interior

end Lex.Simplicity
