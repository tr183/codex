import Lex.ProcedureContract
import Lex.StopLoss

open Finset

set_option linter.unusedSectionVars false

namespace Lex.BareLastStep

open Lex.ProcedureContract

namespace Tally

variable {I Pf Λ : Type*} [Fintype Pf] [DecidableEq Pf] {g : I → Pf → Λ → ℝ}

def tot (g : I → Pf → Λ → ℝ) (i : I) (P : Pf → Λ) : ℝ := ∑ p, g i p (P p)

def BeatsAt (g : I → Pf → Λ → ℝ) (p : Pf) (x y : Λ) : Prop := (∀ i, g i p y ≤ g i p x) ∧ ∃ i, g i p y < g i p x

def Beats (g : I → Pf → Λ → ℝ) (Q P : Pf → Λ) : Prop := (∀ i, tot g i P ≤ tot g i Q) ∧ ∃ i, tot g i P < tot g i Q

def Stands (g : I → Pf → Λ → ℝ) (P : Pf → Λ) : Prop := ∀ Q, ¬ Beats g Q P

theorem tot_update (i : I) (P : Pf → Λ) (p : Pf) (x : Λ) :
    tot g i (Function.update P p x) = tot g i P + (g i p x - g i p (P p)) := by
  unfold tot
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
  simp

theorem not_beaten {P : Pf → Λ} (h : Stands g P) (p : Pf) (x : Λ) : ¬ BeatsAt g p x (P p) := by
  rintro ⟨hw, i, hi⟩
  refine h (Function.update P p x) ⟨fun j => ?_, i, ?_⟩
  · rw [tot_update]; linarith [hw j]
  · rw [tot_update]; linarith

theorem Beats.trans {A B D : Pf → Λ} (h : Beats g A B) (h' : Beats g B D) : Beats g A D :=
  ⟨fun i => (h'.1 i).trans (h.1 i), h.2.imp fun i hi => (h'.1 i).trans_lt hi⟩

theorem exists_stands_ge [Finite Λ] (P : Pf → Λ) : ∃ Q, Stands g Q ∧ ∀ i, tot g i P ≤ tot g i Q := by
  classical
  have : IsTrans (Pf → Λ) (Beats g) := ⟨fun _ _ _ h h' => h.trans h'⟩
  have : Std.Irrefl (Beats g : (Pf → Λ) → (Pf → Λ) → Prop) := ⟨fun _ h => h.2.elim fun _ hi => lt_irrefl _ hi⟩
  have wf : WellFounded (Beats g : (Pf → Λ) → (Pf → Λ) → Prop) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨Q, hQ, hmin⟩ := wf.has_min {Q | ∀ i, tot g i P ≤ tot g i Q} ⟨P, fun _ => le_rfl⟩
  exact ⟨Q, fun R hR => hmin R (fun i => (hQ i).trans (hR.1 i)) hR, hQ⟩

theorem exists_of_best [Finite Λ] {i : I} {p : Pf} {x : Λ} (h : ∀ y, y ≠ x → g i p y < g i p x) :
    ∃ P, Stands g P ∧ P p = x := by
  classical
  have : Nonempty Λ := ⟨x⟩
  choose best hbest using fun q => Finite.exists_max (fun l => g i q l)
  obtain ⟨Q, hQ, hge⟩ := exists_stands_ge (g := g) best
  refine ⟨Q, hQ, ?_⟩
  by_contra hne
  have hbp : best p = x := by
    by_contra hb
    exact absurd (hbest p x) (not_le.2 (h _ hb))
  have hlt : tot g i Q < tot g i best :=
    Finset.sum_lt_sum (fun q _ => hbest q (Q q)) ⟨p, Finset.mem_univ p, by rw [hbp]; exact h _ hne⟩
  exact absurd (hge i) (not_le.2 hlt)

theorem either_iff {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y) (p : Pf) :
    (∃ P, Stands g P ∧ P p = x) ↔ ¬ BeatsAt g p y x := by
  classical
  have : Finite Λ := Finite.of_surjective (fun b : Bool => if b then x else y) fun z =>
    (hΛ z).elim (fun h => ⟨true, by simp [h]⟩) fun h => ⟨false, by simp [h]⟩
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact not_beaten hP p y
  · intro hn
    by_cases hs : ∃ i, g i p y < g i p x
    · obtain ⟨i, hi⟩ := hs
      exact exists_of_best (i := i) fun z hz => by rwa [(hΛ z).resolve_left hz]
    · push Not at hs
      have heq : ∀ i, g i p x = g i p y := fun i =>
        le_antisymm (hs i) (not_lt.1 fun hlt => hn ⟨hs, i, hlt⟩)
      obtain ⟨Q, hQ, -⟩ := exists_stands_ge (g := g) (fun _ => x)
      have htot : ∀ i, tot g i (Function.update Q p x) = tot g i Q := fun i => by
        rw [tot_update]
        rcases hΛ (Q p) with h | h <;> rw [h]
        · ring
        · rw [heq i]; ring
      refine ⟨Function.update Q p x, fun R hR => hQ R ?_, by simp⟩
      obtain ⟨h1, i, h2⟩ := hR
      exact ⟨fun j => (htot j).symm.le.trans (h1 j), i, (htot i).symm.le.trans_lt h2⟩

theorem both_open {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y) {p : Pf} (h1 : ¬ BeatsAt g p y x) (h2 : ¬ BeatsAt g p x y) :
    (∃ P, Stands g P ∧ P p = x) ∧ ∃ P, Stands g P ∧ P p = y :=
  ⟨(either_iff hΛ p).2 h1, (either_iff (fun z => (hΛ z).symm) p).2 h2⟩

end Tally

section Contract

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf}

noncomputable def worth (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (φ : ℝ → ℝ) (p : Pf) (l : Λ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * ∑ v, w v * φ (u ω v l)

def BeatsOn (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (p : Pf) (x y : Λ) : Prop :=
  (∀ φ, Chooser φ → worth μ w u ballot φ p y ≤ worth μ w u ballot φ p x) ∧
    ∃ φ, Chooser φ ∧ worth μ w u ballot φ p y < worth μ w u ballot φ p x

theorem pval_eq_tot (φ : {φ : ℝ → ℝ // Chooser φ}) (P : Pf → Λ) :
    pval μ w u ballot φ.1 P = Tally.tot (fun φ : {φ : ℝ → ℝ // Chooser φ} => worth μ w u ballot φ.1) φ P := by
  unfold pval Tally.tot worth
  rw [← Finset.sum_fiberwise univ ballot]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

theorem psup_iff (Q P : Pf → Λ) :
    PSup μ w u ballot Q P ↔ Tally.Beats (fun φ : {φ : ℝ → ℝ // Chooser φ} => worth μ w u ballot φ.1) Q P := by
  unfold PSup Tally.Beats
  simp_rw [← pval_eq_tot]
  exact and_congr ⟨fun h φ => h φ.1 φ.2, fun h φ hφ => h ⟨φ, hφ⟩⟩
    ⟨fun ⟨φ, hφ, h⟩ => ⟨⟨φ, hφ⟩, h⟩, fun ⟨φ, h⟩ => ⟨φ.1, φ.2, h⟩⟩

theorem beatsOn_iff (p : Pf) (x y : Λ) :
    BeatsOn μ w u ballot p x y ↔ Tally.BeatsAt (fun φ : {φ : ℝ → ℝ // Chooser φ} => worth μ w u ballot φ.1) p x y :=
  and_congr ⟨fun h φ => h φ.1 φ.2, fun h φ hφ => h ⟨φ, hφ⟩⟩
    ⟨fun ⟨φ, hφ, h⟩ => ⟨⟨φ, hφ⟩, h⟩, fun ⟨φ, h⟩ => ⟨φ.1, φ.2, h⟩⟩

theorem stands_iff (P : Pf → Λ) : (∀ Q, ¬ PSup μ w u ballot Q P) ↔
    Tally.Stands (fun φ : {φ : ℝ → ℝ // Chooser φ} => worth μ w u ballot φ.1) P :=
  forall_congr' fun Q => not_congr (psup_iff Q P)

theorem either_iff {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y) (p : Pf) :
    (∃ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) ∧ P p = x) ↔ ¬ BeatsOn μ w u ballot p y x := by
  simp_rw [stands_iff, beatsOn_iff]
  exact Tally.either_iff hΛ p

theorem both_permitted {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y) {p : Pf} (h1 : ¬ BeatsOn μ w u ballot p y x)
    (h2 : ¬ BeatsOn μ w u ballot p x y) :
    (∃ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) ∧ P p = x) ∧
      ∃ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) ∧ P p = y :=
  ⟨(either_iff hΛ p).2 h1, (either_iff (fun z => (hΛ z).symm) p).2 h2⟩

theorem not_beaten {P : Pf → Λ} (h : ∀ Q, ¬ PSup μ w u ballot Q P) (p : Pf) (x : Λ) :
    ¬ BeatsOn μ w u ballot p x (P p) := by
  rw [beatsOn_iff]
  exact Tally.not_beaten ((stands_iff P).1 h) p x

theorem exists_of_best [Finite Λ] {φ : ℝ → ℝ} (hφ : Chooser φ) {p : Pf} {x : Λ}
    (h : ∀ y, y ≠ x → worth μ w u ballot φ p y < worth μ w u ballot φ p x) :
    ∃ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) ∧ P p = x := by
  simp_rw [stands_iff]
  exact Tally.exists_of_best (g := fun φ : {φ : ℝ → ℝ // Chooser φ} => worth μ w u ballot φ.1) (i := ⟨φ, hφ⟩) h

theorem exists_unrejected [Finite Λ] [Nonempty Λ] : ∃ P : Pf → Λ, ∀ Q, ¬ PSup μ w u ballot Q P := by
  obtain ⟨Q, hQ, -⟩ := Tally.exists_stands_ge
    (g := fun φ : {φ : ℝ → ℝ // Chooser φ} => worth μ w u ballot φ.1) (fun _ => Classical.arbitrary Λ)
  exact ⟨Q, (stands_iff Q).2 hQ⟩

theorem pval_eq_prod (φ : ℝ → ℝ) (P : Pf → Λ) :
    pval μ w u ballot φ P = ∑ i ∈ (univ : Finset (Ω × V)), μ i.1 * w i.2 * φ (u i.1 i.2 (P (ballot i.1))) := by
  unfold pval
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem psup_iff_caps (Q P : Pf → Λ) : PSup μ w u ballot Q P ↔
    (∀ k, pval μ w u ballot (fun z => min z k) P ≤ pval μ w u ballot (fun z => min z k) Q) ∧
      ∃ k, pval μ w u ballot (fun z => min z k) P < pval μ w u ballot (fun z => min z k) Q := by
  unfold PSup
  simp_rw [pval_eq_prod]
  refine and_congr (StopLoss.chooser_le_iff_stopLoss _ _ _ _) ⟨fun h => ?_, fun ⟨k, hk⟩ => ⟨_, chooser_min k, hk⟩⟩
  obtain ⟨t, -, ht⟩ := (StopLoss.exists_chooser_lt_iff _ _ _ _).1 h
  exact ⟨t, ht⟩

theorem unrejected_iff_caps (P : Pf → Λ) : (∀ Q, ¬ PSup μ w u ballot Q P) ↔
    ∀ Q, ¬ ((∀ k, pval μ w u ballot (fun z => min z k) P ≤ pval μ w u ballot (fun z => min z k) Q) ∧
      ∃ k, pval μ w u ballot (fun z => min z k) P < pval μ w u ballot (fun z => min z k) Q) :=
  forall_congr' fun Q => not_congr (psup_iff_caps Q P)

end Contract

section Shares

variable {ι : Type*}

theorem gain_le_of_le {φ : ℝ → ℝ} (hφ : Chooser φ) (L : ℝ) {s c : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c) (hc : 0 < c) :
    s * (φ (L + c) - φ L) ≤ c * (φ (L + s) - φ L) := by
  have hab : (c - s) / c + s / c = 1 := by field_simp; ring
  have h := hφ.2.2 (Set.mem_univ L) (Set.mem_univ (L + c)) (div_nonneg (sub_nonneg.2 hsc) hc.le)
    (div_nonneg hs hc.le) hab
  have e : ((c - s) / c) • L + (s / c) • (L + c) = L + s := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  have h2 := mul_le_mul_of_nonneg_left h hc.le
  have e1 : c * ((c - s) / c * φ L + s / c * φ (L + c)) = (c - s) * φ L + s * φ (L + c) := by field_simp
  rw [e1] at h2
  linarith

theorem band {A B : Finset ι} {w s : ι → ℝ} {L c m : ℝ} (hwA : ∀ i ∈ A, 0 ≤ w i) (hwB : ∀ i ∈ B, 0 ≤ w i) (hm : 0 < m)
    (hmc : m ≤ c) (hA : ∀ i ∈ A, c ≤ s i) (hBm : ∀ i ∈ B, m ≤ s i) (hB : ∀ i ∈ B, s i ≤ c) :
    ((∀ φ, Chooser φ → ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i) ≤
        ∑ i ∈ A, w i * φ (L + s i) + ∑ i ∈ B, w i * φ L) ↔ ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i) ∧
      ((∀ φ, Chooser φ → ∑ i ∈ A, w i * φ (L + s i) + ∑ i ∈ B, w i * φ L ≤
        ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i)) ↔ ∑ i ∈ A, w i * s i ≤ ∑ i ∈ B, w i * s i) := by
  have hc : 0 < c := hm.trans_le hmc
  have split : ∀ (F : Finset ι) (φ : ℝ → ℝ), ∑ i ∈ F, w i * φ (L + s i) =
      ∑ i ∈ F, w i * φ L + ∑ i ∈ F, w i * (φ (L + s i) - φ L) := fun F φ => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · constructor
    · intro h
      have h1 := h _ (chooser_min (L + m))
      have eA : ∑ i ∈ A, w i * min (L + s i) (L + m) = ∑ i ∈ A, w i * min L (L + m) +
          ∑ i ∈ A, w i * (min (L + s i) (L + m) - min L (L + m)) := split A (fun z => min z (L + m))
      have eB : ∑ i ∈ B, w i * min (L + s i) (L + m) = ∑ i ∈ B, w i * min L (L + m) +
          ∑ i ∈ B, w i * (min (L + s i) (L + m) - min L (L + m)) := split B (fun z => min z (L + m))
      rw [eA, eB] at h1
      have e : ∀ F : Finset ι, (∀ i ∈ F, m ≤ s i) →
          ∑ i ∈ F, w i * (min (L + s i) (L + m) - min L (L + m)) = (∑ i ∈ F, w i) * m := fun F hF => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [min_eq_right (by linarith [hF i hi]), min_eq_left (by linarith)]; ring
      rw [e A fun i hi => hmc.trans (hA i hi), e B hBm] at h1
      exact le_of_mul_le_mul_right (by linarith) hm
    · intro h φ hφ
      rw [split A, split B]
      have hd : 0 ≤ φ (L + c) - φ L := sub_nonneg.2 (hφ.1 (by linarith))
      have h1 : ∑ i ∈ B, w i * (φ (L + s i) - φ L) ≤ ∑ i ∈ B, w i * (φ (L + c) - φ L) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (sub_le_sub_right (hφ.1 (by linarith [hB i hi])) _) (hwB i hi)
      have h2 : ∑ i ∈ A, w i * (φ (L + c) - φ L) ≤ ∑ i ∈ A, w i * (φ (L + s i) - φ L) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (sub_le_sub_right (hφ.1 (by linarith [hA i hi])) _) (hwA i hi)
      rw [← Finset.sum_mul] at h1 h2
      nlinarith [mul_le_mul_of_nonneg_right h hd]
  · constructor
    · intro h
      have h1 := h id chooser_id
      rw [split A, split B] at h1
      simp only [id, add_sub_cancel_left] at h1
      linarith
    · intro h φ hφ
      rw [split A, split B]
      have hd : 0 ≤ φ (L + c) - φ L := sub_nonneg.2 (hφ.1 (by linarith))
      have h1 : ∑ i ∈ A, w i * (c * (φ (L + s i) - φ L)) ≤ ∑ i ∈ A, w i * (s i * (φ (L + c) - φ L)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (gain_le_of_le hφ L hc.le (hA i hi) (hc.trans_le (hA i hi))) (hwA i hi)
      have h2 : ∑ i ∈ B, w i * (s i * (φ (L + c) - φ L)) ≤ ∑ i ∈ B, w i * (c * (φ (L + s i) - φ L)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (gain_le_of_le hφ L (hm.le.trans (hBm i hi)) (hB i hi) hc) (hwB i hi)
      have r : ∀ (F : Finset ι), ∑ i ∈ F, w i * (c * (φ (L + s i) - φ L)) =
          c * ∑ i ∈ F, w i * (φ (L + s i) - φ L) := fun F => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have r' : ∀ (F : Finset ι), ∑ i ∈ F, w i * (s i * (φ (L + c) - φ L)) =
          (∑ i ∈ F, w i * s i) * (φ (L + c) - φ L) := fun F => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [r, r'] at h1
      rw [r, r'] at h2
      have h3 := mul_le_mul_of_nonneg_right h hd
      have := le_of_mul_le_mul_left (h1.trans (h3.trans h2)) hc
      linarith

end Shares

noncomputable def ex (_ : Unit) (v : Fin 2) (l : Fin 2) : ℝ := ![![1, 4], ![5, 3]] v l

example : ¬ ∃ P : Unit → Fin 2, (∀ Q, ¬ PSup (fun _ => (1 : ℝ)) (fun _ => 1) ex id Q P) ∧ P () = 0 := by
  rw [either_iff (x := (0 : Fin 2)) (y := 1) (by decide) (), not_not]
  refine ⟨fun φ hφ => ?_, id, chooser_id, by norm_num [worth, ex, Fin.sum_univ_two]⟩
  have h : φ 1 + φ 5 ≤ φ 4 + φ 3 := by
    have h1 := hφ.2.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ 5) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have h2 := hφ.1 (show (3 : ℝ) ≤ 4 by norm_num)
    norm_num at h1
    linarith
  simpa [worth, ex, Fin.sum_univ_two] using h

noncomputable def ex' (_ : Unit) (v : Fin 2) (l : Fin 2) : ℝ := ![![1, 3], ![7, 4]] v l

example : (∃ P : Unit → Fin 2, (∀ Q, ¬ PSup (fun _ => (1 : ℝ)) (fun _ => 1) ex' id Q P) ∧ P () = 0) ∧
    ∃ P : Unit → Fin 2, (∀ Q, ¬ PSup (fun _ => (1 : ℝ)) (fun _ => 1) ex' id Q P) ∧ P () = 1 := by
  refine both_permitted (x := (0 : Fin 2)) (y := 1) (by decide) (fun h => ?_) (fun h => ?_)
  · have := h.1 id chooser_id
    norm_num [worth, ex', Fin.sum_univ_two] at this
  · have := h.1 _ (chooser_min 4)
    norm_num [worth, ex', Fin.sum_univ_two] at this

example : let w : Fin 5 → ℝ := fun _ => 1; let s : Fin 5 → ℝ := ![3, 5, 2, 2, 1]
    ¬ (∀ φ, Chooser φ → ∑ i ∈ ({0, 1} : Finset (Fin 5)), w i * φ 0 + ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)), w i * φ (0 + s i) ≤
        ∑ i ∈ ({0, 1} : Finset (Fin 5)), w i * φ (0 + s i) + ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)), w i * φ 0) ∧
    ¬ (∀ φ, Chooser φ → ∑ i ∈ ({0, 1} : Finset (Fin 5)), w i * φ (0 + s i) + ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)), w i * φ 0 ≤
        ∑ i ∈ ({0, 1} : Finset (Fin 5)), w i * φ 0 + ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)), w i * φ (0 + s i)) := by
  intro w s
  have h := band (A := {0, 1}) (B := {2, 3, 4}) (w := w) (s := s) (L := 0) (c := 2) (m := 1)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) one_pos (by norm_num) (by norm_num [s]) (by norm_num [s]) (by norm_num [s])
  rw [h.1, h.2]
  constructor <;> norm_num [w, s, Finset.sum_insert]

namespace Three

def g (i : Fin 2) (p : Fin 2) (l : Fin 3) : ℚ := ![![![4, 0], ![0, 4], ![1, 1]], ![![0, 0], ![-2, 2], ![-9, -9]]] p l i

theorem out_of_reach : (∀ l, ¬ ((∀ i, g i 0 2 ≤ g i 0 l) ∧ ∃ i, g i 0 2 < g i 0 l)) ∧
    ∀ a : Fin 3, ∃ b c : Fin 3, (∀ i, g i 0 2 + g i 1 a ≤ g i 0 b + g i 1 c) ∧ ∃ i, g i 0 2 + g i 1 a < g i 0 b + g i 1 c := by
  decide +kernel

end Three

end Lex.BareLastStep

#print axioms Lex.BareLastStep.either_iff
#print axioms Lex.BareLastStep.both_permitted
#print axioms Lex.BareLastStep.not_beaten
#print axioms Lex.BareLastStep.exists_of_best
#print axioms Lex.BareLastStep.exists_unrejected
#print axioms Lex.BareLastStep.unrejected_iff_caps
#print axioms Lex.BareLastStep.band
#print axioms Lex.BareLastStep.Three.out_of_reach
