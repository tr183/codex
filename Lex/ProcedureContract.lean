import Lex.Basic

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Lex.ProcedureContract

section Collapse

variable {Law : Type*} (Sup : Law → Law → Prop) (S : Set Law)

def Unrejected (l : Law) : Prop := l ∈ S ∧ ∀ l' ∈ S, ¬ Sup l' l

def Lift {T : Type*} (o : T → Law) : T → T → Prop := fun t' t => Sup (o t') (o t)

theorem unrejected_lift_iff {T : Type*} (o : T → Law) (hS : ∀ l ∈ S, ∃ t, o t = l) (t : T) :
    Unrejected (Lift Sup o) (o ⁻¹' S) t ↔ Unrejected Sup S (o t) := by
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun l' hl' hsup => ?_⟩
    obtain ⟨t', rfl⟩ := hS l' hl'
    exact h t' hl' hsup
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun t' ht' hsup => h (o t') ht' hsup⟩

theorem image_unrejected_lift {T : Type*} (o : T → Law) (hS : ∀ l ∈ S, ∃ t, o t = l) :
    o '' {t | Unrejected (Lift Sup o) (o ⁻¹' S) t} = {l | Unrejected Sup S l} := by
  ext l
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (unrejected_lift_iff Sup S o hS t).1 ht
  · intro hl
    obtain ⟨t, rfl⟩ := hS l hl.1
    exact ⟨t, (unrejected_lift_iff Sup S o hS t).2 hl, rfl⟩

theorem collapse {Prof : Type*} (p0 : Prof) (P : Prof → Law) :
    Unrejected (Lift Sup fun Q : Prof → Law => Q p0) ((fun Q : Prof → Law => Q p0) ⁻¹' S) P ↔
      Unrejected Sup S (P p0) :=
  unrejected_lift_iff Sup S _ (fun l _ => ⟨fun _ => l, rfl⟩) P

theorem collapse_indeterminate {Prof : Type*} (p0 : Prof) {l l' : Law} (hl : Unrejected Sup S l)
    (hl' : Unrejected Sup S l') (hne : l ≠ l') :
    ∃ P P' : Prof → Law,
      Unrejected (Lift Sup fun Q : Prof → Law => Q p0) ((fun Q : Prof → Law => Q p0) ⁻¹' S) P ∧
      Unrejected (Lift Sup fun Q : Prof → Law => Q p0) ((fun Q : Prof → Law => Q p0) ⁻¹' S) P' ∧
      P p0 ≠ P' p0 :=
  ⟨fun _ => l, fun _ => l', (collapse Sup S p0 _).2 hl, (collapse Sup S p0 _).2 hl', hne⟩

end Collapse

section Regress

universe u

variable {Law Prof : Type u}

def Level (Law Prof : Type u) : ℕ → Type u
  | 0 => Law
  | n + 1 => Prof → Level Law Prof n

def out (p0 : Prof) : (n : ℕ) → Level Law Prof n → Law
  | 0, l => l
  | n + 1, f => out p0 n ((f : Prof → Level Law Prof n) p0)

theorem out_surj (p0 : Prof) : ∀ (n : ℕ) (l : Law), ∃ t : Level Law Prof n, out p0 n t = l
  | 0, l => ⟨l, rfl⟩
  | n + 1, l => by
    obtain ⟨t, ht⟩ := out_surj p0 n l
    exact ⟨(fun _ => t : Prof → Level Law Prof n), ht⟩

theorem regress_stationary (Sup : Law → Law → Prop) (S : Set Law) (p0 : Prof) (n : ℕ) :
    out p0 n '' {t | Unrejected (Lift Sup (out p0 n)) (out p0 n ⁻¹' S) t} = {l | Unrejected Sup S l} :=
  image_unrejected_lift Sup S (out p0 n) fun l _ => out_surj p0 n l

end Regress

section Ballots

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf] {m : ℕ}

noncomputable def pval (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (φ : ℝ → ℝ)
    (P : Pf → Λ) : ℝ :=
  ∑ ω, μ ω * ∑ v, w v * φ (u ω v (P (ballot ω)))

noncomputable def mass (μ : Ω → ℝ) (ballot : Ω → Pf) (p : Pf) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω

def Exch (μ : Ω → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin m) (φ : ℝ → ℝ)
    (c : Pf → Λ → Fin m → ℝ) : Prop :=
  ∀ p v x, ∑ ω ∈ univ.filter (fun ω => ballot ω = p), μ ω * φ (u ω v x) = mass μ ballot p * c p x (rank p v x)

def Neutral (c : Pf → Λ → Fin m → ℝ) : Prop := ∀ p x y k, c p x k = c p y k

def Sincere (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin m) : Prop :=
  ∀ ω v x y, rank (ballot ω) v x < rank (ballot ω) v y → u ω v y < u ω v x

def PSup (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (P' P : Pf → Λ) : Prop :=
  (∀ φ, Chooser φ → pval μ w u ballot φ P ≤ pval μ w u ballot φ P') ∧
    ∃ φ, Chooser φ ∧ pval μ w u ballot φ P < pval μ w u ballot φ P'

noncomputable def score (w : V → ℝ) (rank : Pf → V → Λ → Fin m) (c : Pf → Λ → Fin m → ℝ) (p : Pf) (x : Λ) : ℝ :=
  ∑ v, w v * c p x (rank p v x)

variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin m}

theorem pval_eq {φ : ℝ → ℝ} {c : Pf → Λ → Fin m → ℝ} (hEX : Exch μ u ballot rank φ c) (P : Pf → Λ) :
    pval μ w u ballot φ P = ∑ p, mass μ ballot p * score w rank c p (P p) := by
  unfold pval score
  have h1 : ∀ v, ∑ ω, μ ω * φ (u ω v (P (ballot ω))) =
      ∑ p, mass μ ballot p * c p (P p) (rank p v (P p)) := by
    intro v
    rw [← Finset.sum_fiberwise univ ballot (fun ω => μ ω * φ (u ω v (P (ballot ω))))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hEX p v (P p)]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.1 hω).2]
  calc ∑ ω, μ ω * ∑ v, w v * φ (u ω v (P (ballot ω)))
      = ∑ v, w v * ∑ ω, μ ω * φ (u ω v (P (ballot ω))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ v, w v * ∑ p, mass μ ballot p * c p (P p) (rank p v (P p)) := by simp_rw [h1]
    _ = ∑ p, mass μ ballot p * ∑ v, w v * c p (P p) (rank p v (P p)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => by ring

theorem mass_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (p : Pf) : 0 ≤ mass μ ballot p :=
  Finset.sum_nonneg fun ω _ => hμ ω

theorem cval_le (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank) {φ : ℝ → ℝ} (hφ : Monotone φ)
    {c : Pf → Λ → Fin m → ℝ} (hEX : Exch μ u ballot rank φ c) {p : Pf} {v : V} {x y : Λ}
    (h : rank p v x < rank p v y) :
    mass μ ballot p * c p y (rank p v y) ≤ mass μ ballot p * c p x (rank p v x) := by
  rw [← hEX, ← hEX]
  refine Finset.sum_le_sum fun ω hω => ?_
  have hb := (Finset.mem_filter.1 hω).2
  refine mul_le_mul_of_nonneg_left (hφ (le_of_lt (hS ω v x y ?_))) (hμ ω)
  rw [hb]; exact h

theorem cval_lt (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {c : Pf → Λ → Fin m → ℝ} (hEX : Exch μ u ballot rank φ c) {p : Pf} (hp : 0 < mass μ ballot p) {v : V}
    {x y : Λ} (h : rank p v x < rank p v y) :
    mass μ ballot p * c p y (rank p v y) < mass μ ballot p * c p x (rank p v x) := by
  rw [← hEX, ← hEX]
  obtain ⟨ω, hω, hμω⟩ : ∃ ω ∈ univ.filter (fun ω => ballot ω = p), 0 < μ ω := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos hc
    unfold mass at hp
    linarith
  refine Finset.sum_lt_sum (fun ω' hω' => ?_) ⟨ω, hω, ?_⟩
  · have hb := (Finset.mem_filter.1 hω').2
    refine mul_le_mul_of_nonneg_left (hφ.monotone (le_of_lt (hS ω' v x y ?_))) (hμ ω')
    rw [hb]; exact h
  · have hb := (Finset.mem_filter.1 hω).2
    refine mul_lt_mul_of_pos_left (hφ (hS ω v x y ?_)) hμω
    rw [hb]; exact h

theorem pval_update {φ : ℝ → ℝ} {c : Pf → Λ → Fin m → ℝ} (hEX : Exch μ u ballot rank φ c) (P : Pf → Λ) (p : Pf)
    (b : Λ) :
    pval μ w u ballot φ (Function.update P p b) - pval μ w u ballot φ P =
      mass μ ballot p * (score w rank c p b - score w rank c p (P p)) := by
  rw [pval_eq hEX, pval_eq hEX, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single p (fun q _ hq => by simp [Function.update_apply, hq]) (by simp)]
  simp only [Function.update_apply, if_true]
  ring

end Ballots

section TwoLaws

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin 2}

noncomputable def stand (w : V → ℝ) (rank : Pf → V → Λ → Fin 2) (p : Pf) (x : Λ) : ℝ :=
  ∑ v ∈ univ.filter (fun v => rank p v x = 0), w v

theorem fin2_ne_zero {k : Fin 2} (h : ¬ k = 0) : k = 1 := by
  fin_cases k <;> simp_all

theorem score_two (c : Pf → Λ → Fin 2 → ℝ) (p : Pf) (x : Λ) :
    score w rank c p x = c p x 0 * stand w rank p x + c p x 1 * ((∑ v, w v) - stand w rank p x) := by
  unfold score stand
  have htot := Finset.sum_filter_add_sum_filter_not univ (fun v => rank p v x = 0) w
  have h0 : ∑ v ∈ univ.filter (fun v => rank p v x = 0), w v * c p x (rank p v x) =
      c p x 0 * ∑ v ∈ univ.filter (fun v => rank p v x = 0), w v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]; ring
  have h1 : ∑ v ∈ univ.filter (fun v => ¬ rank p v x = 0), w v * c p x (rank p v x) =
      c p x 1 * ∑ v ∈ univ.filter (fun v => ¬ rank p v x = 0), w v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [fin2_ne_zero (Finset.mem_filter.1 hv).2]; ring
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => rank p v x = 0), h0, h1]
  rw [← htot]
  ring

theorem gap_neutral {c : Pf → Λ → Fin 2 → ℝ} (hN : Neutral c) (p : Pf) (x y : Λ) :
    mass μ ballot p * (score w rank c p y - score w rank c p x) =
      (mass μ ballot p * c p x 0 - mass μ ballot p * c p x 1) * (stand w rank p y - stand w rank p x) := by
  rw [score_two, score_two, hN p y x 0, hN p y x 1]
  ring

theorem premium_nonneg [Nonempty V] (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank)
    (hbij : ∀ p v, Function.Bijective (rank p v)) {φ : ℝ → ℝ} (hφ : Monotone φ) {c : Pf → Λ → Fin 2 → ℝ}
    (hEX : Exch μ u ballot rank φ c) (hN : Neutral c) (p : Pf) (x : Λ) :
    0 ≤ mass μ ballot p * c p x 0 - mass μ ballot p * c p x 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x0, hx0⟩ := (hbij p v).2 0
  obtain ⟨y0, hy0⟩ := (hbij p v).2 1
  have h := cval_le hμ hS hφ hEX (p := p) (v := v) (x := x0) (y := y0) (by rw [hx0, hy0]; decide)
  rw [hx0, hy0, hN p x0 x, hN p y0 x] at h
  linarith

theorem premium_pos [Nonempty V] (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank)
    (hbij : ∀ p v, Function.Bijective (rank p v)) {φ : ℝ → ℝ} (hφ : StrictMono φ) {c : Pf → Λ → Fin 2 → ℝ}
    (hEX : Exch μ u ballot rank φ c) (hN : Neutral c) {p : Pf} (hp : 0 < mass μ ballot p) (x : Λ) :
    0 < mass μ ballot p * c p x 0 - mass μ ballot p * c p x 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x0, hx0⟩ := (hbij p v).2 0
  obtain ⟨y0, hy0⟩ := (hbij p v).2 1
  have h := cval_lt hμ hS hφ hEX hp (v := v) (x := x0) (y := y0) (by rw [hx0, hy0]; decide)
  rw [hx0, hy0, hN p x0 x, hN p y0 x] at h
  linarith

def FollowsMajority (μ : Ω → ℝ) (w : V → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin 2) (P : Pf → Λ) : Prop :=
  ∀ p, 0 < mass μ ballot p → ∀ y, stand w rank p y ≤ stand w rank p (P p)

theorem two_law_iff [Nonempty V] (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank)
    (hbij : ∀ p v, Function.Bijective (rank p v))
    (hEX : ∀ φ, Chooser φ → ∃ c, Exch μ u ballot rank φ c ∧ Neutral c) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ FollowsMajority μ w ballot rank P := by
  constructor
  · intro hP p hp y
    by_contra hlt
    push Not at hlt
    refine hP (Function.update P p y) ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · obtain ⟨c, hc, hN⟩ := hEX φ hφ
      have h1 := pval_update (w := w) hc P p y
      rw [gap_neutral hN] at h1
      have h2 := premium_nonneg hμ hS hbij hφ.1 hc hN p (P p)
      nlinarith
    · obtain ⟨c, hc, hN⟩ := hEX id chooser_id
      have h1 := pval_update (w := w) hc P p y
      rw [gap_neutral hN] at h1
      have h2 := premium_pos hμ hS hbij strictMono_id hc hN hp (P p)
      nlinarith
  · rintro hP Q ⟨-, φ, hφ, hlt⟩
    obtain ⟨c, hc, hN⟩ := hEX φ hφ
    rw [pval_eq hc, pval_eq hc] at hlt
    have : ∑ p, mass μ ballot p * score w rank c p (Q p) ≤ ∑ p, mass μ ballot p * score w rank c p (P p) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rcases (mass_nonneg (ballot := ballot) hμ p).lt_or_eq with hp | hp
      · have h1 := gap_neutral (μ := μ) (ballot := ballot) (w := w) (rank := rank) hN p (P p) (Q p)
        have h2 := premium_nonneg hμ hS hbij hφ.1 hc hN p (P p)
        have h3 := hP p hp (Q p)
        nlinarith
      · rw [← hp]; simp
    linarith

theorem two_law_quota {c : Pf → Λ → Fin 2 → ℝ} (p : Pf) {x y : Λ}
    (hsplit : ∀ v, rank p v x = 0 ↔ ¬ rank p v y = 0) :
    mass μ ballot p * (score w rank c p y - score w rank c p x) =
      stand w rank p y * (mass μ ballot p * c p y 0 - mass μ ballot p * c p x 1) -
        stand w rank p x * (mass μ ballot p * c p x 0 - mass μ ballot p * c p y 1) := by
  have htot : stand w rank p x + stand w rank p y = ∑ v, w v := by
    unfold stand
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => rank p v x = 0) w]
    congr 1
    exact Finset.sum_congr (Finset.filter_congr fun v _ => by rw [hsplit]; tauto) fun _ _ => rfl
  rw [score_two, score_two, ← htot]
  ring

end TwoLaws

section Fishburn

def fr (v : Fin 7) (x : Fin 3) : Fin 3 :=
  if v.val < 3 then x else if v.val < 5 then ![2, 0, 1] x else if v.val = 5 then ![1, 0, 2] x else ![1, 2, 0] x

theorem fr_condorcet :
    (univ.filter fun v => fr v 0 < fr v 1).card = 4 ∧ (univ.filter fun v => fr v 1 < fr v 0).card = 3 ∧
    (univ.filter fun v => fr v 0 < fr v 2).card = 4 ∧ (univ.filter fun v => fr v 2 < fr v 0).card = 3 := by
  decide

theorem fr_bij (v : Fin 7) : Function.Bijective (fr v) := by
  revert v; decide

variable {Ω Pf : Type*} [Fintype Ω] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {u : Ω → Fin 7 → Fin 3 → ℝ} {ballot : Ω → Pf} {rank : Pf → Fin 7 → Fin 3 → Fin 3}

theorem fr_score {w0 : ℝ} {c : Pf → Fin 3 → Fin 3 → ℝ} (hN : Neutral c) {p : Pf} (hp : rank p = fr) :
    score (fun _ => w0) rank c p 1 - score (fun _ => w0) rank c p 0 = w0 * (c p 0 1 - c p 0 2) := by
  unfold score
  rw [hp]
  have h1 : ∀ k, c p 1 k = c p 0 k := fun k => hN p 1 0 k
  simp only [Fin.sum_univ_seven, fr, h1]
  simp
  ring

theorem fishburn_rejects_condorcet (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank)
    (hEX : ∀ φ, Chooser φ → ∃ c, Exch μ u ballot rank φ c ∧ Neutral c) {w0 : ℝ} (hw0 : 0 < w0) {p : Pf}
    (hp : rank p = fr) (hmass : 0 < mass μ ballot p) (P : Pf → Fin 3) (hPa : P p = 0) :
    PSup μ (fun _ => w0) u ballot (Function.update P p 1) P := by
  have hle : ∀ φ c, Monotone φ → Exch μ u ballot rank φ c → Neutral c →
      mass μ ballot p * c p 0 2 ≤ mass μ ballot p * c p 0 1 := by
    intro φ c hφ hc hN
    have h := cval_le hμ hS hφ hc (p := p) (v := 0) (x := 1) (y := 2) (by rw [hp]; decide)
    rw [hp] at h
    simpa [fr, hN p 2 0, hN p 1 0] using h
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · obtain ⟨c, hc, hN⟩ := hEX φ hφ
    have h1 := pval_update (w := fun _ => w0) hc P p 1
    rw [hPa, ← sub_nonneg] at *
    rw [hPa, fr_score hN hp] at h1
    have h2 := hle φ c hφ.1 hc hN
    nlinarith
  · obtain ⟨c, hc, hN⟩ := hEX id chooser_id
    have h1 := pval_update (w := fun _ => w0) hc P p 1
    rw [hPa, fr_score hN hp] at h1
    have h := cval_lt hμ hS strictMono_id hc hmass (p := p) (v := 0) (x := 1) (y := 2) (by rw [hp]; decide)
    rw [hp] at h
    have h2 : mass μ ballot p * c p 0 2 < mass μ ballot p * c p 0 1 := by
      simpa [fr, hN p 2 0, hN p 1 0] using h
    nlinarith

end Fishburn

namespace ModelF

noncomputable def tri (good : Bool) (k : Fin 3) : ℝ := if good then ![11, 5, 2] k else ![2, 1, 0] k

theorem tri_anti (g : Bool) {k k' : Fin 3} (h : k < k') : tri g k' < tri g k := by
  fin_cases k <;> fin_cases k' <;> cases g <;> simp_all [tri] <;> norm_num

def good (ω : Fin 2) (v : Fin 7) : Bool := decide ((ω.val = 0) ≠ (v.val = 6))

noncomputable def u (ω : Fin 2) (v : Fin 7) (x : Fin 3) : ℝ := tri (good ω v) (fr v x)

noncomputable def μ : Fin 2 → ℝ := fun _ => 1 / 2

def ballot : Fin 2 → Unit := fun _ => ()

def rank : Unit → Fin 7 → Fin 3 → Fin 3 := fun _ => fr

theorem sincere : Sincere u ballot rank := fun ω v x y h => tri_anti _ h

theorem mass_eq : mass μ ballot () = 1 := by
  norm_num [mass, μ, ballot, Fin.sum_univ_two]

theorem exch (φ : ℝ → ℝ) :
    Exch μ u ballot rank φ (fun _ _ k => (φ (tri true k) + φ (tri false k)) / 2) := by
  intro p v x
  cases p
  rw [mass_eq]
  have hf : (univ.filter fun ω : Fin 2 => ballot ω = ()) = univ := by ext; simp [ballot]
  rw [hf, Fin.sum_univ_two]
  simp only [u, good, μ, rank]
  by_cases hv : v.val = 6 <;> simp [hv] <;> ring

theorem neutral (φ : ℝ → ℝ) : Neutral (Pf := Unit) (Λ := Fin 3) (fun _ _ (k : Fin 3) => (φ (tri true k) + φ (tri false k)) / 2) :=
  fun _ _ _ _ => rfl

theorem world_unrejected (ω : Fin 2) (x y : Fin 3) (h : x ≠ y) :
    ∃ φ, Chooser φ ∧ ∑ v, φ (u ω v y) < ∑ v, φ (u ω v x) := by
  fin_cases ω <;> fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl h
    | (refine ⟨id, chooser_id, ?_⟩; norm_num [Fin.sum_univ_seven, u, good, tri, fr]; done)
    | (refine ⟨fun z => min z 1, chooser_min 1, ?_⟩; norm_num [Fin.sum_univ_seven, u, good, tri, fr]; done)
    | (refine ⟨fun z => min z 2, chooser_min 2, ?_⟩; norm_num [Fin.sum_univ_seven, u, good, tri, fr]; done)

theorem condorcet_rejected :
    PSup μ (fun _ => (1 : ℝ)) u ballot (fun _ => 1) (fun _ => 0) := by
  have h := fishburn_rejects_condorcet (μ := μ) (u := u) (ballot := ballot) (rank := rank)
    (fun _ => by simp [μ]) sincere
    (fun φ _ => ⟨_, exch φ, neutral φ⟩) one_pos (p := ()) rfl (by rw [mass_eq]; norm_num) (fun _ => 0) rfl
  have he : Function.update (fun _ : Unit => (0 : Fin 3)) () 1 = fun _ => 1 := by
    funext q; cases q; simp
  rwa [he] at h

end ModelF

namespace ModelR

def rr (v : Fin 3) (x : Fin 3) : Fin 3 := if v.val < 2 then x else ![2, 1, 0] x

noncomputable def tri (good : Bool) (k : Fin 3) : ℝ := if good then ![12, 9, 6] k else ![2, 1, 0] k

theorem tri_anti (g : Bool) {k k' : Fin 3} (h : k < k') : tri g k' < tri g k := by
  fin_cases k <;> fin_cases k' <;> cases g <;> simp_all [tri] <;> norm_num

def good (ω : Fin 2) (v : Fin 3) : Bool := decide ((ω.val = 0) ≠ (v.val = 2))

noncomputable def u (ω : Fin 2) (v : Fin 3) (x : Fin 3) : ℝ := tri (good ω v) (rr v x)

noncomputable def μ : Fin 2 → ℝ := fun _ => 1 / 2

def ballot : Fin 2 → Unit := fun _ => ()

def rank : Unit → Fin 3 → Fin 3 → Fin 3 := fun _ => rr

theorem sincere : Sincere u ballot rank := fun ω v x y h => tri_anti _ h

theorem exch (φ : ℝ → ℝ) :
    Exch μ u ballot rank φ (fun _ _ k => (φ (tri true k) + φ (tri false k)) / 2) := by
  intro p v x
  cases p
  have hm : mass μ ballot () = 1 := by norm_num [mass, μ, ballot, Fin.sum_univ_two]
  rw [hm]
  have hf : (univ.filter fun ω : Fin 2 => ballot ω = ()) = univ := by ext; simp [ballot]
  rw [hf, Fin.sum_univ_two]
  simp only [u, good, μ, rank]
  by_cases hv : v.val = 2 <;> simp [hv] <;> ring

theorem world_unrejected (ω : Fin 2) (x y : Fin 3) (h : x ≠ y) :
    ∃ φ, Chooser φ ∧ ∑ v, φ (u ω v y) < ∑ v, φ (u ω v x) := by
  fin_cases ω <;> fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl h
    | (refine ⟨id, chooser_id, ?_⟩; norm_num [Fin.sum_univ_three, u, good, tri, rr]; done)
    | (refine ⟨fun z => min z 1, chooser_min 1, ?_⟩; norm_num [Fin.sum_univ_three, u, good, tri, rr]; done)
    | (refine ⟨fun z => min z 2, chooser_min 2, ?_⟩; norm_num [Fin.sum_univ_three, u, good, tri, rr]; done)

theorem pval_const (φ : ℝ → ℝ) (Q : Unit → Fin 3) :
    pval μ (fun _ => (1 : ℝ)) u ballot φ Q =
      (φ (u 0 0 (Q ())) + φ (u 0 1 (Q ())) + φ (u 0 2 (Q ())) +
        (φ (u 1 0 (Q ())) + φ (u 1 1 (Q ())) + φ (u 1 2 (Q ())))) / 2 := by
  simp [pval, μ, ballot, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

theorem both_unrejected :
    (∀ Q, ¬ PSup μ (fun _ => (1 : ℝ)) u ballot Q (fun _ => 0)) ∧
      (∀ Q, ¬ PSup μ (fun _ => (1 : ℝ)) u ballot Q (fun _ => 1)) := by
  constructor
  · rintro Q ⟨hall, φ, hφ, hlt⟩
    have hid := hall id chooser_id
    rw [pval_const, pval_const] at hid hlt
    generalize hq : Q () = q at hid hlt
    fin_cases q
    · simp at hlt
    all_goals simp [u, good, tri, rr] at hid; norm_num at hid
  · rintro Q ⟨hall, φ, hφ, hlt⟩
    have hmin := hall (fun z => min z 1) (chooser_min 1)
    rw [pval_const, pval_const] at hmin hlt
    generalize hq : Q () = q at hmin hlt
    fin_cases q
    · simp [u, good, tri, rr] at hmin; norm_num at hmin
    · simp at hlt
    · simp [u, good, tri, rr] at hmin; norm_num at hmin

end ModelR

namespace ModelQ

def rq : Fin 3 → Fin 2 → Fin 2 := ![![0, 1], ![0, 1], ![1, 0]]

noncomputable def u : Fin 2 → Fin 3 → Fin 2 → ℝ := ![![![2, 1], ![6, 4], ![0, 2]], ![![6, 4], ![2, 1], ![2, 6]]]

noncomputable def μ : Fin 2 → ℝ := fun _ => 1 / 2

def ballot : Fin 2 → Unit := fun _ => ()

def rank : Unit → Fin 3 → Fin 2 → Fin 2 := fun _ => rq

theorem sincere : Sincere u ballot rank := by
  intro ω v x y h
  fin_cases ω <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all [rank, rq, u] <;> norm_num

noncomputable def cq (φ : ℝ → ℝ) : Unit → Fin 2 → Fin 2 → ℝ := fun _ l k =>
  ![![(φ 2 + φ 6) / 2, (φ 0 + φ 2) / 2], ![(φ 2 + φ 6) / 2, (φ 1 + φ 4) / 2]] l k

theorem exch (φ : ℝ → ℝ) : Exch μ u ballot rank φ (cq φ) := by
  intro p v x
  cases p
  have hm : mass μ ballot () = 1 := by norm_num [mass, μ, ballot, Fin.sum_univ_two]
  have hf : (univ.filter fun ω : Fin 2 => ballot ω = ()) = univ := by ext; simp [ballot]
  rw [hm, hf, Fin.sum_univ_two]
  fin_cases v <;> fin_cases x <;> simp [u, μ, rank, rq, cq] <;> ring

theorem world_unrejected (ω : Fin 2) (x y : Fin 2) (h : x ≠ y) :
    ∃ φ, Chooser φ ∧ ∑ v, φ (u ω v y) < ∑ v, φ (u ω v x) := by
  fin_cases ω <;> fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl h
    | (refine ⟨id, chooser_id, ?_⟩; norm_num [Fin.sum_univ_three, u]; done)
    | (refine ⟨fun z => min z 1, chooser_min 1, ?_⟩; norm_num [Fin.sum_univ_three, u]; done)
    | (refine ⟨fun z => min z 2, chooser_min 2, ?_⟩; norm_num [Fin.sum_univ_three, u]; done)

theorem mid {φ : ℝ → ℝ} (hφ : Chooser φ) (a b : ℝ) : φ a + φ b ≤ 2 * φ ((a + b) / 2) := by
  have h := hφ.2.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have he : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [he] at h
  linarith

theorem minority_superior :
    PSup μ (fun _ => (1 : ℝ)) u ballot (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun φ hφ => ?_, fun z => min z 1, chooser_min 1, ?_⟩
  · simp [pval, μ, ballot, u, Fin.sum_univ_two, Fin.sum_univ_three]
    have h1 := mid hφ 0 2
    have h2 := mid hφ 2 6
    norm_num at h1 h2
    linarith
  · norm_num [pval, μ, ballot, u, Fin.sum_univ_two, Fin.sum_univ_three]

end ModelQ

end Lex.ProcedureContract
