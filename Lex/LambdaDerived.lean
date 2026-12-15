import Lex.JointWitness
import Lex.FourLimits

open Finset

namespace Lex.LambdaDerived

structure Economy (ι : Type) [Fintype ι] where
  n : ι → ℝ
  n_pos : ∀ i, 0 < n i
  k : ι → ℝ → ℝ
  ystar : ι → ℝ
  V : ι → ℝ
  V_ge : ∀ i y, y - k i y ≤ V i
  V_eq : ∀ i, ystar i - k i (ystar i) = V i

structure Scheme (ι : Type) where
  c : ι → ℝ
  y : ι → ℝ

namespace Economy

variable {ι : Type} [Fintype ι] (E : Economy ι) (x : Scheme ι)

def util (i : ι) (c y : ℝ) : ℝ := c - E.k i y

def IC : Prop := ∀ i j, E.util i (x.c j) (x.y j) ≤ E.util i (x.c i) (x.y i)

def Balanced : Prop := ∑ i, E.n i * (x.c i - x.y i) ≤ 0

def gain (i : ι) : ℝ := E.util i (x.c i) (x.y i) - E.V i

noncomputable def received : ℝ := ∑ i, E.n i * max (E.gain x i) 0

noncomputable def paid : ℝ := ∑ i, E.n i * max (-E.gain x i) 0

def Unique : Prop := ∀ i y, y - E.k i y = E.V i → y = E.ystar i

def slack (i j : ι) : ℝ := E.V i - (E.ystar j - E.k i (E.ystar j))

theorem slack_nonneg (i j : ι) : 0 ≤ E.slack i j := by
  unfold slack; linarith [E.V_ge i (E.ystar j)]

theorem slack_self (i : ι) : E.slack i i = 0 := by
  unfold slack; linarith [E.V_eq i]

theorem received_sub_paid : E.received x - E.paid x = ∑ i, E.n i * E.gain x i := by
  unfold received paid
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, Contract.max_zero_sub_max_neg_zero]

theorem total_split : ∑ i, E.n i * E.gain x i =
    ∑ i, E.n i * (x.c i - x.y i) + ∑ i, E.n i * (x.y i - E.k i (x.y i) - E.V i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gain, util]; ring

theorem excess_nonpos : ∑ i, E.n i * (x.y i - E.k i (x.y i) - E.V i) ≤ 0 :=
  Finset.sum_nonpos fun i _ => by nlinarith [E.n_pos i, E.V_ge i (x.y i)]

theorem lam_ge_one (hB : E.Balanced x) : E.received x ≤ E.paid x := by
  have h1 := E.received_sub_paid x
  rw [E.total_split x] at h1
  have hB' : ∑ i, E.n i * (x.c i - x.y i) ≤ 0 := hB
  linarith [E.excess_nonpos x]

theorem efficient_of_no_loss (hB : E.Balanced x) (hU : E.Unique) (h : E.paid x ≤ E.received x) (i : ι) :
    x.y i = E.ystar i := by
  have h1 := E.received_sub_paid x
  rw [E.total_split x] at h1
  have hB' : ∑ i, E.n i * (x.c i - x.y i) ≤ 0 := hB
  have hs := E.excess_nonpos x
  have hz : ∑ j, E.n j * (x.y j - E.k j (x.y j) - E.V j) = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => by nlinarith [E.n_pos j, E.V_ge j (x.y j)]).1 hz i
    (Finset.mem_univ i)
  have h0 : x.y i - E.k i (x.y i) - E.V i = 0 := by
    rcases mul_eq_zero.1 hall with h | h
    · exact absurd h (E.n_pos i).ne'
    · exact h
  exact hU i _ (by linarith)

theorem gap_le_slack (hIC : E.IC x) (hB : E.Balanced x) (hU : E.Unique) (h : E.paid x ≤ E.received x) (i j : ι) :
    E.gain x j - E.gain x i ≤ E.slack i j := by
  have hy := E.efficient_of_no_loss x hB hU h
  have hic := hIC i j
  unfold util at hic
  rw [hy i, hy j] at hic
  unfold gain util slack
  rw [hy i, hy j]
  linarith [E.V_eq i, E.V_eq j]

theorem lam_gt_one (hIC : E.IC x) (hB : E.Balanced x) (hU : E.Unique) {i j : ι}
    (h : E.slack i j < E.gain x j - E.gain x i) : E.received x < E.paid x := by
  by_contra hc
  linarith [E.gap_le_slack x hIC hB hU (not_lt.1 hc) i j]

theorem pooled_no_redistribution (hIC : E.IC x) (hB : E.Balanced x) (hU : E.Unique)
    (hp : ∀ i j, E.ystar i = E.ystar j) (h : E.paid x ≤ E.received x) (i : ι) : E.gain x i = 0 := by
  have hsl : ∀ i j, E.slack i j = 0 := fun i j => by
    unfold slack; rw [← hp i j]; linarith [E.V_eq i]
  have heq : ∀ j, E.gain x j = E.gain x i := fun j => by
    have a1 := E.gap_le_slack x hIC hB hU h i j
    have a2 := E.gap_le_slack x hIC hB hU h j i
    rw [hsl] at a1 a2; linarith
  have hsum : ∑ j, E.n j * E.gain x j = 0 := by
    have := E.received_sub_paid x; have := E.lam_ge_one x hB; linarith
  rw [Finset.sum_congr rfl fun j _ => by rw [heq j], ← Finset.sum_mul] at hsum
  have hpos : 0 < ∑ j, E.n j := Finset.sum_pos (fun j _ => E.n_pos j) ⟨i, Finset.mem_univ i⟩
  rcases mul_eq_zero.1 hsum with h1 | h1
  · exact absurd h1 hpos.ne'
  · exact h1

theorem chain (hIC : E.IC x) (hB : E.Balanced x) (hU : E.Unique) (h : E.paid x ≤ E.received x) (g : ℕ → ι) :
    ∀ m : ℕ, E.gain x (g 0) - E.gain x (g m) ≤ ∑ k ∈ range m, E.slack (g (k + 1)) (g k)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := chain hIC hB hU h g m
    have := E.gap_le_slack x hIC hB hU h (g (m + 1)) (g m)
    linarith

end Economy

theorem quad_key {t : ℝ} (ht : 0 < t) (y : ℝ) : t / 2 - (y - y ^ 2 / (2 * t)) = (y - t) ^ 2 / (2 * t) := by
  field_simp; ring

noncomputable def quad {ι : Type} [Fintype ι] (n θ : ι → ℝ) (hn : ∀ i, 0 < n i) (hθ : ∀ i, 0 < θ i) : Economy ι where
  n := n
  n_pos := hn
  k := fun i y => y ^ 2 / (2 * θ i)
  ystar := θ
  V := fun i => θ i / 2
  V_ge := fun i y => by
    have := quad_key (hθ i) y
    have : 0 ≤ (y - θ i) ^ 2 / (2 * θ i) := by have := hθ i; positivity
    linarith
  V_eq := fun i => by have := hθ i; field_simp; ring

section Quad

variable {ι : Type} [Fintype ι] {n θ : ι → ℝ} {hn : ∀ i, 0 < n i} {hθ : ∀ i, 0 < θ i}

theorem quad_unique : (quad n θ hn hθ).Unique := by
  intro i y hy
  have hk := quad_key (hθ i) y
  change y - y ^ 2 / (2 * θ i) = θ i / 2 at hy
  have h0 : (y - θ i) ^ 2 / (2 * θ i) = 0 := by linarith
  rcases div_eq_zero_iff.1 h0 with h | h
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    change y = θ i
    linarith
  · have := hθ i; linarith

theorem quad_slack (i j : ι) : (quad n θ hn hθ).slack i j = (θ i - θ j) ^ 2 / (2 * θ i) := by
  have := hθ i
  change θ i / 2 - (θ j - θ j ^ 2 / (2 * θ i)) = _
  field_simp; ring

theorem quad_lam_gt_one {x : Scheme ι} (hIC : (quad n θ hn hθ).IC x) (hB : (quad n θ hn hθ).Balanced x) {i j : ι}
    (h : (θ i - θ j) ^ 2 / (2 * θ i) < (quad n θ hn hθ).gain x j - (quad n θ hn hθ).gain x i) :
    (quad n θ hn hθ).received x < (quad n θ hn hθ).paid x :=
  (quad n θ hn hθ).lam_gt_one x hIC hB quad_unique (by rwa [quad_slack])

theorem grid_bound {x : Scheme ι} (hIC : (quad n θ hn hθ).IC x) (hB : (quad n θ hn hθ).Balanced x)
    (h0 : (quad n θ hn hθ).paid x ≤ (quad n θ hn hθ).received x) (g : ℕ → ι) {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (hg : ∀ k, θ (g k) = a + k * h) (m : ℕ) :
    (quad n θ hn hθ).gain x (g 0) - (quad n θ hn hθ).gain x (g m) ≤ m * h ^ 2 / (2 * a) := by
  have hc := (quad n θ hn hθ).chain x hIC hB quad_unique h0 g m
  have hterm : ∀ k ∈ range m, (quad n θ hn hθ).slack (g (k + 1)) (g k) ≤ h ^ 2 / (2 * a) := fun k _ => by
    rw [quad_slack, hg, hg]
    have e : a + ((k + 1 : ℕ) : ℝ) * h - (a + (k : ℝ) * h) = h := by push_cast; ring
    rw [e]
    have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    exact div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have : (m : ℝ) * (h ^ 2 / (2 * a)) = m * h ^ 2 / (2 * a) := by ring
  linarith

end Quad

noncomputable section

namespace MirrleesWorld

open Worlds.Tab3 Contract JointWitness

def θ2 : Fin 2 → ℝ := ![1, 2]

theorem θ2_pos : ∀ i, 0 < θ2 i := by intro i; fin_cases i <;> simp [θ2]

noncomputable abbrev E2 : Economy (Fin 2) := quad (fun _ => 1) θ2 (fun _ => one_pos) θ2_pos

theorem u2 (i : Fin 2) (c y : ℝ) : E2.util i c y = c - y ^ 2 / (2 * θ2 i) := rfl

theorem V2 (i : Fin 2) : E2.V i = θ2 i / 2 := rfl

theorem n2 (i : Fin 2) : E2.n i = 1 := rfl

def Law := {x : Scheme (Fin 2) // E2.IC x ∧ E2.Balanced x ∧ ∀ i, 0 ≤ E2.util i (x.c i) (x.y i)}

def uL (l : Law) (i : Fin 2) : ℝ := E2.util i (l.1.c i) (l.1.y i)

theorem sum_gain (x : Scheme (Fin 2)) : ∑ i, E2.n i * E2.gain x i =
    E2.util 0 (x.c 0) (x.y 0) + E2.util 1 (x.c 1) (x.y 1) - 3 / 2 := by
  rw [Fin.sum_univ_two]
  simp only [Economy.gain, V2, n2, θ2]
  norm_num; ring

theorem uL_le (l : Law) (i : Fin 2) : uL l i ≤ 3 / 2 := by
  have h1 := E2.lam_ge_one l.1 l.2.2.1
  have h2 := E2.received_sub_paid l.1
  rw [sum_gain] at h2
  have a0 := l.2.2.2 0
  have a1 := l.2.2.2 1
  fin_cases i <;> simp only [uL] <;> simp at * <;> linarith

noncomputable def wM (l : Law) (_s b : Fin 3) : ℝ :=
  if b = 0 then uL l 0 - 2 else if b = 1 then uL l 1 - 2 else -1

theorem wM_nonpos (l : Law) (s b : Fin 3) : wM l s b ≤ 0 := by
  unfold wM; have := uL_le l 0; have := uL_le l 1; split_ifs <;> linarith

noncomputable abbrev ML : Contract (Worlds.humans 3) := mk3 Law wM wM_nonpos

theorem welM (l : Law) (s b : Fin 3) : ML.welfare l s b = wM l s b := welfare_mk3 l s b

def lf : Law := ⟨⟨![1, 2], ![1, 2]⟩, by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [u2, θ2] <;> norm_num
  · simp only [Economy.Balanced, n2, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> simp [u2, θ2] <;> norm_num⟩

def rw2 : Law := ⟨⟨![8 / 9, 16 / 9], ![2 / 3, 2]⟩, by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [u2, θ2] <;> norm_num
  · simp only [Economy.Balanced, n2, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> simp [u2, θ2] <;> norm_num⟩

theorem uL_lf : uL lf 0 = 1 / 2 ∧ uL lf 1 = 1 := by
  simp [uL, lf, u2, θ2]; norm_num

theorem uL_rw2 : uL rw2 0 = 2 / 3 ∧ uL rw2 1 = 7 / 9 := by
  simp [uL, rw2, u2, θ2]; norm_num

theorem no_law (l : Law) (h0 : uL l 0 = 2 / 3) (h1 : uL l 1 = 5 / 6) : False := by
  have hs := E2.received_sub_paid l.1
  rw [sum_gain] at hs
  have hg : (1 / 4 : ℝ) < E2.gain l.1 0 - E2.gain l.1 1 := by
    simp only [Economy.gain, V2, θ2]
    simp only [uL] at h0 h1
    rw [h0, h1]; norm_num
  have hsl : E2.slack 1 0 = 1 / 4 := by rw [quad_slack]; simp [θ2]; norm_num
  have hlt := E2.lam_gt_one l.1 l.2.1 l.2.2.1 quad_unique (i := 1) (j := 0) (by rw [hsl]; exact hg)
  simp only [uL] at h0 h1
  rw [h0, h1] at hs
  linarith

theorem noFree_M : NoFreeTransfers ML GK := by
  obtain ⟨f0, f1⟩ := uL_lf
  obtain ⟨r0, r1⟩ := uL_rw2
  refine ⟨lf, Set.mem_univ _, fun _ b => if b = 0 then 1 / 6 else if b = 1 then -(1 / 6) else 0,
    fun s => by rw [sum_GK]; simp, fun s b hb => ?_, ?_⟩
  · have hb' : b = 0 ∨ b = 1 := by simpa [GK] using hb
    rcases hb' with rfl | rfl
    · refine ⟨⟨lf, Set.mem_univ _, ?_⟩, ⟨rw2, Set.mem_univ _, ?_⟩⟩ <;>
        simp only [wM, f0, r0] <;> norm_num
    · refine ⟨⟨rw2, Set.mem_univ _, ?_⟩, ⟨lf, Set.mem_univ _, ?_⟩⟩ <;>
        simp only [wM, f1, r1] <;> norm_num
  · rintro ⟨l'', -, hw⟩
    have h0 := hw 0 0
    have h1 := hw 0 1
    simp only [wM, GK, f0, f1] at h0 h1
    norm_num at h0 h1
    exact no_law l'' (by linarith) (by linarith)

theorem not_bounded_M : ¬ BoundedTransfers ML GK := fun hB => clash_free_transfers hB noFree_M

theorem mirrlees_world : BadMinority ML ∧ NoFreeTransfers ML GK ∧ ¬ BoundedTransfers ML GK :=
  ⟨badMinority_mk3, noFree_M, not_bounded_M⟩

end MirrleesWorld

end

namespace Impl

structure Polity where
  Y : ℝ
  base : ℝ
  N : ℝ
  a : ℝ
  r : ℝ
  q : ℝ
  lam : ℝ
  hN : 0 ≤ N
  ha : 0 ≤ a
  hr0 : 0 ≤ r
  hr1 : r ≤ 1
  hq0 : 0 ≤ q
  hq1 : q ≤ 1
  hlam : 1 ≤ lam

structure Order where
  boundary : Bool
  animal : Bool
  appeal : Bool
  burden : Bool

def Meets4 (o : Order) : Prop := o.boundary = true ∧ o.animal = true ∧ o.appeal = true ∧ o.burden = true

def load (P : Polity) : ℝ := P.N * P.r * (1 + P.q + P.q ^ 2)

def cost (P : Polity) (o : Order) : ℝ := P.base + if o.appeal then P.lam * P.a * load P else 0

def Feasible (P : Polity) (o : Order) : Prop := cost P o ≤ P.Y

variable (P : Polity)

theorem free_limits (o : Order) :
    cost P { o with boundary := true, animal := true, burden := true } = cost P o := rfl

theorem exists_iff : (∃ o, Meets4 o ∧ Feasible P o) ↔ P.base + P.lam * P.a * load P ≤ P.Y := by
  constructor
  · rintro ⟨o, ⟨-, -, hc, -⟩, hf⟩
    simpa [Feasible, cost, hc] using hf
  · intro h
    exact ⟨⟨true, true, true, true⟩, ⟨rfl, rfl, rfl, rfl⟩, by simpa [Feasible, cost] using h⟩

theorem load_le : load P ≤ 3 * P.N := by
  unfold load
  have h1 : P.q ^ 2 ≤ 1 := by nlinarith [P.hq0, P.hq1]
  have h2 : 1 + P.q + P.q ^ 2 ≤ 3 := by linarith [P.hq1]
  have h3 : 0 ≤ 1 + P.q + P.q ^ 2 := by nlinarith [P.hq0]
  have h4 : P.N * P.r ≤ P.N := by nlinarith [P.hN, P.hr1]
  have h5 : 0 ≤ P.N * P.r := mul_nonneg P.hN P.hr0
  nlinarith

theorem sufficient (h : P.base + 3 * P.lam * P.a * P.N ≤ P.Y) : ∃ o, Meets4 o ∧ Feasible P o := by
  refine (exists_iff P).2 ?_
  have hl := load_le P
  have : P.lam * P.a * load P ≤ P.lam * P.a * (3 * P.N) :=
    mul_le_mul_of_nonneg_left hl (mul_nonneg (by linarith [P.hlam]) P.ha)
  nlinarith

theorem only_appeal_conflicts (hb : P.base ≤ P.Y) (hn : P.Y < P.base + P.lam * P.a * load P) :
    (∀ o, Feasible P o → o.appeal = false) ∧
      Feasible P ⟨true, true, false, true⟩ := by
  refine ⟨fun o ho => ?_, by simpa [Feasible, cost] using hb⟩
  by_contra hc
  have : o.appeal = true := by simpa using hc
  simp [Feasible, cost, this] at ho
  linarith

theorem no_appeal_from_every_decision : ¬ ∃ f : Fin 4 → Fin 4, ∀ i, i < f i := by
  rintro ⟨f, hf⟩
  have := hf 3
  have : (f 3).val ≤ 3 := Nat.lt_succ_iff.1 (f 3).isLt
  have h3 := (Fin.lt_def.1 (hf 3))
  simp at h3
  omega

theorem implementation_witness :
    FourLimits.C₅.Justified FourLimits.pStar ∧ BadMinority FourLimits.C₅ ∧
      (∀ p ∈ FourLimits.C₅.feasible, FourLimits.Boundary p.2 ∧ FourLimits.AppealLimit p.2 ∧
        FourLimits.BurdenLimit p.2) ∧
      (∀ i, (FourLimits.hearings i).length ≤ 3) ∧
      (∀ P : Polity, (∃ o, Meets4 o ∧ Feasible P o) ↔ P.base + P.lam * P.a * load P ≤ P.Y) ∧
      (∀ P : Polity, P.base + 3 * P.lam * P.a * P.N ≤ P.Y → ∃ o, Meets4 o ∧ Feasible P o) ∧
      ¬ ∃ f : Fin 4 → Fin 4, ∀ i, i < f i := by
  obtain ⟨hJ, -, hB, -, -, -, hall, hh, -⟩ := FourLimits.fourLimits_consistent
  exact ⟨hJ, hB, fun p hp => ⟨(hall p hp).1, (hall p hp).2.2.1, (hall p hp).2.2.2.1⟩, fun i => (hh i).2,
    exists_iff, sufficient, no_appeal_from_every_decision⟩

end Impl

end Lex.LambdaDerived
