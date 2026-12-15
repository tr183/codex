import Lex.Bottlenecks
import Lex.CoreInstances
import Lex.LongRun
import Lex.QuickWins
import Lex.Torts

open Finset Filter Topology

namespace Lex
namespace Clauses
namespace Market

def M29_1 (θ A H : ℝ) : Prop := H ≤ θ * A

theorem M29_1_iff {θ A H : ℝ} (hθ : 0 ≤ θ) (hH : 0 ≤ H) :
    M29_1 θ A H ↔ ∃ D, ∀ m, 0 ≤ m → m ≤ H → m ≤ Bottlenecks.recover θ D A :=
  (Bottlenecks.deters_all_iff hθ hH).symm

def M29_2 {X : Type*} (c π : X → ℝ) (h A : ℝ) : Prop :=
  A < h → ∀ xA xs, Minimizes (Torts.cappedCost c π h A) xA → Torts.EfficientCare c π h xs → π xs ≤ π xA

theorem M29_2_iff {X : Type*} (c π : X → ℝ) (h A : ℝ) : M29_2 c π h A ↔ True :=
  iff_true_intro fun hA _ _ hxA hs => Torts.judgmentProof_more_risk hA hxA hs

section M30

variable {W : World} {C : Contract W}

def M30_1 (p H c θ A m : ℝ) : Prop := θ * A < m ∧ c ≤ p * H

theorem M30_1_iff {p v H c θ A m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    M30_1 p H c θ A m ↔
      ∀ φ, Chooser φ → Concentration.lv φ p v (if m ≤ θ * A then v else v - H) ≤ φ (v - c) :=
  (Bottlenecks.boundary_iff hp0 hp1 hc).symm

def M30_1l (C : Contract W) (E E' : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : Prop :=
  E.Gives lL v (v - H) → E'.Gives lX (v - c) (v - H) → 0 ≤ c → c ≤ H → (1 - E'.p) * c < (E.p - E'.p) * H →
    C.Superior lX lL

theorem M30_1l_iff (E E' : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) :
    M30_1l C E E' lL lX v H c ↔ True :=
  iff_true_intro fun hL hX hc0 hcH hm => Bottlenecks.leaky_control_superior E E' hL hX hc0 hcH hm

def M30_2 (C : Contract W) (E : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : Prop :=
  E.Gives lL v (v - H) → (∀ s b, C.welfare lX s b = v - c) → lL ∈ C.feasible → lX ∈ C.feasible → 0 ≤ H → 0 ≤ c →
    H < c → ¬ C.Justified lX

theorem M30_2_iff (E : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : M30_2 C E lL lX v H c ↔ True :=
  iff_true_intro fun hL hX hLf hXf hH hc => (Bottlenecks.perfect_control E hL hX hLf hXf hH hc).2.1

def M30_3 (C : Contract W) (E : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : Prop :=
  E.Gives lL v (v - H) → (∀ s b, C.welfare lX s b = v - c) → lL ∈ C.feasible → lX ∈ C.feasible → 0 ≤ H → 0 ≤ c →
    (∀ l ∈ C.feasible, l = lL ∨ l = lX) → 0 < E.p → E.p * H < c → c < H → C.Justified lL ∧ C.Justified lX

theorem M30_3_iff (E : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : M30_3 C E lL lX v H c ↔ True :=
  iff_true_intro fun hL hX hLf hXf hH hc => (Bottlenecks.perfect_control E hL hX hLf hXf hH hc).2.2

def M30_3t (C : Contract W) (E : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : Prop :=
  E.Gives lL v (v - H) → (∀ s b, C.welfare lX s b = v - c) → c = E.p * H → 0 < H → 0 < E.p → E.p < 1 →
    lX ∈ C.feasible → C.Superior lX lL ∧ ¬ C.Justified lL

theorem M30_3t_iff (E : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : M30_3t C E lL lX v H c ↔ True :=
  iff_true_intro fun hL hX htie hH hp0 hp1 hXf => CoreInstances.control_superior_at_tie E hL hX htie hH hp0 hp1 hXf

end M30

section M31

variable {W : World} {C : Contract W}

def M31_1 (C : Contract W) (Z : Catastrophe.Hazard C) (p : ℝ) (lL lX : C.Law) (v H c : ℝ) : Prop :=
  Catastrophe.Accumulates Z p → Contract.Continues C →
    (∀ s b, C.welfare lL s b = if Z.after s b then v - H else v) → (∀ s b, C.welfare lX s b = v - c) → 0 ≤ c →
    c < H → C.Superior lX lL

theorem M31_1_iff (Z : Catastrophe.Hazard C) (p : ℝ) (lL lX : C.Law) (v H c : ℝ) :
    M31_1 C Z p lL lX v H c ↔ True :=
  iff_true_intro fun hA hF hL hX hc0 hcH => Bottlenecks.control_superior_longrun Z hA hF hL hX hc0 hcH

def M31_2 (p : ℝ) : Prop := 0 < p → p ≤ 1 → Tendsto (fun n : ℕ => (1 - p) ^ (n + 1)) atTop (𝓝 0)

theorem M31_2_iff (p : ℝ) : M31_2 p ↔ True :=
  iff_true_intro fun hp hp1 =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp (tendsto_add_atTop_nat 1)

end M31

section M32

variable {W : World} {C : Contract W}

def M32_1 (d : ℝ → ℝ) (eB eU B k n κ : ℝ) : Prop :=
  Monotone d → (∀ x, 0 ≤ d x) → eB ≤ eU → eU ≤ 1 → 0 ≤ B → 0 < k → k ≤ n →
    Bottlenecks.leak d eB B k ≤ Bottlenecks.leak d eU B n ∧ (0 < κ → k < n → k * κ < n * κ)

theorem M32_1_iff (d : ℝ → ℝ) (eB eU B k n κ : ℝ) : M32_1 d eB eU B k n κ ↔ True :=
  iff_true_intro fun hd hd0 he heU hB hk hkn =>
    ⟨Bottlenecks.bottleneck_leaks_less hd hd0 he heU hB hk hkn, fun hκ hlt => Bottlenecks.bottleneck_cheaper hκ hlt⟩

def M32_2 (C : Contract W) (x y : W.Being) : Prop :=
  W.actor x → W.actor y → 0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y

theorem M32_2_iff (hE : C.EqualBadChance) (x y : W.Being) : M32_2 C x y ↔ True :=
  iff_true_intro fun hx hy => Bottlenecks.exemption_leaks hE hx hy

end M32

section M33

variable {W : World} {C : Contract W}

def M33_1 (C : Contract W) (E₁ E₂ : Concentration.Exposure C) (l₁ l₂ : C.Law) (v H c π p : ℝ) : Prop :=
  E₁.Gives l₁ v (v - H) → E₂.Gives l₂ (v - c) (v - H) → E₁.p = π * p → E₂.p = π * p ^ 2 → 0 ≤ c → c ≤ H →
    (1 - π * p ^ 2) * c < π * p * (1 - p) * H → C.Superior l₂ l₁

theorem M33_1_iff (E₁ E₂ : Concentration.Exposure C) (l₁ l₂ : C.Law) (v H c π p : ℝ) :
    M33_1 C E₁ E₂ l₁ l₂ v H c π p ↔ True := by
  refine iff_true_intro fun h₁ h₂ hp₁ hp₂ hc0 hcH hw => Bottlenecks.verifier_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH ?_
  rw [hp₂]
  linarith

def M33_2 (p H : ℝ) : Prop := (p - p) * H = 0

theorem M33_2_iff (p H : ℝ) : M33_2 p H ↔ True := iff_true_intro (Bottlenecks.check_same_holder p H)

def M33_3 (e j : ℝ) : Prop := j < e

theorem M33_3_iff {p e j : ℝ} (hp : p < 1) : M33_3 e j ↔ QuickWins.missChance p j < QuickWins.missChance p e := by
  have h := QuickWins.second_verifier_gain p e j
  have hp' : 0 < 1 - p := by linarith
  unfold M33_3
  constructor
  · intro hje
    nlinarith
  · intro hm
    by_contra hn
    have hn' : e ≤ j := not_lt.1 hn
    nlinarith

def M33_3i (p e : ℝ) : Prop := QuickWins.missChance p e - QuickWins.missChance p (e * e) = (1 - p) * e * (1 - e)

theorem M33_3i_iff (p e : ℝ) : M33_3i p e ↔ True := iff_true_intro (QuickWins.independent_errors p e)

end M33

section M34

variable {W : World} {C : Contract W}

def M34_1 (C : Contract W) (lP lV : C.Law) (v V c : ℝ) : Prop :=
  (∀ s b, C.welfare lP s b = v - V) → (∀ s b, C.welfare lV s b = v - c) → c < V → Nonempty C.State →
    lV ∈ C.feasible → ¬ C.Efficient lP ∧ ¬ C.Justified lP

theorem M34_1_iff (lP lV : C.Law) (v V c : ℝ) : M34_1 C lP lV v V c ↔ True :=
  iff_true_intro fun hP hV hc hs hVf => Bottlenecks.prohibition_unnecessary hP hV hc hs hVf

def M34_2 (C : Contract W) (E : Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ) : Prop :=
  (∀ s b, C.welfare lP s b = v - V) → E.Gives lV (v - c) (v - H) → H ≤ V → c ≤ V → (1 - E.p) * c + E.p * H < V →
    C.Superior lV lP

theorem M34_2_iff (E : Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ) : M34_2 C E lP lV v V H c ↔ True :=
  iff_true_intro fun hP hV hHV hcV hu => Bottlenecks.verification_every_chooser E hP hV hHV hcV hu

def M34_3 (C : Contract W) (E : Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ) : Prop :=
  (∀ s b, C.welfare lP s b = v - V) → E.Gives lV (v - c) (v - H) → V < H → (1 - E.p) * c + E.p * H = V → 0 < E.p →
    lP ∈ C.feasible → C.Superior lP lV ∧ ¬ C.Justified lV

theorem M34_3_iff (E : Concentration.Exposure C) (lP lV : C.Law) (v V H c : ℝ) : M34_3 C E lP lV v V H c ↔ True :=
  iff_true_intro fun hP hV hVH htie hp0 hPf => CoreInstances.prohibition_superior_at_tie E hP hV hVH htie hp0 hPf

def M34_4a (C : Contract W) (Z : Catastrophe.Hazard C) (ε : ℕ → ℝ) (lV lP : C.Law) (g w z : ℝ) : Prop :=
  LongRun.FreshLeaks Z ε → ¬ Summable ε → Contract.Continues C → LongRun.Leaky Z lV g w → LongRun.Sure C lP z →
    w < z → w ≤ g → C.Superior lP lV

theorem M34_4a_iff (Z : Catastrophe.Hazard C) (ε : ℕ → ℝ) (lV lP : C.Law) (g w z : ℝ) :
    M34_4a C Z ε lV lP g w z ↔ True :=
  iff_true_intro fun hL hns hF hV hP hwz hwg => LongRun.prohibition_superior Z (LongRun.FreshLeaks.recurs Z hL hns) hF hV hP hwz hwg

def M34_6 (ε₀ r : ℝ) : Prop :=
  0 ≤ r → r < 1 → Summable (fun n : ℕ => ε₀ * r ^ n) ∧ ∑' n : ℕ, ε₀ * r ^ n = ε₀ / (1 - r)

theorem M34_6_iff (ε₀ r : ℝ) : M34_6 ε₀ r ↔ True := iff_true_intro fun hr0 hr1 => LongRun.geometric_leaks hr0 hr1

end M34

section M35

variable {W : World} {C : Contract W}

def M35_1 (C : Contract W) (E E' : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : Prop :=
  E.Gives lL v (v - H) → E'.Gives lX (v - c) (v - c - H) → 0 ≤ H → 0 < c → 0 < E'.p → ¬ C.Superior lX lL

theorem M35_1_iff (E E' : Concentration.Exposure C) (lL lX : C.Law) (v H c : ℝ) : M35_1 C E E' lL lX v H c ↔ True :=
  iff_true_intro fun hL hX hH hc hp' => Bottlenecks.regressive_maximin_objects E E' hL hX hH hc hp'

end M35

end Market
end Clauses
end Lex
