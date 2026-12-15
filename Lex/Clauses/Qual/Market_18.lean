import Lex.Clauses.Qual.FeaturesMarket
import Lex.Bottlenecks
import Lex.Corporations
import Lex.Cyberspace
import Lex.LongRun

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

variable {W : World} {C : Contract W}

def M31_4 (lX lL : C.Law) : Prop := ¬ C.Superior lX lL

theorem M31_4_iff (Z : Catastrophe.Hazard C) {p : ℝ} (hR : ∀ b, Z.q (W.gen b) = p) {lL lX : C.Law} {v H c : ℝ}
    (hL : ∀ s b, C.welfare lL s b = if Z.after s b then v - H else v) (hX : ∀ s b, C.welfare lX s b = v - c)
    (hc : p * H < c) : M31_4 lX lL ↔ True :=
  iff_true_intro (Bottlenecks.reversible_not_superior Z hR hL hX hc)

def M34_5 (Z : Catastrophe.Hazard C) (ε : ℕ → ℝ) : Prop := ∀ n, Z.q n ≤ ∑' k, ε k

theorem M34_5_iff (Z : Catastrophe.Hazard C) {ε : ℕ → ℝ} (hL : LongRun.LeakBound Z ε) (hs : Summable ε) :
    M34_5 Z ε ↔ True :=
  iff_true_intro (LongRun.LeakBound.le_tsum Z hL hs)

open Classical in

def M36_1 (lx ly : C.Law) : Prop := ∀ (T : ℕ) (φ : ℝ → ℝ), C.value T φ lx = C.value T φ ly

open Classical in

theorem M36_1_iff (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : M36_1 lx ly ↔ True :=
  iff_true_intro fun T φ => Bottlenecks.kind_rules_alike hE hx hy hlx hly T φ

def M36_1c (lCap lK : C.Law) : Prop := C.Superior lCap lK

open Classical in

theorem M36_1c_iff {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g) (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hc : c * Contract.mass C < Contract.pBad C x * H) : M36_1c lCap lK ↔ True :=
  iff_true_intro (Bottlenecks.capability_rule_superior hx hK hCap hc)

section M37

variable {K : Type*} [DecidableEq K]

def M37_2 (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law) (s : C.State) (d : Domain)
    (κ σ : ℝ) (m : ℕ) : Prop :=
  ((∀ c, ctrlPower C ctrl H l s d c ≤ κ) → ∀ h ∈ H, C.power l s d h ≤ κ) ∧
    (0 < m → σ ≤ m * κ → σ / m ≤ κ ∧ ∑ _i ∈ Finset.range m, σ / m = σ)

theorem M37_2_iff (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law) (s : C.State)
    (d : Domain) (κ σ : ℝ) (m : ℕ) : M37_2 ctrl H l s d κ σ m ↔ True :=
  iff_true_intro ⟨fun h => Contract.cap_of_ctrlCap h, fun hm hc => Corporations.split_evades hm hc⟩

end M37

def M37_3 (h : ℝ → ℝ) (k' : ℕ) (p : ℝ) : Prop := (k' : ℝ) * (p * h (1 / k')) < p * h 1

theorem M37_3_iff {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k' : ℕ} (hk : 1 < k')
    {p : ℝ} (hp : 0 < p) : M37_3 h k' p ↔ True :=
  iff_true_intro (Cyberspace.single_root_worse hT hk hp)

def M37_3c (p : ℝ) (m : ℕ) : Prop := p ^ (m + 1) < p ^ m

theorem M37_3c_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) : M37_3c p m ↔ True :=
  iff_true_intro (Cyberspace.concurrence_slip hp0 hp1 m)

end Market
end Qual
end Clauses
end Lex
