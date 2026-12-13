/-
Lex.JointAllBound: the transfers premise cannot hold, for a group of two, in a society that meets the core's premise
E4.

**The finding.** `Contract.Transfers C G` asks, for every eligible law and every budget-balanced scheme of lump-sum
transfers among the members of `G` (any real numbers summing to zero in every state), for an eligible law that moves
each member's welfare by exactly its transfer. Where the present environment is a given fact (`PresentEnv`, part of
E4's premise in `Derived.PremisesV3`), what a being on Earth can have is bounded under every law: Earth's environment
in generation `n` is at most the present environment regrown `n` times (E2: what a generation takes is gone, and no
generation takes more than there is), a being's share is at most what its generation takes (E3), and welfare is what
a being makes of its share in its environment, less its suffering (E1), increasing in both. So no law can give a member
on Earth an arbitrarily large welfare, and a scheme that moves enough to it from a second member is one no eligible law
realises (`not_transfers`). Every being is on Earth under E4 (`Environment.OneEarthGen`), so **under the core's
premises the transfers premise holds for no group of two or more** (`premisesV3_not_transfers`), in any society with an
eligible law and a state.

**What survives.** The derivations that use the transfers premise use particular schemes: sharing out a gain
(`Transfers.tu`), compensating a loser (`Transfers.compensable`), each bounded by the welfare of laws already
eligible. A bounded form of the premise, transfers that keep every member within what some eligible law gives it, is
not ruled out by this argument; `Lex.JointAll` shows such a form in one society with every other premise it carries.
-/
import Lex.Derived

open Finset

namespace Lex.JointAllBound

variable {W : World} (C : Contract W)

/-- **The environment's ceiling**: the present environment `e0`, regrown `n` times. -/
noncomputable def envCap (e0 : ℝ) : ℕ → ℝ
  | 0 => e0
  | n + 1 => C.regen .earth (envCap e0 n)

variable {C}

/-- **Earth's environment never exceeds its ceiling** (E2): what a generation takes is gone from what the next finds. -/
theorem env_le_cap {e0 : ℝ} (hP : PresentEnv C e0) (l : C.Law) (s : C.State) :
    ∀ n, C.env l s .earth n ≤ envCap C e0 n
  | 0 => by rw [hP.present]; rfl
  | n + 1 => by
    rw [C.env_step]
    have h1 := C.use_nonneg l s .earth n
    have h2 := C.regen_mono .earth (env_le_cap hP l s n)
    show _ ≤ C.regen .earth (envCap C e0 n)
    linarith

/-- **A being's share never exceeds what its generation could take** (E2, E3). -/
theorem share_le_cap {e0 : ℝ} (hP : PresentEnv C e0) (l : C.Law) (s : C.State) {b : W.Being}
    (hb : W.place b = .earth) : C.share l s b ≤ C.regen .earth (envCap C e0 (W.gen b)) := by
  have h1 : C.share l s b ≤ C.use l s .earth (W.gen b) := by
    have := C.budget l s .earth (W.gen b) {b} (fun x hx => by
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨hb, rfl⟩)
    simpa using this
  have h2 := C.env_step l s .earth (W.gen b)
  have h3 := C.env_nonneg l s .earth (W.gen b + 1)
  have h4 := C.regen_mono .earth (env_le_cap hP l s (W.gen b))
  linarith

/-- **What a being on Earth can have is bounded under every law** (E1–E3 with the present environment given). -/
theorem welfare_le_cap {e0 : ℝ} (hP : PresentEnv C e0) (l : C.Law) (s : C.State) {b : W.Being}
    (hb : W.place b = .earth) :
    C.welfare l s b ≤ C.good b (C.regen .earth (envCap C e0 (W.gen b))) (envCap C e0 (W.gen b)) := by
  rw [C.welfare_eq, hb]
  have h1 := C.suffering_nonneg l s b
  have h2 : C.good b (C.share l s b) (C.env l s .earth (W.gen b)) ≤
      C.good b (C.regen .earth (envCap C e0 (W.gen b))) (C.env l s .earth (W.gen b)) :=
    C.good_mono_share b _ (share_le_cap hP l s hb)
  have h3 : C.good b (C.regen .earth (envCap C e0 (W.gen b))) (C.env l s .earth (W.gen b)) ≤
      C.good b (C.regen .earth (envCap C e0 (W.gen b))) (envCap C e0 (W.gen b)) :=
    C.good_mono_env b _ (env_le_cap hP l s _)
  linarith

open Classical in
/-- **The transfers premise fails for a group of two with a member on Earth**, wherever the present environment is
given and some law is eligible: the scheme that moves to the member on Earth one more than its ceiling allows, taken
from a second member, is realised by no law. -/
theorem not_transfers {e0 : ℝ} (hP : PresentEnv C e0) {G : Finset W.Being} {b₁ b₂ : W.Being} (h₁ : b₁ ∈ G)
    (h₂ : b₂ ∈ G) (hne : b₁ ≠ b₂) (hE : W.place b₁ = .earth) {l : C.Law} (hl : l ∈ C.feasible) (s₀ : C.State) :
    ¬ Contract.Transfers C G := by
  intro hT
  set M := C.good b₁ (C.regen .earth (envCap C e0 (W.gen b₁))) (envCap C e0 (W.gen b₁))
  let t : C.State → ℝ := fun s => M + 1 - C.welfare l s b₁
  let τ : C.State → W.Being → ℝ := fun s b => (if b = b₁ then t s else 0) - (if b = b₂ then t s else 0)
  have hsum : ∀ s, ∑ b ∈ G, τ s b = 0 := fun s => by
    simp only [τ, Finset.sum_sub_distrib, Finset.sum_ite_eq', h₁, h₂, ite_true, sub_self]
  obtain ⟨l'', -, hw⟩ := hT l hl τ hsum
  have e := hw s₀ b₁
  rw [if_pos h₁] at e
  have hτ : τ s₀ b₁ = t s₀ := by simp [τ, hne]
  rw [hτ] at e
  have hle := welfare_le_cap hP l'' s₀ hE
  simp only [t] at e
  linarith

/-- **Under the core's premises the transfers premise holds for no group of two or more.** `Derived.PremisesV3` puts
every being on Earth and gives a state, a present environment and an eligible law (E4); then no group with two members
meets `Contract.Transfers`. -/
theorem premisesV3_not_transfers {I : Institutions C} {l : C.Law} (hp : Derived.PremisesV3 C I l)
    {G : Finset W.Being} {b₁ b₂ : W.Being} (h₁ : b₁ ∈ G) (h₂ : b₂ ∈ G) (hne : b₁ ≠ b₂) :
    ¬ Contract.Transfers C G := by
  obtain ⟨e0, -, -, -, -, hP, -, lS, hS, -⟩ := hp.environment
  obtain ⟨s₀⟩ := hp.one_earth.nonempty
  exact not_transfers hP h₁ h₂ hne (hp.one_earth.on_earth b₁) hS s₀

/-- **... equivalently: the transfers premise holds only for groups of at most one being** under the core's
premises. -/
theorem premisesV3_transfers_card {I : Institutions C} {l : C.Law} (hp : Derived.PremisesV3 C I l)
    {G : Finset W.Being} (hT : Contract.Transfers C G) : G.card ≤ 1 := by
  by_contra h
  obtain ⟨b₁, h₁, b₂, h₂, hne⟩ := Finset.one_lt_card.1 (not_le.1 h)
  exact premisesV3_not_transfers hp h₁ h₂ hne hT

end Lex.JointAllBound
