import Lex.Property
import Lex.Migrate.CommonB
import Lex.Migrate.ReachA

namespace Lex.Migrate.PropertyW

open Lex.Contract Lex.Migrate.CommonB Lex.Property

variable {W : World} {C : Contract W}

theorem coase_gap {S dw τ : ℝ} (hτ : 0 ≤ τ) : reached S S τ - reached S dw τ = min (S - dw) τ := by
  unfold reached
  rw [max_eq_left (by linarith : S - τ ≤ S)]
  rcases le_total dw (S - τ) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]

theorem coase_veil_W [Nonempty C.State] {G : Finset W.Being} {lr lw : C.Law} {κ : C.State → ℝ} {S dw τ lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlr : lr ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lw s b ≤ C.welfare lr s b)
    (hr : ∀ s, total C G lr s = κ s + reached S S τ) (hw : ∀ s, total C G lw s = κ s + reached S dw τ)
    (hM : ∀ s, lossOf C G lw lr s ≤ M) (hcov : max (lam - 1) 0 * M < reached S S τ - reached S dw τ) :
    ¬ C.Justified lw :=
  not_justified_of_gap hT hlam hlr hout (fun s => by rw [hr s, hw s]; ring) hM hcov

theorem right_to_higher_value_veil_W [Nonempty C.State] {G : Finset W.Being} {lD lN : C.Law} {κ : C.State → ℝ}
    {g h τ lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hD : ∀ s, total C G lD s = κ s + toDoer g h τ) (hN : ∀ s, total C G lN s = κ s + toNeighbour g h τ) :
    (lD ∈ C.feasible → (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) → (∀ s, lossOf C G lN lD s ≤ M) →
      max (lam - 1) 0 * M < toDoer g h τ - toNeighbour g h τ → ¬ C.Justified lN) ∧
    (lN ∈ C.feasible → (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) → (∀ s, lossOf C G lD lN s ≤ M) →
      max (lam - 1) 0 * M < toNeighbour g h τ - toDoer g h τ → ¬ C.Justified lD) :=
  ⟨fun hf hout hM hcov => not_justified_of_gap hT hlam hf hout (fun s => by rw [hD s, hN s]; ring) hM hcov,
    fun hf hout hM hcov => not_justified_of_gap hT hlam hf hout (fun s => by rw [hD s, hN s]; ring) hM hcov⟩

theorem coase_zero_tc_exact_fails_W {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' lam : ℝ}
    (hlam : lam ≠ 1) (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    {τ : C.State → W.Being → ℝ} (hpaid : ∀ s, paid C G τ s = lam * received C G τ s)
    (hexact : ∀ s, ∀ b ∈ G, C.welfare l' s b + τ s b = C.welfare l s b) :
    ∀ s, ∀ b ∈ G, τ s b = 0 ∧ C.welfare l s b = C.welfare l' s b := by
  intro s
  have hbal : ∑ b ∈ G, τ s b = 0 := by
    have e : ∀ b ∈ G, τ s b = C.welfare l s b - C.welfare l' s b := fun b hb => by linarith [hexact s b hb]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
    have h1 := hl s
    have h2 := hl' s
    rw [reached_zero hd] at h1
    rw [reached_zero hd'] at h2
    unfold total at h1 h2
    linarith
  have hz := ReachA.balanced_costly_zero hlam (hpaid s) hbal
  intro b hb
  refine ⟨hz b hb, ?_⟩
  linarith [hexact s b hb, hz b hb]

noncomputable def czScheme (C : Contract W) (l l' : C.Law) (lam : ℝ) (s : C.State) (b : W.Being) : ℝ :=
  if C.welfare l' s b ≤ C.welfare l s b then C.welfare l s b - C.welfare l' s b
  else -(lam * (C.welfare l' s b - C.welfare l s b))

theorem coase_zero_tc_reach_W {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' lam : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl'f : l' ∈ C.feasible) (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + czScheme C l l' lam s b)) :
    ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l'' s b =
      C.welfare l s b - (lam - 1) * max (C.welfare l' s b - C.welfare l s b) 0) ∧
      ∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b := by
  have hp : ∀ s b, max (-czScheme C l l' lam s b) 0 = lam * max (C.welfare l' s b - C.welfare l s b) 0 := by
    intro s b
    unfold czScheme
    split_ifs with h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero]
    · rw [not_le] at h
      rw [neg_neg, max_eq_left (mul_nonneg hlam (by linarith)), max_eq_left (by linarith)]
  have hr : ∀ s b, max (czScheme C l l' lam s b) 0 = max (C.welfare l s b - C.welfare l' s b) 0 := by
    intro s b
    unfold czScheme
    split_ifs with h
    · rfl
    · rw [not_le] at h
      have hm := mul_nonneg hlam (by linarith : (0 : ℝ) ≤ C.welfare l' s b - C.welfare l s b)
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  have heq : ∀ s, ∑ b ∈ G, max (C.welfare l' s b - C.welfare l s b) 0 =
      ∑ b ∈ G, max (C.welfare l s b - C.welfare l' s b) 0 := by
    intro s
    have e : ∀ b, max (C.welfare l s b - C.welfare l' s b) 0 - max (C.welfare l' s b - C.welfare l s b) 0 =
        C.welfare l s b - C.welfare l' s b := fun b => by
      have := max_zero_sub_max_neg_zero (C.welfare l s b - C.welfare l' s b)
      rwa [neg_sub] at this
    have hsum : ∑ b ∈ G, (C.welfare l s b - C.welfare l' s b) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 := hl s
      have h2 := hl' s
      rw [reached_zero hd] at h1
      rw [reached_zero hd'] at h2
      unfold total at h1 h2
      linarith
    have := Finset.sum_congr rfl (fun b (_ : b ∈ G) => e b)
    rw [hsum, Finset.sum_sub_distrib] at this
    linarith
  have hpaid : ∀ s, paid C G (czScheme C l l' lam) s = lam * received C G (czScheme C l l' lam) s := by
    intro s
    unfold paid received
    rw [Finset.sum_congr rfl (fun b _ => hp s b), Finset.sum_congr rfl (fun b _ => hr s b), ← Finset.mul_sum,
      heq s]
  obtain ⟨l'', hl'', hw⟩ := hT l' hl'f (czScheme C l l' lam) hpaid hreach
  refine ⟨l'', hl'', fun s b hb => ?_, fun s b hb => ?_⟩
  · rw [hw s b, ite_eq_left hb]
    unfold czScheme
    split_ifs with h
    · rw [max_eq_right (by linarith)]; ring
    · rw [not_le] at h
      rw [max_eq_left (by linarith)]; ring
  · rw [hw s b, ite_eq_right hb, add_zero]

theorem exclusion_not_justified_W {ι : Type*} [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} {lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, total C G lx s = κ s + excluded θ U p) (ho : ∀ s, total C G lo s = κ s + ∑ i ∈ U, θ i)
    (hM : ∀ s, lossOf C G lx lo s ≤ M) (hcov : max (lam - 1) 0 * M < ∑ i ∈ U, θ i - excluded θ U p) :
    ¬ C.Justified lx :=
  not_justified_of_gap hT hlam hlo hout (fun s => by rw [hx s, ho s]; ring) hM hcov

theorem free_use_not_justified_W {ι : Type*} [Nonempty C.State] {G : Finset W.Being} {lf lc : C.Law}
    {U : Finset ι} {v h : ι → ℝ} {τc τs : ℝ} {κ : C.State → ℝ} {lam M : ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlc : lc ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lf s b ≤ C.welfare lc s b)
    (hf : ∀ s, total C G lf s = κ s + ∑ i ∈ U, freeSurplus (v i) (h i) τs)
    (hcl : ∀ s, total C G lc s = κ s + ∑ i ∈ U, consentSurplus (v i) (h i) τc)
    (hM : ∀ s, lossOf C G lf lc s ≤ M)
    (hcov : max (lam - 1) 0 * M < ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs -
      ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc) : ¬ C.Justified lf := by
  have e := control_minus_free U v h hc hs
  exact not_justified_of_gap hT hlam hlc hout (fun s => by rw [hcl s, hf s]; linarith [e]) hM hcov

end Lex.Migrate.PropertyW
