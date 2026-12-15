import Lex.BoundedTransfers
import Lex.StatusLifts

open Finset

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

noncomputable def received (C : Contract W) (G : Finset W.Being) (τ : C.State → W.Being → ℝ) (s : C.State) : ℝ :=
  ∑ b ∈ G, max (τ s b) 0

noncomputable def paid (C : Contract W) (G : Finset W.Being) (τ : C.State → W.Being → ℝ) (s : C.State) : ℝ :=
  ∑ b ∈ G, max (-τ s b) 0

def CostlyTransfers (C : Contract W) (G : Finset W.Being) (lam : ℝ) : Prop :=
  ∀ l' ∈ C.feasible, ∀ τ : C.State → W.Being → ℝ, (∀ s, paid C G τ s = lam * received C G τ s) →
    (∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) → ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

def WastefulTransfers (C : Contract W) (G : Finset W.Being) (lam : ℝ) : Prop :=
  ∀ l' ∈ C.feasible, ∀ τ : C.State → W.Being → ℝ, (∀ s, lam * received C G τ s ≤ paid C G τ s) →
    (∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) → ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

variable {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem max_zero_sub_max_neg_zero (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

theorem received_sub_paid (τ : C.State → W.Being → ℝ) (s : C.State) :
    received C G τ s - paid C G τ s = ∑ b ∈ G, τ s b := by
  unfold received paid
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => max_zero_sub_max_neg_zero _

theorem received_nonneg (τ : C.State → W.Being → ℝ) (s : C.State) : 0 ≤ received C G τ s :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem paid_nonneg (τ : C.State → W.Being → ℝ) (s : C.State) : 0 ≤ paid C G τ s :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem costlyTransfers_one_iff : CostlyTransfers C G 1 ↔ BoundedTransfers C G := by
  have key : ∀ (τ : C.State → W.Being → ℝ) s,
      (paid C G τ s = 1 * received C G τ s ↔ ∑ b ∈ G, τ s b = 0) := by
    intro τ s
    have := received_sub_paid (C := C) (G := G) τ s
    constructor <;> intro h <;> linarith
  constructor
  · intro h l' hl' τ hτ hr
    exact h l' hl' τ (fun s => (key τ s).2 (hτ s)) hr
  · intro h l' hl' τ hτ hr
    exact h l' hl' τ (fun s => (key τ s).1 (hτ s)) hr

theorem BoundedTransfers.costly_one (h : BoundedTransfers C G) : CostlyTransfers C G 1 :=
  costlyTransfers_one_iff.2 h

theorem WastefulTransfers.costly (h : WastefulTransfers C G lam) : CostlyTransfers C G lam :=
  fun l' hl' τ hτ hr => h l' hl' τ (fun s => (hτ s).ge) hr

theorem WastefulTransfers.mono {mu : ℝ} (h : WastefulTransfers C G lam) (hlm : lam ≤ mu) :
    WastefulTransfers C G mu :=
  fun l' hl' τ hτ hr => h l' hl' τ
    (fun s => (mul_le_mul_of_nonneg_right hlm (received_nonneg τ s)).trans (hτ s)) hr

theorem WastefulTransfers.boundedTransfers (h : WastefulTransfers C G 1) : BoundedTransfers C G :=
  costlyTransfers_one_iff.1 h.costly

noncomputable def gainOf (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (s : C.State) : ℝ :=
  ∑ b ∈ G, max (C.welfare l' s b - C.welfare l s b) 0

noncomputable def lossOf (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (s : C.State) : ℝ :=
  ∑ b ∈ G, max (C.welfare l s b - C.welfare l' s b) 0

theorem gainOf_nonneg (s : C.State) : 0 ≤ gainOf C G l l' s := Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem lossOf_nonneg (s : C.State) : 0 ≤ lossOf C G l l' s := Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem gainOf_sub_lossOf (s : C.State) :
    gainOf C G l l' s - lossOf C G l l' s = total C G l' s - total C G l s := by
  unfold gainOf lossOf total
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := max_zero_sub_max_neg_zero (C.welfare l' s b - C.welfare l s b)
  rwa [neg_sub] at this

theorem cover_iff_total (s : C.State) :
    lam * lossOf C G l l' s ≤ gainOf C G l l' s ↔ (lam - 1) * lossOf C G l l' s ≤ total C G l' s - total C G l s := by
  have e := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  have e2 : (lam - 1) * lossOf C G l l' s = lam * lossOf C G l l' s - lossOf C G l l' s := by ring
  constructor <;> intro h <;> linarith

theorem cover_lt_iff_total (s : C.State) :
    lam * lossOf C G l l' s < gainOf C G l l' s ↔ (lam - 1) * lossOf C G l l' s < total C G l' s - total C G l s := by
  have e := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  have e2 : (lam - 1) * lossOf C G l l' s = lam * lossOf C G l l' s - lossOf C G l l' s := by ring
  constructor <;> intro h <;> linarith

theorem CostlyTransfers.compensated (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s) :
    ∃ l'' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b) ∧
      (∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b) ∧
      ∀ s, lam * lossOf C G l l' s < gainOf C G l l' s → ∃ b ∈ G, C.welfare l s b < C.welfare l'' s b := by
  classical
  let g : C.State → W.Being → ℝ := fun s b => max (C.welfare l' s b - C.welfare l s b) 0
  let θ : C.State → ℝ := fun s => lam * lossOf C G l l' s / gainOf C G l l' s
  have hg0 : ∀ s b, 0 ≤ g s b := fun s b => le_max_right _ _
  have hθ0 : ∀ s, 0 ≤ θ s := fun s => div_nonneg (mul_nonneg hlam (lossOf_nonneg s)) (gainOf_nonneg s)
  have hθ1 : ∀ s, θ s ≤ 1 := fun s => div_le_one_of_le₀ (hcover s) (gainOf_nonneg s)
  have hθg : ∀ s, θ s * gainOf C G l l' s = lam * lossOf C G l l' s := by
    intro s
    rcases (gainOf_nonneg (C := C) (G := G) (l := l) (l' := l') s).eq_or_lt with h0 | hpos
    · have h1 : lam * lossOf C G l l' s = 0 :=
        le_antisymm (h0 ▸ hcover s) (mul_nonneg hlam (lossOf_nonneg s))
      rw [← h0, mul_zero, h1]
    · exact div_mul_cancel₀ _ hpos.ne'
  let τ : C.State → W.Being → ℝ := fun s b =>
    max (C.welfare l s b - C.welfare l' s b) 0 - θ s * max (C.welfare l' s b - C.welfare l s b) 0
  have hres : ∀ s b, C.welfare l' s b + τ s b = C.welfare l s b + (1 - θ s) * g s b := by
    intro s b
    show C.welfare l' s b + (max (C.welfare l s b - C.welfare l' s b) 0 -
        θ s * max (C.welfare l' s b - C.welfare l s b) 0) =
      C.welfare l s b + (1 - θ s) * max (C.welfare l' s b - C.welfare l s b) 0
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  have hparts : ∀ s b, max (τ s b) 0 = max (C.welfare l s b - C.welfare l' s b) 0 ∧
      max (-τ s b) 0 = θ s * max (C.welfare l' s b - C.welfare l s b) 0 := by
    intro s b
    have hθ := hθ0 s
    show max (max (C.welfare l s b - C.welfare l' s b) 0 - θ s * max (C.welfare l' s b - C.welfare l s b) 0) 0 =
        max (C.welfare l s b - C.welfare l' s b) 0 ∧
      max (-(max (C.welfare l s b - C.welfare l' s b) 0 -
        θ s * max (C.welfare l' s b - C.welfare l s b) 0)) 0 =
        θ s * max (C.welfare l' s b - C.welfare l s b) 0
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      have hp : 0 ≤ θ s * (C.welfare l' s b - C.welfare l s b) := mul_nonneg hθ (sub_nonneg.2 h)
      constructor
      · exact max_eq_right (by linarith)
      · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      simp only [mul_zero, sub_zero]
      exact ⟨max_eq_left (sub_nonneg.2 h), max_eq_right (by linarith)⟩
  have hrec : ∀ s, received C G τ s = lossOf C G l l' s := fun s =>
    Finset.sum_congr rfl fun b _ => (hparts s b).1
  have hpaid : ∀ s, paid C G τ s = lam * received C G τ s := by
    intro s
    rw [hrec s, ← hθg s]
    unfold paid gainOf
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (hparts s b).2
  have hlo : ∀ s b, C.welfare l s b ≤ C.welfare l' s b + τ s b := by
    intro s b
    rw [hres s b]
    have := mul_nonneg (sub_nonneg.2 (hθ1 s)) (hg0 s b)
    linarith
  have hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b) := by
    intro s b _
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · refine withinReach_of_between hl hl' (hlo s b) ?_
      rw [hres s b]
      have e : g s b = C.welfare l' s b - C.welfare l s b := max_eq_left (sub_nonneg.2 h)
      rw [e]
      have hp : 0 ≤ θ s * (C.welfare l' s b - C.welfare l s b) := mul_nonneg (hθ0 s) (sub_nonneg.2 h)
      have e2 : C.welfare l s b + (1 - θ s) * (C.welfare l' s b - C.welfare l s b) =
          C.welfare l' s b - θ s * (C.welfare l' s b - C.welfare l s b) := by ring
      linarith
    · refine withinReach_of_between hl hl (hlo s b) ?_
      rw [hres s b]
      have e : g s b = 0 := max_eq_right (sub_nonpos.2 h)
      rw [e, mul_zero, add_zero]
  obtain ⟨l'', hl'', hw⟩ := hT l' hl' τ hpaid hreach
  refine ⟨l'', hl'', fun s b hb => ?_, fun s b hb => ?_, fun s hs => ?_⟩
  · rw [hw s b, ite_eq_right hb, add_zero]
  · rw [hw s b, ite_eq_left hb]; exact hlo s b
  · have hpos : 0 < gainOf C G l l' s := lt_of_le_of_lt (mul_nonneg hlam (lossOf_nonneg s)) hs
    have hθlt : θ s < 1 := (div_lt_one hpos).2 hs
    have hsum : ∑ b ∈ G, (0 : ℝ) < ∑ b ∈ G, g s b := by rw [Finset.sum_const_zero]; exact hpos
    obtain ⟨b, hb, hb'⟩ := Finset.exists_lt_of_sum_lt hsum
    refine ⟨b, hb, ?_⟩
    rw [hw s b, ite_eq_left hb, hres s b]
    have := mul_pos (sub_pos.2 hθlt) hb'
    linarith

theorem costly_pareto (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) :
    ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l := by
  obtain ⟨l'', hl'', hext, hin, hstr⟩ := hT.compensated hlam hl hl' hcover
  refine ⟨l'', hl'', fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · exact hin s b hb
    · rw [hext s b hb]; exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    obtain ⟨b, -, hb⟩ := hstr s hs
    exact ⟨s, b, hb⟩

theorem not_justified_of_costly (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : ¬ C.Justified l := fun hj =>
  hj.efficient (costly_pareto hT hlam hj.1 hl' hout hcover hgt)

theorem costly_superior (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) :
    ∃ l'' ∈ C.feasible, C.Superior l'' l := by
  obtain ⟨l'', hl'', hp⟩ := costly_pareto hT hlam hl hl' hout hcover hgt
  exact ⟨l'', hl'', superior_of_paretoBetter (C := C) hp⟩

theorem costly_pareto_rescaled (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s)
    (f : W.Being → ℝ → ℝ) (hf : ∀ b, StrictMono (f b)) :
    ∃ l'' ∈ C.feasible, (∀ s b, f b (C.welfare l s b) ≤ f b (C.welfare l'' s b)) ∧
      ∃ s b, f b (C.welfare l s b) < f b (C.welfare l'' s b) := by
  obtain ⟨l'', hl'', hle, s, b, hlt⟩ := costly_pareto hT hlam hl hl' hout hcover hgt
  exact ⟨l'', hl'', fun s b => (hf b).monotone (hle s b), s, b, hf b hlt⟩

theorem not_justified_of_costly_total (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, (lam - 1) * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, (lam - 1) * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_of_costly hT hlam hl' hout (fun s => (cover_iff_total s).2 (hcover s))
    (let ⟨s, hs⟩ := hgt; ⟨s, (cover_lt_iff_total s).2 hs⟩)

theorem not_justified_of_costly_one (hT : CostlyTransfers C G 1) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l :=
  not_justified_of_costly_total hT zero_le_one hl' hout (fun s => by rw [sub_self, zero_mul]; linarith [hge s])
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [sub_self, zero_mul]; linarith⟩)

theorem BoundedTransfers.not_justified_of_redistribution' (hB : BoundedTransfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l :=
  not_justified_of_costly_one hB.costly_one hl' hout hge hgt

theorem Waste.not_justified_costly (h : Waste C G l l') (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : l' ∈ C.feasible) (hcover : ∀ s, (lam - 1) * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, (lam - 1) * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_of_costly_total hT (zero_le_one.trans hlam) hf h.out hcover hgt

theorem not_justified_of_total_costly [Nonempty C.State] {κ : C.State → ℝ} {x y M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y)
    (hM : ∀ s, lossOf C G l l' s ≤ M) (hxy : (lam - 1) * M < y - x) : ¬ C.Justified l := by
  have hc : ∀ s, (lam - 1) * lossOf C G l l' s < total C G l' s - total C G l s := by
    intro s
    have h1 : (lam - 1) * lossOf C G l l' s ≤ (lam - 1) * M :=
      mul_le_mul_of_nonneg_left (hM s) (sub_nonneg.2 hlam)
    rw [hl s, hl'' s]
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_costly_total hT (zero_le_one.trans hlam) hl' hout (fun s => (hc s).le) ⟨s₀, hc s₀⟩

section Pairs

variable [DecidableEq W.Being] {x y : W.Being}

theorem JointCost.not_justified_costly {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam) (hf : l' ∈ C.feasible)
    (hcover : ∀ s, (lam - 1) * lossOf C {x, y} l l' s ≤ c s - c' s)
    (hgt : ∃ s, (lam - 1) * lossOf C {x, y} l l' s < c s - c' s) : ¬ C.Justified l := by
  have ht : ∀ s, total C {x, y} l' s - total C {x, y} l s = c s - c' s := fun s => by
    unfold total
    rw [Finset.sum_pair hxy, Finset.sum_pair hxy, h.pair s, h.pair' s]
    ring
  refine not_justified_of_costly_total hT (zero_le_one.trans hlam) hf (fun s b hb => ?_)
    (fun s => by rw [ht s]; exact hcover s) (let ⟨s, hs⟩ := hgt; ⟨s, by rw [ht s]; exact hs⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact h.rest s b hb.1 hb.2

theorem release_not_justified_costly {t : W.Being} {k : ℝ} {dmg : C.State → ℝ} {lB lP : C.Law}
    (h : StatusLifts.ReleaseAny C x t k dmg lB lP) (hxt : x ≠ t) (hT : CostlyTransfers C {x, t} lam)
    (hlam : 0 ≤ lam) (hk : 0 ≤ k) (hcost : ∀ s, (lam - 1) * k ≤ dmg s) (hd : ∃ s, (lam - 1) * k < dmg s)
    (hf : lP ∈ C.feasible) : ¬ C.Justified lB := by
  have hg : ∀ s, gainOf C {x, t} lB lP s = k + dmg s := fun s => by
    unfold gainOf
    rw [Finset.sum_pair hxt, h.injurer s, h.third s,
      show C.welfare lP s x - (C.welfare lP s x + k) = -k by ring,
      show C.welfare lP s t - (C.welfare lP s t - k - dmg s) = k + dmg s by ring,
      max_eq_right (by linarith : -k ≤ 0), max_eq_left (by linarith [h.dmg_nonneg s] : (0 : ℝ) ≤ k + dmg s)]
    ring
  have hlo : ∀ s, lossOf C {x, t} lB lP s = k := fun s => by
    unfold lossOf
    rw [Finset.sum_pair hxt, h.injurer s, h.third s,
      show C.welfare lP s x + k - C.welfare lP s x = k by ring,
      show C.welfare lP s t - k - dmg s - C.welfare lP s t = -(k + dmg s) by ring,
      max_eq_left hk, max_eq_right (by linarith [h.dmg_nonneg s] : -(k + dmg s) ≤ 0)]
    ring
  refine not_justified_of_costly hT hlam hf (fun s b hb => ?_) (fun s => ?_) ?_
  · have hb' : b ≠ x ∧ b ≠ t := by simpa [not_or] using hb
    exact h.rest s b hb'.1 hb'.2
  · rw [hg s, hlo s]; linarith [hcost s]
  · obtain ⟨s, hs⟩ := hd
    exact ⟨s, by rw [hg s, hlo s]; linarith⟩

end Pairs

namespace CostlyToy

def Moves (lam : ℝ) : Set (ℝ × ℝ) := {d | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ d = (s - lam * r, r - lam * s)}

def lA : ℝ × ℝ := (1, 1)

noncomputable def lB : ℝ × ℝ := (3, 1 / 2)

def Reached (lam : ℝ) : Set (ℝ × ℝ) := {v | ∃ d ∈ Moves lam, v = lA + d ∨ v = lB + d}

def ParetoAbove (v w : ℝ × ℝ) : Prop := w.1 ≤ v.1 ∧ w.2 ≤ v.2 ∧ (w.1 < v.1 ∨ w.2 < v.2)

theorem zero_mem_moves (lam : ℝ) : (0 : ℝ × ℝ) ∈ Moves lam :=
  ⟨0, 0, le_refl _, le_refl _, Prod.ext (by simp) (by simp)⟩

theorem moves_add {lam : ℝ} {d e : ℝ × ℝ} (hd : d ∈ Moves lam) (he : e ∈ Moves lam) : d + e ∈ Moves lam := by
  obtain ⟨r, s, hr, hs, rfl⟩ := hd
  obtain ⟨r', s', hr', hs', rfl⟩ := he
  exact ⟨r + r', s + s', by linarith, by linarith,
    Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)⟩

theorem lA_mem (lam : ℝ) : lA ∈ Reached lam := ⟨0, zero_mem_moves lam, Or.inl (add_zero lA).symm⟩

theorem lB_mem (lam : ℝ) : lB ∈ Reached lam := ⟨0, zero_mem_moves lam, Or.inr (add_zero lB).symm⟩

theorem reached_add {lam : ℝ} {v e : ℝ × ℝ} (hv : v ∈ Reached lam) (he : e ∈ Moves lam) : v + e ∈ Reached lam := by
  obtain ⟨d, hd, rfl | rfl⟩ := hv
  · exact ⟨d + e, moves_add hd he, Or.inl (add_assoc _ _ _)⟩
  · exact ⟨d + e, moves_add hd he, Or.inr (add_assoc _ _ _)⟩

theorem pareto_iff {lam : ℝ} (hlam : 1 ≤ lam) : (∃ v ∈ Reached lam, ParetoAbove v lA) ↔ lam < 4 := by
  constructor
  · rintro ⟨v, ⟨d, ⟨r, s, hr, hs, rfl⟩, rfl | rfl⟩, h1, h2, h3⟩
    · simp only [lA, Prod.fst_add, Prod.snd_add] at h1 h2 h3
      have k1 := mul_nonneg (sub_nonneg.2 hlam) hr
      have k2 := mul_nonneg (sub_nonneg.2 hlam) hs
      exfalso
      rcases h3 with h3 | h3 <;> nlinarith
    · simp only [lA, lB, Prod.fst_add, Prod.snd_add] at h1 h2 h3
      by_contra hl4'
      have hl4 : 4 ≤ lam := not_lt.1 hl4'
      have k1 : 0 ≤ lam * (r - lam * s - 1 / 2) := mul_nonneg (by linarith) (by linarith)
      have k2 : 15 * s ≤ (lam ^ 2 - 1) * s := mul_le_mul_of_nonneg_right (by nlinarith) hs
      have hs0 : s = 0 := le_antisymm (by nlinarith) hs
      have hl4' : lam = 4 := le_antisymm (by nlinarith) hl4
      subst hs0 hl4'
      rcases h3 with h3 | h3 <;> linarith
  · intro h4
    refine ⟨lB + (0 - lam * (1 / 2), 1 / 2 - lam * 0),
      ⟨_, ⟨1 / 2, 0, by norm_num, le_refl _, rfl⟩, Or.inr rfl⟩, ?_⟩
    show (1 : ℝ) ≤ 3 + (0 - lam * (1 / 2)) ∧ (1 : ℝ) ≤ 1 / 2 + (1 / 2 - lam * 0) ∧
      ((1 : ℝ) < 3 + (0 - lam * (1 / 2)) ∨ (1 : ℝ) < 1 / 2 + (1 / 2 - lam * 0))
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

theorem no_pareto_of_four_le {lam : ℝ} (hlam : 4 ≤ lam) : ¬ ∃ v ∈ Reached lam, ParetoAbove v lA := fun h =>
  absurd ((pareto_iff (by linarith)).1 h) (not_lt.2 hlam)

theorem choosers_split :
    Chooser id ∧ Chooser (fun x => min x 1) ∧ id lA.1 + id lA.2 < id lB.1 + id lB.2 ∧
      min lB.1 1 + min lB.2 1 < min lA.1 1 + min lA.2 1 := by
  refine ⟨chooser_id, chooser_min 1, by simp only [lA, lB, id]; norm_num, ?_⟩
  simp only [lA, lB]
  rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 3), min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), min_self]
  norm_num

end CostlyToy

end Contract

end Lex
