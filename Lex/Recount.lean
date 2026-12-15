import Lex.Population

open Finset

namespace Lex.Population

variable {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}

structure Recount.Uniform (R : Recount C₁ C₂) where
  v : C₁.Law → C₁.State → W₁.Lineage → ℝ
  suffering₁ : ∀ l s b, C₁.suffering l s b = v l s (W₁.lineage b)
  suffering₂ : ∀ l s b, C₂.suffering (R.law l) s b = v l (R.state.symm s) (R.lin.symm (W₂.lineage b))
  c : C₁.Law → C₁.State → W₁.Lineage → Prop
  consents₁ : ∀ l s b, C₁.consents l s b ↔ c l s (W₁.lineage b)
  consents₂ : ∀ l s b, C₂.consents (R.law l) s b ↔ c l (R.state.symm s) (R.lin.symm (W₂.lineage b))
  inhabited₁ : ∀ L, ∃ b, W₁.lineage b = L
  inhabited₂ : ∀ L, ∃ b, W₂.lineage b = L

namespace Recount

variable (R : Recount C₁ C₂) (U : R.Uniform)

noncomputable def eW (l : C₁.Law) (L : W₁.Lineage) : ℝ := ∑ s ∈ C₁.states, C₁.prob s * R.u l s L

noncomputable def eS (l : C₁.Law) (L : W₁.Lineage) : ℝ := ∑ s ∈ C₁.states, C₁.prob s * U.v l s L

def ProtectsL (l : C₁.Law) : Prop :=
  ∀ s L, ∀ l' ∈ C₁.feasible, U.v l' s L < U.v l s L →
    U.c l s L ∨ R.eW l' L ≤ R.eW l L ∨ ∃ L', eS R U l L' < eS R U l' L' ∧ eS R U l L ≤ eS R U l' L'

variable {R}

theorem expWelfare₁ (l : C₁.Law) (b : W₁.Being) : C₁.expWelfare l b = R.eW l (W₁.lineage b) := by
  unfold Contract.expWelfare eW
  exact Finset.sum_congr rfl fun s _ => by rw [R.uniform₁]

theorem expSuffering₁ (l : C₁.Law) (b : W₁.Being) : Contract.expSuffering C₁ l b = eS R U l (W₁.lineage b) := by
  unfold Contract.expSuffering eS
  exact Finset.sum_congr rfl fun s _ => by rw [U.suffering₁]

theorem expWelfare₂ (l : C₁.Law) (b : W₂.Being) :
    C₂.expWelfare (R.law l) b = R.eW l (R.lin.symm (W₂.lineage b)) := by
  unfold Contract.expWelfare eW
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, R.uniform₂, Equiv.symm_apply_apply]

theorem expSuffering₂ (l : C₁.Law) (b : W₂.Being) :
    Contract.expSuffering C₂ (R.law l) b = eS R U l (R.lin.symm (W₂.lineage b)) := by
  unfold Contract.expSuffering eS
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, U.suffering₂, Equiv.symm_apply_apply]

theorem protectsL_iff₁ (l : C₁.Law) : C₁.ProtectsExAnte l ↔ ProtectsL R U l := by
  constructor
  · intro h s L l' hl' hlt
    obtain ⟨b, rfl⟩ := U.inhabited₁ L
    rw [← U.suffering₁, ← U.suffering₁] at hlt
    rcases h s b l' hl' hlt with hc | hw | ⟨b', hsp, hb'⟩
    · exact Or.inl ((U.consents₁ l s b).1 hc)
    · exact Or.inr (Or.inl (by rwa [expWelfare₁, expWelfare₁] at hw))
    · exact Or.inr (Or.inr ⟨W₁.lineage b', by rwa [expSuffering₁ U, expSuffering₁ U] at hsp,
        by rwa [expSuffering₁ U, expSuffering₁ U] at hb'⟩)
  · intro h s b l' hl' hlt
    rw [U.suffering₁, U.suffering₁] at hlt
    rcases h s (W₁.lineage b) l' hl' hlt with hc | hw | ⟨L', hsp, hL'⟩
    · exact Or.inl ((U.consents₁ l s b).2 hc)
    · exact Or.inr (Or.inl (by rwa [expWelfare₁, expWelfare₁]))
    · obtain ⟨b', rfl⟩ := U.inhabited₁ L'
      exact Or.inr (Or.inr ⟨b', by rwa [expSuffering₁ U, expSuffering₁ U], by rwa [expSuffering₁ U, expSuffering₁ U]⟩)

theorem protectsL_iff₂ (l : C₁.Law) : C₂.ProtectsExAnte (R.law l) ↔ ProtectsL R U l := by
  constructor
  · intro h s L l' hl' hlt
    obtain ⟨b, hb⟩ := U.inhabited₂ (R.lin L)
    have hL : R.lin.symm (W₂.lineage b) = L := by rw [hb, Equiv.symm_apply_apply]
    have hlt' : C₂.suffering (R.law l') (R.state s) b < C₂.suffering (R.law l) (R.state s) b := by
      rw [U.suffering₂, U.suffering₂, Equiv.symm_apply_apply, hL]; exact hlt
    rcases h (R.state s) b (R.law l') ((R.feasible_iff l').2 hl') hlt' with hc | hw | ⟨b', hsp, hb'⟩
    · rw [U.consents₂, Equiv.symm_apply_apply, hL] at hc
      exact Or.inl hc
    · rw [expWelfare₂, expWelfare₂, hL] at hw
      exact Or.inr (Or.inl hw)
    · rw [expSuffering₂ U, expSuffering₂ U, hL] at hb'
      rw [expSuffering₂ U, expSuffering₂ U] at hsp
      exact Or.inr (Or.inr ⟨_, hsp, hb'⟩)
  · intro h s b l₂ hl₂ hlt
    obtain ⟨l', rfl⟩ := R.law.surjective l₂
    have hl' : l' ∈ C₁.feasible := (R.feasible_iff l').1 hl₂
    rw [U.suffering₂, U.suffering₂] at hlt
    rcases h (R.state.symm s) (R.lin.symm (W₂.lineage b)) l' hl' hlt with hc | hw | ⟨L', hsp, hL'⟩
    · exact Or.inl ((U.consents₂ l s b).2 hc)
    · exact Or.inr (Or.inl (by rwa [expWelfare₂, expWelfare₂]))
    · obtain ⟨b', hb'⟩ := U.inhabited₂ (R.lin L')
      refine Or.inr (Or.inr ⟨b', ?_, ?_⟩)
      · rw [expSuffering₂ U, expSuffering₂ U, hb', Equiv.symm_apply_apply]
        exact hsp
      · rw [expSuffering₂ U, expSuffering₂ U, hb', Equiv.symm_apply_apply]
        exact hL'

include U in

theorem protectsExAnte_iff (l : C₁.Law) : C₂.ProtectsExAnte (R.law l) ↔ C₁.ProtectsExAnte l :=
  (protectsL_iff₂ U l).trans (protectsL_iff₁ U l).symm

theorem valueP_uniform {W : World} (C : Contract W) [DecidableEq W.Lineage] (hG : Contract.CopiesShareGen W) (T : ℕ)
    (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (u : C.State → W.Lineage → ℝ) (hu : ∀ s b, w s b = u s (W.lineage b)) :
    Contract.valueP C T φ w = ∑ s ∈ C.states, C.prob s *
      ∑ L ∈ (W.upto T).image W.lineage, C.standing L * φ (u s L) := by
  unfold Contract.valueP
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (w s b) =
      C.prob s * ∑ b ∈ W.upto T, C.chance b * φ (w s b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1, Contract.sum_chance_lineage C _ (Contract.upto_closed hG T)]
  congr 1
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 hL
  rw [Contract.lmean_of_const (Contract.copiesOf_nonempty b₀) fun b hb => by rw [hu, hb]]

include U in

theorem valueP_negS_eq (T : ℕ) (φ : ℝ → ℝ) (l : C₁.Law) :
    Contract.valueP C₂ T φ (Contract.negS C₂ (R.law l)) = Contract.valueP C₁ T φ (Contract.negS C₁ l) := by
  classical
  rw [valueP_uniform C₂ R.gen₂ T φ _ (fun s L => - U.v l (R.state.symm s) (R.lin.symm L))
      (fun s b => by simp only [Contract.negS, U.suffering₂]),
    valueP_uniform C₁ R.gen₁ T φ _ (fun s L => - U.v l s L) (fun s b => by simp only [Contract.negS, U.suffering₁])]
  have himg : (W₂.upto T).image W₂.lineage = ((W₁.upto T).image W₁.lineage).map R.lin.toEmbedding := by
    ext L₂
    rw [Finset.mem_map_equiv, Finset.mem_image, Finset.mem_image]
    have h := R.horizon T (R.lin.symm L₂)
    rw [Equiv.apply_symm_apply] at h
    simp only [World.mem_upto]
    exact h.symm
  rw [himg]
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  simp [R.standing_eq]

include U in

theorem vSuperior_iff (l' l : C₁.Law) :
    Contract.VSuperior C₂ (R.law l') (R.law l) ↔ Contract.VSuperior C₁ l' l := by
  unfold Contract.VSuperior Contract.SuperiorP Contract.PrefersP
  simp only [valueP_negS_eq U]

include U in

theorem consentExcused_iff (l l' : C₁.Law) :
    Contract.ConsentExcused C₂ (R.law l) (R.law l') ↔ Contract.ConsentExcused C₁ l l' := by
  have h1 : Contract.ConsentExcused C₁ l l' ↔ ∀ s L, U.v l' s L < U.v l s L → U.c l s L := by
    constructor
    · intro h s L hlt
      obtain ⟨b, rfl⟩ := U.inhabited₁ L
      rw [← U.suffering₁, ← U.suffering₁] at hlt
      exact (U.consents₁ l s b).1 (h s b hlt)
    · intro h s b hlt
      rw [U.suffering₁, U.suffering₁] at hlt
      exact (U.consents₁ l s b).2 (h s _ hlt)
  rw [h1]
  constructor
  · intro h s L hlt
    obtain ⟨b, hb⟩ := U.inhabited₂ (R.lin L)
    have hL : R.lin.symm (W₂.lineage b) = L := by rw [hb, Equiv.symm_apply_apply]
    have hlt' : C₂.suffering (R.law l') (R.state s) b < C₂.suffering (R.law l) (R.state s) b := by
      rw [U.suffering₂, U.suffering₂, Equiv.symm_apply_apply, hL]; exact hlt
    have hc := h (R.state s) b hlt'
    rw [U.consents₂, Equiv.symm_apply_apply, hL] at hc
    exact hc
  · intro h s b hlt
    rw [U.suffering₂, U.suffering₂] at hlt
    exact (U.consents₂ l s b).2 (h _ _ hlt)

include U in

theorem veiledProtects_iff (l : C₁.Law) :
    Contract.VeiledProtects C₂ (R.law l) ↔ Contract.VeiledProtects C₁ l := by
  constructor
  · intro h l' hl' hs
    exact (consentExcused_iff U l l').1 (h (R.law l') ((R.feasible_iff l').2 hl') ((vSuperior_iff U l' l).2 hs))
  · intro h l₂ hl₂ hs
    obtain ⟨l', rfl⟩ := R.law.surjective l₂
    exact (consentExcused_iff U l l').2 (h l' ((R.feasible_iff l').1 hl₂) ((vSuperior_iff U l' l).1 hs))

include U in

theorem cascadeSuffering_iff (l : C₁.Law) :
    R.law l ∈ Contract.cascadeSuffering C₂ ↔ l ∈ Contract.cascadeSuffering C₁ := by
  unfold Contract.cascadeSuffering Contract.stepSuffering Contract.filterOr
  simp only [Set.mem_ofPred_eq]
  rw [R.justified_iff, veiledProtects_iff U]
  constructor
  · rintro ⟨hj, hp | hall⟩
    · exact ⟨hj, Or.inl hp⟩
    · refine ⟨hj, Or.inr fun l' hl' hp => hall (R.law l') ((R.justified_iff l').2 hl') ?_⟩
      exact (veiledProtects_iff U l').2 hp
  · rintro ⟨hj, hp | hall⟩
    · exact ⟨hj, Or.inl hp⟩
    · refine ⟨hj, Or.inr fun l₂ hl₂ hp => ?_⟩
      obtain ⟨l', rfl⟩ := R.law.surjective l₂
      exact hall l' ((R.justified_iff l').1 hl₂) ((veiledProtects_iff U l').1 hp)

end Recount

end Lex.Population

namespace Lex.Population.RecountModel

open Lineages.M

noncomputable def uniform : recount.Uniform where
  v l _ L := if l = true ∧ L = 3 then 1 else 0
  suffering₁ _ _ _ := rfl
  suffering₂ _ _ _ := rfl
  c _ _ _ := False
  consents₁ _ _ _ := Iff.rfl
  consents₂ _ _ _ := Iff.rfl
  inhabited₁ L := by
    fin_cases L
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  inhabited₂ L := ⟨L, rfl⟩

theorem recount_protects (l : Bool) : C₂.ProtectsExAnte l ↔ C₁.ProtectsExAnte l :=
  recount.protectsExAnte_iff uniform l

end Lex.Population.RecountModel
