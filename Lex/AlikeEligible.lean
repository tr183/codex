import Lex.AlikeBase
import Lex.TraitExchange
import Lex.FoundationAxioms2
import Lex.Derived

open Finset

namespace Lex

namespace AlikeEligible

open Contract

variable {W : World}

variable {C : Contract W}

def RightsTestE (C : Contract W) (l : C.Law) : Prop := EqualRightsAmong C (AlikeE C) l

theorem alikeE_iff_alikeV {b b' : W.Being} : AlikeE C b b' ↔ AlikeV C b b' := AlikeReading.alikeR_id_iff.symm

def AlikePerm (C : Contract W) (b b' : W.Being) : Prop := C.chance b = C.chance b' ∧ Nonempty (SwapOf C b b')

def RightsTestPerm (C : Contract W) (l : C.Law) : Prop := EqualRightsAmong C (AlikePerm C) l

theorem AlikePerm.alikeV {b b' : W.Being} (h : AlikePerm C b b') : AlikeV C b b' := alikeV_of_swapOf h.1 h.2.some

open Classical in

theorem alikePerm_symm {b b' : W.Being} (h : AlikePerm C b b') : AlikePerm C b' b := by
  obtain ⟨hc, ⟨σ⟩⟩ := h
  refine ⟨hc.symm, ⟨⟨σ.act, σ.τ, σ.prob_τ, fun r => (σ.capable_σ r).symm, σ.feasible_act, fun l s c => ?_,
    fun l s c => ?_, fun l c r => ?_, fun l s d c => ?_⟩⟩⟩
  · rw [σ.welfare_act, Equiv.swap_comm]
  · rw [σ.suffering_act, Equiv.swap_comm]
  · rw [σ.holds_act, Equiv.swap_comm]
  · rw [σ.power_act, Equiv.swap_comm]

theorem rightsTestPerm_of_rightsTest {l : C.Law} (hl : l ∈ C.feasible) (h : RightsTest C l) : RightsTestPerm C l :=
  equalRightsAmong_mono C (fun _ _ hal => AlikeReading.AlikeR.alikeAt hal.alikeV hl) h

theorem alikeE_of_alikeV {b b' : W.Being} (h : AlikeV C b b') : AlikeE C b b' := alikeE_iff_alikeV.2 h

theorem rightsTestE_of_rightsTest {l : C.Law} (hl : l ∈ C.feasible) (h : RightsTest C l) : RightsTestE C l :=
  equalRightsAmong_mono C (fun _ _ hal => AlikeReading.AlikeR.alikeAt (alikeE_iff_alikeV.1 hal) hl) h

theorem not_rightsTestE_of_alike {l : C.Law} {r : W.Right} {b b' : W.Being} (hal : AlikeE C b b')
    (hb : W.capable b r) (hb' : W.capable b' r) (h : C.holds l b r) (h' : ¬ C.holds l b' r) : ¬ RightsTestE C l :=
  fun hR => h' ((hR r b b' hb hb' hal).1 h)

theorem rightsTestE_of_same_holds {l : C.Law}
    (h : ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)) : RightsTestE C l :=
  fun r b b' hb hb' _ => h r b b' hb hb'

theorem rightsTestE_congr {a b : C.Law} (hh : ∀ x r, C.holds a x r ↔ C.holds b x r) :
    RightsTestE C a ↔ RightsTestE C b := by
  unfold RightsTestE EqualRightsAmong
  simp only [hh]

theorem p1_equalRightsE {l : C.Law} (h : C.Justified l) (hp : EqualRights.PremiseAmong C (AlikeE C)) :
    RightsTestE C l := EqualRights.equalRightsAmong h hp

open Classical in
theorem alikeE_refl (b : W.Being) : AlikeE C b b :=
  ⟨rfl, fun _ => Iff.rfl, ⟨by rw [Equiv.swap_self]; exact SpaceMatch.refl C⟩⟩

open Classical in
theorem AlikeE.symm {b b' : W.Being} (h : AlikeE C b b') : AlikeE C b' b :=
  ⟨h.1.symm, fun r => (h.2.1 r).symm, ⟨by rw [Equiv.swap_comm]; exact h.2.2.some⟩⟩

open Classical in
theorem AlikeE.trans {a b c : W.Being} (h : AlikeE C a b) (h' : AlikeE C b c) : AlikeE C a c := by
  refine ⟨h.1.trans h'.1, fun r => (h.2.1 r).trans (h'.2.1 r), ?_⟩
  by_cases hab : a = b
  · subst hab; exact h'.2.2
  by_cases hac : a = c
  · subst hac; exact (alikeE_refl a).2.2
  obtain ⟨m⟩ := h.2.2
  obtain ⟨n⟩ := h'.2.2
  have e : (Equiv.swap b c).trans ((Equiv.swap a b).trans (Equiv.swap b c)) = Equiv.swap a c := by
    ext x
    simp only [Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  exact ⟨by rw [← e]; exact (n.trans m).trans n⟩

open Classical in

theorem alikeE_congr {C C' : Contract W} (hc : ∀ b, C.chance b = C'.chance b) (m : SpaceMatch C C' (Equiv.refl _))
    (b b' : W.Being) : AlikeE C b b' ↔ AlikeE C' b b' := by
  constructor
  · rintro ⟨h1, h2, ⟨n⟩⟩
    exact ⟨by rw [← hc, ← hc, h1], h2, ⟨(m.symm.trans n).trans m⟩⟩
  · rintro ⟨h1, h2, ⟨n⟩⟩
    exact ⟨by rw [hc, hc, h1], h2, ⟨(m.trans n).trans m.symm⟩⟩

theorem rightsTestE_congr_contract {C C' : Contract W} (hc : ∀ b, C.chance b = C'.chance b)
    (m : SpaceMatch C C' (Equiv.refl _)) {l : C.Law} {l' : C'.Law} (h : ∀ b r, C.holds l b r ↔ C'.holds l' b r) :
    RightsTestE C l ↔ RightsTestE C' l' := by
  unfold RightsTestE EqualRightsAmong
  simp only [h, alikeE_congr hc m]

open Classical in

theorem alikeE_iff_alikeV_of_reduced (hF : ∀ l, l ∈ C.feasible)
    (hL : ∀ l l' : C.Law, (∀ c r, C.holds l c r ↔ C.holds l' c r) → (∀ s c, C.welfare l s c = C.welfare l' s c) →
      (∀ s c, C.suffering l s c = C.suffering l' s c) → (∀ s d c, C.power l s d (.inl c) = C.power l' s d (.inl c)) →
      l = l')
    (hS : ∀ s s' : C.State, (∀ l c, C.welfare l s c = C.welfare l s' c) → (∀ l c, C.suffering l s c = C.suffering l s' c) →
      (∀ l d c, C.power l s d (.inl c) = C.power l s' d (.inl c)) → s = s')
    (b b' : W.Being) : AlikeE C b b' ↔ AlikePerm C b b' := by
  refine ⟨fun ⟨hc, hcap, ⟨m⟩⟩ => ⟨hc, ?_⟩, fun h => alikeE_of_alikeV h.alikeV⟩
  have uniqR : ∀ s t t', 0 < m.γ s t → 0 < m.γ s t' → t = t' := fun s t t' h h' => by
    refine hS t t' (fun l c => ?_) (fun l c => ?_) fun l d c => ?_ <;> obtain ⟨k, -, hk⟩ := m.bwd l (hF l)
    · rw [hk.welfare s t h, hk.welfare s t' h']
    · rw [hk.suffering s t h, hk.suffering s t' h']
    · rw [hk.power s t h, hk.power s t' h']
  have uniqL : ∀ s s' t, 0 < m.γ s t → 0 < m.γ s' t → s = s' := fun s s' t h h' => by
    refine hS s s' (fun l c => ?_) (fun l c => ?_) fun l d c => ?_ <;> obtain ⟨k, -, hk⟩ := m.fwd l (hF l)
    · have h1 := hk.welfare s t h (Equiv.swap b b' c); have h2 := hk.welfare s' t h' (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
    · have h1 := hk.suffering s t h (Equiv.swap b b' c); have h2 := hk.suffering s' t h' (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
    · have h1 := hk.power s t h d (Equiv.swap b b' c); have h2 := hk.power s' t h' d (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
  choose f hf using m.exists_right
  choose g hg using m.exists_left
  choose p _ hp using fun l => m.fwd l (hF l)
  choose q _ hq using fun l => m.bwd l (hF l)
  have hfg : ∀ t, f (g t) = t := fun t => uniqR _ _ _ (hf _) (hg t)
  have hgf : ∀ s, g (f s) = s := fun s => uniqL _ _ _ (hg _) (hf s)
  have uniqLaw : ∀ k l l', LawMatch C C (Equiv.swap b b') m.γ k l → LawMatch C C (Equiv.swap b b') m.γ k l' → l = l' :=
    fun k l l' h h' => hL l l' (fun c r => (h.holds c r).trans (h'.holds c r).symm)
      (fun s c => (h.welfare _ s (hg s) c).trans (h'.welfare _ s (hg s) c).symm)
      (fun s c => (h.suffering _ s (hg s) c).trans (h'.suffering _ s (hg s) c).symm)
      fun s d c => (h.power _ s (hg s) d c).trans (h'.power _ s (hg s) d c).symm
  have uniqLaw' : ∀ k k' l, LawMatch C C (Equiv.swap b b') m.γ k l → LawMatch C C (Equiv.swap b b') m.γ k' l → k = k' := by
    intro k k' l h h'
    refine hL k k' (fun c r => ?_) (fun s c => ?_) (fun s c => ?_) fun s d c => ?_
    · have h1 := h.holds (Equiv.swap b b' c) r; have h2 := h'.holds (Equiv.swap b b' c) r
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
    · have h1 := h.welfare s _ (hf s) (Equiv.swap b b' c); have h2 := h'.welfare s _ (hf s) (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
    · have h1 := h.suffering s _ (hf s) (Equiv.swap b b' c); have h2 := h'.suffering s _ (hf s) (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
    · have h1 := h.power s _ (hf s) d (Equiv.swap b b' c); have h2 := h'.power s _ (hf s) d (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at h1 h2; rw [← h1, ← h2]
  have hγ : ∀ s, m.γ s (f s) = C.prob s := fun s => by
    rw [← m.left s, Finset.sum_eq_single (f s) (fun t _ ht => ?_) fun h => absurd (C.mem_states _) h]
    exact le_antisymm (not_lt.1 fun h => ht (uniqR _ _ _ h (hf s))) (m.nonneg _ _)
  have hγ' : ∀ s, m.γ s (f s) = C.prob (f s) := fun s => by
    rw [← m.right (f s), Finset.sum_eq_single s (fun t _ ht => ?_) fun h => absurd (C.mem_states _) h]
    exact le_antisymm (not_lt.1 fun h => ht (uniqL _ _ _ h (hf s))) (m.nonneg _ _)
  exact ⟨{ act := ⟨p, q, fun l => uniqLaw' _ _ _ (hq (p l)) (hp l), fun l => uniqLaw _ _ _ (hp (q l)) (hq l)⟩
           τ := ⟨f, g, hgf, hfg⟩
           prob_τ := fun s => (hγ' s).symm.trans (hγ s)
           capable_σ := hcap
           feasible_act := fun l => iff_of_true (hF _) (hF _)
           welfare_act := fun l s c => (hp l).welfare s _ (hf s) c
           suffering_act := fun l s c => (hp l).suffering s _ (hf s) c
           holds_act := fun l c r => (hp l).holds c r
           power_act := fun l s d c => (hp l).power s _ (hf s) d c }⟩

open Classical in

theorem AlikeE.exists_lottery {b b' : W.Being} (h : AlikeE C b b') {l : C.Law} (hl : l ∈ C.feasible) :
    ∃ l' ∈ C.feasible, ∀ f : ℝ → ℝ, C.expect f l' b' = C.expect f l b := by
  obtain ⟨-, -, ⟨m⟩⟩ := h
  obtain ⟨l', hl', e⟩ := m.fwd l hl
  refine ⟨l', hl', fun f => m.sum_eq fun s s' hs => ?_⟩
  rw [e.welfare s s' hs, Equiv.swap_apply_right]

theorem AlikeE.exists_expWelfare {b b' : W.Being} (h : AlikeE C b b') {l : C.Law} (hl : l ∈ C.feasible) :
    ∃ l' ∈ C.feasible, C.expWelfare l' b' = C.expWelfare l b := by
  obtain ⟨l', hl', e⟩ := h.exists_lottery hl
  exact ⟨l', hl', e id⟩

theorem not_alikeE_of_lottery {b b' : W.Being} {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, ∃ f : ℝ → ℝ, C.expect f l' b' ≠ C.expect f l b) : ¬ AlikeE C b b' := fun ha => by
  obtain ⟨l', hl', e⟩ := ha.exists_lottery hl
  obtain ⟨f, hf⟩ := h l' hl'
  exact hf (e f)

theorem not_alikeE_of_expWelfare {b b' : W.Being} {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, C.expWelfare l' b' ≠ C.expWelfare l b) : ¬ AlikeE C b b' := fun ha => by
  obtain ⟨l', hl', e⟩ := ha.exists_expWelfare hl
  exact h l' hl' e

theorem not_alikeE_of_wrongful {b b' : W.Being} {lT : C.Law} (hf : lT ∈ C.feasible) {w c pT pN : ℝ} (hc : c ≠ 0)
    (hT1 : pT ≠ 1) (hne : pT ≠ pN) (hb : C.expWelfare lT b = w - (1 - pT) * c)
    (hb' : ∀ l ∈ C.feasible, C.expWelfare l b' = w ∨ C.expWelfare l b' = w - (1 - pN) * c) : ¬ AlikeE C b b' := by
  refine not_alikeE_of_expWelfare hf fun l' hl' e => ?_
  rw [hb] at e
  rcases hb' l' hl' with h | h <;> rw [h] at e
  · rcases mul_eq_zero.1 (show (1 - pT) * c = 0 by linarith) with h0 | h0
    · exact hT1 (by linarith)
    · exact hc h0
  · rcases mul_eq_zero.1 (show (pT - pN) * c = 0 by linarith) with h0 | h0
    · exact hne (by linarith)
    · exact hc h0

theorem not_alikeE_of_chance {b b' : W.Being} (h : C.chance b ≠ C.chance b') : ¬ AlikeE C b b' := fun ha => h ha.1

theorem not_alikeE_of_capable {b b' : W.Being} {r : W.Right} (h : W.capable b r) (h' : ¬ W.capable b' r) :
    ¬ AlikeE C b b' := fun ha => h' ((ha.2.1 r).1 h)

open Classical in

theorem not_alikeE_of_fixed_power {b b' : W.Being} (hne : C.feasible.Nonempty) (s : C.State) {d : Domain} {pw : W.Being → ℝ}
    (hpw : ∀ l ∈ C.feasible, ∀ s c, C.power l s d (.inl c) = pw c) (hd : pw b ≠ pw b') : ¬ AlikeE C b b' := by
  rintro ⟨-, -, ⟨m⟩⟩
  obtain ⟨l, hl⟩ := hne
  obtain ⟨l', hl', e⟩ := m.fwd l hl
  obtain ⟨s', hs⟩ := m.exists_right s
  have := e.power s s' hs d b
  rw [hpw l' hl', hpw l hl, Equiv.swap_apply_left] at this
  exact hd this

theorem pBad_eq_of_conduct {C C' : Contract W} {π : Equiv.Perm W.Being} (m : SpaceMatch C C' π)
    (hbad : ∀ s s', 0 < m.γ s s' → ∀ c, C'.bad s' c ↔ C.bad s (π c)) (c : W.Being) :
    Contract.pBad C' c = Contract.pBad C (π c) := by
  classical
  have h := m.sum_eq (f := fun s => if C.bad s (π c) then 1 else 0) (g := fun s' => if C'.bad s' c then (1 : ℝ) else 0)
    fun s s' hs => by simp only [hbad s s' hs c]
  unfold Contract.pBad
  simpa [Finset.sum_filter] using h

section Relabel

variable (ρ : FoundationAxioms2.Relabel C)

noncomputable def relabelMatch (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) : SpaceMatch C C ρ.σ :=
  SpaceMatch.ofEquiv (Equiv.refl _) (fun _ => rfl)
    (fun l hl => ⟨ρ.act l, (hfeas l).2 hl, ρ.holds_act l, ρ.welfare_act l, ρ.suffering_act l, ρ.power_act l⟩)
    fun l' hl' => ⟨ρ.act.symm l', by rw [← hfeas, Equiv.apply_symm_apply]; exact hl', by
      have e := ρ.act.apply_symm_apply l'
      refine ⟨fun c r => ?_, fun s c => ?_, fun s c => ?_, fun s d c => ?_⟩
      · rw [← ρ.holds_act, e]
      · rw [← ρ.welfare_act, e]; rfl
      · rw [← ρ.suffering_act, e]; rfl
      · rw [← ρ.power_act, e]; rfl⟩

open Classical in

theorem alikeE_relabel (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) {b b' : W.Being} :
    AlikeE C (ρ.σ b) (ρ.σ b') ↔ AlikeE C b b' := by
  have R := relabelMatch ρ hfeas
  constructor
  · rintro ⟨h1, h2, ⟨m⟩⟩
    refine ⟨by rw [← ρ.chance_σ b, ← ρ.chance_σ b', h1], fun r => by rw [← ρ.capable_σ b, ← ρ.capable_σ b', h2], ⟨?_⟩⟩
    have e : ρ.σ.trans ((Equiv.swap (ρ.σ b) (ρ.σ b')).trans ρ.σ.symm) = Equiv.swap b b' := by
      have := Equiv.symm_trans_swap_trans (ρ.σ b) (ρ.σ b') ρ.σ.symm
      simpa [Equiv.trans_assoc] using this
    rw [← e]; exact (R.symm.trans m).trans R
  · rintro ⟨h1, h2, ⟨m⟩⟩
    refine ⟨by rw [ρ.chance_σ, ρ.chance_σ, h1], fun r => by rw [ρ.capable_σ, ρ.capable_σ, h2], ⟨?_⟩⟩
    have e : ρ.σ.symm.trans ((Equiv.swap b b').trans ρ.σ) = Equiv.swap (ρ.σ b) (ρ.σ b') := by
      rw [← Equiv.trans_assoc]; exact Equiv.symm_trans_swap_trans b b' ρ.σ
    rw [← e]; exact (R.trans m).trans R.symm

theorem rightsTestE_relabel (hfeas : ∀ l, ρ.act l ∈ C.feasible ↔ l ∈ C.feasible) (l : C.Law) :
    RightsTestE C (ρ.act l) ↔ RightsTestE C l := by
  constructor
  · intro h r b b' hb hb' hal
    have := h r (ρ.σ.symm b) (ρ.σ.symm b') ((ρ.capable_σ _ r).1 (by simpa using hb))
      ((ρ.capable_σ _ r).1 (by simpa using hb')) ((alikeE_relabel ρ hfeas).1 (by simpa using hal))
    simpa [ρ.holds_act] using this
  · intro h r b b' hb hb' hal
    rw [ρ.holds_act, ρ.holds_act]
    exact h r (ρ.σ b) (ρ.σ b') ((ρ.capable_σ b r).2 hb) ((ρ.capable_σ b' r).2 hb') ((alikeE_relabel ρ hfeas).2 hal)

end Relabel

theorem rightsTestE_iff {l : C.Law} (hl : l ∈ C.feasible)
    (h : (∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)) ∨ ¬ RightsTestE C l) :
    RightsTestE C l ↔ RightsTest C l := by
  rcases h with h | h
  · exact iff_of_true (rightsTestE_of_same_holds h) (rightsTest_of_same_holds C h)
  · exact iff_of_false h fun hR => h (rightsTestE_of_rightsTest hl hR)

def OrderOfDecisionE (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law :=
  MinCascade.undom [SufferingTest C A S, FreedomTest C compt, RightsTestE C, Floor C t] S

theorem orderE_eq {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ} (h : ∀ l ∈ S, (RightsTestE C l ↔ AlikeReading.RightsTestR C A l)) :
    OrderOfDecisionE C A S compt t = OrderOfDecision C A S compt t := by
  ext a
  refine and_congr_right fun ha => forall₂_congr fun b hb => not_congr ?_
  simp only [MinCascade.Dom, odTests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, h a ha, h b hb]

open Lex.Checks.TwoOffices (world kindT)
open Lex.Inst.Restriction.UnequalModel (badU)

noncomputable abbrev mk (L : Type) (F : Set L) (loss : L → Fin 3 → Fin 5 → ℝ) (h0 : ∀ l s b, 0 ≤ loss l s b)
    (H : L → Fin 5 → Prop) : Contract world :=
  Assemble.assemble L F
    { State := Fin 3, states := Finset.univ, bad := badU
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => 0 - loss l s b, suffering := fun l s b => loss l s b
      share := fun _ _ _ => 0, good := fun _ x _ => x, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := h0
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => h
      regen_mono := fun _ _ _ h => by simpa using h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := { holds := fun l b _ => H l b })

namespace Listing

def H4 (l : Fin 4) (b : Fin 5) : Prop := (l = 1 ∨ l = 3 → b ≠ 1) ∧ (l = 2 → b ≠ 0)

noncomputable abbrev three : Contract world :=
  mk (Fin 3) Set.univ (fun _ _ _ => 0) (fun _ _ _ => le_rfl) fun l b => H4 l.castSucc b

noncomputable abbrev four (F : Set (Fin 4)) : Contract world :=
  mk (Fin 4) F (fun _ _ _ => 0) (fun _ _ _ => le_rfl) H4

open Classical in

theorem alikePerm_three : AlikePerm three (0 : Fin 5) (1 : Fin 5) :=
  ⟨rfl, ⟨{ act := Equiv.swap 1 2
           τ := Equiv.refl _
           prob_τ := fun _ => rfl
           capable_σ := fun _ => Iff.rfl
           feasible_act := fun _ => Iff.rfl
           welfare_act := fun _ _ _ => rfl
           suffering_act := fun _ _ _ => rfl
           holds_act := fun l c _ => by
             show H4 _ c ↔ H4 _ _
             fin_cases l <;> fin_cases c <;> simp [H4, Equiv.swap_apply_def]
           power_act := fun _ _ _ _ => rfl }⟩⟩

theorem alikeV_three : AlikeV three (0 : Fin 5) (1 : Fin 5) := alikePerm_three.alikeV

open Classical in

theorem not_alikeV_four (F : Set (Fin 4)) {b : Fin 5} (hb : b ≠ 1) : ¬ AlikePerm (four F) (1 : Fin 5) b := by
  rintro ⟨-, ⟨σ⟩⟩
  have key : ∀ l : Fin 4, l = 1 ∨ l = 3 → σ.act l = 2 := by
    intro l hl
    have h : ¬ H4 (σ.act l) b := fun h => by
      exact ((σ.holds_act l b ()).1 h).1 hl (@Equiv.swap_apply_right _ (fun _ _ => Classical.propDecidable _) _ _)
    generalize σ.act l = k at h
    simp only [H4] at h
    by_contra hk
    exact h ⟨fun _ => hb, fun e => absurd e hk⟩
  have := σ.act.injective ((key 1 (Or.inl rfl)).trans (key 3 (Or.inr rfl)).symm)
  exact absurd this (by decide : ¬ (1 : Fin 4) = 3)

open Classical in

noncomputable def same (F : Set (Fin 4)) (hF : ∀ l : Fin 3, l.castSucc ∈ F) :
    SpaceMatch three (four F) (Equiv.refl _) :=
  SpaceMatch.ofEquiv (Equiv.refl _) (fun _ => rfl)
    (fun l _ => ⟨l.castSucc, hF l, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩)
    fun l' _ => by
      have k : ∀ (a : Fin 3) (d : Fin 4), (∀ c, H4 d c ↔ H4 a.castSucc c) → ∃ l ∈ three.feasible,
          (∀ c r, (four F).holds d c r ↔ three.holds l c r) ∧ (∀ s c, (four F).welfare d s c = three.welfare l s c) ∧
          (∀ s c, (four F).suffering d s c = three.suffering l s c) ∧
          ∀ s e c, (four F).power d s e (.inl c) = three.power l s e (.inl c) := fun a d h =>
        ⟨a, Set.mem_univ _, fun c _ => h c, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      fin_cases l'
      · exact k 0 0 fun _ => Iff.rfl
      · exact k 1 1 fun _ => Iff.rfl
      · exact k 2 2 fun _ => Iff.rfl
      · exact k 1 3 fun c => by
          show H4 3 c ↔ H4 1 c
          simp [H4]

theorem alikeE_four (F : Set (Fin 4)) (hF : ∀ l : Fin 3, l.castSucc ∈ F) : AlikeE (four F) (0 : Fin 5) (1 : Fin 5) :=
  (alikeE_congr (C := three) (C' := four F) (fun _ => rfl) (same F hF) (0 : Fin 5) (1 : Fin 5)).1 (alikeE_of_alikeV alikeV_three)

theorem alikeV_without_swapOf (F : Set (Fin 4)) (hF : ∀ l : Fin 3, l.castSucc ∈ F) :
    IsEmpty (SwapOf (four F) (1 : Fin 5) (0 : Fin 5)) ∧ AlikeV (four F) (1 : Fin 5) (0 : Fin 5) :=
  ⟨⟨fun σ => not_alikeV_four F (b := 0) (by decide) ⟨rfl, ⟨σ⟩⟩⟩, alikeE_iff_alikeV.1 (alikeE_four F hF).symm⟩

theorem verdict_turns_on_listing (F : Set (Fin 4)) (hF : ∀ l : Fin 3, l.castSucc ∈ F) :
    ¬ RightsTestPerm three (1 : Fin 3) ∧ RightsTestPerm (four F) (1 : Fin 4) ∧
      ¬ RightsTest three (1 : Fin 3) ∧ ¬ RightsTest (four F) (1 : Fin 4) ∧ RightsTest (four F) (0 : Fin 4) := by
  refine ⟨fun h => ?_, ?_, not_rightsTest_of_alike three (r := ())
    (AlikeReading.AlikeR.alikeAt alikeV_three (Set.mem_univ _)) trivial trivial
    (show H4 _ 0 by simp [H4]) (show ¬ H4 _ 1 by simp [H4]), not_rightsTest_of_alike (four F) (r := ())
    (AlikeReading.AlikeR.alikeAt (alikeE_iff_alikeV.1 (alikeE_four F hF)) (hF 1)) trivial trivial (show H4 _ 0 by simp [H4]) (show ¬ H4 _ 1 by simp [H4]),
    rightsTest_of_same_holds (four F) fun _ b b' _ _ => ?_⟩
  · exact (show ¬ H4 1 1 by simp [H4]) ((h () (0 : Fin 5) (1 : Fin 5) trivial trivial alikePerm_three).1
      (show H4 1 0 by simp [H4]))
  · intro r b b' _ _ hal
    by_cases h : b = 1
    · subst h
      by_cases h' : b' = 1
      · subst h'; exact Iff.rfl
      · exact absurd hal (not_alikeV_four F h')
    · by_cases h' : b' = 1
      · subst h'
        exact absurd (alikePerm_symm hal) (not_alikeV_four F h)
      · exact iff_of_true (show H4 1 b from ⟨fun _ => h, fun e => absurd e (by decide)⟩)
          (show H4 1 b' from ⟨fun _ => h', fun e => absurd e (by decide)⟩)
  · exact iff_of_true (show H4 0 b by simp [H4]) (show H4 0 b' by simp [H4])

end Listing

namespace Informative

noncomputable def loss (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then (if l = 0 ∨ s = 0 then 2 else 0)
  else if (l = 1 ∧ b = 1 ∧ s = 0) ∨ (l = 2 ∧ b = 0 ∧ s = 0) then 3 else 0

theorem loss_nonneg (l s : Fin 3) (b : Fin 5) : 0 ≤ loss l s b := by unfold loss; split_ifs <;> norm_num

def H (l : Fin 3) (b : Fin 5) : Prop := (l = 1 → b ≠ 1) ∧ (l = 2 → b ≠ 0)

noncomputable abbrev ci : Contract world := mk (Fin 3) Set.univ loss loss_nonneg H

open Classical in

theorem alikeV_informative : AlikeV ci (0 : Fin 5) (1 : Fin 5) ∧ pBad ci (0 : Fin 5) < pBad ci (1 : Fin 5) ∧
    ¬ RightsTest ci (1 : Fin 3) ∧ ¬ RightsTestE ci (1 : Fin 3) := by
  have hal : AlikeV ci (0 : Fin 5) (1 : Fin 5) :=
    alikeV_of_swapOf (C := ci) rfl
           { act := Equiv.swap 1 2
             τ := Equiv.refl _
             prob_τ := fun _ => rfl
             capable_σ := fun _ => Iff.rfl
             feasible_act := fun _ => Iff.rfl
             welfare_act := fun l s c => by
               show 0 - loss _ s c = 0 - loss l s _
               fin_cases l <;> fin_cases c <;> simp [loss, Equiv.swap_apply_def]
             suffering_act := fun l s c => by
               show loss _ s c = loss l s _
               fin_cases l <;> fin_cases c <;> simp [loss, Equiv.swap_apply_def]
             holds_act := fun l c _ => by
               show H _ c ↔ H _ _
               fin_cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
             power_act := fun _ _ _ _ => rfl }
  have hr : ¬ RightsTest ci (1 : Fin 3) := not_rightsTest_of_alike ci (r := ())
    (AlikeReading.AlikeR.alikeAt hal (Set.mem_univ _)) trivial trivial
    (show H 1 0 by simp [H]) (show ¬ H 1 1 by simp [H])
  refine ⟨hal, ?_, hr, not_rightsTestE_of_alike (r := ()) (alikeE_of_alikeV hal) trivial trivial
    (show H 1 0 by simp [H]) (show ¬ H 1 1 by simp [H])⟩
  unfold Contract.pBad
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [badU]

end Informative

theorem profiling_not_alikeE {b : Fin 5} (hb : b ≠ 1) :
    ¬ AlikeE TraitThreshold.Profiling.cp (1 : Fin 5) b := by
  refine not_alikeE_of_expWelfare (C := TraitThreshold.Profiling.cp) (l := TraitThreshold.Profiling.lT)
    (Set.mem_univ _) fun l' _ => ?_
  rw [TraitThreshold.Profiling.expWelfare_eq, TraitThreshold.Profiling.expWelfare_eq]
  obtain ⟨x, y⟩ := l'
  fin_cases b <;> cases x <;> cases y <;> simp [TraitThreshold.Profiling.loss] at hb ⊢ <;> norm_num

theorem profiling_passes : RightsTestE TraitThreshold.Profiling.cp TraitThreshold.Profiling.lT := by
  intro r b b' _ _ hal
  by_cases h : b = 1
  · subst h
    by_cases h' : b' = 1
    · subst h'; exact Iff.rfl
    · exact absurd hal (profiling_not_alikeE h')
  · by_cases h' : b' = 1
    · subst h'; exact absurd hal.symm (profiling_not_alikeE h)
    · exact iff_of_true ⟨fun _ => rfl, fun e => absurd e h⟩ ⟨fun _ => rfl, fun e => absurd e h'⟩

end AlikeEligible

end Lex
