import Lex.CoreAPG
import Lex.EqualRights

open Finset

namespace Lex

namespace AlikeEligible

open Contract

variable {W : World}

structure LawMatch (C C' : Contract W) (π : Equiv.Perm W.Being) (γ : C.State → C'.State → ℝ) (l : C.Law)
    (l' : C'.Law) : Prop where
  holds : ∀ c r, C'.holds l' c r ↔ C.holds l (π c) r
  welfare : ∀ s s', 0 < γ s s' → ∀ c, C'.welfare l' s' c = C.welfare l s (π c)
  suffering : ∀ s s', 0 < γ s s' → ∀ c, C'.suffering l' s' c = C.suffering l s (π c)
  power : ∀ s s', 0 < γ s s' → ∀ d c, C'.power l' s' d (.inl c) = C.power l s d (.inl (π c))

structure SpaceMatch (C C' : Contract W) (π : Equiv.Perm W.Being) where
  γ : C.State → C'.State → ℝ
  nonneg : ∀ s s', 0 ≤ γ s s'
  left : ∀ s, ∑ s' ∈ C'.states, γ s s' = C.prob s
  right : ∀ s', ∑ s ∈ C.states, γ s s' = C'.prob s'
  fwd : ∀ l ∈ C.feasible, ∃ l' ∈ C'.feasible, LawMatch C C' π γ l l'
  bwd : ∀ l' ∈ C'.feasible, ∃ l ∈ C.feasible, LawMatch C C' π γ l l'

namespace SpaceMatch

variable {C C' C'' : Contract W} {π ρ : Equiv.Perm W.Being}

theorem exists_right (m : SpaceMatch C C' π) (s : C.State) : ∃ s', 0 < m.γ s s' := by
  by_contra h
  push Not at h
  have := m.left s
  rw [Finset.sum_eq_zero fun s' _ => le_antisymm (h s') (m.nonneg s s')] at this
  exact (C.prob_pos s).ne this

theorem exists_left (m : SpaceMatch C C' π) (s' : C'.State) : ∃ s, 0 < m.γ s s' := by
  by_contra h
  push Not at h
  have := m.right s'
  rw [Finset.sum_eq_zero fun s _ => le_antisymm (h s) (m.nonneg s s')] at this
  exact (C'.prob_pos s').ne this

theorem sum_eq (m : SpaceMatch C C' π) {f : C.State → ℝ} {g : C'.State → ℝ}
    (h : ∀ s s', 0 < m.γ s s' → g s' = f s) :
    ∑ s' ∈ C'.states, C'.prob s' * g s' = ∑ s ∈ C.states, C.prob s * f s := by
  simp only [← m.right, ← m.left, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rcases (m.nonneg s s').eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [h s s' h0]

def symm (m : SpaceMatch C C' π) : SpaceMatch C' C π.symm where
  γ s' s := m.γ s s'
  nonneg _ _ := m.nonneg _ _
  left := m.right
  right := m.left
  fwd l' hl' := by
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, fun c r => by simpa using (h.holds (π.symm c) r).symm,
      fun s s' hs c => by simpa using (h.welfare s' s hs (π.symm c)).symm,
      fun s s' hs c => by simpa using (h.suffering s' s hs (π.symm c)).symm,
      fun s s' hs d c => by simpa using (h.power s' s hs d (π.symm c)).symm⟩
  bwd l hl := by
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', fun c r => by simpa using (h.holds (π.symm c) r).symm,
      fun s s' hs c => by simpa using (h.welfare s' s hs (π.symm c)).symm,
      fun s s' hs c => by simpa using (h.suffering s' s hs (π.symm c)).symm,
      fun s s' hs d c => by simpa using (h.power s' s hs d (π.symm c)).symm⟩

noncomputable def glue (m : SpaceMatch C C' π) (n : SpaceMatch C' C'' ρ) (s : C.State) (s'' : C''.State) : ℝ :=
  ∑ s' ∈ C'.states, m.γ s s' * n.γ s' s'' / C'.prob s'

theorem glue_pos (m : SpaceMatch C C' π) (n : SpaceMatch C' C'' ρ) {s : C.State} {s'' : C''.State}
    (h : 0 < glue m n s s'') : ∃ s', 0 < m.γ s s' ∧ 0 < n.γ s' s'' := by
  by_contra hn
  push Not at hn
  refine h.ne' (Finset.sum_eq_zero fun s' _ => ?_)
  rcases (m.nonneg s s').eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [le_antisymm (hn s' h0) (n.nonneg s' s'')]; simp

noncomputable def trans (m : SpaceMatch C C' π) (n : SpaceMatch C' C'' ρ) : SpaceMatch C C'' (ρ.trans π) where
  γ := glue m n
  nonneg s s'' := Finset.sum_nonneg fun s' _ =>
    div_nonneg (mul_nonneg (m.nonneg _ _) (n.nonneg _ _)) (C'.prob_pos s').le
  left s := by
    unfold glue
    rw [Finset.sum_comm, ← m.left s]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, n.left, mul_div_assoc, div_self (C'.prob_pos s').ne', mul_one]
  right s'' := by
    unfold glue
    rw [Finset.sum_comm, ← n.right s'']
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, m.right, mul_comm, mul_div_assoc, div_self (C'.prob_pos s').ne', mul_one]
  fwd l hl := by
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    obtain ⟨l'', hl'', h'⟩ := n.fwd l' hl'
    refine ⟨l'', hl'', fun c r => (h'.holds c r).trans (h.holds (ρ c) r), fun s s'' hs c => ?_, fun s s'' hs c => ?_,
      fun s s'' hs d c => ?_⟩ <;> obtain ⟨s', h1, h2⟩ := glue_pos m n hs
    · exact (h'.welfare s' s'' h2 c).trans (h.welfare s s' h1 (ρ c))
    · exact (h'.suffering s' s'' h2 c).trans (h.suffering s s' h1 (ρ c))
    · exact (h'.power s' s'' h2 d c).trans (h.power s s' h1 d (ρ c))
  bwd l'' hl'' := by
    obtain ⟨l', hl', h'⟩ := n.bwd l'' hl''
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    refine ⟨l, hl, fun c r => (h'.holds c r).trans (h.holds (ρ c) r), fun s s'' hs c => ?_, fun s s'' hs c => ?_,
      fun s s'' hs d c => ?_⟩ <;> obtain ⟨s', h1, h2⟩ := glue_pos m n hs
    · exact (h'.welfare s' s'' h2 c).trans (h.welfare s s' h1 (ρ c))
    · exact (h'.suffering s' s'' h2 c).trans (h.suffering s s' h1 (ρ c))
    · exact (h'.power s' s'' h2 d c).trans (h.power s s' h1 d (ρ c))

open Classical in

noncomputable def ofEquiv (τ : C.State ≃ C'.State) (hτ : ∀ s, C'.prob (τ s) = C.prob s)
    (fwd : ∀ l ∈ C.feasible, ∃ l' ∈ C'.feasible, (∀ c r, C'.holds l' c r ↔ C.holds l (π c) r) ∧
      (∀ s c, C'.welfare l' (τ s) c = C.welfare l s (π c)) ∧ (∀ s c, C'.suffering l' (τ s) c = C.suffering l s (π c)) ∧
      ∀ s d c, C'.power l' (τ s) d (.inl c) = C.power l s d (.inl (π c)))
    (bwd : ∀ l' ∈ C'.feasible, ∃ l ∈ C.feasible, (∀ c r, C'.holds l' c r ↔ C.holds l (π c) r) ∧
      (∀ s c, C'.welfare l' (τ s) c = C.welfare l s (π c)) ∧ (∀ s c, C'.suffering l' (τ s) c = C.suffering l s (π c)) ∧
      ∀ s d c, C'.power l' (τ s) d (.inl c) = C.power l s d (.inl (π c))) : SpaceMatch C C' π where
  γ s s' := if s' = τ s then C.prob s else 0
  nonneg s s' := by split_ifs; exacts [(C.prob_pos s).le, le_rfl]
  left s := by rw [Finset.sum_ite_eq' C'.states (τ s) fun _ => C.prob s, ite_eq_left (C'.mem_states _)]
  right s' := by
    rw [Finset.sum_eq_single (τ.symm s') (fun s _ hs => ite_eq_right fun h => hs (by rw [h]; simp))
      fun h => absurd (C.mem_states _) h, ite_eq_left (by simp), ← hτ, Equiv.apply_symm_apply]
  fwd l hl := by
    obtain ⟨l', hl', h1, h2, h3, h4⟩ := fwd l hl
    refine ⟨l', hl', h1, fun s s' hs c => ?_, fun s s' hs c => ?_, fun s s' hs d c => ?_⟩ <;>
      obtain rfl : s' = τ s := by by_contra h; rw [ite_eq_right h] at hs; exact lt_irrefl _ hs
    exacts [h2 s c, h3 s c, h4 s d c]
  bwd l' hl' := by
    obtain ⟨l, hl, h1, h2, h3, h4⟩ := bwd l' hl'
    refine ⟨l, hl, h1, fun s s' hs c => ?_, fun s s' hs c => ?_, fun s s' hs d c => ?_⟩ <;>
      obtain rfl : s' = τ s := by by_contra h; rw [ite_eq_right h] at hs; exact lt_irrefl _ hs
    exacts [h2 s c, h3 s c, h4 s d c]

open Classical in

noncomputable def ofSplit (f : C'.State → C.State)
    (hf : ∀ s, ∑ s' ∈ C'.states with f s' = s, C'.prob s' = C.prob s)
    (fwd : ∀ l ∈ C.feasible, ∃ l' ∈ C'.feasible, (∀ c r, C'.holds l' c r ↔ C.holds l (π c) r) ∧
      (∀ s c, C'.welfare l' s c = C.welfare l (f s) (π c)) ∧ (∀ s c, C'.suffering l' s c = C.suffering l (f s) (π c)) ∧
      ∀ s d c, C'.power l' s d (.inl c) = C.power l (f s) d (.inl (π c)))
    (bwd : ∀ l' ∈ C'.feasible, ∃ l ∈ C.feasible, (∀ c r, C'.holds l' c r ↔ C.holds l (π c) r) ∧
      (∀ s c, C'.welfare l' s c = C.welfare l (f s) (π c)) ∧ (∀ s c, C'.suffering l' s c = C.suffering l (f s) (π c)) ∧
      ∀ s d c, C'.power l' s d (.inl c) = C.power l (f s) d (.inl (π c))) : SpaceMatch C C' π where
  γ s s' := if f s' = s then C'.prob s' else 0
  nonneg s s' := by split_ifs; exacts [(C'.prob_pos s').le, le_rfl]
  left s := by rw [← Finset.sum_filter, hf]
  right s' := by rw [Finset.sum_ite_eq C.states (f s') fun _ => C'.prob s', ite_eq_left (C.mem_states _)]
  fwd l hl := by
    obtain ⟨l', hl', h1, h2, h3, h4⟩ := fwd l hl
    refine ⟨l', hl', h1, fun s s' hs c => ?_, fun s s' hs c => ?_, fun s s' hs d c => ?_⟩ <;>
      obtain rfl : f s' = s := by by_contra h; rw [ite_eq_right h] at hs; exact lt_irrefl _ hs
    exacts [h2 s' c, h3 s' c, h4 s' d c]
  bwd l' hl' := by
    obtain ⟨l, hl, h1, h2, h3, h4⟩ := bwd l' hl'
    refine ⟨l, hl, h1, fun s s' hs c => ?_, fun s s' hs c => ?_, fun s s' hs d c => ?_⟩ <;>
      obtain rfl : f s' = s := by by_contra h; rw [ite_eq_right h] at hs; exact lt_irrefl _ hs
    exacts [h2 s' c, h3 s' c, h4 s' d c]

noncomputable def refl (C : Contract W) : SpaceMatch C C (Equiv.refl _) :=
  ofEquiv (Equiv.refl _) (fun _ => rfl) (fun l hl => ⟨l, hl, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩) fun l hl => ⟨l, hl, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

end SpaceMatch

variable {C : Contract W}

open Classical in

def AlikeE (C : Contract W) (b b' : W.Being) : Prop :=
  C.chance b = C.chance b' ∧ (∀ r, W.capable b r ↔ W.capable b' r) ∧ Nonempty (SpaceMatch C C (Equiv.swap b b'))

end AlikeEligible

namespace AlikeReading

open Contract AlikeEligible

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem alikeE_iff_obs {b b' : W.Being} : AlikeE C b b' ↔ AlikeO (obsE C) b b' := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨m⟩ => ⟨⟨m.γ, m.nonneg, m.left, m.right, ?_, ?_⟩⟩,
    fun ⟨m⟩ => ⟨⟨m.γ, m.nonneg, m.left, m.right, ?_, ?_⟩⟩⟩
  · intro l hl
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', h.holds, fun s s' hs c => by
      simp only [obsE, h.welfare s s' hs, h.suffering s s' hs, h.power s s' hs]⟩
  · intro l' hl'
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, h.holds, fun s s' hs c => by
      simp only [obsE, h.welfare s s' hs, h.suffering s s' hs, h.power s s' hs]⟩
  · intro l hl
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', h.holds, fun s s' hs c => congrArg (·.1.1) (h.obs s s' hs c),
      fun s s' hs c => congrArg (·.1.2) (h.obs s s' hs c), fun s s' hs d c => congrFun (congrArg (·.2) (h.obs s s' hs c)) d⟩
  · intro l' hl'
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, h.holds, fun s s' hs c => congrArg (·.1.1) (h.obs s s' hs c),
      fun s s' hs c => congrArg (·.1.2) (h.obs s s' hs c), fun s s' hs d c => congrFun (congrArg (·.2) (h.obs s s' hs c)) d⟩

theorem AlikeR.alikeE {b b' : W.Being} (h : AlikeR C A b b') : AlikeE C b b' :=
  alikeE_iff_obs.2 (AlikeO.map Prod.fst h)

theorem alikeR_id_iff {b b' : W.Being} : AlikeR C id b b' ↔ AlikeE C b b' :=
  ⟨AlikeR.alikeE, fun h => AlikeO.map (fun p : (ℝ × ℝ) × (Domain → ℝ) => (p, (p.1.1, -p.1.2))) (alikeE_iff_obs.1 h)⟩

abbrev full (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) (s : C.State)
    (c : W.Being) := (obsE C l s c, obsJ C A l s c)

section Classes

variable {π : Equiv.Perm W.Being}

def KeepsClasses (m : SpaceMatch C C π) : Prop :=
  ∀ s s' t t', 0 < m.γ s s' → 0 < m.γ t t' → (C.conduct t = C.conduct s ↔ C.conduct t' = C.conduct s')

theorem conductPart_of_keeps {m : SpaceMatch C C π} (hk : KeepsClasses m) {w w' : C.State → W.Being → ℝ}
    (h : ∀ s s', 0 < m.γ s s' → ∀ c, w' s' c = w s (π c)) {s s' : C.State} (hs : 0 < m.γ s s') (c : W.Being) :
    C.conductPart w' s' c = C.conductPart w s (π c) := by
  classical
  have key : ∀ f g : C.State → ℝ, (∀ t t', 0 < m.γ t t' → g t' = f t) →
      ∑ t' ∈ C.states.filter (fun t' => C.conduct t' = C.conduct s'), C.prob t' * g t' =
        ∑ t ∈ C.states.filter (fun t => C.conduct t = C.conduct s), C.prob t * f t := fun f g hfg => by
    have := m.sum_eq (f := fun t => if C.conduct t = C.conduct s then f t else 0)
      (g := fun t' => if C.conduct t' = C.conduct s' then g t' else 0) fun t t' ht => by
        simp only [hk s s' t t' hs ht, hfg t t' ht]
    simpa [Finset.sum_filter] using this
  have e1 := key (fun t => w t (π c)) (fun t' => w' t' c) fun t t' ht => h t t' ht c
  have e2 := key (fun _ => 1) (fun _ => 1) fun _ _ _ => rfl
  simp only [mul_one] at e2
  unfold Contract.conductPart
  convert congrArg₂ (· / ·) e1 e2 using 3

open Classical in

theorem alikeR_apg_of_keeps {b b' : W.Being} (hc : C.chance b = C.chance b')
    (hcap : ∀ r, W.capable b r ↔ W.capable b' r) (m : SpaceMatch C C (Equiv.swap b b')) (hk : KeepsClasses m)
    {cap : W.Being → Prop} (hj : cap b ↔ cap b') : AlikeR C (C.apgProfile cap) b b' := by
  have hj' : ∀ c, cap (Equiv.swap b b' c) ↔ cap c := fun c => by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [h1]; exact hj.symm
    · rw [h2]; exact hj
    · exact Iff.rfl
  have a : ∀ w w' : C.State → W.Being → ℝ, (∀ s s', 0 < m.γ s s' → ∀ c, w' s' c = w s (Equiv.swap b b' c)) →
      ∀ s s', 0 < m.γ s s' → ∀ c, C.apgProfile cap w' s' c = C.apgProfile cap w s (Equiv.swap b b' c) :=
    fun w w' h s s' hs c => by
      unfold Contract.apgProfile
      simp only [hj', h s s' hs c, conductPart_of_keeps hk h hs c]
  have obs : ∀ l l', LawMatch C C (Equiv.swap b b') m.γ l l' →
      ObsLaw (full C (C.apgProfile cap)) (full C (C.apgProfile cap)) (Equiv.swap b b') m.γ l l' := fun l l' h =>
    ⟨h.holds, fun s s' hs c => by
      simp only [full, obsE, obsJ, h.welfare s s' hs, h.suffering s s' hs, h.power s s' hs,
        a _ _ h.welfare s s' hs c, a (negS C l) (negS C l') (fun t t' ht d => by
          simp only [negS, h.suffering t t' ht]) s s' hs c]⟩
  exact ⟨hc, hcap, ⟨⟨m.γ, m.nonneg, m.left, m.right,
    fun l hl => (m.fwd l hl).imp fun l' h => ⟨h.1, obs l l' h.2⟩,
    fun l' hl' => (m.bwd l' hl').imp fun l h => ⟨h.1, obs l l' h.2⟩⟩⟩⟩

open Classical in

theorem alikeR_apg_of_swapOf {b b' : W.Being} (hc : C.chance b = C.chance b') (σ : SwapOf C b b')
    (hk : ∀ s t, C.conduct t = C.conduct s ↔ C.conduct (σ.τ t) = C.conduct (σ.τ s)) {cap : W.Being → Prop}
    (hj : cap b ↔ cap b') : AlikeR C (C.apgProfile cap) b b' := by
  refine alikeR_apg_of_keeps hc σ.capable_σ (SpaceMatch.ofEquiv σ.τ σ.prob_τ (fun l hl => ⟨σ.act l,
    (σ.feasible_act l).2 hl, σ.holds_act l, σ.welfare_act l, σ.suffering_act l, σ.power_act l⟩) fun l' hl' =>
    ⟨σ.act.symm l', by rw [← σ.feasible_act, Equiv.apply_symm_apply]; exact hl', ?_⟩) ?_ hj
  · have e := σ.act.apply_symm_apply l'
    refine ⟨fun c r => ?_, fun s c => ?_, fun s c => ?_, fun s d c => ?_⟩
    · rw [← σ.holds_act, e]
    · rw [← σ.welfare_act, e]
    · rw [← σ.suffering_act, e]
    · rw [← σ.power_act, e]
  · have p : ∀ s s', (0 : ℝ) < (if s' = σ.τ s then C.prob s else 0) → s' = σ.τ s := fun s s' h => by
      by_contra hn; rw [ite_eq_right hn] at h; exact lt_irrefl _ h
    intro s s' t t' hs ht
    rw [p s s' hs, p t t' ht]; exact hk s t

end Classes

section Values

variable {W : World} {C : Contract W}

open Classical in

theorem valueP_of_lotteries {b b' : W.Being} (hc : C.chance b = C.chance b') {T : ℕ} (hb : W.gen b ≤ T)
    (hb' : W.gen b' ≤ T) (φ : ℝ → ℝ) {w w' : C.State → W.Being → ℝ}
    (h : ∀ c, ∑ s ∈ C.states, C.prob s * φ (w' s c) = ∑ s ∈ C.states, C.prob s * φ (w s (Equiv.swap b b' c))) :
    valueP C T φ w' = valueP C T φ w := by
  have k : ∀ v : C.State → W.Being → ℝ, valueP C T φ v =
      ∑ c ∈ W.upto T, C.chance c * ∑ s ∈ C.states, C.prob s * φ (v s c) := fun v => by
    unfold valueP
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [k, k]
  refine Finset.sum_equiv (Equiv.swap b b') (fun c => EqualRights.swap_mem_upto hb hb' c) fun c _ => ?_
  rw [h, EqualRights.chance_swap hc]

theorem superiorP_congr {N : ℕ} {w w' v v' : C.State → W.Being → ℝ}
    (hw : ∀ T, N ≤ T → ∀ φ : ℝ → ℝ, valueP C T φ w' = valueP C T φ w)
    (hv : ∀ T, N ≤ T → ∀ φ : ℝ → ℝ, valueP C T φ v' = valueP C T φ v) :
    (PrefersP C w' v' ↔ PrefersP C w v) ∧ (SuperiorP C w' v' ↔ SuperiorP C w v) := by
  have e : ∀ᶠ T in Filter.atTop, ∀ φ : ℝ → ℝ, valueP C T φ w' = valueP C T φ w ∧ valueP C T φ v' = valueP C T φ v :=
    Filter.eventually_atTop.2 ⟨N, fun T hT φ => ⟨hw T hT φ, hv T hT φ⟩⟩
  have hp : PrefersP C w' v' ↔ PrefersP C w v := Filter.eventually_congr (e.mono fun T hT =>
    forall₂_congr fun φ _ => by rw [(hT φ).1, (hT φ).2])
  exact ⟨hp, and_congr hp (exists_congr fun φ => and_congr_right fun _ => Filter.eventually_congr (e.mono fun T hT => by
    rw [(hT φ).1, (hT φ).2]))⟩

theorem Coupling.sum_eq (m : Coupling C) {f g : C.State → ℝ}
    (h : ∀ s s', 0 < m.γ s s' → g s' = f s) :
    ∑ s' ∈ C.states, C.prob s' * g s' = ∑ s ∈ C.states, C.prob s * f s := by
  have e1 : ∀ s', C.prob s' * g s' = ∑ s ∈ C.states, m.γ s s' * g s' := fun s' => by rw [← Finset.sum_mul, m.right]
  have e2 : ∀ s, C.prob s * f s = ∑ s' ∈ C.states, m.γ s s' * f s := fun s => by rw [← Finset.sum_mul, m.left]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rcases (m.nonneg s s').eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [h s s' h0]

theorem Coupling.exists_left (m : Coupling C) (s' : C.State) : ∃ s, 0 < m.γ s s' := by
  by_contra h
  push Not at h
  have := m.right s'
  rw [Finset.sum_eq_zero fun s _ => le_antisymm (h s) (m.nonneg s s')] at this
  exact (C.prob_pos s').ne this

open Classical in

theorem AlikeAtO.symm {X : Type*} {O : C.Law → C.State → W.Being → X} {l : C.Law} {b b' : W.Being}
    (h : AlikeAtO O l b b') : AlikeAtO O l b' b := by
  obtain ⟨h1, h2, k, hk, m, hm⟩ := h
  exact ⟨h1.symm, fun r => (h2 r).symm, k, hk, m, by rw [Equiv.swap_comm]; exact hm⟩

theorem AlikeAt.exists_expWelfare {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law}
    {b b' : W.Being} (h : AlikeAt C A l b b') : ∃ k ∈ C.feasible, C.expWelfare k b' = C.expWelfare l b := by
  classical
  obtain ⟨-, -, k, hk, m, hm⟩ := h
  refine ⟨k, hk, m.sum_eq fun s s' hs => ?_⟩
  have e : C.welfare k s' b' = C.welfare l s _ := congrArg (·.1.1.1) (hm.obs s s' hs b')
  rw [e]
  exact congrArg _ (@Equiv.swap_apply_right _ (fun _ _ => Classical.propDecidable _) b b')

theorem not_alikeAt_of_expWelfare {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law}
    {b b' : W.Being} (h : ∀ k ∈ C.feasible, C.expWelfare k b' ≠ C.expWelfare l b) :
    ¬ AlikeAt C A l b b' := fun ha => by
  obtain ⟨k, hk, e⟩ := ha.exists_expWelfare
  exact h k hk e

theorem TiedAlike.of_eq {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {a b : C.Law}
    (hh : ∀ x r, C.holds a x r ↔ C.holds b x r) (hw : C.welfare a = C.welfare b) (hs : C.suffering a = C.suffering b)
    (hp : C.power a = C.power b) : TiedAlike C A a b := fun _ x y _ _ _ => by
  have e : (fun s c => (obsE C a s c, obsJ C A a s c)) = fun s c => (obsE C b s c, obsJ C A b s c) := by
    funext s c; unfold obsE obsJ negS; rw [hw, hs, hp]
  have k : ∀ {a b : C.Law}, (∀ x r, C.holds a x r ↔ C.holds b x r) →
      (fun s c => (obsE C a s c, obsJ C A a s c)) = (fun s c => (obsE C b s c, obsJ C A b s c)) →
      AlikeAt C A a x y → AlikeAt C A b x y := fun hh e ⟨h1, h2, l, hl, m, hm⟩ =>
    ⟨h1, h2, l, hl, m, fun c r => (hm.holds c r).trans (hh _ r), fun s s' p c =>
      (hm.obs s s' p c).trans (congrFun (congrFun e s) _)⟩
  exact ⟨k hh e, k (fun x r => (hh x r).symm) e.symm⟩

theorem TiedAlike.symm {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {a b : C.Law}
    (hh : ∀ x r, C.holds a x r ↔ C.holds b x r) (h : TiedAlike C A a b) : TiedAlike C A b a :=
  fun r x y hx hy hn => (h r x y hx hy (by rw [hh, hh]; exact hn)).symm

def RightsTestAll (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) : Prop :=
  EqualRightsAmong C (AlikeR C A) l

theorem rightsTestAll_of_R {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} (h : RightsTestR C A l)
    (hl : l ∈ C.feasible) : RightsTestAll C A l := fun r b b' hb hb' hal => h r b b' hb hb' (hal.alikeAt hl)

def OrderAll (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law :=
  MinCascade.undom [SufferingTest C A S, FreedomTest C compt, RightsTestAll C A, Floor C t] S

end Values

end AlikeReading

end Lex
