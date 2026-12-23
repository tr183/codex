import Lex.CrossingLottery
import Lex.PermitOD
import Lex.Checks

namespace Lex

open Contract MinCascade Finset Filter

structure GroupLift {W : World} (C : Contract W) (l : C.Law) (P : Set (W.Being × W.Liberty)) (l' : C.Law) : Prop where
  frees : ∀ b x, (b, x) ∈ P → C.free l' b x
  free_else : ∀ b x, (b, x) ∉ P → (C.free l' b x ↔ C.free l b x)
  holds_eq : ∀ c r, C.holds l' c r ↔ C.holds l c r
  checks_eq : ∀ o o', C.checks l' o o' ↔ C.checks l o o'
  needs_eq : ∀ a, C.needs l' a = C.needs l a
  assigned_eq : ∀ t, C.assigned l' t = C.assigned l t
  inForce_eq : ∀ m, C.inForce l' m ↔ C.inForce l m

namespace GroupLift

variable {W : World} {C : Contract W}

theorem singleton_iff {l l' : C.Law} {b : W.Being} {x : W.Liberty} :
    GroupLift C l {(b, x)} l' ↔ ExactLift C l b x l' := by
  constructor
  · intro h
    exact ⟨h.frees b x rfl, fun c y hn => h.free_else c y fun e => hn (by simpa using e), h.holds_eq, h.checks_eq,
      h.needs_eq, h.assigned_eq, h.inForce_eq⟩
  · intro h
    refine ⟨fun c y e => ?_, fun c y hn => h.free_else c y fun e => hn (by simp [e.1, e.2]), h.holds_eq, h.checks_eq,
      h.needs_eq, h.assigned_eq, h.inForce_eq⟩
    obtain ⟨rfl, rfl⟩ : c = b ∧ y = x := by simpa using e
    exact h.frees

theorem step {l l₁ l₂ : C.Law} {P : Set (W.Being × W.Liberty)} {b : W.Being} {x : W.Liberty}
    (h : GroupLift C l P l₁) (h' : ExactLift C l₁ b x l₂) : GroupLift C l (insert (b, x) P) l₂ := by
  refine ⟨fun c y hm => ?_, fun c y hn => ?_, fun c r => (h'.holds_eq c r).trans (h.holds_eq c r),
    fun o o' => (h'.checks_eq o o').trans (h.checks_eq o o'), fun a => (h'.needs_eq a).trans (h.needs_eq a),
    fun t => (h'.assigned_eq t).trans (h.assigned_eq t), fun m => (h'.inForce_eq m).trans (h.inForce_eq m)⟩
  · by_cases e : c = b ∧ y = x
    · obtain ⟨rfl, rfl⟩ := e; exact h'.frees
    · refine (h'.free_else c y e).2 (h.frees c y (hm.resolve_left fun e' => e ?_))
      simpa using e'
  · have hb : ¬ (c = b ∧ y = x) := fun e => hn (Or.inl (by rw [e.1, e.2]))
    exact (h'.free_else c y hb).trans (h.free_else c y fun e => hn (Or.inr e))

theorem not_exactLift_of_two {l l' : C.Law} {b c : W.Being} {x y : W.Liberty} (hne : (b, x) ≠ (c, y))
    (hb : ¬ C.free l b x) (hc : ¬ C.free l c y) (hb' : C.free l' b x) (hc' : C.free l' c y) (d : W.Being)
    (z : W.Liberty) : ¬ ExactLift C l d z l' := by
  intro h
  by_cases e : b = d ∧ x = z
  · by_cases e' : c = d ∧ y = z
    · exact hne (by rw [e.1, e.2, e'.1, e'.2])
    · exact hc ((h.free_else c y e').1 hc')
  · exact hb ((h.free_else b x e).1 hb')

theorem not_exactLift {l l' : C.Law} {P : Set (W.Being × W.Liberty)} (h : GroupLift C l P l') {b c : W.Being}
    {x y : W.Liberty} (hb : (b, x) ∈ P) (hc : (c, y) ∈ P) (hne : (b, x) ≠ (c, y)) (hbl : ¬ C.free l b x)
    (hcl : ¬ C.free l c y) (d : W.Being) (z : W.Liberty) : ¬ ExactLift C l d z l' :=
  not_exactLift_of_two hne hbl hcl (h.frees b x hb) (h.frees c y hc) d z

theorem sole_of_lift_all {l l' : C.Law} (hl : ∀ b x, ¬ C.free l b x → ExactLift C l b x l') {b c : W.Being}
    {x y : W.Liberty} (hb : ¬ C.free l b x) (hc : ¬ C.free l c y) : (b, x) = (c, y) := by
  by_contra hne
  exact not_exactLift_of_two hne hb hc (hl b x hb).frees (hl c y hc).frees b x (hl b x hb)

theorem sole_of_free {l l' : C.Law} {b : W.Being} {x : W.Liberty} (h : ExactLift C l b x l')
    (hf : ∀ c y, C.free l' c y) {c : W.Being} {y : W.Liberty} (hc : ¬ C.free l c y) : c = b ∧ y = x := by
  by_contra e
  exact hc ((h.free_else c y e).1 (hf c y))

noncomputable def change (C : Contract W) (T : ℕ) (l l' : C.Law) : ℝ := C.value T id l' - C.value T id l

variable {compt : C.State → W.Being → Prop} {l lF : C.Law}

theorem fails_of_lift {l' : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hl : ExactLift C l b x l')
    (hf : l' ∈ C.feasible) (hu : ∃ᶠ T in atTop, 0 ≤ change C T l l') : ¬ FreedomTest C compt l := by
  intro h
  obtain ⟨T, h0, h1⟩ := (hu.and_eventually (h b x hx l' hf hl)).exists
  have := Lex.PermitOD.value_le_valueP_judged C compt l l' b T
  unfold change at h0
  linarith

section Several

variable {ι : Type*} {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law}

theorem all_lower (hF : FreedomTest C compt l) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible) :
    ∀ᶠ T in atTop, ∀ i ∈ I, change C T l (L i) < 0 := by
  refine (Filter.eventually_all_finset I).2 fun i hi => ?_
  filter_upwards [hF (b i) (x i) (hx i hi) (L i) (hf i hi) (hl i hi)] with T hT
  have := Lex.PermitOD.value_le_valueP_judged C compt l (L i) (b i) T
  unfold change
  linarith

theorem fails_of_weighted (hI : I.Nonempty) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 < w i)
    (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i)) (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i))
    (hf : ∀ i ∈ I, L i ∈ C.feasible) (hsum : ∃ᶠ T in atTop, 0 ≤ ∑ i ∈ I, w i * change C T l (L i)) :
    ¬ FreedomTest C compt l := by
  intro hF
  obtain ⟨T, h0, h1⟩ := (hsum.and_eventually (all_lower hF hx hl hf)).exists
  have : ∑ i ∈ I, w i * change C T l (L i) < 0 :=
    Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg (hw i hi) (h1 i hi)) hI
  linarith

theorem fails_of_sum (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hsum : ∃ᶠ T in atTop, change C T l lF ≤ ∑ i ∈ I, change C T l (L i) ∧ 0 ≤ change C T l lF) :
    ¬ FreedomTest C compt l :=
  fails_of_weighted (w := fun _ => 1) hI (fun _ _ => one_pos) hx hl hf
    (hsum.mono fun T h => by simpa using h.2.trans h.1)

theorem fails_of_alike (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible) {δ : ℕ → ℝ}
    (hδ : ∀ᶠ T in atTop, ∀ i ∈ I, change C T l (L i) = δ T)
    (hle : ∃ᶠ T in atTop, change C T l lF ≤ I.card * δ T ∧ 0 ≤ change C T l lF) : ¬ FreedomTest C compt l := by
  refine fails_of_sum (lF := lF) hI hx hl hf ((hle.and_eventually hδ).mono fun T h => ⟨?_, h.1.2⟩)
  rw [Finset.sum_congr rfl h.2, Finset.sum_const, nsmul_eq_mul]
  exact h.1.1

end Several

open Classical in

theorem value_act {b b' : W.Being} (hc : C.chance b = C.chance b') (σ : SwapOf C b b') (l : C.Law) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ (σ.act l) = C.value T φ l := by
  filter_upwards [eventually_ge_atTop (W.gen b), eventually_ge_atTop (W.gen b')] with T h h'
  unfold Contract.value
  symm
  refine Finset.sum_equiv σ.τ (fun s => iff_of_true (C.mem_states s) (C.mem_states _)) fun s _ => ?_
  have hm : ∀ c, Equiv.swap b b' c ∈ W.upto T ↔ c ∈ W.upto T := fun c => by
    rw [Equiv.swap_apply_def]
    split_ifs with e e'
    · rw [e]; exact iff_of_true (W.mem_upto.2 h') (W.mem_upto.2 h)
    · rw [e']; exact iff_of_true (W.mem_upto.2 h) (W.mem_upto.2 h')
    · exact Iff.rfl
  have hch : ∀ c, C.chance (Equiv.swap b b' c) = C.chance c := fun c => by
    rw [Equiv.swap_apply_def]
    split_ifs with e e'
    · rw [e, hc]
    · rw [e', hc]
    · rfl
  refine Finset.sum_equiv (Equiv.swap b b') (fun c => (hm c).symm) fun c _ => ?_
  rw [σ.prob_τ, σ.welfare_act, Equiv.swap_apply_def b b' (Equiv.swap b b' c), hch]
  rw [← Equiv.swap_apply_def, Equiv.swap_apply_self]

theorem change_eq_of_swap {b b' : W.Being} (hc : C.chance b = C.chance b') (σ : SwapOf C b b') {L₁ L₂ : C.Law}
    (h : σ.act L₁ = L₂) : ∀ᶠ T in atTop, change C T l L₂ = change C T l L₁ := by
  filter_upwards [value_act hc σ L₁ id] with T hT
  unfold change
  rw [← h, hT]

section Separate

variable {ι : Type*} {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law} {K : ι → Set W.Being}

structure Separate (C : Contract W) (I : Finset ι) (l lF : C.Law) (L : ι → C.Law) (K : ι → Set W.Being) : Prop where
  disj : ∀ i ∈ I, ∀ j ∈ I, ∀ c, c ∈ K i → c ∈ K j → i = j
  outside : ∀ i ∈ I, ∀ s c, c ∉ K i → C.welfare (L i) s c = C.welfare l s c
  joint : ∀ i ∈ I, ∀ s c, c ∈ K i → C.welfare lF s c = C.welfare (L i) s c
  rest : ∀ s c, (∀ i ∈ I, c ∉ K i) → C.welfare lF s c = C.welfare l s c

theorem separate_value (h : Separate C I l lF L K) (T : ℕ) (φ : ℝ → ℝ) :
    ∑ i ∈ I, (C.value T φ (L i) - C.value T φ l) = C.value T φ lF - C.value T φ l := by
  classical
  unfold Contract.value
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∃ i ∈ I, c ∈ K i
  · obtain ⟨i, hi, hci⟩ := hc
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_, h.joint i hi s c hci]
    rw [h.outside j hj s c fun hcj => hji (h.disj j hj i hi c hcj hci), sub_self]
  · push Not at hc
    rw [h.rest s c hc, sub_self]
    exact Finset.sum_eq_zero fun j hj => by rw [h.outside j hj s c (hc j hj), sub_self]

theorem separate_sum (h : Separate C I l lF L K) (T : ℕ) : ∑ i ∈ I, change C T l (L i) = change C T l lF :=
  separate_value h T id

theorem fails_of_separate (h : Separate C I l lF L K) (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hu : ∃ᶠ T in atTop, 0 ≤ change C T l lF) : ¬ FreedomTest C compt l :=
  fails_of_sum hI hx hl hf (hu.mono fun T hT => ⟨(separate_sum h T).ge, hT⟩)

end Separate

section Diminishing

variable {ι : Type*} [DecidableEq ι]

theorem sum_ge_of_diminishing {f : Finset ι → ℝ} {I : Finset ι}
    (h : ∀ A ⊆ I, ∀ i ∈ I, i ∉ A → f (insert i A) - f A ≤ f {i} - f ∅) : f I - f ∅ ≤ ∑ i ∈ I, (f {i} - f ∅) := by
  suffices H : ∀ A ⊆ I, f A - f ∅ ≤ ∑ i ∈ A, (f {i} - f ∅) from H I subset_rfl
  intro A
  induction A using Finset.induction_on with
  | empty => intro _; simp
  | insert i A hi ih =>
    intro hA
    rw [Finset.sum_insert hi]
    have h1 := h A ((Finset.subset_insert i A).trans hA) i (hA (Finset.mem_insert_self i A)) hi
    have h2 := ih ((Finset.subset_insert i A).trans hA)
    linarith

theorem sum_le_of_increasing {f : Finset ι → ℝ} {I : Finset ι}
    (h : ∀ A ⊆ I, ∀ i ∈ I, i ∉ A → f {i} - f ∅ ≤ f (insert i A) - f A) : ∑ i ∈ I, (f {i} - f ∅) ≤ f I - f ∅ := by
  have := sum_ge_of_diminishing (f := fun A => -f A) (I := I) fun A hA i hi hn => by
    have := h A hA i hi hn; linarith
  have e : ∑ i ∈ I, (-f {i} - -f ∅) = -∑ i ∈ I, (f {i} - f ∅) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at this
  linarith

variable {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : Finset ι → C.Law}

theorem fails_of_diminishing (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free (L ∅) (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C (L ∅) (b i) (x i) (L {i})) (hf : ∀ i ∈ I, L {i} ∈ C.feasible)
    (hd : ∀ᶠ T in atTop, ∀ A ⊆ I, ∀ i ∈ I, i ∉ A → change C T (L A) (L (insert i A)) ≤ change C T (L ∅) (L {i}))
    (hu : ∃ᶠ T in atTop, 0 ≤ change C T (L ∅) (L I)) : ¬ FreedomTest C compt (L ∅) :=
  fails_of_sum (L := fun i => L {i}) hI hx hl hf ((hu.and_eventually hd).mono fun T h =>
    ⟨sum_ge_of_diminishing (f := fun A => C.value T id (L A)) h.2, h.1⟩)

end Diminishing

section Chain

variable {L : ℕ → C.Law} {b : ℕ → W.Being} {x : ℕ → W.Liberty} {n : ℕ}

theorem chain_some_fails (hn : 0 < n) (hx : ∀ k < n, ¬ C.free (L k) (b k) (x k))
    (hl : ∀ k < n, ExactLift C (L k) (b k) (x k) (L (k + 1))) (hf : ∀ k < n, L (k + 1) ∈ C.feasible)
    (hu : ∃ᶠ T in atTop, 0 ≤ change C T (L 0) (L n)) : ∃ k < n, ¬ FreedomTest C compt (L k) := by
  by_contra hall
  push Not at hall
  have hE : ∀ᶠ T in atTop, ∀ k ∈ Finset.range n, C.value T id (L (k + 1)) < C.value T id (L k) := by
    refine (Filter.eventually_all_finset _).2 fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    filter_upwards [hall k hk (b k) (x k) (hx k hk) _ (hf k hk) (hl k hk)] with T hT
    exact (Lex.PermitOD.value_le_valueP_judged C compt (L k) (L (k + 1)) (b k) T).trans_lt hT
  obtain ⟨T, h0, h1⟩ := (hu.and_eventually hE).exists
  have hs : ∑ k ∈ Finset.range n, (C.value T id (L (k + 1)) - C.value T id (L k)) < 0 :=
    Finset.sum_neg (fun k hk => by linarith [h1 k hk]) ⟨0, Finset.mem_range.2 hn⟩
  rw [Finset.sum_range_sub (fun k => C.value T id (L k))] at hs
  unfold change at h0
  linarith

theorem chain_first_fails {S : ℕ → C.Law} (hn : 0 < n) (hx : ∀ k < n, ¬ C.free (L 0) (b k) (x k))
    (hS : ∀ k < n, ExactLift C (L 0) (b k) (x k) (S k)) (hf : ∀ k < n, S k ∈ C.feasible)
    (hd : ∀ᶠ T in atTop, ∀ k < n, change C T (L k) (L (k + 1)) ≤ change C T (L 0) (S k))
    (hu : ∃ᶠ T in atTop, 0 ≤ change C T (L 0) (L n)) : ¬ FreedomTest C compt (L 0) := by
  refine fails_of_sum (lF := L n) (I := Finset.range n) (L := S) ⟨0, Finset.mem_range.2 hn⟩
    (fun k hk => hx k (Finset.mem_range.1 hk)) (fun k hk => hS k (Finset.mem_range.1 hk))
    (fun k hk => hf k (Finset.mem_range.1 hk)) ((hu.and_eventually hd).mono fun T h => ⟨?_, h.1⟩)
  have e : change C T (L 0) (L n) = ∑ k ∈ Finset.range n, change C T (L k) (L (k + 1)) :=
    (Finset.sum_range_sub (fun k => C.value T id (L k)) n).symm
  rw [e]
  exact Finset.sum_le_sum fun k hk => h.2 k (Finset.mem_range.1 hk)

end Chain

abbrev EachLift (C : Contract W) (l : C.Law) (P : W.Being → W.Liberty → C.Law → Prop) : Prop :=
  ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ExactLift C l b x l' → P b x l'

open Classical in

noncomputable def aside (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (if compt s b then max (C.welfare l s b - C.welfare l' s b) 0 else 0)

theorem aside_nonneg (l l' : C.Law) (b : W.Being) : 0 ≤ aside C compt l l' b := by
  classical
  refine Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le ?_
  split_ifs
  exacts [le_max_right _ _, le_rfl]

theorem valueP_judged (l' : C.Law) (b : W.Being) {T : ℕ} (hT : W.gen b ≤ T) :
    valueP C T id (judged C compt l l' b) = C.value T id l' + C.chance b * aside C compt l l' b := by
  classical
  unfold valueP Contract.value aside
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.add_sum_erase _ _ (W.mem_upto.2 hT),
    ← Finset.add_sum_erase (W.upto T) (fun c => C.prob s * C.chance c * id (C.welfare l' s c)) (W.mem_upto.2 hT)]
  have h1 : ∑ c ∈ (W.upto T).erase b, C.prob s * C.chance c * id (judged C compt l l' b s c) =
      ∑ c ∈ (W.upto T).erase b, C.prob s * C.chance c * id (C.welfare l' s c) :=
    Finset.sum_congr rfl fun c hc => by
      unfold judged
      split_ifs with e
      · exact absurd e.1 (Finset.ne_of_mem_erase hc)
      · rfl
  have h2 : judged C compt l l' b s b =
      C.welfare l' s b + (if compt s b then max (C.welfare l s b - C.welfare l' s b) 0 else 0) := by
    unfold judged
    by_cases hk : compt s b
    · split_ifs with e
      · rcases le_total (C.welfare l' s b) (C.welfare l s b) with h | h
        · rw [max_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring
        · rw [max_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
      · exact absurd ⟨rfl, hk⟩ e
    · split_ifs with e
      · exact absurd e.2 hk
      · rw [add_zero]
  rw [h1]
  simp only [id]
  rw [h2]
  ring

theorem freedomTest_iff : FreedomTest C compt l ↔ EachLift C l fun b _ l' =>
    ∀ᶠ T in atTop, change C T l l' + C.chance b * aside C compt l l' b < 0 := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => forall_congr' fun l' =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    filter_upwards [h, eventually_ge_atTop (W.gen b)] with T h1 h2
    rw [valueP_judged l' b h2] at h1; unfold change; linarith
  · intro h
    filter_upwards [h, eventually_ge_atTop (W.gen b)] with T h1 h2
    rw [valueP_judged l' b h2]; unfold change at h1; linarith

theorem fails_of_idle_lift {l' : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hl : ExactLift C l b x l')
    (hf : l' ∈ C.feasible) (hw : C.welfare l' = C.welfare l) : ¬ FreedomTest C compt l :=
  fails_of_lift hx hl hf (Filter.Eventually.of_forall fun T => by
    unfold change Contract.value; rw [hw, sub_self]).frequently

open Classical in

theorem judged_eq {l' : C.Law} {b : W.Being} (h : ∀ s, compt s b → C.welfare l s b ≤ C.welfare l' s b) :
    judged C compt l l' b = C.welfare l' := by
  funext s c
  unfold judged
  split_ifs with e
  · rw [e.1]; exact max_eq_left (h s e.2)
  · rfl

theorem freedomTest_iff_of_holder_gains
    (hh : ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ExactLift C l b x l' →
      ∀ s, compt s b → C.welfare l s b ≤ C.welfare l' s b) :
    FreedomTest C compt l ↔ ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ExactLift C l b x l' →
      ∀ᶠ T in atTop, C.value T id l' < C.value T id l := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun l' =>
    forall_congr' fun hf => forall_congr' fun hl => ?_
  rw [judged_eq (hh b x hx l' hf hl)]
  rfl

theorem passes_of_no_lift (h : ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ¬ ExactLift C l b x l') :
    FreedomTest C compt l :=
  fun b x hx l' hf hl => absurd hl (h b x hx l' hf)

theorem passes_of_two_laws (hF : ∀ k ∈ C.feasible, k = l ∨ k = lF) {b c : W.Being} {x y : W.Liberty}
    (hne : (b, x) ≠ (c, y)) (hb : ¬ C.free l b x) (hc : ¬ C.free l c y) (hb' : C.free lF b x)
    (hc' : C.free lF c y) : FreedomTest C compt l := by
  refine passes_of_no_lift fun d z hd l' hl' => ?_
  rcases hF l' hl' with rfl | rfl
  · exact not_exactLift_self C hd
  · exact not_exactLift_of_two hne hb hc hb' hc' d z

section Pass

variable {ι : Type*} {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law}

theorem freedomTest_iff_of_list (hP : ProvisionsComplete C) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hall : ∀ c y, ¬ C.free l c y → ∃ i ∈ I, c = b i ∧ y = x i)
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hh : ∀ i ∈ I, ∀ s, compt s (b i) → C.welfare l s (b i) ≤ C.welfare (L i) s (b i)) :
    FreedomTest C compt l ↔ ∀ i ∈ I, ∀ᶠ T in atTop, change C T l (L i) < 0 := by
  have hw : ∀ i ∈ I, ∀ l' ∈ C.feasible, ExactLift C l (b i) (x i) l' → C.welfare l' = C.welfare (L i) :=
    fun i hi l' hl' he => ExactLift.welfare_eq C hP hl' (hf i hi) he (hl i hi)
  rw [freedomTest_iff_of_holder_gains fun c y hc l' hl' he => ?_]
  · constructor
    · intro h i hi
      filter_upwards [h (b i) (x i) (hx i hi) (L i) (hf i hi) (hl i hi)] with T hT
      unfold change; linarith
    · intro h c y hc l' hl' he
      obtain ⟨i, hi, rfl, rfl⟩ := hall c y hc
      filter_upwards [h i hi] with T hT
      have e : C.value T id l' = C.value T id (L i) := by unfold Contract.value; rw [hw i hi l' hl' he]
      unfold change at hT; linarith
  · obtain ⟨i, hi, rfl, rfl⟩ := hall c y hc
    rw [hw i hi l' hl' he]; exact hh i hi

theorem passes_of_increasing (hP : ProvisionsComplete C) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hall : ∀ c y, ¬ C.free l c y → ∃ i ∈ I, c = b i ∧ y = x i)
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hh : ∀ i ∈ I, ∀ s, compt s (b i) → C.welfare l s (b i) ≤ C.welfare (L i) s (b i)) {δ : ℕ → ℝ}
    (hδ : ∀ᶠ T in atTop, ∀ i ∈ I, change C T l (L i) = δ T)
    (hu : ∀ᶠ T in atTop, ∑ i ∈ I, change C T l (L i) ≤ change C T l lF ∧ change C T l lF < 0) :
    FreedomTest C compt l := by
  refine (freedomTest_iff_of_list hP hx hall hl hf hh).2 fun i hi => ?_
  filter_upwards [hδ, hu] with T h1 h2
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul] at h2
  rw [h1 i hi]
  by_contra hn
  have : 0 ≤ (I.card : ℝ) * δ T := mul_nonneg (Nat.cast_nonneg _) (not_lt.1 hn)
  linarith [h2.1, h2.2]

theorem separate_alike_iff {K : ι → Set W.Being} (hs : Separate C I l lF L K) (hP : ProvisionsComplete C)
    (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hall : ∀ c y, ¬ C.free l c y → ∃ i ∈ I, c = b i ∧ y = x i)
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hh : ∀ i ∈ I, ∀ s, compt s (b i) → C.welfare l s (b i) ≤ C.welfare (L i) s (b i)) {δ : ℕ → ℝ}
    (hδ : ∀ᶠ T in atTop, ∀ i ∈ I, change C T l (L i) = δ T) :
    FreedomTest C compt l ↔ ∀ᶠ T in atTop, C.value T id lF < C.value T id l := by
  constructor
  · intro h
    filter_upwards [all_lower h hx hl hf] with T hT
    have := Finset.sum_neg hT hI
    rw [separate_sum hs T] at this
    unfold change at this; linarith
  · intro h
    refine passes_of_increasing hP hx hall hl hf hh hδ (h.mono fun T hT => ⟨(separate_sum hs T).le, ?_⟩)
    unfold change; linarith

end Pass

section Order

variable {t : ℝ} {lB : C.Law}

theorem od_two_laws (hs : negS C lB = negS C lF) (hfree : ∀ b x, C.free lF b x)
    (hR : RightsTest C lB ↔ RightsTest C lF) :
    (¬ FreedomTest C compt lB →
      ((Floor C t lF ∨ ¬ Floor C t lB) → OrderOfDecision C id {lB, lF} compt t = {lF}) ∧
        (Floor C t lB → ¬ Floor C t lF → OrderOfDecision C id {lB, lF} compt t = {lB, lF})) ∧
    (FreedomTest C compt lB →
      ((Floor C t lB ↔ Floor C t lF) → OrderOfDecision C id {lB, lF} compt t = {lB, lF}) ∧
        (Floor C t lB → ¬ Floor C t lF → OrderOfDecision C id {lB, lF} compt t = {lB}) ∧
        (Floor C t lF → ¬ Floor C t lB → OrderOfDecision C id {lB, lF} compt t = {lF})) :=
  CrossingLottery.idle_curb (PairModels.suff_eq id hs).1 (PairModels.suff_eq id hs).2 hfree hR

theorem od_freer_alone {ι : Type*} {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law}
    (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free lB (b i) (x i)) (hl : ∀ i ∈ I, ExactLift C lB (b i) (x i) (L i))
    (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hsum : ∃ᶠ T in atTop, change C T lB lF ≤ ∑ i ∈ I, change C T lB (L i) ∧ 0 ≤ change C T lB lF)
    (hs : negS C lB = negS C lF) (hfree : ∀ b x, C.free lF b x) (hR : RightsTest C lB ↔ RightsTest C lF)
    (hfl : Floor C t lF ∨ ¬ Floor C t lB) : OrderOfDecision C id {lB, lF} compt t = {lF} :=
  ((od_two_laws hs hfree hR).1 (fails_of_sum hI hx hl hf hsum)).1 hfl

theorem od_menu {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} (hF : lF ∈ S)
    (hfree : ∀ b x, C.free lF b x) (hs : SufferingTest C A S lF) (hr : RightsTestR C A lF) (hfl : Floor C t lF) :
    OrderOfDecision C A S compt t =
      {a | a ∈ S ∧ SufferingTest C A S a ∧ FreedomTest C compt a ∧ RightsTestR C A a ∧ Floor C t a} := by
  rw [MenuModels.od_of_top hF fun P hP => ?_]
  · ext a
    simp only [Set.mem_ofPred_eq, odTests, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    exacts [hs, freedomTest_of_free C hfree, hr, hfl]

theorem freer_mem_od {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} (hF : lF ∈ S)
    (hfree : ∀ b x, C.free lF b x) (hs : SufferingTest C A S lF) (hr : RightsTestR C A lF) (hfl : Floor C t lF) :
    lF ∈ OrderOfDecision C A S compt t := by
  rw [od_menu hF hfree hs hr hfl]
  exact ⟨hF, hs, freedomTest_of_free C hfree, hr, hfl⟩

end Order

structure Family (C : Contract W) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → W.Being) (x : ι → W.Liberty)
    (L : Finset ι → C.Law) : Prop where
  feas : ∀ A, L A ∈ C.feasible
  bound : ∀ A c y, ¬ C.free (L A) c y ↔ ∃ i, i ∉ A ∧ c = b i ∧ y = x i
  lift : ∀ A i, i ∉ A → ExactLift C (L A) (b i) (x i) (L (insert i A))

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → W.Being} {x : ι → W.Liberty} {L : Finset ι → C.Law}

theorem free_all (h : Family C b x L) (c : W.Being) (y : W.Liberty) : C.free (L Finset.univ) c y := by
  by_contra hn
  obtain ⟨i, hi, -⟩ := (h.bound _ c y).1 hn
  exact hi (Finset.mem_univ i)

theorem freedomTest_iff (h : Family C b x L) (hP : ProvisionsComplete C) (A : Finset ι)
    (hh : ∀ i, i ∉ A → ∀ s, compt s (b i) → C.welfare (L A) s (b i) ≤ C.welfare (L (insert i A)) s (b i)) :
    FreedomTest C compt (L A) ↔ ∀ i, i ∉ A → ∀ᶠ T in atTop, C.value T id (L (insert i A)) < C.value T id (L A) := by
  rw [freedomTest_iff_of_list (I := Finset.univ \ A) (L := fun i => L (insert i A)) hP
    (fun i hi => (h.bound A _ _).2 ⟨i, (Finset.mem_sdiff.1 hi).2, rfl, rfl⟩)
    (fun c y hc => by
      obtain ⟨i, hi, e1, e2⟩ := (h.bound A c y).1 hc
      exact ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩, e1, e2⟩)
    (fun i hi => h.lift A i (Finset.mem_sdiff.1 hi).2) (fun i _ => h.feas _)
    (fun i hi => hh i (Finset.mem_sdiff.1 hi).2)]
  constructor
  · intro H i hi
    filter_upwards [H i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)] with T hT
    unfold change at hT; linarith
  · intro H i hi
    filter_upwards [H i (Finset.mem_sdiff.1 hi).2] with T hT
    unfold change; linarith

end Family

namespace Example

open Lex.Checks.TwoOffices (world kindT)

abbrev Law2 := Bool × Bool

def badE (s : Fin 3) (b : Fin 5) : Prop :=
  (b = 0 ∧ s = 0) ∨ (b = 1 ∧ s ≠ 0) ∨ (b = 2 ∧ s = 1) ∨ (b = 3 ∧ s = 2) ∨ (b = 4 ∧ s = 0)

instance (s : Fin 3) (b : Fin 5) : Decidable (badE s b) := by unfold badE; infer_instance

noncomputable def w (l : Law2) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | (false, false) => 0
  | (true, false) => if b = 0 then 1 else if b = 1 then -2 else 0
  | (false, true) => if b = 1 then 1 else if b = 0 then -2 else 0
  | (true, true) =>
    if b = 0 then (if s = 0 then 2 else -1) else if b = 1 then (if s = 0 then -1 else 2) else 0

theorem w_ge (l : Law2) (s : Fin 3) (b : Fin 5) : -2 ≤ w l s b := by
  obtain ⟨x, y⟩ := l
  cases x <;> cases y <;> simp only [w] <;> (try split_ifs) <;> norm_num

theorem w_le (l : Law2) (s : Fin 3) (b : Fin 5) : w l s b ≤ 2 := by
  obtain ⟨x, y⟩ := l
  cases x <;> cases y <;> simp only [w] <;> (try split_ifs) <;> norm_num

def freeE (l : Law2) (b : Fin 5) : Prop := (b = 0 → l.1 = true) ∧ (b = 1 → l.2 = true)

noncomputable abbrev cE : Contract world :=
  Assemble.assemble Law2 Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.offset w 2 20 (fun l s b => by linarith [w_ge l s b]) (by norm_num) fun l s _ _ g _ => by
      calc ∑ b ∈ g, (w l s b + 2) ≤ ∑ b : Fin 5, (w l s b + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun b _ _ => by linarith [w_ge l s b]
        _ ≤ ∑ _b : Fin 5, (4 : ℝ) := Finset.sum_le_sum fun b _ => by linarith [w_le l s b]
        _ = 20 := by norm_num)
    (N := { free := fun l b _ => freeE l b })

abbrev ban : Law2 := (false, false)

abbrev allFree : Law2 := (true, true)

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : Law2) : cE.value T φ l = ∑ s : Fin 3, ∑ b : Fin 5, φ (w l s b) := by
  have hu : world.upto T = (Finset.univ : Finset (Fin 5)) := by
    ext b
    simp only [Finset.mem_univ, iff_true]
    exact (World.mem_upto (W := world)).2 (Nat.zero_le T)
  rw [Contract.value, hu]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem totals (T : ℕ) : cE.value T id ban = 0 ∧ cE.value T id (true, false) = -3 ∧
    cE.value T id (false, true) = -3 ∧ cE.value T id allFree = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [value_eq] <;> simp [Fin.sum_univ_three, Fin.sum_univ_five, w] <;> norm_num

theorem free_total_larger (T : ℕ) : cE.value T id ban < cE.value T id allFree := by
  rw [(totals T).1, (totals T).2.2.2]; norm_num

theorem lift_zero (y : Bool) : ExactLift cE (false, y) (0 : Fin 5) () (true, y) := by
  refine ⟨⟨fun _ => rfl, fun h => absurd h (by decide)⟩, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc : c ≠ 0 := fun e => hn ⟨e, rfl⟩
  exact and_congr (iff_of_true (fun e => absurd e hc) fun e => absurd e hc) Iff.rfl

theorem lift_one (y : Bool) : ExactLift cE (y, false) (1 : Fin 5) () (y, true) := by
  refine ⟨⟨fun h => absurd h (by decide), fun _ => rfl⟩, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc : c ≠ 1 := fun e => hn ⟨e, rfl⟩
  exact and_congr Iff.rfl (iff_of_true (fun e => absurd e hc) fun e => absurd e hc)

theorem provisions : ProvisionsComplete cE := by
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
  have h0 := h.free_eq (0 : Fin 5) ()
  have h1 := h.free_eq (1 : Fin 5) ()
  have e0 : a = a' := by
    have : (a = true) ↔ (a' = true) := by simpa [freeE] using h0
    cases a <;> cases a' <;> simp_all
  have e1 : b = b' := by
    have : (b = true) ↔ (b' = true) := by simpa [freeE] using h1
    cases b <;> cases b' <;> simp_all
  rw [e0, e1]

theorem not_free {l : Law2} {c : Fin 5} {z : Unit} (h : ¬ cE.free l c z) :
    (c = 0 ∧ l.1 = false) ∨ (c = 1 ∧ l.2 = false) := by
  have h : ¬ freeE l c := h
  unfold freeE at h
  by_cases h0 : c = 0
  · subst h0; left; refine ⟨rfl, ?_⟩; by_contra e; exact h ⟨fun _ => by simpa using e, fun e' => absurd e' (by decide)⟩
  · by_cases h1 : c = 1
    · subst h1; right; refine ⟨rfl, ?_⟩; by_contra e
      exact h ⟨fun e' => absurd e' (by decide), fun _ => by simpa using e⟩
    · exact absurd ⟨fun e => absurd e h0, fun e => absurd e h1⟩ h

theorem ban_passes (compt : cE.State → world.Being → Prop) : FreedomTest cE compt ban := by
  refine (freedomTest_iff_of_list (I := (Finset.univ : Finset (Fin 2)))
    (b := fun i => if i = 0 then (0 : Fin 5) else 1) (x := fun _ => ())
    (L := fun i => if i = 0 then ((true, false) : Law2) else (false, true)) provisions ?_ ?_ ?_
    (fun _ _ => Set.mem_univ _) ?_).2 ?_
  · intro i _; fin_cases i
    · exact fun h => absurd (h.1 rfl) (by simp)
    · exact fun h => absurd (h.2 rfl) (by simp)
  · intro c z hc
    rcases not_free hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, Finset.mem_univ _, rfl, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl, rfl⟩
  · intro i _; fin_cases i
    · exact lift_zero false
    · exact lift_one false
  · intro i _ s _; fin_cases i
    · show w ban s 0 ≤ w (true, false) s 0; simp [w]
    · show w ban s 1 ≤ w (false, true) s 1; simp [w]
  · intro i _
    refine Filter.Eventually.of_forall fun T => ?_
    obtain ⟨t0, t1, t2, -⟩ := totals T
    unfold change
    fin_cases i
    · show cE.value T id (true, false) - cE.value T id ban < 0
      rw [t0, t1]; norm_num
    · show cE.value T id (false, true) - cE.value T id ban < 0
      rw [t0, t2]; norm_num

theorem one_fails (compt : cE.State → world.Being → Prop) :
    ¬ FreedomTest cE compt (true, false) ∧ ¬ FreedomTest cE compt (false, true) := by
  constructor
  · refine fails_of_lift (fun h => absurd (h.2 rfl) (by simp)) (lift_one true) (Set.mem_univ _)
      (Filter.Eventually.of_forall fun T => ?_).frequently
    unfold change; rw [(totals T).2.1, (totals T).2.2.2]; norm_num
  · refine fails_of_lift (fun h => absurd (h.1 rfl) (by simp)) (lift_zero true) (Set.mem_univ _)
      (Filter.Eventually.of_forall fun T => ?_).frequently
    unfold change; rw [(totals T).2.2.1, (totals T).2.2.2]; norm_num

theorem free_all (c : world.Being) (z : world.Liberty) : cE.free allFree c z := ⟨fun _ => rfl, fun _ => rfl⟩

theorem ban_superior_one : cE.Superior ban (true, false) ∧ cE.Superior ban (false, true) := by
  have key : ∀ φ : ℝ → ℝ, Chooser φ → φ 1 + φ (-2) ≤ 2 * φ 0 := by
    intro φ hφ
    have hc := hφ.2.2
    have h := hc (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have := hφ.1 (show (1 / 2 * 1 + 1 / 2 * (-2) : ℝ) ≤ 0 by norm_num)
    linarith
  have v : ∀ (T : ℕ) (φ : ℝ → ℝ), cE.value T φ ban = 15 * φ 0 ∧
      cE.value T φ (true, false) = 3 * (φ 1 + φ (-2)) + 9 * φ 0 ∧
      cE.value T φ (false, true) = 3 * (φ 1 + φ (-2)) + 9 * φ 0 := by
    intro T φ
    refine ⟨?_, ?_, ?_⟩ <;> rw [value_eq] <;> simp [Fin.sum_univ_five, w] <;> ring
  refine ⟨⟨Prefers.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩,
    ⟨Prefers.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩⟩
  · rw [(v T φ).1, (v T φ).2.1]; linarith [key φ hφ]
  · rw [(totals T).1, (totals T).2.1]; norm_num
  · rw [(v T φ).1, (v T φ).2.2]; linarith [key φ hφ]
  · rw [(totals T).1, (totals T).2.2.1]; norm_num

theorem justified_iff (l : Law2) : cE.Justified l ↔ l = ban ∨ l = allFree := by
  have hmin : ∀ T, cE.value T (fun x => min x 0) allFree < cE.value T (fun x => min x 0) ban := by
    intro T; rw [value_eq, value_eq]; simp [Fin.sum_univ_three, Fin.sum_univ_five, w]; norm_num
  constructor
  · intro h
    obtain ⟨x, y⟩ := l
    cases x <;> cases y
    · exact Or.inl rfl
    · exact absurd ban_superior_one.2 (h.2 _ (Set.mem_univ _))
    · exact absurd ban_superior_one.1 (h.2 _ (Set.mem_univ _))
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨x, y⟩ -
      cases x <;> cases y
      · exact superior_irrefl _
      · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
          rw [(totals T).1, (totals T).2.2.1]; norm_num)
      · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
          rw [(totals T).1, (totals T).2.1]; norm_num)
      · exact not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin)
    · refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨x, y⟩ -
      cases x <;> cases y
      · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall free_total_larger)
      · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
          rw [(totals T).2.2.1, (totals T).2.2.2]; norm_num)
      · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
          rw [(totals T).2.1, (totals T).2.2.2]; norm_num)
      · exact superior_irrefl _

theorem floor_ban (t : ℝ) : Floor cE t ban ↔ t ≤ 0 :=
  CascadePlain.floor_iff_of_min (C := cE) (l := ban) (fun _ _ => le_rfl) (0 : Fin 3) (0 : Fin 5) rfl t

theorem floor_free (t : ℝ) : Floor cE t allFree ↔ t ≤ -1 :=
  CascadePlain.floor_iff_of_min (C := cE) (l := allFree)
    (fun s b => by show (-1 : ℝ) ≤ w allFree s b; simp only [w]; split_ifs <;> norm_num) (0 : Fin 3) (1 : Fin 5)
    (by show w allFree 0 1 = -1; simp [w]) t

theorem rights (l : Law2) : RightsTest cE l := rightsTest_of_same_holds cE fun _ _ _ _ _ => Iff.rfl

theorem od_kept (compt : cE.State → world.Being → Prop) (t : ℝ) :
    ((t ≤ -1 ∨ 0 < t) → OrderOfDecision cE id {ban, allFree} compt t = {ban, allFree}) ∧
      (-1 < t → t ≤ 0 → OrderOfDecision cE id {ban, allFree} compt t = {ban}) := by
  have h := (od_two_laws (C := cE) (compt := compt) (t := t) (lB := ban) (lF := allFree) rfl free_all
    (iff_of_true (rights _) (rights _))).2 (ban_passes compt)
  refine ⟨fun ht => h.1 ?_, fun h1 h2 => h.2.1 ((floor_ban t).2 h2) fun hf => ?_⟩
  · rw [floor_ban, floor_free]
    rcases ht with ht | ht
    · exact iff_of_true (by linarith) ht
    · exact iff_of_false (not_le.2 ht) (by linarith)
  · have := (floor_free t).1 hf; linarith

theorem od_menu_kept (compt : cE.State → world.Being → Prop) {t : ℝ} (ht : t ≤ -1) :
    OrderOfDecision cE id Set.univ compt t = {ban, allFree} := by
  have hs : ∀ l, SufferingTest cE id Set.univ l := fun l =>
    OrderOnSplits.sufferingTest_of_negS_eq cE id fun _ _ => rfl
  rw [od_menu (lF := allFree) (Set.mem_univ _) free_all (hs _) (rights _) ((floor_free t).2 ht)]
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hf, -, -⟩
    cases x <;> cases y
    · exact Or.inl rfl
    · exact absurd hf (one_fails compt).2
    · exact absurd hf (one_fails compt).1
    · exact Or.inr rfl
  · rintro (h | h)
    · rw [h]; exact ⟨hs _, ban_passes compt, rights _, (floor_ban t).2 (by linarith)⟩
    · rw [h]; exact ⟨hs _, freedomTest_of_free cE free_all, rights _, (floor_free t).2 ht⟩

end Example

end GroupLift

end Lex
