import Mathlib

namespace Lex.Sources

open Finset

section General

variable {Ω O V β : Type*}

def Fits (h : O → Ω → V) (T : Set O) (t : O → V) (e : Ω × Set O) : Prop :=
  ∀ o ∈ T, o ∉ e.2 → t o = h o e.1

def Works (h : O → Ω → V) (d : Ω → β) (Adm : Set (Ω × Set O)) (T : Set O) : Prop :=
  ∀ e ∈ Adm, ∀ e' ∈ Adm, d e.1 ≠ d e'.1 → ∀ t, Fits h T t e → ¬ Fits h T t e'

def differ (h : O → Ω → V) (ω ω' : Ω) : Set O := {o | h o ω ≠ h o ω'}

def Separates (h : O → Ω → V) (d : Ω → β) (Adm : Set (Ω × Set O)) (T : Set O) : Prop :=
  ∀ e ∈ Adm, ∀ e' ∈ Adm, d e.1 ≠ d e'.1 → (T ∩ (differ h e.1 e'.1 \ (e.2 ∪ e'.2))).Nonempty

variable {h : O → Ω → V} {d : Ω → β} {Adm : Set (Ω × Set O)} {T : Set O}

theorem copy_fits (e e' : Ω × Set O)
    (hno : ∀ o ∈ T, o ∉ e.2 → o ∉ e'.2 → h o e.1 = h o e'.1) :
    ∃ t, Fits h T t e ∧ Fits h T t e' := by
  classical
  refine ⟨fun o => if o ∈ e.2 then h o e'.1 else h o e.1, ?_, ?_⟩
  · intro o _ ho
    simp [ho]
  · intro o hoT ho'
    by_cases ho : o ∈ e.2
    · simp [ho]
    · simp only [ho, ↓reduceIte]
      exact hno o hoT ho ho'

theorem works_iff_separates : Works h d Adm T ↔ Separates h d Adm T := by
  constructor
  · intro hw e he e' he' hd
    by_contra hne
    have hno : ∀ o ∈ T, o ∉ e.2 → o ∉ e'.2 → h o e.1 = h o e'.1 := by
      intro o hoT ho ho'
      by_contra hneq
      exact hne ⟨o, hoT, hneq, fun hu => hu.elim ho ho'⟩
    obtain ⟨t, ht, ht'⟩ := copy_fits e e' hno
    exact hw e he e' he' hd t ht ht'
  · intro hs e he e' he' hd t ht ht'
    obtain ⟨o, hoT, hdiff, hout⟩ := hs e he e' he' hd
    have ho : o ∉ e.2 := fun h1 => hout (Or.inl h1)
    have ho' : o ∉ e'.2 := fun h1 => hout (Or.inr h1)
    exact hdiff ((ht o hoT ho).symm.trans (ht' o hoT ho'))

theorem exists_rule_iff_separates [Nonempty β] :
    (∃ g : (O → V) → β, ∀ e ∈ Adm, ∀ t, Fits h T t e → g t = d e.1) ↔ Separates h d Adm T := by
  classical
  rw [← works_iff_separates]
  constructor
  · rintro ⟨g, hg⟩ e he e' he' hd t ht ht'
    exact hd ((hg e he t ht).symm.trans (hg e' he' t ht'))
  · intro hw
    refine ⟨fun t => if hx : ∃ e ∈ Adm, Fits h T t e then d (Classical.choose hx).1
      else Classical.arbitrary β, ?_⟩
    intro e he t ht
    have hx : ∃ e ∈ Adm, Fits h T t e := ⟨e, he, ht⟩
    simp only [hx, ↓reduceDIte]
    obtain ⟨he0, ht0⟩ := Classical.choose_spec hx
    by_contra hne
    exact hw _ he0 e he hne t ht0 ht

theorem not_separates_of_cover {e e' : Ω × Set O} (he : e ∈ Adm) (he' : e' ∈ Adm) (hd : d e.1 ≠ d e'.1)
    (hcov : ∀ o ∈ T, o ∈ e.2 ∨ o ∈ e'.2) : ¬ Separates h d Adm T := by
  intro hs
  obtain ⟨o, hoT, -, hout⟩ := hs e he e' he' hd
  exact hout (hcov o hoT)

theorem Separates.mono {T' : Set O} (hs : Separates h d Adm T) (hT : T ⊆ T') : Separates h d Adm T' := by
  intro e he e' he' hd
  obtain ⟨o, hoT, ho⟩ := hs e he e' he' hd
  exact ⟨o, hT hoT, ho⟩

theorem Separates.anti {Adm' : Set (Ω × Set O)} (hs : Separates h d Adm T) (hA : Adm' ⊆ Adm) :
    Separates h d Adm' T :=
  fun e he e' he' hd => hs e (hA he) e' (hA he') hd

theorem separates_honest_iff {W : Set Ω} :
    Separates h d ((fun ω => (ω, (∅ : Set O))) '' W) T ↔
      ∀ ω ∈ W, ∀ ω' ∈ W, d ω ≠ d ω' → (T ∩ differ h ω ω').Nonempty := by
  constructor
  · intro hs ω hω ω' hω' hd
    obtain ⟨o, hoT, ho, _⟩ := hs (ω, ∅) ⟨ω, hω, rfl⟩ (ω', ∅) ⟨ω', hω', rfl⟩ hd
    exact ⟨o, hoT, ho⟩
  · rintro hs _ ⟨ω, hω, rfl⟩ _ ⟨ω', hω', rfl⟩ hd
    obtain ⟨o, hoT, ho⟩ := hs ω hω ω' hω' hd
    exact ⟨o, hoT, ho, by simp⟩

inductive Tree (O V β : Type*) where
  | leaf : β → Tree O V β
  | ask : O → (V → Tree O V β) → Tree O V β

def Tree.run : Tree O V β → (O → V) → β
  | .leaf b, _ => b
  | .ask o k, t => (k (t o)).run t

inductive Tree.Within (L : Set O) : Tree O V β → Prop
  | leaf (b : β) : Tree.Within L (.leaf b)
  | ask (o : O) (k : V → Tree O V β) : o ∈ L → (∀ v, Tree.Within L (k v)) → Tree.Within L (.ask o k)

inductive Tree.DepthLE : Tree O V β → ℕ → Prop
  | leaf (b : β) (n : ℕ) : Tree.DepthLE (.leaf b) n
  | ask (o : O) (k : V → Tree O V β) (n : ℕ) : (∀ v, Tree.DepthLE (k v) n) → Tree.DepthLE (.ask o k) (n + 1)

def Decides (h : O → Ω → V) (d : Ω → β) (Adm : Set (Ω × Set O)) (L : Set O) (τ : Tree O V β) : Prop :=
  ∀ e ∈ Adm, ∀ t, Fits h L t e → τ.run t = d e.1

def askAll [DecidableEq O] (g : (O → V) → β) : List O → (O → V) → Tree O V β
  | [], acc => .leaf (g acc)
  | o :: l, acc => .ask o (fun v => askAll g l (Function.update acc o v))

theorem run_askAll [DecidableEq O] (g : (O → V) → β) (l : List O) (acc t : O → V) :
    (askAll g l acc).run t = g (fun x => if x ∈ l then t x else acc x) := by
  induction l generalizing acc with
  | nil => simp [askAll, Tree.run]
  | cons o l ih =>
    simp only [askAll, Tree.run, ih]
    congr 1
    funext x
    by_cases hx : x ∈ l
    · simp [hx]
    · by_cases hxo : x = o
      · subst hxo; simp [hx]
      · simp [hx, hxo]

theorem within_askAll [DecidableEq O] (g : (O → V) → β) {L : Set O} :
    ∀ (l : List O) (acc : O → V), (∀ o ∈ l, o ∈ L) → (askAll g l acc).Within L
  | [], _, _ => .leaf _
  | o :: l, acc, hl => .ask _ _ (hl o (by simp)) fun v =>
      within_askAll g l (Function.update acc o v) fun x hx => hl x (by simp [hx])

theorem depth_askAll [DecidableEq O] (g : (O → V) → β) :
    ∀ (l : List O) (acc : O → V), (askAll g l acc).DepthLE l.length
  | [], _ => .leaf _ _
  | o :: l, acc => .ask _ _ _ fun v => depth_askAll g l (Function.update acc o v)

theorem exists_tree_iff_separates [DecidableEq O] [Nonempty β] [Nonempty V] (L : Finset O) :
    (∃ τ : Tree O V β, τ.Within ↑L ∧ Decides h d Adm ↑L τ) ↔ Separates h d Adm ↑L := by
  constructor
  · rintro ⟨τ, -, hτ⟩
    rw [← works_iff_separates]
    intro e he e' he' hd t ht ht'
    exact hd ((hτ e he t ht).symm.trans (hτ e' he' t ht'))
  · intro hs
    obtain ⟨g, hg⟩ := (exists_rule_iff_separates (T := (↑L : Set O))).2 hs
    let acc : O → V := fun _ => Classical.arbitrary V
    refine ⟨askAll g L.toList acc, within_askAll g _ _ (by simp), ?_⟩
    intro e he t ht
    rw [run_askAll]
    apply hg e he
    intro o hoL ho
    have : o ∈ L.toList := by simpa using hoL
    simp only [this, ↓reduceIte]
    exact ht o hoL ho

theorem exists_tree_depth [DecidableEq O] [Nonempty β] [Nonempty V] (L : Finset O)
    (hs : Separates h d Adm ↑L) :
    ∃ τ : Tree O V β, τ.Within ↑L ∧ τ.DepthLE L.card ∧ Decides h d Adm ↑L τ := by
  obtain ⟨g, hg⟩ := (exists_rule_iff_separates (T := (↑L : Set O))).2 hs
  let acc : O → V := fun _ => Classical.arbitrary V
  refine ⟨askAll g L.toList acc, within_askAll g _ _ (by simp), by
    simpa using depth_askAll g L.toList acc, ?_⟩
  intro e he t ht
  rw [run_askAll]
  apply hg e he
  intro o hoL ho
  have : o ∈ L.toList := by simpa using hoL
  simp only [this, ↓reduceIte]
  exact ht o hoL ho

end General

section Lists

variable {Ω O β : Type*} [DecidableEq β]

def toAdm (E : List (Ω × (O → Bool))) : Set (Ω × Set O) := {x | ∃ e ∈ E, x = (e.1, {o | e.2 o = true})}

def SepL {V : Type*} [DecidableEq V] (h : O → Ω → V) (d : Ω → β) (E : List (Ω × (O → Bool)))
    (T : Finset O) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, d e.1 ≠ d e'.1 → ∃ o ∈ T, e.2 o = false ∧ e'.2 o = false ∧ h o e.1 ≠ h o e'.1

instance {V : Type*} [DecidableEq V] (h : O → Ω → V) (d : Ω → β) (E : List (Ω × (O → Bool))) (T : Finset O) :
    Decidable (SepL h d E T) := by unfold SepL; infer_instance

omit [DecidableEq β] in
theorem separates_toAdm_iff {V : Type*} [DecidableEq V] (h : O → Ω → V) (d : Ω → β)
    (E : List (Ω × (O → Bool))) (T : Finset O) : Separates h d (toAdm E) ↑T ↔ SepL h d E T := by
  constructor
  · intro hs e he e' he' hd
    obtain ⟨o, hoT, hdiff, hout⟩ := hs _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ hd
    refine ⟨o, hoT, ?_, ?_, hdiff⟩
    · by_contra hc; exact hout (Or.inl (by simpa using hc))
    · by_contra hc; exact hout (Or.inr (by simpa using hc))
  · rintro hs _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ hd
    obtain ⟨o, hoT, h1, h2, hdiff⟩ := hs e he e' he' hd
    exact ⟨o, hoT, hdiff, by simp [h1, h2]⟩

end Lists

section Minimax

variable {Ω O β : Type*} [DecidableEq O] [DecidableEq β]
variable (h : O → Ω → Bool) (d : Ω → β) (E : List (Ω × (O → Bool))) (obs : List O)

def Consistent (s : List (O × Bool)) (e : Ω × (O → Bool)) : Bool :=
  s.all fun p => e.2 p.1 || decide (h p.1 e.1 = p.2)

def Determined (s : List (O × Bool)) : Bool :=
  (E.filter (Consistent h s)).all fun e => (E.filter (Consistent h s)).all fun e' => decide (d e.1 = d e'.1)

def Asked (s : List (O × Bool)) (o : O) : Bool := s.any fun p => decide (p.1 = o)

def settles : ℕ → List (O × Bool) → Bool
  | 0, s => Determined h d E s
  | k + 1, s => Determined h d E s || obs.any fun o => !Asked s o && [false, true].all fun v =>
      !(E.any (Consistent h ((o, v) :: s))) || settles k ((o, v) :: s)

def DecFrom (τ : Tree O Bool β) (s : List (O × Bool)) : Prop :=
  ∀ e ∈ E, ∀ t : O → Bool, (∀ o, e.2 o = false → t o = h o e.1) → (∀ p ∈ s, t p.1 = p.2) → τ.run t = d e.1

def Functional (s : List (O × Bool)) : Prop := ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p.2 = q.2

variable {h d E obs}

omit [DecidableEq O] in
theorem consistent_of_fits {s : List (O × Bool)} {e : Ω × (O → Bool)} {t : O → Bool}
    (ht : ∀ o, e.2 o = false → t o = h o e.1) (hs : ∀ p ∈ s, t p.1 = p.2) : Consistent h s e = true := by
  unfold Consistent
  rw [List.all_eq_true]
  intro p hp
  cases he : e.2 p.1
  · simp only [Bool.false_or, decide_eq_true_eq]
    rw [← ht p.1 he, hs p hp]
  · simp

theorem exists_fit {s : List (O × Bool)} (hf : Functional s) {e : Ω × (O → Bool)}
    (hc : Consistent h s e = true) :
    ∃ t : O → Bool, (∀ o, e.2 o = false → t o = h o e.1) ∧ (∀ p ∈ s, t p.1 = p.2) := by
  classical
  unfold Consistent at hc
  rw [List.all_eq_true] at hc
  refine ⟨fun o => if hx : ∃ p ∈ s, p.1 = o then (Classical.choose hx).2 else h o e.1, ?_, ?_⟩
  · intro o ho
    by_cases hx : ∃ p ∈ s, p.1 = o
    · simp only [hx, ↓reduceDIte]
      obtain ⟨hp, hpo⟩ := Classical.choose_spec hx
      have := hc _ hp
      rw [hpo, ho] at this
      have h2 : h o e.1 = (Classical.choose hx).2 := by simpa using this
      exact h2.symm
    · simp [hx]
  · intro p hp
    have hx : ∃ q ∈ s, q.1 = p.1 := ⟨p, hp, rfl⟩
    simp only [hx, ↓reduceDIte]
    obtain ⟨hq, hqp⟩ := Classical.choose_spec hx
    exact hf _ hq _ hp hqp

theorem settles_succ_of {k : ℕ} {s : List (O × Bool)} (hk : settles h d E obs k s = true) :
    settles h d E obs (k + 1) s = true := by
  induction k generalizing s with
  | zero =>
    have hd : Determined h d E s = true := by simpa [settles] using hk
    simp [settles, hd]
  | succ k ih =>
    simp only [settles, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at hk ⊢
    rcases hk with hk | ⟨o, ho, hna, hv⟩
    · exact Or.inl hk
    · refine Or.inr ⟨o, ho, hna, fun v hv' => ?_⟩
      rcases hv v hv' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by
          simpa only [settles, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            List.all_eq_true] using ih h1)

theorem settles_of_tree (hobs : ∀ o, o ∈ obs) :
    ∀ (τ : Tree O Bool β) (k : ℕ) (s : List (O × Bool)), τ.DepthLE k → Functional s → DecFrom h d E τ s →
      settles h d E obs k s = true
  | .leaf b, k, s, _, hf, hdec => by
    have hdet : Determined h d E s = true := by
      unfold Determined
      simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
      intro e ⟨he, hce⟩ e' ⟨he', hce'⟩
      obtain ⟨t, ht1, ht2⟩ := exists_fit hf hce
      obtain ⟨t', ht1', ht2'⟩ := exists_fit hf hce'
      have a := hdec e he t ht1 ht2
      have a' := hdec e' he' t' ht1' ht2'
      simp only [Tree.run] at a a'
      exact a.symm.trans a'
    cases k <;> simp [settles, hdet]
  | .ask o kk, k, s, hdep, hf, hdec => by
    cases hdep with
    | ask _ _ m hsub =>
      by_cases hask : Asked s o = true
      ·
        unfold Asked at hask
        rw [List.any_eq_true] at hask
        obtain ⟨p, hp, hpo⟩ := hask
        simp only [decide_eq_true_eq] at hpo
        have hd' : DecFrom h d E (kk p.2) s := by
          intro e he t ht1 ht2
          have := hdec e he t ht1 ht2
          simp only [Tree.run] at this
          rwa [← hpo, ht2 p hp] at this
        exact settles_succ_of (settles_of_tree hobs (kk p.2) m s (hsub _) hf hd')
      · simp only [Bool.not_eq_true] at hask
        simp only [settles, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.all_eq_true]
        refine Or.inr ⟨o, hobs o, hask, fun v _ => ?_⟩
        by_cases hc : E.any (Consistent h ((o, v) :: s)) = true
        · right
          have hf' : Functional ((o, v) :: s) := by
            intro p hp q hq hpq
            simp only [List.mem_cons] at hp hq
            have hnot : ∀ r ∈ s, r.1 ≠ o := by
              intro r hr hro
              have : Asked s o = true := by
                unfold Asked; rw [List.any_eq_true]; exact ⟨r, hr, by simp [hro]⟩
              rw [hask] at this; exact Bool.false_ne_true this
            rcases hp with rfl | hp <;> rcases hq with rfl | hq
            · rfl
            · exact absurd hpq.symm (hnot q hq)
            · exact absurd hpq (hnot p hp)
            · exact hf p hp q hq hpq
          have hd' : DecFrom h d E (kk v) ((o, v) :: s) := by
            intro e he t ht1 ht2
            have hto : t o = v := ht2 (o, v) (by simp)
            have := hdec e he t ht1 (fun p hp => ht2 p (by simp [hp]))
            simp only [Tree.run, hto] at this
            exact this
          exact settles_of_tree hobs (kk v) m _ (hsub v) hf' hd'
        · left
          simpa using hc

theorem tree_of_settles [Inhabited β] :
    ∀ (k : ℕ) (s : List (O × Bool)), settles h d E obs k s = true →
      ∃ τ : Tree O Bool β, τ.DepthLE k ∧ DecFrom h d E τ s := by
  have leafOK : ∀ (k : ℕ) (s : List (O × Bool)), Determined h d E s = true →
      ∃ τ : Tree O Bool β, τ.DepthLE k ∧ DecFrom h d E τ s := by
    intro k s hdet
    refine ⟨.leaf (match (E.filter (Consistent h s)).head? with
      | some e => d e.1 | none => default), .leaf _ _, ?_⟩
    intro e he t ht1 ht2
    have hce := consistent_of_fits ht1 ht2
    have hmem : e ∈ E.filter (Consistent h s) := List.mem_filter.2 ⟨he, hce⟩
    cases hh : (E.filter (Consistent h s)).head? with
    | none => exact absurd hh (by rw [List.head?_eq_none_iff]; exact List.ne_nil_of_mem hmem)
    | some e0 =>
      simp only [Tree.run]
      have he0 : e0 ∈ E.filter (Consistent h s) := List.mem_of_mem_head? hh
      unfold Determined at hdet
      simp only [List.all_eq_true, decide_eq_true_eq] at hdet
      exact hdet e0 he0 e hmem
  intro k
  induction k with
  | zero => intro s hs; exact leafOK 0 s (by simpa [settles] using hs)
  | succ k ih =>
    intro s hs
    simp only [settles, Bool.or_eq_true] at hs
    rcases hs with hdet | hany
    · exact leafOK _ s hdet
    · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hany
      obtain ⟨o, -, -, hv⟩ := hany
      classical
      let sub : Bool → Tree O Bool β := fun v =>
        if hv' : settles h d E obs k ((o, v) :: s) = true then Classical.choose (ih _ hv') else .leaf default
      refine ⟨.ask o sub, .ask _ _ _ fun v => ?_, ?_⟩
      · by_cases hv' : settles h d E obs k ((o, v) :: s) = true
        · simp only [sub, hv', ↓reduceDIte]; exact (Classical.choose_spec (ih _ hv')).1
        · simp only [sub, hv']; exact .leaf _ _
      · intro e he t ht1 ht2
        simp only [Tree.run]
        have hce : Consistent h ((o, t o) :: s) e = true :=
          consistent_of_fits ht1 (by
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · rfl
            · exact ht2 p hp)
        have hcase := hv (t o) (by cases t o <;> simp)
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcase
        have hset : settles h d E obs k ((o, t o) :: s) = true := by
          rcases hcase with hc | hc
          · exfalso
            have : E.any (Consistent h ((o, t o) :: s)) = true := List.any_eq_true.2 ⟨e, he, hce⟩
            rw [hc] at this; exact Bool.false_ne_true this
          · exact hc
        simp only [sub, hset, ↓reduceDIte]
        apply (Classical.choose_spec (ih _ hset)).2 e he t ht1
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact ht2 p hp

theorem exists_tree_iff_settles [Inhabited β] (hobs : ∀ o, o ∈ obs) (k : ℕ) :
    (∃ τ : Tree O Bool β, τ.DepthLE k ∧ DecFrom h d E τ []) ↔ settles h d E obs k [] = true := by
  constructor
  · rintro ⟨τ, hk, hτ⟩
    exact settles_of_tree hobs τ k [] hk (by simp [Functional]) hτ
  · exact tree_of_settles k []

end Minimax

section Example

def hU (o : Fin 8) (w : Fin 3) : Bool := decide (w.val = o.val % 2 + 1)

def dU (w : Fin 3) : Bool := decide (w = 0)

def gRM (o : Fin 8) : Bool := decide (o.val < 4)
def gX (o : Fin 8) : Bool := decide (o.val / 2 = 2)
def gY (o : Fin 8) : Bool := decide (o.val / 2 = 3)
def gRMX (o : Fin 8) : Bool := decide (o.val < 6)
def gRMY (o : Fin 8) : Bool := decide (o.val < 4 ∨ o.val / 2 = 3)
def gXY (o : Fin 8) : Bool := decide (4 ≤ o.val)
def gNone (_ : Fin 8) : Bool := false

def expl (gs : List (Fin 8 → Bool)) : List (Fin 3 × (Fin 8 → Bool)) :=
  (List.finRange 3).flatMap fun w => (gNone :: gs).map fun g => (w, g)

def Eindep : List (Fin 3 × (Fin 8 → Bool)) := expl [gRM, gX, gY]
def Eshared : List (Fin 3 × (Fin 8 → Bool)) := expl [gRMX, gY]
def Etwo : List (Fin 3 × (Fin 8 → Bool)) := expl [gRMX, gRMY, gXY]
def Enone : List (Fin 3 × (Fin 8 → Bool)) := expl []

theorem indep_fixed_iff (T : Finset (Fin 8)) :
    SepL hU dU Eindep T ↔ (0 ∈ T ∨ 2 ∈ T) ∧ (1 ∈ T ∨ 3 ∈ T) ∧ 4 ∈ T ∧ 5 ∈ T ∧ 6 ∈ T ∧ 7 ∈ T := by
  revert T
  decide +kernel

theorem indep_fixed_min :
    SepL hU dU Eindep {0, 1, 4, 5, 6, 7} ∧ ∀ T : Finset (Fin 8), SepL hU dU Eindep T → 6 ≤ T.card := by
  refine ⟨by decide +kernel, fun T hT => ?_⟩
  rw [indep_fixed_iff] at hT
  obtain ⟨h0, h1, h4, h5, h6, h7⟩ := hT
  have hsub : ∀ a b, a ∈ T → b ∈ T → a ≠ b → ({a, b, 4, 5, 6, 7} : Finset (Fin 8)) ⊆ T := by
    intro a b ha hb _ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact le_trans (by decide) (Finset.card_le_card (hsub 0 1 h0 h1 (by decide)))
  · exact le_trans (by decide) (Finset.card_le_card (hsub 0 3 h0 h1 (by decide)))
  · exact le_trans (by decide) (Finset.card_le_card (hsub 2 1 h0 h1 (by decide)))
  · exact le_trans (by decide) (Finset.card_le_card (hsub 2 3 h0 h1 (by decide)))

theorem indep_adaptive_five : ∃ τ : Tree (Fin 8) Bool Bool, τ.DepthLE 5 ∧ DecFrom hU dU Eindep τ [] :=
  (exists_tree_iff_settles (obs := List.finRange 8) (by simp) 5).2 (by decide +kernel)

theorem indep_adaptive_not_four : ¬ ∃ τ : Tree (Fin 8) Bool Bool, τ.DepthLE 4 ∧ DecFrom hU dU Eindep τ [] := by
  rw [exists_tree_iff_settles (obs := List.finRange 8) (by simp) 4]
  decide +kernel

theorem noY2_not_separates : ¬ SepL hU dU Eindep (Finset.univ.erase 7) := by decide +kernel

theorem noY2_obstruction :
    let t : Fin 8 → Bool := ![false, true, false, true, false, false, false, false]
    (∀ o ∈ Finset.univ.erase (7 : Fin 8), gRM o = false → t o = hU o 0) ∧
      (∀ o ∈ Finset.univ.erase (7 : Fin 8), gX o = false → t o = hU o 2) ∧ dU 0 ≠ dU 2 := by
  decide +kernel

theorem shared_not_separates : ¬ SepL hU dU Eshared Finset.univ := by decide +kernel

theorem twoGroup_not_separates : ¬ SepL hU dU Etwo Finset.univ := by decide +kernel

theorem noFault_fixed_iff (T : Finset (Fin 8)) :
    SepL hU dU Enone T ↔ (0 ∈ T ∨ 2 ∈ T ∨ 4 ∈ T ∨ 6 ∈ T) ∧ (1 ∈ T ∨ 3 ∈ T ∨ 5 ∈ T ∨ 7 ∈ T) := by
  revert T
  decide +kernel

theorem noFault_adaptive_two :
    (∃ τ : Tree (Fin 8) Bool Bool, τ.DepthLE 2 ∧ DecFrom hU dU Enone τ []) ∧
      ¬ ∃ τ : Tree (Fin 8) Bool Bool, τ.DepthLE 1 ∧ DecFrom hU dU Enone τ [] := by
  rw [exists_tree_iff_settles (obs := List.finRange 8) (by simp) 2,
    exists_tree_iff_settles (obs := List.finRange 8) (by simp) 1]
  decide +kernel

theorem slot_costs :
    (12230 / 4000 : ℚ) + 6 * (17 / 100) = 40775 / 10000 ∧ (12230 / 4000 : ℚ) + 5 * (17 / 100) = 39075 / 10000 ∧
      (4 : ℚ) < 40775 / 10000 ∧ (39075 / 10000 : ℚ) < 4 ∧
      ∀ z : ℚ, ((12230 / 4000 : ℚ) + 5 * z < 4 ∧ 4 < 12230 / 4000 + 6 * z) ↔ (377 / 2400 < z ∧ z < 377 / 2000) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun z => ?_⟩
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Example

end Lex.Sources
