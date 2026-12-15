import Lex.CascadeOrder
import Lex.EqualRights
import Lex.Step1Veiled
import Lex.APCommonFactor

open Filter

namespace Lex.MinCascade

open Contract StepOrder

section Generic

variable {α : Type*}

def step (S : Set α) (P : α → Prop) : Set α := {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

theorem step_subset (S : Set α) (P : α → Prop) : step S P ⊆ S := fun _ h => h.1

theorem idle_iff_const (J : Set α) (P : α → Prop) :
    (∀ S ⊆ J, step S P = S) ↔ ∀ l ∈ J, ∀ l' ∈ J, P l' → P l := by
  constructor
  · intro h l hl l' hl' hp
    by_contra hn
    have hS : ({l, l'} : Set α) ⊆ J := Set.insert_subset_iff.2 ⟨hl, Set.singleton_subset_iff.2 hl'⟩
    have hmem : l ∈ step {l, l'} P := by rw [h _ hS]; exact Set.mem_insert _ _
    rcases hmem.2 with hp' | hall
    · exact hn hp'
    · exact hall l' (Set.mem_insert_of_mem _ rfl) hp
  · intro h S hS
    ext l
    refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_⟩⟩
    by_cases hp : P l
    · exact Or.inl hp
    · exact Or.inr fun l' hl' hp' => hp (h l (hS hl) l' (hS hl') hp')

theorem idle_or_decides (J : Set α) (P : α → Prop) :
    (∀ S ⊆ J, step S P = S) ∨ ∃ l ∈ J, ∃ l' ∈ J, P l' ∧ ¬ P l ∧ step {l, l'} P = {l'} := by
  by_cases h : ∀ l ∈ J, ∀ l' ∈ J, P l' → P l
  · exact Or.inl ((idle_iff_const J P).2 h)
  · push Not at h
    obtain ⟨l, hl, l', hl', hp, hn⟩ := h
    refine Or.inr ⟨l, hl, l', hl', hp, hn, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx, hpx | hall⟩
      · rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact absurd hpx hn
        · exact hx
      · exact absurd hp (hall l' (Set.mem_insert_of_mem _ rfl))
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨Set.mem_insert_of_mem _ rfl, Or.inl hp⟩

theorem step_unique (P : α → Prop) (R : Set α → Set α)
    (hsub : ∀ S, R S ⊆ S) (hne : ∀ S : Set α, S.Nonempty → (R S).Nonempty)
    (hkeep : ∀ S l, l ∈ S → P l → l ∈ R S)
    (hbind : ∀ S, (∃ l' ∈ S, P l') → ∀ l ∈ R S, P l)
    (hsym : ∀ S l l', l ∈ S → l' ∈ S → ¬ P l → ¬ P l' → l ∈ R S → l' ∈ R S) (S : Set α) :
    R S = step S P := by
  apply Set.Subset.antisymm
  · intro l hl
    refine ⟨hsub S hl, ?_⟩
    by_cases hex : ∃ l' ∈ S, P l'
    · exact Or.inl (hbind S hex l hl)
    · push Not at hex
      exact Or.inr hex
  · rintro l ⟨hl, hp | hall⟩
    · exact hkeep S l hl hp
    · obtain ⟨m, hm⟩ := hne S ⟨l, hl⟩
      exact hsym S m l (hsub S hm) hl (hall m (hsub S hm)) (hall l hl) hm

theorem step_props (P : α → Prop) :
    (∀ S : Set α, S.Nonempty → (step S P).Nonempty) ∧ (∀ S l, l ∈ S → P l → l ∈ step S P) ∧
      (∀ S, (∃ l' ∈ S, P l') → ∀ l ∈ step S P, P l) ∧
      (∀ S l l', l ∈ S → l' ∈ S → ¬ P l → ¬ P l' → l ∈ step S P → l' ∈ step S P) := by
  refine ⟨fun S ⟨l, hl⟩ => ?_, fun S l hl hp => ⟨hl, Or.inl hp⟩, fun S ⟨l', hl', hp'⟩ l hl => ?_,
    fun S l l' _ hl' hn _ hm => ⟨hl', ?_⟩⟩
  · by_cases hex : ∃ l' ∈ S, P l'
    · obtain ⟨l', hl', hp⟩ := hex
      exact ⟨l', hl', Or.inl hp⟩
    · push Not at hex
      exact ⟨l, hl, Or.inr hex⟩
  · exact hl.2.resolve_right fun hall => hall l' hl' hp'
  · rcases hm.2 with hp | hall
    · exact absurd hp ‹¬ P l›
    · exact Or.inr hall

theorem undom_cons_const (P : α → Prop) (Ps : List (α → Prop)) {S : Set α}
    (hc : ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) : undom (P :: Ps) S = undom Ps S := by
  have key : ∀ a ∈ S, ∀ b ∈ S, (Dom (P :: Ps) a b ↔ Dom Ps a b) := by
    intro a ha b hb
    constructor
    · rintro ⟨h1, Q, hQ, hQb, hQa⟩
      refine ⟨fun R hR => h1 R (List.mem_cons_of_mem _ hR), ?_⟩
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact absurd ((hc a ha b hb).2 hQb) hQa
      · exact ⟨Q, hQ, hQb, hQa⟩
    · rintro ⟨h1, Q, hQ, hQb, hQa⟩
      refine ⟨fun R hR => ?_, Q, List.mem_cons_of_mem _ hQ, hQb, hQa⟩
      rcases List.mem_cons.1 hR with rfl | hR
      · exact (hc a ha b hb).1
      · exact h1 R hR
  ext a
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun b hb hd => h b hb ((key a ha b hb).2 hd)⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun b hb hd => h b hb ((key a ha b hb).1 hd)⟩

theorem undom_nil (S : Set α) : undom [] S = S :=
  Set.Subset.antisymm (fun _ h => h.1) fun _ ha => ⟨ha, fun _ _ ⟨_, _, hP, _⟩ => by simp at hP⟩

theorem undom_of_const (Ps : List (α → Prop)) {S : Set α} (hc : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) :
    undom Ps S = S := by
  induction Ps with
  | nil => exact undom_nil S
  | cons P Ps ih =>
    rw [undom_cons_const P Ps (hc P (List.mem_cons_self ..)), ih fun Q hQ => hc Q (List.mem_cons_of_mem _ hQ)]

theorem undom_congr {Ps Qs : List (α → Prop)} (h : ∀ P, P ∈ Ps ↔ P ∈ Qs) (S : Set α) : undom Ps S = undom Qs S := by
  have e : ∀ a b, Dom Ps a b ↔ Dom Qs a b := fun a b =>
    ⟨fun ⟨h1, P, hP, h2⟩ => ⟨fun Q hQ => h1 Q ((h Q).2 hQ), P, (h P).1 hP, h2⟩,
      fun ⟨h1, P, hP, h2⟩ => ⟨fun Q hQ => h1 Q ((h Q).1 hQ), P, (h P).2 hP, h2⟩⟩
  ext a
  exact ⟨fun ⟨ha, hd⟩ => ⟨ha, fun b hb d => hd b hb ((e a b).2 d)⟩,
    fun ⟨ha, hd⟩ => ⟨ha, fun b hb d => hd b hb ((e a b).1 d)⟩⟩

theorem undom_append_const (Ps Qs : List (α → Prop)) {S : Set α}
    (hc : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) : undom (Ps ++ Qs) S = undom Qs S := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    rw [List.cons_append, undom_cons_const P _ (hc P (List.mem_cons_self ..)),
      ih fun Q hQ => hc Q (List.mem_cons_of_mem _ hQ)]

theorem undom_single (P : α → Prop) (S : Set α) : undom [P] S = step S P := by
  ext a
  constructor
  · rintro ⟨ha, hd⟩
    refine ⟨ha, ?_⟩
    by_cases hp : P a
    · exact Or.inl hp
    · exact Or.inr fun b hb hpb => hd b hb ⟨fun Q hQ hQa => by
        rw [List.mem_singleton.1 hQ] at hQa; exact absurd hQa hp, P, List.mem_singleton_self _, hpb, hp⟩
  · rintro ⟨ha, hp | hall⟩
    · exact ⟨ha, fun b _ ⟨_, Q, hQ, _, hQa⟩ => by rw [List.mem_singleton.1 hQ] at hQa; exact hQa hp⟩
    · exact ⟨ha, fun b hb ⟨_, Q, hQ, hQb, _⟩ => by rw [List.mem_singleton.1 hQ] at hQb; exact hall b hb hQb⟩

theorem undom_eq_step_of_single (Ps : List (α → Prop)) (P : α → Prop) {S : Set α}
    (hc : ∀ Q ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (Q a ↔ Q b)) : undom (Ps ++ [P]) S = step S P := by
  rw [undom_append_const Ps [P] hc, undom_single]

theorem undom_conflict (Ps : List (α → Prop)) {a b : α} {P Q : α → Prop} (hP : P ∈ Ps) (hQ : Q ∈ Ps)
    (ha : P a) (hb : ¬ P b) (hb' : Q b) (ha' : ¬ Q a) : undom Ps {a, b} = {a, b} := by
  refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, fun y hy hd => ?_⟩
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · rcases Set.mem_insert_iff.1 hy with rfl | hy
    · obtain ⟨-, R, -, h1, h2⟩ := hd
      exact h2 h1
    · rw [Set.mem_singleton_iff.1 hy] at hd
      exact hb (hd.1 P hP ha)
  · rw [Set.mem_singleton_iff.1 hx] at hd
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact ha' (hd.1 Q hQ hb')
    · rw [Set.mem_singleton_iff.1 hy] at hd
      obtain ⟨-, R, -, h1, h2⟩ := hd
      exact h2 h1

end Generic

variable {W : World} {C : Contract W}

theorem filterOr_eq_step (S : Set C.Law) (P : C.Law → Prop) : filterOr C S P = step S P := rfl

def veilOn (C : Contract W) (S : Set C.Law) : Set C.Law := {l | l ∈ S ∧ ∀ l' ∈ S, ¬ C.Superior l' l}

theorem veilOn_of_justified {S : Set C.Law} (hS : S ⊆ J C) : veilOn C S = S :=
  Set.Subset.antisymm (fun _ h => h.1) fun l hl =>
    ⟨hl, fun l' hl' => (show C.Justified l from hS hl).2 l' (show C.Justified l' from hS hl').1⟩

theorem step_is_contract_iff (P : C.Law → Prop) :
    (∀ S ⊆ J C, filterOr C S P = veilOn C S) ↔ ∀ l ∈ J C, ∀ l' ∈ J C, P l' → P l := by
  refine Iff.trans (forall₂_congr fun S hS => ?_) (idle_iff_const (J C) P)
  rw [veilOn_of_justified hS]
  exact Iff.rfl

theorem split_or_tie {l l' : C.Law} (hl : C.Justified l) (hl' : C.Justified l') :
    ¬ C.Prefers l' l ∨
      (C.Prefers l' l ∧ ∀ φ, Chooser φ → ¬ ∀ᶠ T in atTop, C.value T φ l < C.value T φ l') := by
  by_cases hp : C.Prefers l' l
  · exact Or.inr ⟨hp, fun φ hφ hs => hl.2 l' hl'.1 ⟨hp, φ, hφ, hs⟩⟩
  · exact Or.inl hp

def ProfileBased (C : Contract W) (R : Set C.Law → Set C.Law) : Prop :=
  ∀ S l l', l ∈ S → l' ∈ S → C.welfare l = C.welfare l' → (l ∈ R S ↔ l' ∈ R S)

def ValueBased (C : Contract W) (R : Set C.Law → Set C.Law) : Prop :=
  ∀ S l l', l ∈ S → l' ∈ S → (∀ T φ, C.value T φ l = C.value T φ l') → (l ∈ R S ↔ l' ∈ R S)

theorem value_eq_of_welfare_eq {l l' : C.Law} (h : C.welfare l = C.welfare l') (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = C.value T φ l' := by
  unfold Contract.value
  rw [h]

theorem ValueBased.profileBased {R : Set C.Law → Set C.Law} (h : ValueBased C R) : ProfileBased C R :=
  fun S l l' hl hl' hw => h S l l' hl hl' (value_eq_of_welfare_eq hw)

theorem not_superior_of_welfare_eq {l l' : C.Law} (h : C.welfare l = C.welfare l') : ¬ C.Superior l l' := by
  rintro ⟨-, φ, -, hlt⟩
  obtain ⟨T, hT⟩ := hlt.exists
  rw [value_eq_of_welfare_eq h] at hT
  exact lt_irrefl _ hT

def veilWith (C : Contract W) (F : (ℝ → ℝ) → Prop) (val : ℕ → (ℝ → ℝ) → (C.State → W.Being → ℝ) → ℝ)
    (S : Set C.Law) : Set C.Law :=
  {l | l ∈ S ∧ ∀ l' ∈ S, ¬ ((∀ᶠ T in atTop, ∀ φ, F φ → val T φ (C.welfare l) ≤ val T φ (C.welfare l')) ∧
      ∃ φ, F φ ∧ ∀ᶠ T in atTop, val T φ (C.welfare l) < val T φ (C.welfare l'))}

theorem veilWith_profileBased (F : (ℝ → ℝ) → Prop) (val : ℕ → (ℝ → ℝ) → (C.State → W.Being → ℝ) → ℝ) :
    ProfileBased C (veilWith C F val) := by
  intro S l l' hl hl' hw
  constructor
  · rintro ⟨-, h⟩
    exact ⟨hl', fun l'' hl'' => by rw [← hw]; exact h l'' hl''⟩
  · rintro ⟨-, h⟩
    exact ⟨hl, fun l'' hl'' => by rw [hw]; exact h l'' hl''⟩

theorem veilOn_eq_veilWith (S : Set C.Law) : veilOn C S = veilWith C Chooser (valueP C) S := rfl

theorem apG_profileBased {K : Type*} (cap : W.Being → Prop) (κ : W.Being → C.State → K) :
    ProfileBased C (veilWith C Chooser (APCommonFactor.valueF C cap κ)) :=
  veilWith_profileBased _ _

theorem vSuperior_iff_superior_of_const (c : ℝ) (h : ∀ l s b, C.welfare l s b = c - C.suffering l s b)
    {l l' : C.Law} : VSuperior C l l' ↔ C.Superior l l' := by
  have hv : ∀ T φ l, C.value T φ l = valueP C T (fun z => φ (c + z)) (negS C l) := by
    intro T φ l
    unfold Contract.value valueP negS
    simp only [h, sub_eq_add_neg]
  have hv' : ∀ T ψ l, valueP C T ψ (negS C l) = C.value T (fun z => ψ (-c + z)) l := by
    intro T ψ l
    rw [hv]
    simp only [neg_add_cancel_left]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨Filter.Eventually.mono h1 fun T hT ψ hψ => ?_, fun z => φ (-c + z), Step1Veiled.chooser_shift hφ (-c),
      h2.mono fun T hT => ?_⟩
    · rw [hv, hv]
      exact hT _ (Step1Veiled.chooser_shift hψ c)
    · rw [← hv' T φ l', ← hv' T φ l]
      exact hT
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨Filter.Eventually.mono h1 fun T hT ψ hψ => ?_, fun z => φ (c + z), Step1Veiled.chooser_shift hφ c,
      h2.mono fun T hT => ?_⟩
    · rw [hv', hv']
      exact hT _ (Step1Veiled.chooser_shift hψ (-c))
    · rw [← hv T φ l', ← hv T φ l]
      exact hT

theorem veiledProtects_of_justified_of_const (c : ℝ) (h : ∀ l s b, C.welfare l s b = c - C.suffering l s b)
    {l : C.Law} (hj : C.Justified l) : VeiledProtects C l :=
  fun l' hl' hs => (hj.2 l' hl' ((vSuperior_iff_superior_of_const c h).1 hs)).elim

theorem step1_idle_of_const (c : ℝ) (h : ∀ l s b, C.welfare l s b = c - C.suffering l s b) :
    ∀ S ⊆ J C, filterOr C S (VeiledProtects C) = S :=
  fun _ hS => filterOr_idle fun _ hl => veiledProtects_of_justified_of_const c h (hS hl)

theorem le_judged (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (s : C.State) (c : W.Being) :
    C.welfare l' s c ≤ judged C compt l l' b s c := by
  unfold judged
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem not_wfs_of_tie {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hw : C.welfare (lift l b x) = C.welfare l) : ¬ WeighedFreedomStrict C compt lift l := by
  intro h
  have hj : judged C compt l (lift l b x) b = C.welfare l := by
    funext s c
    simp only [judged, hw, max_self, ite_self]
  obtain ⟨T, hT⟩ := (h b x hx hf).exists
  rw [hj] at hT
  exact lt_irrefl (C.value T id l) hT

theorem not_wfs_of_util {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hu : ∃ᶠ T in atTop, C.value T id l ≤ C.value T id (lift l b x)) : ¬ WeighedFreedomStrict C compt lift l := by
  intro h
  obtain ⟨T, h1, h2⟩ := (hu.and_eventually (h b x hx hf)).exists
  have h3 : C.value T id (lift l b x) ≤ valueP C T id (judged C compt l (lift l b x) b) :=
    valueP_le_of_le (le_judged compt l (lift l b x) b) chooser_id T
  linarith

theorem checkedC_iff_of_justified {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l) :
    CheckedC C holder K l ↔ (∀ o, ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) :=
  ⟨fun hc => ⟨hc.1, hc.2.1⟩, fun hc => ⟨hc.1, hc.2, (Contract.Justified.not_too_concentratedC (K := K) h).1,
    (Contract.Justified.not_too_concentratedC (K := K) h).2⟩⟩

theorem step3_idle {holder : C.Office → W.Being} {K : Control C} (P : Checks.CheckPremiseC C holder K) :
    ∀ S ⊆ J C, filterOr C S (CheckedC C holder K) = S :=
  fun _ hS => filterOr_idle fun _ hl => Checks.justified_checkedC (hS hl) P

def WorthOffice (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (o : C.Office) : Prop :=
  ∀ l ∈ C.feasible, (¬ ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Checks.Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive

def WorthAct (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (a : C.Act) : Prop :=
  C.coercive a → ∀ l ∈ C.feasible, (¬ ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Checks.Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

def CheckedWorth (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, WorthOffice C holder K o → ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
  (∀ a, WorthAct C holder K a → C.coercive a →
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a)

theorem justified_checkedWorth {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l) :
    CheckedWorth C holder K l := by
  refine ⟨fun o ho => ?_, fun a ha hc => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := ho l h.1 hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := ha hc l h.1 hn
    exact h.2 l' hl' (R.superior hp hw)

theorem step3worth_idle {holder : C.Office → W.Being} {K : Control C} :
    ∀ S ⊆ J C, filterOr C S (CheckedWorth C holder K) = S :=
  fun _ hS => filterOr_idle fun _ hl => justified_checkedWorth (hS hl)

theorem worth_of_checkPremise {holder : C.Office → W.Being} {K : Control C} (P : Checks.CheckPremiseC C holder K) :
    (∀ o, WorthOffice C holder K o) ∧ ∀ a, WorthAct C holder K a :=
  ⟨fun o l hl hn => P.office l hl o hn, fun a hc l hl hn => P.act l hl a hc hn⟩

theorem checkedC_iff_worth {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (ho : ∀ o, WorthOffice C holder K o) (ha : ∀ a, WorthAct C holder K a) :
    CheckedC C holder K l ↔ CheckedWorth C holder K l := by
  rw [checkedC_iff_of_justified h]
  exact ⟨fun hc => ⟨fun o _ => hc.1 o, fun a _ hc' => hc.2 a hc'⟩,
    fun hc => ⟨fun o => hc.1 o (ho o), fun a hc' => hc.2 a (ha a) hc'⟩⟩

theorem step4_idle (hp : ∀ l, EqualRights.PremiseAmong C (Alike C l)) :
    ∀ S ⊆ J C, filterOr C S (fun l => EqualRightsAmong C (Alike C l) l) = S :=
  fun _ hS => filterOr_idle fun l hl => EqualRights.equalRightsAmong (hS hl) (hp l)

theorem stepFloor_reduced (I : Institutions C) (t : ℝ) (P3 : Checks.CheckPremiseC C I.holder I.toControl)
    (P4 : ∀ l, EqualRights.PremiseAmong C (Alike C l)) :
    stepFloor C I t (J C) = filterOr C (stepFreedom C I (J C)) (Floor C t) := by
  have hF : stepFreedom C I (J C) ⊆ J C := fun l hl => filterOr_subset _ _ (filterOr_subset _ _ hl)
  have h3 : stepChecks C I (J C) = stepFreedom C I (J C) := step3_idle P3 _ hF
  have h4 : stepRights C I (J C) = stepFreedom C I (J C) := by
    show filterOr C (stepChecks C I (J C)) _ = _
    rw [h3]
    exact step4_idle P4 _ hF
  show filterOr C (stepRights C I (J C)) (Floor C t) = _
  rw [h4]

theorem stepFloor_reduced_const (I : Institutions C) (t : ℝ) (P3 : Checks.CheckPremiseC C I.holder I.toControl)
    (P4 : ∀ l, EqualRights.PremiseAmong C (Alike C l)) (c : ℝ)
    (h : ∀ l s b, C.welfare l s b = c - C.suffering l s b) :
    stepFloor C I t (J C) =
      filterOr C (filterOr C (J C) (WeighedFreedomStrict C I.competent I.lift)) (Floor C t) := by
  rw [stepFloor_reduced I t P3 P4]
  show filterOr C (filterOr C (stepSuffering C (J C)) _) _ = _
  rw [show stepSuffering C (J C) = J C from step1_idle_of_const c h _ subset_rfl]

theorem value_min_lt {t : ℝ} {l l' : C.Law} (hl : Floor C t l) {s₀ : C.State} {b₀ : W.Being}
    (hb : C.welfare l' s₀ b₀ < t) {T : ℕ} (hT : W.gen b₀ ≤ T) :
    C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
  have hle : ∀ s c, min (C.welfare l' s c) t ≤ min (C.welfare l s c) t := fun s c => by
    rw [min_eq_right (hl s c)]
    exact min_le_right _ _
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s c) (weight_pos s c).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s₀ c) (weight_pos s₀ c).le)
    ⟨b₀, W.mem_upto.2 hT, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ (weight_pos s₀ b₀)
  show min (C.welfare l' s₀ b₀) t < min (C.welfare l s₀ b₀) t
  rw [min_eq_right (hl s₀ b₀), min_eq_left hb.le]
  exact hb

theorem floor_of_eventually_ge {t : ℝ} {l l' : C.Law} (hl : Floor C t l)
    (h : ∀ᶠ T in atTop, C.value T (fun x => min x t) l ≤ C.value T (fun x => min x t) l') : Floor C t l' := by
  intro s b
  by_contra hb
  push Not at hb
  obtain ⟨T, hT, hT'⟩ := (h.and (eventually_ge_atTop (W.gen b))).exists
  exact absurd hT (not_le.2 (value_min_lt hl hb hT'))

theorem floor_of_prefers {t : ℝ} {l l' : C.Law} (hl : Floor C t l) (h : C.Prefers l' l) : Floor C t l' :=
  floor_of_eventually_ge hl (h.apply _ (chooser_min t))

theorem floor_of_superior {t : ℝ} {l l' : C.Law} (hl : Floor C t l) (h : C.Superior l' l) : Floor C t l' :=
  floor_of_prefers hl h.1

theorem not_prefers_of_floor {t : ℝ} {l l' : C.Law} (hl : Floor C t l) {s₀ : C.State} {b₀ : W.Being}
    (hb : C.welfare l' s₀ b₀ < t) : ¬ C.Prefers l' l :=
  fun h => absurd (floor_of_prefers hl h s₀ b₀) (not_le.2 hb)

theorem exists_justified_floor (hfin : C.feasible.Finite) {t : ℝ} {l₀ : C.Law} (h₀ : l₀ ∈ C.feasible)
    (hf : Floor C t l₀) : ∃ l, C.Justified l ∧ Floor C t l := by
  obtain ⟨l, hl, h⟩ := exists_justified_above hfin h₀
  rcases h with rfl | hs
  · exact ⟨_, hl, hf⟩
  · exact ⟨l, hl, floor_of_superior hf hs⟩

theorem floor_binds_on_J (hfin : C.feasible.Finite) {t : ℝ} {l₀ : C.Law} (h₀ : l₀ ∈ C.feasible)
    (hf : Floor C t l₀) {l : C.Law} (hl : l ∈ filterOr C (J C) (Floor C t)) : Floor C t l := by
  obtain ⟨m, hm, hmf⟩ := exists_justified_floor hfin h₀ hf
  exact filterOr_of_exists ⟨m, hm, hmf⟩ hl

theorem floor_iff_of_value_eq {t : ℝ} {l l' : C.Law} (h : ∀ T φ, C.value T φ l = C.value T φ l') :
    Floor C t l ↔ Floor C t l' :=
  ⟨fun hl => floor_of_eventually_ge hl (Eventually.of_forall fun T => (h T _).le),
    fun hl => floor_of_eventually_ge hl (Eventually.of_forall fun T => (h T _).ge)⟩

theorem floor_valueBased (t : ℝ) : ValueBased C (fun S => filterOr C S (Floor C t)) := by
  intro S l l' hl hl' hv
  have e := floor_iff_of_value_eq (t := t) hv
  exact ⟨fun h => ⟨hl', h.2.imp_left e.1⟩, fun h => ⟨hl, h.2.imp_left e.2⟩⟩

end Lex.MinCascade
