import Lex.VotingMath

open Finset

set_option linter.unusedSectionVars false

namespace Lex.PureMathII

section Blackwell

variable {Θ X Y : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [DecidableEq Θ] [DecidableEq Y]

def Stoch {X Y : Type*} [Fintype Y] (σ : X → Y → ℝ) : Prop := (∀ x y, 0 ≤ σ x y) ∧ ∀ x, ∑ y, σ x y = 1

def garble {Θ X Y : Type*} [Fintype X] (P : Θ → X → ℝ) (σ : X → Y → ℝ) : Θ → Y → ℝ :=
  fun θ y => ∑ x, P θ x * σ x y

def pay {Θ A : Type*} [Fintype Θ] [Fintype A] (R : Θ → A → ℝ) (lam : Θ → A → ℝ) : ℝ := ∑ θ, ∑ a, R θ a * lam θ a

def idMap (Y : Type*) [DecidableEq Y] : Y → Y → ℝ := fun y y' => if y = y' then 1 else 0

theorem stoch_idMap : Stoch (idMap Y) :=
  ⟨fun y y' => by unfold idMap; split_ifs <;> norm_num, fun y => by simp [idMap]⟩

theorem garble_idMap (Q : Θ → Y → ℝ) : garble Q (idMap Y) = Q := by
  funext θ y
  simp [garble, idMap]

theorem garble_garble {Z : Type*} (P : Θ → X → ℝ) (σ : X → Y → ℝ) (τ : Y → Z → ℝ) :
    garble (garble P σ) τ = garble P (garble σ τ) := by
  funext θ z
  simp only [garble, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stoch_garble {Z : Type*} [Fintype Z] {σ : X → Y → ℝ} {τ : Y → Z → ℝ} (hσ : Stoch σ) (hτ : Stoch τ) :
    Stoch (garble σ τ) := by
  refine ⟨fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hσ.1 x y) (hτ.1 y z), fun x => ?_⟩
  simp only [garble]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hτ.2, mul_one, hσ.2]

theorem blackwell_easy {A : Type*} [Fintype A] (P : Θ → X → ℝ) (Q : Θ → Y → ℝ) {σ : X → Y → ℝ} (hσ : Stoch σ)
    (hQ : garble P σ = Q) (lam : Θ → A → ℝ) (τ : Y → A → ℝ) (hτ : Stoch τ) :
    ∃ ρ : X → A → ℝ, Stoch ρ ∧ pay (garble Q τ) lam ≤ pay (garble P ρ) lam :=
  ⟨garble σ τ, stoch_garble hσ hτ, by rw [← hQ, garble_garble]⟩

theorem isClosed_stoch : IsClosed {σ : X → Y → ℝ | Stoch σ} := by
  have h1 : IsClosed {σ : X → Y → ℝ | ∀ x y, 0 ≤ σ x y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
  have h2 : IsClosed {σ : X → Y → ℝ | ∀ x, ∑ y, σ x y = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_finsetSum _ fun y _ => (continuous_apply y).comp (continuous_apply x)) continuous_const
  exact h1.inter h2

theorem isCompact_stoch : IsCompact {σ : X → Y → ℝ | Stoch σ} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : X => Set.pi Set.univ fun _ : Y => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_stoch fun σ hσ => ?_
  intro x _ y _
  refine ⟨hσ.1 x y, ?_⟩
  rw [← hσ.2 x]
  exact Finset.single_le_sum (fun y _ => hσ.1 x y) (Finset.mem_univ y)

theorem continuous_garble (P : Θ → X → ℝ) : Continuous fun σ : X → Y → ℝ => garble P σ :=
  continuous_pi fun _ => continuous_pi fun y => continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((continuous_apply y).comp (continuous_apply x))

theorem convex_garblings (P : Θ → X → ℝ) :
    Convex ℝ ((fun σ : X → Y → ℝ => garble P σ) '' {σ | Stoch σ}) := by
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨ρ, hρ, rfl⟩ a b ha hb hab
  refine ⟨a • σ + b • ρ, ⟨fun x y => ?_, fun x => ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hσ.1 x y)) (mul_nonneg hb (hρ.1 x y))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hσ.2, hρ.2]
    linarith
  · funext θ y
    simp only [garble, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

def unit (θ : Θ) (y : Y) : Θ → Y → ℝ := fun θ' y' => if θ' = θ ∧ y' = y then 1 else 0

theorem functional_eq (f : StrongDual ℝ (Θ → Y → ℝ)) (R : Θ → Y → ℝ) :
    f R = ∑ θ, ∑ y, R θ y * f (unit θ y) := by
  have hR : R = ∑ θ, ∑ y, R θ y • unit θ y := by
    funext θ' y'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unit, mul_ite, mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single θ']
    · simp
    · intro θ _ hθ
      simp [Ne.symm hθ]
    · simp
  conv_lhs => rw [hR]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem blackwell_converse (P : Θ → X → ℝ) (Q : Θ → Y → ℝ)
    (h : ∀ lam : Θ → Y → ℝ, ∀ τ : Y → Y → ℝ, Stoch τ →
      ∃ σ : X → Y → ℝ, Stoch σ ∧ pay (garble Q τ) lam ≤ pay (garble P σ) lam) :
    ∃ σ : X → Y → ℝ, Stoch σ ∧ garble P σ = Q := by
  by_contra hne
  have hdisj : Disjoint ((fun σ : X → Y → ℝ => garble P σ) '' {σ | Stoch σ}) {Q} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨σ, hσ, he⟩
    exact hne ⟨σ, hσ, he⟩
  obtain ⟨f, u, v, hfs, huv, hft⟩ := geometric_hahn_banach_compact_closed (convex_garblings P)
    (isCompact_stoch.image (continuous_garble P)) (convex_singleton Q) isClosed_singleton hdisj
  obtain ⟨σ, hσ, hle⟩ := h (fun θ y => f (unit θ y)) (idMap Y) stoch_idMap
  rw [garble_idMap] at hle
  have h1 := hfs _ ⟨σ, hσ, rfl⟩
  have h2 := hft Q rfl
  rw [functional_eq f] at h1 h2
  unfold pay at hle
  linarith

theorem blackwell_iff (P : Θ → X → ℝ) (Q : Θ → Y → ℝ) :
    (∀ lam : Θ → Y → ℝ, ∀ τ : Y → Y → ℝ, Stoch τ →
      ∃ σ : X → Y → ℝ, Stoch σ ∧ pay (garble Q τ) lam ≤ pay (garble P σ) lam) ↔
    ∃ σ : X → Y → ℝ, Stoch σ ∧ garble P σ = Q :=
  ⟨blackwell_converse P Q, fun ⟨_, hσ, hQ⟩ lam τ hτ => blackwell_easy P Q hσ hQ lam τ hτ⟩

end Blackwell

section RankedPairs

variable {α : Type*}

def lockStep (L : α → α → Prop) (p : α × α) : α → α → Prop :=
  fun x y => L x y ∨ (x = p.1 ∧ y = p.2 ∧ p.1 ≠ p.2 ∧ ¬ Relation.TransGen L p.2 p.1)

def lockFrom : (α → α → Prop) → List (α × α) → α → α → Prop
  | L, [] => L
  | L, p :: ps => lockFrom (lockStep L p) ps

def rankedPairs (ps : List (α × α)) : α → α → Prop := lockFrom (fun _ _ => False) ps

theorem lockFrom_mono (L : α → α → Prop) (ps : List (α × α)) {x y : α} (h : L x y) : lockFrom L ps x y := by
  induction ps generalizing L with
  | nil => exact h
  | cons p ps ih => exact ih _ (Or.inl h)

theorem lockFrom_mem (L : α → α → Prop) (ps : List (α × α)) {x y : α} (h : lockFrom L ps x y) :
    L x y ∨ (x, y) ∈ ps := by
  induction ps generalizing L with
  | nil => exact Or.inl h
  | cons p ps ih =>
    rcases ih _ h with (h' | ⟨rfl, rfl, -⟩) | h'
    · exact Or.inl h'
    · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem lockStep_path {L : α → α → Prop} {p : α × α} {x y : α} (h : Relation.TransGen (lockStep L p) x y) :
    Relation.TransGen L x y ∨ (p.1 ≠ p.2 ∧ ¬ Relation.TransGen L p.2 p.1 ∧
      Relation.ReflTransGen L x p.1 ∧ Relation.ReflTransGen L p.2 y) := by
  induction h with
  | single h =>
    rcases h with h | ⟨rfl, rfl, hne, hn⟩
    · exact Or.inl (Relation.TransGen.single h)
    · exact Or.inr ⟨hne, hn, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | tail _ hyz ih =>
    rcases hyz with hyz | ⟨rfl, rfl, hne, hn⟩
    · rcases ih with ih | ⟨hne, hn, h1, h2⟩
      · exact Or.inl (ih.tail hyz)
      · exact Or.inr ⟨hne, hn, h1, h2.tail hyz⟩
    · rcases ih with ih | ⟨-, -, -, h2⟩
      · exact Or.inr ⟨hne, hn, ih.to_reflTransGen, Relation.ReflTransGen.refl⟩
      · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with h | h
        · exact absurd h hne
        · exact absurd h hn

theorem lockStep_acyclic {L : α → α → Prop} (hL : ∀ a, ¬ Relation.TransGen L a a) (p : α × α) :
    ∀ a, ¬ Relation.TransGen (lockStep L p) a a := by
  intro a h
  rcases lockStep_path h with h | ⟨hne, hn, h1, h2⟩
  · exact hL a h
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 (h2.trans h1) with h | h
    · exact hne h
    · exact hn h

theorem lockFrom_acyclic {L : α → α → Prop} (hL : ∀ a, ¬ Relation.TransGen L a a) (ps : List (α × α)) :
    ∀ a, ¬ Relation.TransGen (lockFrom L ps) a a := by
  induction ps generalizing L with
  | nil => exact hL
  | cons p ps ih => exact ih (lockStep_acyclic hL p)

theorem rankedPairs_lock (d : α → α → ℝ) (hd : ∀ a, d a a = 0) (ps : List (α × α))
    (hmem : ∀ a b, (a, b) ∈ ps ↔ 0 < d a b)
    (hsort : ps.Pairwise fun p q => d q.1 q.2 ≤ d p.1 p.2) :
    VotingMath.RankedPairsLock d (rankedPairs ps) := by
  refine ⟨fun a b h => ?_, lockFrom_acyclic (fun _ h => ?_) ps, fun a b hab hn => ?_⟩
  · rcases lockFrom_mem _ ps h with h | h
    · exact h.elim
    · exact (hmem a b).1 h
  · exact (Relation.TransGen.head'_iff.1 h).elim fun _ h' => h'.1.elim
  · obtain ⟨pre, post, hps⟩ := List.append_of_mem ((hmem a b).2 hab)
    have hab' : a ≠ b := fun h => by subst h; rw [hd] at hab; exact lt_irrefl 0 hab
    set Lpre := lockFrom (fun _ _ => False) pre
    have hfin : rankedPairs ps = lockFrom (lockStep Lpre (a, b)) post := by
      unfold rankedPairs Lpre
      rw [hps]
      clear hps hmem hsort
      generalize (fun _ _ => False : α → α → Prop) = L
      induction pre generalizing L with
      | nil => rfl
      | cons q pre ih => exact ih _
    have hblock : Relation.TransGen Lpre b a := by
      by_contra hc
      exact hn (by rw [hfin]; exact lockFrom_mono _ post (Or.inr ⟨rfl, rfl, hab', hc⟩))
    have hsub : ∀ x y, Lpre x y → rankedPairs ps x y ∧ d a b ≤ d x y := by
      intro x y hxy
      refine ⟨by rw [hfin]; exact lockFrom_mono _ post (Or.inl hxy), ?_⟩
      rcases lockFrom_mem _ pre hxy with h | h
      · exact h.elim
      · rw [hps] at hsort
        exact (List.pairwise_append.1 hsort).2.2 (x, y) h (a, b) (List.mem_cons_self ..)
    exact Relation.TransGen.mono (fun x y h => hsub x y h) b a hblock

theorem rankedPairs_procedure_condorcet (d : α → α → ℝ) (hanti : ∀ x y, d y x = - d x y) (ps : List (α × α))
    (hmem : ∀ a b, (a, b) ∈ ps ↔ 0 < d a b) (hsort : ps.Pairwise fun p q => d q.1 q.2 ≤ d p.1 p.2) {c : α}
    (hc : ∀ x, x ≠ c → 0 < d c x) :
    (∀ x, x ≠ c → rankedPairs ps c x) ∧ ∀ x, ¬ rankedPairs ps x c := by
  have hd : ∀ a, d a a = 0 := fun a => by have := hanti a a; linarith
  exact VotingMath.rankedPairs_condorcet (rankedPairs_lock d hd ps hmem hsort) hanti hc

theorem exists_sorted_pairs [Fintype α] (d : α → α → ℝ) :
    ∃ ps : List (α × α), (∀ a b, (a, b) ∈ ps ↔ 0 < d a b) ∧ ps.Pairwise fun p q => d q.1 q.2 ≤ d p.1 p.2 := by
  classical
  let r : α × α → α × α → Prop := fun p q => d q.1 q.2 ≤ d p.1 p.2
  have : Std.Total r := ⟨fun p q => le_total _ _⟩
  have : IsTrans (α × α) r := ⟨fun p q s h1 h2 => le_trans h2 h1⟩
  let l := (Finset.univ.filter fun p : α × α => 0 < d p.1 p.2).toList
  refine ⟨l.insertionSort r, fun a b => ?_, List.pairwise_insertionSort r l⟩
  rw [List.mem_insertionSort]
  simp [l]

end RankedPairs

section Median

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def below (w x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, if x i ≤ t then w i else 0

noncomputable def above (w x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, if t ≤ x i then w i else 0

def IsLo (w x : ι → ℝ) (a : ℝ) : Prop :=
  ∑ i, w i ≤ 2 * below w x a ∧ ∀ t, ∑ i, w i ≤ 2 * below w x t → a ≤ t

def IsHi (w x : ι → ℝ) (b : ℝ) : Prop :=
  ∑ i, w i ≤ 2 * above w x b ∧ ∀ t, ∑ i, w i ≤ 2 * above w x t → t ≤ b

def SinglePeaked (u : ℝ → ℝ) (p : ℝ) : Prop :=
  (∀ s t, s ≤ t → t ≤ p → u s ≤ u t) ∧ ∀ s t, p ≤ s → s ≤ t → u t ≤ u s

variable {w x : ι → ℝ} {i : ι} {q : ℝ}

theorem below_up (hw : ∀ j, 0 ≤ w j) (hq : x i ≤ q) (t : ℝ) : below w (Function.update x i q) t ≤ below w x t := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hw j | (exfalso; linarith) | exact absurd (hq.trans h1) h2
  · simp only [Function.update_of_ne hj, le_refl]

theorem above_up (hw : ∀ j, 0 ≤ w j) (hq : x i ≤ q) (t : ℝ) : above w x t ≤ above w (Function.update x i q) t := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hw j | exact absurd (h1.trans hq) h2 | (exfalso; linarith)
  · simp only [Function.update_of_ne hj, le_refl]

theorem below_down (hw : ∀ j, 0 ≤ w j) (hq : q ≤ x i) (t : ℝ) : below w x t ≤ below w (Function.update x i q) t := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hw j | exact absurd (hq.trans h1) h2 | (exfalso; linarith)
  · simp only [Function.update_of_ne hj, le_refl]

theorem above_down (hw : ∀ j, 0 ≤ w j) (hq : q ≤ x i) (t : ℝ) : above w (Function.update x i q) t ≤ above w x t := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hw j | exact absurd (h1.trans hq) h2 | (exfalso; linarith)
  · simp only [Function.update_of_ne hj, le_refl]

theorem lo_mono (hw : ∀ j, 0 ≤ w j) {a a' : ℝ} (ha : IsLo w x a) (ha' : IsLo w (Function.update x i q) a') :
    (x i ≤ q → a ≤ a') ∧ (q ≤ x i → a' ≤ a) :=
  ⟨fun hq => ha.2 a' (ha'.1.trans (by linarith [below_up hw hq a'])),
   fun hq => ha'.2 a (ha.1.trans (by linarith [below_down hw hq a]))⟩

theorem hi_mono (hw : ∀ j, 0 ≤ w j) {b b' : ℝ} (hb : IsHi w x b) (hb' : IsHi w (Function.update x i q) b') :
    (x i ≤ q → b ≤ b') ∧ (q ≤ x i → b' ≤ b) :=
  ⟨fun hq => hb'.2 b (hb.1.trans (by linarith [above_up hw hq b])),
   fun hq => hb.2 b' (hb'.1.trans (by linarith [above_down hw hq b']))⟩

theorem lo_stays_up (hw : ∀ j, 0 ≤ w j) {a a' : ℝ} (ha : IsLo w x a) (ha' : IsLo w (Function.update x i q) a')
    (hq : x i ≤ q) (hai : a < x i) : a' = a := by
  have heq : below w (Function.update x i q) a = below w x a := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self, if_neg (not_le.2 (hai.trans_le hq)), if_neg (not_le.2 hai)]
    · simp only [Function.update_of_ne hj]
  exact le_antisymm (ha'.2 a (by rw [heq]; exact ha.1)) ((lo_mono hw ha ha').1 hq)

theorem lo_stays_down (hw : ∀ j, 0 ≤ w j) {a a' : ℝ} (ha : IsLo w x a) (ha' : IsLo w (Function.update x i q) a')
    (hq : q ≤ x i) (hia : x i < a) : a' = a := by
  refine le_antisymm ((lo_mono hw ha ha').2 hq) (by_contra fun hlt => ?_)
  rw [not_le] at hlt
  rcases le_or_gt (x i) a' with h | h
  · have heq : below w (Function.update x i q) a' = below w x a' := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, if_pos (hq.trans h), if_pos h]
      · simp only [Function.update_of_ne hj]
    exact absurd (ha.2 a' (by rw [← heq]; exact ha'.1)) (not_le.2 hlt)
  · have hle : below w (Function.update x i q) a' ≤ below w x (x i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, le_refl, if_true]
        split_ifs <;> first | exact le_rfl | exact hw j
      · simp only [Function.update_of_ne hj]
        split_ifs with h1 h2 <;> first | exact le_rfl | exact hw j | exact absurd (h1.trans h.le) h2 | (exfalso; linarith)
    exact absurd (ha.2 (x i) (ha'.1.trans (by linarith))) (not_le.2 hia)

theorem hi_stays_down (hw : ∀ j, 0 ≤ w j) {b b' : ℝ} (hb : IsHi w x b) (hb' : IsHi w (Function.update x i q) b')
    (hq : q ≤ x i) (hib : x i < b) : b' = b := by
  have heq : above w (Function.update x i q) b = above w x b := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self, if_neg (not_le.2 (hq.trans_lt hib)), if_neg (not_le.2 hib)]
    · simp only [Function.update_of_ne hj]
  exact le_antisymm ((hi_mono hw hb hb').2 hq) (hb'.2 b (by rw [heq]; exact hb.1))

theorem hi_stays_up (hw : ∀ j, 0 ≤ w j) {b b' : ℝ} (hb : IsHi w x b) (hb' : IsHi w (Function.update x i q) b')
    (hq : x i ≤ q) (hbi : b < x i) : b' = b := by
  refine le_antisymm (by_contra fun hlt => ?_) ((hi_mono hw hb hb').1 hq)
  rw [not_le] at hlt
  rcases le_or_gt b' (x i) with h | h
  · have heq : above w (Function.update x i q) b' = above w x b' := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, if_pos (h.trans hq), if_pos h]
      · simp only [Function.update_of_ne hj]
    exact absurd (hb.2 b' (by rw [← heq]; exact hb'.1)) (not_le.2 hlt)
  · have hle : above w (Function.update x i q) b' ≤ above w x (x i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, le_refl, if_true]
        split_ifs <;> first | exact le_rfl | exact hw j
      · simp only [Function.update_of_ne hj]
        split_ifs with h1 h2 <;> first | exact le_rfl | exact hw j | exact absurd (h.le.trans h1) h2 | (exfalso; linarith)
    exact absurd (hb.2 (x i) (hb'.1.trans (by linarith))) (not_le.2 hbi)

theorem lo_sincere (hw : ∀ j, 0 ≤ w j) {u : ℝ → ℝ} (hu : SinglePeaked u (x i)) {a a' : ℝ} (ha : IsLo w x a)
    (ha' : IsLo w (Function.update x i q) a') : u a' ≤ u a := by
  rcases le_total (x i) q with hq | hq
  · rcases lt_or_ge a (x i) with h | h
    · rw [lo_stays_up hw ha ha' hq h]
    · exact hu.2 a a' h ((lo_mono hw ha ha').1 hq)
  · rcases lt_or_ge (x i) a with h | h
    · rw [lo_stays_down hw ha ha' hq h]
    · exact hu.1 a' a ((lo_mono hw ha ha').2 hq) h

theorem hi_sincere (hw : ∀ j, 0 ≤ w j) {u : ℝ → ℝ} (hu : SinglePeaked u (x i)) {b b' : ℝ} (hb : IsHi w x b)
    (hb' : IsHi w (Function.update x i q) b') : u b' ≤ u b := by
  rcases le_total (x i) q with hq | hq
  · rcases lt_or_ge b (x i) with h | h
    · rw [hi_stays_up hw hb hb' hq h]
    · exact hu.2 b b' h ((hi_mono hw hb hb').1 hq)
  · rcases lt_or_ge (x i) b with h | h
    · rw [hi_stays_down hw hb hb' hq h]
    · exact hu.1 b' b ((hi_mono hw hb hb').2 hq) h

theorem endpoint_draw_strategyProof (hw : ∀ j, 0 ≤ w j) {u : ℝ → ℝ} (hu : SinglePeaked u (x i))
    {a b a' b' : ℝ} (ha : IsLo w x a) (hb : IsHi w x b)
    (ha' : IsLo w (Function.update x i q) a') (hb' : IsHi w (Function.update x i q) b') :
    (u a' + u b') / 2 ≤ (u a + u b) / 2 := by
  linarith [lo_sincere hw hu ha ha', hi_sincere hw hu hb hb']

def IsMed (w x : ι → ℝ) (t : ℝ) : Prop := ∑ i, w i ≤ 2 * below w x t ∧ ∑ i, w i ≤ 2 * above w x t

noncomputable def wEx : Fin 2 → ℝ := fun _ => 1 / 2
def xEx : Fin 2 → ℝ := ![1, 2]

def xMis : Fin 2 → ℝ := ![0, 2]

noncomputable def uEx (t : ℝ) : ℝ := if t ≤ 1 then 1 - (1 - t) / 10 else 1 - (t - 1)

theorem uEx_singlePeaked : SinglePeaked uEx (xEx 0) := by
  have h0 : xEx 0 = 1 := rfl
  rw [h0]
  refine ⟨fun s t hst ht => ?_, fun s t hs hst => ?_⟩
  · simp only [uEx, if_pos ht, if_pos (hst.trans ht)]; linarith
  · unfold uEx
    split_ifs <;> linarith

theorem uniform_draw_manipulable :
    (¬ IsMed wEx xEx 0 ∧ IsMed wEx xEx 1 ∧ IsMed wEx xEx 2) ∧
    (IsMed wEx xMis 0 ∧ IsMed wEx xMis 1 ∧ IsMed wEx xMis 2) ∧
    xMis = Function.update xEx 0 0 ∧
    (uEx 1 + uEx 2) / 2 < (uEx 0 + uEx 1 + uEx 2) / 3 ∧
    (uEx 0 + uEx 2) / 2 < (uEx 1 + uEx 2) / 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [IsMed, below, above, wEx, xEx, xMis, uEx, Fin.sum_univ_two] <;> norm_num
  funext j
  fin_cases j <;> simp [xMis, xEx]

end Median

section Webster

open MeasureTheory

noncomputable def roundUpChance (δ : ℝ) : ℝ := (volume (Set.Ico δ 1)).toReal

noncomputable def meanFrac : ℝ := ∫ t in (0 : ℝ)..1, t

noncomputable def bias (δ : ℝ) : ℝ := roundUpChance δ - meanFrac

theorem bias_eq {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : bias δ = 1 / 2 - δ := by
  have hm : meanFrac = 1 / 2 := by simp [meanFrac, integral_id]
  have hr : roundUpChance δ = 1 - δ := by
    simp only [roundUpChance, Real.volume_Ico]
    exact ENNReal.toReal_ofReal (by linarith)
  rw [bias, hm, hr]
  ring

noncomputable def expSeats (D v δ : ℝ) : ℝ := v / D + bias δ

theorem perVote_equal_iff {D δ : ℝ} (hD : 0 < D) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (∀ v v' : ℝ, 0 < v → 0 < v' → expSeats D v δ / v = expSeats D v' δ / v') ↔ δ = 1 / 2 := by
  have key : ∀ v : ℝ, 0 < v → expSeats D v δ / v = 1 / D + (1 / 2 - δ) / v := fun v hv => by
    rw [expSeats, bias_eq h0 h1]
    field_simp
  constructor
  · intro h
    have := h 1 2 one_pos two_pos
    rw [key 1 one_pos, key 2 two_pos] at this
    linarith
  · rintro rfl v v' hv hv'
    rw [key v hv, key v' hv']
    norm_num

theorem dhondt_favours_large {D v v' : ℝ} (hD : 0 < D) (hv : 0 < v) (hvv : v < v') :
    expSeats D v 1 / v < expSeats D v' 1 / v' := by
  have hv' : 0 < v' := hv.trans hvv
  rw [expSeats, expSeats, bias_eq zero_le_one le_rfl, add_div, add_div]
  have h1 : v / D / v = v' / D / v' := by field_simp
  have : (1 / 2 - 1 : ℝ) / v < (1 / 2 - 1) / v' := by
    rw [div_lt_div_iff₀ hv hv']
    nlinarith
  linarith

theorem adams_favours_small {D v v' : ℝ} (hD : 0 < D) (hv : 0 < v) (hvv : v < v') :
    expSeats D v' 0 / v' < expSeats D v 0 / v := by
  have hv' : 0 < v' := hv.trans hvv
  rw [expSeats, expSeats, bias_eq le_rfl zero_le_one, add_div, add_div]
  have h1 : v / D / v = v' / D / v' := by field_simp
  have : (1 / 2 - 0 : ℝ) / v' < (1 / 2 - 0) / v := by
    rw [div_lt_div_iff₀ hv' hv]
    nlinarith
  linarith

end Webster

end Lex.PureMathII
