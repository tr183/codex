import Lex.BarInterval
import Lex.FromTheWorstUp
import Lex.OrderInForce
import Lex.BareOrderDoubt

namespace Lex.VeilAsPrinted

open Finset Filter Contract MinCascade FiniteLots FromTheWorstUp OrderInForce CoreOD
open Admission EvidenceBreakpoint

section Bar

variable {Θ : Type*} {L : Θ → ℝ} {M α : ℝ} {a b : Θ → (ℝ → ℝ) → ℝ}

def AboveBar (L : Θ → ℝ) (M α : ℝ) : Set Θ := {θ | α * M < L θ}

def believable (L : Θ → ℝ) (M : ℝ) : Set Θ := {θ | M < 32 * L θ}

theorem believable_eq : believable L M = AboveBar L M (1 / 32) := by
  ext θ
  show M < 32 * L θ ↔ 1 / 32 * M < L θ
  constructor <;> intro h <;> linarith

theorem best_believable (hM : 0 < M) {θ : Θ} (hθ : L θ = M) : θ ∈ believable L M := by
  show M < 32 * L θ
  linarith

theorem closed_eq_strict_union_edge : Adm L M α = AboveBar L M α ∪ {θ | L θ = α * M} := by
  ext θ
  show α * M ≤ L θ ↔ α * M < L θ ∨ L θ = α * M
  rw [le_iff_lt_or_eq, eq_comm (a := L θ)]

theorem strict_subset_closed : AboveBar L M α ⊆ Adm L M α := fun _ (h : α * M < _) => (h.le : α * M ≤ _)

theorem strict_eq_closed (h : ∀ θ, L θ ≠ α * M) : AboveBar L M α = Adm L M α := by
  ext θ
  exact ⟨fun h' => strict_subset_closed h', fun h' => lt_of_le_of_ne (show α * M ≤ L θ from h') (h θ).symm⟩

theorem exists_closed_bar [Finite Θ] (hM : 0 < M) : ∃ β, α < β ∧ AboveBar L M α = Adm L M β := by
  classical
  have := Fintype.ofFinite Θ
  rcases (univ.filter fun θ => α * M < L θ).eq_empty_or_nonempty with he | hne
  ·
    obtain ⟨B, hB⟩ : ∃ B, ∀ θ, L θ ≤ B := (Set.finite_range L).bddAbove.imp fun B h θ => h ⟨θ, rfl⟩
    refine ⟨max (α + 1) (B / M + 1), lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    ext θ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : θ ∈ univ.filter fun θ => α * M < L θ := mem_filter.2 ⟨mem_univ _, h⟩
      rw [he] at this
      exact absurd this (notMem_empty _)
    · exfalso
      have h1 : max (α + 1) (B / M + 1) * M ≤ L θ := h
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (α + 1) (B / M + 1)) hM.le
      have h3 : (B / M + 1) * M = B + M := by field_simp
      linarith [hB θ]
  · obtain ⟨θ₀, h0, hmin⟩ := exists_min_image _ L hne
    have h0' : α * M < L θ₀ := (mem_filter.1 h0).2
    refine ⟨L θ₀ / M, (lt_div_iff₀ hM).2 h0', ?_⟩
    ext θ
    show α * M < L θ ↔ L θ₀ / M * M ≤ L θ
    rw [div_mul_cancel₀ _ hM.ne']
    exact ⟨fun h => hmin θ (mem_filter.2 ⟨mem_univ _, h⟩), fun h => h0'.trans_le h⟩

theorem exists_closed_bar_le_one [Finite Θ] (hM : 0 < M) (hα : α < 1) {θ₁ : Θ} (h₁ : L θ₁ = M) :
    ∃ β, α < β ∧ β ≤ 1 ∧ AboveBar L M α = Adm L M β := by
  classical
  have := Fintype.ofFinite Θ
  have m1 : θ₁ ∈ univ.filter fun θ => α * M < L θ := mem_filter.2 ⟨mem_univ _, by rw [h₁]; nlinarith⟩
  obtain ⟨θ₀, h0, hmin⟩ := exists_min_image _ L ⟨θ₁, m1⟩
  have h0' : α * M < L θ₀ := (mem_filter.1 h0).2
  refine ⟨L θ₀ / M, (lt_div_iff₀ hM).2 h0', (div_le_one hM).2 (h₁ ▸ hmin θ₁ m1), ?_⟩
  ext θ
  show α * M < L θ ↔ L θ₀ / M * M ≤ L θ
  rw [div_mul_cancel₀ _ hM.ne']
  exact ⟨fun h => hmin θ (mem_filter.2 ⟨mem_univ _, h⟩), fun h => h0'.trans_le h⟩

theorem beats_strict_iff (hM : 0 < M) :
    Admission.Beats (AboveBar L M α) a b ↔ (∀ θ ∈ Against a b, L θ / M ≤ α) ∧ ∃ θ ∈ Against b a, α < L θ / M := by
  constructor
  · rintro ⟨hw, θ, hθ, φ, hφ, hlt⟩
    refine ⟨fun θ' ⟨ψ, hψ, h⟩ => ?_, θ, ⟨φ, hφ, hlt⟩, (lt_div_iff₀ hM).2 hθ⟩
    by_contra hc
    exact absurd (hw θ' ((lt_div_iff₀ hM).1 (not_le.1 hc)) ψ hψ) (not_le.2 h)
  · rintro ⟨hw, θ, ⟨φ, hφ, hlt⟩, hθ⟩
    refine ⟨fun θ' hθ' ψ hψ => ?_, θ, (lt_div_iff₀ hM).1 hθ, φ, hφ, hlt⟩
    by_contra hc
    exact absurd ((lt_div_iff₀ hM).2 hθ') (not_lt.2 (hw θ' ⟨ψ, hψ, not_le.1 hc⟩))

noncomputable def coin (p : ℝ) (n : ℕ) (always : Bool) : ℝ := if always then p else (1 - p) * (1 / 2) ^ n

noncomputable def coinBest (p : ℝ) (n : ℕ) : ℝ := max (coin p n true) (coin p n false)

theorem coin_iff {p : ℝ} (hp1 : p < 1) (n : ℕ) : false ∈ believable (coin p n) (coinBest p n) ↔ p * 2 ^ n < 32 * (1 - p) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (1 - p) * (1 / 2 : ℝ) ^ n = (1 - p) / 2 ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
  have hf : 0 < (1 - p) / 2 ^ n := div_pos (by linarith) h2
  show max (if true = true then p else (1 - p) * (1 / 2) ^ n) (if false = true then p else (1 - p) * (1 / 2) ^ n) <
    32 * (if false = true then p else (1 - p) * (1 / 2) ^ n) ↔ _
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [e, max_lt_iff, ← lt_div_iff₀ h2, mul_div_assoc]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

theorem two_pow_lt_iff {x : ℝ} {k n : ℕ} (h1 : (2 : ℝ) ^ k < x) (h2 : x ≤ 2 ^ (k + 1)) : (2 : ℝ) ^ n < x ↔ n ≤ k := by
  constructor
  · intro h
    by_contra hc
    exact absurd (h.trans_le h2) (not_lt.2 (pow_le_pow_right₀ (by norm_num) (by omega)))
  · exact fun h => (pow_le_pow_right₀ (by norm_num) h).trans_lt h1

theorem fair_coin_iff (n : ℕ) : false ∈ believable (coin (1 / 2) n) (coinBest (1 / 2) n) ↔ n ≤ 4 := by
  rw [coin_iff (by norm_num), ← two_pow_lt_iff (x := 32) (k := 4) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem rare_coin_iff (n : ℕ) : false ∈ believable (coin (1 / 1000) n) (coinBest (1 / 1000) n) ↔ n ≤ 14 := by
  rw [coin_iff (by norm_num), ← two_pow_lt_iff (x := 31968) (k := 14) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

end Bar

section Time

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {u : Family.Prof M} {l l' : L}

theorem beats_iff_sums : Family.Beats A u l l' ↔
    (∀ θ ∈ A, ∀ᶠ T in atTop, Never (places (M.C θ) T) (chanceOf (M.C θ)) (at_ (u θ l)) (at_ (u θ l'))) ∧
      ∃ θ ∈ A, ∀ᶠ T in atTop, More (places (M.C θ) T) (chanceOf (M.C θ)) (at_ (u θ l)) (at_ (u θ l')) := by
  constructor
  · rintro ⟨h1, θ, hθ, h2⟩
    exact ⟨fun θ' hθ' => prefersP_iff.1 (h1 θ' hθ'), θ, hθ, (superiorP_iff.1 h2).2⟩
  · rintro ⟨h1, θ, hθ, h2⟩
    exact ⟨fun θ' hθ' => prefersP_iff.2 (h1 θ' hθ'), θ, hθ, superiorP_iff.2 ⟨h1 θ hθ, h2⟩⟩

end Time

section Tie

variable {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ}

theorem gap_const (S : Finset W.Being) (hS : ∀ s, ∀ b ∉ S, u s b = v s b) {T : ℕ} (hT : S.sup W.gen ≤ T) (φ : ℝ → ℝ) :
    valueP C T φ u - valueP C T φ v = ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (u s b) - φ (v s b)) := by
  unfold valueP
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib]
  symm
  refine (sum_subset (fun b hb => W.mem_upto.2 ((le_sup (f := W.gen) hb).trans hT)) fun b _ hb => ?_).trans (sum_congr rfl fun b _ => by ring)
  rw [hS s b hb, sub_self, mul_zero]

theorem tie_of_excused (S : Finset W.Being) (hS : ∀ s, ∀ b ∉ S, u s b = v s b) (h : PrefersP C u v) (hn : ¬ SuperiorP C u v) :
    PrefersP C v u := by
  refine (eventually_ge_atTop (S.sup W.gen)).mono fun T hT φ hφ => ?_
  by_contra hc
  refine hn ⟨h, φ, hφ, (eventually_ge_atTop (S.sup W.gen)).mono fun T' hT' => ?_⟩
  have h1 := gap_const S hS hT φ
  have h2 := gap_const S hS hT' φ
  linarith [not_le.1 hc]

theorem tie_infinitely_often (h : PrefersP C u v) (hn : ¬ SuperiorP C u v) :
    ∃ᶠ T in atTop, ∀ φ, Chooser φ → valueP C T φ u = valueP C T φ v := by
  have h1 : ¬ ∀ᶠ T in atTop, More (places C T) (chanceOf C) (at_ u) (at_ v) := fun h2 => hn (superiorP_iff.2 ⟨prefersP_iff.1 h, h2⟩)
  refine ((not_eventually.1 h1).and_eventually h).mono fun T hT φ hφ => le_antisymm ?_ (hT.2 φ hφ)
  have := (weak_iff fun p _ => FromTheWorstUp.chanceOf_nonneg p).2 (never_iff_not_more.2 hT.1) φ hφ
  rwa [← valueP_places, ← valueP_places] at this

theorem apgProfile_eq_off {cap : W.Being → Prop} (S : Finset W.Being) (hS : ∀ s, ∀ b ∉ S, u s b = v s b) :
    ∀ s, ∀ b ∉ S, C.apgProfile cap u s b = C.apgProfile cap v s b := fun s b hb => by
  unfold apgProfile conductPart
  simp only [hS _ b hb]

def AsGood (C : Contract W) (u v : C.State → W.Being → ℝ) : Prop := PrefersP C u v ∧ PrefersP C v u

def SufferingAt (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ S, SuperiorP C (A (negS C l')) (A (negS C l)) → AsGood C (A (C.welfare l)) (A (C.welfare l'))

theorem sufferingAt_of_const {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {l : C.Law}
    (h : ∀ l' ∈ S, negS C l' = negS C l) : SufferingAt C A S l := fun l' hl' hs => by
  rw [h l' hl'] at hs
  exact (CoreOD.superiorP_irrefl _ hs).elim

theorem tie_of_excused_law {cap : W.Being → Prop} {l l' : C.Law} (S : Finset W.Being) (hS : ∀ s, ∀ b ∉ S, C.welfare l s b = C.welfare l' s b)
    (hl : l ∈ C.feasible) (hl' : l' ∈ JG C cap) (h : ExcusedV C (C.apgProfile cap) l l') : ExcusedV C (C.apgProfile cap) l' l :=
  tie_of_excused S (apgProfile_eq_off S hS) h fun hs => hl'.2 l hl hs

theorem sufferingAt_iff {cap : W.Being → Prop} (hfin : ∀ l ∈ JG C cap, ∀ l' ∈ JG C cap, ∃ S : Finset W.Being, ∀ s, ∀ b ∉ S, C.welfare l s b = C.welfare l' s b)
    {l : C.Law} (hl : l ∈ JG C cap) : SufferingAt C (C.apgProfile cap) (JG C cap) l ↔ SufferingTest C (C.apgProfile cap) (JG C cap) l := by
  refine forall₂_congr fun l' hl' => imp_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨S, hS⟩ := hfin l hl l' hl'
  exact tie_of_excused_law S hS hl.1 hl' h

theorem tie_of_excused_across {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {u : Family.Prof M} {l l' : L} (S : Θ → Finset W.Being)
    (hS : ∀ θ ∈ A, ∀ s, ∀ b ∉ S θ, u θ l s b = u θ l' s b) (h : Family.Pref A u l l') (hn : ¬ Family.Beats A u l l') : Family.Pref A u l' l :=
  fun θ hθ => tie_of_excused (S θ) (hS θ hθ) (h θ hθ) fun hs => hn ⟨h, θ, hθ, hs⟩

end Tie

section Each

variable {α Θ : Type*} {tests : Θ → List (α → Prop)} {A : Set Θ} {S : Set α} {l l' : α}

def FallsOnEach (tests : Θ → List (α → Prop)) (A : Set Θ) (S : Set α) (l : α) : Prop := ∀ θ ∈ A, ∃ l' ∈ S, Dom (tests θ) l l'

def keptOnEach (tests : Θ → List (α → Prop)) (A : Set Θ) (S : Set α) : Set α := {l | l ∈ S ∧ ¬ FallsOnEach tests A S l}

theorem falls_of_one_rival (hl' : l' ∈ S) (h : ∀ θ ∈ A, Dom (tests θ) l l') : FallsOnEach tests A S l := fun θ hθ => ⟨l', hl', h θ hθ⟩

theorem mem_keptOnEach : l ∈ keptOnEach tests A S ↔ ∃ θ ∈ A, l ∈ undom (tests θ) S := by
  simp only [keptOnEach, FallsOnEach, undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc
    refine h2 fun θ hθ => ?_
    by_contra hd
    exact hc ⟨θ, hθ, h1, fun b hb h => hd ⟨b, hb, h⟩⟩
  · rintro ⟨θ, hθ, h1, h2⟩
    exact ⟨h1, fun h => by obtain ⟨b, hb, hd⟩ := h θ hθ; exact h2 b hb hd⟩

theorem keptOnEach_eq_iUnion : keptOnEach tests A S = ⋃ θ ∈ A, undom (tests θ) S := by
  ext l
  rw [mem_keptOnEach]
  simp only [Set.mem_iUnion, exists_prop]

theorem keptOnEach_nonempty {n : ℕ} {tests : Θ → Fin n → α → Prop} (hS : S.Finite) (hne : S.Nonempty) (hA : A.Nonempty) :
    (keptOnEach (fun θ => List.ofFn (tests θ)) A S).Nonempty := by
  obtain ⟨θ, hθ⟩ := hA
  obtain ⟨l, hl⟩ := undom_nonempty (tests θ) hS hne
  exact ⟨l, mem_keptOnEach.2 ⟨θ, hθ, hl⟩⟩

theorem keptOnEach_single (θ : Θ) : keptOnEach tests {θ} S = undom (tests θ) S := by
  rw [keptOnEach_eq_iUnion, Set.biUnion_singleton]

theorem falls_across_only : ∃ t : Bool → Fin 2 → Bool → Prop,
    Dom (List.ofFn fun i l => ∀ θ, t θ i l) false true ∧ ¬ FallsOnEach (fun θ => List.ofFn (t θ)) Set.univ Set.univ false := by
  refine ⟨fun θ i l => if i = 0 then l = false ∧ θ = true else l = true, ⟨fun P hP hf => ?_, _, List.mem_ofFn.2 ⟨1, rfl⟩, by simp, by simp⟩, fun h => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    fin_cases i
    · exact absurd (hf false) (by simp)
    · exact absurd (hf false) (by simp)
  · obtain ⟨l', -, h1, P, hP, h2, h3⟩ := h true trivial
    have := h1 _ (List.mem_ofFn.2 ⟨0, rfl⟩) (by simp)
    have hl : l' = false := by simpa using this
    subst hl
    exact h3 h2

theorem keptOnEach_of_same {n : ℕ} {tests : Θ → Fin n → α → Prop} {t : Fin n → α → Prop} (hA : A.Nonempty)
    (h : ∀ θ ∈ A, ∀ i, ∀ a ∈ S, (tests θ i a ↔ t i a)) : keptOnEach (fun θ => List.ofFn (tests θ)) A S = undom (List.ofFn t) S := by
  ext l
  rw [mem_keptOnEach]
  constructor
  · rintro ⟨θ, hθ, hl⟩
    rwa [undom_congr (h θ hθ)] at hl
  · obtain ⟨θ, hθ⟩ := hA
    exact fun hl => ⟨θ, hθ, by rwa [undom_congr (h θ hθ)]⟩

end Each

section Protection

open BareOrderDoubt

variable {W : World} {C : Contract W} {Θ : Type*} {A : Set Θ} {p : Θ → C.State → ℝ} {F R : Θ → C.Law → Prop} {t : ℝ} {prot bare : C.Law}

def SufferingX (C : Contract W) (p : Θ → C.State → ℝ) (S : Set C.Law) (θ : Θ) (l : C.Law) : Prop :=
  ∀ l' ∈ S, SupX C {θ} p (negS C l') (negS C l) → WeakX C {θ} p (C.welfare l) (C.welfare l') ∧ WeakX C {θ} p (C.welfare l') (C.welfare l)

def FloorAcross (C : Contract W) (A : Set Θ) (p : Θ → C.State → ℝ) (t : ℝ) (l : C.Law) : Prop := ∀ θ ∈ A, FloorX C {θ} p t l

def printedX (C : Contract W) (A : Set Θ) (p : Θ → C.State → ℝ) (F R : Θ → C.Law → Prop) (t : ℝ) (S : Set C.Law) : Set C.Law :=
  keptOnEach (fun θ => [SufferingX C p S θ, F θ, R θ, FloorAcross C A p t]) A S

theorem mem_printedX {S : Set C.Law} {l : C.Law} : l ∈ printedX C A p F R t S ↔ ∃ θ ∈ A, l ∈ undom [SufferingX C p S θ, F θ, R θ, FloorAcross C A p t] S :=
  mem_keptOnEach

theorem stays_of {x y : C.Law} {θ : Θ} (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hs : ∀ s, 0 < p θ s → ∀ b, C.suffering x s b ≤ C.suffering y s b)
    (hF : F θ y → F θ x) (hR : R θ y → R θ x) (hf : FloorAcross C A p t y → FloorAcross C A p t x) : x ∈ printedX C A p F R t {y, x} := by
  have self : ∀ P : C.Law → Prop, P x → ¬ P x → False := fun _ h h' => h' h
  refine mem_printedX.2 ⟨θ, hθ, Or.inr rfl, fun m hm hd => ?_⟩
  obtain ⟨-, P, hP, h2, h3⟩ := hd
  rcases hm with rfl | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · refine h3 fun k hk hb => ?_
      rcases hk with rfl | hk
      · obtain ⟨-, θ', hθ', φ, hφ, hlt⟩ := hb
        obtain rfl := Finset.mem_singleton.1 hθ'
        obtain ⟨T, hT⟩ := hlt.exists
        exact absurd (val_le (w := negS C x) (w' := negS C k) hp (fun s h0 b => hφ.1 (neg_le_neg (hs s h0 b))) T) (not_le.2 hT)
      · rw [Set.mem_singleton_iff.1 hk] at hb; exact absurd hb (not_supX_self _)
    · exact h3 (hF h2)
    · exact h3 (hR h2)
    · exact h3 (hf h2)
  · rw [Set.mem_singleton_iff.1 hm] at h2
    exact self P h2 h3

theorem stays_beside {θ : Θ} (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hs : ∀ s, 0 < p θ s → ∀ b, C.suffering bare s b ≤ C.suffering prot s b)
    (hF : F θ prot → F θ bare) (hR : R θ prot → R θ bare)
    (hf : FloorAcross C A p t prot → FloorAcross C A p t bare) : bare ∈ printedX C A p F R t {prot, bare} :=
  stays_of hθ hp hs hF hR hf

end Protection

namespace Doubt

open BareOrderDoubt BareOrderDoubt.Model

noncomputable def gL (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 4 then 1 else gG l s b

noncomputable abbrev cL : Contract Checks.TwoOffices.world :=
  tab gL (dG 0) (fun l s b => by unfold gL gG; split_ifs <;> norm_num) fun l s b => by unfold dG; split_ifs <;> norm_num

theorem level : (∀ l, FloorAcross cL {true, false} pE 1 l) ∧ ∀ l t, FloorAcross cL {true, false} pE t l → t ≤ 1 := by
  refine ⟨fun l _ _ _ _ s _ b => ?_, fun l t h => ?_⟩
  · show 1 ≤ gL l s b - dG 0 l s b
    cases l <;> fin_cases s <;> fin_cases b <;> norm_num [gL, gG, dG]
  · have h1 : t ≤ gL l 0 4 - dG 0 l 0 4 := h true (Or.inl rfl) true (Finset.mem_singleton_self _) (0 : Fin 3) (by simp [pE]) (4 : Fin 5)
    simpa [gL, dG] using h1

theorem beside_only_printed : orderX cL {true, false} pE (fun _ => True) (fun _ => True) 1 {true, false} = {true} ∧
    printedX cL {true, false} pE (fun _ _ => True) (fun _ _ => True) 1 {true, false} = {true, false} := by
  have le : ∀ (s : Fin 3) (b : Fin 5), dG 0 true s b ≤ dG 0 false s b := fun s b => by
    have e : dG 0 true s b = 0 := by simp [dG]
    rw [e]; unfold dG; split_ifs <;> norm_num
  have h1 : 0 < pE true 0 := by simp [pE]
  refine ⟨?_, Set.Subset.antisymm (fun l hl => hl.1) ?_⟩
  · refine goods_alone (C := cL) (k := 8) (fun θ _ s => pE_nonneg θ s) (fun s b => le s b) ⟨true, by simp, (0 : Fin 3), h1, (0 : Fin 5), ?_⟩
      (fun s b h => ?_) ⟨true, by simp, (0 : Fin 3), h1, (0 : Fin 5), ?_, ?_⟩ trivial fun _ => trivial
    · show dG 0 true 0 0 < dG 0 false 0 0
      norm_num [dG]
    · change gL true s b - dG 0 true s b < gL false s b - dG 0 false s b at h
      show 8 ≤ gL true s b - dG 0 true s b
      fin_cases s <;> fin_cases b <;> first | (exfalso; norm_num [gL, gG, dG] at h; done) | norm_num [gL, gG, dG]
    · show gL false 0 0 - dG 0 false 0 0 < 8
      norm_num [gL, gG, dG]
    · show gL false 0 0 - dG 0 false 0 0 < gL true 0 0 - dG 0 true 0 0
      norm_num [gL, gG, dG]
  have st : ∀ s : Fin 3, 0 < pE false s → s = 1 := fun s hs => by
    by_contra h; simp [pE, h] at hs
  rintro l (rfl | hl)
  · have h2 : printedX cL {true, false} pE (fun _ _ => True) (fun _ _ => True) 1 {true, false} = printedX cL {true, false} pE (fun _ _ => True) (fun _ _ => True) 1 {false, true} := congrArg _ (Set.pair_comm true false)
    rw [h2]
    exact stays_of (C := cL) (x := true) (y := false) (θ := true) (Or.inl rfl) (pE_nonneg true) (fun s _ b => le s b) (fun _ => trivial) (fun _ => trivial) fun _ => level.1 true
  · rw [Set.mem_singleton_iff.1 hl]
    refine stays_beside (C := cL) (θ := false) (Or.inr rfl) (pE_nonneg false) (fun s h0 b => ?_) (fun _ => trivial) (fun _ => trivial) fun _ => level.1 false
    obtain rfl := st s h0
    show dG 0 false 1 b ≤ dG 0 true 1 b
    simp [dG]

end Doubt

section InContracts

variable {W : World} {L Θ : Type*}

def testsAt (M : Family W L Θ) (A : Set Θ) (cap : W.Being → Prop) (compt : ∀ θ, (M.C θ).State → W.Being → Prop) (t : ℝ) (θ : Θ) : Fin 4 → L → Prop :=
  ![fun l => SufferingAt (M.C θ) ((M.C θ).apgProfile cap) (M.law θ '' M.J A cap) (M.law θ l), fun l => StruckLift.FreedomTestS (M.C θ) (compt θ) (M.law θ l),
    fun l => AlikeReading.RightsTestR (M.C θ) ((M.C θ).apgProfile cap) (M.law θ l), M.FloorAll A t]

def printedOrder (M : Family W L Θ) (A : Set Θ) (cap : W.Being → Prop) (compt : ∀ θ, (M.C θ).State → W.Being → Prop) (t : ℝ) : Set L :=
  keptOnEach (fun θ => List.ofFn (testsAt M A cap compt t θ)) A (M.J A cap)

theorem printedOrder_nonempty {M : Family W L Θ} {A : Set Θ} {cap : W.Being → Prop} {compt : ∀ θ, (M.C θ).State → W.Being → Prop} {t : ℝ}
    (hF : M.F.Finite) (hne : M.F.Nonempty) (hA : A.Nonempty) : (printedOrder M A cap compt t).Nonempty :=
  keptOnEach_nonempty (hF.subset fun _ h => h.1) (Family.order_nonempty (A := A) (cap := cap) (Fr := fun _ => True) (Ri := fun _ => True) (Fl := fun _ => True) hF hne).1 hA

theorem printedOrder_single (C : Contract W) (cap : W.Being → Prop) (compt : C.State → W.Being → Prop) (t : ℝ)
    (hfin : ∀ l ∈ JG C cap, ∀ l' ∈ JG C cap, ∃ S : Finset W.Being, ∀ s, ∀ b ∉ S, C.welfare l s b = C.welfare l' s b) :
    printedOrder (Family.one C) Set.univ cap (fun _ => compt) t = orderGS C cap compt t := by
  have e : undom (List.ofFn (testsAt (Family.one C) Set.univ cap (fun _ => compt) t ())) (JG C cap) = orderGS C cap compt t := by
    refine undom_congr fun i l hl => ?_
    fin_cases i
    · show SufferingAt C (C.apgProfile cap) (id '' (Family.one C).J Set.univ cap) l ↔ _
      rw [Family.J_one C, Set.image_id]
      exact sufferingAt_iff hfin hl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨fun h => h () trivial, fun h _ _ => h⟩
  ext l
  unfold printedOrder
  rw [mem_keptOnEach, Family.J_one C, ← e]
  constructor
  · rintro ⟨⟨⟩, -, h⟩
    exact h
  · exact fun h => ⟨(), trivial, h⟩

end InContracts

namespace Excuse

open BareOrderDoubt BareOrderDoubt.Model
open Checks.TwoOffices (world)

noncomputable def g (θ l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l then 10 else if θ then 5 else 6) else 1

noncomputable def d (θ l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∧ l = true then (if θ then 4 else 5) else 0

noncomputable abbrev acc (θ : Bool) : Contract world :=
  tab (g θ) (d θ) (fun l s b => by unfold g; split_ifs <;> norm_num) fun l s b => by unfold d; split_ifs <;> norm_num

noncomputable abbrev fam : Family world Bool Bool := ⟨acc, fun _ => id, Set.univ⟩

theorem value_eq (θ : Bool) (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) : valueP (acc θ) T φ v = ∑ s : Fin 3, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem prefers {θ : Bool} {u v : Fin 3 → Fin 5 → ℝ} (h : ∀ s b, v s b ≤ u s b) : PrefersP (acc θ) u v := PrefersP.of_forall fun T φ hφ => by
  rw [value_eq, value_eq]
  exact sum_le_sum fun s _ => sum_le_sum fun b _ => hφ.1 (h s b)

theorem not_prefers {θ : Bool} {u v : Fin 3 → Fin 5 → ℝ} (h : ∑ s : Fin 3, ∑ b : Fin 5, u s b < ∑ s : Fin 3, ∑ b : Fin 5, v s b) : ¬ PrefersP (acc θ) u v := fun hp => by
  obtain ⟨T, hT⟩ := hp.exists
  have := hT id chooser_id
  rw [value_eq, value_eq] at this
  exact absurd this (not_le.2 h)

theorem superior {θ : Bool} {u v : Fin 3 → Fin 5 → ℝ} (h : ∀ s b, v s b ≤ u s b) (h' : ∑ s : Fin 3, ∑ b : Fin 5, v s b < ∑ s : Fin 3, ∑ b : Fin 5, u s b) :
    SuperiorP (acc θ) u v :=
  ⟨prefers h, id, chooser_id, Eventually.of_forall fun T => by rw [value_eq, value_eq]; exact h'⟩

theorem prof (θ : Bool) (u : Fin 3 → Fin 5 → ℝ) : (acc θ).apgProfile (fun _ => False) u = u := by rw [apgProfile_bot]

theorem better_true : PrefersP (acc true) ((acc true).welfare true) ((acc true).welfare false) := prefers fun s b => by
  show g true false s b - d true false s b ≤ g true true s b - d true true s b
  by_cases h : b = 0 <;> simp [g, d, h]; norm_num

theorem not_back_true : ¬ PrefersP (acc true) ((acc true).welfare false) ((acc true).welfare true) := not_prefers (by
  show ∑ s : Fin 3, ∑ b : Fin 5, (g true false s b - d true false s b) < ∑ s : Fin 3, ∑ b : Fin 5, (g true true s b - d true true s b)
  simp [g, d, Fin.sum_univ_five]; norm_num)

theorem not_true_false : ¬ PrefersP (acc false) ((acc false).welfare true) ((acc false).welfare false) := not_prefers (by
  show ∑ s : Fin 3, ∑ b : Fin 5, (g false true s b - d false true s b) < ∑ s : Fin 3, ∑ b : Fin 5, (g false false s b - d false false s b)
  simp [g, d, Fin.sum_univ_five]; norm_num)

theorem less_suffering (θ : Bool) : SuperiorP (acc θ) (negS (acc θ) false) (negS (acc θ) true) := superior
  (fun s b => by
    show -d θ true s b ≤ -d θ false s b
    unfold d; cases θ <;> by_cases h : b = 0 <;> simp [h])
  (by
    show ∑ s : Fin 3, ∑ b : Fin 5, -d θ true s b < ∑ s : Fin 3, ∑ b : Fin 5, -d θ false s b
    cases θ <;> simp [d])

theorem both_left : fam.J Set.univ (fun _ => False) = Set.univ := by
  refine Set.eq_univ_of_forall fun l => ⟨trivial, fun l' _ hb => ?_⟩
  have h1 : ∀ θ, PrefersP (acc θ) ((acc θ).welfare l') ((acc θ).welfare l) := fun θ => by
    have := hb.1 θ trivial
    unfold Family.welf at this
    rwa [apgProfile_bot, apgProfile_bot] at this
  cases l <;> cases l'
  · exact Family.Beats.irrefl hb
  · exact not_true_false (h1 false)
  · exact not_back_true (h1 true)
  · exact Family.Beats.irrefl hb

theorem older_excuse_differs (compt : Fin 3 → Fin 5 → Prop) :
    true ∉ printedOrder fam Set.univ (fun _ => False) (fun _ => compt) 0 ∧
      true ∈ keptOnEach (fun θ => List.ofFn fun i l => testsS (acc θ) ((acc θ).apgProfile fun _ => False) (fam.law θ '' fam.J Set.univ fun _ => False) compt 0 i (fam.law θ l))
        Set.univ (fam.J Set.univ fun _ => False) := by
  have free : ∀ θ l, StruckLift.FreedomTestS (acc θ) compt l := fun θ l => StruckLift.freedomTestS_of_free fun _ _ => trivial
  have rights : ∀ θ l, AlikeReading.RightsTestR (acc θ) ((acc θ).apgProfile fun _ => False) l := fun θ l => fun _ _ _ _ _ _ => Iff.rfl
  have floor : ∀ θ l, Floor (acc θ) 0 l := fun θ l s b => by
    show 0 ≤ g θ l s b - d θ l s b
    cases θ <;> cases l <;> by_cases h : b = 0 <;> simp [g, d, h] <;> norm_num
  have S : ∀ θ l, l ∈ fam.law θ '' fam.J Set.univ fun _ => False := fun θ l => ⟨l, by rw [both_left]; trivial, rfl⟩
  have ok : ∀ θ, SufferingAt (acc θ) ((acc θ).apgProfile fun _ => False) (fam.law θ '' fam.J Set.univ fun _ => False) false := fun θ l' _ h => by
    rw [prof, prof] at h
    cases l'
    · exact (CoreOD.superiorP_irrefl _ h).elim
    · exact (CoreOD.superiorP_irrefl _ (CoreOD.superiorP_trans h (less_suffering θ))).elim
  constructor
  · intro h
    refine h.2 fun θ _ => ⟨false, by rw [both_left]; trivial, fun P hP _ => ?_, _, List.mem_ofFn.2 ⟨0, rfl⟩, ok θ, fun hs => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
      fin_cases i
      · exact ok θ
      · exact free θ _
      · exact rights θ _
      · exact fun θ' _ => floor θ' _
    · have h2 := hs false (S θ false) (by rw [prof, prof]; exact less_suffering θ)
      unfold AsGood at h2
      rw [prof, prof] at h2
      cases θ
      · exact not_true_false h2.1
      · exact not_back_true h2.2
  · refine mem_keptOnEach.2 ⟨true, trivial, by rw [both_left]; trivial, fun l' _ hd => ?_⟩
    obtain ⟨-, P, hP, -, h3⟩ := hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    fin_cases i
    · refine h3 fun k _ hk => ?_
      show PrefersP (acc true) ((acc true).apgProfile (fun _ => False) ((acc true).welfare true)) ((acc true).apgProfile (fun _ => False) ((acc true).welfare k))
      rw [prof, prof]
      cases k
      · exact better_true
      · exact PrefersP.of_forall fun _ _ _ => le_rfl
    · exact h3 (free true _)
    · exact h3 (rights true _)
    · exact h3 (floor true _)

end Excuse

namespace Example

open Checks.TwoOffices (world)

def w (θ : Bool) (l : Option Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then -2 else if l = some θ then 1 else if b = 0 then (if l = none then -1 else -2) else if b = 1 then 10 else 1

noncomputable abbrev acc (θ : Bool) : Contract world := SmallTable.mk (w θ)

noncomputable abbrev fam : Family world (Option Bool) Bool := ⟨acc, fun _ => id, Set.univ⟩

theorem value_id (θ : Bool) (l : Option Bool) (T : ℕ) : (acc θ).valueP T id (w θ l) = if l = some θ then 6 else if l = none then 27 else 24 := by
  rw [SmallTable.valueP_eq]
  by_cases h : l = some θ
  · simp [w, h, Fin.sum_univ_five]; norm_num
  · by_cases h' : l = none <;> simp only [w, h, h', ite_true, ite_false, Fin.sum_univ_five] <;> norm_num

theorem prof (θ : Bool) (u : Fin 3 → Fin 5 → ℝ) : (acc θ).apgProfile (fun _ => False) u = u := by rw [apgProfile_bot]

theorem welf_eq (θ : Bool) (l : Option Bool) : fam.welf (fun _ => False) θ l = w θ l := prof θ _

theorem not_pref {θ : Bool} {l' : Option Bool} (h : l' ≠ some θ) : ¬ PrefersP (acc θ) (w θ (some θ)) (w θ l') := fun hp => by
  obtain ⟨T, hT⟩ := hp.exists
  have := hT id chooser_id
  rw [value_id, value_id, ite_eq_right h, ite_eq_left rfl] at this
  split_ifs at this <;> norm_num at this

theorem all_left : fam.J Set.univ (fun _ => False) = Set.univ := by
  refine Set.eq_univ_of_forall fun l => ⟨trivial, fun l' _ hb => ?_⟩
  have hp : ∀ θ, PrefersP (acc θ) (w θ l') (w θ l) := fun θ => by
    have := hb.1 θ trivial
    rwa [welf_eq, welf_eq] at this
  rcases l' with _ | θ
  ·
    rcases l with _ | θ
    · exact Family.Beats.irrefl hb
    · obtain ⟨T, hT⟩ := (hp θ).exists
      have := hT _ (chooser_min 1)
      rw [SmallTable.valueP_eq, SmallTable.valueP_eq] at this
      simp [w, Fin.sum_univ_five] at this
      norm_num at this
  · by_cases h : l = some θ
    · subst h; exact Family.Beats.irrefl hb
    · exact not_pref h (hp θ)

theorem negS_acc (θ : Bool) (l : Option Bool) : negS (acc θ) l = fun s b => min (w θ l s b) 0 := SmallTable.negS_eq l

theorem least (θ : Bool) (l' : Option Bool) : ¬ SuperiorP (acc θ) (negS (acc θ) l') (negS (acc θ) (some θ)) := fun h => by
  obtain ⟨-, φ, hφ, hT⟩ := h
  obtain ⟨T, hT⟩ := hT.exists
  rw [negS_acc, negS_acc, SmallTable.valueP_eq, SmallTable.valueP_eq] at hT
  refine absurd (sum_le_sum fun s _ => sum_le_sum fun b _ => hφ.1 ?_) (not_le.2 hT)
  fin_cases b <;> simp [w]

theorem more (θ : Bool) : SuperiorP (acc θ) (negS (acc θ) (some θ)) (negS (acc θ) none) := by
  rw [negS_acc, negS_acc]
  refine ⟨PrefersP.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    refine sum_le_sum fun s _ => sum_le_sum fun b _ => hφ.1 ?_
    fin_cases b <;> simp [w]
  · rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    simp [w, Fin.sum_univ_five]

theorem level : (∀ l, fam.FloorAll Set.univ (-2) l) ∧ ∀ l t, fam.FloorAll Set.univ t l → t ≤ -2 := by
  refine ⟨fun l θ _ s b => ?_, fun l t h => ?_⟩
  · show -2 ≤ w θ l s b
    unfold w; split_ifs <;> norm_num
  · have h1 : t ≤ w true l 0 4 := h true trivial (0 : Fin 3) (4 : Fin 5)
    simpa [w] using h1

theorem falls_as_printed_only (compt : Fin 3 → Fin 5 → Prop) :
    none ∉ printedOrder fam Set.univ (fun _ => False) (fun _ => compt) (-2) ∧
      none ∈ fam.order Set.univ (fun _ => False) (fam.FreedomAll Set.univ fun _ => compt) (fam.RightsAll Set.univ fun _ => False) (fam.FloorAll Set.univ (-2)) := by
  have hA : ∀ θ, (acc θ).apgProfile (fun _ => False) = id := fun θ => funext apgProfile_bot
  have free : ∀ θ l, StruckLift.FreedomTestS (acc θ) compt l := fun θ l => StruckLift.freedomTestS_of_free fun _ _ => trivial
  have rights : ∀ θ l, AlikeReading.RightsTestR (acc θ) id l := fun θ l => SmallTable.rights l
  have S : ∀ θ l, l ∈ fam.law θ '' fam.J Set.univ fun _ => False := fun θ l => ⟨l, by rw [all_left]; trivial, rfl⟩
  have ok : ∀ θ, SufferingAt (acc θ) ((acc θ).apgProfile fun _ => False) (fam.law θ '' fam.J Set.univ fun _ => False) (some θ) := fun θ l' _ h => by
    rw [prof, prof] at h
    exact (least θ l' h).elim
  constructor
  · intro h
    refine h.2 fun θ _ => ⟨some θ, by rw [all_left]; trivial, fun P hP _ => ?_, _, List.mem_ofFn.2 ⟨0, rfl⟩, ok θ, fun hs => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
      fin_cases i
      · exact ok θ
      · exact free θ _
      · show AlikeReading.RightsTestR (acc θ) ((acc θ).apgProfile fun _ => False) (some θ)
        rw [hA]; exact rights θ _
      · exact level.1 _
    · have h2 := hs (some θ) (S θ _) (by rw [prof, prof]; exact more θ)
      unfold AsGood at h2
      rw [prof, prof] at h2
      exact not_pref (l' := none) (by simp) h2.2
  · refine ⟨by rw [all_left]; trivial, fun l' _ hd => ?_⟩
    obtain ⟨-, P, hP, h2, h3⟩ := hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    fin_cases i
    · refine h3 fun k _ hb => ?_
      rcases k with _ | θ
      · exact (Family.Beats.irrefl hb).elim
      · have h4 := hb.1 (!θ) trivial
        unfold Family.suff at h4
        rw [prof, prof] at h4
        change PrefersP (acc !θ) (negS (acc !θ) (some θ)) (negS (acc !θ) none) at h4
        rw [negS_acc, negS_acc] at h4
        obtain ⟨T, hT⟩ := h4.exists
        have h5 := hT id chooser_id
        rw [SmallTable.valueP_eq, SmallTable.valueP_eq] at h5
        cases θ <;> simp [w, Fin.sum_univ_five] at h5
    · exact h3 fun θ _ => free θ _
    · refine h3 fun θ _ => ?_
      show AlikeReading.RightsTestR (acc θ) ((acc θ).apgProfile fun _ => False) none
      rw [hA]; exact rights θ _
    · exact h3 (level.1 _)

end Example

end Lex.VeilAsPrinted
