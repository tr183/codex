import Lex.Majority

open Finset

namespace Lex.FoundationAxioms

section Lotteries

variable {n : ℕ}

theorem sum_update_mul (p x : Fin n → ℝ) (φ : ℝ → ℝ) (i : Fin n) (a b : ℝ) :
    ∑ j, Function.update p i a j * φ (Function.update x i b j) =
      ∑ j, p j * φ (x j) - p i * φ (x i) + a * φ b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  simp only [Function.update_self]
  ring

noncomputable def spreadP (p : Fin n → ℝ) (i : Fin n) (d e : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (Function.update p i (p i * (e / (d + e)))) (p i * (d / (d + e)))

def spreadX (x : Fin n → ℝ) (i : Fin n) (d e : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (Function.update x i (x i - d)) (x i + e)

theorem sum_spread (p x : Fin n → ℝ) (φ : ℝ → ℝ) (i : Fin n) (d e : ℝ) :
    ∑ j, spreadP p i d e j * φ (spreadX x i d e j) =
      ∑ j, p j * φ (x j) - p i * φ (x i) +
        (p i * (e / (d + e)) * φ (x i - d) + p i * (d / (d + e)) * φ (x i + e)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [spreadP, spreadX, Fin.snoc_castSucc, Fin.snoc_last]
  rw [sum_update_mul]
  ring

theorem spread_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (i : Fin n) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∀ j, 0 ≤ spreadP p i d e j := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [spreadP, Fin.snoc_last]
    exact mul_nonneg (hp i) (div_nonneg hd.le (by linarith))
  · simp only [spreadP, Fin.snoc_castSucc, Function.update_apply]
    split_ifs with h
    · exact mul_nonneg (hp i) (div_nonneg he.le (by linarith))
    · exact hp k

theorem spread_total (p : Fin n → ℝ) (i : Fin n) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∑ j, spreadP p i d e j = ∑ j, p j := by
  have h := sum_spread p (fun _ => (0 : ℝ)) (fun _ => 1) i d e
  simp only [mul_one] at h
  rw [h]
  have : d + e ≠ 0 := by linarith
  field_simp
  ring

theorem spread_mean (p x : Fin n → ℝ) (i : Fin n) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∑ j, spreadP p i d e j * spreadX x i d e j = ∑ j, p j * x j := by
  have h := sum_spread p x id i d e
  simp only [id] at h
  rw [h]
  have : d + e ≠ 0 := by linarith
  field_simp
  ring

def ShiftMonotone (φ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (p x : Fin n → ℝ), (∀ j, 0 ≤ p j) → ∑ j, p j = 1 → ∀ (i : Fin n) (d : ℝ), 0 ≤ d →
    ∑ j, p j * φ (x j) ≤ ∑ j, p j * φ (Function.update x i (x i + d) j)

def SpreadAverse (φ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (p x : Fin n → ℝ), (∀ j, 0 ≤ p j) → ∑ j, p j = 1 → ∀ (i : Fin n) (d e : ℝ), 0 < d → 0 < e →
    ∑ j, spreadP p i d e j * φ (spreadX x i d e j) ≤ ∑ j, p j * φ (x j)

theorem shiftMonotone_iff (φ : ℝ → ℝ) : ShiftMonotone φ ↔ Monotone φ := by
  constructor
  · intro h a b hab
    have := h 1 (fun _ => 1) (fun _ => a) (fun _ => zero_le_one) (by simp) 0 (b - a) (by linarith)
    simpa using this
  · intro hm n p x hp _ i d hd
    have h := sum_update_mul p x φ i (p i) (x i + d)
    rw [Function.update_eq_self] at h
    rw [h]
    have : p i * φ (x i) ≤ p i * φ (x i + d) := mul_le_mul_of_nonneg_left (hm (by linarith)) (hp i)
    linarith

theorem two_point_of_spreadAverse {φ : ℝ → ℝ} (h : SpreadAverse φ) (z : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    e / (d + e) * φ (z - d) + d / (d + e) * φ (z + e) ≤ φ z := by
  have h1 := h 1 (fun _ => 1) (fun _ => z) (fun _ => zero_le_one) (by simp) 0 d e hd he
  rw [sum_spread] at h1
  simp only [Fin.sum_univ_one, one_mul] at h1
  linarith

theorem spreadAverse_iff (φ : ℝ → ℝ) : SpreadAverse φ ↔ ConcaveOn ℝ Set.univ φ := by
  constructor
  · intro h
    have key : ∀ x y a b : ℝ, x < y → 0 < a → 0 < b → a + b = 1 → a * φ x + b * φ y ≤ φ (a * x + b * y) := by
      intro x y a b hxy ha hb hab
      have hd : 0 < b * (y - x) := mul_pos hb (by linarith)
      have he : 0 < a * (y - x) := mul_pos ha (by linarith)
      have h2 := two_point_of_spreadAverse h (a * x + b * y) hd he
      have hs : b * (y - x) + a * (y - x) = y - x := by linear_combination (y - x) * hab
      have hyx : y - x ≠ 0 := by linarith
      have e1 : a * (y - x) / (b * (y - x) + a * (y - x)) = a := by rw [hs]; field_simp
      have e2 : b * (y - x) / (b * (y - x) + a * (y - x)) = b := by rw [hs]; field_simp
      have e3 : a * x + b * y - b * (y - x) = x := by linear_combination x * hab
      have e4 : a * x + b * y + a * (y - x) = y := by linear_combination y * hab
      rw [e1, e2, e3, e4] at h2
      exact h2
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb'
    · have : a = 1 := by linarith
      subst this; simp
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact key x y a b hxy ha' hb' hab
    · rw [← add_mul, ← add_mul, hab]; simp
    · have := key y x b a hxy hb' ha' (by linarith)
      rwa [add_comm (b * φ y), add_comm (b * y)] at this
  · intro hc n p x hp _ i d e hd he
    rw [sum_spread]
    have hde : d + e ≠ 0 := by linarith
    have hα : 0 ≤ e / (d + e) := div_nonneg he.le (by linarith)
    have hβ : 0 ≤ d / (d + e) := div_nonneg hd.le (by linarith)
    have hαβ : e / (d + e) + d / (d + e) = 1 := by field_simp; ring
    have hj := hc.2 (Set.mem_univ (x i - d)) (Set.mem_univ (x i + e)) hα hβ hαβ
    simp only [smul_eq_mul] at hj
    have hmid : e / (d + e) * (x i - d) + d / (d + e) * (x i + e) = x i := by field_simp; ring
    rw [hmid] at hj
    have := mul_le_mul_of_nonneg_left hj (hp i)
    nlinarith

theorem chooser_iff_axioms (φ : ℝ → ℝ) : Chooser φ ↔ ShiftMonotone φ ∧ SpreadAverse φ := by
  rw [shiftMonotone_iff, spreadAverse_iff]
  rfl

theorem expect_le_mean {φ : ℝ → ℝ} (hφ : Chooser φ) (p x : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) :
    ∑ j, p j * φ (x j) ≤ φ (∑ j, p j * x j) := by
  have := hφ.2.le_map_sum (t := Finset.univ) (w := p) (p := x) (fun j _ => hp j) h1 (fun j _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

end Lotteries

section Step6

variable {W : World} {C : Contract W}

open Classical in

noncomputable def ballots (C : Contract W) (V : Finset W.Being) (l l' : C.Law) : Majority.Profile V :=
  fun i => SignType.sign (C.expWelfare l i.1 - C.expWelfare l' i.1)

open Classical in
theorem count_ballots_one (V : Finset W.Being) (l l' : C.Law) :
    Majority.count (ballots C V l l') 1 = (V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card := by
  unfold Majority.count ballots
  rw [← Contract.card_filter_univ_coe V (fun b => C.expWelfare l' b < C.expWelfare l b)]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [sign_eq_one_iff, sub_pos]

open Classical in
theorem count_ballots_neg_one (V : Finset W.Being) (l l' : C.Law) :
    Majority.count (ballots C V l l') (-1) = (V.filter fun b => C.expWelfare l b < C.expWelfare l' b).card := by
  unfold Majority.count ballots
  rw [← Contract.card_filter_univ_coe V (fun b => C.expWelfare l b < C.expWelfare l' b)]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [sign_eq_neg_one_iff, sub_neg]

theorem step6_sign_eq_majority {V : Finset W.Being} {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0)
    (l l' : C.Law) :
    SignType.sign (Contract.margin C V l l') = Majority.majority (ballots C V l l') := by
  classical
  rw [Contract.margin_eq_count hV, Majority.majority, Majority.margin_eq, count_ballots_one, count_ballots_neg_one]
  set A := (V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card
  set B := (V.filter fun b => C.expWelfare l b < C.expWelfare l' b).card
  rcases lt_trichotomy A B with h | h | h
  · have h1' : (A : ℝ) < B := by exact_mod_cast h
    have h2' : (A : ℤ) < B := by exact_mod_cast h
    have h1 : ((A : ℝ) - B) < 0 := by linarith
    have h2 : ((A : ℤ) - B) < 0 := by linarith
    rw [sign_neg (mul_neg_of_pos_of_neg hw0 h1), sign_neg h2]
  · rw [h]; simp
  · have h1' : (B : ℝ) < A := by exact_mod_cast h
    have h2' : (B : ℤ) < A := by exact_mod_cast h
    have h1 : 0 < ((A : ℝ) - B) := by linarith
    have h2 : 0 < ((A : ℤ) - B) := by linarith
    rw [sign_pos (mul_pos hw0 h1), sign_pos h2]

theorem may_step6 {V : Finset W.Being} {D : Majority.Rule V}
    (hD : Majority.Anonymous D ∧ Majority.Neutral D ∧ Majority.PositivelyResponsive D)
    {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0) (l l' : C.Law) :
    D (ballots C V l l') = SignType.sign (Contract.margin C V l l') := by
  rw [Majority.may.1 hD, step6_sign_eq_majority hw0 hV]

theorem unbeaten_iff_may {V : Finset W.Being} {D : Majority.Rule V}
    (hD : Majority.Anonymous D ∧ Majority.Neutral D ∧ Majority.PositivelyResponsive D)
    {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0) (S : Set C.Law) (l : C.Law) :
    Contract.Unbeaten C V S l ↔ ∀ l' ∈ S, D (ballots C V l' l) ≠ 1 := by
  unfold Contract.Unbeaten
  refine forall₂_congr fun l' _ => ?_
  rw [may_step6 hD hw0 hV, Ne, sign_eq_one_iff]

end Step6

section FairDraw

variable {G : Type*} [Group G] {α : Type*} [MulAction G α] {S : Type*} [MulAction G S]

theorem symmetric_pick_fixed (f : S → α) (hf : ∀ (g : G) (s : S), f (g • s) = g • f s) {s : S} {g : G}
    (hs : g • s = s) : g • f s = f s := by
  rw [← hf, hs]

theorem no_symmetric_pick (f : S → α) (hf : ∀ (g : G) (s : S), f (g • s) = g • f s) {s : S} {g : G}
    (hmove : g • f s ≠ f s) : g • s ≠ s :=
  fun hs => hmove (symmetric_pick_fixed f hf hs)

theorem subsingleton_of_symmetric_pick [MulAction.IsPretransitive G α] (f : S → α)
    (hf : ∀ (g : G) (s : S), f (g • s) = g • f s) {s : S} (hsym : ∀ g : G, g • s = s) : Subsingleton α := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (f s) a
  obtain ⟨g', hg'⟩ := MulAction.exists_smul_eq G (f s) b
  rw [← hg, ← hg', symmetric_pick_fixed f hf (hsym g), symmetric_pick_fixed f hf (hsym g')]

theorem symmetric_draw_const [MulAction.IsPretransitive G α] (μ : S → α → ℝ)
    (hμ : ∀ (g : G) (s : S) (a : α), μ (g • s) (g • a) = μ s a) {s : S} (hsym : ∀ g : G, g • s = s) (a b : α) :
    μ s a = μ s b := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a b
  rw [← hg, ← hμ g s a, hsym g]

theorem symmetric_draw_uniform [MulAction.IsPretransitive G α] [Fintype α] (μ : S → α → ℝ)
    (hμ : ∀ (g : G) (s : S) (a : α), μ (g • s) (g • a) = μ s a) {s : S} (hsym : ∀ g : G, g • s = s)
    (hsum : ∑ a, μ s a = 1) (a : α) : μ s a = 1 / Fintype.card α := by
  have hc : ∀ b, μ s b = μ s a := fun b => symmetric_draw_const μ hμ hsym b a
  rw [Finset.sum_congr rfl fun b _ => hc b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (Fintype.card α : ℝ) ≠ 0 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
    exact_mod_cast this.ne'
  field_simp
  linarith

theorem fair_draw_perm {β : Type*} [Fintype β] [DecidableEq β] (ν : β → ℝ)
    (hν : ∀ (σ : Equiv.Perm β) (b : β), ν (σ b) = ν b) (hsum : ∑ b, ν b = 1) (b : β) :
    ν b = 1 / Fintype.card β := by
  have hc : ∀ b', ν b' = ν b := fun b' => by
    have := hν (Equiv.swap b b') b
    rwa [Equiv.swap_apply_left] at this
  rw [Finset.sum_congr rfl fun b' _ => hc b', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (Fintype.card β : ℝ) ≠ 0 := by
    have : 0 < Fintype.card β := Fintype.card_pos_iff.2 ⟨b⟩
    exact_mod_cast this.ne'
  field_simp
  linarith

theorem no_fixed_recipient {β : Type*} [DecidableEq β] {b b' : β} (hne : b ≠ b') :
    ¬ ∀ σ : Equiv.Perm β, σ b = b := by
  intro h
  have := h (Equiv.swap b b')
  rw [Equiv.swap_apply_left] at this
  exact hne this.symm

end FairDraw

end Lex.FoundationAxioms
