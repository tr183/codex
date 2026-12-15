import Mathlib

namespace Lex.NetSize

open Finset

def SinglePeaked (S : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x < y → y ≤ p → u x < u y) ∧
  (∀ x ∈ S, ∀ y ∈ S, p ≤ x → x < y → u y < u x)

variable {ι : Type*} [Fintype ι]

set_option linter.unusedSectionVars false

def Dominates (u : ι → ℝ → ℝ) (y x : ℝ) : Prop :=
  (∀ i, u i x ≤ u i y) ∧ ∃ i, u i x < u i y

theorem dominated_below {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ} (hsp : ∀ i, SinglePeaked S (u i) (p i))
    {lo : ι} (hlo : ∀ i, p lo ≤ p i) (hlS : p lo ∈ S) {x : ℝ} (hx : x ∈ S) (hxl : x < p lo) :
    Dominates u (p lo) x :=
  ⟨fun i => le_of_lt ((hsp i).1 x hx (p lo) hlS hxl (hlo i)), lo, (hsp lo).1 x hx _ hlS hxl le_rfl⟩

theorem dominated_above {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ} (hsp : ∀ i, SinglePeaked S (u i) (p i))
    {hi : ι} (hhi : ∀ i, p i ≤ p hi) (hhS : p hi ∈ S) {x : ℝ} (hx : x ∈ S) (hxh : p hi < x) :
    Dominates u (p hi) x :=
  ⟨fun i => le_of_lt ((hsp i).2 (p hi) hhS x hx (hhi i) hxh), hi, (hsp hi).2 _ hhS x hx le_rfl hxh⟩

theorem undominated_between {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ} (hsp : ∀ i, SinglePeaked S (u i) (p i))
    {lo hi : ι} {x : ℝ} (hx : x ∈ S) (h1 : p lo ≤ x) (h2 : x ≤ p hi) :
    ¬ ∃ y ∈ S, Dominates u y x := by
  rintro ⟨y, hy, hall, j, hj⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact absurd (hall hi) (not_le.2 ((hsp hi).1 y hy x hx hyx h2))
  · exact lt_irrefl _ hj
  · exact absurd (hall lo) (not_le.2 ((hsp lo).2 x hx y hy h1 hxy))

theorem pareto_iff {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ} (hsp : ∀ i, SinglePeaked S (u i) (p i))
    {lo hi : ι} (hlo : ∀ i, p lo ≤ p i) (hhi : ∀ i, p i ≤ p hi) (hlS : p lo ∈ S) (hhS : p hi ∈ S)
    {x : ℝ} (hx : x ∈ S) : (¬ ∃ y ∈ S, Dominates u y x) ↔ p lo ≤ x ∧ x ≤ p hi := by
  constructor
  · intro h
    refine ⟨not_lt.1 fun hxl => h ⟨_, hlS, dominated_below hsp hlo hlS hx hxl⟩,
      not_lt.1 fun hxh => h ⟨_, hhS, dominated_above hsp hhi hhS hx hxh⟩⟩
  · rintro ⟨h1, h2⟩; exact undominated_between hsp hx h1 h2

def prof (u : ι → ℝ → ℝ) (x : ℝ) : ι → ℝ := fun i => u i x

def Superior (F : Set ((ι → ℝ) → ℝ)) (u : ι → ℝ → ℝ) (y x : ℝ) : Prop :=
  (∀ W ∈ F, W (prof u x) ≤ W (prof u y)) ∧ ∃ W ∈ F, W (prof u x) < W (prof u y)

def Justified (F : Set ((ι → ℝ) → ℝ)) (u : ι → ℝ → ℝ) (S : Set ℝ) (x : ℝ) : Prop :=
  x ∈ S ∧ ¬ ∃ y ∈ S, Superior F u y x

def ParetoMono (W : (ι → ℝ) → ℝ) : Prop :=
  ∀ a b : ι → ℝ, (∀ i, a i ≤ b i) → (∃ i, a i < b i) → W a < W b

theorem superior_of_dominates {F : Set ((ι → ℝ) → ℝ)} (hF : ∀ W ∈ F, ParetoMono W) (hne : F.Nonempty)
    {u : ι → ℝ → ℝ} {x y : ℝ} (h : Dominates u y x) : Superior F u y x := by
  obtain ⟨W0, hW0⟩ := hne
  exact ⟨fun W hW => le_of_lt (hF W hW _ _ h.1 h.2), W0, hW0, hF W0 hW0 _ _ h.1 h.2⟩

theorem justified_iff {F : Set ((ι → ℝ) → ℝ)} (hF : ∀ W ∈ F, ParetoMono W)
    {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ} (hsp : ∀ i, SinglePeaked S (u i) (p i))
    {lo hi : ι} (hlo : ∀ i, p lo ≤ p i) (hhi : ∀ i, p i ≤ p hi) (hlS : p lo ∈ S) (hhS : p hi ∈ S)
    {Wlo Whi : (ι → ℝ) → ℝ} (hWlo : Wlo ∈ F) (hWhi : Whi ∈ F)
    (hslo : SinglePeaked S (fun x => Wlo (prof u x)) (p lo))
    (hshi : SinglePeaked S (fun x => Whi (prof u x)) (p hi))
    {x : ℝ} (hx : x ∈ S) : Justified F u S x ↔ p lo ≤ x ∧ x ≤ p hi := by
  constructor
  · rintro ⟨-, hj⟩
    refine (pareto_iff hsp hlo hhi hlS hhS hx).1 ?_
    rintro ⟨y, hy, hd⟩
    exact hj ⟨y, hy, superior_of_dominates hF ⟨Wlo, hWlo⟩ hd⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, hall, W, -, hW⟩
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact absurd (hall Whi hWhi) (not_le.2 (hshi.1 y hy x hx hyx h2))
    · exact lt_irrefl _ hW
    · exact absurd (hall Wlo hWlo) (not_le.2 (hslo.2 x hx y hy h1 hxy))

open Classical in

noncomputable def margin (w : ι → ℝ) (u : ι → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∑ i ∈ univ.filter (fun i => u i y < u i x), w i) - ∑ i ∈ univ.filter (fun i => u i x < u i y), w i

open Classical in

theorem margin_pos_of_set {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {u : ι → ℝ → ℝ} {c y : ℝ} (A : Finset ι)
    (hA : ∀ i ∈ A, u i y < u i c) (hmaj : ∑ i, w i < 2 * ∑ i ∈ A, w i) : 0 < margin w u c y := by
  unfold margin
  have hsub1 : A ⊆ univ.filter (fun i => u i y < u i c) := fun i hi => by simp [hA i hi]
  have hsub2 : univ.filter (fun i => u i c < u i y) ⊆ univ \ A := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_sdiff, mem_univ, true_and]
    exact fun hiA => lt_asymm hi (hA i hiA)
  have e1 : ∑ i ∈ A, w i ≤ ∑ i ∈ univ.filter (fun i => u i y < u i c), w i :=
    sum_le_sum_of_subset_of_nonneg hsub1 (fun i _ _ => hw i)
  have e2 : ∑ i ∈ univ.filter (fun i => u i c < u i y), w i ≤ ∑ i ∈ univ \ A, w i :=
    sum_le_sum_of_subset_of_nonneg hsub2 (fun i _ _ => hw i)
  have e3 : ∑ i ∈ univ \ A, w i + ∑ i ∈ A, w i = ∑ i, w i := sum_sdiff (subset_univ A)
  linarith

open Classical in

theorem median_beats {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ}
    (hsp : ∀ i, SinglePeaked S (u i) (p i)) {c : ℝ} (hc : c ∈ S)
    (hleft : ∑ i, w i < 2 * ∑ i ∈ univ.filter (fun i => p i ≤ c), w i)
    (hright : ∑ i, w i < 2 * ∑ i ∈ univ.filter (fun i => c ≤ p i), w i)
    {y : ℝ} (hy : y ∈ S) (hyc : y ≠ c) : 0 < margin w u c y := by
  rcases lt_or_gt_of_ne hyc with hlt | hgt
  · refine margin_pos_of_set hw _ (fun i hi => ?_) hright
    simp only [mem_filter, mem_univ, true_and] at hi
    exact (hsp i).1 y hy c hc hlt hi
  · refine margin_pos_of_set hw _ (fun i hi => ?_) hleft
    simp only [mem_filter, mem_univ, true_and] at hi
    exact (hsp i).2 c hc y hy hi hgt

open Classical in

theorem selected_condorcet {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Set ℝ} {u : ι → ℝ → ℝ} {p : ι → ℝ}
    (hsp : ∀ i, SinglePeaked S (u i) (p i)) {lo hi m : ℝ} (hsub : Set.Icc lo hi ⊆ S) (hlh : lo ≤ hi)
    (hmh : m ≤ hi)
    (hleft : ∑ i, w i < 2 * ∑ i ∈ univ.filter (fun i => p i ≤ m), w i)
    (hright : ∑ i, w i < 2 * ∑ i ∈ univ.filter (fun i => m ≤ p i), w i)
    {y : ℝ} (hy : y ∈ Set.Icc lo hi) (hyc : y ≠ max lo m) : 0 < margin w u (max lo m) y := by
  have hcI : max lo m ∈ Set.Icc lo hi := ⟨le_max_left _ _, max_le hlh hmh⟩
  rcases lt_or_gt_of_ne hyc with hlt | hgt
  ·
    have hm : max lo m = m := by
      rcases le_total lo m with h | h
      · exact max_eq_right h
      · exact absurd (lt_of_lt_of_le hlt (le_of_eq (max_eq_left h))) (not_lt.2 hy.1)
    rw [hm] at hlt ⊢
    refine margin_pos_of_set hw _ (fun i hi' => ?_) hright
    simp only [mem_filter, mem_univ, true_and] at hi'
    exact (hsp i).1 y (hsub hy) m (hm ▸ hsub hcI) hlt hi'
  · refine margin_pos_of_set hw _ (fun i hi' => ?_) hleft
    simp only [mem_filter, mem_univ, true_and] at hi'
    exact (hsp i).2 _ (hsub hcI) y (hsub hy) (le_trans hi' (le_max_right _ _)) hgt

theorem maxlot_point {κ : Type*} [DecidableEq κ] (A : Finset κ) (M : κ → κ → ℝ) (hM : ∀ a b, M a b = - M b a)
    (q : κ → ℝ) (hq : ∀ a, 0 ≤ q a) {c : κ} (hcA : c ∈ A) (hcw : ∀ b ∈ A, b ≠ c → 0 < M c b)
    (hmax : 0 ≤ ∑ a ∈ A, q a * M a c) : ∀ a ∈ A, a ≠ c → q a = 0 := by
  have hnp : ∀ a ∈ A, q a * M a c ≤ 0 := by
    intro a ha
    by_cases hac : a = c
    · subst hac; have : M a a = 0 := by have := hM a a; linarith
      simp [this]
    · have : M a c < 0 := by rw [hM]; linarith [hcw a ha hac]
      exact mul_nonpos_of_nonneg_of_nonpos (hq a) this.le
  have hz : ∑ a ∈ A, q a * M a c = 0 := le_antisymm (sum_nonpos hnp) hmax
  intro a ha hac
  have h0 := (sum_eq_zero_iff_of_nonpos hnp).1 hz a ha
  have hneg : M a c < 0 := by rw [hM]; linarith [hcw a ha hac]
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · exact absurd h hneg.ne

noncomputable def uM (X a t : ℝ) : ℝ := (1 - t) ^ 2 * a / 2 + t * (1 - t) * X

theorem uM_sub (X a x y : ℝ) : uM X a y - uM X a x = (y - x) * ((X - a) - (X - a / 2) * (x + y)) := by
  unfold uM; ring

theorem uM_mono_a (X t : ℝ) {a a' : ℝ} (h : a ≤ a') : uM X a t ≤ uM X a' t := by
  have : uM X a' t - uM X a t = (1 - t) ^ 2 * (a' - a) / 2 := by unfold uM; ring
  nlinarith [sq_nonneg (1 - t)]

noncomputable def peakM (X a : ℝ) : ℝ := if a ≤ X then (X - a) / (2 * X - a) else 0

theorem peakM_mem {X a : ℝ} (hX : 0 < X) (ha : 0 ≤ a) : peakM X a ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  unfold peakM
  split_ifs with h
  · have hd : 0 < 2 * X - a := by linarith
    refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
    rw [div_le_iff₀ hd]; linarith
  · exact ⟨le_rfl, by norm_num⟩

theorem peakM_anti {X a a' : ℝ} (hX : 0 < X) (ha : 0 ≤ a) (h : a ≤ a') : peakM X a' ≤ peakM X a := by
  by_cases h' : a' ≤ X
  · have haX : a ≤ X := le_trans h h'
    unfold peakM; simp only [h', haX, ↓reduceIte]
    have hd : 0 < 2 * X - a := by linarith
    have hd' : 0 < 2 * X - a' := by linarith
    rw [div_le_div_iff₀ hd' hd]; nlinarith
  · have : peakM X a' = 0 := by unfold peakM; simp only [h', ↓reduceIte]
    rw [this]; exact (peakM_mem hX ha).1

theorem uM_singlePeaked {X a : ℝ} (hX : 0 < X) (_ha : 0 ≤ a) :
    SinglePeaked (Set.Icc 0 (1 / 2)) (uM X a) (peakM X a) := by
  by_cases haX : a ≤ X
  · have hd : 0 < 2 * X - a := by linarith
    have hp : peakM X a * (2 * X - a) = X - a := by
      unfold peakM; simp only [haX, ↓reduceIte]; exact div_mul_cancel₀ _ hd.ne'
    constructor
    · intro x hx y hy hxy hyp
      have h1 : y * (2 * X - a) ≤ X - a := by rw [← hp]; exact mul_le_mul_of_nonneg_right hyp hd.le
      have h2 : (x + y) * (2 * X - a) < 2 * y * (2 * X - a) := by
        apply mul_lt_mul_of_pos_right _ hd; linarith
      have hb : 0 < (X - a) - (X - a / 2) * (x + y) := by nlinarith
      have := uM_sub X a x y
      nlinarith [mul_pos (sub_pos.2 hxy) hb]
    · intro x hx y hy hpx hxy
      have h1 : X - a ≤ x * (2 * X - a) := by rw [← hp]; exact mul_le_mul_of_nonneg_right hpx hd.le
      have h2 : 2 * x * (2 * X - a) < (x + y) * (2 * X - a) := by
        apply mul_lt_mul_of_pos_right _ hd; linarith
      have hb : (X - a) - (X - a / 2) * (x + y) < 0 := by nlinarith
      have := uM_sub X a x y
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hxy) hb]
  · have hp0 : peakM X a = 0 := by unfold peakM; simp only [haX, ↓reduceIte]
    rw [hp0]
    push Not at haX
    constructor
    · intro x hx y hy hxy hyp; exact absurd (lt_of_lt_of_le hxy hyp) (not_lt.2 hx.1)
    · intro x hx y hy hpx hxy
      have hs : x + y < 1 := by linarith [hy.2, hx.2]
      have hs0 : 0 < x + y := by linarith [hx.1]
      have hb : (X - a) - (X - a / 2) * (x + y) < 0 := by
        by_cases hc : 0 ≤ X - a / 2
        · nlinarith [mul_nonneg hc hs0.le]
        · push Not at hc; nlinarith [mul_lt_mul_of_neg_left hs hc]
      have := uM_sub X a x y
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hxy) hb]

noncomputable def lamM (t : ℝ) : ℝ := (1 - t) / (1 - 2 * t)

theorem model_lam_at_peak {X a : ℝ} (hX : 0 < X) (_ha : 0 < a) (haX : a ≤ X) :
    lamM (peakM X a) = X / a ∧ (1 - 2 * peakM X a) / (1 - peakM X a) = a / X := by
  have hd : 0 < 2 * X - a := by linarith
  have hp : peakM X a = (X - a) / (2 * X - a) := by unfold peakM; simp only [haX, ↓reduceIte]
  have e1 : 1 - peakM X a = X / (2 * X - a) := by
    rw [hp, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']; ring
  have e2 : 1 - 2 * peakM X a = a / (2 * X - a) := by
    rw [hp, eq_div_iff hd.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']; ring
  unfold lamM
  rw [e1, e2]
  exact ⟨div_div_div_cancel_right₀ hd.ne' _ _, div_div_div_cancel_right₀ hd.ne' _ _⟩

theorem model_lam_mono {x y : ℝ} (_hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1 / 2) : lamM x ≤ lamM y := by
  unfold lamM
  have h1 : 0 < 1 - 2 * x := by linarith
  have h2 : 0 < 1 - 2 * y := by linarith
  rw [div_le_div_iff₀ h1 h2]; nlinarith

theorem util_sum {a : ι → ℝ} {X : ℝ} (hsum : ∑ i, a i = Fintype.card ι * X) (t : ℝ) :
    ∑ i, uM X (a i) t = Fintype.card ι * X * (1 - t ^ 2) / 2 := by
  unfold uM
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have : ∑ i, (1 - t) ^ 2 * a i / 2 = (1 - t) ^ 2 / 2 * ∑ i, a i := by
    rw [mul_sum]; congr 1; ext i; ring
  rw [this, hsum]; ring

theorem rich_ge_mean [Nonempty ι] {a : ι → ℝ} {X : ℝ} (hsum : ∑ i, a i = Fintype.card ι * X) {rich : ι}
    (hrich : ∀ i, a i ≤ a rich) : X ≤ a rich := by
  by_contra h
  push Not at h
  have : ∑ i, a i < ∑ _i : ι, X := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => lt_of_le_of_lt (hrich i) h)
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  linarith

def util : (ι → ℝ) → ℝ := fun v => ∑ i, v i

noncomputable def maximin [Nonempty ι] : (ι → ℝ) → ℝ := fun v => univ.inf' univ_nonempty v

theorem maximin_prof [Nonempty ι] {X : ℝ} {a : ι → ℝ} {poor : ι} (hpoor : ∀ i, a poor ≤ a i) (t : ℝ) :
    maximin (prof (fun i => uM X (a i)) t) = uM X (a poor) t := by
  unfold maximin prof
  apply le_antisymm
  · exact inf'_le _ (mem_univ poor)
  · exact le_inf' _ _ (fun i _ => uM_mono_a X t (hpoor i))

theorem model_justified_iff [Nonempty ι] {F : Set ((ι → ℝ) → ℝ)} (hF : ∀ W ∈ F, ParetoMono W)
    (hu : util ∈ F) (hm : maximin ∈ F) {a : ι → ℝ} {X : ℝ} (hX : 0 < X) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = Fintype.card ι * X) {poor rich : ι} (hpoor : ∀ i, a poor ≤ a i)
    (hrich : ∀ i, a i ≤ a rich) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Justified F (fun i => uM X (a i)) (Set.Icc 0 (1 / 2)) t ↔ 0 ≤ t ∧ t ≤ peakM X (a poor) := by
  have hsp : ∀ i, SinglePeaked (Set.Icc 0 (1 / 2)) (uM X (a i)) (peakM X (a i)) :=
    fun i => uM_singlePeaked hX (ha i)
  have hR : X ≤ a rich := rich_ge_mean hsum hrich
  have hp0 : peakM X (a rich) = 0 := by
    unfold peakM; split_ifs with h
    · have : a rich = X := le_antisymm h hR
      rw [this]; simp
    · rfl
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hutil : SinglePeaked (Set.Icc 0 (1 / 2)) (fun x => util (prof (fun i => uM X (a i)) x))
      (peakM X (a rich)) := by
    rw [hp0]
    have e : ∀ x, util (prof (fun i => uM X (a i)) x) = Fintype.card ι * X * (1 - x ^ 2) / 2 :=
      fun x => util_sum hsum x
    constructor
    · intro x hx y hy hxy hyp; exact absurd (lt_of_lt_of_le hxy hyp) (not_lt.2 hx.1)
    · intro x hx y hy _ hxy
      simp only [e]
      have hnX : 0 < Fintype.card ι * X := mul_pos hn hX
      have : x ^ 2 < y ^ 2 := by nlinarith [hx.1]
      nlinarith
  have hmax : SinglePeaked (Set.Icc 0 (1 / 2)) (fun x => maximin (prof (fun i => uM X (a i)) x))
      (peakM X (a poor)) := by
    have e : ∀ x, maximin (prof (fun i => uM X (a i)) x) = uM X (a poor) x := maximin_prof hpoor
    simp only [e]; exact hsp poor
  have hlo : ∀ i, peakM X (a rich) ≤ peakM X (a i) := fun i => peakM_anti hX (ha i) (hrich i)
  have hhi : ∀ i, peakM X (a i) ≤ peakM X (a poor) := fun i => peakM_anti hX (ha poor) (hpoor i)
  have := justified_iff (S := Set.Icc 0 (1 / 2)) hF hsp hlo hhi (peakM_mem hX (ha rich))
    (peakM_mem hX (ha poor)) hu hm hutil hmax ht
  rw [this, hp0]

section Steps
variable {a : ι → ℝ} {X : ℝ} {poor : ι}

def SuffDom (σ : ℝ → ℝ) (u : ι → ℝ → ℝ) (y x : ℝ) : Prop :=
  (∀ i, σ (u i y) ≤ σ (u i x)) ∧ ∃ i, σ (u i y) < σ (u i x)

def Step1 (σ : ℝ → ℝ) (u : ι → ℝ → ℝ) (J : Set ℝ) (x : ℝ) : Prop := x ∈ J ∧ ¬ ∃ y ∈ J, SuffDom σ u y x

theorem step1_eq (_hX : 0 < X) (_ha : ∀ i, 0 ≤ a i) (hpoor : ∀ i, a poor ≤ a i) {σ : ℝ → ℝ} {d : ℝ}
    (hz : ∀ v, d ≤ v → σ v = 0) (hp : ∀ v, v < d → 0 < σ v) {lo : ℝ}
    (_hlo : 0 ≤ lo) (hlot : lo ≤ peakM X (a poor)) (hd : d ≤ uM X (a poor) (peakM X (a poor))) {x : ℝ} :
    Step1 σ (fun i => uM X (a i)) (Set.Icc lo (peakM X (a poor))) x ↔
      x ∈ Set.Icc lo (peakM X (a poor)) ∧ d ≤ uM X (a poor) x := by
  have hσ0 : ∀ v, 0 ≤ σ v := fun v => by
    rcases le_or_gt d v with h | h
    · rw [hz v h]
    · exact (hp v h).le
  constructor
  · rintro ⟨hx, hj⟩
    refine ⟨hx, not_lt.1 fun hlt => hj ⟨peakM X (a poor), ⟨hlot, le_rfl⟩, ?_, poor, ?_⟩⟩
    · intro i; rw [hz _ (le_trans hd (uM_mono_a X _ (hpoor i)))]; exact hσ0 _
    · rw [hz _ hd]; exact hp _ hlt
  · rintro ⟨hx, hdx⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, -, -, i, hi⟩
    have : σ (uM X (a i) x) = 0 := hz _ (le_trans hdx (uM_mono_a X x (hpoor i)))
    rw [this] at hi; exact absurd hi (not_lt.2 (hσ0 _))

theorem step1_only_top (hX : 0 < X) (ha : ∀ i, 0 ≤ a i) {σ : ℝ → ℝ} {d : ℝ}
    (hz : ∀ v, d ≤ v → σ v = 0) (hs : ∀ v v', v < v' → v < d → σ v' < σ v) {lo : ℝ}
    (hlo : 0 ≤ lo) (hlot : lo ≤ peakM X (a poor)) (hd : uM X (a poor) (peakM X (a poor)) < d)
    (honly : ∀ i, a i = a poor ∨ ∀ t ∈ Set.Icc lo (peakM X (a poor)), d ≤ uM X (a i) t) {x : ℝ} :
    Step1 σ (fun i => uM X (a i)) (Set.Icc lo (peakM X (a poor))) x ↔ x = peakM X (a poor) := by
  set tM := peakM X (a poor)
  have hsp := uM_singlePeaked hX (ha poor)
  have hsub : Set.Icc lo tM ⊆ Set.Icc 0 (1 / 2) := fun t ht =>
    ⟨le_trans hlo ht.1, le_trans ht.2 (peakM_mem hX (ha poor)).2⟩
  have htM : tM ∈ Set.Icc lo tM := ⟨hlot, le_rfl⟩

  have key : ∀ y ∈ Set.Icc lo tM, y ≠ tM → σ (uM X (a poor) tM) < σ (uM X (a poor) y) := by
    intro y hy hne
    have hlt : y < tM := lt_of_le_of_ne hy.2 hne
    have hu : uM X (a poor) y < uM X (a poor) tM := hsp.1 y (hsub hy) tM (hsub htM) hlt le_rfl
    exact hs _ _ hu (lt_trans hu hd)
  constructor
  · rintro ⟨hx, hj⟩
    by_contra hne
    refine hj ⟨tM, htM, fun i => ?_, poor, key x hx hne⟩
    rcases honly i with h | h
    · simp only [h]; exact (key x hx hne).le
    · rw [hz _ (h tM htM), hz _ (h x hx)]
  · rintro rfl
    refine ⟨htM, ?_⟩
    rintro ⟨y, hy, hall, j, hj⟩
    by_cases hne : y = tM
    · subst hne; exact lt_irrefl _ hj
    · exact absurd (hall poor) (not_le.2 (key y hy hne))

def FloorStep (u : ι → ℝ → ℝ) (J : Set ℝ) (f : ℝ) (x : ℝ) : Prop :=
  x ∈ J ∧ ((∀ i, f ≤ u i x) ∨
    ((∀ y ∈ J, ¬ ∀ i, f ≤ u i y) ∧ ∀ y ∈ J, ∀ v, (∀ i, v ≤ u i y) → ∀ i, v ≤ u i x))

theorem floor_iff_poor (hpoor : ∀ i, a poor ≤ a i) (f x : ℝ) :
    (∀ i, f ≤ uM X (a i) x) ↔ f ≤ uM X (a poor) x :=
  ⟨fun h => h poor, fun h i => le_trans h (uM_mono_a X x (hpoor i))⟩

theorem floor_eq_of_le (hpoor : ∀ i, a poor ≤ a i) {lo f : ℝ} (hlot : lo ≤ peakM X (a poor))
    (hf : f ≤ uM X (a poor) (peakM X (a poor))) {x : ℝ} :
    FloorStep (fun i => uM X (a i)) (Set.Icc lo (peakM X (a poor))) f x ↔
      x ∈ Set.Icc lo (peakM X (a poor)) ∧ f ≤ uM X (a poor) x := by
  constructor
  · rintro ⟨hx, h | ⟨hno, -⟩⟩
    · exact ⟨hx, h poor⟩
    · exact absurd ((floor_iff_poor hpoor f _).2 hf) (hno _ ⟨hlot, le_rfl⟩)
  · rintro ⟨hx, h⟩; exact ⟨hx, Or.inl ((floor_iff_poor hpoor f x).2 h)⟩

theorem floor_eq_of_lt (hX : 0 < X) (ha : ∀ i, 0 ≤ a i) (hpoor : ∀ i, a poor ≤ a i) {lo f : ℝ}
    (hlo : 0 ≤ lo) (hlot : lo ≤ peakM X (a poor)) (hf : uM X (a poor) (peakM X (a poor)) < f) {x : ℝ} :
    FloorStep (fun i => uM X (a i)) (Set.Icc lo (peakM X (a poor))) f x ↔ x = peakM X (a poor) := by
  set tM := peakM X (a poor)
  have hsp := uM_singlePeaked hX (ha poor)
  have hsub : Set.Icc lo tM ⊆ Set.Icc 0 (1 / 2) := fun t ht =>
    ⟨le_trans hlo ht.1, le_trans ht.2 (peakM_mem hX (ha poor)).2⟩
  have htM : tM ∈ Set.Icc lo tM := ⟨hlot, le_rfl⟩
  have hle : ∀ y ∈ Set.Icc lo tM, uM X (a poor) y ≤ uM X (a poor) tM := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h]
    · exact (hsp.1 y (hsub hy) tM (hsub htM) h le_rfl).le
  have hno : ∀ y ∈ Set.Icc lo tM, ¬ ∀ i, f ≤ uM X (a i) y := fun y hy h =>
    absurd (lt_of_le_of_lt (le_trans (h poor) (hle y hy)) hf) (lt_irrefl _)
  constructor
  · rintro ⟨hx, h | ⟨-, hbest⟩⟩
    · exact absurd h (hno x hx)
    · by_contra hne
      have hlt : x < tM := lt_of_le_of_ne hx.2 hne
      have hu : uM X (a poor) x < uM X (a poor) tM := hsp.1 x (hsub hx) tM (hsub htM) hlt le_rfl
      have := hbest tM htM (uM X (a poor) tM) (fun i => uM_mono_a X tM (hpoor i)) poor
      linarith
  · rintro rfl
    refine ⟨htM, Or.inr ⟨hno, fun y hy v hv i => ?_⟩⟩
    exact le_trans (hv poor) (le_trans (hle y hy) (uM_mono_a X tM (hpoor i)))

end Steps

theorem lam_at_peak {zi zbar R' Φ k lam : ℝ} (hz : 0 < zbar) (hzi : 0 < zi) (hfoc : -zi + R' = 0)
    (hR : R' = zbar * (1 - Φ)) (hlam : lam = k / (1 - Φ)) : 1 - Φ = zi / zbar ∧ lam = k * (zbar / zi) := by
  have h1 : 1 - Φ = zi / zbar := by
    rw [eq_div_iff hz.ne']; linarith
  refine ⟨h1, ?_⟩
  rw [hlam, h1]; field_simp

theorem iso_bracket {nbar ni e : ℝ} (hn : 0 < nbar) (he : 0 < e) (hni : ni < nbar) (τ : ℝ) :
    (nbar - ni) * (1 - τ) - e * τ * nbar = (nbar - ni + e * nbar) * ((nbar - ni) / (nbar - ni + e * nbar) - τ) := by
  have : 0 < nbar - ni + e * nbar := by nlinarith
  field_simp; ring

theorem iso_gbar {g e : ℝ} (he : 0 < e) (hg : g < 1 + e) :
    1 - ((1 - g) / (1 - g + e)) * e / (1 - (1 - g) / (1 - g + e)) = g := by
  have h1 : 0 < 1 - g + e := by linarith
  have h2 : 1 - (1 - g) / (1 - g + e) = e / (1 - g + e) := by field_simp; ring
  rw [h2]; field_simp; ring

noncomputable def L2 : ℝ := (3 + Real.sqrt 17) / 4

theorem L2_gt : (1.7807 : ℝ) < L2 := by
  unfold L2
  have : (4.1228 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem L2_lt : L2 < (1.7808 : ℝ) := by
  unfold L2
  have : Real.sqrt 17 < (4.1232 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

noncomputable def L1 : ℝ := (Real.sqrt 17 - 1) / 2

theorem L1_bounds : (1.5615 : ℝ) < L1 ∧ L1 < 1.5616 := by
  unfold L1
  have h1 : (4.123 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 17 < (4.1232 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem ratio_below_L2 {k r : ℝ} (_hk0 : 0 ≤ k) (hk : k ≤ 1.168) (hr0 : 0 ≤ r) (hr : r ≤ 1.45) : k * r < L2 := by
  have : k * r ≤ 1.168 * 1.45 := mul_le_mul hk hr hr0 (by norm_num)
  linarith [L2_gt]

theorem ratio_below_two {k r : ℝ} (_hk0 : 0 ≤ k) (hk : k ≤ 1.168) (hr0 : 0 ≤ r) (hr : r ≤ 1.45) : k * r < 2 := by
  have : k * r ≤ 1.168 * 1.45 := mul_le_mul hk hr hr0 (by norm_num)
  linarith

theorem three_halves_switches : (1.005 : ℝ) * 1.354 < 3 / 2 ∧ L1 < (1.168 : ℝ) * 1.435 := by
  refine ⟨by norm_num, ?_⟩
  linarith [L1_bounds.2]

theorem ratio_above_L2 {k r : ℝ} (hk : 1.005 ≤ k) (hr : 1.78 ≤ r) : L2 < k * r := by
  have : (1.005 : ℝ) * 1.78 ≤ k * r := mul_le_mul hk hr (by norm_num) (by linarith)
  linarith [L2_lt]

end Lex.NetSize
