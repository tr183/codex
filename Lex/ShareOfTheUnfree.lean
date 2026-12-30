import Lex.ForceOnTheEvidence

namespace Lex.ShareOfTheUnfree

open Finset FiniteLots Contract ForceFormula ForceOnTheEvidence Account OrderInForce Family MinCascade

section OneCase

variable {A f h u v q u₀ u₁ : ℝ}

theorem enough_share_iff (hq : 0 < q) (hf : 0 < f) : 0 < worth A f h u q ↔ u < (A - (1 - q) / q * h) / f := by
  have e : worth A f h u q = q * ((A - (1 - q) / q * h) - u * f) := by
    unfold worth
    field_simp
    ring
  rw [e, mul_pos_iff_of_pos_left hq, sub_pos, lt_div_iff₀ hf]

theorem worth_anti (hq : 0 ≤ q) (hf : 0 ≤ f) (huv : u ≤ v) : worth A f h v q ≤ worth A f h u q := by
  unfold worth
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv hf) hq]

theorem all_allow_iff (hq : 0 ≤ q) (hf : 0 ≤ f) (h01 : u₀ ≤ u₁) : (∀ u ∈ Set.Icc u₀ u₁, 0 < worth A f h u q) ↔ 0 < worth A f h u₁ q :=
  ⟨fun H => H u₁ ⟨h01, le_rfl⟩, fun H _ hu => H.trans_le (worth_anti hq hf hu.2)⟩

theorem all_forbid_iff (hq : 0 ≤ q) (hf : 0 ≤ f) (h01 : u₀ ≤ u₁) : (∀ u ∈ Set.Icc u₀ u₁, worth A f h u q < 0) ↔ worth A f h u₀ q < 0 :=
  ⟨fun H => H u₀ ⟨le_rfl, h01⟩, fun H _ hu => (worth_anti hq hf hu.1).trans_lt H⟩

theorem doubt_left_iff (hq : 0 ≤ q) (hf : 0 ≤ f) (h01 : u₀ ≤ u₁) :
    ((∃ u ∈ Set.Icc u₀ u₁, 0 < worth A f h u q) ∧ ∃ u ∈ Set.Icc u₀ u₁, worth A f h u q < 0) ↔ 0 < worth A f h u₀ q ∧ worth A f h u₁ q < 0 :=
  ⟨fun ⟨⟨_, hu, h1⟩, _, hv, h2⟩ => ⟨h1.trans_le (worth_anti hq hf hu.1), (worth_anti hq hf hv.2).trans_lt h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨u₀, ⟨le_rfl, h01⟩, h1⟩, u₁, ⟨h01, le_rfl⟩, h2⟩⟩

theorem no_doubt (hu : u ≤ 1 / 10) : (97 / 100 ≤ q → 0 < worth (561 / 17791) shot shot u q) ∧ (95 / 100 ≤ q → 0 < worth (35 / 1000) shot shot u q) ∧ (89 / 100 ≤ q → 0 < worth (16 / 300) shot shot u q) := by
  have hs : (0 : ℝ) ≤ shot := by norm_num [shot]
  refine ⟨fun hq => lt_of_lt_of_le ?_ (worth_anti (by linarith) hs hu), fun hq => lt_of_lt_of_le ?_ (worth_anti (by linarith) hs hu), fun hq => lt_of_lt_of_le ?_ (worth_anti (by linarith) hs hu)⟩ <;>
    unfold worth <;> norm_num [shot] <;> linarith

theorem crossed : 0 < worth (561 / 17791) shot shot (1 / 1000) (9 / 10) ∧ worth (561 / 17791) shot shot (1 / 1000) (9 / 10) + worth (561 / 17791) shot shot (1 / 10) (9 / 10) < 0 := by
  unfold worth
  constructor <;> norm_num [shot]

end OneCase

section Mean

variable {κ : Type*} (J : Finset κ) (π q u : κ → ℝ)

def attack : ℝ := ∑ j ∈ J, π j * q j

noncomputable def unfree : ℝ := (∑ j ∈ J, π j * (q j * u j)) / attack J π q

theorem mean_only (hπ : ∑ j ∈ J, π j = 1) (hq : attack J π q ≠ 0) (a b c : ℝ) :
    ∑ j ∈ J, π j * (q j * a + (1 - q j) * b + q j * u j * c) = attack J π q * a + (1 - attack J π q) * b + attack J π q * unfree J π q u * c := by
  have e : attack J π q * unfree J π q u = ∑ j ∈ J, π j * (q j * u j) := by
    unfold unfree; field_simp
  have e1 : 1 - attack J π q = ∑ j ∈ J, π j - ∑ j ∈ J, π j * q j := by rw [hπ]; rfl
  rw [e, e1]
  unfold attack
  rw [sub_mul, sum_mul, sum_mul, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem mean_worth (hπ : ∑ j ∈ J, π j = 1) (hq : attack J π q ≠ 0) (A f h : ℝ) :
    ∑ j ∈ J, π j * worth A f h (u j) (q j) = worth A f h (unfree J π q u) (attack J π q) := by
  have := mean_only J π q u hπ hq A (-h) (-f)
  unfold worth
  rw [show attack J π q * A - ((1 - attack J π q) * h + attack J π q * unfree J π q u * f) = attack J π q * A + (1 - attack J π q) * -h + attack J π q * unfree J π q u * -f by ring, ← this]
  exact sum_congr rfl fun j _ => by ring

theorem separate_means : 1 / 2 * worth (495 / 10000) shot shot (1 / 5) 1 + 1 / 2 * worth (495 / 10000) shot shot 0 (4 / 5) < 0 ∧ 0 < worth (495 / 10000) shot shot (1 / 10) (9 / 10) := by
  unfold worth
  constructor <;> norm_num [shot]

end Mean

section Pieces

variable {ι : Type*} [DecidableEq ι] {D : Account ι} {I E S : Finset ι} {y : ℝ}

theorem same_or_less (hE : D.Fits I E) (hc : ∀ i ∈ I, 0 < D.w i ∧ D.net i ≠ 0) (S : Finset ι) : (∀ i ∈ I, i ∈ S ↔ i ∈ E) ∨ D.total I y S < D.total I y E := by
  by_cases h : ∀ i ∈ I, i ∈ S ↔ i ∈ E
  · exact Or.inl h
  · push Not at h
    obtain ⟨i, hi, hd⟩ := h
    refine Or.inr (best_strict hE (fun j hj => (hc j hj).1.le) hi (hc i hi).1 ?_)
    rcases lt_or_gt_of_ne (hc i hi).2 with h1 | h1
    · have h2 : i ∉ E := fun h2 => absurd ((hE i hi).2 h2) (not_le.2 h1)
      exact Or.inr ⟨h1, by_contra fun h3 => by rcases hd with ⟨a, _⟩ | ⟨_, a⟩ <;> contradiction⟩
    · have h2 : i ∈ E := (hE i hi).1 h1
      exact Or.inl ⟨h1, fun h3 => by rcases hd with ⟨_, a⟩ | ⟨a, _⟩ <;> contradiction⟩

theorem lv_same (h : ∀ i ∈ I, i ∈ S ↔ i ∈ E) (p : ι × Fin 4) (hp : p ∈ I ×ˢ (univ : Finset (Fin 4))) : D.lv y S p = D.lv y E p := by
  unfold lv
  simp only [h p.1 (mem_product.1 hp).1]

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {R : C.Law}

theorem passes_of (hE : ∀ i ∈ I, i ∉ E → D.net i < 0) (hw : ∀ i ∈ I, 0 < D.w i) {Z : Set W.Liberty}
    (other : ∀ b₀, ∀ z ∉ Z, ¬ C.free R b₀ z → ∀ L ∈ C.feasible, ExactLift C R b₀ z L → ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt R L b₀) < C.value T id R)
    (force : ∀ b₀, ∀ z ∈ Z, ¬ C.free R b₀ z → ∀ L ∈ C.feasible, ExactLift C R b₀ z L → (∀ s, C.welfare R s b₀ ≤ C.welfare L s b₀) ∧
      ∃ S : Finset ι, OnLots C (C.welfare R) (C.welfare L) (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y E) (D.lv y S) ∧ (∀ i ∈ I, i ∈ E → i ∈ S) ∧ ∃ i ∈ I, i ∈ S ∧ i ∉ E) :
    FreedomTest C compt R := by
  intro b₀ z hz L hL hl
  by_cases hZ : z ∈ Z
  · obtain ⟨hh, S, lots, hES, i, hi, hiS, hiE⟩ := force b₀ z hZ hz L hL hl
    have e : judged C compt R L b₀ = C.welfare L := by
      funext s c
      unfold judged
      split_ifs with h
      · rw [h.1]; exact max_eq_left (hh s)
      · rfl
    rw [e]
    refine total_lt lots ?_
    show D.total I y S < D.total I y E
    rw [total_eq, total_eq (S := E)]
    refine add_lt_add_right (sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩) _
    · by_cases h1 : j ∈ E
      · rw [ite_eq_left h1, ite_eq_left (hES j hj h1)]
      · rw [ite_eq_right h1]
        split_ifs
        · exact (mul_neg_of_pos_of_neg (hw j hj) (hE j hj h1)).le
        · exact le_rfl
    · rw [ite_eq_left hiS, ite_eq_right hiE]
      exact mul_neg_of_pos_of_neg (hw i hi) (hE i hi hiE)
  · exact other b₀ z hZ hz L hL hl

theorem omission_fails {i : ι} (hw : 0 < D.w i) (hn : 0 < D.net i) {b₀ : W.Being} {z : W.Liberty} {L : C.Law} (hz : ¬ C.free R b₀ z) (hl : ExactLift C R b₀ z L) (hL : L ∈ C.feasible)
    (lots : OnLots C (C.welfare R) (C.welfare L) (I ×ˢ (univ : Finset (Fin 4))) D.wt (D.lv y S) (D.lv y (insert i S))) : ¬ FreedomTest C compt R := by
  refine PairModels.freedom_fail hz hl hL (total_le lots.symm ?_)
  show D.total I y S ≤ D.total I y (insert i S)
  rw [total_eq, total_eq (S := insert i S)]
  refine add_le_add_right (sum_le_sum fun j _ => ?_) _
  by_cases h1 : j ∈ S
  · rw [ite_eq_left h1, ite_eq_left (mem_insert_of_mem h1)]
  · rw [ite_eq_right h1]
    split_ifs with h2
    · rw [(mem_insert.1 h2).resolve_right h1]; exact (mul_pos hw hn).le
    · exact le_rfl

end Pieces

section Order

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {R : L} {ι : Type*} [DecidableEq ι] {D : Account ι} {u : Θ → ι → ℝ} {I : Finset ι} {σ : L → Finset ι} {y : Θ → ℝ} {c t : ℝ}

structure Setting (M : Family W L Θ) (A : Set Θ) (D : Account ι) (u : Θ → ι → ℝ) (I : Finset ι) (σ : L → Finset ι) (y : Θ → ℝ) (c : ℝ) : Prop where
  hc : 0 ≤ c
  wel : ∀ θ ∈ A, ∀ l ∈ M.F, ∀ l' ∈ M.F, OnLots (M.C θ) ((M.C θ).welfare (M.law θ l)) ((M.C θ).welfare (M.law θ l')) (I ×ˢ (univ : Finset (Fin 4))) (D.withShare (u θ)).wt
    ((D.withShare (u θ)).lv (y θ) (σ l)) ((D.withShare (u θ)).lv (y θ) (σ l'))
  suf : ∀ θ ∈ A, ∀ l ∈ M.F, ∀ l' ∈ M.F, OnLots (M.C θ) (negS (M.C θ) (M.law θ l)) (negS (M.C θ) (M.law θ l')) (I ×ˢ (univ : Finset (Fin 4))) (D.withShare (u θ)).wt
    (((D.withShare (u θ)).scale c).lv 0 (σ l)) (((D.withShare (u θ)).scale c).lv 0 (σ l'))
  rights : ∀ θ ∈ A, ∀ l ∈ M.F, ∀ l' ∈ M.F, RightsTest (M.C θ) (M.law θ l) → RightsTest (M.C θ) (M.law θ l')

theorem welf_eq (θ : Θ) (l : L) : M.welf (fun _ => False) θ l = (M.C θ).welfare (M.law θ l) := CoreOD.apgProfile_bot _
theorem suff_eq (θ : Θ) (l : L) : M.suff (fun _ => False) θ l = negS (M.C θ) (M.law θ l) := CoreOD.apgProfile_bot _

variable (s : Setting M A D u I σ y c)
include s

theorem Setting.unbeaten (hR : R ∈ M.F) {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I (σ R)) (clear : ∀ i ∈ I, 0 < D.w i ∧ (D.withShare (u θ₁)).net i ≠ 0) {l : L} (hl : l ∈ M.F) :
    ¬ Family.Beats A (M.welf fun _ => False) l R ∧ ¬ Family.Beats A (M.suff fun _ => False) l R := by
  constructor
  · rintro ⟨h1, θ, hθ, h2⟩
    have h1 := h1 θ₁ h₁
    rw [welf_eq, welf_eq] at h1 h2
    rcases same_or_less (y := y θ₁) fits clear (σ l) with h | h
    · exact not_sup_of_same (fun p hp _ => lv_same h p hp) ((superiorP_iff (s.wel θ hθ l hl R hR)).1 h2)
    · exact absurd ((prefersP_iff (s.wel θ₁ h₁ l hl R hR)).1 h1 id chooser_id) (not_le.2 h)
  · rintro ⟨h1, θ, hθ, h2⟩
    have h1 := h1 θ₁ h₁
    rw [suff_eq, suff_eq] at h1 h2
    rcases s.hc.eq_or_lt with hc | hc
    · exact not_sup_of_same (fun p _ _ => by rw [scale_lv, scale_lv, ← hc, zero_mul, zero_mul]) ((superiorP_iff (s.suf θ hθ l hl R hR)).1 h2)
    · rcases same_or_less (y := 0) fits clear (σ l) with h | h
      · exact not_sup_of_same (fun p hp _ => by rw [scale_lv, scale_lv, lv_same h p hp]) ((superiorP_iff (s.suf θ hθ l hl R hR)).1 h2)
      · refine absurd ((prefersP_iff (s.suf θ₁ h₁ l hl R hR)).1 h1 id chooser_id) (not_le.2 ?_)
        show ((D.withShare (u θ₁)).scale c).total I 0 (σ l) < ((D.withShare (u θ₁)).scale c).total I 0 (σ R)
        rw [scale_total, scale_total]
        exact mul_lt_mul_of_pos_left h hc

theorem Setting.rightsAll {l l' : L} (hl : l ∈ M.F) (hl' : l' ∈ M.F) (h : M.RightsAll A (fun _ => False) l) : M.RightsAll A (fun _ => False) l' := fun θ hθ => by
  have e : (M.C θ).apgProfile (fun _ => False) = id := funext fun v => CoreOD.apgProfile_bot v
  have := h θ hθ
  rw [e] at this ⊢
  exact s.rights θ hθ l hl l' hl' this

theorem Setting.kept_if_fits (hR : R ∈ M.F) {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I (σ R)) (clear : ∀ i ∈ I, 0 < D.w i ∧ (D.withShare (u θ₁)).net i ≠ 0)
    {Fr : L → Prop} (fR : Fr R) (floor : ∀ l ∈ M.F, M.FloorAll A t l → M.FloorAll A t R) :
    R ∈ M.order A (fun _ => False) Fr (M.RightsAll A fun _ => False) (M.FloorAll A t) := by
  refine ⟨⟨hR, fun l hl => (s.unbeaten hR h₁ fits clear hl).1⟩, fun m hm hd => ?_⟩
  obtain ⟨-, P, hP, h3, h4⟩ := hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
  fin_cases i
  · exact h4 fun l hl hb => absurd hb (s.unbeaten hR h₁ fits clear hl.1).2
  · exact h4 fR
  · exact h4 (s.rightsAll hm.1 hR h3)
  · exact h4 (floor m hm.1 h3)

theorem Setting.wider_beaten (hR : R ∈ M.F) {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I (σ R)) (clear : ∀ i ∈ I, 0 < D.w i ∧ (D.withShare (u θ₁)).net i ≠ 0)
    (low : ∀ θ ∈ A, ∀ i ∈ I, 0 ≤ u θ i ∧ u θ₁ i ≤ u θ i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (grave : ∀ i ∈ I, 0 < D.A i ∧ D.A i ≤ D.f i ∧ D.A i ≤ D.h i ∧ D.A i ≤ D.b i) {l : L} (hl : l ∈ M.F) (hs : ∀ i ∈ I, i ∈ σ R → i ∈ σ l) {i : ι} (hi : i ∈ I) (hil : i ∈ σ l) (hiR : i ∉ σ R) :
    Family.Beats A (M.welf fun _ => False) R l := by
  have wk : ∀ θ ∈ A, Weak (I ×ˢ (univ : Finset (Fin 4))) (D.withShare (u θ)).wt ((D.withShare (u θ)).lv (y θ) (σ R)) ((D.withShare (u θ)).lv (y θ) (σ l)) := fun θ hθ =>
    over_wider_of (D := D.withShare (u θ)) (fun j hj h => (fits j hj).1 (h.trans_le (D.net_anti (hq j hj).1 ((grave j hj).1.le.trans (grave j hj).2.1) (low θ hθ j hj).2))) hs (fun j hj => (clear j hj).1.le) hq
      (fun j hj => (low θ hθ j hj).1) hr (fun j hj => (grave j hj).1) (fun j hj => (grave j hj).2.1) (fun j hj => (grave j hj).2.2.1) fun j hj => (grave j hj).2.2.2
  refine ⟨fun θ hθ => ?_, θ₁, h₁, ?_⟩
  · rw [welf_eq, welf_eq]
    exact (prefersP_iff (s.wel θ hθ R hR l hl)).2 (wk θ hθ)
  · rw [welf_eq, welf_eq]
    refine (superiorP_iff (s.wel θ₁ h₁ R hR l hl)).2 ⟨wk θ₁ h₁, id, chooser_id, ?_⟩
    have hn : (D.withShare (u θ₁)).net i < 0 := lt_of_le_of_ne (not_lt.1 fun h => hiR ((fits i hi).1 h)) (clear i hi).2
    exact best_strict (y := y θ₁) fits (fun j hj => (clear j hj).1.le) hi (clear i hi).1 (Or.inr ⟨hn, hil⟩)

theorem Setting.low_kept (hR : R ∈ M.F) {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I (σ R)) (clear : ∀ i ∈ I, 0 < D.w i ∧ (D.withShare (u θ₁)).net i ≠ 0)
    (low : ∀ θ ∈ A, ∀ i ∈ I, 0 ≤ u θ i ∧ u θ₁ i ≤ u θ i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (grave : ∀ i ∈ I, 0 < D.A i ∧ D.A i ≤ D.f i ∧ D.A i ≤ D.h i ∧ D.A i ≤ D.b i) (one : ∀ l ∈ M.F, (∀ i ∈ I, i ∈ σ l ↔ i ∈ σ R) → l = R)
    {Fr : L → Prop} (fR : Fr R) (omits : ∀ l ∈ M.F, ∀ i ∈ I, i ∈ σ R → i ∉ σ l → ¬ Fr l) (Su Ri Fl : L → Prop) :
    R ∈ undom (List.ofFn ![Su, Fr, Ri, Fl]) (M.J A fun _ => False) := by
  refine ⟨⟨hR, fun l hl => (s.unbeaten hR h₁ fits clear hl).1⟩, fun m hm hd => ?_⟩
  have hF : Fr m := hd.1 Fr (List.mem_ofFn.2 ⟨1, rfl⟩) fR
  have hs : ∀ i ∈ I, i ∈ σ R → i ∈ σ m := fun i hi hiR => by_contra fun h => omits m hm.1 i hi hiR h hF
  by_cases hx : ∃ i ∈ I, i ∈ σ m ∧ i ∉ σ R
  · obtain ⟨i, hi, him, hiR⟩ := hx
    exact hm.2 R hR (s.wider_beaten hR h₁ fits clear low hq hr grave hm.1 hs hi him hiR)
  · push Not at hx
    have e := one m hm.1 fun i hi => ⟨hx i hi, hs i hi⟩
    subst e
    obtain ⟨-, P, -, h3, h4⟩ := hd
    exact h4 h3

theorem Setting.only_low (hR : R ∈ M.F) {θ₁ : Θ} (h₁ : θ₁ ∈ A) (fits : (D.withShare (u θ₁)).Fits I (σ R)) (clear : ∀ i ∈ I, 0 < D.w i ∧ (D.withShare (u θ₁)).net i ≠ 0)
    (low : ∀ θ ∈ A, ∀ i ∈ I, 0 ≤ u θ i ∧ u θ₁ i ≤ u θ i) (hq : ∀ i ∈ I, 0 ≤ D.q i ∧ D.q i ≤ 1) (hr : ∀ i ∈ I, 0 ≤ D.r i)
    (grave : ∀ i ∈ I, 0 < D.A i ∧ D.A i ≤ D.f i ∧ D.A i ≤ D.h i ∧ D.A i ≤ D.b i) (one : ∀ l ∈ M.F, (∀ i ∈ I, i ∈ σ l ↔ i ∈ σ R) → l = R)
    {Fr : L → Prop} (fR : Fr R) (omits : ∀ l ∈ M.F, ∀ i ∈ I, i ∈ σ R → i ∉ σ l → ¬ Fr l) (floor : ∀ l ∈ M.F, M.FloorAll A t l → M.FloorAll A t R) :
    M.order A (fun _ => False) Fr (M.RightsAll A fun _ => False) (M.FloorAll A t) = {R} := by
  have hk := s.kept_if_fits hR h₁ fits clear fR floor
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hk, fun l hl => ?_⟩
  by_cases hx : ∃ i ∈ I, i ∈ σ R ∧ i ∉ σ l
  · obtain ⟨i, hi, hiR, hil⟩ := hx
    refine absurd ⟨fun P hP hPl => ?_, Fr, List.mem_ofFn.2 ⟨1, rfl⟩, fR, omits l hl.1.1 i hi hiR hil⟩ (hl.2 R hk.1)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hP
    fin_cases j
    · exact fun m hm hb => absurd hb (s.unbeaten hR h₁ fits clear hm.1).2
    · exact fR
    · exact s.rightsAll hl.1.1 hR hPl
    · exact floor l hl.1.1 hPl
  · push Not at hx
    by_cases hy : ∃ i ∈ I, i ∈ σ l ∧ i ∉ σ R
    · obtain ⟨i, hi, hil, hiR⟩ := hy
      exact absurd (s.wider_beaten hR h₁ fits clear low hq hr grave hl.1.1 hx hi hil hiR) (hl.1.2 R hR)
    · push Not at hy
      exact one l hl.1.1 fun i hi => ⟨hy i hi, hx i hi⟩

end Order

theorem punish_iff {d s m : ℝ} (h : 0 < s + m) : d * m - (1 - d) * s < 0 ↔ d < s / (s + m) := by
  rw [lt_div_iff₀ h]
  constructor <;> intro h <;> linarith

end Lex.ShareOfTheUnfree
