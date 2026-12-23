import Lex.FiniteLots
import Lex.MenuModels
import Lex.SmallTable

namespace Lex.LeakyTransfer

open Finset Contract FiniteLots MinCascade

section Tables

variable {p q A B k M T T' : ℝ}

def lev (A B k T : ℝ) : Fin 2 → ℝ := ![A - k * T, B + T]

noncomputable def star (A B k M : ℝ) : ℝ := max 0 (min M ((A - B) / (1 + k)))

theorem star_nonneg : 0 ≤ star A B k M := le_max_left _ _

theorem star_le (hM : 0 ≤ M) : star A B k M ≤ M := max_le hM (min_le_left _ _)

theorem below_star (hk : 0 < k) (hT : 0 < T) (h : T ≤ star A B k M) : B + T ≤ A - k * T := by
  unfold star at h
  rcases le_max_iff.1 h with h | h
  · linarith
  · have := (le_div_iff₀ (by linarith : 0 < 1 + k)).1 (h.trans (min_le_right _ _))
    linarith

theorem at_star (hk : 0 < k) (h : star A B k M < M) : A - k * star A B k M ≤ B + star A B k M := by
  have h1 : (A - B) / (1 + k) ≤ star A B k M := by
    unfold star at h ⊢
    rcases le_total M ((A - B) / (1 + k)) with h' | h'
    · rw [min_eq_left h'] at h; exact absurd (le_max_right 0 M) (not_le.2 h)
    · rw [min_eq_right h']; exact le_max_right _ _
  have := (div_le_iff₀ (by linarith : 0 < 1 + k)).1 h1
  linarith

theorem star_none (hk : 0 < k) (hM : 0 < M) : star A B k M = 0 ↔ A ≤ B := by
  constructor
  · intro h
    have := at_star (A := A) (B := B) hk (h.trans_lt hM)
    rw [h] at this; linarith
  · intro h
    refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem star_full (hk : 0 < k) (hM : 0 < M) : star A B k M = M ↔ B + M ≤ A - k * M := by
  constructor
  · intro h; exact below_star hk hM h.ge
  · intro h
    have : M ≤ (A - B) / (1 + k) := (le_div_iff₀ (by linarith)).2 (by linarith)
    unfold star; rw [min_eq_left this, max_eq_right hM.le]

theorem weights_nonneg (hp : 0 < p) (hq : 0 < q) : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (![p, q] : Fin 2 → ℝ) i := by
  intro i _; fin_cases i <;> simp <;> linarith

theorem star_sup_larger (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : q ≤ p * k) (h : star A B k M < T) (hT : T ≤ M) :
    Sup univ ![p, q] (lev A B k (star A B k M)) (lev A B k T) := by
  have hs := at_star (A := A) (B := B) hk (h.trans_le hT)
  have hk' := mul_lt_mul_of_pos_left h hk
  refine (sup_or_same (weights_nonneg hp hq) ?_ ?_).resolve_right fun he => ?_
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [lev] at hij ⊢ <;> linarith
  · simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_pos.2 h).le]
  · have := he 1 (mem_univ _) (by simpa using hq)
    simp only [lev, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith

theorem not_beaten (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : q < p * k) (hT'0 : 0 ≤ T')
    (hT : T ≤ star A B k M) : ¬ Sup univ ![p, q] (lev A B k T') (lev A B k T) := by
  intro h
  rcases lt_trichotomy T T' with hlt | rfl | hlt
  · have := h.1.mean
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    nlinarith [mul_pos (sub_pos.2 hl) (sub_pos.2 hlt)]
  · exact not_sup_self h
  · have hb := below_star hk (hT'0.trans_lt hlt) hT
    have := weak_iff_caps.1 h.1 (B + T)
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [min_eq_right hb, min_self, min_eq_left (by linarith : B + T' ≤ B + T)] at this
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (A - k * T') (B + T)) hp.le]

theorem star_sup_smaller (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : q = p * k) (hT0 : 0 ≤ T)
    (h : T < star A B k M) : Sup univ ![p, q] (lev A B k (star A B k M)) (lev A B k T) := by
  have hb := below_star hk (hT0.trans_lt h) le_rfl
  have hk' := mul_lt_mul_of_pos_left h hk
  refine (sup_or_same (weights_nonneg hp hq) ?_ ?_).resolve_right fun he => ?_
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [lev] at hij ⊢ <;> linarith
  · simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hl]; exact le_of_eq (by ring)
  · have := he 1 (mem_univ _) (by simpa using hq)
    simp only [lev, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith

theorem menu_iff (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : q < p * k) {S : Set ℝ} (hS : ∀ T ∈ S, 0 ≤ T ∧ T ≤ M)
    (hs : star A B k M ∈ S) (hT : T ∈ S) :
    (∀ T' ∈ S, ¬ Sup univ ![p, q] (lev A B k T') (lev A B k T)) ↔ T ≤ star A B k M :=
  ⟨fun h => not_lt.1 fun hlt => h _ hs (star_sup_larger hp hq hk hl.le hlt (hS T hT).2),
    fun h T' hT' => not_beaten hp hq hk hl (hS T' hT').1 h⟩

theorem menu_iff_of_no_loss (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : q = p * k) {S : Set ℝ}
    (hS : ∀ T ∈ S, 0 ≤ T ∧ T ≤ M) (hs : star A B k M ∈ S) (hT : T ∈ S) :
    (∀ T' ∈ S, ¬ Sup univ ![p, q] (lev A B k T') (lev A B k T)) ↔ T = star A B k M := by
  constructor
  · intro h
    rcases lt_trichotomy T (star A B k M) with hlt | he | hlt
    · exact absurd (star_sup_smaller hp hq hk hl (hS T hT).1 hlt) (h _ hs)
    · exact he
    · exact absurd (star_sup_larger hp hq hk hl.le hlt (hS T hT).2) (h _ hs)
  · rintro rfl T' hT' h
    rcases lt_trichotomy T' (star A B k M) with hlt | he | hlt
    · exact h.not_symm (star_sup_smaller hp hq hk hl (hS T' hT').1 hlt)
    · rw [he] at h; exact not_sup_self h
    · exact h.not_symm (star_sup_larger hp hq hk hl.le hlt (hS T' hT').2)

theorem star_sup_refusal {a b G : ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : q ≤ p * k) (hM : 0 < M)
    (hG : k * M < G) : Sup univ ![p, q] (lev (a + G) (b - M) k (star (a + G) (b - M) k M)) ![a, b] := by
  have hm : star (a + G) (b - M) k M ≤ M := star_le hM.le
  have h0 : 0 ≤ star (a + G) (b - M) k M := star_nonneg
  have hkm := mul_le_mul_of_nonneg_left hm hk.le
  rcases eq_or_lt_of_le hm with e | hlt
  · refine sup_of_le (weights_nonneg hp hq) (fun i _ => ?_) (mem_univ 0) (by simpa using hp) ?_
    · rw [e]; fin_cases i <;> simp [lev]; linarith
    · rw [e]; simp [lev]; linarith
  refine (sup_or_same (weights_nonneg hp hq) ?_ ?_).resolve_right fun he => ?_
  · intro i _ j _ hij
    have := at_star (A := a + G) (B := b - M) hk hlt
    fin_cases i <;> fin_cases j <;> simp [lev] at hij ⊢ <;> linarith
  · simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_pos hp (sub_pos.2 hG), mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hm)]
  · have := he 0 (mem_univ _) (by simpa using hp)
    simp only [lev, Matrix.cons_val_zero] at this
    linarith

theorem refusal_not_sup {a b G : ℝ} (hp : 0 < p) (hl : q ≤ p * k) (hG : k * M < G) (hTM : T ≤ M) :
    ¬ Sup univ ![p, q] ![a, b] (lev (a + G) (b - M) k T) := by
  intro h
  have := h.1.mean
  simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  nlinarith [mul_pos hp (sub_pos.2 hG), mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hTM)]

theorem suffering_not_beaten {s : ℝ → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s) (hst : ∀ x y, x < y → 0 < s x → s y < s x)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hT0 : 0 ≤ T) (hT : T ≤ star A B k M) :
    ¬ Sup univ ![p, q] (fun i => -s (lev A B k T i)) (fun i => -s (lev A B k (star A B k M) i)) := by
  intro h
  rcases eq_or_lt_of_le hT with he | hlt
  · rw [he] at h; exact not_sup_self h
  have hb := below_star hk (hT0.trans_lt hlt) (le_refl (star A B k M))
  have h1 := weak_iff_caps.1 h.1 (-s (B + star A B k M))
  simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [min_eq_right (neg_le_neg (hsa hb)), min_self] at h1
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (-s (A - k * T)) (-s (B + star A B k M))) hp.le
  have h3 : s (B + T) ≤ s (B + star A B k M) := by
    have := min_le_left (-s (B + T)) (-s (B + star A B k M))
    by_contra hc
    nlinarith [mul_pos hq (sub_pos.2 (not_le.1 hc))]
  have h4 : s (B + star A B k M) = 0 := by
    by_contra hc
    have hpos : 0 < s (B + T) := (lt_of_le_of_ne (hs0 _) (Ne.symm hc)).trans_le (hsa (by linarith))
    exact absurd (hst _ _ (by linarith) hpos) (not_lt.2 h3)
  have h5 : s (A - k * star A B k M) = 0 := le_antisymm (h4 ▸ hsa hb) (hs0 _)
  obtain ⟨-, φ, hφ, hφ'⟩ := h
  simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one, h4, h5] at hφ'
  nlinarith [mul_le_mul_of_nonneg_left (hφ.1 (show -s (A - k * T) ≤ -0 by linarith [hs0 (A - k * T)])) hp.le,
    mul_le_mul_of_nonneg_left (hφ.1 (show -s (B + T) ≤ -0 by linarith [hs0 (B + T)])) hq.le]

end Tables

section InContract

variable {W : World} {C : Contract W} {p q A B k M : ℝ} {law : ℝ → C.Law} {S : Set ℝ}

structure Transfers (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (p q A B k M : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hk : 0 < k
  range : ∀ T ∈ S, 0 ≤ T ∧ T ≤ M
  level : star A B k M ∈ S
  feasible : ∀ T ∈ S, law T ∈ C.feasible
  gives : ∀ T ∈ S, ∀ T' ∈ S, OnLots C (C.welfare (law T)) (C.welfare (law T')) univ ![p, q] (lev A B k T) (lev A B k T')

variable (H : Transfers C law S p q A B k M)
include H

theorem justified_iff_menu {T : ℝ} (hT : T ∈ S) : C.JustifiedWithin (law '' S) (law T) ↔
    ∀ T' ∈ S, ¬ Sup univ ![p, q] (lev A B k T') (lev A B k T) := by
  constructor
  · intro h T' hT' hs
    exact h.2.2 _ (H.feasible T' hT') ⟨T', hT', rfl⟩ ((superior_iff (H.gives T' hT' T hT)).2 hs)
  · refine fun h => ⟨H.feasible T hT, ⟨T, hT, rfl⟩, ?_⟩
    rintro _ - ⟨T', hT', rfl⟩ hs
    exact h T' hT' ((superior_iff (H.gives T' hT' T hT)).1 hs)

theorem justified_iff (hl : q < p * k) {T : ℝ} (hT : T ∈ S) :
    C.JustifiedWithin (law '' S) (law T) ↔ T ≤ star A B k M :=
  (justified_iff_menu H hT).trans (menu_iff H.hp H.hq H.hk hl H.range H.level hT)

theorem justified_iff_of_no_loss (hl : q = p * k) {T : ℝ} (hT : T ∈ S) :
    C.JustifiedWithin (law '' S) (law T) ↔ T = star A B k M :=
  (justified_iff_menu H hT).trans (menu_iff_of_no_loss H.hp H.hq H.hk hl H.range H.level hT)

def left (_ : Transfers C law S p q A B k M) : Set C.Law := law '' {T | T ∈ S ∧ T ≤ star A B k M}

variable {compt : C.State → W.Being → Prop} {t : ℝ} {s : ℝ → ℝ} {O : Prop}

theorem kept_iff (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s) (hst : ∀ x y, x < y → 0 < s x → s y < s x)
    (hsuf : ∀ T ∈ S, ∀ T' ∈ S, OnLots C (negS C (law T)) (negS C (law T')) univ ![p, q]
      (fun i => -s (lev A B k T i)) (fun i => -s (lev A B k T' i)))
    (hF : ∀ T ∈ S, FreedomTest C compt (law T)) (hR : ∀ T ∈ S, RightsTest C (law T))
    (hfl : ∀ T ∈ S, Floor C t (law T) ↔ (t ≤ A - k * T ∧ t ≤ B + T) ∧ O) :
    law (star A B k M) ∈ OrderOfDecision C id (left H) compt t ∧
      ∀ T ∈ S, T ≤ star A B k M → (law T ∈ OrderOfDecision C id (left H) compt t ↔
        SufferingTest C id (left H) (law T) ∧ (Floor C t (law (star A B k M)) → Floor C t (law T))) := by
  have hstar : law (star A B k M) ∈ left H := ⟨_, ⟨H.level, le_rfl⟩, rfl⟩
  have pS : SufferingTest C id (left H) (law (star A B k M)) := by
    rintro _ ⟨T, ⟨hT, hle⟩, rfl⟩ hsup
    exact absurd ((superiorP_iff (hsuf T hT _ H.level)).1 hsup)
      (suffering_not_beaten hs0 hsa hst H.hp H.hq H.hk (H.range T hT).1 hle)
  have pFl : ∀ T ∈ S, T ≤ star A B k M → Floor C t (law T) → Floor C t (law (star A B k M)) := by
    intro T hT hle h
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hfl T hT).1 h
    refine (hfl _ H.level).2 ⟨?_, h3⟩
    rcases eq_or_lt_of_le hle with e | hlt
    · rw [← e]; exact ⟨h1, h2⟩
    · have := below_star H.hk ((H.range T hT).1.trans_lt hlt) (le_refl (star A B k M))
      constructor <;> linarith
  have main : ∀ T ∈ S, T ≤ star A B k M → (law T ∈ OrderOfDecision C id (left H) compt t ↔
      SufferingTest C id (left H) (law T) ∧ (Floor C t (law (star A B k M)) → Floor C t (law T))) := by
    intro T hT hle
    have hTl : law T ∈ left H := ⟨T, ⟨hT, hle⟩, rfl⟩
    constructor
    · rintro ⟨-, hn⟩
      have hd := hn _ hstar
      have hall : ∀ P ∈ odTests C id (left H) compt t, P (law T) → P (law (star A B k M)) := by
        intro P hP h
        rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        · exact pS
        · exact hF _ H.level
        · exact hR _ H.level
        · exact pFl T hT hle h
      constructor
      · by_contra hc
        exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inl rfl), pS, hc⟩
      · intro h1
        by_contra hc
        exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, hc⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hTl, ?_⟩
      rintro _ ⟨T', ⟨hT', hle'⟩, rfl⟩ ⟨-, P, hP, h3, h4⟩
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact h4 h1
      · exact h4 (hF T hT)
      · exact h4 (hR T hT)
      · exact h4 (h2 (pFl T' hT' hle' h3))
  exact ⟨(main _ H.level le_rfl).2 ⟨pS, id⟩, main⟩

theorem star_alone (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s) (hst : ∀ x y, x < y → 0 < s x → s y < s x)
    (hsuf : ∀ T ∈ S, ∀ T' ∈ S, OnLots C (negS C (law T)) (negS C (law T')) univ ![p, q]
      (fun i => -s (lev A B k T i)) (fun i => -s (lev A B k T' i)))
    (hF : ∀ T ∈ S, FreedomTest C compt (law T)) (hR : ∀ T ∈ S, RightsTest C (law T))
    (hfl : ∀ T ∈ S, Floor C t (law T) ↔ (t ≤ A - k * T ∧ t ≤ B + T) ∧ O) (hO : O)
    (ht : t = min (A - k * star A B k M) (B + star A B k M)) :
    OrderOfDecision C id (left H) compt t = {law (star A B k M)} := by
  obtain ⟨h1, h2⟩ := kept_iff H hs0 hsa hst hsuf hF hR hfl
  ext l
  refine ⟨fun h => ?_, fun h => by rw [Set.mem_singleton_iff.1 h]; exact h1⟩
  obtain ⟨T, ⟨hT, hle⟩, rfl⟩ := h.1
  rcases eq_or_lt_of_le hle with e | hlt
  · rw [e]; rfl
  · have hstar : Floor C t (law (star A B k M)) :=
      (hfl _ H.level).2 ⟨⟨ht ▸ min_le_left _ _, ht ▸ min_le_right _ _⟩, hO⟩
    have h3 := ((hfl T hT).1 (((h2 T hT hle).1 h).2 hstar)).1.2
    rw [ht, min_eq_right (below_star H.hk ((H.range T hT).1.trans_lt hlt) (le_refl (star A B k M)))] at h3
    linarith

theorem star_dropped (hl : q < p * k) {T : ℝ} (hT : T ∈ S) (hlt : T < star A B k M)
    (hsup : SuperiorP C (negS C (law T)) (negS C (law (star A B k M))))
    (hsT : SufferingTest C id (left H) (law T)) (hF : FreedomTest C compt (law T)) (hR : RightsTest C (law T))
    (hfl : Floor C t (law (star A B k M)) → Floor C t (law T)) :
    law (star A B k M) ∉ OrderOfDecision C id (left H) compt t := by
  rintro ⟨-, hn⟩
  have hTl : law T ∈ left H := ⟨T, ⟨hT, hlt.le⟩, rfl⟩
  have hno : ¬ SufferingTest C id (left H) (law (star A B k M)) := fun h => by
    have h1 : PrefersP C (C.welfare (law (star A B k M))) (C.welfare (law T)) := h _ hTl hsup
    have h2 := ((prefersP_iff (H.gives _ H.level T hT)).1 h1).mean
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    nlinarith [mul_pos (sub_pos.2 hl) (sub_pos.2 hlt)]
  refine hn _ hTl ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), hsT, hno⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact hsT
  · exact hF
  · exact hR
  · exact hfl h

end InContract

section Compensation

variable {W : World} {C : Contract W} {n₁ n₂ a b G L lam : ℝ} {law : ℝ → C.Law} {lR : C.Law} {S : Set ℝ}

abbrev Compensated (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (n₁ n₂ a b G L lam : ℝ) : Prop :=
  Transfers C law S n₁ n₂ (a + G) (b - L) (lam * n₂ / n₁) L

noncomputable abbrev due (n₁ n₂ a b G L lam : ℝ) : ℝ := star (a + G) (b - L) (lam * n₂ / n₁) L

theorem leak (h₁ : 0 < n₁) : n₁ * (lam * n₂ / n₁) = lam * n₂ := by field_simp

variable (H : Compensated C law S n₁ n₂ a b G L lam) (hR : lR ∈ C.feasible)
  (hg : ∀ T ∈ S, OnLots C (C.welfare (law T)) (C.welfare lR) univ ![n₁, n₂]
    (lev (a + G) (b - L) (lam * n₂ / n₁) T) ![a, b])
include H hg

theorem refusal_rejected (hL : 0 < L) (hlam : 1 ≤ lam) (hG : lam * (n₂ * L) < n₁ * G) :
    C.Superior (law (due n₁ n₂ a b G L lam)) lR := by
  have h1 := H.hp
  refine (superior_iff (hg _ H.level)).2 (star_sup_refusal H.hp H.hq H.hk ?_ hL ?_)
  · rw [leak h1]; nlinarith [H.hq]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h1]; linarith

include hR

theorem compensation_iff (hlam : 1 < lam) (hG : lam * (n₂ * L) < n₁ * G) {T : ℝ} (hT : T ∈ S) :
    C.JustifiedWithin (insert lR (law '' S)) (law T) ↔ T ≤ due n₁ n₂ a b G L lam := by
  have h1 := H.hp
  have hl : n₂ < n₁ * (lam * n₂ / n₁) := by rw [leak h1]; nlinarith [H.hq]
  rw [← justified_iff H hl hT]
  refine ⟨fun h => ⟨h.1, ⟨T, hT, rfl⟩, fun l hl hl' => h.2.2 l hl (Or.inr hl')⟩,
    fun h => ⟨h.1, Or.inr h.2.1, fun l hl' hm => ?_⟩⟩
  rcases hm with rfl | hm
  · rw [superior_iff (hg T hT).symm]
    refine refusal_not_sup H.hp hl.le ?_ (H.range T hT).2
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1]; linarith
  · exact h.2.2 l hl' hm

end Compensation

section CleanUp

variable {W : World} {C : Contract W}

def fundLev (w d c r x : ℝ) : Fin 2 → ℝ := ![w - r * (c - x), w + d - x - r * (c - x)]

theorem part_iff {P Q w d c r : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hr0 : 0 < r) (hr1 : r < 1)
    (hrev : Q < (P + Q) * r) {law : ℝ → C.Law} (hf : ∀ x, 0 ≤ x → x ≤ c → law x ∈ C.feasible)
    (hg : ∀ x x', 0 ≤ x → x ≤ c → 0 ≤ x' → x' ≤ c →
      OnLots C (C.welfare (law x)) (C.welfare (law x')) univ ![P, Q] (fundLev w d c r x) (fundLev w d c r x'))
    (hc : 0 < c) {x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    C.JustifiedWithin (law '' Set.Icc 0 c) (law x) ↔ max 0 (min d c) ≤ x := by
  have hr : 0 < 1 - r := sub_pos.2 hr1
  have hr' := hr.ne'
  have e : ∀ x, lev w (w + d - c) (r / (1 - r)) ((1 - r) * (c - x)) = fundLev w d c r x := by
    intro x
    have h : r / (1 - r) * ((1 - r) * (c - x)) = r * (c - x) := by field_simp
    funext i
    fin_cases i
    · simp only [lev, fundLev, h]; rfl
    · show w + d - c + (1 - r) * (c - x) = w + d - x - r * (c - x); ring
  have hback : ∀ T, c - T / (1 - r) = c - T / (1 - r) ∧ (1 - r) * (c - (c - T / (1 - r))) = T :=
    fun T => ⟨rfl, by field_simp; ring⟩
  have hrange : ∀ T, 0 ≤ T → T ≤ (1 - r) * c → 0 ≤ c - T / (1 - r) ∧ c - T / (1 - r) ≤ c := fun T h0 h1 =>
    ⟨by rw [sub_nonneg, div_le_iff₀ hr]; linarith, by linarith [div_nonneg h0 hr.le]⟩
  have hM : 0 < (1 - r) * c := mul_pos hr hc
  have hk : 0 < r / (1 - r) := div_pos hr0 hr
  have H : Transfers C (fun T => law (c - T / (1 - r))) (Set.Icc 0 ((1 - r) * c)) P Q w (w + d - c) (r / (1 - r))
      ((1 - r) * c) := by
    refine ⟨hP, hQ, hk, fun T h => h, ⟨star_nonneg, star_le hM.le⟩,
      fun T h => hf _ (hrange T h.1 h.2).1 (hrange T h.1 h.2).2, fun T h T' h' => ?_⟩
    have := hg _ _ (hrange T h.1 h.2).1 (hrange T h.1 h.2).2 (hrange T' h'.1 h'.2).1 (hrange T' h'.1 h'.2).2
    rwa [← e, ← e, (hback T).2, (hback T').2] at this
  have hset : (fun T => law (c - T / (1 - r))) '' Set.Icc 0 ((1 - r) * c) = law '' Set.Icc 0 c := by
    ext l
    constructor
    · rintro ⟨T, h, rfl⟩; exact ⟨_, ⟨(hrange T h.1 h.2).1, (hrange T h.1 h.2).2⟩, rfl⟩
    · rintro ⟨x, h, rfl⟩
      refine ⟨(1 - r) * (c - x), ⟨mul_nonneg hr.le (by linarith [h.2]), by nlinarith [h.1]⟩, ?_⟩
      show law (c - (1 - r) * (c - x) / (1 - r)) = law x
      congr 1; field_simp; ring
  have hT : (1 - r) * (c - x) ∈ Set.Icc 0 ((1 - r) * c) := ⟨mul_nonneg hr.le (by linarith), by nlinarith⟩
  have hJ := justified_iff H (by rw [mul_div_assoc', lt_div_iff₀ hr]; linarith) hT
  rw [hset] at hJ
  have e2 : law (c - (1 - r) * (c - x) / (1 - r)) = law x := by congr 1; field_simp; ring
  simp only [e2] at hJ
  rw [hJ]
  have hq : (w - (w + d - c)) / (1 + r / (1 - r)) = (1 - r) * (c - d) := by
    have : 1 + r / (1 - r) = 1 / (1 - r) := by field_simp; ring
    rw [this]; field_simp; ring
  unfold star
  rw [hq]
  constructor
  · intro h
    rcases le_max_iff.1 h with h | h
    · have : c ≤ x := by nlinarith
      exact max_le hx0 ((min_le_right _ _).trans this)
    · have := h.trans (min_le_right _ _)
      exact max_le hx0 ((min_le_left _ _).trans (by nlinarith))
  · intro h
    have h2 := (max_le_iff.1 h).2
    rcases min_le_iff.1 h2 with h2 | h2
    · exact le_max_of_le_right (le_min (by nlinarith) (by nlinarith))
    · refine le_max_of_le_left ?_
      nlinarith

open Classical in

theorem whole_rest_superior [Nonempty C.State] {w : C.State → W.Being → ℝ} {β : W.Being → ℝ} {c : ℝ} {j b₀ : W.Being} {law : ℝ → C.Law}
    (hlaw : ∀ x s b, C.welfare (law x) s b = w s b - β b * (c - x) - if b = j then x else 0) (hβ : ∀ b, 0 ≤ β b)
    (hj : 1 ≤ β j) (hb : b₀ ≠ j) (hb₀ : 0 < β b₀) {x : ℝ} (hx : x < c) : C.Superior (law c) (law x) := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, Classical.arbitrary _, b₀, ?_⟩
  · rw [hlaw, hlaw]
    by_cases h : b = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; nlinarith
    · rw [ite_eq_right h, ite_eq_right h]; nlinarith [mul_nonneg (hβ b) (sub_pos.2 hx).le]
  · rw [hlaw, hlaw, ite_eq_right hb, ite_eq_right hb]
    nlinarith [mul_pos hb₀ (sub_pos.2 hx)]

end CleanUp

namespace Example

open Checks.TwoOffices (world)

def side (b : Fin 5) : Fin 2 := if b = 0 then 0 else 1

theorem onLots {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop} {l l' : Law}
    {x y : Fin 2 → ℝ} (h : ∀ s b, w l s b = if b = 0 ∨ b = 1 ∨ b = 2 then x (side b) else 20)
    (h' : ∀ s b, w l' s b = if b = 0 ∨ b = 1 ∨ b = 2 then y (side b) else 20) :
    OnLots (SmallTable.mk w free) ((SmallTable.mk w free).welfare l) ((SmallTable.mk w free).welfare l') univ
      ![3, 6] x y := by
  refine ⟨fun _ => 1, fun _ φ => 6 * φ 20, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · refine (SmallTable.valueP_eq T φ (w l)).trans ?_
    simp only [h, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, side]
    simp; ring
  · refine (SmallTable.valueP_eq T φ (w l')).trans ?_
    simp only [h', Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, side]
    simp; ring

noncomputable def wC : Option ℝ → Fin 3 → Fin 5 → ℝ
  | none, _, b => if b = 0 ∨ b = 1 ∨ b = 2 then ![0, 7] (side b) else 20
  | some T, _, b => if b = 0 ∨ b = 1 ∨ b = 2 then lev (0 + 10) (7 - 2) (2 * 6 / 3) T (side b) else 20

noncomputable abbrev cC : Contract world := SmallTable.mk wC

theorem feasible_all (l : Option ℝ) : l ∈ cC.feasible := Set.mem_univ l

theorem lots (T T' : ℝ) : OnLots cC (cC.welfare (some T)) (cC.welfare (some T')) univ ![3, 6]
    (lev (0 + 10) (7 - 2) (2 * 6 / 3) T) (lev (0 + 10) (7 - 2) (2 * 6 / 3) T') :=
  onLots (w := wC) (l := some T) (l' := some T') (fun _ _ => rfl) fun _ _ => rfl

theorem lots_refusal (T : ℝ) : OnLots cC (cC.welfare (some T)) (cC.welfare none) univ ![3, 6]
    (lev (0 + 10) (7 - 2) (2 * 6 / 3) T) ![0, 7] :=
  onLots (w := wC) (l := some T) (l' := none) (fun _ _ => rfl) fun _ _ => rfl

def lawC (T : ℝ) : cC.Law := some T

theorem compensated : Transfers cC lawC (Set.Icc 0 2) 3 6 (0 + 10) (7 - 2) (2 * 6 / 3) 2 := by
  constructor
  · norm_num
  · norm_num
  · norm_num
  · exact fun _ h => h
  · exact ⟨star_nonneg, star_le (by norm_num)⟩
  · exact fun T _ => feasible_all (some T)
  · exact fun T _ T' _ => lots T T'

theorem due_eq : due 3 6 0 7 10 2 2 = 1 := by unfold due star; norm_num

theorem losers_more_numerous {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 2) :
    (cC.JustifiedWithin (insert (none : Option ℝ) (lawC '' Set.Icc 0 2)) (lawC T) ↔ T ≤ 1) ∧
      cC.Superior (lawC 1) (none : Option ℝ) ∧
        ¬ cC.JustifiedWithin (insert (none : Option ℝ) (lawC '' Set.Icc 0 2)) (lawC 2) := by
  have hk : ∀ T ∈ Set.Icc (0 : ℝ) 2,
      (cC.JustifiedWithin (insert (none : Option ℝ) (lawC '' Set.Icc 0 2)) (lawC T) ↔ T ≤ due 3 6 0 7 10 2 2) :=
    fun T h => compensation_iff (C := cC) (law := lawC) (lR := (none : Option ℝ)) compensated (feasible_all none)
      (fun T _ => lots_refusal T) one_lt_two (by norm_num) h
  have hr : cC.Superior (lawC (due 3 6 0 7 10 2 2)) (none : Option ℝ) :=
    refusal_rejected (C := cC) (law := lawC) (lR := (none : Option ℝ)) compensated (fun T _ => lots_refusal T)
      two_pos one_le_two (by norm_num)
  have h2 := hk 2 (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩)
  have h1 := hk T hT
  simp only [due_eq] at hr h1 h2
  exact ⟨h1, hr, fun h => absurd (h2.1 h) (by norm_num)⟩

theorem saturated : star 3 0 2 3 = 1 ∧
    Sup univ ![1, 1] (fun i => -min 1 (max (3 - lev 3 0 2 0 i) 0)) (fun i => -min 1 (max (3 - lev 3 0 2 1 i) 0)) := by
  refine ⟨by unfold star; norm_num, sup_of_le (weights_nonneg one_pos one_pos) (fun i _ => ?_) (mem_univ 0) (by simp) ?_⟩
  · fin_cases i <;> norm_num [lev]
  · norm_num [lev]

theorem unweighed_table (x : ℝ) (hx : 0 < x) :
    ¬ Sup univ ![1 / 2, 1] (fundLev 0 1 1 (2 / 5) x) (fundLev 0 1 1 (2 / 5) 0) := by
  intro h
  have := h.1.mean
  simp only [Fin.sum_univ_two, fundLev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

theorem unweighed_fails : 1 < ((2 : ℝ) + 1) * (2 / 5) ∧ max 0 (min (1 : ℝ) 1) = 1 ∧ ¬ (1 : ℝ) < (1 / 2 + 1) * (2 / 5) ∧
    ∀ x, 0 < x → ¬ Sup univ ![1 / 2, 1] (fundLev 0 1 1 (2 / 5) x) (fundLev 0 1 1 (2 / 5) 0) :=
  ⟨by norm_num, by norm_num, by norm_num, unweighed_table⟩

noncomputable def wF : ℝ → Fin 3 → Fin 5 → ℝ := fun x _ b =>
  if b = 0 ∨ b = 1 ∨ b = 2 then ![fundLev 5 1 2 (1 / 2) x 1, fundLev 5 1 2 (1 / 2) x 0] (side b) else 20

theorem swap_lots {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ} {p q a b c d : ℝ}
    (h : OnLots C u v univ ![p, q] ![a, b] ![c, d]) : OnLots C u v univ ![q, p] ![b, a] ![d, c] := by
  obtain ⟨k, r, h⟩ := h
  refine ⟨k, r, h.mono fun T hT => ⟨hT.1, fun φ => ?_⟩⟩
  have := hT.2 φ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
  rw [this.1, this.2]
  constructor <;> ring

theorem clean_up {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2) :
    (SmallTable.mk wF : Contract world).JustifiedWithin ((fun x => x) '' Set.Icc 0 2) x ↔ 1 ≤ x := by
  have := part_iff (C := (SmallTable.mk wF : Contract world)) (law := fun x => x) (P := 6) (Q := 3) (w := 5) (d := 1)
    (c := 2) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ => Set.mem_univ _) (fun x x' _ _ _ _ => by
      have := swap_lots (onLots (w := wF) (free := fun _ _ => True) (l := x) (l' := x')
        (x := ![fundLev 5 1 2 (1 / 2) x 1, fundLev 5 1 2 (1 / 2) x 0])
        (y := ![fundLev 5 1 2 (1 / 2) x' 1, fundLev 5 1 2 (1 / 2) x' 0]) (fun _ _ => rfl) fun _ _ => rfl)
      have e : ∀ x, ![fundLev 5 1 2 (1 / 2) x 0, fundLev 5 1 2 (1 / 2) x 1] = fundLev 5 1 2 (1 / 2) x := fun x => by
        funext i; fin_cases i <;> rfl
      rwa [e, e] at this) (by norm_num) hx0 hx
  rw [this]; norm_num

end Example

end Lex.LeakyTransfer
