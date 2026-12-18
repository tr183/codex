import Lex.Basic
import Lex.FloorCases

noncomputable section

namespace Lex
namespace ReversedLots

def lotValue (φ : ℝ → ℝ) (p i b l q : ℝ) : ℝ :=
  φ (p - (1 - q) * b) + q * φ (i - l) + (1 - q) * φ i

def Beats (p i b l q' q : ℝ) : Prop :=
  (∀ φ, Chooser φ → lotValue φ p i b l q ≤ lotValue φ p i b l q') ∧
    ∃ φ, Chooser φ ∧ lotValue φ p i b l q < lotValue φ p i b l q'

def Survives (p i b l q : ℝ) : Prop :=
  q ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q' ∈ Set.Icc (0 : ℝ) 1, ¬ Beats p i b l q' q

theorem three_point {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    (z - y) * φ x + (y - x) * φ z ≤ (z - x) * φ y := by
  have h := (hφ.neg).secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ z) hxy hyz
  simp only [Pi.neg_apply] at h
  linarith

theorem secant_anti {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x₁ y₁ x₂ y₂ : ℝ} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (y₁ - x₁) * (φ y₂ - φ x₂) ≤ (y₂ - x₂) * (φ y₁ - φ x₁) := by

  have s1 : (y₂ - x₁) * (φ y₂ - φ x₂) ≤ (y₂ - x₂) * (φ y₂ - φ x₁) := by
    rcases eq_or_lt_of_le hx with e | hlt
    · subst e; exact le_rfl
    · have := three_point hφ hlt h₂
      nlinarith

  have s2 : (y₁ - x₁) * (φ y₂ - φ x₁) ≤ (y₂ - x₁) * (φ y₁ - φ x₁) := by
    rcases eq_or_lt_of_le hy with e | hlt
    · subst e; exact le_rfl
    · have := three_point hφ h₁ hlt
      nlinarith
  have hpos : 0 < y₂ - x₁ := by linarith
  have a1 := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ y₁ - x₁)
  have a2 := mul_le_mul_of_nonneg_left s2 (by linarith : (0 : ℝ) ≤ y₂ - x₂)
  have key : (y₂ - x₁) * ((y₁ - x₁) * (φ y₂ - φ x₂)) ≤ (y₂ - x₁) * ((y₂ - x₂) * (φ y₁ - φ x₁)) := by
    nlinarith
  exact le_of_mul_le_mul_left key hpos

section Lots

variable {p i b l : ℝ}

theorem lot_le_continuing {φ : ℝ → ℝ} (hφ : Chooser φ) (hb : 0 < b) (hbl : b ≤ l) (hgap : i - l < p - b)
    {q : ℝ} (hq0 : 0 ≤ q) (hcut : b * (1 - q) ≤ (p - b) - (i - l)) :
    lotValue φ p i b l q ≤ lotValue φ p i b l 0 := by
  unfold lotValue
  rcases eq_or_lt_of_le hq0 with e | hq
  · subst e; simp
  set A := p - b with hA
  set k := p - (1 - q) * b with hk
  have hAk : A < k := by rw [hA, hk]; nlinarith
  have hkA : k - A = q * b := by rw [hA, hk]; ring
  have hD : 0 ≤ φ k - φ A := by linarith [hφ.1 hAk.le]
  have hl : 0 < l := lt_of_lt_of_le hb hbl

  have main : φ k - φ A ≤ q * (φ i - φ (i - l)) := by
    rcases le_or_gt i k with hik | hki
    · have h := secant_anti hφ.2 (x₁ := i - l) (y₁ := i) (x₂ := A) (y₂ := k) (by linarith) hAk hgap.le hik
      rw [hkA] at h
      have h' : b * (φ k - φ A) ≤ (q * b) * (φ i - φ (i - l)) := by
        have : (i - (i - l)) = l := by ring
        rw [this] at h
        nlinarith
      have : b * (φ k - φ A) ≤ b * (q * (φ i - φ (i - l))) := by linarith
      exact le_of_mul_le_mul_left this hb
    · have h := secant_anti hφ.2 (x₁ := i - l) (y₁ := k) (x₂ := A) (y₂ := k) (by linarith) hAk hgap.le le_rfl
      rw [hkA] at h
      have hlen : b ≤ k - (i - l) := by rw [hk]; nlinarith
      have hmono : φ k ≤ φ i := hφ.1 hki.le
      have h' : b * (φ k - φ A) ≤ (q * b) * (φ i - φ (i - l)) := by nlinarith
      have : b * (φ k - φ A) ≤ b * (q * (φ i - φ (i - l))) := by linarith
      exact le_of_mul_le_mul_left this hb
  have e0 : p - (1 - 0) * b = A := by rw [hA]; ring
  rw [e0]
  nlinarith

theorem util_strict (hbl : b < l) {q : ℝ} (hq : 0 < q) :
    lotValue id p i b l q < lotValue id p i b l 0 := by
  unfold lotValue; simp only [id]; nlinarith

theorem util_prefers_lower (hbl : b < l) {q q' : ℝ} (hqq : q < q') :
    lotValue id p i b l q' < lotValue id p i b l q := by
  unfold lotValue; simp only [id]; nlinarith

theorem capped_prefers_higher (hb : 0 < b) (hbl : b ≤ l) (hgap : i - l < p - b) {q q' : ℝ} (hq0 : 0 ≤ q)
    (hqq : q' < q)
    (hcut : (p - b) - (i - l) < b * (1 - q)) :
    lotValue (fun x => min x (p - (1 - q) * b)) p i b l q' <
      lotValue (fun x => min x (p - (1 - q) * b)) p i b l q := by
  unfold lotValue
  set k := p - (1 - q) * b with hk
  have h1 : min (p - (1 - q') * b) k = p - (1 - q') * b := min_eq_left (by rw [hk]; nlinarith)
  have h2 : min k k = k := min_self k
  have h3 : min (i - l) k = i - l := min_eq_left (by rw [hk]; nlinarith)
  have h4 : min i k = k := min_eq_right (by rw [hk]; nlinarith)
  beta_reduce
  rw [h1, h2, h3, h4]
  have : 0 < q - q' := by linarith
  have : 0 < b - ((p - b) - (i - l)) - q * b := by nlinarith
  rw [hk]; nlinarith

theorem cappedA_strict (hb : 0 < b) (hl : 0 < l) (hgap : i - l < p - b) {q : ℝ} (hq : 0 < q) :
    lotValue (fun x => min x (p - b)) p i b l q < lotValue (fun x => min x (p - b)) p i b l 0 := by
  unfold lotValue
  beta_reduce
  have h1 : min (p - (1 - q) * b) (p - b) = p - b := min_eq_right (by nlinarith [hq.le])
  have h1' : min (p - (1 - 0) * b) (p - b) = p - b := by norm_num
  have h3 : min (i - l) (p - b) = i - l := min_eq_left hgap.le
  have h4 : i - l < min i (p - b) := lt_min (by linarith) hgap
  rw [h1, h1', h3]
  nlinarith

theorem capped_prefers_lower (hb : 0 < b) (hl : 0 < l) (hgap : i - l < p - b) {q q' : ℝ} (hq0 : 0 ≤ q)
    (hqq : q < q') :
    lotValue (fun x => min x (p - (1 - q) * b)) p i b l q' <
      lotValue (fun x => min x (p - (1 - q) * b)) p i b l q := by
  unfold lotValue
  beta_reduce
  set k := p - (1 - q) * b with hk
  have hk0 : i - l < k := by rw [hk]; nlinarith
  have h1 : min (p - (1 - q') * b) k = k := min_eq_right (by rw [hk]; nlinarith)
  have h2 : min k k = k := min_self k
  have h3 : min (i - l) k = i - l := min_eq_left hk0.le
  have h4 : i - l < min i k := lt_min (by linarith) hk0
  rw [h1, h2, h3]
  nlinarith

theorem survives_iff (hb : 0 < b) (hbl : b ≤ l) (hgap : i - l < p - b) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Survives p i b l q ↔ q = 0 ∨ (p - b) - (i - l) < b * (1 - q) := by
  constructor
  · rintro ⟨-, hs⟩
    by_contra hcon
    rw [not_or, not_lt] at hcon
    obtain ⟨hq0, hcut⟩ := hcon
    have hqpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
    apply hs 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨fun φ hφ => lot_le_continuing hφ hb hbl hgap hq.1 hcut, _, chooser_min (p - b),
      cappedA_strict hb (lt_of_lt_of_le hb hbl) hgap hqpos⟩
  · intro h
    refine ⟨hq, fun q' hq' hbeat => ?_⟩
    have hall := hbeat.1
    rcases lt_trichotomy q' q with hlt | heq | hgt
    · rcases h with h0 | hcut
      · rw [h0] at hlt; linarith [hq'.1]
      · have := hall _ (chooser_min (p - (1 - q) * b))
        linarith [capped_prefers_higher hb hbl hgap hq.1 hlt hcut]
    · subst heq
      obtain ⟨φ, -, hφ⟩ := hbeat.2
      exact lt_irrefl _ hφ
    · have := hall _ (chooser_min (p - (1 - q) * b))
      linarith [capped_prefers_lower hb (lt_of_lt_of_le hb hbl) hgap hq.1 hgt]

theorem ending_rejected (hb : 0 < b) (hbl : b ≤ l) (hgap : i - l < p - b) : ¬ Survives p i b l 1 := by
  rw [survives_iff hb hbl hgap ⟨zero_le_one, le_rfl⟩]
  rintro (h | h)
  · norm_num at h
  · nlinarith

theorem some_lot_survives_iff (hb : 0 < b) (hbl : b ≤ l) (hgap : i - l < p - b) :
    (∃ q, 0 < q ∧ Survives p i b l q) ↔ (p - b) - (i - l) < b := by
  constructor
  · rintro ⟨q, hq, hs⟩
    have hq1 := hs.1.2
    rcases (survives_iff hb hbl hgap hs.1).1 hs with h | h
    · linarith
    · nlinarith
  · intro h
    set g := (p - b) - (i - l)
    refine ⟨(b - g) / (2 * b), by apply div_pos <;> linarith, ?_⟩
    have hq1 : (b - g) / (2 * b) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hq0 : 0 ≤ (b - g) / (2 * b) := by apply div_nonneg <;> linarith
    rw [survives_iff hb hbl hgap ⟨hq0, hq1⟩]
    right
    have : b * (1 - (b - g) / (2 * b)) = (b + g) / 2 := by field_simp; ring
    rw [this]; linarith

theorem instance_survives : Survives (528 / 23) (288 / 17) 23 38 (1 / 16) := by
  rw [survives_iff (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩]
  right; norm_num

theorem equal_losses_none {φ : ℝ → ℝ} (hφ : Chooser φ) {q : ℝ} (hq0 : 0 ≤ q) :
    lotValue φ 3 1 1 1 q ≤ lotValue φ 3 1 1 1 0 :=
  lot_le_continuing hφ (by norm_num) le_rfl (by norm_num) hq0 (by nlinarith)

def guarantee (p i b l q : ℝ) : ℝ :=
  if q = 0 then min (p - b) i else if q = 1 then min p (i - l) else min (min (p - b) i) (min p (i - l))

theorem lot_guarantee_lt (hl : 0 < l) (hgap : i - l < p - b) {q : ℝ} (hq : 0 < q) :
    guarantee p i b l q < guarantee p i b l 0 := by
  have hlow : min p (i - l) < min (p - b) i := by
    have : min p (i - l) ≤ i - l := min_le_right _ _
    exact lt_of_le_of_lt this (lt_min hgap (by linarith))
  unfold guarantee
  simp only [hq.ne', ↓reduceIte]
  split_ifs
  · exact hlow
  · exact lt_of_le_of_lt (min_le_right _ _) hlow

theorem floor_keeps_continuing (hl : 0 < l) (hgap : i - l < p - b) (S : Set ℝ) (hS : S ⊆ Set.Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) ∈ S) :
    InstitutionChoice.undomL (FloorCases.tied fun q => guarantee p i b l 0 ≤ guarantee p i b l q) S = {0} := by
  rw [FloorCases.undom_tied_of_pass (fun q => guarantee p i b l 0 ≤ guarantee p i b l q) S ⟨0, h0, le_rfl⟩]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, hle⟩
    by_contra hne
    have hpos : 0 < q := lt_of_le_of_ne (hS hq).1 (Ne.symm hne)
    exact absurd hle (not_le.2 (lot_guarantee_lt hl hgap hpos))
  · rintro rfl; exact ⟨h0, le_rfl⟩

theorem equal_losses_lot_survives : Survives (3 / 2) 1 1 1 (1 / 4) := by
  rw [survives_iff (by norm_num) le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩]
  right; norm_num

end Lots

end ReversedLots
end Lex
