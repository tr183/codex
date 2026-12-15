import Lex.CompelledDonation
import Lex.Obligations
import Lex.PremiseFacts
import Lex.General.Thresholds

open Finset Filter

namespace Lex
namespace RankFree

open Classical HybridRisk

theorem two_le_sorted {φ : ℝ → ℝ} (hφ : Chooser φ) {m M m' M' : ℝ} (hmM' : m' ≤ M') (hm : m ≤ m')
    (hs : m + M ≤ m' + M') : φ m + φ M ≤ φ m' + φ M' := by
  rcases le_total M M' with hMM | hMM
  · linarith [hφ.1 hm, hφ.1 hMM]
  · have hδ : 0 ≤ M - M' := by linarith
    have hmv : m ≤ M' := le_trans hm hmM'
    have h1 := Contract.incr_anti_add hφ.2 hmv hδ
    have h2 : φ (m + (M - M')) ≤ φ m' := hφ.1 (by linarith)
    have e : M' + (M - M') = M := by ring
    rw [e] at h1
    linarith

theorem two_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (hmin : min a b ≤ min a' b')
    (hsum : a + b ≤ a' + b') : φ a + φ b ≤ φ a' + φ b' :=
  General.Thresholds.pair_le hφ hmin hsum

theorem cautious_lt {a b a' b' : ℝ} (h : min a' b' < min a b) :
    min a' (min a b) + min b' (min a b) < min a (min a b) + min b (min a b) := by
  have ha : min a (min a b) = min a b := min_eq_right (min_le_left a b)
  have hb : min b (min a b) = min a b := min_eq_right (min_le_right a b)
  rw [ha, hb]
  rcases le_total a' b' with h' | h'
  · rw [min_eq_left h'] at h
    have e1 : min a' (min a b) = a' := min_eq_left h.le
    have e2 : min b' (min a b) ≤ min a b := min_le_right _ _
    linarith
  · rw [min_eq_right h'] at h
    have e1 : min b' (min a b) = b' := min_eq_left h.le
    have e2 : min a' (min a b) ≤ min a b := min_le_right _ _
    linarith

theorem two_iff {a b a' b' : ℝ} :
    (∀ φ, Chooser φ → φ a + φ b ≤ φ a' + φ b') ↔ (min a b ≤ min a' b' ∧ a + b ≤ a' + b') :=
  General.Thresholds.pair_iff

structure Sale where
  uS : ℝ
  uP : ℝ
  g : ℝ
  c : ℝ
  p : ℝ

namespace Sale

def e (S : Sale) : ℝ := S.p - S.c

def G (S : Sale) : ℝ := S.g - S.p

theorem price_cancels (S : Sale) : S.e + S.G = S.g - S.c := by unfold e G; ring

theorem sale_iff (S : Sale) :
    (∀ φ, Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G)) ↔
      (min S.uS S.uP ≤ min (S.uS + S.e) (S.uP + S.G) ∧ S.c ≤ S.g) := by
  rw [two_iff]
  have := S.price_cancels
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

theorem ban_iff (S : Sale) :
    (∀ φ, Chooser φ → φ (S.uS + S.e) + φ (S.uP + S.G) ≤ φ S.uS + φ S.uP) ↔
      (min (S.uS + S.e) (S.uP + S.G) ≤ min S.uS S.uP ∧ S.g ≤ S.c) := by
  rw [two_iff]
  have := S.price_cancels
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

theorem sale_pareto (S : Sale) (he : 0 ≤ S.e) (hG : 0 ≤ S.G) :
    ∀ φ, Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G) :=
  fun _ hφ => add_le_add (hφ.1 (by linarith)) (hφ.1 (by linarith))

theorem sale_of_seller_above (S : Sale) (hgc : S.c ≤ S.g) (hG : 0 ≤ S.G) (habove : S.uP ≤ S.uS + S.e) :
    ∀ φ, Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G) := by
  refine (S.sale_iff).2 ⟨?_, hgc⟩
  exact le_trans (min_le_right _ _) (le_min habove (by linarith))

theorem modelO_bare (S : Sale) (hG : S.G = 0) (he : S.e < 0) :
    ∀ φ, Chooser φ → φ (S.uS + S.e) + φ (S.uP + S.G) ≤ φ S.uS + φ S.uP := by
  refine (S.ban_iff).2 ⟨?_, ?_⟩
  · rw [hG, add_zero]
    exact min_le_min (by linarith) le_rfl
  · have := S.price_cancels; linarith

theorem sale_split (S : Sale) (hgc : S.c < S.g) (hlow : S.uS + S.e < min S.uS S.uP) :
    min (S.uS + S.e) (min S.uS S.uP) + min (S.uP + S.G) (min S.uS S.uP) <
        min S.uS (min S.uS S.uP) + min S.uP (min S.uS S.uP) ∧
      S.uS + S.uP < (S.uS + S.e) + (S.uP + S.G) := by
  refine ⟨cautious_lt (lt_of_le_of_lt (min_le_left _ _) hlow), ?_⟩
  have := S.price_cancels; linarith

end Sale

section Regime

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem sale_superior_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : CompelledDonation.Regime)
    {wB wS : C.State → W.Being → ℝ} {m : ℝ} (hB : ∀ b, ex C wB b = m) (hS : ∀ b, ex C wS b = m + R.net) :
    SuperiorH C cap wS wB ↔ R.v * R.g + R.h + R.d + R.a < R.q * (R.g - (1 + R.b) * R.c) :=
  CompelledDonation.compel_superior_iff hcap b₀ R hB hS

theorem ban_kept_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : CompelledDonation.Regime)
    {wB wS : C.State → W.Being → ℝ} {m : ℝ} (hB : ∀ b, ex C wB b = m) (hS : ∀ b, ex C wS b = m + R.net) :
    PrefersH C cap wB wS ↔ R.q * (R.g - (1 + R.b) * R.c) ≤ R.v * R.g + R.h + R.d + R.a :=
  CompelledDonation.ban_iff hcap b₀ R hB hS

theorem ban_kept_iff_loss (hcap : ∀ b, cap b) (b₀ : W.Being) (R : CompelledDonation.Regime)
    {wB wS : C.State → W.Being → ℝ} {m : ℝ} (hB : ∀ b, ex C wB b = m) (hS : ∀ b, ex C wS b = m + R.net) :
    PrefersH C cap wB wS ↔ R.q * R.g - (R.v * R.g + R.h + R.d + R.a) ≤ R.q * (1 + R.b) * R.c := by
  rw [ban_kept_iff hcap b₀ R hB hS]
  constructor <;> intro h <;> nlinarith

end Regime

section Refusal

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem pos_mono {b : W.Being} (hb : cap b) {wL wC : C.State → W.Being → ℝ} (hown : ex C wC b ≤ ex C wL b)
    (hothers : ∀ s a, a ≠ b → wC s a ≤ wL s a) {φ : ℝ → ℝ} (hφ : Chooser φ) (a : W.Being) :
    pos C cap φ wC a ≤ pos C cap φ wL a := by
  by_cases ha : a = b
  · subst ha
    simp only [pos, hb, ite_true]
    exact hφ.1 hown
  · unfold pos ex
    split_ifs
    · exact hφ.1 (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hothers s a ha) (C.prob_pos s).le)
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hothers s a ha)) (C.prob_pos s).le

theorem refusal_prefersH {b : W.Being} (hb : cap b) {wL wC : C.State → W.Being → ℝ}
    (hown : ex C wC b ≤ ex C wL b) (hothers : ∀ s a, a ≠ b → wC s a ≤ wL s a) : PrefersH C cap wL wC :=
  Filter.Eventually.of_forall fun _ _ hφ => Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (pos_mono hb hown hothers hφ a) (C.chance_pos a).le

theorem refusal_superiorH {b : W.Being} (hb : cap b) {wL wC : C.State → W.Being → ℝ}
    (hown : ex C wC b < ex C wL b) (hothers : ∀ s a, a ≠ b → wC s a ≤ wL s a) : SuperiorH C cap wL wC := by
  refine ⟨refusal_prefersH hb hown.le hothers, id, chooser_id, ?_⟩
  refine (eventually_ge_atTop (W.gen b)).mono fun T hT => ?_
  unfold valueH
  refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (pos_mono hb hown.le hothers chooser_id a)
    (C.chance_pos a).le) ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b)⟩
  simp only [pos, hb, ite_true, id]
  exact hown

theorem refusal_alike_iff (hcap : ∀ b, cap b) (b₀ : W.Being) {wL wC : C.State → W.Being → ℝ} {m ρ Δ D r : ℝ}
    (hC : ∀ a, ex C wC a = m) (hL : ∀ a, ex C wL a = m + ρ * (Δ - D) + r) :
    PrefersH C cap wL wC ↔ ρ * D ≤ ρ * Δ + r := by
  rw [CompelledDonation.alike_iff hcap b₀ hL hC]
  constructor <;> intro h <;> nlinarith

theorem refusal_pair_iff {uR uD Δ D : ℝ} :
    (∀ φ, Chooser φ → φ uR + φ uD ≤ φ (uR + Δ) + φ (uD - D)) ↔
      (min uR uD ≤ min (uR + Δ) (uD - D) ∧ D ≤ Δ) := by
  rw [two_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

end Refusal

section DoubleAgency

variable {W : World} {C : Contract W}

noncomputable def pBad (C : Contract W) (a : W.Being) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => C.bad s a), C.prob s

noncomputable def pBoth (C : Contract W) (a₁ a₂ : W.Being) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => C.bad s a₁ ∧ C.bad s a₂), C.prob s

def NotNegCorr (C : Contract W) (a₁ a₂ : W.Being) : Prop := pBad C a₁ * pBad C a₂ ≤ pBoth C a₁ a₂

theorem pBad_pos {a : W.Being} (ha : W.actor a) : 0 < pBad C a := by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) ha
  exact Finset.sum_pos' (fun s _ => (C.prob_pos s).le)
    ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, hs⟩, C.prob_pos s⟩

theorem exists_both {a₁ a₂ : W.Being} (hN : NotNegCorr C a₁ a₂) (h1 : W.actor a₁) (h2 : W.actor a₂) :
    ∃ s, C.bad s a₁ ∧ C.bad s a₂ := by
  have hp : 0 < pBoth C a₁ a₂ := lt_of_lt_of_le (mul_pos (pBad_pos h1) (pBad_pos h2)) hN
  obtain ⟨s, hs, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

theorem pBad_le_one (hP : ∑ s ∈ C.states, C.prob s = 1) (a : W.Being) : pBad C a ≤ 1 := by
  unfold pBad
  rw [← hP]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le

theorem nnc_of_together (hP : ∑ s ∈ C.states, C.prob s = 1) {a₁ a₂ : W.Being}
    (htog : ∀ s, C.bad s a₁ ↔ C.bad s a₂) : NotNegCorr C a₁ a₂ := by
  have e1 : pBoth C a₁ a₂ = pBad C a₁ := by
    unfold pBoth pBad
    congr 1
    exact Finset.filter_congr fun s _ => ⟨fun h => h.1, fun h => ⟨h, (htog s).1 h⟩⟩
  have e2 : pBad C a₂ = pBad C a₁ := by
    unfold pBad
    congr 1
    exact Finset.filter_congr fun s _ => (htog s).symm
  unfold NotNegCorr
  rw [e1, e2]
  have h0 : 0 ≤ pBad C a₁ := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  nlinarith [mul_nonneg h0 (sub_nonneg.2 (pBad_le_one hP a₁))]

variable {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}

theorem superior_of_nnc (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (h1 : W.actor a₁) (h2 : W.actor a₂) (hN : NotNegCorr C a₁ a₂) :
    C.Superior lC lI := by
  obtain ⟨s, hs1, hs2⟩ := exists_both hN h1 h2
  exact Contract.transfer_superior hxy hch h.winner h.loser h.nonneg h.means h.rest ⟨s, h.bites s hs1 hs2⟩

theorem not_justified_of_nnc (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (h1 : W.actor a₁) (h2 : W.actor a₂) (hN : NotNegCorr C a₁ a₂)
    (hf : lC ∈ C.feasible) : ¬ C.Justified lI :=
  Contract.not_justified_of_superior hf (superior_of_nnc h hxy hch h1 h2 hN)

end DoubleAgency

theorem deterred_one_of {g α F s : ℝ} (hα : α ≤ 1) (hF : 0 ≤ F) (h : Criminal.Deterred g α F s) :
    Criminal.Deterred g 1 F s := by
  unfold Criminal.Deterred at *
  nlinarith [mul_le_mul_of_nonneg_right hα hF]

theorem share_gap {g α F : ℝ} (hlo : α * F < g) (hhi : g ≤ F) :
    Criminal.Deterred g 1 F 0 ∧ ¬ Criminal.Deterred g α F 0 := by
  unfold Criminal.Deterred
  constructor
  · linarith
  · intro h; linarith

theorem entity5 (g F p q : ℝ) :
    ((Criminal.Deterred g 1 F 0 ↔ g ≤ F) ∧ (0 < g → ¬ Criminal.Deterred g 0 F 0)) ∧
      (p ^ 2 ≤ q ↔ 0 ≤ q - p * p) :=
  ⟨Lineages.liability_follows_decider g F, PremiseFacts.twoKey_iff⟩

end RankFree
end Lex
