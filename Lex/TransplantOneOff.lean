import Lex.Unverifiable

open Finset Set

namespace Lex.TransplantOneOff

variable {ι : Type*} [Fintype ι]

def banV (n N t : ℝ) (g : ι → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ i, N * t * φ (-(g i)) + (n - ∑ _i : ι, N * t) * φ 0

def permV (n N t b h d : ℝ) (s g : ι → ℝ) (φ : ℝ → ℝ) : ℝ :=
  N * (1 + b) * φ (-(h + d)) + ∑ i, N * t * (1 - s i) * φ (-(g i + d)) +
    (n - N * (1 + b) - ∑ i, N * t * (1 - s i)) * φ (-d)

def gain (t : ℝ) (s g : ι → ℝ) : ℝ := t * ∑ i, s i * g i

def yield (t b h : ℝ) (s g : ι → ℝ) : ℝ := gain t s g - (1 + b) * h

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) {g h : ℝ} (hg : 0 ≤ g) (hgh : g ≤ h) (hh : 0 < h) :
    h * (φ 0 - φ (-g)) ≤ g * (φ 0 - φ (-h)) := by
  have tp := KillingRegime.three_point hφ (x := 0) (y := g) (z := h) hg hgh hh
  simp only [neg_zero, sub_zero] at tp
  nlinarith [tp]

theorem permV_le_nodread {n N t b h d : ℝ} {s g : ι → ℝ} (hs1 : ∀ i, s i ≤ 1) (ht : 0 ≤ t) (hN : 0 ≤ N)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hfit : N * (1 + b) + ∑ i, N * t * (1 - s i) ≤ n) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    permV n N t b h d s g φ ≤ permV n N t b h 0 s g φ := by
  unfold permV
  simp only [add_zero, neg_zero]
  have m1 : φ (-(h + d)) ≤ φ (-h) := hφ.1 (by linarith)
  have m3 : φ (-d) ≤ φ 0 := hφ.1 (by linarith)
  have hw : ∀ i, 0 ≤ N * t * (1 - s i) := fun i => mul_nonneg (mul_nonneg hN ht) (by linarith [hs1 i])
  have e1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hN (by linarith : (0 : ℝ) ≤ 1 + b))
  have e2 : ∑ i, N * t * (1 - s i) * φ (-(g i + d)) ≤ ∑ i, N * t * (1 - s i) * φ (-(g i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (hw i)
  have e3 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ n - N * (1 + b) - ∑ i, N * t * (1 - s i) by linarith)
  linarith

theorem ban_sub_perm (n N t b h : ℝ) (s g : ι → ℝ) (φ : ℝ → ℝ) :
    banV n N t g φ - permV n N t b h 0 s g φ =
      N * (1 + b) * (φ 0 - φ (-h)) - N * t * ∑ i, s i * (φ 0 - φ (-(g i))) := by
  unfold banV permV
  simp only [add_zero, neg_zero]
  have h1 : ∑ i, N * t * φ (-(g i)) - ∑ i, N * t * (1 - s i) * φ (-(g i)) =
      ∑ i, N * t * s i * φ (-(g i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ _i : ι, N * t - ∑ i, N * t * (1 - s i) = ∑ i, N * t * s i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : N * t * ∑ i, s i * (φ 0 - φ (-(g i))) =
      (∑ i, N * t * s i) * φ 0 - ∑ i, N * t * s i * φ (-(g i)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  linear_combination h1 - φ 0 * h2

theorem ban_of_gain_le {n N t b h d : ℝ} {s g : ι → ℝ} (hh : 0 < h) (hg0 : ∀ i, 0 ≤ g i) (hgh : ∀ i, g i ≤ h)
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) (ht : 0 ≤ t) (hN : 0 ≤ N) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hfit : N * (1 + b) + ∑ i, N * t * (1 - s i) ≤ n) (hY : gain t s g ≤ (1 + b) * h)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : permV n N t b h d s g φ ≤ banV n N t g φ := by
  refine le_trans (permV_le_nodread hs1 ht hN hb hd hfit hφ) ?_
  have key := ban_sub_perm n N t b h s g φ
  have hc : 0 ≤ φ 0 - φ (-h) := by have := hφ.1 (show -h ≤ 0 by linarith); linarith

  have s3 : h * ∑ i, s i * (φ 0 - φ (-(g i))) ≤ (∑ i, s i * g i) * (φ 0 - φ (-h)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have c := mul_le_mul_of_nonneg_left (chord hφ (hg0 i) (hgh i) hh) (hs0 i)
    nlinarith [c]
  unfold gain at hY
  have s4 : t * ((∑ i, s i * g i) * (φ 0 - φ (-h))) ≤ (1 + b) * h * (φ 0 - φ (-h)) := by
    have := mul_le_mul_of_nonneg_right hY hc
    nlinarith [this]
  have s5 : h * (N * t * ∑ i, s i * (φ 0 - φ (-(g i))) ) ≤ h * (N * (1 + b) * (φ 0 - φ (-h))) := by
    have a1 := mul_le_mul_of_nonneg_left s3 (mul_nonneg hN ht)
    have a2 := mul_le_mul_of_nonneg_left s4 hN
    nlinarith [a1, a2]
  have s6 : N * t * ∑ i, s i * (φ 0 - φ (-(g i))) ≤ N * (1 + b) * (φ 0 - φ (-h)) :=
    le_of_mul_le_mul_left s5 hh
  linarith

theorem util_eq (n N t b h d : ℝ) (s g : ι → ℝ) :
    banV n N t g id - permV n N t b h d s g id = n * d - N * yield t b h s g := by
  unfold banV permV yield gain
  simp only [id_eq]
  have h1 : ∑ i, N * t * -(g i) - ∑ i, N * t * (1 - s i) * -(g i + d) =
      ∑ i, (-(N * t) * (s i * g i) + d * (N * t * (1 - s i))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (-(N * t) * (s i * g i) + d * (N * t * (1 - s i))) =
      -(N * t) * ∑ i, s i * g i + d * ∑ i, N * t * (1 - s i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  linear_combination h1 + h2

theorem util_iff (n N t b h d : ℝ) (s g : ι → ℝ) :
    banV n N t g id < permV n N t b h d s g id ↔ n * d < N * yield t b h s g := by
  have := util_eq n N t b h d s g
  constructor <;> intro h' <;> linarith

theorem ban_all_iff {n N t b h : ℝ} {s g : ι → ℝ} (hh : 0 < h) (hg0 : ∀ i, 0 ≤ g i) (hgh : ∀ i, g i ≤ h)
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) (ht : 0 ≤ t) (hN : 0 < N) (hb : 0 ≤ b)
    (hfit : N * (1 + b) + ∑ i, N * t * (1 - s i) ≤ n) :
    (∀ φ, Chooser φ → permV n N t b h 0 s g φ ≤ banV n N t g φ) ↔ gain t s g ≤ (1 + b) * h := by
  constructor
  · intro H
    have h0 := H id chooser_id
    have e := util_eq n N t b h 0 s g
    unfold yield at e
    have : N * (gain t s g - (1 + b) * h) ≤ 0 := by linarith
    by_contra hc; push Not at hc
    have := mul_pos hN (sub_pos.2 hc)
    linarith
  · intro hY φ hφ
    exact ban_of_gain_le hh hg0 hgh hs0 hs1 ht hN.le hb le_rfl hfit hY hφ

theorem cautious_strict {n N t b h d G : ℝ} {s g : ι → ℝ} (hG0 : 0 ≤ G) (hG : ∀ i, g i ≤ G) (hGh : G < h)
    (_hg0 : ∀ i, 0 ≤ g i) (hs1 : ∀ i, s i ≤ 1) (ht : 0 ≤ t) (hN : 0 < N) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hfit : N * (1 + b) + ∑ i, N * t * (1 - s i) ≤ n) :
    permV n N t b h d s g (fun z => min z (-G)) < banV n N t g (fun z => min z (-G)) := by
  have hban : banV n N t g (fun z => min z (-G)) = n * (-G) := by
    unfold banV
    beta_reduce
    have e1 : ∀ i, min (-(g i)) (-G) = -G := fun i => min_eq_right (by linarith [hG i])
    have e2 : min (0 : ℝ) (-G) = -G := min_eq_right (by linarith)
    simp only [e1, e2]
    rw [← Finset.sum_mul]; ring
  have hw : ∀ i, 0 ≤ N * t * (1 - s i) := fun i => mul_nonneg (mul_nonneg hN.le ht) (by linarith [hs1 i])
  have p1 : min (-(h + d)) (-G) ≤ -(h + d) := min_le_left _ _
  have p2 : ∑ i, N * t * (1 - s i) * min (-(g i + d)) (-G) ≤ ∑ i, N * t * (1 - s i) * (-G) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i)
  have p3 : min (-d) (-G) ≤ -G := min_le_right _ _
  have hR : 0 ≤ n - N * (1 + b) - ∑ i, N * t * (1 - s i) := by linarith
  have q1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg hN.le (by linarith : (0 : ℝ) ≤ 1 + b))
  have q3 := mul_le_mul_of_nonneg_left p3 hR
  have hsum : ∑ i, N * t * (1 - s i) * (-G) = (∑ i, N * t * (1 - s i)) * (-G) := by rw [Finset.sum_mul]
  have hpos : 0 < N * (1 + b) * (h + d - G) := mul_pos (mul_pos hN (by linarith)) (by linarith)
  rw [hban]
  unfold permV
  beta_reduce
  nlinarith [q1, q3, p2, hsum, hpos]

theorem never_superior {n N t b h d G : ℝ} {s g : ι → ℝ} (hG0 : 0 ≤ G) (hG : ∀ i, g i ≤ G) (hGh : G < h)
    (hg0 : ∀ i, 0 ≤ g i) (hs1 : ∀ i, s i ≤ 1) (ht : 0 ≤ t) (hN : 0 < N) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hfit : N * (1 + b) + ∑ i, N * t * (1 - s i) ≤ n) :
    ¬ OneOffKilling.LSup (permV n N t b h d s g) (banV n N t g) := fun H =>
  absurd (H.1 _ (chooser_min (-G))) (not_le.2 (cautious_strict hG0 hG hGh hg0 hs1 ht hN hb hd hfit))

theorem certain_never_superior {n N h G : ℝ} {g : ι → ℝ} (hG0 : 0 ≤ G) (hG : ∀ i, g i ≤ G) (hGh : G < h)
    (hg0 : ∀ i, 0 ≤ g i) (hN : 0 < N) (hfit : N ≤ n) :
    ¬ OneOffKilling.LSup (permV n N 1 0 h 0 (fun _ => 1) g) (banV n N 1 g) :=
  never_superior hG0 hG hGh hg0 (fun _ => le_rfl) zero_le_one hN le_rfl le_rfl (by simpa using hfit)

theorem reduces_to_oneoff {m : ℕ} {t s b D : ℝ} (hD : 0 < D) :
    gain t (fun _ : Fin m => s) (fun _ => D) ≤ (1 + b) * D ↔ t * s * m - 1 - b ≤ 0 := by
  unfold gain
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · intro h
    have : (t * s * m - 1 - b) * D ≤ 0 := by nlinarith
    by_contra hc; push Not at hc; nlinarith [mul_pos hc hD]
  · intro h; nlinarith [mul_le_mul_of_nonneg_right h hD.le]

theorem nv_hom_iff (a : Unverifiable.Act) {m : ℕ} (hm : (m : ℝ) = a.k) :
    a.eff ≤ a.breakEven ↔ gain a.t (fun _ : Fin m => a.s) (fun _ => a.D) ≤ (1 + a.b) * a.h := by
  unfold Unverifiable.Act.eff Unverifiable.Act.breakEven gain
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkD : 0 < a.k * a.D := mul_pos a.k_pos a.D_pos
  rw [le_div_iff₀ hkD, hm]
  constructor <;> intro h <;> nlinarith [h]

theorem ban_on_band_iff {b Glo Ghi hlo hhi : ℝ} (hb : 0 ≤ b) (hG : Glo ≤ Ghi) (hH : hlo ≤ hhi) :
    (∀ G ∈ Icc Glo Ghi, ∀ h ∈ Icc hlo hhi, G ≤ (1 + b) * h) ↔ Ghi ≤ (1 + b) * hlo := by
  constructor
  · intro H; exact H Ghi ⟨hG, le_rfl⟩ hlo ⟨le_rfl, hH⟩
  · rintro H G ⟨-, hG2⟩ h ⟨hh1, -⟩
    nlinarith [mul_le_mul_of_nonneg_left hh1 (by linarith : (0 : ℝ) ≤ 1 + b)]

theorem yield_pos_on_band_iff {b Glo Ghi hlo hhi : ℝ} (hb : 0 ≤ b) (hG : Glo ≤ Ghi) (hH : hlo ≤ hhi) :
    (∀ G ∈ Icc Glo Ghi, ∀ h ∈ Icc hlo hhi, (1 + b) * h < G) ↔ (1 + b) * hhi < Glo := by
  constructor
  · intro H; exact H Glo ⟨le_rfl, hG⟩ hhi ⟨hH, le_rfl⟩
  · rintro H G ⟨hG1, -⟩ h ⟨-, hh2⟩
    nlinarith [mul_le_mul_of_nonneg_left hh2 (by linarith : (0 : ℝ) ≤ 1 + b)]

theorem band_switches {b Glo Ghi hlo hhi : ℝ} (_hb : 0 ≤ b) (hG : Glo ≤ Ghi) (hH : hlo ≤ hhi)
    (h1 : (1 + b) * hlo < Ghi) (h2 : Glo ≤ (1 + b) * hhi) :
    (∃ G ∈ Icc Glo Ghi, ∃ h ∈ Icc hlo hhi, G ≤ (1 + b) * h) ∧
      (∃ G ∈ Icc Glo Ghi, ∃ h ∈ Icc hlo hhi, (1 + b) * h < G) :=
  ⟨⟨Glo, ⟨le_rfl, hG⟩, hhi, ⟨hH, le_rfl⟩, h2⟩, ⟨Ghi, ⟨hG, le_rfl⟩, hlo, ⟨le_rfl, hH⟩, h1⟩⟩

theorem five_band_switches :
    (∃ G ∈ Icc (407 / 10 : ℝ) 58, ∃ h ∈ Icc (182 / 10 : ℝ) (537 / 10), G ≤ (1 + 0) * h) ∧
      (∃ G ∈ Icc (407 / 10 : ℝ) 58, ∃ h ∈ Icc (182 / 10 : ℝ) (537 / 10), (1 + 0) * h < G) :=
  band_switches le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem avg_use_ban {b : ℝ} (hb : 0 ≤ b) :
    ∀ G ∈ Icc (234 / 10 : ℝ) (333 / 10), ∀ h ∈ Icc (338 / 10 : ℝ) (537 / 10), G ≤ (1 + b) * h :=
  (ban_on_band_iff hb (by norm_num) (by norm_num)).2 (by nlinarith)

theorem five_qaly_central_young_ban {b : ℝ} (hb : 0 ≤ b) :
    ∀ G ∈ Icc (407 / 10 : ℝ) (407 / 10), ∀ h ∈ Icc (427 / 10 : ℝ) (537 / 10), G ≤ (1 + b) * h :=
  (ban_on_band_iff hb (by norm_num) (by norm_num)).2 (by nlinarith)

end Lex.TransplantOneOff
