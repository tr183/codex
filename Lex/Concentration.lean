import Lex.Axioms
import Lex.Assemble
import Lex.GeneralTheorems

open Finset

namespace Lex.Concentration

open Contract (superior_irrefl chord mass)

def lv (φ : ℝ → ℝ) (p g w : ℝ) : ℝ := (1 - p) * φ g + p * φ w

theorem chooser_comp {g φ : ℝ → ℝ} (hg : Chooser g) (hφ : Chooser φ) : Chooser (g ∘ φ) :=
  ⟨hg.1.comp hφ.1, ⟨convex_univ, fun x _ y _ _ _ ha hb hab =>
    (hg.2.2 (Set.mem_univ (φ x)) (Set.mem_univ (φ y)) ha hb hab).trans
      (hg.1 (hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab))⟩⟩

theorem incr_anti {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {u v e : ℝ} (huv : u ≤ v) (he : 0 ≤ e) :
    φ v - φ (v - e) ≤ φ u - φ (u - e) := by
  rcases eq_or_lt_of_le (show 0 ≤ v - u + e by linarith) with h | h
  · have he0 : e = 0 := by linarith
    have hvu : v = u := by linarith
    subst he0 hvu
    simp
  · have c1 := chord hφ (show u - e ≤ u by linarith) huv
    have c2 := chord hφ (show u - e ≤ v - e by linarith) (show v - e ≤ v by linarith)
    have key : (v - u + e) * (φ (u - e) + φ v) ≤ (v - u + e) * (φ u + φ (v - e)) := by nlinarith
    have := le_of_mul_le_mul_left key h
    linarith

theorem lv_le_of_within {g : ℝ → ℝ} (hg : Chooser g) {p u v a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : u ≤ a) (ha' : a ≤ v) (hb : u ≤ b) (hb' : b ≤ v)
    (hm : (1 - p) * v + p * u ≤ (1 - p) * a + p * b) : lv g p v u ≤ lv g p a b := by
  unfold lv
  rcases eq_or_lt_of_le (ha.trans ha') with h | h
  · have h1 : a = u := le_antisymm (by rw [h]; exact ha') ha
    have h2 : b = u := le_antisymm (by rw [h]; exact hb') hb
    subst h1 h2
    rw [← h]
  · have hd : 0 < v - u := sub_pos.2 h
    have ca := chord hg.2 ha ha'
    have cb := chord hg.2 hb hb'
    have hgm : g u ≤ g v := hg.1 h.le
    have key : (v - u) * ((1 - p) * g v + p * g u) ≤ (v - u) * ((1 - p) * g a + p * g b) := by
      nlinarith [mul_le_mul_of_nonneg_left ca (sub_nonneg.2 hp1), mul_le_mul_of_nonneg_left cb hp0,
        mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hgm)]
    exact le_of_mul_le_mul_left key hd

theorem lv_comp_le {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {p u v a b : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ha : u ≤ a) (ha' : a ≤ v) (hb : u ≤ b) (hb' : b ≤ v) (h : lv φ p v u ≤ lv φ p a b) :
    lv (g ∘ φ) p v u ≤ lv (g ∘ φ) p a b :=
  lv_le_of_within hg hp0 hp1 (hφ ha) (hφ ha') (hφ hb) (hφ hb') h

theorem lv_mono {φ : ℝ → ℝ} (hφ : Monotone φ) {p g w g' w' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : g ≤ g')
    (hw : w ≤ w') : lv φ p g w ≤ lv φ p g' w' :=
  add_le_add (mul_le_mul_of_nonneg_left (hφ hg) (sub_nonneg.2 hp1)) (mul_le_mul_of_nonneg_left (hφ hw) hp0)

theorem lv_min_lt {p g w g' w' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hw : w ≤ g) (hlt : w' < w) :
    lv (fun x => min x w) p g' w' < lv (fun x => min x w) p g w := by
  unfold lv
  simp only [min_eq_right hw, min_self, min_eq_left hlt.le]
  have h1 := mul_le_mul_of_nonneg_left (min_le_right g' w) (sub_nonneg.2 hp1)
  have h2 := mul_lt_mul_of_pos_left hlt hp
  linarith

theorem safer_iff {p gX wX gY wY : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw : wX ≤ wY) (hg : gY ≤ gX)
    (hY : wY ≤ gY) :
    (∀ φ, Chooser φ → lv φ p gX wX ≤ lv φ p gY wY) ↔ (1 - p) * (gX - gY) ≤ p * (wY - wX) := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [lv, id] at this
    linarith
  · intro h φ hφ
    exact lv_le_of_within hφ hp0 hp1 (hw.trans hY) hg hw (hY.trans hg) (by linarith)

open Classical in

noncomputable def optSet (V : ℝ → ℝ) (S : Finset ℝ) : Finset ℝ := S.filter fun x => ∀ y ∈ S, V y ≤ V x

theorem mem_optSet {V : ℝ → ℝ} {S : Finset ℝ} {x : ℝ} : x ∈ optSet V S ↔ x ∈ S ∧ ∀ y ∈ S, V y ≤ V x := by
  unfold optSet
  exact Finset.mem_filter

theorem optSet_nonempty {V : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) : (optSet V S).Nonempty := by
  obtain ⟨x, hx, h⟩ := S.exists_max_image V hS
  exact ⟨x, mem_optSet.2 ⟨hx, h⟩⟩

noncomputable def lowCap (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  (optSet V S).min' (optSet_nonempty hS)

noncomputable def highCap (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  (optSet V S).max' (optSet_nonempty hS)

theorem lowCap_mem (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : lowCap V S hS ∈ optSet V S :=
  Finset.min'_mem _ _

theorem highCap_mem (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : highCap V S hS ∈ optSet V S :=
  Finset.max'_mem _ _

theorem lowCap_le {V : ℝ → ℝ} {S : Finset ℝ} {hS : S.Nonempty} {x : ℝ} (h : x ∈ optSet V S) :
    lowCap V S hS ≤ x :=
  Finset.min'_le _ _ h

theorem le_highCap {V : ℝ → ℝ} {S : Finset ℝ} {hS : S.Nonempty} {x : ℝ} (h : x ∈ optSet V S) :
    x ≤ highCap V S hS :=
  Finset.le_max' _ _ h

theorem lowCap_le_lowCap {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → V x ≤ V y → V' x ≤ V' y) : lowCap V' S hS ≤ lowCap V S hS := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨hyS, hy⟩ := mem_optSet.1 (lowCap_mem V S hS)
  obtain ⟨hxS, hx⟩ := mem_optSet.1 (lowCap_mem V' S hS)
  have h1 := h _ hxS _ hyS hlt.le (hy _ hxS)
  have hmem : lowCap V S hS ∈ optSet V' S := mem_optSet.2 ⟨hyS, fun z hz => (hx z hz).trans h1⟩
  exact absurd (lowCap_le (hS := hS) hmem) (not_le.2 hlt)

theorem highCap_le_highCap {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → V' y ≤ V' x → V y ≤ V x) : highCap V' S hS ≤ highCap V S hS := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨hyS, hy⟩ := mem_optSet.1 (highCap_mem V S hS)
  obtain ⟨hxS, hx⟩ := mem_optSet.1 (highCap_mem V' S hS)
  have h1 := h _ hxS _ hyS hlt.le (hx _ hyS)
  have hmem : highCap V' S hS ∈ optSet V S := mem_optSet.2 ⟨hxS, fun z hz => (hy z hz).trans h1⟩
  exact absurd (le_highCap (hS := hS) hmem) (not_le.2 hlt)

theorem caps_le_of_incDiff {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → V' x - V' y ≤ V x - V y) :
    lowCap V' S hS ≤ lowCap V S hS ∧ highCap V' S hS ≤ highCap V S hS :=
  ⟨lowCap_le_lowCap hS fun x hx y hy hxy _ => by linarith [h x hx y hy hxy],
    highCap_le_highCap hS fun x hx y hy hxy _ => by linarith [h x hx y hy hxy]⟩

def capValue (φ : ℝ → ℝ) (p : ℝ) (G D : ℝ → ℝ) (x : ℝ) : ℝ := lv φ p (G x) (G x - D x)

theorem capValue_id (p : ℝ) (G D : ℝ → ℝ) (x : ℝ) : capValue id p G D x = G x - p * D x := by
  simp only [capValue, lv, id]; ring

def maximinValue (G D : ℝ → ℝ) (x : ℝ) : ℝ := min (G x) (G x - D x)

theorem sc_low_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hG : MonotoneOn G (S : Set ℝ))
    {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x → capValue φ p G D x ≤ capValue φ p G D y →
      capValue φ p' G D x ≤ capValue φ p' G D y := by
  intro x hx y hy hxy h
  simp only [capValue, lv] at h ⊢
  have hA : φ (G y) ≤ φ (G x) := hφ (hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy)
  rcases le_total (G x - D x) (G y - D y) with hL | hL
  · have hB : φ (G x - D x) ≤ φ (G y - D y) := hφ hL
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hA), mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hB)]
  · have hB : φ (G y - D y) ≤ φ (G x - D x) := hφ hL
    have h1 : 0 ≤ (1 - p) * (φ (G x) - φ (G y)) := mul_nonneg (by linarith) (sub_nonneg.2 hA)
    have hB0 : φ (G x - D x) ≤ φ (G y - D y) := by
      by_contra hc
      replace hc := not_le.1 hc
      nlinarith [mul_pos hp (sub_pos.2 hc)]
    have hBe : φ (G x - D x) = φ (G y - D y) := le_antisymm hB0 hB
    rw [hBe] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hA)]

theorem sc_high_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hG : MonotoneOn G (S : Set ℝ))
    {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x → capValue φ p' G D y ≤ capValue φ p' G D x →
      capValue φ p G D y ≤ capValue φ p G D x := by
  intro x hx y hy hxy h
  simp only [capValue, lv] at h ⊢
  have hA : φ (G y) ≤ φ (G x) := hφ (hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy)
  rcases le_total (G x - D x) (G y - D y) with hL | hL
  · have hB : φ (G x - D x) ≤ φ (G y - D y) := hφ hL
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hA), mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hB)]
  · have hB : φ (G y - D y) ≤ φ (G x - D x) := hφ hL
    nlinarith [mul_nonneg (show 0 ≤ 1 - p by linarith) (sub_nonneg.2 hA), mul_nonneg hp (sub_nonneg.2 hB)]

theorem lowCap_antitone_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hG : MonotoneOn G (S : Set ℝ)) {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    lowCap (capValue φ p' G D) S hS ≤ lowCap (capValue φ p G D) S hS :=
  lowCap_le_lowCap hS (sc_low_p hφ hG hp hpp hp')

theorem highCap_antitone_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hG : MonotoneOn G (S : Set ℝ)) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    highCap (capValue φ p' G D) S hS ≤ highCap (capValue φ p G D) S hS :=
  highCap_le_highCap hS (sc_high_p hφ hG hp hpp hp')

theorem utilCap_antitone_p {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) (hD : MonotoneOn D (S : Set ℝ))
    {p p' : ℝ} (hpp : p ≤ p') :
    lowCap (capValue id p' G D) S hS ≤ lowCap (capValue id p G D) S hS ∧
      highCap (capValue id p' G D) S hS ≤ highCap (capValue id p G D) S hS :=
  caps_le_of_incDiff hS fun x hx y hy hxy => by
    simp only [capValue_id]
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 (hD (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy))]

theorem incDiff_harm {φ : ℝ → ℝ} (hφ : Chooser φ) {G D D' : ℝ → ℝ} {S : Finset ℝ} {p : ℝ} (hp0 : 0 ≤ p)
    (hL : AntitoneOn (fun x => G x - D x) (S : Set ℝ)) (hDD : ∀ x ∈ S, D x ≤ D' x)
    (he : MonotoneOn (fun x => D' x - D x) (S : Set ℝ)) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x →
      capValue φ p G D' x - capValue φ p G D' y ≤ capValue φ p G D x - capValue φ p G D y := by
  intro x hx y hy hxy
  simp only [capValue, lv]
  have hu : G x - D x ≤ G y - D y := hL (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  have hex : D' y - D y ≤ D' x - D x := he (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  have hey : 0 ≤ D' y - D y := sub_nonneg.2 (hDD y hy)
  have k1 := incr_anti hφ.2 hu hey
  have k2 : φ (G x - D x - (D' x - D x)) ≤ φ (G x - D x - (D' y - D y)) := hφ.1 (by linarith)
  have kk : φ (G x - D' x) - φ (G y - D' y) ≤ φ (G x - D x) - φ (G y - D y) := by
    have e1 : G x - D' x = G x - D x - (D' x - D x) := by ring
    have e2 : G y - D' y = G y - D y - (D' y - D y) := by ring
    rw [e1, e2]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left kk hp0]

theorem caps_harm {φ : ℝ → ℝ} (hφ : Chooser φ) {G D D' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ}
    (hp0 : 0 ≤ p) (hL : AntitoneOn (fun x => G x - D x) (S : Set ℝ)) (hDD : ∀ x ∈ S, D x ≤ D' x)
    (he : MonotoneOn (fun x => D' x - D x) (S : Set ℝ)) :
    lowCap (capValue φ p G D') S hS ≤ lowCap (capValue φ p G D) S hS ∧
      highCap (capValue φ p G D') S hS ≤ highCap (capValue φ p G D) S hS :=
  caps_le_of_incDiff hS (incDiff_harm hφ hp0 hL hDD he)

theorem utilCap_harm {G D D' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ} (hp0 : 0 ≤ p)
    (he : MonotoneOn (fun x => D' x - D x) (S : Set ℝ)) :
    lowCap (capValue id p G D') S hS ≤ lowCap (capValue id p G D) S hS ∧
      highCap (capValue id p G D') S hS ≤ highCap (capValue id p G D) S hS :=
  caps_le_of_incDiff hS fun x hx y hy hxy => by
    simp only [capValue_id]
    have := he (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
    simp only at this
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 this)]

theorem sc_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {G D : ℝ → ℝ} {S : Finset ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x → capValue φ p G D x ≤ capValue φ p G D y →
      capValue (g ∘ φ) p G D x ≤ capValue (g ∘ φ) p G D y := by
  intro x hx y hy hxy h
  have hGxy : G y ≤ G x := hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  have hDy := hD y hy
  rcases le_total (G x - D x) (G y - D y) with hL | hL
  · exact lv_comp_le hφ hg hp0 hp1 (by linarith) hGxy hL (by linarith) h
  · simp only [capValue, lv, Function.comp] at h ⊢
    have hA : φ (G y) ≤ φ (G x) := hφ hGxy
    have hB : φ (G y - D y) ≤ φ (G x - D x) := hφ hL
    have hA0 : 0 ≤ (1 - p) * (φ (G x) - φ (G y)) := mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hA)
    have hB0 : 0 ≤ p * (φ (G x - D x) - φ (G y - D y)) := mul_nonneg hp0 (sub_nonneg.2 hB)
    have h1 : (1 - p) * (φ (G x) - φ (G y)) = 0 := le_antisymm (by linarith) hA0
    have h2 : p * (φ (G x - D x) - φ (G y - D y)) = 0 := le_antisymm (by linarith) hB0
    have h1' : (1 - p) * (g (φ (G x)) - g (φ (G y))) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rw [h, zero_mul]
      · rw [show φ (G x) = φ (G y) by linarith, sub_self, mul_zero]
    have h2' : p * (g (φ (G x - D x)) - g (φ (G y - D y))) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · rw [h, zero_mul]
      · rw [show φ (G x - D x) = φ (G y - D y) by linarith, sub_self, mul_zero]
    linarith

theorem lowCap_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {G D : ℝ → ℝ} {S : Finset ℝ}
    (hS : S.Nonempty) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ))
    (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (capValue (g ∘ φ) p G D) S hS ≤ lowCap (capValue φ p G D) S hS :=
  lowCap_le_lowCap hS (sc_averse hφ hg hp0 hp1 hG hD)

theorem lowCap_le_util {g : ℝ → ℝ} (hg : Chooser g) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (capValue g p G D) S hS ≤ lowCap (capValue id p G D) S hS :=
  lowCap_averse monotone_id hg hS hp0 hp1 hG hD

theorem maximinCap_le {φ : ℝ → ℝ} (hφ : StrictMono φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (maximinValue G D) S hS ≤ lowCap (capValue φ p G D) S hS := by
  refine lowCap_le_lowCap hS fun x hx y hy hxy h => ?_
  have hGxy : G y ≤ G x := hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  rcases le_or_gt (G x - D x) (G y - D y) with hL | hL
  · simp only [maximinValue]
    rw [min_eq_right (by linarith [hD x hx]), min_eq_right (by linarith [hD y hy])]
    exact hL
  · exfalso
    simp only [capValue, lv] at h
    have h1 := hφ hL
    have h2 := hφ.monotone hGxy
    nlinarith [mul_pos hp (sub_pos.2 h1), mul_nonneg (show 0 ≤ 1 - p by linarith) (sub_nonneg.2 h2)]

theorem maximinCap_eq_min {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hL : AntitoneOn (fun x => G x - D x) (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (maximinValue G D) S hS = S.min' hS := by
  have hm := Finset.min'_mem S hS
  have hopt : S.min' hS ∈ optSet (maximinValue G D) S := by
    refine mem_optSet.2 ⟨hm, fun y hy => ?_⟩
    simp only [maximinValue]
    rw [min_eq_right (by linarith [hD y hy]), min_eq_right (by linarith [hD _ hm])]
    exact hL (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) (Finset.min'_le S y hy)
  exact le_antisymm (lowCap_le hopt) (Finset.min'_le S _ (mem_optSet.1 (lowCap_mem _ S hS)).1)

def stopValue (φ : ℝ → ℝ) (p k : ℝ) (G D : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - p) * φ (G x) + p * (k * φ (G x) + (1 - k) * φ (G x - D x))

theorem stopValue_eq (φ : ℝ → ℝ) (p k : ℝ) (G D : ℝ → ℝ) :
    stopValue φ p k G D = capValue φ (p * (1 - k)) G D := by
  funext x
  simp only [stopValue, capValue, lv]
  ring

theorem stop_raises_cap {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hG : MonotoneOn G (S : Set ℝ)) {p k k' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hk : 0 ≤ k) (hkk : k ≤ k')
    (hk' : k' < 1) :
    lowCap (stopValue φ p k G D) S hS ≤ lowCap (stopValue φ p k' G D) S hS ∧
      highCap (stopValue φ p k G D) S hS ≤ highCap (stopValue φ p k' G D) S hS := by
  rw [stopValue_eq, stopValue_eq]
  have h1 : 0 < p * (1 - k') := mul_pos hp (by linarith)
  have h2 : p * (1 - k') ≤ p * (1 - k) := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h3 : p * (1 - k) ≤ 1 := by nlinarith
  exact ⟨lowCap_antitone_p hφ hS hG h1 h2 h3, highCap_antitone_p hφ hS hG h1.le h2 h3⟩

theorem harmCut_raises_cap {φ : ℝ → ℝ} (hφ : Chooser φ) {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p k k' : ℝ}
    (hp0 : 0 ≤ p) (hkk : k ≤ k') (hH : MonotoneOn H (S : Set ℝ)) (hH0 : ∀ x ∈ S, 0 ≤ H x)
    (hL : AntitoneOn (fun x => G x - (1 - k') * H x) (S : Set ℝ)) :
    lowCap (capValue φ p G fun x => (1 - k) * H x) S hS ≤ lowCap (capValue φ p G fun x => (1 - k') * H x) S hS ∧
      highCap (capValue φ p G fun x => (1 - k) * H x) S hS ≤
        highCap (capValue φ p G fun x => (1 - k') * H x) S hS := by
  refine caps_harm hφ hS hp0 hL (fun x hx => ?_) ?_
  · nlinarith [hH0 x hx]
  · intro a ha b hb hab
    have := hH ha hb hab
    simp only
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hkk)]

theorem harmCut_raises_utilCap {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p k k' : ℝ} (hp0 : 0 ≤ p)
    (hkk : k ≤ k') (hH : MonotoneOn H (S : Set ℝ)) :
    lowCap (capValue id p G fun x => (1 - k) * H x) S hS ≤ lowCap (capValue id p G fun x => (1 - k') * H x) S hS ∧
      highCap (capValue id p G fun x => (1 - k) * H x) S hS ≤
        highCap (capValue id p G fun x => (1 - k') * H x) S hS := by
  refine utilCap_harm hS hp0 ?_
  intro a ha b hb hab
  have := hH ha hb hab
  simp only
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hkk)]

theorem split_every_chooser {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ p * (D - Ds)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    lv φ p G (G - D) ≤ lv φ p (G - κ) (G - κ - Ds) := by
  have h1 : p * (D - Ds) ≤ D - Ds := by nlinarith
  refine (safer_iff hp0 hp1 (by linarith) (by linarith) (by linarith)).2 ?_ φ hφ
  nlinarith

theorem split_util_iff {p G D Ds κ : ℝ} :
    lv id p G (G - D) < lv id p (G - κ) (G - κ - Ds) ↔ κ < p * (D - Ds) := by
  simp only [lv, id]
  constructor <;> intro h <;> nlinarith

theorem split_maximin_iff {G D Ds κ : ℝ} (hDs : 0 ≤ Ds) (hD : 0 ≤ D) :
    min G (G - D) ≤ min (G - κ) (G - κ - Ds) ↔ κ ≤ D - Ds := by
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  constructor <;> intro h <;> linarith

theorem split_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {p G D Ds κ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hκ0 : 0 ≤ κ) (hκD : κ + Ds ≤ D)
    (h : lv φ p G (G - D) ≤ lv φ p (G - κ) (G - κ - Ds)) :
    lv (g ∘ φ) p G (G - D) ≤ lv (g ∘ φ) p (G - κ) (G - κ - Ds) :=
  lv_comp_le hφ hg hp0 hp1 (by linarith) (by linarith) (by linarith) (by linarith) h

theorem split_dominated {φ : ℝ → ℝ} (hφ : Monotone φ) {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ : D - Ds ≤ κ) : lv φ p (G - κ) (G - κ - Ds) ≤ lv φ p G (G - D) :=
  lv_mono hφ hp0 hp1 (by linarith) (by linarith)

theorem monopoly_unanimous_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ)
    (hDD : Dₘ ≤ D₁) :
    (∀ φ, Chooser φ → lv φ p Bₘ (Bₘ - Dₘ) ≤ lv φ p (B₁ - r) (B₁ - r - D₁)) ↔ D₁ - Dₘ ≤ B₁ - r - Bₘ := by
  constructor
  · intro h
    by_contra hc
    replace hc := not_le.1 hc
    have h1 := h _ (chooser_min (Bₘ - Dₘ))
    have h2 := lv_min_lt (g := Bₘ) (g' := B₁ - r) hp hp1 (by linarith) (show B₁ - r - D₁ < Bₘ - Dₘ by linarith)
    linarith
  · intro h φ hφ
    exact lv_mono hφ.1 hp.le hp1 (by linarith) (by linarith)

theorem monopoly_util_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} :
    lv id p Bₘ (Bₘ - Dₘ) ≤ lv id p (B₁ - r) (B₁ - r - D₁) ↔ p * (D₁ - Dₘ) ≤ B₁ - r - Bₘ := by
  simp only [lv, id]
  constructor <;> intro h <;> nlinarith

theorem many_every_chooser {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁)
    (hgain : 0 ≤ B₁ - r - Bₘ) (h : B₁ - r - Bₘ ≤ p * (D₁ - Dₘ)) :
    ∀ φ, Chooser φ → lv φ p (B₁ - r) (B₁ - r - D₁) ≤ lv φ p Bₘ (Bₘ - Dₘ) := by
  have h1 : p * (D₁ - Dₘ) ≤ D₁ - Dₘ := by nlinarith
  refine (safer_iff hp0 hp1 (by linarith) (by linarith) (by linarith)).2 ?_
  nlinarith

theorem weight_nonneg {W : World} (C : Contract W) (T : ℕ) : 0 ≤ mass C * ∑ b ∈ W.upto T, C.chance b :=
  mul_nonneg (Finset.sum_nonneg fun s _ => (C.prob_pos s).le) (Finset.sum_nonneg fun c _ => (C.chance_pos c).le)

open Classical in

structure Exposure {W : World} (C : Contract W) where
  exposed : C.State → W.Being → Prop
  p : ℝ
  uniform : ∀ b, ∑ s ∈ C.states.filter (exposed · b), C.prob s = p * ∑ s ∈ C.states, C.prob s
  inhabited : Nonempty C.State

namespace Exposure

variable {W : World} {C : Contract W} (E : Exposure C)

open Classical in

def Gives (l : C.Law) (g w : ℝ) : Prop := ∀ s b, C.welfare l s b = if E.exposed s b then w else g

include E in

theorem mass_pos : 0 < mass C := by
  obtain ⟨s⟩ := E.inhabited
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

open Classical in

theorem p_mem : 0 ≤ E.p ∧ E.p ≤ 1 := by
  obtain ⟨s⟩ := E.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  have hu : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s = E.p * mass C := E.uniform b
  have h0 : 0 ≤ ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s :=
    Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have h1 : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s ≤ mass C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have hm := E.mass_pos
  constructor <;> nlinarith

open Classical in

theorem value_eq {l : C.Law} {g w : ℝ} (hl : E.Gives l g w) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = mass C * (∑ b ∈ W.upto T, C.chance b) * lv φ E.p g w := by
  have hb : ∀ b, ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = mass C * lv φ E.p g w := by
    intro b
    have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => E.exposed s b)
      (fun s => C.prob s * φ (C.welfare l s b))
    have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => E.exposed s b) C.prob
    have h1 : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s * φ (C.welfare l s b) =
        (∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s) * φ w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hl s b, ite_eq_left (Finset.mem_filter.1 hs).2]
    have h2 : ∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s * φ (C.welfare l s b) =
        (∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s) * φ g := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hl s b, ite_eq_right (Finset.mem_filter.1 hs).2]
    have hu : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s = E.p * mass C := E.uniform b
    have hnot : ∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s = (1 - E.p) * mass C := by
      have : mass C = ∑ s ∈ C.states, C.prob s := rfl
      linarith
    rw [← hsplit, h1, h2, hu, hnot]
    unfold lv
    ring
  unfold Contract.value
  rw [Finset.sum_comm]
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
      = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = ∑ b ∈ W.upto T, C.chance b * (mass C * lv φ E.p g w) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hb b]
    _ = mass C * (∑ b ∈ W.upto T, C.chance b) * lv φ E.p g w := by
        rw [← Finset.sum_mul]
        ring

include E in

theorem eventually_weight_pos : ∀ᶠ T in Filter.atTop, 0 < mass C * ∑ b ∈ W.upto T, C.chance b := by
  obtain ⟨s⟩ := E.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => mul_pos E.mass_pos ?_⟩
  exact Finset.sum_pos (fun c _ => C.chance_pos c) ⟨b, W.mem_upto.2 hT⟩

theorem prefers_iff {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w) (hl' : E.Gives l' g' w') :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → lv φ E.p g' w' ≤ lv φ E.p g w :=
  General.prefers_iff_of_scaled E.eventually_weight_pos
    (Filter.Eventually.of_forall fun T φ _ => by rw [E.value_eq hl, E.value_eq hl']; ring)

theorem strict_iff {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w) (hl' : E.Gives l' g' w') (φ : ℝ → ℝ) :
    (∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l) ↔ lv φ E.p g' w' < lv φ E.p g w :=
  General.eventually_lt_iff_of_scaled E.eventually_weight_pos
    (Filter.Eventually.of_forall fun T => by rw [E.value_eq hl, E.value_eq hl']; ring)

theorem superior_iff {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w) (hl' : E.Gives l' g' w') :
    C.Superior l l' ↔ (∀ φ, Chooser φ → lv φ E.p g' w' ≤ lv φ E.p g w) ∧
      ∃ φ, Chooser φ ∧ lv φ E.p g' w' < lv φ E.p g w :=
  General.superior_iff_of_scaled E.eventually_weight_pos
    (Filter.Eventually.of_forall fun T φ _ => by rw [E.value_eq hl, E.value_eq hl']; ring)

theorem not_justified_riskier {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX) (hY : E.Gives lY gY wY)
    (hYf : lY ∈ C.feasible) (hw : wX ≤ wY) (hg : gY ≤ gX) (hYY : wY ≤ gY)
    (h : (1 - E.p) * (gX - gY) < E.p * (wY - wX)) : ¬ C.Justified lX := by
  intro hJ
  apply hJ.2 lY hYf
  rw [E.superior_iff hY hX]
  refine ⟨(safer_iff E.p_mem.1 E.p_mem.2 hw hg hYY).2 h.le, id, chooser_id, ?_⟩
  simp only [lv, id]
  linarith

theorem not_justified_dominated {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX)
    (hY : E.Gives lY gY wY) (hXf : lX ∈ C.feasible) (hg : gY ≤ gX) (hw : wY ≤ wX)
    (h : lv id E.p gY wY < lv id E.p gX wX) : ¬ C.Justified lY := by
  intro hJ
  apply hJ.2 lX hXf
  rw [E.superior_iff hX hY]
  exact ⟨fun φ hφ => lv_mono hφ.1 E.p_mem.1 E.p_mem.2 hg hw, id, chooser_id, h⟩

theorem justified_both {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX) (hY : E.Gives lY gY wY)
    (hXf : lX ∈ C.feasible) (hYf : lY ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lX ∨ l = lY)
    (hp : 0 < E.p) (hYY : wY ≤ gY) (hw : wX < wY) (hu : lv id E.p gY wY < lv id E.p gX wX) :
    C.Justified lX ∧ C.Justified lY := by
  constructor
  · refine ⟨hXf, fun l hl hs => ?_⟩
    rcases only l hl with h | h
    · rw [h] at hs
      exact superior_irrefl _ hs
    · rw [h, E.superior_iff hY hX] at hs
      exact absurd (hs.1 id chooser_id) (not_le.2 hu)
  · refine ⟨hYf, fun l hl hs => ?_⟩
    rcases only l hl with h | h
    · rw [h, E.superior_iff hX hY] at hs
      exact absurd (hs.1 _ (chooser_min wY)) (not_le.2 (lv_min_lt hp E.p_mem.2 hYY hw))
    · rw [h] at hs
      exact superior_irrefl _ hs

theorem split_rejects_concentrated {lC lS : C.Law} {G D Ds κ : ℝ} (hC : E.Gives lC G (G - D))
    (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hSf : lS ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D)
    (hκ0 : 0 ≤ κ) (hκ : κ < E.p * (D - Ds)) : ¬ C.Justified lC := by
  have h1 : E.p * (D - Ds) ≤ D - Ds := by
    nlinarith [mul_nonneg (sub_nonneg.2 E.p_mem.2) (sub_nonneg.2 hDsD)]
  refine E.not_justified_riskier hC hS hSf (by linarith) (by linarith) (by linarith) ?_
  nlinarith

theorem natural_monopoly {lM lN : C.Law} {B₁ r Bₘ D₁ Dₘ : ℝ} (hM : E.Gives lM (B₁ - r) (B₁ - r - D₁))
    (hN : E.Gives lN Bₘ (Bₘ - Dₘ)) (hMf : lM ∈ C.feasible) (hNf : lN ∈ C.feasible) (hDm : 0 ≤ Dₘ)
    (hDD : Dₘ ≤ D₁) (hΔ : 0 ≤ B₁ - r - Bₘ) (hp : 0 < E.p) :
    (B₁ - r - Bₘ < E.p * (D₁ - Dₘ) → ¬ C.Justified lM) ∧
    (D₁ - Dₘ < B₁ - r - Bₘ → ¬ C.Justified lN) ∧
    ((∀ l ∈ C.feasible, l = lM ∨ l = lN) → E.p * (D₁ - Dₘ) < B₁ - r - Bₘ → B₁ - r - Bₘ < D₁ - Dₘ →
      C.Justified lM ∧ C.Justified lN) := by
  have hp1 := E.p_mem.2
  have h1 : E.p * (D₁ - Dₘ) ≤ D₁ - Dₘ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hDD)]
  refine ⟨fun h => ?_, fun h => ?_, fun only hlo hhi => ?_⟩
  · refine E.not_justified_riskier hM hN hNf (by linarith) (by linarith) (by linarith) ?_
    nlinarith
  · refine E.not_justified_dominated hM hN hMf (by linarith) (by linarith) ?_
    simp only [lv, id]
    nlinarith
  · refine E.justified_both hM hN hMf hNf only hp (by linarith) (by linarith) ?_
    simp only [lv, id]
    nlinarith

end Exposure

structure CapLaws {W : World} {C : Contract W} (E : Exposure C) where
  d : Domain
  grid : Finset ℝ
  grid_nonempty : grid.Nonempty
  law : ℝ → C.Law
  gain : ℝ → ℝ
  harm : ℝ → ℝ
  feasible : ∀ x ∈ grid, law x ∈ C.feasible
  gives : ∀ x ∈ grid, E.Gives (law x) (gain x) (gain x - harm x)
  capped : ∀ x ∈ grid, ∀ s h, C.power (law x) s d h ≤ x
  binds : ∀ x ∈ grid, ∃ s h, C.power (law x) s d h = x

structure ScaleAndHarm {W : World} {C : Contract W} {E : Exposure C} (K : CapLaws E) : Prop where
  gain_mono : MonotoneOn K.gain (K.grid : Set ℝ)
  harm_nonneg : ∀ x ∈ K.grid, 0 ≤ K.harm x

namespace CapLaws

variable {W : World} {C : Contract W} {E : Exposure C} (K : CapLaws E)

noncomputable def utilCap : ℝ := highCap (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty

theorem justified_le_utilCap (hP : ScaleAndHarm K) {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) :
    x ≤ K.utilCap := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hmem : K.utilCap ∈ optSet (capValue id E.p K.gain K.harm) K.grid := highCap_mem _ _ _
  obtain ⟨hu, humax⟩ := mem_optSet.1 hmem
  have hxnot : capValue id E.p K.gain K.harm x < capValue id E.p K.gain K.harm K.utilCap := by
    by_contra hge
    replace hge := not_lt.1 hge
    have hx' : x ∈ optSet (capValue id E.p K.gain K.harm) K.grid :=
      mem_optSet.2 ⟨hx, fun y hy => (humax y hy).trans hge⟩
    exact absurd (le_highCap (hS := K.grid_nonempty) hx') (not_le.2 hlt)
  have hG : K.gain K.utilCap ≤ K.gain x := hP.gain_mono (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hx) hlt.le
  have hDu := hP.harm_nonneg _ hu
  have hL : K.gain x - K.harm x ≤ K.gain K.utilCap - K.harm K.utilCap := by
    by_contra hL
    replace hL := not_le.1 hL
    have hmono : capValue id E.p K.gain K.harm K.utilCap ≤ capValue id E.p K.gain K.harm x :=
      lv_mono monotone_id E.p_mem.1 E.p_mem.2 hG hL.le
    exact absurd hmono (not_le.2 hxnot)
  apply hJ.2 (K.law K.utilCap) (K.feasible _ hu)
  rw [E.superior_iff (K.gives _ hu) (K.gives x hx)]
  refine ⟨fun φ hφ => ?_, id, chooser_id, hxnot⟩
  exact lv_le_of_within hφ E.p_mem.1 E.p_mem.2 (by linarith) hG hL (by linarith) hxnot.le

theorem justified_power_le (hP : ScaleAndHarm K) {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x))
    (s : C.State) (h : W.Being ⊕ W.Entity) : C.power (K.law x) s K.d h ≤ K.utilCap :=
  (K.capped x hx s h).trans (K.justified_le_utilCap hP hx hJ)

theorem justified_le_of_p_le (hP : ScaleAndHarm K) (hD : MonotoneOn K.harm (K.grid : Set ℝ)) {p : ℝ}
    (hp : p ≤ E.p) {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) :
    x ≤ highCap (capValue id p K.gain K.harm) K.grid K.grid_nonempty :=
  (K.justified_le_utilCap hP hx hJ).trans (utilCap_antitone_p K.grid_nonempty hD hp).2

theorem lowCap_justified (hP : ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) :
    C.Justified (K.law (lowCap (capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty)) := by
  have hmem := lowCap_mem (capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty
  obtain ⟨hu, humax⟩ := mem_optSet.1 hmem
  set u := lowCap (capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty with hu_def
  refine ⟨K.feasible u hu, fun l hl hsup => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  rw [E.superior_iff (K.gives y hy) (K.gives u hu)] at hsup
  obtain ⟨hall, ψ, -, hstrict⟩ := hsup
  have hφyu := hall φ hφ
  have hyopt : y ∈ optSet (capValue φ E.p K.gain K.harm) K.grid :=
    mem_optSet.2 ⟨hy, fun z hz => (humax z hz).trans hφyu⟩
  have huy : u ≤ y := lowCap_le hyopt
  rcases eq_or_lt_of_le huy with h | h
  · rw [← h] at hstrict
    exact lt_irrefl _ hstrict
  · have hG : K.gain u ≤ K.gain y := hP.gain_mono (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hy) h.le
    have hDu := hP.harm_nonneg u hu
    rcases lt_or_ge (K.gain y - K.harm y) (K.gain u - K.harm u) with hL | hL
    · have h1 := hall _ (chooser_min (K.gain u - K.harm u))
      have h2 := lv_min_lt (g' := K.gain y) hp hp1.le (show K.gain u - K.harm u ≤ K.gain u by linarith) hL
      exact absurd h1 (not_le.2 h2)
    · have hA : φ (K.gain u) ≤ φ (K.gain y) := hφ.1 hG
      have hB : φ (K.gain u - K.harm u) ≤ φ (K.gain y - K.harm y) := hφ.1 hL
      have heq := humax y hy
      simp only [capValue, lv] at heq
      have hA0 : φ (K.gain y) ≤ φ (K.gain u) := by
        by_contra hc
        replace hc := not_le.1 hc
        nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hc), mul_nonneg hp.le (sub_nonneg.2 hB)]
      have hB0 : φ (K.gain y - K.harm y) ≤ φ (K.gain u - K.harm u) := by
        by_contra hc
        replace hc := not_le.1 hc
        nlinarith [mul_pos hp (sub_pos.2 hc), mul_nonneg (sub_pos.2 hp1).le (sub_nonneg.2 hA)]
      have eL : K.gain y - K.harm y = K.gain u - K.harm u := hs.injective (le_antisymm hB0 hB)
      have eG : K.gain y = K.gain u := hs.injective (le_antisymm hA0 hA)
      rw [eL, eG] at hstrict
      exact lt_irrefl _ hstrict

theorem isGreatest_justified (hP : ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : lowCap (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty = K.utilCap) :
    IsGreatest {x | x ∈ K.grid ∧ C.Justified (K.law x)} K.utilCap := by
  refine ⟨⟨(mem_optSet.1 (highCap_mem (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty)).1, ?_⟩,
    fun x hx => K.justified_le_utilCap hP hx.1 hx.2⟩
  have h := K.lowCap_justified hP hp hp1 only chooser_id strictMono_id
  rw [huniq] at h
  exact h

theorem maximinCap_justified (hD : ∀ x ∈ K.grid, 0 ≤ K.harm x)
    (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ)) (hp : 0 < E.p)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) :
    C.Justified (K.law (K.grid.min' K.grid_nonempty)) := by
  have hm := Finset.min'_mem K.grid K.grid_nonempty
  set m := K.grid.min' K.grid_nonempty with hm_def
  refine ⟨K.feasible _ hm, fun l hl hsup => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  rw [E.superior_iff (K.gives y hy) (K.gives _ hm)] at hsup
  obtain ⟨hall, ψ, -, hstrict⟩ := hsup
  rcases eq_or_lt_of_le (Finset.min'_le K.grid y hy) with h | h
  · rw [← h] at hstrict
    exact lt_irrefl _ hstrict
  · have hLy : K.gain y - K.harm y < K.gain m - K.harm m := hL (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) h
    have h1 := hall _ (chooser_min (K.gain m - K.harm m))
    have h2 := lv_min_lt (g' := K.gain y) hp E.p_mem.2 (show K.gain m - K.harm m ≤ K.gain m by
      linarith [hD m hm]) hLy
    exact absurd h1 (not_le.2 h2)

end CapLaws

theorem harm_premise_needed :
    ¬ (lowCap (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x) (fun x => x + 1)) ({0, 1} : Finset ℝ)
          ⟨0, by simp⟩ ≤
        lowCap (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x) (fun x => x)) ({0, 1} : Finset ℝ)
          ⟨0, by simp⟩) := by
  have h1 : lowCap (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x) (fun x => x)) ({0, 1} : Finset ℝ)
      ⟨0, by simp⟩ ≤ 0 := by
    refine lowCap_le (mem_optSet.2 ⟨by simp, fun y hy => ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num [capValue, lv, min_def]
  obtain ⟨hmem, hmax⟩ := mem_optSet.1 (lowCap_mem (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x)
    (fun x => x + 1)) ({0, 1} : Finset ℝ) ⟨0, by simp⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · have h2 := hmax 1 (by simp)
    rw [h] at h2
    norm_num [capValue, lv, min_def] at h2
  · rw [h]
    linarith

theorem lv_dominance {φ : ℝ → ℝ} (hφ : Monotone φ) {p p' g w g' w' : ℝ} (hp0 : 0 ≤ p) (hpp : p ≤ p')
    (hp1 : p' ≤ 1) (hwg : w ≤ g) (hg : g' ≤ g) (hw : w' ≤ w) :
    lv φ p' g' w' ≤ lv φ p g w := by
  unfold lv
  have h1 : φ w ≤ φ g := hφ hwg
  have h2 := mul_le_mul_of_nonneg_left (hφ hg) (sub_nonneg.2 hp1)
  have h3 := mul_le_mul_of_nonneg_left (hφ hw) (hp0.trans hpp)
  have h4 := mul_le_mul_of_nonneg_right hpp (sub_nonneg.2 h1)
  nlinarith

section CommonValue

variable {W : World} {C : Contract W}

theorem prefers_of_lv {l l' : C.Law} (E E' : Exposure C) {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w')
    (h : ∀ φ, Chooser φ → lv φ E'.p g' w' ≤ lv φ E.p g w) : C.Prefers l l' :=
  Filter.Eventually.of_forall fun T φ hφ => by
    rw [E.value_eq hl, E'.value_eq hl']
    exact mul_le_mul_of_nonneg_left (h φ hφ) (weight_nonneg C T)

theorem superior_of_error_lt {l l' : C.Law} (E E' : Exposure C) {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') (hpp : E.p < E'.p) (hwg : w < g) (hg : g' ≤ g) (hw : w' ≤ w) :
    C.Superior l l' := by
  refine ⟨prefers_of_lv E E' hl hl' fun φ hφ =>
    lv_dominance hφ.1 E.p_mem.1 hpp.le E'.p_mem.2 hwg.le hg hw, id, chooser_id, ?_⟩
  filter_upwards [E.eventually_weight_pos] with T hT
  rw [E.value_eq hl, E'.value_eq hl']
  refine mul_lt_mul_of_pos_left ?_ hT
  have h1 := mul_le_mul_of_nonneg_left hg (sub_nonneg.2 E'.p_mem.2)
  have h2 := mul_le_mul_of_nonneg_left hw E'.p_mem.1
  have h3 := mul_lt_mul_of_pos_right hpp (sub_pos.2 hwg)
  simp only [lv, id]
  nlinarith

end CommonValue

namespace Models

abbrev world : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

noncomputable def prob (p : ℝ) (s : Fin 2 × Fin 2) : ℝ := if s.2 = 1 then p / 2 else (1 - p) / 2

theorem prob_pos {p : ℝ} (hp : 0 < p ∧ p < 1) (s : Fin 2 × Fin 2) : 0 < prob p s := by
  unfold prob
  split_ifs <;> linarith [hp.1, hp.2]

def wel {L : Type} (g w : L → ℝ) (l : L) (s : Fin 2 × Fin 2) : ℝ := if s.2 = 1 then w l else g l

noncomputable abbrev contract {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (p : ℝ)
    (hp : 0 < p ∧ p < 1) : Contract world :=
  Assemble.assemble L F
    { State := Fin 2 × Fin 2, states := Finset.univ, prob := prob p, prob_pos := prob_pos hp
      bad := fun s b => b = s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, 0), rfl⟩, ⟨(b + 1, 0), by fin_cases b <;> decide⟩⟩
      standing_split := fun L => by simp
      animal_lower := fun _ _ h _ => absurd h (show ¬ (Kind.human = Kind.animal) by decide) }
    (.table (fun l s _ => wel g w l s) fun _ _ _ h => absurd trivial h)
    (N := { checks := fun _ _ _ => False, needs := fun _ _ => ∅
            power := fun l _ _ h => if h = Sum.inr () then pw l else 0
            power_nonneg := fun l _ _ h => by
              split_ifs
              exacts [(hpw l).1, le_rfl]
            power_total := fun l _ _ H => by
              rw [Finset.sum_ite_eq']
              split_ifs
              exacts [(hpw l).2, zero_le_one] })

noncomputable abbrev exposure {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (p : ℝ)
    (hp : 0 < p ∧ p < 1) : Exposure (contract F g w pw hpw p hp) where
  exposed s _ := s.2 = 1
  p := p
  uniform _ := by
    rw [Finset.sum_filter]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
    ring
  inhabited := ⟨(0, 0)⟩

theorem gives {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (p : ℝ)
    (hp : 0 < p ∧ p < 1) (l : L) : (exposure F g w pw hpw p hp).Gives l (g l) (w l) := by
  intro s b
  by_cases h : s.2 = 1 <;> simp [h, wel]

noncomputable def pw (x : ℝ) : ℝ := min (max x 0) 1

theorem pw_mem (x : ℝ) : 0 ≤ pw x ∧ pw x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem pw_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : pw x = x := by
  unfold pw
  rw [max_eq_left h0, min_eq_left h1]

noncomputable def capLaws (grid : Finset ℝ) (hne : grid.Nonempty) (h01 : ∀ x ∈ grid, 0 ≤ x ∧ x ≤ 1)
    (gain harm : ℝ → ℝ) : CapLaws (exposure (grid : Set ℝ) gain (fun x => gain x - harm x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩) where
  d := .economic
  grid := grid
  grid_nonempty := hne
  law x := x
  gain := gain
  harm := harm
  feasible _ hx := hx
  gives x _ := gives _ _ _ _ _ _ _ x
  capped x hx _ h := by
    show (if h = Sum.inr () then pw x else 0) ≤ x
    split_ifs
    · rw [pw_eq (h01 x hx).1 (h01 x hx).2]
    · exact (h01 x hx).1
  binds x hx := ⟨(0, 0), Sum.inr (), by
    show (if (Sum.inr () : Fin 2 ⊕ Unit) = Sum.inr () then pw x else 0) = x
    rw [ite_eq_left rfl, pw_eq (h01 x hx).1 (h01 x hx).2]⟩

noncomputable def gridA : Finset ℝ := {1 / 4, 1 / 2, 1}

theorem gridA_ne : gridA.Nonempty := ⟨1, by simp [gridA]⟩

theorem gridA_01 : ∀ x ∈ gridA, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

noncomputable def gainA (x : ℝ) : ℝ := x

noncomputable def harmA (x : ℝ) : ℝ := 2 * x ^ 2

noncomputable abbrev KA := capLaws gridA gridA_ne gridA_01 gainA harmA

theorem scaleA : ScaleAndHarm KA :=
  ⟨fun _ _ _ _ h => h, fun x _ => by simp only [KA, capLaws, harmA]; positivity⟩

theorem optA {z : ℝ} : z ∈ optSet (capValue id (1 / 2) gainA harmA) gridA ↔ z = 1 / 2 := by
  rw [mem_optSet]
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, capValue_id, gainA,
    harmA]
  constructor
  · rintro ⟨rfl | rfl | rfl, -, h2, -⟩
    · norm_num at h2
    · norm_num
    · norm_num at h2
  · rintro rfl
    norm_num

theorem consistent :
    ScaleAndHarm KA ∧ KA.utilCap = 1 / 2 ∧ ¬ (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem
      (1 / 2) ⟨by norm_num, by norm_num⟩).Justified (1 : ℝ) ∧
    (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).Justified (1 / 2 : ℝ) ∧
    (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).Justified (1 / 4 : ℝ) := by
  have hcap : KA.utilCap = 1 / 2 := optA.1 (highCap_mem _ _ gridA_ne)
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have only : ∀ l ∈ (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).feasible, ∃ x ∈ KA.grid, l = KA.law x := fun l hl => ⟨l, hl, rfl⟩
  refine ⟨scaleA, hcap, fun hJ => ?_, ?_, ?_⟩
  · have h1 := KA.justified_le_utilCap scaleA (x := 1) (by simp [KA, capLaws, gridA]) hJ
    rw [hcap] at h1
    norm_num at h1
  · have h := KA.lowCap_justified scaleA hp hp1 only chooser_id strictMono_id
    have e : KA.law (lowCap (capValue id (exposure (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem
        (1 / 2) ⟨by norm_num, by norm_num⟩).p KA.gain KA.harm) KA.grid KA.grid_nonempty) = (1 / 2 : ℝ) :=
      optA.1 (lowCap_mem _ _ gridA_ne)
    rw [e] at h
    exact h
  · have hanti : StrictAntiOn (fun x => KA.gain x - KA.harm x) (KA.grid : Set ℝ) := by
      intro a ha b hb hab
      simp only [KA, capLaws, gridA, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      simp only [KA, capLaws, gainA, harmA]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | (norm_num at hab; done) | norm_num
    have h := KA.maximinCap_justified (fun x _ => by simp only [KA, capLaws, harmA]; positivity) hanti hp only
    have e : KA.law (KA.grid.min' KA.grid_nonempty) = (1 / 4 : ℝ) := by
      show gridA.min' gridA_ne = 1 / 4
      refine le_antisymm (Finset.min'_le _ _ (by simp [gridA])) (Finset.le_min' _ _ _ fun y hy => ?_)
      simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> norm_num
    rw [e] at h
    exact h

theorem consistent_cap : IsGreatest {x | x ∈ KA.grid ∧ (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x)
    pw pw_mem (1 / 2) ⟨by norm_num, by norm_num⟩).Justified (KA.law x)} (1 / 2) := by
  have hcap : KA.utilCap = 1 / 2 := optA.1 (highCap_mem _ _ gridA_ne)
  have hlow : lowCap (capValue id (exposure (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).p KA.gain KA.harm) KA.grid KA.grid_nonempty = KA.utilCap := by
    rw [hcap]
    exact optA.1 (lowCap_mem _ _ gridA_ne)
  have h := KA.isGreatest_justified scaleA (by norm_num) (by norm_num) (fun l hl => ⟨l, hl, rfl⟩) hlow
  rw [hcap] at h
  exact h

noncomputable def gridB : Finset ℝ := {1 / 2, 1}

theorem gridB_ne : gridB.Nonempty := ⟨1, by simp [gridB]⟩

theorem gridB_01 : ∀ x ∈ gridB, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [gridB, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num

noncomputable def gainB (x : ℝ) : ℝ := if x = 1 then 0 else 10

noncomputable def harmB (x : ℝ) : ℝ := if x = 1 then 0 else 11

noncomputable abbrev KB := capLaws gridB gridB_ne gridB_01 gainB harmB

theorem optB {z : ℝ} : z ∈ optSet (capValue id (1 / 2) gainB harmB) gridB ↔ z = 1 / 2 := by
  rw [mem_optSet]
  simp only [gridB, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, capValue_id, gainB,
    harmB]
  constructor
  · rintro ⟨rfl | rfl, h1, -⟩
    · norm_num
    · norm_num at h1
  · rintro rfl
    norm_num

theorem gain_mono_needed :
    (∀ x ∈ KB.grid, 0 ≤ KB.harm x) ∧ ¬ MonotoneOn KB.gain (KB.grid : Set ℝ) ∧
    (contract (gridB : Set ℝ) gainB (fun x => gainB x - harmB x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).Justified (1 : ℝ) ∧ KB.utilCap < 1 := by
  have g1 : gainB 1 = 0 := by simp [gainB]
  have g2 : gainB (1 / 2) = 10 := by norm_num [gainB]
  have k1 : harmB 1 = 0 := by simp [harmB]
  have k2 : harmB (1 / 2) = 11 := by norm_num [harmB]
  refine ⟨fun x hx => ?_, fun hm => ?_, ⟨by simp [gridB], fun l hl hs => ?_⟩, ?_⟩
  · simp only [KB, capLaws, gridB, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · rw [k2]; norm_num
    · rw [k1]
  · have := hm (show (1 / 2 : ℝ) ∈ (KB.grid : Set ℝ) by simp [KB, capLaws, gridB])
      (show (1 : ℝ) ∈ (KB.grid : Set ℝ) by simp [KB, capLaws, gridB]) (by norm_num)
    simp only [KB, capLaws] at this
    rw [g1, g2] at this
    norm_num at this
  · have hl' : l = 1 / 2 ∨ l = 1 := by simpa [gridB] using hl
    rcases hl' with rfl | rfl
    · rw [Exposure.superior_iff _ (gives _ _ _ _ _ _ _ (1 / 2 : ℝ)) (gives _ _ _ _ _ _ _ (1 : ℝ))] at hs
      have h1 := hs.1 _ (chooser_min (gainB 1 - harmB 1))
      have h2 := lv_min_lt (g' := gainB (1 / 2)) (w' := gainB (1 / 2) - harmB (1 / 2)) (p := 1 / 2)
        (by norm_num) (by norm_num) (show gainB 1 - harmB 1 ≤ gainB 1 by rw [k1]; norm_num)
        (by rw [g1, g2, k1, k2]; norm_num)
      exact absurd h1 (not_le.2 h2)
    · exact superior_irrefl _ hs
  · have hcap : KB.utilCap = 1 / 2 := optB.1 (highCap_mem _ _ gridB_ne)
    rw [hcap]
    norm_num

noncomputable def gM : Bool → ℝ
  | true => 10 - 1
  | false => 3

noncomputable def wM : Bool → ℝ
  | true => 10 - 1 - 10
  | false => 3 - 0

noncomputable def pwM : Bool → ℝ
  | true => 1
  | false => 1 / 2

theorem pwM_mem (b : Bool) : 0 ≤ pwM b ∧ pwM b ≤ 1 := by
  cases b <;> norm_num [pwM]

theorem monopoly_open :
    (contract Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).Justified true ∧
    (contract Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).Justified false := by
  have hp : (exposure Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).p = 1 / 2 := rfl
  refine ((exposure Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).natural_monopoly
    (B₁ := 10) (r := 1) (Bₘ := 3) (D₁ := 10) (Dₘ := 0) (gives _ _ _ _ _ _ _ true) (gives _ _ _ _ _ _ _ false)
    (Set.mem_univ _) (Set.mem_univ _) le_rfl (by norm_num) (by norm_num) (by rw [hp]; norm_num)).2.2
    (fun l _ => by cases l <;> simp) (by rw [hp]; norm_num) (by norm_num)

end Models

end Lex.Concentration

namespace Lex.Concentration

open Finset
variable {W : World} {C : Contract W}

open Classical in

theorem exposure_p_eq (E₁ E₂ : Exposure C) (h : ∀ s b, E₂.exposed s b ↔ E₁.exposed s b) :
    E₂.p = E₁.p := by
  obtain ⟨s⟩ := E₁.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  have h1 := E₁.uniform b
  have h2 := E₂.uniform b
  have e : C.states.filter (E₂.exposed · b) = C.states.filter (E₁.exposed · b) :=
    Finset.filter_congr fun s _ => h s b
  rw [e, h1] at h2
  have hm : 0 < ∑ s ∈ C.states, C.prob s := E₁.mass_pos
  exact (mul_right_cancel₀ hm.ne' h2).symm

end Lex.Concentration
