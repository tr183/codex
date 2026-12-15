import Lex.Assemble
import Lex.Axioms
import Lex.Concentration

open Finset

namespace Lex.Catastrophe

open Contract (chord superior_irrefl not_superior_of_lt Continues)
open Concentration (capValue capValue_id maximinValue optSet mem_optSet optSet_nonempty lowCap highCap lowCap_mem
  highCap_mem lowCap_le le_highCap lowCap_le_lowCap highCap_le_highCap caps_le_of_incDiff sc_low_p sc_high_p
  lowCap_antitone_p highCap_antitone_p utilCap_antitone_p)

export Concentration (lv)

theorem slope_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c ≤ d) : (φ d - φ c) * (b - a) ≤ (φ b - φ a) * (d - c) :=
  Chooser.secant_le'_of_concave hφ hab.le hcd (hab.le.trans hbc) (hbc.trans hcd)

theorem flat_of_eq {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c : ℝ} (hab : a < b) (heq : φ a = φ b) (hac : a ≤ c) :
    φ c = φ a := by
  rcases le_total c b with hcb | hbc
  · exact le_antisymm (heq ▸ hφ.1 hcb) (hφ.1 hac)
  · have c1 := chord hφ.2 hab.le hbc
    have h1 : φ c ≤ φ b := by
      rw [heq] at c1
      have : (b - a) * φ c ≤ (b - a) * φ b := by linarith
      exact le_of_mul_le_mul_left this (by linarith)
    exact le_antisymm (h1.trans heq.symm.le) (hφ.1 hac)

theorem optSet_congr {V V' : ℝ → ℝ} {S : Finset ℝ} {a : ℝ} (ha : 0 < a) (h : ∀ x ∈ S, V x = a * V' x) :
    optSet V S = optSet V' S := by
  ext x
  rw [mem_optSet, mem_optSet]
  refine and_congr_right fun hx => forall₂_congr fun y hy => ?_
  rw [h y hy, h x hx]
  exact mul_le_mul_iff_of_pos_left ha

theorem lowCap_congr {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {a : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ S, V x = a * V' x) : lowCap V S hS = lowCap V' S hS := by
  have e := optSet_congr ha h
  apply le_antisymm
  · apply lowCap_le; rw [e]; exact lowCap_mem _ _ _
  · apply lowCap_le; rw [← e]; exact lowCap_mem _ _ _

theorem highCap_congr {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {a : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ S, V x = a * V' x) : highCap V S hS = highCap V' S hS := by
  have e := optSet_congr ha h
  apply le_antisymm
  · apply le_highCap; rw [← e]; exact highCap_mem _ _ _
  · apply le_highCap; rw [e]; exact highCap_mem _ _ _

theorem maximin_unique {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) (hH : ∀ x ∈ S, 0 ≤ H x)
    (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) : optSet (maximinValue G H) S = {S.min' hS} := by
  have hm := Finset.min'_mem S hS
  have hmv : ∀ x ∈ S, maximinValue G H x = G x - H x := fun x hx => by
    simp only [maximinValue]; rw [min_eq_right (by linarith [hH x hx])]
  ext x
  rw [mem_optSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h⟩
    by_contra hne
    have hlt : S.min' hS < x := lt_of_le_of_ne (Finset.min'_le S x hx) (Ne.symm hne)
    have h1 := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hx) hlt
    have h2 := h _ hm
    rw [hmv _ hm, hmv x hx] at h2
    simp only at h1
    linarith
  · rintro rfl
    refine ⟨hm, fun y hy => ?_⟩
    rw [hmv _ hm, hmv y hy]
    rcases eq_or_lt_of_le (Finset.min'_le S y hy) with h | h
    · rw [h]
    · exact (hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) h).le

theorem follows_util {φ : ℝ → ℝ} (hφ : Chooser φ) {R E gm wm gx wx : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hwm : wm ≤ gm) (hw : wx < wm) (hu : R * gx + E * wx ≤ R * gm + E * wm) :
    R * φ gx + E * φ wx ≤ R * φ gm + E * φ wm := by
  have hδ : φ wx ≤ φ wm := hφ.1 hw.le
  rcases le_or_gt gx gm with hg | hg
  · nlinarith [mul_le_mul_of_nonneg_left (hφ.1 hg) hR, mul_le_mul_of_nonneg_left hδ hE]
  · have s := slope_le hφ.2 hw hwm hg.le
    have hA : φ gm ≤ φ gx := hφ.1 hg.le
    have h1 : R * ((φ gx - φ gm) * (wm - wx)) ≤ R * ((φ wm - φ wx) * (gx - gm)) :=
      mul_le_mul_of_nonneg_left s hR
    have hu' : R * (gx - gm) ≤ E * (wm - wx) := by linarith
    have h2 : (φ wm - φ wx) * (R * (gx - gm)) ≤ (φ wm - φ wx) * (E * (wm - wx)) :=
      mul_le_mul_of_nonneg_left hu' (sub_nonneg.2 hδ)
    have key : (wm - wx) * (R * (φ gx - φ gm)) ≤ (wm - wx) * (E * (φ wm - φ wx)) := by nlinarith
    have := le_of_mul_le_mul_left key (sub_pos.2 hw)
    linarith

theorem follows_util_strict {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) {R E gm wm gx wx : ℝ} (hR : 0 ≤ R)
    (hE : 0 < E) (hwm : wm ≤ gm) (hw : wx < wm) (hu : R * gx + E * wx < R * gm + E * wm) :
    R * φ gx + E * φ wx < R * φ gm + E * φ wm := by
  have hδ : φ wx < φ wm := hs hw
  rcases le_or_gt gx gm with hg | hg
  · nlinarith [mul_le_mul_of_nonneg_left (hφ.1 hg) hR, mul_lt_mul_of_pos_left hδ hE]
  · have s := slope_le hφ.2 hw hwm hg.le
    have h1 : R * ((φ gx - φ gm) * (wm - wx)) ≤ R * ((φ wm - φ wx) * (gx - gm)) :=
      mul_le_mul_of_nonneg_left s hR
    have hu' : R * (gx - gm) < E * (wm - wx) := by linarith
    have h2 : (φ wm - φ wx) * (R * (gx - gm)) < (φ wm - φ wx) * (E * (wm - wx)) :=
      mul_lt_mul_of_pos_left hu' (sub_pos.2 hδ)
    have key : (wm - wx) * (R * (φ gx - φ gm)) < (wm - wx) * (E * (φ wm - φ wx)) := by nlinarith
    have := lt_of_mul_lt_mul_left key (sub_pos.2 hw).le
    linarith

def mass (c : ℕ → ℝ) (T : ℕ) : ℝ := ∑ n ∈ range (T + 1), c n

def exposed (c q : ℕ → ℝ) (T : ℕ) : ℝ := ∑ n ∈ range (T + 1), c n * q n

def safe (c q : ℕ → ℝ) (T : ℕ) : ℝ := ∑ n ∈ range (T + 1), c n * (1 - q n)

noncomputable def avgExp (c q : ℕ → ℝ) (T : ℕ) : ℝ := exposed c q T / mass c T

def genValue (φ : ℝ → ℝ) (c q : ℕ → ℝ) (G H : ℝ → ℝ) (T : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range (T + 1), c n * lv φ (q n) (G x) (G x - H x)

theorem sum_lv {ι : Type*} (P : Finset ι) (w q : ι → ℝ) (φ : ℝ → ℝ) (g v : ℝ) :
    ∑ i ∈ P, w i * lv φ (q i) g v = (∑ i ∈ P, w i * (1 - q i)) * φ g + (∑ i ∈ P, w i * q i) * φ v := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold lv; ring

theorem genValue_eq (φ : ℝ → ℝ) (c q : ℕ → ℝ) (G H : ℝ → ℝ) (T : ℕ) (x : ℝ) :
    genValue φ c q G H T x = safe c q T * φ (G x) + exposed c q T * φ (G x - H x) :=
  sum_lv _ c q φ _ _

theorem safe_add_exposed (c q : ℕ → ℝ) (T : ℕ) : safe c q T + exposed c q T = mass c T := by
  unfold safe exposed mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem mass_pos {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hc0 : 0 < c 0) (T : ℕ) : 0 < mass c T :=
  hc0.trans_le (Finset.single_le_sum (f := c) (fun n _ => hc n) (Finset.mem_range.2 (Nat.succ_pos T)))

theorem mass_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (T : ℕ) : 0 ≤ mass c T :=
  Finset.sum_nonneg fun n _ => hc n

theorem safe_nonneg {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hq1 : ∀ n, q n ≤ 1) (T : ℕ) : 0 ≤ safe c q T :=
  Finset.sum_nonneg fun n _ => mul_nonneg (hc n) (by linarith [hq1 n])

theorem exposed_nonneg {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hq0 : ∀ n, 0 ≤ q n) (T : ℕ) : 0 ≤ exposed c q T :=
  Finset.sum_nonneg fun n _ => mul_nonneg (hc n) (hq0 n)

theorem genValue_eq_scale (φ : ℝ → ℝ) {c : ℕ → ℝ} (q : ℕ → ℝ) (G H : ℝ → ℝ) {T : ℕ} (hM : 0 < mass c T)
    (x : ℝ) : genValue φ c q G H T x = mass c T * capValue φ (avgExp c q T) G H x := by
  rw [genValue_eq]
  have hR : safe c q T = mass c T - exposed c q T := by linarith [safe_add_exposed c q T]
  rw [hR]
  unfold capValue lv avgExp
  field_simp

noncomputable def lowCapAt (φ : ℝ → ℝ) (c q : ℕ → ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) (T : ℕ) : ℝ :=
  lowCap (genValue φ c q G H T) S hS

noncomputable def highCapAt (φ : ℝ → ℝ) (c q : ℕ → ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) (T : ℕ) :
    ℝ :=
  highCap (genValue φ c q G H T) S hS

noncomputable def utilCapAt (c q : ℕ → ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) (T : ℕ) : ℝ :=
  highCapAt id c q G H S hS T

theorem lowCapAt_eq (φ : ℝ → ℝ) {c : ℕ → ℝ} (q : ℕ → ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) {T : ℕ}
    (hM : 0 < mass c T) : lowCapAt φ c q G H S hS T = lowCap (capValue φ (avgExp c q T) G H) S hS :=
  lowCap_congr hS hM fun x _ => genValue_eq_scale φ q G H hM x

theorem highCapAt_eq (φ : ℝ → ℝ) {c : ℕ → ℝ} (q : ℕ → ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) {T : ℕ}
    (hM : 0 < mass c T) : highCapAt φ c q G H S hS T = highCap (capValue φ (avgExp c q T) G H) S hS :=
  highCap_congr hS hM fun x _ => genValue_eq_scale φ q G H hM x

theorem avgExp_const {c : ℕ → ℝ} {T : ℕ} (hM : 0 < mass c T) (p : ℝ) : avgExp c (fun _ => p) T = p := by
  unfold avgExp exposed mass
  rw [← Finset.sum_mul, mul_div_assoc] at *
  unfold mass at hM
  field_simp

theorem reversible_caps (φ : ℝ → ℝ) {c : ℕ → ℝ} (p : ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) {T : ℕ}
    (hM : 0 < mass c T) :
    lowCapAt φ c (fun _ => p) G H S hS T = lowCap (capValue φ p G H) S hS ∧
      highCapAt φ c (fun _ => p) G H S hS T = highCap (capValue φ p G H) S hS := by
  rw [lowCapAt_eq φ _ G H S hS hM, highCapAt_eq φ _ G H S hS hM, avgExp_const hM]
  exact ⟨rfl, rfl⟩

theorem exposed_le {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hq : Monotone q) {T k : ℕ} (hk : T ≤ k) :
    exposed c q T ≤ q k * mass c T := by
  unfold exposed mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have : q n ≤ q k := hq (by simp only [Finset.mem_range] at hn; omega)
  nlinarith [hc n]

theorem avgExp_mono {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hc0 : 0 < c 0) (hq : Monotone q) :
    Monotone (avgExp c q) := by
  refine monotone_nat_of_le_succ fun T => ?_
  unfold avgExp
  rw [div_le_div_iff₀ (mass_pos hc hc0 T) (mass_pos hc hc0 (T + 1))]
  have hE : exposed c q (T + 1) = exposed c q T + c (T + 1) * q (T + 1) := by
    unfold exposed; rw [Finset.sum_range_succ]
  have hMs : mass c (T + 1) = mass c T + c (T + 1) := by
    unfold mass; rw [Finset.sum_range_succ]
  have hle := exposed_le hc hq (Nat.le_succ T)
  rw [hE, hMs]
  nlinarith [mul_le_mul_of_nonneg_left hle (hc (T + 1))]

theorem avgExp_ge {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hc0 : 0 < c 0) (hq : Monotone q) (T : ℕ) :
    q 0 ≤ avgExp c q T := by
  unfold avgExp
  rw [le_div_iff₀ (mass_pos hc hc0 T)]
  unfold exposed mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => by nlinarith [hc n, hq (Nat.zero_le n)]

theorem avgExp_le_one {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hc0 : 0 < c 0) (hq1 : ∀ n, q n ≤ 1) (T : ℕ) :
    avgExp c q T ≤ 1 := by
  unfold avgExp
  rw [div_le_one (mass_pos hc hc0 T)]
  unfold exposed mass
  exact Finset.sum_le_sum fun n _ => by nlinarith [hc n, hq1 n]

theorem utilCaps_antitone {c q : ℕ → ℝ} {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) (hc : ∀ n, 0 ≤ c n)
    (hc0 : 0 < c 0) (hq : Monotone q) (hH : MonotoneOn H (S : Set ℝ)) :
    Antitone (utilCapAt c q G H S hS) ∧ Antitone (lowCapAt id c q G H S hS) := by
  constructor
  · intro T T' hTT'
    unfold utilCapAt
    rw [highCapAt_eq id q G H S hS (mass_pos hc hc0 T), highCapAt_eq id q G H S hS (mass_pos hc hc0 T')]
    exact (utilCap_antitone_p hS hH (avgExp_mono hc hc0 hq hTT')).2
  · intro T T' hTT'
    rw [lowCapAt_eq id q G H S hS (mass_pos hc hc0 T), lowCapAt_eq id q G H S hS (mass_pos hc hc0 T')]
    exact (utilCap_antitone_p hS hH (avgExp_mono hc hc0 hq hTT')).1

theorem caps_antitone {φ : ℝ → ℝ} (hφ : Monotone φ) {c q : ℕ → ℝ} {G H : ℝ → ℝ} {S : Finset ℝ}
    (hS : S.Nonempty) (hc : ∀ n, 0 ≤ c n) (hc0 : 0 < c 0) (hq : Monotone q) (hq0 : 0 < q 0)
    (hq1 : ∀ n, q n ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) :
    Antitone (lowCapAt φ c q G H S hS) ∧ Antitone (highCapAt φ c q G H S hS) := by
  constructor
  · intro T T' hTT'
    rw [lowCapAt_eq φ q G H S hS (mass_pos hc hc0 T), lowCapAt_eq φ q G H S hS (mass_pos hc hc0 T')]
    exact lowCap_antitone_p hφ hS hG (hq0.trans_le (avgExp_ge hc hc0 hq T)) (avgExp_mono hc hc0 hq hTT')
      (avgExp_le_one hc hc0 hq1 T')
  · intro T T' hTT'
    rw [highCapAt_eq φ q G H S hS (mass_pos hc hc0 T), highCapAt_eq φ q G H S hS (mass_pos hc hc0 T')]
    exact highCap_antitone_p hφ hS hG (hq0.le.trans (avgExp_ge hc hc0 hq T)) (avgExp_mono hc hc0 hq hTT')
      (avgExp_le_one hc hc0 hq1 T')

theorem caps_le_oneGen {φ : ℝ → ℝ} (hφ : Monotone φ) {c q : ℕ → ℝ} {G H : ℝ → ℝ} {S : Finset ℝ}
    (hS : S.Nonempty) (hc : ∀ n, 0 ≤ c n) (hc0 : 0 < c 0) (hq : Monotone q) (hq0 : 0 < q 0)
    (hq1 : ∀ n, q n ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hH : MonotoneOn H (S : Set ℝ)) (T : ℕ) :
    lowCapAt φ c q G H S hS T ≤ lowCap (capValue φ (q 0) G H) S hS ∧
      utilCapAt c q G H S hS T ≤ highCap (capValue id (q 0) G H) S hS := by
  constructor
  · rw [lowCapAt_eq φ q G H S hS (mass_pos hc hc0 T)]
    exact lowCap_antitone_p hφ hS hG hq0 (avgExp_ge hc hc0 hq T) (avgExp_le_one hc hc0 hq1 T)
  · unfold utilCapAt
    rw [highCapAt_eq id q G H S hS (mass_pos hc hc0 T)]
    exact (utilCap_antitone_p hS hH (avgExp_ge hc hc0 hq T)).2

def gap (G H : ℝ → ℝ) (m x : ℝ) : ℝ := (G m - H m) - (G x - H x)

noncomputable def threshold (p : ℝ) (G H : ℝ → ℝ) (m x : ℝ) : ℝ := (1 - p) * (H x - H m) / (p * gap G H m x)

noncomputable def Nstar (p : ℝ) (G H : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (threshold p G H (S.min' hS))

theorem geom_identity (p : ℝ) (N : ℕ) :
    p * ∑ n ∈ range N, (1 - p) ^ (n + 1) = (1 - p) - (1 - p) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem safe_bound {c q : ℕ → ℝ} {p : ℝ} (hc : ∀ n, 0 ≤ c n) (hcm : Monotone c) (hp : 0 < p) (hp1 : p ≤ 1)
    (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (T : ℕ) :
    p * ((T : ℝ) + 1) * safe c q T ≤ (1 - p) * mass c T := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ 1 := by linarith
  have hgeo : p * ∑ n ∈ range (T + 1), (1 - p) ^ (n + 1) ≤ 1 - p := by
    rw [geom_identity]; linarith [pow_nonneg h0 (T + 1 + 1)]
  have hanti : AntivaryOn c (fun n => (1 - p) ^ (n + 1)) ↑(range (T + 1)) := by
    intro i _ j _ hij
    apply hcm
    by_contra hji
    have hji' := not_le.1 hji
    exact absurd hij (not_lt.2 (pow_le_pow_of_le_one h0 h1 (by omega)))
  have hcheb := hanti.card_mul_sum_le_sum_mul_sum
  rw [Finset.card_range] at hcheb
  push_cast at hcheb
  have hsafe : safe c q T ≤ ∑ n ∈ range (T + 1), c n * (1 - p) ^ (n + 1) :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hr n) (hc n)
  have hT : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
  have hM := mass_nonneg hc T
  unfold mass at hM ⊢
  calc p * ((T : ℝ) + 1) * safe c q T
      ≤ p * (((T : ℝ) + 1) * ∑ n ∈ range (T + 1), c n * (1 - p) ^ (n + 1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsafe hT) hp.le
    _ ≤ p * ((∑ n ∈ range (T + 1), c n) * ∑ n ∈ range (T + 1), (1 - p) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hcheb hp.le
    _ = (∑ n ∈ range (T + 1), c n) * (p * ∑ n ∈ range (T + 1), (1 - p) ^ (n + 1)) := by ring
    _ ≤ (∑ n ∈ range (T + 1), c n) * (1 - p) := mul_le_mul_of_nonneg_left hgeo hM
    _ = (1 - p) * ∑ n ∈ range (T + 1), c n := by ring

theorem q_ge {q : ℕ → ℝ} {p : ℝ} (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    p ≤ q n := by
  have := pow_le_pow_of_le_one (show 0 ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith) (show 1 ≤ n + 1 by omega)
  rw [pow_one] at this
  linarith [hr n]

theorem lt_of_ceil_le {a : ℝ} {T : ℕ} (h : ⌈a⌉₊ ≤ T) : a < T + 1 := by
  have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have h2 : (⌈a⌉₊ : ℝ) ≤ T := by exact_mod_cast h
  linarith

theorem util_strict_at_horizon {c q : ℕ → ℝ} {p : ℝ} {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hc : ∀ n, 0 ≤ c n) (hcm : Monotone c) (hc0 : 0 < c 0) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1))
    (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ} (hN : Nstar p G H S hS < T + 1) :
    ∀ x ∈ S, x ≠ S.min' hS → safe c q T * G x + exposed c q T * (G x - H x) <
      safe c q T * G (S.min' hS) + exposed c q T * (G (S.min' hS) - H (S.min' hS)) := by
  intro x hx hxm
  set m := S.min' hS with hm_def
  have hm : m ∈ S := Finset.min'_mem S hS
  have hmx : m < x := lt_of_le_of_ne (Finset.min'_le S x hx) (Ne.symm hxm)
  have hgap : 0 < gap G H m x := by
    have := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hx) hmx
    simp only at this
    unfold gap; linarith
  have hthr : threshold p G H m x < T + 1 := lt_of_le_of_lt (Finset.le_sup' _ hx) hN
  have h1 : (1 - p) * (H x - H m) < (T + 1) * (p * gap G H m x) :=
    (div_lt_iff₀ (mul_pos hp hgap)).1 hthr
  have hb := safe_bound hc hcm hp hp1 hr T
  have hM := mass_pos hc hc0 T
  have hR0 := safe_nonneg hc hq1 T
  have key : safe c q T * (H x - H m) < mass c T * gap G H m x := by
    rcases le_or_gt (H x - H m) 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hR0 h, mul_pos hM hgap]
    · have hpT : 0 < p * ((T : ℝ) + 1) := by positivity
      have e1 : p * ((T : ℝ) + 1) * (safe c q T * (H x - H m)) ≤ (1 - p) * mass c T * (H x - H m) := by
        have := mul_le_mul_of_nonneg_right hb h.le
        linarith
      have e2 : (1 - p) * mass c T * (H x - H m) < p * ((T : ℝ) + 1) * (mass c T * gap G H m x) := by
        have := mul_lt_mul_of_pos_left h1 hM
        nlinarith
      exact lt_of_mul_lt_mul_left (e1.trans_lt e2) hpT.le
  have hE : exposed c q T = mass c T - safe c q T := by linarith [safe_add_exposed c q T]
  rw [hE]
  unfold gap at key
  nlinarith

theorem cautious_at_horizon {φ : ℝ → ℝ} (hφ : Chooser φ) {c q : ℕ → ℝ} {p : ℝ} {G H : ℝ → ℝ} {S : Finset ℝ}
    (hS : S.Nonempty) (hc : ∀ n, 0 ≤ c n) (hcm : Monotone c) (hc0 : 0 < c 0) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (hH : ∀ x ∈ S, 0 ≤ H x)
    (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ} (hN : ⌈Nstar p G H S hS⌉₊ ≤ T) :
    lowCapAt φ c q G H S hS T = S.min' hS := by
  have hN' : Nstar p G H S hS < T + 1 := lt_of_ceil_le hN
  have hutil := util_strict_at_horizon hS hc hcm hc0 hp hp1 hq1 hr hT hN'
  set m := S.min' hS with hm_def
  have hm : m ∈ S := Finset.min'_mem S hS
  have hq0 : ∀ n, 0 ≤ q n := fun n => hp.le.trans (q_ge hr hp.le hp1 n)
  have hopt : m ∈ optSet (genValue φ c q G H T) S := by
    refine mem_optSet.2 ⟨hm, fun y hy => ?_⟩
    rw [genValue_eq, genValue_eq]
    rcases eq_or_ne y m with rfl | hym
    · exact le_rfl
    · have hmy : m < y := lt_of_le_of_ne (Finset.min'_le S y hy) (Ne.symm hym)
      have hw := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) hmy
      simp only at hw
      exact follows_util hφ (safe_nonneg hc hq1 T) (exposed_nonneg hc hq0 T) (by linarith [hH m hm]) hw
        (hutil y hy hym).le
  exact le_antisymm (lowCap_le hopt) (Finset.min'_le S _ (mem_optSet.1 (lowCap_mem _ S hS)).1)

theorem highCap_at_horizon {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) {c q : ℕ → ℝ} {p : ℝ}
    {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) (hc : ∀ n, 0 ≤ c n) (hcm : Monotone c) (hc0 : 0 < c 0)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1))
    (hH : ∀ x ∈ S, 0 ≤ H x) (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ}
    (hN : ⌈Nstar p G H S hS⌉₊ ≤ T) :
    optSet (genValue φ c q G H T) S = {S.min' hS} ∧ highCapAt φ c q G H S hS T = S.min' hS := by
  have hN' : Nstar p G H S hS < T + 1 := lt_of_ceil_le hN
  have hutil := util_strict_at_horizon hS hc hcm hc0 hp hp1 hq1 hr hT hN'
  set m := S.min' hS with hm_def
  have hm : m ∈ S := Finset.min'_mem S hS
  have hq0 : ∀ n, 0 ≤ q n := fun n => hp.le.trans (q_ge hr hp.le hp1 n)
  have hE : 0 < exposed c q T :=
    lt_of_lt_of_le (mul_pos hc0 (hp.trans_le (q_ge hr hp.le hp1 0)))
      (Finset.single_le_sum (f := fun n => c n * q n) (fun n _ => mul_nonneg (hc n) (hq0 n))
        (Finset.mem_range.2 (Nat.succ_pos T)))
  have hlt : ∀ y ∈ S, y ≠ m → genValue φ c q G H T y < genValue φ c q G H T m := by
    intro y hy hym
    rw [genValue_eq, genValue_eq]
    have hmy : m < y := lt_of_le_of_ne (Finset.min'_le S y hy) (Ne.symm hym)
    have hw := hT (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) hmy
    simp only at hw
    exact follows_util_strict hφ hs (safe_nonneg hc hq1 T) hE (by linarith [hH m hm]) hw (hutil y hy hym)
  have hset : optSet (genValue φ c q G H T) S = {m} := by
    ext y
    rw [mem_optSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, h⟩
      by_contra hym
      exact absurd (h m hm) (not_le.2 (hlt y hy hym))
    · rintro rfl
      refine ⟨hm, fun z hz => ?_⟩
      rcases eq_or_ne z m with rfl | hzm
      · exact le_rfl
      · exact (hlt z hz hzm).le
  refine ⟨hset, ?_⟩
  have := highCap_mem (genValue φ c q G H T) S hS
  unfold highCapAt
  rw [hset, Finset.mem_singleton] at this
  exact this

theorem utilCapAt_eq_min {c q : ℕ → ℝ} {p : ℝ} {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hc : ∀ n, 0 ≤ c n) (hcm : Monotone c) (hc0 : 0 < c 0) (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1)
    (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (hH : ∀ x ∈ S, 0 ≤ H x)
    (hT : StrictAntiOn (fun x => G x - H x) (S : Set ℝ)) {T : ℕ} (hN : ⌈Nstar p G H S hS⌉₊ ≤ T) :
    utilCapAt c q G H S hS T = S.min' hS :=
  (highCap_at_horizon chooser_id strictMono_id hS hc hcm hc0 hp hp1 hq1 hr hH hT hN).2

theorem safe_small {c q : ℕ → ℝ} {p : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hW : Filter.Tendsto (mass c) Filter.atTop Filter.atTop) (hp : 0 < p) (hp1 : p ≤ 1)
    (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in Filter.atTop, safe c q T ≤ ε * mass c T := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ 1 := by linarith
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show 1 - p < 1 by linarith)
  have hterm : ∀ n, c n * (1 - q n) ≤ (if n ≤ n0 then c n else 0) + ε / 2 * c n := by
    intro n
    have hq1 : 1 - q n ≤ 1 := (hr n).trans (pow_le_one₀ h0 h1)
    split_ifs with h
    · nlinarith [hc n, mul_le_mul_of_nonneg_left hq1 (hc n)]
    · have h2 : 1 - q n ≤ ε / 2 :=
        (hr n).trans ((pow_le_pow_of_le_one h0 h1 (by omega : n0 ≤ n + 1)).trans hn0.le)
      nlinarith [mul_le_mul_of_nonneg_left h2 (hc n)]
  have hsum : ∀ T, safe c q T ≤ mass c n0 + ε / 2 * mass c T := by
    intro T
    have hite : ∑ n ∈ range (T + 1), (if n ≤ n0 then c n else 0) ≤ mass c n0 := by
      rw [← Finset.sum_filter]
      unfold mass
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega) (fun n _ _ => hc n)
    have hsplit : ∑ n ∈ range (T + 1), ((if n ≤ n0 then c n else 0) + ε / 2 * c n) =
        ∑ n ∈ range (T + 1), (if n ≤ n0 then c n else 0) + ε / 2 * mass c T := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass]
    have := Finset.sum_le_sum fun n (_ : n ∈ range (T + 1)) => hterm n
    unfold safe
    linarith
  filter_upwards [hW.eventually_ge_atTop (2 * mass c n0 / ε)] with T hT
  have := (div_le_iff₀ hε).1 hT
  linarith [hsum T]

theorem eventually_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {M Rx Ex Ry Ey : ℕ → ℝ} {gx wx gy wy : ℝ}
    (hx : ∀ T, Rx T + Ex T = M T) (hy : ∀ T, Ry T + Ey T = M T) (hRx : ∀ T, 0 ≤ Rx T) (hRy : ∀ T, 0 ≤ Ry T)
    (hsmall : ∀ ε > 0, ∀ᶠ T in Filter.atTop, Rx T ≤ ε * M T) (hwx : wx ≤ gx) (hwy : wy ≤ gy) (hw : wx < wy) :
    ∀ᶠ T in Filter.atTop, Rx T * φ gx + Ex T * φ wx ≤ Ry T * φ gy + Ey T * φ wy := by
  have key : ∀ T, Ry T * φ gy + Ey T * φ wy - (Rx T * φ gx + Ex T * φ wx) =
      Ry T * (φ gy - φ wy) - Rx T * (φ gx - φ wx) + M T * (φ wy - φ wx) := by
    intro T
    rw [show Ex T = M T - Rx T by linarith [hx T], show Ey T = M T - Ry T by linarith [hy T]]
    ring
  have hay : 0 ≤ φ gy - φ wy := sub_nonneg.2 (hφ.1 hwy)
  have hax : 0 ≤ φ gx - φ wx := sub_nonneg.2 (hφ.1 hwx)
  rcases eq_or_lt_of_le (hφ.1 hw.le) with hδ | hδ
  · have hgx : φ gx = φ wx := flat_of_eq hφ hw hδ hwx
    refine Filter.Eventually.of_forall fun T => ?_
    have e1 : φ gx - φ wx = 0 := by rw [hgx]; ring
    have e2 : φ wy - φ wx = 0 := by rw [hδ]; ring
    have := key T
    rw [e1, e2] at this
    nlinarith [mul_nonneg (hRy T) hay]
  · have hδ' : 0 < φ wy - φ wx := sub_pos.2 hδ
    have hε : 0 < (φ wy - φ wx) / ((φ gx - φ wx) + 1) := by positivity
    filter_upwards [hsmall _ hε] with T hT
    have hM : 0 ≤ M T := by
      have h0 : 0 ≤ (φ wy - φ wx) / ((φ gx - φ wx) + 1) * M T := (hRx T).trans hT
      by_contra hneg
      exact absurd h0 (not_le.2 (mul_neg_of_pos_of_neg hε (not_le.1 hneg)))
    have h1 : Rx T * (φ gx - φ wx) ≤ (φ wy - φ wx) / ((φ gx - φ wx) + 1) * M T * (φ gx - φ wx) :=
      mul_le_mul_of_nonneg_right hT hax
    have h2 : (φ wy - φ wx) / ((φ gx - φ wx) + 1) * (φ gx - φ wx) ≤ φ wy - φ wx := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : (φ wy - φ wx) / ((φ gx - φ wx) + 1) * M T * (φ gx - φ wx) ≤ M T * (φ wy - φ wx) := by
      have := mul_le_mul_of_nonneg_left h2 hM
      linarith
    have := key T
    nlinarith [mul_nonneg (hRy T) hay]

theorem chooser_chord_bound {φ : ℝ → ℝ} (hφ : Chooser φ) {gx wx wy : ℝ} (hw : wx < wy) :
    φ gx - φ wx ≤ max 1 ((gx - wx) / (wy - wx)) * (φ wy - φ wx) := by
  have hδ : 0 ≤ φ wy - φ wx := sub_nonneg.2 (hφ.1 hw.le)
  rcases le_or_gt gx wy with h | h
  · have := hφ.1 h
    nlinarith [le_max_left 1 ((gx - wx) / (wy - wx))]
  · have hs := hφ.2.slope_anti_adjacent (Set.mem_univ wx) (Set.mem_univ gx) hw h
    have hd : 0 < wy - wx := sub_pos.2 hw
    have hd' : 0 < gx - wy := sub_pos.2 h
    rw [div_le_div_iff₀ hd' hd] at hs
    have hK : (gx - wx) / (wy - wx) * (φ wy - φ wx) ≤ max 1 ((gx - wx) / (wy - wx)) * (φ wy - φ wx) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
    have e : (gx - wx) / (wy - wx) * (φ wy - φ wx) * (wy - wx) = (gx - wx) * (φ wy - φ wx) := by
      field_simp
    have : φ gx - φ wx ≤ (gx - wx) / (wy - wx) * (φ wy - φ wx) := by
      rw [← mul_le_mul_iff_of_pos_right hd, e]
      nlinarith
    linarith

theorem eventually_prefers_uniform {M Rx Ex Ry Ey : ℕ → ℝ} {gx wx gy wy : ℝ}
    (hx : ∀ T, Rx T + Ex T = M T) (hy : ∀ T, Ry T + Ey T = M T) (hRx : ∀ T, 0 ≤ Rx T) (hRy : ∀ T, 0 ≤ Ry T)
    (hsmall : ∀ ε > 0, ∀ᶠ T in Filter.atTop, Rx T ≤ ε * M T) (_hwx : wx ≤ gx) (hwy : wy ≤ gy) (hw : wx < wy) :
    ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → Rx T * φ gx + Ex T * φ wx ≤ Ry T * φ gy + Ey T * φ wy := by
  set K := max 1 ((gx - wx) / (wy - wx)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  filter_upwards [hsmall _ (one_div_pos.2 hK0)] with T hT φ hφ
  have key : Ry T * φ gy + Ey T * φ wy - (Rx T * φ gx + Ex T * φ wx) =
      Ry T * (φ gy - φ wy) - Rx T * (φ gx - φ wx) + M T * (φ wy - φ wx) := by
    rw [show Ex T = M T - Rx T by linarith [hx T], show Ey T = M T - Ry T by linarith [hy T]]
    ring
  have hay : 0 ≤ φ gy - φ wy := sub_nonneg.2 (hφ.1 hwy)
  have hδ : 0 ≤ φ wy - φ wx := sub_nonneg.2 (hφ.1 hw.le)
  have hc := chooser_chord_bound (gx := gx) hφ hw
  rw [← hKdef] at hc
  have hRK : Rx T * K ≤ M T := by
    have := mul_le_mul_of_nonneg_right hT hK0.le
    rwa [mul_assoc, mul_comm (M T), ← mul_assoc, one_div_mul_cancel hK0.ne', one_mul] at this
  have h1 : Rx T * (φ gx - φ wx) ≤ Rx T * (K * (φ wy - φ wx)) := mul_le_mul_of_nonneg_left hc (hRx T)
  have h2 : Rx T * K * (φ wy - φ wx) ≤ M T * (φ wy - φ wx) := mul_le_mul_of_nonneg_right hRK hδ
  have := key
  nlinarith [mul_nonneg (hRy T) hay]

theorem eventually_strict {φ : ℝ → ℝ} (hφ : Monotone φ) {M Rx Ex Ry Ey : ℕ → ℝ} {gx wx gy wy : ℝ}
    (hx : ∀ T, Rx T + Ex T = M T) (hy : ∀ T, Ry T + Ey T = M T) (hRy : ∀ T, 0 ≤ Ry T)
    (hsmall : ∀ ε > 0, ∀ᶠ T in Filter.atTop, Rx T ≤ ε * M T) (hM : ∀ᶠ T in Filter.atTop, 0 < M T)
    (hwx : wx ≤ gx) (hwy : wy ≤ gy) (hδ : φ wx < φ wy) :
    ∀ᶠ T in Filter.atTop, Rx T * φ gx + Ex T * φ wx < Ry T * φ gy + Ey T * φ wy := by
  have key : ∀ T, Ry T * φ gy + Ey T * φ wy - (Rx T * φ gx + Ex T * φ wx) =
      Ry T * (φ gy - φ wy) - Rx T * (φ gx - φ wx) + M T * (φ wy - φ wx) := by
    intro T
    rw [show Ex T = M T - Rx T by linarith [hx T], show Ey T = M T - Ry T by linarith [hy T]]
    ring
  have hay : 0 ≤ φ gy - φ wy := sub_nonneg.2 (hφ hwy)
  have hax : 0 ≤ φ gx - φ wx := sub_nonneg.2 (hφ hwx)
  have hδ' : 0 < φ wy - φ wx := sub_pos.2 hδ
  have hε : 0 < (φ wy - φ wx) / (2 * ((φ gx - φ wx) + 1)) := by positivity
  filter_upwards [hsmall _ hε, hM] with T hT hMT
  have h1 : Rx T * (φ gx - φ wx) ≤ (φ wy - φ wx) / (2 * ((φ gx - φ wx) + 1)) * M T * (φ gx - φ wx) :=
    mul_le_mul_of_nonneg_right hT hax
  have h2 : (φ wy - φ wx) / (2 * ((φ gx - φ wx) + 1)) * (φ gx - φ wx) ≤ (φ wy - φ wx) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : (φ wy - φ wx) / (2 * ((φ gx - φ wx) + 1)) * M T * (φ gx - φ wx) ≤ M T * ((φ wy - φ wx) / 2) := by
    have := mul_le_mul_of_nonneg_left h2 hMT.le
    linarith
  have h4 : 0 < M T * (φ wy - φ wx) := mul_pos hMT hδ'
  have := key T
  nlinarith [mul_nonneg (hRy T) hay]

theorem eventually_cautious {φ : ℝ → ℝ} (hφ : Chooser φ) {c q : ℕ → ℝ} {p : ℝ} {G H : ℝ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hW : Filter.Tendsto (mass c) Filter.atTop Filter.atTop) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) {x y : ℝ} (hHx : 0 ≤ H x) (hHy : 0 ≤ H y)
    (hw : G x - H x < G y - H y) :
    ∀ᶠ T in Filter.atTop, genValue φ c q G H T x ≤ genValue φ c q G H T y := by
  filter_upwards [eventually_prefers hφ (safe_add_exposed c q) (safe_add_exposed c q) (safe_nonneg hc hq1)
    (safe_nonneg hc hq1) (fun ε hε => safe_small hc hW hp hp1 hr hε) (by linarith : G x - H x ≤ G x)
    (by linarith : G y - H y ≤ G y) hw] with T hT
  rw [genValue_eq, genValue_eq]
  exact hT

theorem eventually_cautious_uniform {c q : ℕ → ℝ} {p : ℝ} {G H : ℝ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hW : Filter.Tendsto (mass c) Filter.atTop Filter.atTop) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) {x y : ℝ} (hHx : 0 ≤ H x) (hHy : 0 ≤ H y)
    (hw : G x - H x < G y - H y) :
    ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → genValue φ c q G H T x ≤ genValue φ c q G H T y := by
  filter_upwards [eventually_prefers_uniform (safe_add_exposed c q) (safe_add_exposed c q) (safe_nonneg hc hq1)
    (safe_nonneg hc hq1) (fun ε hε => safe_small hc hW hp hp1 hr hε) (by linarith : G x - H x ≤ G x)
    (by linarith : G y - H y ≤ G y) hw] with T hT φ hφ
  rw [genValue_eq, genValue_eq]
  exact hT φ hφ

theorem eventually_cautious_strict {φ : ℝ → ℝ} (hφ : Monotone φ) {c q : ℕ → ℝ} {p : ℝ} {G H : ℝ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hW : Filter.Tendsto (mass c) Filter.atTop Filter.atTop) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq1 : ∀ n, q n ≤ 1) (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) {x y : ℝ} (hHx : 0 ≤ H x) (hHy : 0 ≤ H y)
    (hδ : φ (G x - H x) < φ (G y - H y)) :
    ∀ᶠ T in Filter.atTop, genValue φ c q G H T x < genValue φ c q G H T y := by
  filter_upwards [eventually_strict hφ (safe_add_exposed c q) (safe_add_exposed c q) (safe_nonneg hc hq1)
    (fun ε hε => safe_small hc hW hp hp1 hr hε) (hW.eventually_gt_atTop 0) (by linarith : G x - H x ≤ G x)
    (by linarith : G y - H y ≤ G y) hδ] with T hT
  rw [genValue_eq, genValue_eq]
  exact hT

theorem longrun_shares {φ : ℝ → ℝ} (hφ : Chooser φ) {c qx qy : ℕ → ℝ} {px : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hW : Filter.Tendsto (mass c) Filter.atTop Filter.atTop) (hpx : 0 < px) (hpx1 : px ≤ 1)
    (hqx1 : ∀ n, qx n ≤ 1) (hrx : ∀ n, 1 - qx n ≤ (1 - px) ^ (n + 1)) (hqy1 : ∀ n, qy n ≤ 1)
    {gx wx gy wy : ℝ} (hwx : wx ≤ gx) (hwy : wy ≤ gy) (hw : wx < wy) :
    ∀ᶠ T in Filter.atTop, ∑ n ∈ range (T + 1), c n * lv φ (qx n) gx wx ≤
      ∑ n ∈ range (T + 1), c n * lv φ (qy n) gy wy := by
  filter_upwards [eventually_prefers hφ (safe_add_exposed c qx) (safe_add_exposed c qy) (safe_nonneg hc hqx1)
    (safe_nonneg hc hqy1) (fun ε hε => safe_small hc hW hpx hpx1 hrx hε) hwx hwy hw] with T hT
  rw [sum_lv, sum_lv]
  exact hT

section Bridge

variable {W : World}

noncomputable def genW (C : Contract W) (n : ℕ) : ℝ :=
  ∑ b ∈ (W.upto n).filter (fun b => W.gen b = n), C.chance b

theorem genW_nonneg (C : Contract W) (n : ℕ) : 0 ≤ genW C n :=
  Finset.sum_nonneg fun b _ => (C.chance_pos b).le

theorem sum_by_gen (C : Contract W) (f : ℕ → ℝ) (T : ℕ) :
    ∑ b ∈ W.upto T, C.chance b * f (W.gen b) = ∑ n ∈ range (T + 1), genW C n * f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := W.upto T) (t := range (T + 1)) (g := W.gen)
    (fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le (W.mem_upto.1 hb)))]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnT : n ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hset : (W.upto T).filter (fun b => W.gen b = n) = (W.upto n).filter (fun b => W.gen b = n) := by
    ext b
    simp only [Finset.mem_filter, World.mem_upto]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
  rw [hset, genW, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.1 hb).2]

theorem mass_genW (C : Contract W) (T : ℕ) : mass (genW C) T = ∑ b ∈ W.upto T, C.chance b := by
  have h := sum_by_gen C (fun _ => 1) T
  simp only [mul_one] at h
  rw [mass, h]

structure Hazard {W : World} (C : Contract W) where
  after : C.State → W.Being → Bool
  q : ℕ → ℝ
  uniform : ∀ b, ∑ s ∈ C.states.filter (fun s => after s b), C.prob s = q (W.gen b) * ∑ s ∈ C.states, C.prob s
  q_mem : ∀ n, 0 ≤ q n ∧ q n ≤ 1
  inhabited : Nonempty C.State

structure Accumulates {W : World} {C : Contract W} (Z : Hazard C) (p : ℝ) : Prop where
  p_pos : 0 < p
  p_le : p ≤ 1
  bound : ∀ n, 1 - Z.q n ≤ (1 - p) ^ (n + 1)

def Irreversible {W : World} {C : Contract W} (Z : Hazard C) : Prop := Monotone Z.q

def Reversible {W : World} {C : Contract W} (Z : Hazard C) (p : ℝ) : Prop := ∀ n, Z.q n = p

structure NonShrinking (C : Contract W) : Prop where
  present : 0 < genW C 0
  mono : Monotone (genW C)

theorem NonShrinking.continues {C : Contract W} (h : NonShrinking C) : Continues C := by
  unfold Continues
  have hle : ∀ T : ℕ, (T : ℝ) * genW C 0 ≤ ∑ b ∈ W.upto T, C.chance b := by
    intro T
    rw [← mass_genW, mass]
    calc (T : ℝ) * genW C 0 ≤ ((T : ℝ) + 1) * genW C 0 := by nlinarith [h.present]
      _ = ∑ _n ∈ range (T + 1), genW C 0 := by simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ n ∈ range (T + 1), genW C n := Finset.sum_le_sum fun n _ => h.mono (Nat.zero_le n)
  refine Filter.tendsto_atTop_mono hle ?_
  exact Filter.Tendsto.atTop_mul_const h.present tendsto_natCast_atTop_atTop

theorem continues_of_humans (C : Contract W) (h : ∀ n, ∃ b, W.gen b = n ∧ W.kind b = .human ∧ W.Single b) :
    Continues C := by
  obtain ⟨b0, -, hk0, hs0⟩ := h 0
  have hsingle : ∀ b, W.Single b → (W.finite_lineage (W.lineage b)).toFinset = {b} := by
    intro b hb
    ext b'
    rw [Finset.mem_singleton, Set.Finite.mem_toFinset]
    exact ⟨fun h' => hb b' h', fun h' => h' ▸ rfl⟩
  have hstand : ∀ b, W.Single b → C.chance b = C.standing (W.lineage b) := by
    intro b hb
    have := C.standing_split (W.lineage b)
    rw [hsingle b hb, Finset.sum_singleton] at this
    exact this
  have hch : ∀ b, W.kind b = .human → W.Single b → C.chance b = C.chance b0 := by
    intro b hb hs
    rw [hstand b hs, hstand b0 hs0]
    exact C.persons_equal b b0 (by rw [hb]; decide) (by rw [hk0]; decide)
  have hlow : ∀ n, C.chance b0 ≤ genW C n := by
    intro n
    obtain ⟨b, hg, hk, hs⟩ := h n
    rw [← hch b hk hs]
    exact Finset.single_le_sum (f := C.chance) (fun b _ => (C.chance_pos b).le)
      (Finset.mem_filter.2 ⟨W.mem_upto.2 hg.le, hg⟩)
  unfold Continues
  have hle : ∀ T : ℕ, (T : ℝ) * C.chance b0 ≤ ∑ b ∈ W.upto T, C.chance b := by
    intro T
    rw [← mass_genW, mass]
    calc (T : ℝ) * C.chance b0 ≤ ((T : ℝ) + 1) * C.chance b0 := by nlinarith [C.chance_pos b0]
      _ = ∑ _n ∈ range (T + 1), C.chance b0 := by simp [Finset.sum_const, Finset.card_range]
      _ ≤ ∑ n ∈ range (T + 1), genW C n := Finset.sum_le_sum fun n _ => hlow n
  exact Filter.tendsto_atTop_mono hle
    (Filter.Tendsto.atTop_mul_const (C.chance_pos b0) tendsto_natCast_atTop_atTop)

structure CatLaws {W : World} {C : Contract W} (Z : Hazard C) where
  d : Domain
  grid : Finset ℝ
  grid_nonempty : grid.Nonempty
  law : ℝ → C.Law
  gain : ℝ → ℝ
  harm : ℝ → ℝ
  feasible : ∀ x ∈ grid, law x ∈ C.feasible
  gives : ∀ x ∈ grid, ∀ s b, C.welfare (law x) s b = if Z.after s b then gain x - harm x else gain x
  capped : ∀ x ∈ grid, ∀ s h, C.power (law x) s d h ≤ x

structure Worse {W : World} {C : Contract W} {Z : Hazard C} (K : CatLaws Z) : Prop where
  harm_nonneg : ∀ x ∈ K.grid, 0 ≤ K.harm x
  strict : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ)

namespace Hazard

variable {C : Contract W} (Z : Hazard C)

include Z in

theorem stateMass_pos : 0 < Contract.mass C := by
  obtain ⟨s⟩ := Z.inhabited
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

end Hazard

namespace CatLaws

variable {C : Contract W} {Z : Hazard C} (K : CatLaws Z)

theorem being_value {x : ℝ} (hx : x ∈ K.grid) (φ : ℝ → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare (K.law x) s b) =
      Contract.mass C * lv φ (Z.q (W.gen b)) (K.gain x) (K.gain x - K.harm x) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => Z.after s b = true)
    (fun s => C.prob s * φ (C.welfare (K.law x) s b))
  have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => Z.after s b = true) C.prob
  have h1 : ∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s * φ (C.welfare (K.law x) s b) =
      (∑ s ∈ C.states.filter (fun s => Z.after s b = true), C.prob s) * φ (K.gain x - K.harm x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [K.gives x hx s b, ite_eq_left (Finset.mem_filter.1 hs).2]
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s * φ (C.welfare (K.law x) s b) =
      (∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s) * φ (K.gain x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [K.gives x hx s b, ite_eq_right (Finset.mem_filter.1 hs).2]
  have hu := Z.uniform b
  have hnot : ∑ s ∈ C.states.filter (fun s => ¬ Z.after s b = true), C.prob s =
      (1 - Z.q (W.gen b)) * Contract.mass C := by
    unfold Contract.mass
    linarith
  rw [← hsplit, h1, h2, hu, hnot]
  unfold lv Contract.mass
  ring

theorem value_eq {x : ℝ} (hx : x ∈ K.grid) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ (K.law x) = Contract.mass C * genValue φ (genW C) Z.q K.gain K.harm T x := by
  unfold Contract.value
  rw [Finset.sum_comm]
  have h := sum_by_gen C (fun n => lv φ (Z.q n) (K.gain x) (K.gain x - K.harm x)) T
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare (K.law x) s b)
      = ∑ b ∈ W.upto T, Contract.mass C * (C.chance b * lv φ (Z.q (W.gen b)) (K.gain x) (K.gain x - K.harm x)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare (K.law x) s b)
            = C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare (K.law x) s b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = _ := by rw [K.being_value hx φ b]; ring
    _ = Contract.mass C * genValue φ (genW C) Z.q K.gain K.harm T x := by
        rw [← Finset.mul_sum, h]
        rfl

theorem value_const {x : ℝ} (hx : x ∈ K.grid) {p : ℝ} (hq : ∀ b, Z.q (W.gen b) = p) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ (K.law x) = Contract.mass C * (∑ b ∈ W.upto T, C.chance b) * capValue φ p K.gain K.harm x := by
  unfold Contract.value
  rw [Finset.sum_comm]
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare (K.law x) s b)
      = ∑ b ∈ W.upto T, Contract.mass C * C.chance b * capValue φ p K.gain K.harm x := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare (K.law x) s b)
            = C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare (K.law x) s b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = _ := by rw [K.being_value hx φ b, hq b]; unfold capValue; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem not_superior_of_const {p : ℝ} (hq : ∀ b, Z.q (W.gen b) = p) (hne : ∀ T, (W.upto T).Nonempty) {x y : ℝ}
    (hx : x ∈ K.grid) (hy : y ∈ K.grid) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : capValue φ p K.gain K.harm y < capValue φ p K.gain K.harm x) : ¬ C.Superior (K.law y) (K.law x) := by
  refine not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => ?_)
  rw [K.value_const hy hq, K.value_const hx hq]
  have hw : 0 < ∑ b ∈ W.upto T, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) (hne T)
  exact mul_lt_mul_of_pos_left h (mul_pos Z.stateMass_pos hw)

theorem superior_of_worse {p : ℝ} (hA : Accumulates Z p) (hC : Continues C) {x y : ℝ} (hx : x ∈ K.grid)
    (hy : y ∈ K.grid) (hHx : 0 ≤ K.harm x) (hHy : 0 ≤ K.harm y)
    (hw : K.gain x - K.harm x < K.gain y - K.harm y) : C.Superior (K.law y) (K.law x) := by
  have hW : Filter.Tendsto (mass (genW C)) Filter.atTop Filter.atTop := by
    have e : mass (genW C) = fun T => ∑ b ∈ W.upto T, C.chance b := funext (mass_genW C)
    rw [e]; exact hC
  have hs := Z.stateMass_pos
  have hq1 : ∀ n, Z.q n ≤ 1 := fun n => (Z.q_mem n).2
  refine ⟨?_, id, chooser_id, ?_⟩
  · filter_upwards [eventually_cautious_uniform (genW_nonneg C) hW hA.p_pos hA.p_le hq1 hA.bound hHx hHy hw]
      with T hT φ hφ
    rw [K.value_eq hx, K.value_eq hy]
    exact mul_le_mul_of_nonneg_left (hT φ hφ) hs.le
  · filter_upwards [eventually_cautious_strict monotone_id (genW_nonneg C) hW hA.p_pos hA.p_le hq1 hA.bound
      hHx hHy hw] with T hT
    rw [K.value_eq hx, K.value_eq hy]
    exact mul_lt_mul_of_pos_left hT hs

theorem justified_maximizes {p : ℝ} (hA : Accumulates Z p) (hC : Continues C) (hH : ∀ x ∈ K.grid, 0 ≤ K.harm x)
    {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) :
    ∀ y ∈ K.grid, K.gain y - K.harm y ≤ K.gain x - K.harm x := by
  intro y hy
  by_contra h
  exact hJ.2 (K.law y) (K.feasible y hy)
    (K.superior_of_worse hA hC hx hy (hH x hx) (hH y hy) (not_le.1 h))

theorem justified_eq_min {p : ℝ} (hA : Accumulates Z p) (hC : Continues C) (hT : Worse K) {x : ℝ}
    (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) : x = K.grid.min' K.grid_nonempty := by
  have hm := Finset.min'_mem K.grid K.grid_nonempty
  have h := K.justified_maximizes hA hC hT.harm_nonneg hx hJ _ hm
  by_contra hne
  have hlt : K.grid.min' K.grid_nonempty < x := lt_of_le_of_ne (Finset.min'_le _ _ hx) (Ne.symm hne)
  have := hT.strict (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hx) hlt
  simp only at this
  linarith

theorem justified_of_best {p : ℝ} (hA : Accumulates Z p) (hC : Continues C) (hH : ∀ x ∈ K.grid, 0 ≤ K.harm x)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) {x : ℝ} (hx : x ∈ K.grid)
    (hbest : ∀ y ∈ K.grid, y ≠ x → K.gain y - K.harm y < K.gain x - K.harm x) : C.Justified (K.law x) := by
  refine ⟨K.feasible x hx, fun l hl hsup => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  rcases eq_or_ne y x with rfl | hyx
  · exact superior_irrefl _ hsup
  · obtain ⟨-, φ, hφ, hlt⟩ := K.superior_of_worse hA hC hy hx (hH y hy) (hH x hx) (hbest y hy hyx)
    exact not_superior_of_lt hφ hlt hsup

theorem justified_iff {p : ℝ} (hA : Accumulates Z p) (hC : Continues C) (hT : Worse K)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) {x : ℝ} (hx : x ∈ K.grid) :
    C.Justified (K.law x) ↔ x = K.grid.min' K.grid_nonempty := by
  refine ⟨K.justified_eq_min hA hC hT hx, fun h => ?_⟩
  subst h
  have hm := Finset.min'_mem K.grid K.grid_nonempty
  refine K.justified_of_best hA hC hT.harm_nonneg only hm fun y hy hym => ?_
  have hlt : K.grid.min' K.grid_nonempty < y := lt_of_le_of_ne (Finset.min'_le _ _ hy) (Ne.symm hym)
  exact hT.strict (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) hlt

theorem min_justified (hT : Worse K) (h0 : 0 < genW C 0) (hq0 : 0 < Z.q 0)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) :
    C.Justified (K.law (K.grid.min' K.grid_nonempty)) := by
  have hm := Finset.min'_mem K.grid K.grid_nonempty
  refine ⟨K.feasible _ hm, fun l hl hs => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  rcases eq_or_ne y (K.grid.min' K.grid_nonempty) with hym | hym
  · rw [hym] at hs
    exact superior_irrefl _ hs
  have hmy : K.grid.min' K.grid_nonempty < y := lt_of_le_of_ne (Finset.min'_le _ _ hy) (Ne.symm hym)
  have hw := hT.strict (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) hmy
  simp only at hw
  have hHm := hT.harm_nonneg _ hm
  refine not_superior_of_lt (chooser_min (K.gain (K.grid.min' K.grid_nonempty) -
    K.harm (K.grid.min' K.grid_nonempty))) (Filter.Eventually.of_forall fun T => ?_) hs
  rw [K.value_eq hy, K.value_eq hm, genValue_eq, genValue_eq]
  apply mul_lt_mul_of_pos_left _ Z.stateMass_pos
  have hE : 0 < exposed (genW C) Z.q T :=
    lt_of_lt_of_le (mul_pos h0 hq0) (Finset.single_le_sum (f := fun n => genW C n * Z.q n)
      (fun n _ => mul_nonneg (genW_nonneg C n) (Z.q_mem n).1) (Finset.mem_range.2 (Nat.succ_pos T)))
  have hR : 0 ≤ safe (genW C) Z.q T := safe_nonneg (genW_nonneg C) (fun n => (Z.q_mem n).2) T
  have a1 : min (K.gain (K.grid.min' K.grid_nonempty)) (K.gain (K.grid.min' K.grid_nonempty) -
      K.harm (K.grid.min' K.grid_nonempty)) =
      K.gain (K.grid.min' K.grid_nonempty) - K.harm (K.grid.min' K.grid_nonempty) := min_eq_right (by linarith)
  have a3 : min (K.gain y) (K.gain (K.grid.min' K.grid_nonempty) - K.harm (K.grid.min' K.grid_nonempty)) ≤
      K.gain (K.grid.min' K.grid_nonempty) - K.harm (K.grid.min' K.grid_nonempty) := min_le_right _ _
  have a4 : min (K.gain y - K.harm y) (K.gain (K.grid.min' K.grid_nonempty) -
      K.harm (K.grid.min' K.grid_nonempty)) = K.gain y - K.harm y := min_eq_left hw.le
  simp only [a1, a4, min_self]
  nlinarith [mul_le_mul_of_nonneg_left a3 hR, mul_lt_mul_of_pos_left hw hE]

theorem justified_power_le {p : ℝ} (hA : Accumulates Z p) (hC : Continues C) (hT : Worse K) {x : ℝ}
    (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) (s : C.State) (h : W.Being ⊕ W.Entity) :
    C.power (K.law x) s K.d h ≤ K.grid.min' K.grid_nonempty := by
  have e := K.justified_eq_min hA hC hT hx hJ
  exact (K.capped x hx s h).trans e.le

noncomputable def capAt (T : ℕ) : ℝ := highCap (fun x => C.value T id (K.law x)) K.grid K.grid_nonempty

noncomputable def lowCapV (φ : ℝ → ℝ) (T : ℕ) : ℝ := lowCap (fun x => C.value T φ (K.law x)) K.grid K.grid_nonempty

theorem capAt_eq (T : ℕ) : K.capAt T = utilCapAt (genW C) Z.q K.gain K.harm K.grid K.grid_nonempty T := by
  unfold capAt utilCapAt highCapAt
  exact highCap_congr _ Z.stateMass_pos fun x hx => K.value_eq hx T id

theorem lowCapV_eq (φ : ℝ → ℝ) (T : ℕ) :
    K.lowCapV φ T = lowCapAt φ (genW C) Z.q K.gain K.harm K.grid K.grid_nonempty T := by
  unfold lowCapV lowCapAt
  exact lowCap_congr _ Z.stateMass_pos fun x hx => K.value_eq hx T φ

theorem capAt_antitone (hI : Irreversible Z) (h0 : 0 < genW C 0) (hH : MonotoneOn K.harm (K.grid : Set ℝ)) :
    Antitone K.capAt := by
  intro T T' hTT'
  rw [K.capAt_eq, K.capAt_eq]
  exact (utilCaps_antitone K.grid_nonempty (genW_nonneg C) h0 hI hH).1 hTT'

theorem capAt_reversible {p : ℝ} (hR : Reversible Z p) (h0 : 0 < genW C 0) (T : ℕ) :
    K.capAt T = highCap (capValue id p K.gain K.harm) K.grid K.grid_nonempty := by
  rw [K.capAt_eq]
  have e : Z.q = fun _ => p := funext hR
  rw [e]
  exact (reversible_caps id p _ _ _ _ (mass_pos (genW_nonneg C) h0 T)).2

theorem capAt_eq_min {p : ℝ} (hA : Accumulates Z p) (hN : NonShrinking C) (hT : Worse K) {T : ℕ}
    (hNT : ⌈Nstar p K.gain K.harm K.grid K.grid_nonempty⌉₊ ≤ T) : K.capAt T = K.grid.min' K.grid_nonempty := by
  rw [K.capAt_eq]
  exact utilCapAt_eq_min _ (genW_nonneg C) hN.mono hN.present hA.p_pos hA.p_le (fun n => (Z.q_mem n).2) hA.bound
    hT.harm_nonneg hT.strict hNT

theorem lowCapV_eq_min {φ : ℝ → ℝ} (hφ : Chooser φ) {p : ℝ} (hA : Accumulates Z p) (hN : NonShrinking C)
    (hT : Worse K) {T : ℕ} (hNT : ⌈Nstar p K.gain K.harm K.grid K.grid_nonempty⌉₊ ≤ T) :
    K.lowCapV φ T = K.grid.min' K.grid_nonempty := by
  rw [K.lowCapV_eq]
  exact cautious_at_horizon hφ _ (genW_nonneg C) hN.mono hN.present hA.p_pos hA.p_le (fun n => (Z.q_mem n).2)
    hA.bound hT.harm_nonneg hT.strict hNT

end CatLaws

end Bridge

namespace Models

open Concentration.Models (prob prob_pos pw pw_mem pw_eq gridA gridA_ne gridA_01)

abbrev world (ι : Type) [Inhabited ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite) : World where
  Being := ι × Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := g b.1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ι × Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨(default, 0), Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  earth_now _ _ := rfl
  finite_upto T := ((hfin T).prod Set.finite_univ).subset fun _ hb => ⟨hb, Set.mem_univ _⟩
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

theorem prob_sum (p : ℝ) : ∑ s : Fin 2 × Fin 2, prob p s = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  ring

noncomputable abbrev contract (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (F : Set ℝ) (G H : ℝ → ℝ) (hG : ∀ l, G l ≤ 1) (hH : ∀ l, 0 ≤ H l) (p : ℝ) (hp : 0 < p ∧ p < 1)
    (aft : Fin 2 × Fin 2 → ℕ → Bool) : Contract (world ι g hfin) :=
  Assemble.assemble ℝ F
    { State := Fin 2 × Fin 2, states := Finset.univ, prob := prob p, prob_pos := prob_pos hp
      bad := fun s b => b.2 = s.1, some_bad := fun s => ⟨(default, s.1), rfl⟩
      some_good := fun s => ⟨(default, s.1 + 1), trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
      bad_possible := fun b _ =>
        ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), (by decide : ∀ i : Fin 2, ¬ (i = i + 1)) b.2⟩⟩
      standing_split := fun L => by
        rw [show ((world ι g hfin).finite_lineage L).toFinset = {L} by ext b; simp]
        simp
      animal_lower := fun _ _ h _ => absurd h (show ¬ (Kind.human = Kind.animal) by decide) }
    { welfare := fun l s b => if aft s (g b.1) then G l - H l else G l
      suffering := fun l s b => 1 - (if aft s (g b.1) then G l - H l else G l), share := fun _ _ _ => 0
      good := fun _ x _ => x + 1, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 0, regen := fun _ x => x
      suffering_nonneg := fun l s b => by split_ifs <;> linarith [hG l, hH l], welfare_eq := fun _ _ _ => by ring
      good_mono_share := fun _ _ => fun _ _ h => by simpa using h, regen_mono := fun _ => fun _ _ h => h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := { checks := fun _ _ _ => False, needs := fun _ _ => ∅
            power := fun l _ _ h => if h = Sum.inr () then pw l else 0
            power_nonneg := fun l _ _ h => by
              split_ifs
              exacts [(pw_mem l).1, le_rfl]
            power_total := fun l _ _ Hs => by
              rw [Finset.sum_ite_eq']
              split_ifs
              exacts [(pw_mem l).2, zero_le_one] })

noncomputable abbrev hazard (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (F : Set ℝ) (G H : ℝ → ℝ) (hG : ∀ l, G l ≤ 1) (hH : ∀ l, 0 ≤ H l) (p : ℝ) (hp : 0 < p ∧ p < 1)
    (aft : Fin 2 × Fin 2 → ℕ → Bool) (qf : ℕ → ℝ) (hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1)
    (huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob p s = qf n) :
    Hazard (contract ι g hfin F G H hG hH p hp aft) where
  after s b := aft s (g b.1)
  q := qf
  uniform b := by
    show ∑ s ∈ Finset.univ.filter (fun s => aft s (g b.1)), prob p s = qf (g b.1) * ∑ s ∈ Finset.univ, prob p s
    rw [huni, prob_sum, mul_one]
  q_mem := hqf
  inhabited := ⟨(0, 0)⟩

noncomputable abbrev catLaws (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (grid : Finset ℝ) (hne : grid.Nonempty) (h01 : ∀ x ∈ grid, 0 ≤ x ∧ x ≤ 1)
    (G H : ℝ → ℝ) (hG : ∀ l, G l ≤ 1) (hH : ∀ l, 0 ≤ H l) (p : ℝ) (hp : 0 < p ∧ p < 1)
    (aft : Fin 2 × Fin 2 → ℕ → Bool) (qf : ℕ → ℝ) (hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1)
    (huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob p s = qf n) :
    CatLaws (hazard ι g hfin (grid : Set ℝ) G H hG hH p hp aft qf hqf huni) where
  d := .force
  grid := grid
  grid_nonempty := hne
  law x := x
  gain := G
  harm := H
  feasible _ hx := hx
  gives _ _ _ _ := rfl
  capped x hx _ h := by
    show (if h = Sum.inr () then pw x else 0) ≤ x
    split_ifs
    · rw [pw_eq (h01 x hx).1 (h01 x hx).2]
    · exact (h01 x hx).1

def aftI (s : Fin 2 × Fin 2) (n : ℕ) : Bool := decide (s.2 = 1) || decide (1 ≤ n)

def aftR (s : Fin 2 × Fin 2) (_ : ℕ) : Bool := decide (s.2 = 1)

noncomputable def qI (p : ℝ) (n : ℕ) : ℝ := if n = 0 then p else 1

theorem qI_mem (n : ℕ) : 0 ≤ qI (1 / 2) n ∧ qI (1 / 2) n ≤ 1 := by
  unfold qI; split_ifs <;> norm_num

theorem huniI (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftI s n), prob (1 / 2) s = qI (1 / 2) n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => simp [aftI, qI, Fintype.sum_prod_type, prob]; norm_num
  | succ k => simp [aftI, qI, Fintype.sum_prod_type, prob]; norm_num

theorem huniR (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftR s n), prob (1 / 2) s = (fun _ => 1 / 2) n := by
  rw [Finset.sum_filter]
  simp [aftR, Fintype.sum_prod_type, prob]
  norm_num

theorem half_mem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩

theorem accumulates_qI {W : World} {C : Contract W} (Z : Hazard C) (hZ : Z.q = qI (1 / 2)) :
    Accumulates Z (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun n => ?_⟩
  rw [hZ]
  unfold qI
  split_ifs with h
  · subst h; norm_num
  · rw [sub_self]; positivity

theorem qI_mono : Monotone (qI (1 / 2)) := by
  intro n m hnm
  unfold qI
  split_ifs with h1 h2 h2
  · exact le_rfl
  · norm_num
  · exfalso; omega
  · exact le_rfl

noncomputable def gainM (x : ℝ) : ℝ := pw x

noncomputable def harmM (x : ℝ) : ℝ := 2 * pw x ^ 2

noncomputable def harmC (_ : ℝ) : ℝ := 1 / 2

theorem gainM_le (l : ℝ) : gainM l ≤ 1 := (pw_mem l).2

theorem harmM_nonneg (l : ℝ) : 0 ≤ harmM l := by unfold harmM; positivity

theorem harmC_nonneg (l : ℝ) : 0 ≤ harmC l := by unfold harmC; norm_num

theorem pw_q : pw (1 / 4) = 1 / 4 := pw_eq (by norm_num) (by norm_num)

theorem pw_h : pw (1 / 2) = 1 / 2 := pw_eq (by norm_num) (by norm_num)

theorem pw_1 : pw 1 = 1 := pw_eq (by norm_num) (by norm_num)

theorem minA : gridA.min' gridA_ne = 1 / 4 := by
  refine le_antisymm (Finset.min'_le _ _ (by simp [gridA])) (Finset.le_min' _ _ _ fun y hy => ?_)
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> norm_num

theorem strictA : StrictAntiOn (fun x => gainM x - harmM x) (gridA : Set ℝ) := by
  intro a ha b hb hab
  simp only [gridA, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  simp only [gainM, harmM]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | (norm_num at hab; done) | norm_num [pw_q, pw_h, pw_1]

theorem optA {z : ℝ} : z ∈ optSet (capValue id (1 / 2) gainM harmM) gridA ↔ z = 1 / 2 := by
  rw [mem_optSet]
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, capValue_id, gainM,
    harmM, pw_q, pw_h, pw_1]
  constructor
  · rintro ⟨rfl | rfl | rfl, -, h2, -⟩
    · norm_num [pw_q, pw_h] at h2
    · norm_num
    · norm_num [pw_1, pw_h] at h2
  · rintro rfl
    norm_num [pw_q, pw_h, pw_1]

theorem highA : highCap (capValue id (1 / 2) gainM harmM) gridA gridA_ne = 1 / 2 :=
  optA.1 (highCap_mem _ _ _)

theorem finN : ∀ T, {i : ℕ | id i ≤ T}.Finite := fun T => Set.finite_le_nat T

theorem genW_endless (F : Set ℝ) (G H : ℝ → ℝ) (hG : ∀ l, G l ≤ 1) (hH : ∀ l, 0 ≤ H l) (p : ℝ)
    (hp : 0 < p ∧ p < 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) (n : ℕ) :
    genW (contract ℕ id finN F G H hG hH p hp aft) n = 2 := by
  unfold genW
  have e : ((world ℕ id finN).upto n).filter (fun b => (world ℕ id finN).gen b = n) = {(n, 0), (n, 1)} := by
    ext ⟨k, i⟩
    simp only [Finset.mem_filter, World.upto, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    show (k ≤ n ∧ k = n) ↔ (k = n ∧ i = 0) ∨ (k = n ∧ i = 1)
    fin_cases i <;> simp <;> omega
  rw [e, Finset.sum_pair (by simp)]
  norm_num

theorem nonShrinking_endless (F : Set ℝ) (G H : ℝ → ℝ) (hG : ∀ l, G l ≤ 1) (hH : ∀ l, 0 ≤ H l) (p : ℝ)
    (hp : 0 < p ∧ p < 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) :
    NonShrinking (contract ℕ id finN F G H hG hH p hp aft) :=
  ⟨by rw [genW_endless]; norm_num, fun n m _ => by rw [genW_endless, genW_endless]⟩

noncomputable abbrev CI := contract ℕ id finN (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aftI

noncomputable abbrev ZI := hazard ℕ id finN (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aftI
  (qI (1 / 2)) qI_mem huniI

noncomputable abbrev KI := catLaws ℕ id finN gridA gridA_ne gridA_01 gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftI (qI (1 / 2)) qI_mem huniI

theorem nstarA : Nstar (1 / 2) gainM harmM gridA gridA_ne ≤ 3 := by
  unfold Nstar
  rw [minA]
  apply Finset.sup'_le
  intro x hx
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [threshold, gap, gainM, harmM, pw_q, pw_h, pw_1]

theorem irreversible_model :
    Accumulates ZI (1 / 2) ∧ Irreversible ZI ∧ NonShrinking CI ∧ Continues CI ∧ Worse KI ∧
    (∀ x ∈ gridA, CI.Justified x ↔ x = 1 / 4) ∧ KI.capAt 0 = 1 / 2 ∧ ∀ T, 3 ≤ T → KI.capAt T = 1 / 4 := by
  have hA : Accumulates ZI (1 / 2) := accumulates_qI ZI rfl
  have hN : NonShrinking CI := nonShrinking_endless _ _ _ _ _ _ _ _
  have hW : Worse KI := ⟨fun x _ => harmM_nonneg x, strictA⟩
  have only : ∀ l ∈ CI.feasible, ∃ x ∈ KI.grid, l = KI.law x := fun l hl => ⟨l, hl, rfl⟩
  have e : KI.grid.min' KI.grid_nonempty = 1 / 4 := minA
  refine ⟨hA, qI_mono, hN, hN.continues, hW, fun x hx => ?_, ?_, fun T hT => ?_⟩
  · have := KI.justified_iff hA hN.continues hW only hx
    rw [e] at this
    exact this
  · rw [KI.capAt_eq]
    unfold utilCapAt
    rw [highCapAt_eq id _ _ _ _ _ (mass_pos (genW_nonneg _) hN.present 0)]
    have ea : avgExp (genW CI) (qI (1 / 2)) 0 = 1 / 2 := by
      unfold avgExp exposed mass
      rw [Finset.sum_range_one, Finset.sum_range_one, genW_endless]
      norm_num [qI]
    rw [ea]
    exact highA
  · have hc : ⌈Nstar (1 / 2) gainM harmM gridA gridA_ne⌉₊ ≤ T :=
      (Nat.ceil_le.2 (by exact_mod_cast nstarA)).trans hT
    rw [KI.capAt_eq_min hA hN hW hc]
    exact e

theorem justified_half_quarter (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ)
    (hfin : ∀ T, {i | g i ≤ T}.Finite) (aft : Fin 2 × Fin 2 → ℕ → Bool) (qf : ℕ → ℝ)
    (hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1)
    (huni : ∀ n, ∑ s ∈ Finset.univ.filter (fun s => aft s n), prob (1 / 2) s = qf n)
    (hq : ∀ i, qf (g i) = 1 / 2) (hne : ∀ T, ∃ i, g i ≤ T) :
    (contract ι g hfin (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aft).Justified
      (1 / 2 : ℝ) ∧
    (contract ι g hfin (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aft).Justified
      (1 / 4 : ℝ) := by
  let K := catLaws ι g hfin gridA gridA_ne gridA_01 gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aft qf hqf
    huni
  have hq' : ∀ b, (hazard ι g hfin (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aft qf hqf
      huni).q ((world ι g hfin).gen b) = 1 / 2 := fun b => hq b.1
  have hne' : ∀ T, ((world ι g hfin).upto T).Nonempty := fun T => by
    obtain ⟨i, hi⟩ := hne T
    exact ⟨(i, 0), (world ι g hfin).mem_upto.2 hi⟩
  have mem : ∀ l ∈ (gridA : Set ℝ), l = 1 / 4 ∨ l = 1 / 2 ∨ l = 1 := by
    intro l hl
    simpa [gridA] using hl
  have g4 : (1 / 4 : ℝ) ∈ gridA := by simp [gridA]
  have g2 : (1 / 2 : ℝ) ∈ gridA := by simp [gridA]
  have g1 : (1 : ℝ) ∈ gridA := by simp [gridA]
  constructor
  · refine ⟨g2, fun l hl hs => ?_⟩
    rcases mem l hl with rfl | rfl | rfl
    · exact K.not_superior_of_const hq' hne' g2 g4 chooser_id
        (by norm_num [K, capValue, lv, gainM, harmM, pw_q, pw_h]) hs
    · exact superior_irrefl _ hs
    · exact K.not_superior_of_const hq' hne' g2 g1 chooser_id
        (by norm_num [K, capValue, lv, gainM, harmM, pw_1, pw_h]) hs
  · refine ⟨g4, fun l hl hs => ?_⟩
    rcases mem l hl with rfl | rfl | rfl
    · exact superior_irrefl _ hs
    · exact K.not_superior_of_const hq' hne' g4 g2 (chooser_min (1 / 8))
        (by norm_num [K, capValue, lv, gainM, harmM, pw_q, pw_h, min_def]) hs
    · exact K.not_superior_of_const hq' hne' g4 g1 (chooser_min (1 / 8))
        (by norm_num [K, capValue, lv, gainM, harmM, pw_q, pw_1, min_def]) hs

noncomputable abbrev CR := contract ℕ id finN (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aftR

noncomputable abbrev ZR := hazard ℕ id finN (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aftR
  (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniR

noncomputable abbrev KR := catLaws ℕ id finN gridA gridA_ne gridA_01 gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftR (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniR

theorem reversible_model :
    Reversible ZR (1 / 2) ∧ (¬ ∃ p, Accumulates ZR p) ∧ NonShrinking CR ∧ Continues CR ∧ Worse KR ∧
    (∀ T, KR.capAt T = 1 / 2) ∧ CR.Justified (1 / 2 : ℝ) ∧ CR.Justified (1 / 4 : ℝ) := by
  have hN : NonShrinking CR := nonShrinking_endless _ _ _ _ _ _ _ _
  have hJ := justified_half_quarter ℕ id finN aftR (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniR
    (fun _ => rfl) (fun T => ⟨0, Nat.zero_le T⟩)
  refine ⟨fun _ => rfl, ?_, hN, hN.continues, ⟨fun x _ => harmM_nonneg x, strictA⟩, fun T => ?_, hJ.1, hJ.2⟩
  · rintro ⟨p, hA⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show 1 - p < 1 by linarith [hA.p_pos])
    have h1 := hA.bound n
    have h2 := pow_le_pow_of_le_one (show 0 ≤ 1 - p by linarith [hA.p_le]) (show 1 - p ≤ 1 by linarith [hA.p_pos])
      (show n ≤ n + 1 by omega)
    have h3 : ZR.q n = 1 / 2 := rfl
    rw [h3] at h1
    linarith
  · rw [KR.capAt_reversible (fun _ => rfl) hN.present T]
    exact highA

noncomputable def gridC : Finset ℝ := {1 / 4, 1}

theorem gridC_ne : gridC.Nonempty := ⟨1, by simp [gridC]⟩

theorem gridC_01 : ∀ x ∈ gridC, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [gridC, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num

noncomputable abbrev CC := contract ℕ id finN (gridC : Set ℝ) gainM harmC gainM_le harmC_nonneg (1 / 2) half_mem aftI

noncomputable abbrev ZC := hazard ℕ id finN (gridC : Set ℝ) gainM harmC gainM_le harmC_nonneg (1 / 2) half_mem aftI
  (qI (1 / 2)) qI_mem huniI

noncomputable abbrev KC := catLaws ℕ id finN gridC gridC_ne gridC_01 gainM harmC gainM_le harmC_nonneg (1 / 2)
  half_mem aftI (qI (1 / 2)) qI_mem huniI

theorem constantHarm_model :
    Accumulates ZC (1 / 2) ∧ Continues CC ∧ (∀ x ∈ gridC, 0 ≤ harmC x) ∧
    ¬ StrictAntiOn (fun x => gainM x - harmC x) (gridC : Set ℝ) ∧ CC.Justified (1 : ℝ) ∧
    ¬ CC.Justified (1 / 4 : ℝ) := by
  have hA : Accumulates ZC (1 / 2) := accumulates_qI ZC rfl
  have hC : Continues CC := (nonShrinking_endless _ _ _ _ _ _ _ _).continues
  have hH : ∀ x ∈ KC.grid, 0 ≤ KC.harm x := fun x _ => harmC_nonneg x
  have only : ∀ l ∈ CC.feasible, ∃ x ∈ KC.grid, l = KC.law x := fun l hl => ⟨l, hl, rfl⟩
  have g4 : (1 / 4 : ℝ) ∈ gridC := by simp [gridC]
  have g1 : (1 : ℝ) ∈ gridC := by simp [gridC]
  refine ⟨hA, hC, fun x _ => harmC_nonneg x, fun h => ?_, ?_, fun hJ => ?_⟩
  · have := h (Finset.mem_coe.2 g4) (Finset.mem_coe.2 g1) (by norm_num)
    norm_num [gainM, harmC, pw_q, pw_1] at this
  · refine KC.justified_of_best hA hC hH only g1 fun y hy hy1 => ?_
    have : y = 1 / 4 := by
      simp only [gridC, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h
      · exact h
      · exact absurd h hy1
    subst this
    norm_num [KC, gainM, harmC, pw_q, pw_1]
  · have := KC.justified_maximizes hA hC hH g4 hJ 1 g1
    norm_num [KC, gainM, harmC, pw_q, pw_1] at this

theorem finU : ∀ T, {i : Unit | (fun _ => 0) i ≤ T}.Finite := fun _ => Set.toFinite _

noncomputable abbrev C0 := contract Unit (fun _ => 0) finU (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftI

noncomputable abbrev Z0 := hazard Unit (fun _ => 0) finU (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftI (qI (1 / 2)) qI_mem huniI

noncomputable abbrev K0 := catLaws Unit (fun _ => 0) finU gridA gridA_ne gridA_01 gainM harmM gainM_le harmM_nonneg
  (1 / 2) half_mem aftI (qI (1 / 2)) qI_mem huniI

theorem oneGen_model :
    Accumulates Z0 (1 / 2) ∧ Worse K0 ∧ ¬ Continues C0 ∧ C0.Justified (1 / 2 : ℝ) ∧ C0.Justified (1 / 4 : ℝ) := by
  have hJ := justified_half_quarter Unit (fun _ => 0) finU aftI (qI (1 / 2)) qI_mem huniI
    (fun _ => by simp [qI]) (fun T => ⟨(), Nat.zero_le T⟩)
  refine ⟨accumulates_qI Z0 rfl, ⟨fun x _ => harmM_nonneg x, strictA⟩, fun hC => ?_, hJ.1, hJ.2⟩
  obtain ⟨T, hT⟩ := (hC.eventually_ge_atTop 3).exists
  have h1 : ∑ b ∈ (world Unit (fun _ => 0) finU).upto T, C0.chance b =
      (((world Unit (fun _ => 0) finU).upto T).card : ℝ) := by simp
  have h2 : ((world Unit (fun _ => 0) finU).upto T).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have h3 : (((world Unit (fun _ => 0) finU).upto T).card : ℝ) ≤ 2 := by exact_mod_cast h2
  linarith

end Models

@[deprecated (since := "2026-12-11")] alias stateMass := Contract.mass

end Lex.Catastrophe

namespace Lex.Catastrophe

@[deprecated (since := "2026-12-11")] alias Continues := Contract.Continues

end Lex.Catastrophe
