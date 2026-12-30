import Lex.WhoPaysCheck
import Lex.MatchedTransfers
import Lex.TwoLevels
import Lex.OrgansII
import Lex.Policing
import Lex.Litigation
import Lex.ConstFamiliesII
import Lex.Incentive
import Lex.SmallTable

namespace Lex.SmallComparisons

open Finset Contract FiniteLots

variable {W : World} {C : Contract W}

section OneGroup

variable {a b : C.Law} {G : Finset W.Being} {x y : ℝ}

theorem one_group_iff (s₀ : C.State) (hG : G.Nonempty) (out : ∀ s i, i ∉ G → C.welfare a s i = C.welfare b s i) (ha : ∀ s, ∀ i ∈ G, C.welfare a s i = x)
    (hb : ∀ s, ∀ i ∈ G, C.welfare b s i = y) : (C.Prefers a b ↔ y ≤ x) ∧ (C.Superior a b ↔ y < x) := by
  classical
  have hL := OneHarm.onLots_of_group (C := C) out
  obtain ⟨i₀, hi₀⟩ := hG
  have w0 : ∀ q ∈ C.states ×ˢ G, 0 < C.prob q.1 * C.chance q.2 := fun q _ => mul_pos (C.prob_pos _) (C.chance_pos _)
  have tot : 0 < ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 := sum_pos w0 ⟨(s₀, i₀), mem_product.2 ⟨C.mem_states _, hi₀⟩⟩
  have ea : ∀ φ : ℝ → ℝ, ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (C.welfare a q.1 q.2) = (∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2) * φ x := fun φ => by
    rw [sum_mul]; exact sum_congr rfl fun q hq => by rw [ha q.1 q.2 (mem_product.1 hq).2]
  have eb : ∀ φ : ℝ → ℝ, ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * φ (C.welfare b q.1 q.2) = (∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2) * φ y := fun φ => by
    rw [sum_mul]; exact sum_congr rfl fun q hq => by rw [hb q.1 q.2 (mem_product.1 hq).2]
  have hW : C.Prefers a b ↔ y ≤ x := by
    refine (prefersP_iff hL).trans ?_
    constructor
    · intro h
      have := h id chooser_id
      rw [ea, eb] at this
      exact le_of_mul_le_mul_left this tot
    · intro h φ hφ
      rw [ea, eb]
      exact mul_le_mul_of_nonneg_left (hφ.1 h) tot.le
  refine ⟨hW, (superior_iff hL).trans ?_⟩
  constructor
  · rintro ⟨-, φ, hφ, h⟩
    rw [ea, eb] at h
    exact lt_of_not_ge fun hc => absurd (hφ.1 hc) (not_le.2 (lt_of_mul_lt_mul_left h tot.le))
  · intro h
    refine ⟨(prefersP_iff hL).1 (hW.2 h.le), id, chooser_id, ?_⟩
    rw [ea, eb]
    exact mul_lt_mul_of_pos_left h tot

theorem insured_iff {z P i L c : ℝ} (s₀ : C.State) (hG : G.Nonempty) (out : ∀ s j, j ∉ G → C.welfare a s j = C.welfare b s j) (ha : ∀ s, ∀ j ∈ G, C.welfare a s j = z - P * (1 + i) * L)
    (hb : ∀ s, ∀ j ∈ G, C.welfare b s j = z - c) : C.Prefers a b ↔ P * (1 + i) * L ≤ c := by
  rw [(one_group_iff s₀ hG out ha hb).1]
  constructor <;> intro h <;> linarith

end OneGroup

theorem settlement_iff {z f g S r c p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ φ, Chooser φ → p * φ (z + (1 - g) * r - c) + (1 - p) * φ (z - c) ≤ φ (z + (1 - f) * S)) ↔ (1 - g) * (p * r) - c ≤ (1 - f) * S := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    refine le_trans ?_ (hφ.1 (show p * (z + (1 - g) * r - c) + (1 - p) * (z - c) ≤ z + (1 - f) * S by linarith))
    have := hφ.2.2 (Set.mem_univ (z + (1 - g) * r - c)) (Set.mem_univ (z - c)) hp (sub_nonneg.2 hp1) (by ring)
    simpa only [smul_eq_mul] using this

theorem same_fee_enough {f g S R c : ℝ} (hf : f ≤ g) (hf1 : f ≤ 1) (hf0 : 0 ≤ f) (hc : 0 ≤ c) (hR : 0 ≤ R) (test : R - c ≤ S) : (1 - g) * R - c ≤ (1 - f) * S := by
  have h1 := mul_le_mul_of_nonneg_left test (sub_nonneg.2 hf1)
  have h2 := mul_le_mul_of_nonneg_right hf hR
  have h3 := mul_nonneg hf0 hc
  linarith [show (1 - f) * (R - c) = R - c - f * R + f * c by ring, show (1 - g) * R = R - g * R by ring]

theorem larger_fee_fails : (100 : ℝ) - 10 ≤ 90 ∧ (1 - 1 / 3) * (90 : ℝ) < (1 - 0) * 100 - 10 := by norm_num

theorem joint_errors_iff {z L M e f b b' : ℝ} (hL : 0 < L) (hM : 0 < M) :
    (∀ φ, Chooser φ → b' * φ (z - L - M) + (e - b') * φ (z - L) + (f - b') * φ (z - M) + (1 - e - f + b') * φ z ≤
        b * φ (z - L - M) + (e - b) * φ (z - L) + (f - b) * φ (z - M) + (1 - e - f + b) * φ z) ↔ b ≤ b' := by
  constructor
  · intro h
    have h1 := h _ (chooser_min (z - L))
    simp only [min_self] at h1
    rw [min_eq_right (by linarith : z - L ≤ z), min_eq_left (by linarith : z - L - M ≤ z - L)] at h1
    have h2 : 0 < min (z - M) (z - L) - (z - L - M) := by
      rcases min_cases (z - M) (z - L) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) h2]
  · intro h φ hφ
    have h1 := DueProcess.chord_le hφ (a := z - L) (c := M) (v := z) (h := M) hM hM (by linarith) (by linarith)
    have h2 : φ z - φ (z - M) ≤ φ (z - L) - φ (z - L - M) := le_of_mul_le_mul_left h1 hM
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)]

theorem joint_errors_mean (z L M e f b : ℝ) :
    b * (z - L - M) + (e - b) * (z - L) + (f - b) * (z - M) + (1 - e - f + b) * z = z - e * L - f * M := by ring

example (z : ℝ) : ∀ φ, Chooser φ → 1 / 2 * φ (z - 1 - 1) + (1 / 2 - 1 / 2) * φ (z - 1) + (1 / 2 - 1 / 2) * φ (z - 1) + (1 - 1 / 2 - 1 / 2 + 1 / 2) * φ z ≤
    0 * φ (z - 1 - 1) + (1 / 2 - 0) * φ (z - 1) + (1 / 2 - 0) * φ (z - 1) + (1 - 1 / 2 - 1 / 2 + 0) * φ z :=
  (joint_errors_iff one_pos one_pos).2 (by norm_num)

section Alike

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop} {t : ℝ} {a b : C.Law}

theorem alike_both_kept (hab : PrefersP C (A (C.welfare a)) (A (C.welfare b))) (hba : PrefersP C (A (C.welfare b)) (A (C.welfare a)))
    (fa : FreedomTest C compt a) (fb : FreedomTest C compt b) (ra : AlikeReading.RightsTestR C A a) (rb : AlikeReading.RightsTestR C A b)
    (floor : Floor C t a ↔ Floor C t b) : OrderOfDecision C A {a, b} compt t = {a, b} := by
  have ha : a ∈ ({a, b} : Set C.Law) := Or.inl rfl
  have hb : b ∈ ({a, b} : Set C.Law) := Or.inr rfl
  have refl : ∀ l : C.Law, PrefersP C (A (C.welfare l)) (A (C.welfare l)) := fun _ => Filter.Eventually.of_forall fun _ _ _ => le_rfl
  have sa : SufferingTest C A {a, b} a := by rintro m (rfl | hm) _; exacts [refl _, by rw [Set.mem_singleton_iff.1 hm]; exact hab]
  have sb : SufferingTest C A {a, b} b := by rintro m (rfl | hm) _; exacts [hba, by rw [Set.mem_singleton_iff.1 hm]; exact refl _]
  by_cases h : Floor C t a
  · have pa : WhoPaysCheck.PassesAll C A {a, b} compt t a := ⟨sa, fa, ra, h⟩
    have pb : WhoPaysCheck.PassesAll C A {a, b} compt t b := ⟨sb, fb, rb, floor.1 h⟩
    rw [WhoPaysCheck.some_passes_all ⟨a, ha, pa⟩]
    ext l
    constructor
    · exact fun hl => hl.1
    · rintro (rfl | hl)
      · exact ⟨ha, pa⟩
      · rw [Set.mem_singleton_iff.1 hl]; exact ⟨hb, pb⟩
  · have none : ¬ ∃ m ∈ ({a, b} : Set C.Law), WhoPaysCheck.PassesAll C A {a, b} compt t m := by
      rintro ⟨m, rfl | hm, hp⟩
      · exact h hp.2.2.2
      · rw [Set.mem_singleton_iff.1 hm] at hp; exact h (floor.2 hp.2.2.2)
    have kept : ∀ {l : C.Law}, l ∈ ({a, b} : Set C.Law) → SufferingTest C A {a, b} l → FreedomTest C compt l → AlikeReading.RightsTestR C A l → ¬ Floor C t l →
        l ∈ OrderOfDecision C A {a, b} compt t := fun hl s f r n =>
      (WhoPaysCheck.one_test_failed_iff (T := Floor C t) hl ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) n fun P hP hne => by
        rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        exacts [s, f, r, absurd rfl hne]).2 none
    refine Set.Subset.antisymm (fun l hl => hl.1) ?_
    rintro l (rfl | hl)
    · exact kept ha sa fa ra h
    · rw [Set.mem_singleton_iff.1 hl]; exact kept hb sb fb rb fun hf => h (floor.2 hf)

end Alike

section Finds

open ConstFamiliesII

variable {ι : Type*} {O : Finset ι} {w g y H L d : ι → ℝ} {x : ℝ}

noncomputable def total (O : Finset ι) (w g y H L d : ι → ℝ) (x : ℝ) : ℝ := ∑ i ∈ O, w i * fruitsSoc (1 - x * d i) (g i) (L i) 1 (H i) (y i)

theorem stopped_iff {g L d x : ℝ} : ¬ (L * 1 < g * (1 - x * d)) ↔ g * (1 - x * d) ≤ L := by rw [mul_one, not_lt]

theorem best_share (hw : ∀ i ∈ O, 0 ≤ w i) (hg : ∀ i ∈ O, 0 ≤ g i) (hy : ∀ i ∈ O, 0 ≤ y i) (hd : ∀ i ∈ O, 0 ≤ d i) (hx : 0 ≤ x) :
    ∃ x₀, 0 ≤ x₀ ∧ x₀ ≤ x ∧ (x₀ = 0 ∨ ∃ i ∈ O, g i * (1 - x₀ * d i) = L i) ∧ total O w g y H L d x ≤ total O w g y H L d x₀ := by
  classical
  have mono : ∀ i ∈ O, ∀ {u v : ℝ}, u ≤ v → g i * (1 - v * d i) ≤ g i * (1 - u * d i) := fun i hi u v huv =>
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right huv (hd i hi)]) (hg i hi)

  have better : ∀ {x₀ : ℝ}, x₀ ≤ x → (∀ i ∈ O, g i * (1 - x * d i) ≤ L i → g i * (1 - x₀ * d i) ≤ L i) → total O w g y H L d x ≤ total O w g y H L d x₀ := fun {x₀} hle hs => by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    unfold fruitsSoc
    by_cases h : L i * 1 < g i * (1 - x * d i)
    · have h' : L i * 1 < g i * (1 - x₀ * d i) := h.trans_le (mono i hi hle)
      rw [ite_eq_left h, ite_eq_left h']
      have := mul_le_mul_of_nonneg_left (show 1 - x * d i ≤ 1 - x₀ * d i by linarith [mul_le_mul_of_nonneg_right hle (hd i hi)]) (hy i hi)
      linarith
    · have h' : ¬ L i * 1 < g i * (1 - x₀ * d i) := stopped_iff.2 (hs i hi (stopped_iff.1 h))
      rw [ite_eq_right h, ite_eq_right h']

  let F := O.filter fun i => L i < g i ∧ g i * (1 - x * d i) ≤ L i
  let stop : ι → ℝ := fun i => (g i - L i) / (g i * d i)
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨0, le_rfl, hx, Or.inl rfl, better hx fun i hi h => ?_⟩
    by_contra hc
    push Not at hc
    have : i ∈ F := mem_filter.2 ⟨hi, by linarith [show g i * (1 - 0 * d i) = g i by ring], h⟩
    rw [hF] at this
    exact absurd this (notMem_empty i)
  · obtain ⟨i₀, hi₀, hmax⟩ := F.exists_max_image stop hF
    have pos : ∀ i ∈ F, 0 < g i * d i := fun i hi => by
      obtain ⟨hO, h1, h2⟩ := mem_filter.1 hi
      rcases (mul_nonneg (hg i hO) (hd i hO)).eq_or_lt with h | h
      · have : g i * (1 - x * d i) = g i - x * (g i * d i) := by ring
        rw [this, ← h, mul_zero, sub_zero] at h2; exact absurd h1 (not_lt.2 h2)
      · exact h
    have at_stop : ∀ i ∈ F, g i * (1 - stop i * d i) = L i := fun i hi => by
      have h := pos i hi
      have e : stop i * (g i * d i) = g i - L i := div_mul_cancel₀ _ h.ne'
      linarith [show g i * (1 - stop i * d i) = g i - stop i * (g i * d i) by ring]
    have le_x : ∀ i ∈ F, stop i ≤ x := fun i hi => by
      obtain ⟨-, -, h2⟩ := mem_filter.1 hi
      show (g i - L i) / (g i * d i) ≤ x
      rw [div_le_iff₀ (pos i hi)]
      linarith [show g i * (1 - x * d i) = g i - x * (g i * d i) by ring]
    have nonneg : 0 ≤ stop i₀ := div_nonneg (by linarith [(mem_filter.1 hi₀).2.1]) (pos i₀ hi₀).le
    refine ⟨stop i₀, nonneg, le_x i₀ hi₀, Or.inr ⟨i₀, (mem_filter.1 hi₀).1, at_stop i₀ hi₀⟩, better (le_x i₀ hi₀) fun i hi h => ?_⟩
    by_cases h1 : L i < g i
    · have hF' : i ∈ F := mem_filter.2 ⟨hi, h1, h⟩
      exact (mono i hi (hmax i hF')).trans (at_stop i hF').le
    · push Not at h1
      refine le_trans (mono i hi nonneg) ?_
      rw [zero_mul, sub_zero, mul_one]; exact h1

theorem share_beats_both :
    total (univ : Finset (Fin 2)) (fun _ => 1) ![1, 10] ![1, 4] ![3, 1] (fun _ => 1 / 2) ![1, 1 / 2] 0 = 1 ∧
      total (univ : Finset (Fin 2)) (fun _ => 1) ![1, 10] ![1, 4] ![3, 1] (fun _ => 1 / 2) ![1, 1 / 2] 1 = 1 ∧
        total (univ : Finset (Fin 2)) (fun _ => 1) ![1, 10] ![1, 4] ![3, 1] (fun _ => 1 / 2) ![1, 1 / 2] (1 / 2) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [total, fruitsSoc, Fin.sum_univ_two]

end Finds

theorem small_lot_sup {w v a g r c t : ℝ} (hw : 0 < w) (hv : 0 < v) (hg : 0 < g) (hc : 0 < c) (ht : 0 < t) (worth : v * c ≤ w * g) (small : t * (g + c) < r - a) :
    Sup (univ : Finset (Fin 2)) ![w, v] ![a + t * g, r - t * c] ![a, r] := by
  refine MatchedTransfers.flow_sup (m := ![![0, 0], ![t * c, 0]]) (n := ![![0, 0], ![t * g, 0]]) (fun i _ => ?_) (fun i _ j _ => ?_) (fun i _ => ?_) (fun i _ j _ => ?_) (fun i _ j _ => ?_)
    ⟨1, mem_univ _, 0, mem_univ _, ?_, ?_⟩
  · fin_cases i
    · exact hw.le
    · exact hv.le
  · fin_cases i <;> fin_cases j <;> simp [(mul_pos ht hg).le]
  · fin_cases i <;> simp [Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> simp
    linarith [mul_le_mul_of_nonneg_left worth ht.le, show v * (t * c) = t * (v * c) by ring, show w * (t * g) = t * (w * g) by ring]
  · fin_cases i <;> fin_cases j <;> simp
    exact fun _ => by linarith [show t * (g + c) = t * g + t * c by ring]
  · simpa using mul_pos hv (mul_pos ht hc)
  · show a + t * g < r - t * c
    linarith [show t * (g + c) = t * g + t * c by ring]

theorem some_lot_beats_none {w v a g r c : ℝ} (hw : 0 < w) (hv : 0 < v) (hg : 0 < g) (hc : 0 < c) (above : a < r) (worth : v * c ≤ w * g) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → Sup (univ : Finset (Fin 2)) ![w, v] ![a + t * g, r - t * c] ![a, r] :=
  ⟨(r - a) / (g + c), div_pos (by linarith) (by linarith), fun t ht h => small_lot_sup hw hv hg hc ht worth ((lt_div_iff₀ (by linarith)).1 h)⟩

theorem lower_deductible {z p L d d' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 ≤ d) (hdd : d ≤ d') :
    (∀ φ, Chooser φ → p * φ (z - (p * (L - d') + d')) + (1 - p) * φ (z - p * (L - d')) ≤ p * φ (z - (p * (L - d) + d)) + (1 - p) * φ (z - p * (L - d))) ∧
      p * (z - (p * (L - d) + d)) + (1 - p) * (z - p * (L - d)) = p * (z - (p * (L - d') + d')) + (1 - p) * (z - p * (L - d')) ∧
        z - (p * (L - d') + d') ≤ z - (p * (L - d) + d) := by
  have h0 : 0 ≤ (1 - p) * (d' - d) := mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hdd)
  have h1 : 0 ≤ p * (d' - d) := mul_nonneg hp.le (sub_nonneg.2 hdd)
  have low : p * (L - d) + d ≤ p * (L - d') + d' := by linarith [show (1 - p) * (d' - d) = d' - d - p * (d' - d) by ring, show p * (L - d) - p * (L - d') = p * (d' - d) by ring]
  refine ⟨(TwoLevels.two_losses_iff hp hp1 hp.le hp1 (by linarith) (by linarith)).2 ⟨low, ?_⟩, by ring, by linarith⟩
  rw [max_eq_left (by linarith [show p * (L - d) + d - p * (L - d') = p * (d' - d) + d by ring]), max_eq_left (by linarith [show p * (L - d) - p * (L - d') = p * (d' - d) by ring])]
  exact le_of_eq (by ring)

theorem minority_right_enforced {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b)
    {p δ f : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (hf : 0 ≤ f)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p - OrgansII.caught p (δ * f) k) * case b ∧ Courts.mass C R.wrong' b = (p - OrgansII.caught p (δ * f) (k + 1)) * case b)
    (hlt : R.burden < f * (p * p ^ k * (1 - p) * δ * R.stake case)) : C.Superior l' l :=
  OrgansII.minority_right_superior R hp hc k hp0 hp1 (mul_nonneg hδ hf) h (by linarith [show p * p ^ k * (1 - p) * (δ * f) * R.stake case = f * (p * p ^ k * (1 - p) * δ * R.stake case) by ring])

theorem unenforced_finds_nothing (p δ : ℝ) (k : ℕ) : OrgansII.caught p (δ * 0) (k + 1) = OrgansII.caught p (δ * 0) k := by
  simp [OrgansII.caught]

theorem abuse_deterred_with_error_iff {m r r₀ f : ℝ} : Policing.abusePay m r f < Policing.abusePay 0 r₀ f ↔ m < (r - r₀) * f := by
  unfold Policing.abusePay
  rw [sub_mul]
  constructor <;> intro h <;> linarith

theorem review_pays_iff {e r e' G H c : ℝ} (h : 0 < r * G + e' * H) : 0 < e * r * G - (1 - e) * e' * H - c ↔ (e' * H + c) / (r * G + e' * H) < e := by
  rw [div_lt_iff₀ h]
  constructor <;> intro h1 <;> nlinarith

theorem loser_pays_fee_iff (q x D cp cd cs : ℝ) :
    0 < Litigation.englishValue q x cp cd - (q * x + (q * cp - (1 - q) * cd) + cd + cs - D) ↔ 0 < Litigation.socialValue D cp cd cs := by
  unfold Litigation.englishValue Litigation.socialValue
  constructor <;> intro h <;> nlinarith

theorem ban_costs_at_most {G R kM kY m : ℝ} (hM : 0 < kM) (hY : 0 < kY) (cost : R ^ 2 / (2 * kM) ≤ m) :
    G ^ 2 / (2 * kY) - (m + (G - R) ^ 2 / (2 * kY)) ≤ G ^ 2 * kM / (2 * kY * (kM + kY)) := by
  have h1 := ConstFamiliesII.mix_lower (G := G) (R := R) hM hY
  have h2 := ConstFamiliesII.ban_excess (G := G) hM hY
  linarith

theorem erring_check_needs {c : Incentive.Rule} {M q β β₀ k δ : ℚ} (hc : c.Within M q) (hβ : β₀ ≤ β) (h : δ ≤ c.copy β₀ - k - c.copy β) : k + δ ≤ (β - β₀) * M := by
  refine Incentive.process_needs hc (sub_nonneg.2 hβ) (h.trans (le_of_eq ?_))
  unfold Incentive.Rule.truth Incentive.Rule.copy
  ring

noncomputable def tabI (l : Bool) (_ : Fin 3) (i : Fin 5) : ℝ := if i = 0 then (if l then 10 - 1 / 10 * (1 + 1 / 4) * 8 else 10 - 2) else 4

example : (SmallTable.mk tabI).Prefers true false :=
  (insured_iff (C := SmallTable.mk tabI) (G := {(0 : Fin 5)}) (z := 10) (P := 1 / 10) (i := 1 / 4) (L := 8) (c := 2) (0 : Fin 3) (Finset.singleton_nonempty _)
    (fun s j hj => by have : (j : Fin 5) ≠ 0 := fun e => hj (by rw [e]; exact Finset.mem_singleton_self _); show tabI true s j = tabI false s j; simp [tabI, this])
    (fun s j hj => by rw [Finset.mem_singleton.1 hj]; show tabI true s 0 = _; simp [tabI])
    (fun s j hj => by rw [Finset.mem_singleton.1 hj]; show tabI false s 0 = _; simp [tabI])).2 (by norm_num)

example : Sup (univ : Finset (Fin 2)) ![1, 1] ![1 + 1 / 4 * 4, 6 - 1 / 4 * 3] ![1, 6] := small_lot_sup one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (∀ φ, Chooser φ → 1 / 10 * φ (20 - (1 / 10 * (10 - 5) + 5)) + (1 - 1 / 10) * φ (20 - 1 / 10 * (10 - 5)) ≤ 1 / 10 * φ (20 - (1 / 10 * (10 - 2) + 2)) + (1 - 1 / 10) * φ (20 - 1 / 10 * (10 - 2))) :=
  (lower_deductible (z := 20) (p := 1 / 10) (L := 10) (d := 2) (d' := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example (d : ℝ) : Sup (univ : Finset (Fin 2)) (fun _ => 1) (fun _ => -d) ![-(d - 1), -(d + 1)] := by
  rw [OneHarm.level_sup_iff fun _ _ => one_pos]
  refine ⟨le_of_eq ?_, 0, mem_univ _, fun h => ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · have : -(d - 1) = -d := h
    linarith

end Lex.SmallComparisons
