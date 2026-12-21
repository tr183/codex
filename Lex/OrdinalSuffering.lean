import Lex.MenuModels
import Lex.CoreOD

namespace Lex.OrdinalSuffering

open Finset Contract MinCascade

section Finite

variable {ι : Type*} (P : Finset ι) (w : ι → ℝ)

noncomputable def cdf (g : ι → ℝ) (c : ℝ) : ℝ := ∑ i ∈ P, if g i ≤ c then w i else 0

noncomputable def shortfall (x : ι → ℝ) (k : ℝ) : ℝ := ∑ i ∈ P, w i * max (k - x i) 0

def Schedule (θ : ℝ) (σ : ℝ → ℝ) : Prop := Antitone σ ∧ ∀ x, θ ≤ x → σ x = 0

variable {P w}

theorem Schedule.nonneg {θ : ℝ} {σ : ℝ → ℝ} (h : Schedule θ σ) (x : ℝ) : 0 ≤ σ x := by
  rw [← h.2 (max x θ) (le_max_right x θ)]
  exact h.1 (le_max_left x θ)

theorem step_rep (S : Finset ℝ) {h : ℝ → ℝ} (hm : Monotone h) {θ H : ℝ} (hH : ∀ x, θ ≤ x → h x = H) :
    ∃ K ⊆ S, (∀ c ∈ K, c < θ) ∧ ∃ δ : ℝ → ℝ, (∀ c, 0 ≤ δ c) ∧
      (∀ x ∈ S, h x = H - ∑ c ∈ K, if x ≤ c then δ c else 0) ∧
      (∀ c ∈ K, ∃ y, c < y ∧ δ c ≤ h y - h c ∧ ∀ x ∈ S, ¬ (c < x ∧ x < y)) := by
  classical
  induction S using Finset.induction_on_min with
  | empty => exact ⟨∅, subset_refl _, by simp, fun _ => 0, fun _ => le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, hKs, hKθ, δ, hδ, hrep, hgap⟩ := ih
    have hKa : ∀ c ∈ K, a < c := fun c hc => ha c (hKs hc)
    by_cases haθ : θ ≤ a
    · refine ⟨K, hKs.trans (subset_insert _ _), hKθ, δ, hδ, fun x hx => ?_, fun c hc => ?_⟩
      · rcases mem_insert.1 hx with hxa | hx
        · rw [hxa, hH a haθ, sum_eq_zero fun c hc => ite_eq_right (not_le.2 ((hKθ c hc).trans_le haθ)), sub_zero]
        · exact hrep x hx
      · obtain ⟨y, hcy, hδy, hno⟩ := hgap c hc
        refine ⟨y, hcy, hδy, fun x hx => ?_⟩
        rcases mem_insert.1 hx with hxa | hx
        · rw [hxa]; rintro ⟨h1, -⟩; exact lt_asymm h1 (hKa c hc)
        · exact hno x hx
    · push Not at haθ
      have hva : h a ≤ H - ∑ c ∈ K, δ c ∧ ∃ y, a < y ∧ h y = H - ∑ c ∈ K, δ c ∧
          ∀ x ∈ s, ¬ (a < x ∧ x < y) := by
        rcases s.eq_empty_or_nonempty with hs | hs
        · have hK : K = ∅ := subset_empty.1 (hs ▸ hKs)
          rw [hK, sum_empty, sub_zero]
          exact ⟨(hm haθ.le).trans_eq (hH θ le_rfl), θ, haθ, hH θ le_rfl, by simp [hs]⟩
        · have hm' := hrep (s.min' hs) (s.min'_mem hs)
          have hsum : ∑ c ∈ K, (if s.min' hs ≤ c then δ c else 0) = ∑ c ∈ K, δ c :=
            sum_congr rfl fun c hc => ite_eq_left (s.min'_le c (hKs hc))
          rw [hsum] at hm'
          refine ⟨hm' ▸ hm (ha _ (s.min'_mem hs)).le, s.min' hs, ha _ (s.min'_mem hs), hm', fun x hx => ?_⟩
          rintro ⟨-, hxm⟩; exact absurd (s.min'_le x hx) (not_le.2 hxm)
      obtain ⟨hav, y, hay, hyv, hno⟩ := hva
      have haK : a ∉ K := fun h' => lt_irrefl a (hKa a h')
      have hne : ∀ c ∈ K, c ≠ a := fun c hc h' => haK (h' ▸ hc)
      refine ⟨insert a K, insert_subset_insert a hKs, fun c hc => ?_,
        Function.update δ a (H - ∑ c ∈ K, δ c - h a), fun c => ?_, fun x hx => ?_, fun c hc => ?_⟩
      · rcases mem_insert.1 hc with hca | hc
        · rw [hca]; exact haθ
        · exact hKθ c hc
      · by_cases hca : c = a
        · rw [hca, Function.update_self]; linarith
        · rw [Function.update_of_ne hca]; exact hδ c
      · rw [sum_insert haK]
        have hK' : ∑ c ∈ K, (if x ≤ c then Function.update δ a (H - ∑ c ∈ K, δ c - h a) c else 0) =
            ∑ c ∈ K, (if x ≤ c then δ c else 0) :=
          sum_congr rfl fun c hc => by rw [Function.update_of_ne (hne c hc)]
        rw [hK']
        rcases mem_insert.1 hx with hxa | hx
        · rw [hxa, ite_eq_left le_rfl, Function.update_self,
            sum_congr rfl fun c hc => ite_eq_left (hKa c hc).le]
          ring
        · rw [ite_eq_right (not_le.2 (ha x hx)), zero_add]; exact hrep x hx
      · rcases mem_insert.1 hc with hca | hc
        · rw [hca, Function.update_self]
          refine ⟨y, hay, by rw [hyv], fun x hx => ?_⟩
          rcases mem_insert.1 hx with hxa | hx
          · rw [hxa]; exact fun h' => lt_irrefl _ h'.1
          · exact hno x hx
        · obtain ⟨y', hcy, hδy, hno'⟩ := hgap c hc
          refine ⟨y', hcy, by rw [Function.update_of_ne (hne c hc)]; exact hδy, fun x hx => ?_⟩
          rcases mem_insert.1 hx with hxa | hx
          · rw [hxa]; rintro ⟨h1, -⟩; exact lt_asymm h1 (hKa c hc)
          · exact hno' x hx

theorem sum_of_rep {g : ι → ℝ} {h : ℝ → ℝ} {H : ℝ} {K : Finset ℝ} {δ : ℝ → ℝ}
    (hrep : ∀ i ∈ P, h (g i) = H - ∑ c ∈ K, if g i ≤ c then δ c else 0) :
    ∑ i ∈ P, w i * h (g i) = H * ∑ i ∈ P, w i - ∑ c ∈ K, δ c * cdf P w g c := by
  have e1 : ∀ i ∈ P, w i * h (g i) = H * w i - ∑ c ∈ K, δ c * (if g i ≤ c then w i else 0) := by
    intro i hi
    rw [hrep i hi, mul_sub, mul_sum, mul_comm (w i) H]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl e1, sum_sub_distrib, ← mul_sum, sum_comm]
  simp only [cdf, mul_sum]

theorem cdf_congr {g : ι → ℝ} {c z : ℝ} (h : ∀ i ∈ P, (g i ≤ z ↔ g i ≤ c)) : cdf P w g z = cdf P w g c :=
  sum_congr rfl fun i hi => by rw [if_congr (h i hi) rfl rfl]

section Dominance

variable {gA gB : ι → ℝ} {h : ℝ → ℝ} {θ H : ℝ}

theorem sum_le_of_cdf (hm : Monotone h) (hH : ∀ x, θ ≤ x → h x = H)
    (hF : ∀ c < θ, cdf P w gA c ≤ cdf P w gB c) :
    ∑ i ∈ P, w i * h (gB i) ≤ ∑ i ∈ P, w i * h (gA i) := by
  classical
  obtain ⟨K, -, hKθ, δ, hδ, hrep, -⟩ := step_rep (P.image gA ∪ P.image gB) hm hH
  rw [sum_of_rep fun i hi => hrep _ (mem_union_left _ (mem_image_of_mem gA hi)),
    sum_of_rep fun i hi => hrep _ (mem_union_right _ (mem_image_of_mem gB hi))]
  have : ∑ c ∈ K, δ c * cdf P w gA c ≤ ∑ c ∈ K, δ c * cdf P w gB c :=
    sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hF c (hKθ c hc)) (hδ c)
  linarith

theorem sum_lt_iff_of_cdf (hm : Monotone h) (hH : ∀ x, θ ≤ x → h x = H)
    (hF : ∀ c < θ, cdf P w gA c ≤ cdf P w gB c) :
    ∑ i ∈ P, w i * h (gB i) < ∑ i ∈ P, w i * h (gA i) ↔
      ∃ x y, x < y ∧ h x < h y ∧ ∀ z, x ≤ z → z < y → cdf P w gA z < cdf P w gB z := by
  classical
  set S := P.image gA ∪ P.image gB
  have hA : ∀ i ∈ P, gA i ∈ S := fun i hi => mem_union_left _ (mem_image_of_mem gA hi)
  have hB : ∀ i ∈ P, gB i ∈ S := fun i hi => mem_union_right _ (mem_image_of_mem gB hi)
  obtain ⟨K, hKS, hKθ, δ, hδ, hrep, hgap⟩ := step_rep S hm hH
  rw [sum_of_rep fun i hi => hrep _ (hA i hi), sum_of_rep fun i hi => hrep _ (hB i hi)]
  have hterm : ∀ c ∈ K, 0 ≤ δ c * (cdf P w gB c - cdf P w gA c) := fun c hc =>
    mul_nonneg (hδ c) (sub_nonneg.2 (hF c (hKθ c hc)))
  have hdiff : (H * ∑ i ∈ P, w i - ∑ c ∈ K, δ c * cdf P w gB c <
      H * ∑ i ∈ P, w i - ∑ c ∈ K, δ c * cdf P w gA c) ↔
      0 < ∑ c ∈ K, δ c * (cdf P w gB c - cdf P w gA c) := by
    simp only [mul_sub, sum_sub_distrib]
    constructor <;> intro h' <;> linarith
  rw [hdiff]
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    refine absurd hpos (not_lt.2 (sum_nonpos fun c hc => ?_))
    obtain ⟨y, hcy, hδy, hnoS⟩ := hgap c hc
    rcases (hδ c).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · obtain ⟨z, hcz, hzy, hz⟩ := hno c y hcy (by linarith)
      have hcongr : ∀ g : ι → ℝ, (∀ i ∈ P, g i ∈ S) → cdf P w g z = cdf P w g c := fun g hg =>
        cdf_congr fun i hi => ⟨fun h1 => by
          by_contra h2
          exact hnoS (g i) (hg i hi) ⟨not_le.1 h2, h1.trans_lt hzy⟩, fun h1 => h1.trans hcz⟩
      rw [hcongr gA hA, hcongr gB hB] at hz
      exact mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
  · rintro ⟨x, y, hxy, hhxy, hgp⟩
    have hgx := hgp x le_rfl hxy

    have hne : (S.filter (· ≤ x)).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      have h0 : ∀ g : ι → ℝ, (∀ i ∈ P, g i ∈ S) → cdf P w g x = 0 := fun g hg =>
        sum_eq_zero fun i hi => ite_eq_right fun hle => by
          have : g i ∈ S.filter (· ≤ x) := mem_filter.2 ⟨hg i hi, hle⟩
          rw [hem] at this; simp at this
      rw [h0 gA hA, h0 gB hB] at hgx
      exact lt_irrefl _ hgx
    set x0 := (S.filter (· ≤ x)).max' hne
    have hx0 : x0 ∈ S ∧ x0 ≤ x := mem_filter.1 ((S.filter (· ≤ x)).max'_mem hne)
    have hx0max : ∀ p ∈ S, p ≤ x → p ≤ x0 := fun p hp hpx =>
      (S.filter (· ≤ x)).le_max' p (mem_filter.2 ⟨hp, hpx⟩)
    have hhx0 : h x0 < h y := (hm hx0.2).trans_lt hhxy

    have hstep : ∃ c ∈ K, x0 ≤ c ∧ c < y ∧ 0 < δ c := by
      have hrx0 := hrep x0 hx0.1
      by_cases hU : (S.filter (y ≤ ·)).Nonempty
      · set y0 := (S.filter (y ≤ ·)).min' hU
        have hy0 : y0 ∈ S ∧ y ≤ y0 := mem_filter.1 ((S.filter (y ≤ ·)).min'_mem hU)
        have hy0min : ∀ p ∈ S, y ≤ p → y0 ≤ p := fun p hp hyp =>
          (S.filter (y ≤ ·)).min'_le p (mem_filter.2 ⟨hp, hyp⟩)
        have hry0 := hrep y0 hy0.1
        have hlt : h x0 < h y0 := hhx0.trans_le (hm hy0.2)
        rw [hrx0, hry0] at hlt
        by_contra hno
        push Not at hno
        refine absurd hlt (not_lt.2 ?_)
        have : ∑ c ∈ K, (if x0 ≤ c then δ c else 0) ≤ ∑ c ∈ K, (if y0 ≤ c then δ c else 0) :=
          sum_le_sum fun c hc => by
            by_cases h2 : x0 ≤ c
            · rw [ite_eq_left h2]
              by_cases h1 : y0 ≤ c
              · rw [ite_eq_left h1]
              · rw [ite_eq_right h1]
                have hcy : c < y := by
                  by_contra h3
                  exact h1 (hy0min c (hKS hc) (not_lt.1 h3))
                exact hno c hc h2 hcy
            · rw [ite_eq_right h2]
              by_cases h1 : y0 ≤ c
              · rw [ite_eq_left h1]; exact hδ c
              · simp [h1]
        linarith
      · have hyH : h y ≤ H := by
          rcases le_or_gt θ y with hθy | hyθ
          · exact (hH y hθy).le
          · exact (hm hyθ.le).trans_eq (hH θ le_rfl)
        have hlt : h x0 < H := hhx0.trans_le hyH
        rw [hrx0] at hlt
        by_contra hno
        push Not at hno
        refine absurd hlt (not_lt.2 ?_)
        have : ∑ c ∈ K, (if x0 ≤ c then δ c else 0) ≤ 0 :=
          sum_nonpos fun c hc => by
            by_cases h2 : x0 ≤ c
            · rw [ite_eq_left h2]
              have hcy : c < y := by
                by_contra h3
                exact hU ⟨c, mem_filter.2 ⟨hKS hc, not_lt.1 h3⟩⟩
              exact hno c hc h2 hcy
            · simp [h2]
        linarith
    obtain ⟨c, hc, hx0c, hcy, hδc⟩ := hstep
    have hgc : cdf P w gA c < cdf P w gB c := by
      by_cases hxc : x ≤ c
      · exact hgp c hxc hcy
      · push Not at hxc
        have hcongr : ∀ g : ι → ℝ, (∀ i ∈ P, g i ∈ S) → cdf P w g x = cdf P w g c := fun g hg =>
          cdf_congr fun i hi => ⟨fun h1 => (hx0max (g i) (hg i hi) h1).trans hx0c, fun h1 => h1.trans hxc.le⟩
        rw [← hcongr gA hA, ← hcongr gB hB]
        exact hgx
    exact sum_pos' hterm ⟨c, hc, mul_pos hδc (by linarith)⟩

end Dominance

theorem goods_dominance_iff {gA gB : ι → ℝ} {θ : ℝ} :
    (∀ c < θ, cdf P w gA c ≤ cdf P w gB c) ↔
      ∀ σ, Schedule θ σ → ∀ u, Chooser u →
        ∑ i ∈ P, w i * u (-σ (gB i)) ≤ ∑ i ∈ P, w i * u (-σ (gA i)) := by
  constructor
  · intro hF σ hσ u hu
    exact sum_le_of_cdf (h := fun x => u (-σ x)) (H := u 0)
      (fun x y hxy => hu.1 (neg_le_neg (hσ.1 hxy))) (fun x hx => by rw [hσ.2 x hx, neg_zero]) hF
  · intro hall c hc
    have hσ : Schedule θ (fun x => if x ≤ c then (1 : ℝ) else 0) := by
      refine ⟨fun x y hxy => ?_, fun x hx => ite_eq_right (not_le.2 (hc.trans_le hx))⟩
      show (if y ≤ c then (1 : ℝ) else 0) ≤ if x ≤ c then 1 else 0
      by_cases hy : y ≤ c
      · rw [ite_eq_left hy, ite_eq_left (hxy.trans hy)]
      · rw [ite_eq_right hy]; split_ifs <;> norm_num
    have e : ∀ g : ι → ℝ, ∑ i ∈ P, w i * id (-(if g i ≤ c then (1 : ℝ) else 0)) = - cdf P w g c := by
      intro g
      rw [cdf, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have := hall _ hσ id chooser_id
    rw [e gA, e gB] at this
    linarith

theorem goods_strict_iff {gA gB : ι → ℝ} {θ : ℝ} (hF : ∀ c < θ, cdf P w gA c ≤ cdf P w gB c) {σ : ℝ → ℝ}
    (hσ : Schedule θ σ) {u : ℝ → ℝ} (hu : StrictMono u) :
    ∑ i ∈ P, w i * u (-σ (gB i)) < ∑ i ∈ P, w i * u (-σ (gA i)) ↔
      ∃ x y, x < y ∧ σ y < σ x ∧ ∀ z, x ≤ z → z < y → cdf P w gA z < cdf P w gB z := by
  have := sum_lt_iff_of_cdf (P := P) (w := w) (gA := gA) (gB := gB) (h := fun x => u (-σ x)) (H := u 0)
    (fun x y hxy => hu.monotone (neg_le_neg (hσ.1 hxy))) (fun x hx => by rw [hσ.2 x hx, neg_zero]) hF
  refine this.trans ?_
  simp only [hu.lt_iff_lt, neg_lt_neg_iff]

theorem kink_rep (S : Finset ℝ) {u : ℝ → ℝ} (hu : Chooser u) :
    ∃ K ⊆ S, ∃ a₀ : ℝ, ∃ c : ℝ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k ∈ K, ∃ x ∈ S, x < k) ∧
      ∀ x ∈ S, u x = a₀ - ∑ k ∈ K, c k * max (k - x) 0 := by
  classical
  induction S using Finset.induction_on_min with
  | empty => exact ⟨∅, subset_refl _, 0, fun _ => 0, fun _ => le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, hKs, a₀, c, hc0, hKw, hrep⟩ := ih
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨∅, empty_subset _, u a, fun _ => 0, fun _ => le_rfl, by simp, fun x hx => ?_⟩
      rw [hs, insert_empty, mem_singleton] at hx
      rw [hx, sum_empty, sub_zero]
    · set m := s.min' hs
      have hmS : m ∈ s := s.min'_mem hs
      have ham : a < m := ha m hmS
      have hKm : ∀ k ∈ K, m < k := fun k hk => by
        obtain ⟨x, hx, hxk⟩ := hKw k hk
        exact (s.min'_le x hx).trans_lt hxk
      have hmK : m ∉ K := fun h' => lt_irrefl m (hKm m h')
      set R := a₀ - ∑ k ∈ K, c k * max (k - a) 0 with hR

      have hua : u a ≤ R := by
        rcases K.eq_empty_or_nonempty with hK | hK
        · have hum := hrep m hmS
          rw [hK, sum_empty, sub_zero] at hum
          rw [hR, hK, sum_empty, sub_zero, ← hum]
          exact hu.1 ham.le
        · set k1 := K.min' hK
          have hk1K : k1 ∈ K := K.min'_mem hK
          have hk1 : m < k1 := hKm k1 hk1K
          have haff : ∀ x, x ≤ k1 → ∑ k ∈ K, c k * max (k - x) 0 =
              ∑ k ∈ K, c k * k - (∑ k ∈ K, c k) * x := by
            intro x hx
            rw [sum_mul, ← sum_sub_distrib]
            refine sum_congr rfl fun k hk => ?_
            rw [max_eq_left (sub_nonneg.2 (hx.trans (K.min'_le k hk)))]
            ring
          have hum := hrep m hmS
          have huk := hrep k1 (hKs hk1K)
          rw [haff m hk1.le] at hum
          rw [haff k1 le_rfl] at huk
          rw [hR, haff a (ham.trans hk1).le]
          set σ1 := ∑ k ∈ K, c k
          set τ := ∑ k ∈ K, c k * k
          have hak : 0 < k1 - a := by linarith
          have hak0 : k1 - a ≠ 0 := hak.ne'
          have hcv := hu.2.2 (Set.mem_univ a) (Set.mem_univ k1)
            (div_nonneg (sub_nonneg.2 hk1.le) hak.le) (div_nonneg (sub_nonneg.2 ham.le) hak.le)
            (by rw [← add_div, div_eq_one_iff_eq hak0]; ring)
          have hpt : ((k1 - m) / (k1 - a)) • a + ((m - a) / (k1 - a)) • k1 = m := by
            simp only [smul_eq_mul]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hak0]
            ring
          rw [hpt] at hcv
          simp only [smul_eq_mul] at hcv
          have e : (k1 - a) * ((k1 - m) / (k1 - a) * u a + (m - a) / (k1 - a) * u k1) =
              (k1 - m) * u a + (m - a) * u k1 := by
            field_simp
          have hcv' : (k1 - m) * u a + (m - a) * u k1 ≤ (k1 - a) * u m := by
            rw [← e]; exact mul_le_mul_of_nonneg_left hcv hak.le
          have hkm : 0 < k1 - m := by linarith
          have e2 : (k1 - m) * (a₀ - (τ - σ1 * a)) = (k1 - a) * u m - (m - a) * u k1 := by
            rw [hum, huk]; ring
          have : (k1 - m) * u a ≤ (k1 - m) * (a₀ - (τ - σ1 * a)) := by rw [e2]; linarith
          exact le_of_mul_le_mul_left this hkm
      have hma : 0 < m - a := by linarith
      refine ⟨insert m K, insert_subset_iff.2 ⟨mem_insert_of_mem hmS, hKs.trans (subset_insert a s)⟩,
        a₀, Function.update c m ((R - u a) / (m - a)), fun k => ?_, fun k hk => ?_, fun x hx => ?_⟩
      · by_cases hk : k = m
        · rw [hk, Function.update_self]; exact div_nonneg (by linarith) hma.le
        · rw [Function.update_of_ne hk]; exact hc0 k
      · rcases mem_insert.1 hk with hkm | hk
        · exact ⟨a, mem_insert_self a s, hkm ▸ ham⟩
        · obtain ⟨x, hx, hxk⟩ := hKw k hk
          exact ⟨x, mem_insert_of_mem hx, hxk⟩
      · rw [sum_insert hmK, Function.update_self]
        have hK' : ∑ k ∈ K, Function.update c m ((R - u a) / (m - a)) k * max (k - x) 0 =
            ∑ k ∈ K, c k * max (k - x) 0 :=
          sum_congr rfl fun k hk => by rw [Function.update_of_ne (fun h' => hmK (by rw [← h']; exact hk))]
        rw [hK']
        rcases mem_insert.1 hx with hxa | hx
        · rw [hxa, max_eq_left hma.le, div_mul_cancel₀ _ hma.ne']
          rw [hR]; ring
        · rw [max_eq_right (sub_nonpos.2 (s.min'_le x hx)), mul_zero, zero_add]
          exact hrep x hx

theorem sum_of_kinks {x : ι → ℝ} {u : ℝ → ℝ} {a₀ : ℝ} {K : Finset ℝ} {c : ℝ → ℝ}
    (hrep : ∀ i ∈ P, u (x i) = a₀ - ∑ k ∈ K, c k * max (k - x i) 0) :
    ∑ i ∈ P, w i * u (x i) = a₀ * ∑ i ∈ P, w i - ∑ k ∈ K, c k * shortfall P w x k := by
  have e1 : ∀ i ∈ P, w i * u (x i) = a₀ * w i - ∑ k ∈ K, c k * (w i * max (k - x i) 0) := by
    intro i hi
    rw [hrep i hi, mul_sub, mul_sum, mul_comm (w i) a₀]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [sum_congr rfl e1, sum_sub_distrib, ← mul_sum, sum_comm]
  simp only [shortfall, mul_sum]

theorem chooser_level (k : ℝ) : Chooser fun x => min x k := chooser_min k

theorem sum_min_eq (x : ι → ℝ) (k : ℝ) :
    ∑ i ∈ P, w i * min (x i) k = k * ∑ i ∈ P, w i - shortfall P w x k := by
  rw [shortfall, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (x i) k with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h)]; ring

theorem shortfall_iff {xA xB : ι → ℝ} :
    (∀ k, shortfall P w xA k ≤ shortfall P w xB k) ↔
      ∀ u, Chooser u → ∑ i ∈ P, w i * u (xB i) ≤ ∑ i ∈ P, w i * u (xA i) := by
  classical
  constructor
  · intro hS u hu
    obtain ⟨K, -, a₀, c, hc0, -, hrep⟩ := kink_rep (P.image xA ∪ P.image xB) hu
    rw [sum_of_kinks fun i hi => hrep _ (mem_union_left _ (mem_image_of_mem xA hi)),
      sum_of_kinks fun i hi => hrep _ (mem_union_right _ (mem_image_of_mem xB hi))]
    have : ∑ k ∈ K, c k * shortfall P w xA k ≤ ∑ k ∈ K, c k * shortfall P w xB k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hS k) (hc0 k)
    linarith
  · intro hall k
    have := hall _ (chooser_level k)
    rw [sum_min_eq, sum_min_eq] at this
    linarith

theorem shortfall_strict_iff {xA xB : ι → ℝ} (hS : ∀ k, shortfall P w xA k ≤ shortfall P w xB k) :
    (∃ u, Chooser u ∧ ∑ i ∈ P, w i * u (xB i) < ∑ i ∈ P, w i * u (xA i)) ↔
      ∃ k, shortfall P w xA k < shortfall P w xB k := by
  classical
  constructor
  · rintro ⟨u, hu, hlt⟩
    by_contra hno
    push Not at hno
    obtain ⟨K, -, a₀, c, -, -, hrep⟩ := kink_rep (P.image xA ∪ P.image xB) hu
    rw [sum_of_kinks fun i hi => hrep _ (mem_union_left _ (mem_image_of_mem xA hi)),
      sum_of_kinks fun i hi => hrep _ (mem_union_right _ (mem_image_of_mem xB hi))] at hlt
    have : ∑ k ∈ K, c k * shortfall P w xA k = ∑ k ∈ K, c k * shortfall P w xB k :=
      sum_congr rfl fun k _ => by rw [le_antisymm (hS k) (hno k)]
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨_, chooser_level k, ?_⟩
    rw [sum_min_eq, sum_min_eq]
    linarith

end Finite

section Contract

variable {W : World} {C : Contract W}

noncomputable def pos (C : Contract W) (T : ℕ) : Finset (C.State × W.Being) := C.states ×ˢ W.upto T

noncomputable def wt (C : Contract W) (p : C.State × W.Being) : ℝ := C.prob p.1 * C.chance p.2

def atPos (w : C.State → W.Being → ℝ) (p : C.State × W.Being) : ℝ := w p.1 p.2

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueP C T φ w = ∑ p ∈ pos C T, wt C p * φ (atPos w p) := by
  simp only [Contract.valueP, pos, wt, atPos, Finset.sum_product]

noncomputable def shortfallT (C : Contract W) (T : ℕ) (w : C.State → W.Being → ℝ) (k : ℝ) : ℝ :=
  shortfall (pos C T) (wt C) (atPos w) k

theorem prefersP_iff_shortfall {w w' : C.State → W.Being → ℝ} :
    PrefersP C w w' ↔ ∀ᶠ T in Filter.atTop, ∀ k, shortfallT C T w k ≤ shortfallT C T w' k := by
  constructor
  · intro h
    refine h.mono fun T hT => ?_
    refine shortfall_iff.2 fun u hu => ?_
    have := hT u hu
    rwa [valueP_eq, valueP_eq] at this
  · intro h
    refine h.mono fun T hT φ hφ => ?_
    rw [valueP_eq, valueP_eq]
    exact shortfall_iff.1 hT φ hφ

theorem superiorP_of_shortfall {w w' : C.State → W.Being → ℝ}
    (hle : ∀ᶠ T in Filter.atTop, ∀ k, shortfallT C T w k ≤ shortfallT C T w' k)
    (hlt : ∃ k, ∀ᶠ T in Filter.atTop, shortfallT C T w k < shortfallT C T w' k) : SuperiorP C w w' := by
  refine ⟨prefersP_iff_shortfall.2 hle, ?_⟩
  obtain ⟨k, hk⟩ := hlt
  refine ⟨_, chooser_level k, hk.mono fun T hT => ?_⟩
  rw [valueP_eq, valueP_eq]
  unfold shortfallT at hT
  rw [sum_min_eq, sum_min_eq]
  linarith

theorem superiorP_shortfall {w w' : C.State → W.Being → ℝ} (h : SuperiorP C w w') :
    (∀ᶠ T in Filter.atTop, ∀ k, shortfallT C T w k ≤ shortfallT C T w' k) ∧
      ∀ᶠ T in Filter.atTop, ∃ k, shortfallT C T w k < shortfallT C T w' k := by
  have hle := prefersP_iff_shortfall.1 h.1
  refine ⟨hle, ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := h.2
  refine (hle.and hlt).mono fun T ⟨h1, h2⟩ => ?_
  rw [valueP_eq, valueP_eq] at h2
  exact (shortfall_strict_iff h1).1 ⟨φ, hφ, h2⟩

theorem prefersP_of_goods_cdf {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}
    (hD : Step1Goods.Deprivation C g d σ θ) {a b : C.Law} (hda : ∀ s x, d a s x = 0) (hdb : ∀ s x, d b s x = 0)
    (hF : ∀ᶠ T in Filter.atTop, ∀ c < θ, cdf (pos C T) (wt C) (atPos (g a)) c ≤ cdf (pos C T) (wt C) (atPos (g b)) c) :
    PrefersP C (negS C a) (negS C b) := by
  refine hF.mono fun T hT φ hφ => ?_
  have e : ∀ l, (∀ s x, d l s x = 0) → ∀ p, atPos (negS C l) p = -σ (atPos (g l) p) := fun l hl p => by
    simp only [atPos, negS, hD.split, hl, zero_add]
  have ea := e a hda
  have eb := e b hdb
  simp only [valueP_eq, ea, eb]
  exact sum_le_of_cdf (h := fun x => φ (-σ x)) (H := φ 0)
    (fun x y hxy => hφ.1 (neg_le_neg (hD.anti hxy))) (fun x hx => by rw [hD.zero x hx, neg_zero]) hT

theorem superiorP_of_goods_cdf {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}
    (hD : Step1Goods.Deprivation C g d σ θ) {a b : C.Law} (hda : ∀ s x, d a s x = 0) (hdb : ∀ s x, d b s x = 0)
    (hF : ∀ᶠ T in Filter.atTop, ∀ c < θ, cdf (pos C T) (wt C) (atPos (g a)) c ≤ cdf (pos C T) (wt C) (atPos (g b)) c)
    {x y : ℝ} (hxy : x < y) (hσ : σ y < σ x)
    (hgap : ∀ᶠ T in Filter.atTop, ∀ z, x ≤ z → z < y →
      cdf (pos C T) (wt C) (atPos (g a)) z < cdf (pos C T) (wt C) (atPos (g b)) z) :
    SuperiorP C (negS C a) (negS C b) := by
  refine ⟨prefersP_of_goods_cdf hD hda hdb hF, id, chooser_id, (hF.and hgap).mono fun T ⟨h1, h2⟩ => ?_⟩
  have e : ∀ l, (∀ s x, d l s x = 0) → ∀ p, atPos (negS C l) p = -σ (atPos (g l) p) := fun l hl p => by
    simp only [atPos, negS, hD.split, hl, zero_add]
  have ea := e a hda
  have eb := e b hdb
  simp only [valueP_eq, ea, eb]
  exact (goods_strict_iff h1 ⟨hD.anti, hD.zero⟩ strictMono_id).2 ⟨x, y, hxy, hσ, h2⟩

variable {compt : C.State → W.Being → Prop} {t : ℝ} {a b : C.Law}

theorem not_superiorP_self (w : C.State → W.Being → ℝ) : ¬ SuperiorP C w w := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem suff_pass_pref (h : PrefersP C (negS C a) (negS C b)) : SufferingTest C id {a, b} a := by
  intro l' hl' hsup
  exfalso
  rcases hl' with rfl | hl'
  · exact not_superiorP_self _ hsup
  · rw [Set.mem_singleton_iff.1 hl'] at hsup
    obtain ⟨φ, hφ, hlt⟩ := hsup.2
    obtain ⟨T, h1, h2⟩ := ((h.apply φ hφ).and hlt).exists
    have h2' : valueP C T φ (negS C a) < valueP C T φ (negS C b) := h2
    linarith

theorem suff_pass_not (h : ¬ SuperiorP C (negS C b) (negS C a)) : SufferingTest C id {a, b} a := by
  intro l' hl' hsup
  exfalso
  rcases hl' with rfl | hl'
  · exact not_superiorP_self _ hsup
  · rw [Set.mem_singleton_iff.1 hl'] at hsup
    exact h hsup

theorem suff_fail_sup (hS : SuperiorP C (negS C a) (negS C b)) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ¬ SufferingTest C id {a, b} b :=
  fun h => hx (h a (Or.inl rfl) hS)

theorem suff_both_of_neither (hab : ¬ SuperiorP C (negS C a) (negS C b))
    (hba : ¬ SuperiorP C (negS C b) (negS C a)) :
    SufferingTest C id {a, b} a ∧ SufferingTest C id {a, b} b :=
  ⟨suff_pass_not hba, by rw [Set.pair_comm]; exact suff_pass_not hab⟩

theorem plain_neither (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hab : ¬ SuperiorP C (negS C a) (negS C b)) (hba : ¬ SuperiorP C (negS C b) (negS C a)) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) := by
  obtain ⟨sa, sb⟩ := suff_both_of_neither hab hba
  have fa := PairModels.freedom_free compt (fun l _ _ => l) hfa
  have fb := PairModels.freedom_free compt (fun l _ _ => l) hfb
  refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
    Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1

theorem plain_sup (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C a) (negS C b)) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass_pref hS.1
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail_sup hS hx
  have fa := PairModels.freedom_free compt (fun l _ _ => l) hfa
  refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
    fun h1 h2 => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) sa sb h1 h2⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact fa
  · exact hR.2 hPb
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

theorem curb_neither_free {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hab : ¬ SuperiorP C (negS C a) (negS C b)) (hba : ¬ SuperiorP C (negS C b) (negS C a))
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  obtain ⟨sa, sb⟩ := suff_both_of_neither hab hba
  have fa : ¬ FreedomTest C compt a := PairModels.freedom_fail hx hl hf hu
  have fb := PairModels.freedom_free compt (fun l _ _ => l) hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb fa⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact absurd hPa fa
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  rw [hS] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩

theorem curb_neither_util (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b)
    (hab : ¬ SuperiorP C (negS C a) (negS C b)) (hba : ¬ SuperiorP C (negS C b) (negS C a)) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {b}) := by
  obtain ⟨sa, sb⟩ := suff_both_of_neither hab hba
  have fa : FreedomTest C compt a := PairModels.freedom_pass hl hf hP hh hu
  have fb := PairModels.freedom_free compt (fun l _ _ => l) hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
    Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun h1 h2 => ?_⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1
  · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
      intro P hP hPa
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sb
      · exact fb
      · exact hR.1 hPa
      · exact absurd hPa h2
    rw [hS] at key ⊢
    exact PairModels.od_left ⟨key, Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

theorem curb_protect_conflict_sup {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hS : SuperiorP C (negS C a) (negS C b))
    (hnx : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    OrderOfDecision C id {a, b} compt t = {a, b} :=
  PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl)) ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)))
    (suff_pass_pref hS.1) (suff_fail_sup hS hnx) (PairModels.freedom_free compt (fun l _ _ => l) hfb)
    (PairModels.freedom_fail hx hl hf hu)

theorem curb_protect_util_sup (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C a) (negS C b)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass_pref hS.1
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail_sup hS (PairModels.not_excused_of_util hu)
  have fa : FreedomTest C compt a := PairModels.freedom_pass hl hf hP hh hu
  refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
    fun h1 h2 => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) sa sb h1 h2⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact fa
  · exact hR.2 hPb
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

theorem curb_harm_sup (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C b) (negS C a)) (hnx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have hS' : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  have sb : SufferingTest C id {a, b} b := by rw [hS']; exact suff_pass_pref hS.1
  have sa : ¬ SufferingTest C id {a, b} a := by rw [hS']; exact suff_fail_sup hS hnx
  have fb := PairModels.freedom_free compt (fun l _ _ => l) hfb
  refine ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inl rfl)) h1 h2 sb sa⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact absurd hPa sa
    · exact fb
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  have sb' : SufferingTest C id ({b, a} : Set C.Law) b := hS' ▸ sb
  have sa' : ¬ SufferingTest C id ({b, a} : Set C.Law) a := hS' ▸ sa
  rw [hS'] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sb', sa'⟩

theorem curb_protect_excused {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hS : SuperiorP C (negS C a) (negS C b)) (hex : PrefersP C (C.welfare b) (C.welfare a))
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass_pref hS.1
  have sb : SufferingTest C id {a, b} b := by
    intro l' hl' hsup
    rcases hl' with rfl | hl'
    · exact hex
    · rw [Set.mem_singleton_iff.1 hl'] at hsup; exact absurd hsup (not_superiorP_self _)
  have fa : ¬ FreedomTest C compt a := PairModels.freedom_fail hx hl hf hu
  have fb := PairModels.freedom_free compt (fun l _ _ => l) hfb
  have hS' : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb fa⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact absurd hPa fa
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  rw [hS'] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩

theorem excusedV_apg_of_prefersFL {cap : W.Being → Prop} {l l' : C.Law}
    (h : APCommonFactor.PrefersFL C cap (APCommonFactor.kG C) l l') : ExcusedV C (C.apgProfile cap) l l' :=
  CoreOD.excusedV_apg_iff_excusedF.2 h

theorem suff_pass_of_tie_apg {cap : W.Being → Prop} {S : Set C.Law} {l : C.Law}
    (h : ∀ l' ∈ S, APCommonFactor.PrefersFL C cap (APCommonFactor.kG C) l l') :
    SufferingTest C (C.apgProfile cap) S l :=
  fun l' hl' _ => excusedV_apg_of_prefersFL (h l' hl')

theorem suff_both_of_tie_apg {cap : W.Being → Prop}
    (hab : APCommonFactor.PrefersFL C cap (APCommonFactor.kG C) a b)
    (hba : APCommonFactor.PrefersFL C cap (APCommonFactor.kG C) b a) :
    SufferingTest C (C.apgProfile cap) {a, b} a ∧ SufferingTest C (C.apgProfile cap) {a, b} b := by
  refine ⟨suff_pass_of_tie_apg fun l' hl' => ?_, suff_pass_of_tie_apg fun l' hl' => ?_⟩
  · rcases hl' with rfl | hl'
    · exact APCommonFactor.prefersF_refl _
    · rw [Set.mem_singleton_iff.1 hl']; exact hab
  · rcases hl' with rfl | hl'
    · exact hba
    · rw [Set.mem_singleton_iff.1 hl']; exact APCommonFactor.prefersF_refl _

theorem two_completions (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (htb : Floor C t b) :
    (negS C a = negS C b →
      (Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {b})) ∧
    ((∀ s x, C.suffering a s x ≤ C.suffering b s x) → (∃ s x, C.suffering a s x < C.suffering b s x) →
      (Floor C t a → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b})) := by
  refine ⟨fun hs => ?_, fun hle hlt => ?_⟩
  · obtain ⟨h1, -, h3⟩ := PairModels.curb_eq_util (compt := compt) (t := t) hl hf hP hh hu hfb hR hs
    exact ⟨fun ha => h1 (iff_of_true ha htb), fun ha => h3 htb ha⟩
  · obtain ⟨h1, h2⟩ := PairModels.curb_protect_util (compt := compt) (t := t) hl hf hP hh hu hR hle hlt
    exact ⟨fun ha => h1 (Or.inl ha), fun ha => h2 htb ha⟩

theorem i13_example :
    ((1 : ℝ) * 10 + 3 * 9) / 4 < (1 * 8 + 3 * 10) / 4 ∧ (8 : ℝ) ≤ 10 ∧ (8 : ℝ) < 9 ∧
      (9 : ℝ) - (0 + max 0 (-9)) = 9 ∧ (10 : ℝ) - (1 + max 0 (-10)) = 9 ∧
      (0 : ℝ) + max 0 (-9) = 0 + max 0 (-10) ∧ (0 : ℝ) + max 0 (-10) < 1 + max 0 (-10) := by
  norm_num

section Line

variable {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}

theorem dep_le_of_sigma (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hσ : ∀ s x, σ (g a s x) ≤ σ (g b s x)) : ∀ s x, C.suffering a s x ≤ C.suffering b s x := by
  intro s x
  rw [hD.split, hD.split, hd s x]
  linarith [hσ s x]

theorem dep_negS_eq_of_sigma (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hσ : ∀ s x, σ (g a s x) = σ (g b s x)) : negS C a = negS C b := by
  funext s x
  simp only [negS, hD.split, hd s x, hσ s x]

theorem dep_cases (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x) :
    negS C a = negS C b ∨
      ((∀ s x, C.suffering a s x ≤ C.suffering b s x) ∧ ∃ s x, C.suffering a s x < C.suffering b s x) ∨
      ((∀ s x, C.suffering b s x ≤ C.suffering a s x) ∧ ∃ s x, C.suffering b s x < C.suffering a s x) ∨
      ((∃ s x, σ (g a s x) < σ (g b s x)) ∧ ∃ s x, σ (g b s x) < σ (g a s x)) := by
  by_cases h1 : ∃ s x, σ (g a s x) < σ (g b s x)
  · by_cases h2 : ∃ s x, σ (g b s x) < σ (g a s x)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · push Not at h2
      refine Or.inr (Or.inl ⟨dep_le_of_sigma hD hd h2, ?_⟩)
      obtain ⟨s, x, h⟩ := h1
      exact ⟨s, x, by rw [hD.split, hD.split, hd s x]; linarith⟩
  · push Not at h1
    by_cases h2 : ∃ s x, σ (g b s x) < σ (g a s x)
    · refine Or.inr (Or.inr (Or.inl ⟨dep_le_of_sigma hD (fun s x => (hd s x).symm) h1, ?_⟩))
      obtain ⟨s, x, h⟩ := h2
      exact ⟨s, x, by rw [hD.split, hD.split, hd s x]; linarith⟩
    · push Not at h2
      exact Or.inl (dep_negS_eq_of_sigma hD hd fun s x => le_antisymm (h2 s x) (h1 s x))

end Line

noncomputable def σflat (x : ℝ) : ℝ := min 1 (max 0 (3 - x))

noncomputable def σlin (x : ℝ) : ℝ := max 0 (3 - x)

theorem schedule_flat : Schedule 3 σflat :=
  ⟨fun x y hxy => min_le_min_left 1 (max_le_max_left 0 (by linarith)),
    fun x hx => by unfold σflat; rw [max_eq_left (by linarith), min_eq_right zero_le_one]⟩

theorem schedule_lin : Schedule 3 σlin :=
  ⟨fun x y hxy => max_le_max_left 0 (by linarith), fun x hx => by unfold σlin; rw [max_eq_left (by linarith)]⟩

theorem line_alone_example :
    σflat 2 = 1 ∧ σflat 4 = 0 ∧ σflat 1 = 1 ∧ σflat 8 = 0 ∧
      σlin 2 = 1 ∧ σlin 4 = 0 ∧ σlin 1 = 2 ∧ σlin 8 = 0 := by
  unfold σflat σlin
  norm_num

section Averaged

variable {ι : Type*} {P : Finset ι} {w : ι → ℝ}

theorem schedule_steps (S : Finset ℝ) {θ : ℝ} {σ : ℝ → ℝ} (hσ : Schedule θ σ) :
    ∃ K ⊆ S, (∀ c ∈ K, c < θ) ∧ ∃ z : ℝ → ℝ, (∀ c, 0 ≤ z c) ∧
      ∀ x ∈ S, σ x = ∑ c ∈ K, if x ≤ c then z c else 0 := by
  obtain ⟨K, hKS, hKθ, δ, hδ, hrep, -⟩ :=
    step_rep S (h := fun x => -σ x) (H := 0) (fun x y hxy => neg_le_neg (hσ.1 hxy))
      (fun x hx => by rw [hσ.2 x hx, neg_zero])
  exact ⟨K, hKS, hKθ, δ, hδ, fun x hx => by linarith [hrep x hx]⟩

variable {κ : Type*} (Q : Finset κ) (DA DB : ι → κ → ℝ)

def loss (D : ι → κ → ℝ) (z : κ → ℝ) (i : ι) : ℝ := ∑ k ∈ Q, D i k * z k

theorem sum_loss_eq (R : Finset ι) (m : ι → ℝ) (D : ι → κ → ℝ) (z : κ → ℝ) (v : ℝ) :
    ∑ i ∈ R, m i * (loss Q D z i - v) = ∑ k ∈ Q, z k * ∑ i ∈ R, m i * D i k - v * ∑ i ∈ R, m i := by
  simp only [loss, mul_sub, sum_sub_distrib, mul_sum]
  rw [Finset.sum_comm (s := R) (t := Q)]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

theorem certificate_shortfall
    (hcert : ∀ I ⊆ P, ∃ n : ι → ℝ, (∀ i ∈ P, 0 ≤ n i ∧ n i ≤ w i) ∧ ∑ i ∈ P, n i = ∑ i ∈ I, w i ∧
      ∀ k ∈ Q, ∑ i ∈ I, w i * DA i k ≤ ∑ i ∈ P, n i * DB i k)
    {z : κ → ℝ} (hz : ∀ k ∈ Q, 0 ≤ z k) (v : ℝ) :
    ∑ i ∈ P, w i * max (loss Q DA z i - v) 0 ≤ ∑ i ∈ P, w i * max (loss Q DB z i - v) 0 := by
  classical
  obtain ⟨n, hn, hmass, hD⟩ := hcert (P.filter fun i => v < loss Q DA z i) (filter_subset _ _)
  have e1 : ∑ i ∈ P, w i * max (loss Q DA z i - v) 0 =
      ∑ i ∈ P.filter (fun i => v < loss Q DA z i), w i * (loss Q DA z i - v) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), mul_zero]
  have h1 : ∑ k ∈ Q, z k * ∑ i ∈ P.filter (fun i => v < loss Q DA z i), w i * DA i k ≤
      ∑ k ∈ Q, z k * ∑ i ∈ P, n i * DB i k :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hD k hk) (hz k hk)
  have h2 : ∑ i ∈ P, n i * (loss Q DB z i - v) ≤ ∑ i ∈ P, w i * max (loss Q DB z i - v) 0 :=
    sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (le_max_left _ _) (hn i hi).1).trans
      (mul_le_mul_of_nonneg_right (hn i hi).2 (le_max_right _ _))
  rw [e1, sum_loss_eq]
  rw [sum_loss_eq] at h2
  rw [← hmass]
  linarith

theorem certificate_chooser
    (hcert : ∀ I ⊆ P, ∃ n : ι → ℝ, (∀ i ∈ P, 0 ≤ n i ∧ n i ≤ w i) ∧ ∑ i ∈ P, n i = ∑ i ∈ I, w i ∧
      ∀ k ∈ Q, ∑ i ∈ I, w i * DA i k ≤ ∑ i ∈ P, n i * DB i k)
    {z : κ → ℝ} (hz : ∀ k ∈ Q, 0 ≤ z k) {u : ℝ → ℝ} (hu : Chooser u) :
    ∑ i ∈ P, w i * u (-loss Q DB z i) ≤ ∑ i ∈ P, w i * u (-loss Q DA z i) := by
  refine (shortfall_iff (xA := fun i => -loss Q DA z i) (xB := fun i => -loss Q DB z i)).1 (fun k => ?_) u hu
  have := certificate_shortfall Q DA DB hcert hz (-k)
  have e : ∀ D : ι → κ → ℝ, ∀ i, max (k - -loss Q D z i) 0 = max (loss Q D z i - -k) 0 := fun D i => by
    congr 1; ring
  simp only [shortfall, e]
  exact this

end Averaged

end Contract

end Lex.OrdinalSuffering
