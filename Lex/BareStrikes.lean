import Lex.BareLeaks

open Finset Filter

namespace Lex.BareStrikes

open Contract BareHazard BareLeaks

variable {W : World} {C : Contract W} {E E' : C.State → W.Being → Prop} {l l' : C.Law} {g w z : ℝ}

theorem nobody_left {born : C.State → W.Being → Prop} (h : ∀ s b, E s b → ¬ born s b) (T : ℕ) :
    struck C (fun s b => E s b ∧ born s b) T = 0 := by
  unfold struck
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right (fun hh => h s b hh.1 hh.2), mul_zero]

theorem chance_compl (b : W.Being) :
    chanceOf C (fun s b => ¬ E s b) b = Contract.mass C - chanceOf C E b := by
  unfold BareHazard.chanceOf Contract.mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : E s b
  · rw [ite_eq_right (not_not.2 h), ite_eq_left h]; ring
  · rw [ite_eq_left h, ite_eq_right h]; ring

theorem struck_compl (T : ℕ) : struck C (fun s b => ¬ E s b) T = weight C T - struck C E T := by
  rw [struck_eq, struck_eq, weight_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [chance_compl]; ring

theorem exists_late (hF : C.Continues) (N : ℕ) : ∃ b, N ≤ W.gen b := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hT⟩ := (hF.eventually_gt_atTop (∑ b ∈ W.upto N, C.chance b)).exists
  have : ∑ b ∈ W.upto T, C.chance b ≤ ∑ b ∈ W.upto N, C.chance b :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun b _ => W.mem_upto.2 (hno b).le) fun b _ _ => (C.chance_pos b).le
  linarith

theorem possible_of_late (hF : C.Continues) (hM : 0 < Contract.mass C) {q : ℝ} (hq0 : 0 < q) {N : ℕ}
    (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b) : ∃ s b, E s b := by
  obtain ⟨b, hb⟩ := exists_late hF N
  by_contra hno
  push Not at hno
  have h0 : chanceOf C E b = 0 := by
    unfold BareHazard.chanceOf
    exact Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (hno s b), mul_zero]
  have := hN b hb
  rw [h0] at this
  exact absurd this (not_le.2 (mul_pos hq0 hM))

theorem average_below_of_late (hF : C.Continues) {Q r : ℝ} (hr : Q < r) {N : ℕ}
    (hN : ∀ b, N ≤ W.gen b → chanceOf C E b ≤ Q * Contract.mass C) (hM : 0 < Contract.mass C) :
    ∀ᶠ T in atTop, struck C E T < r * weight C T := by
  have h := average_of_late (E := fun s b => ¬ E s b) hF (q := 1 - Q) (r := 1 - r) (by linarith) (N := N)
    (fun b hb => by rw [chance_compl]; linarith [hN b hb]) hM
  filter_upwards [h] with T hT
  rw [struck_compl] at hT
  linarith

theorem value_le_of_at_most (hg : ∀ s b, C.welfare l s b ≤ g) (hw : ∀ s b, E s b → C.welfare l s b ≤ w) (T : ℕ)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : C.value T φ l ≤ weight C T * φ g - struck C E T * (φ g - φ w) := by
  classical
  unfold Contract.value weight struck
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hp := (C.weight_pos s b).le
  by_cases hE : E s b
  · rw [ite_eq_left hE]
    have := mul_le_mul_of_nonneg_left (hφ.1 (hw s b hE)) hp
    linarith
  · rw [ite_eq_right hE]
    have := mul_le_mul_of_nonneg_left (hφ.1 (hg s b)) hp
    linarith

theorem le_value_of_at_least (hg : ∀ s b, ¬ E s b → g ≤ C.welfare l s b) (hw : ∀ s b, E s b → w ≤ C.welfare l s b) (T : ℕ)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : weight C T * φ g - struck C E T * (φ g - φ w) ≤ C.value T φ l := by
  classical
  unfold Contract.value weight struck
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hp := (C.weight_pos s b).le
  by_cases hE : E s b
  · rw [ite_eq_left hE]
    have := mul_le_mul_of_nonneg_left (hφ.1 (hw s b hE)) hp
    linarith
  · rw [ite_eq_right hE]
    have := mul_le_mul_of_nonneg_left (hφ.1 (hg s b hE)) hp
    linarith

theorem ban_superior (hg : ∀ s b, C.welfare l s b ≤ g) (hw : ∀ s b, E s b → C.welfare l s b ≤ w)
    (hz : ∀ s b, z ≤ C.welfare l' s b)
    (hs : ∀ᶠ T in atTop, (g - z) * weight C T < (g - w) * struck C E T) : C.Superior l' l := by
  have hz' : ∀ (T : ℕ) (φ : ℝ → ℝ), Chooser φ → weight C T * φ z ≤ C.value T φ l' := fun T φ hφ => by
    have := le_value_of_at_least (E := fun _ _ => False) (g := z) (w := z) (l := l') (fun s b _ => hz s b)
      (fun s b _ => hz s b) T hφ
    simpa using this
  refine ⟨hs.mono fun T hT φ hφ => ?_, id, chooser_id, hs.mono fun T hT => ?_⟩
  · refine (value_le_of_at_most hg hw T hφ).trans (le_trans ?_ (hz' T φ hφ))
    obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ z
    have hS0 : 0 ≤ struck C E T := by
      classical
      unfold struck
      refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => mul_nonneg (C.weight_pos s b).le ?_
      split_ifs <;> norm_num
    have hSW := struck_le_weight (C := C) (E := E) T
    have h1 := mul_le_mul_of_nonneg_left (hk g) (sub_nonneg.2 hSW)
    have h2 := mul_le_mul_of_nonneg_left (hk w) hS0
    have h3 := mul_le_mul_of_nonneg_left hT.le hk0
    linarith
  · refine (value_le_of_at_most hg hw T chooser_id).trans_lt (lt_of_lt_of_le ?_ (hz' T id chooser_id))
    simp only [id]
    linarith

theorem ban_from_a_date {q : ℝ} {N : ℕ} (hg : ∀ s b, C.welfare l s b ≤ g) (hw : ∀ s b, E s b → C.welfare l s b ≤ w)
    (hz : ∀ s b, z ≤ C.welfare l' s b) (hwg : w < g) (hF : C.Continues) (hM : 0 < Contract.mass C)
    (hq : (g - z) / (g - w) < q) (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b) : C.Superior l' l := by
  have hgw : 0 < g - w := sub_pos.2 hwg
  refine ban_superior hg hw hz ((average_of_late hF hq hN hM).mono fun T hT => ?_)
  have h1 := mul_lt_mul_of_pos_left hT hgw
  have e : (g - w) * ((g - z) / (g - w) * weight C T) = (g - z) * weight C T := by field_simp
  linarith

theorem hazard_not_justified_from_a_date {q : ℝ} {N : ℕ} (hf : l' ∈ C.feasible) (hg : ∀ s b, C.welfare l s b ≤ g)
    (hw : ∀ s b, E s b → C.welfare l s b ≤ w) (hz : ∀ s b, z ≤ C.welfare l' s b) (hwg : w < g) (hF : C.Continues)
    (hM : 0 < Contract.mass C) (hq : (g - z) / (g - w) < q)
    (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b) : ¬ C.Justified l := fun h =>
  h.2 l' hf (ban_from_a_date hg hw hz hwg hF hM hq hN)

theorem room {a c q Q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hQ : Q < q) (h : a * (1 - q) < c * (1 - Q)) :
    ∃ e, 0 < e ∧ Q + e ≤ q - e ∧ a * (1 - (q - e)) < c * (1 - (Q + e)) := by
  have hD : 0 < c * (1 - Q) - a * (1 - q) := by linarith
  have hs : 0 < 2 * (a + c + 1) := by linarith
  refine ⟨min ((c * (1 - Q) - a * (1 - q)) / (2 * (a + c + 1))) ((q - Q) / 2), lt_min (div_pos hD hs) (by linarith), ?_, ?_⟩
  · have := min_le_right ((c * (1 - Q) - a * (1 - q)) / (2 * (a + c + 1))) ((q - Q) / 2)
    linarith
  · have h1 := min_le_left ((c * (1 - Q) - a * (1 - q)) / (2 * (a + c + 1))) ((q - Q) / 2)
    have h0 : 0 < min ((c * (1 - Q) - a * (1 - q)) / (2 * (a + c + 1))) ((q - Q) / 2) :=
      lt_min (div_pos hD hs) (by linarith)
    set e := min ((c * (1 - Q) - a * (1 - q)) / (2 * (a + c + 1))) ((q - Q) / 2)
    have h2 : e * (2 * (a + c + 1)) ≤ c * (1 - Q) - a * (1 - q) := (le_div_iff₀ hs).1 h1
    nlinarith

theorem guarded_from_a_date {gR gC q Q : ℝ} {N : ℕ} (hR : ∀ s b, C.welfare l s b ≤ gR)
    (hRw : ∀ s b, E s b → C.welfare l s b ≤ w) (hC : ∀ s b, ¬ E' s b → gC ≤ C.welfare l' s b)
    (hCw : ∀ s b, E' s b → w ≤ C.welfare l' s b) (hwR : w ≤ gR) (hwC : w ≤ gC) (hF : C.Continues)
    (hM : 0 < Contract.mass C) (hQ : Q < q) (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b)
    (hN' : ∀ b, N ≤ W.gen b → chanceOf C E' b ≤ Q * Contract.mass C) (hs : (gR - w) * (1 - q) < (gC - w) * (1 - Q)) :
    C.Superior l' l := by
  obtain ⟨e, he, h1, h2⟩ := room (sub_nonneg.2 hwR) (sub_nonneg.2 hwC) hQ hs
  have hW : ∀ T, 0 ≤ weight C T := fun T => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => (C.weight_pos s b).le
  have key : ∀ᶠ T in atTop, struck C E' T ≤ struck C E T ∧
      (gR - w) * (weight C T - struck C E T) < (gC - w) * (weight C T - struck C E' T) := by
    filter_upwards [average_of_late (r := q - e) hF (by linarith) hN hM, average_below_of_late (r := Q + e) hF (by linarith) hN' hM]
      with T hT hT'
    have hle := mul_le_mul_of_nonneg_right h1 (hW T)
    have hWp : 0 < weight C T := by
      rcases (hW T).lt_or_eq with h | h
      · exact h
      · rw [← h] at hT hT'
        have := struck_le_weight (C := C) (E := E) T
        rw [← h] at this
        linarith
    have a1 := mul_le_mul_of_nonneg_left hT.le (sub_nonneg.2 hwR)
    have a2 := mul_le_mul_of_nonneg_left hT'.le (sub_nonneg.2 hwC)
    have a3 := mul_lt_mul_of_pos_right h2 hWp
    exact ⟨by linarith, by linarith⟩
  refine ⟨key.mono fun T hT φ hφ => ?_, id, chooser_id, key.mono fun T hT => ?_⟩
  · refine (value_le_of_at_most hR hRw T hφ).trans (le_trans ?_ (le_value_of_at_least hC hCw T hφ))
    have hm := struck_le_weight (C := C) (E := E) T
    rcases le_total gC gR with hle | hle
    · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ gC
      have b1 := mul_le_mul_of_nonneg_left (hk gR) (sub_nonneg.2 hm)
      have b2 := mul_le_mul_of_nonneg_left (show k * (gC - w) ≤ φ gC - φ w by linarith [hk w]) (sub_nonneg.2 hT.1)
      have b3 := mul_le_mul_of_nonneg_left hT.2.le hk0
      linarith
    · have b1 := mul_le_mul_of_nonneg_left (hφ.1 hle) (sub_nonneg.2 hm)
      have b2 := mul_le_mul_of_nonneg_left hT.1 (sub_nonneg.2 (hφ.1 hwC))
      linarith
  · refine (value_le_of_at_most hR hRw T chooser_id).trans_lt (lt_of_lt_of_le ?_ (le_value_of_at_least hC hCw T chooser_id))
    simp only [id]
    linarith [hT.2]

theorem unverified_from_a_date {lV lP : C.Law} {gR gC q Q : ℝ} {N : ℕ} (hR : ∀ s b, C.welfare l s b ≤ gR)
    (hRw : ∀ s b, E s b → C.welfare l s b ≤ w) (hC : ∀ s b, ¬ E' s b → gC ≤ C.welfare lV s b)
    (hCw : ∀ s b, E' s b → w ≤ C.welfare lV s b) (hz : ∀ s b, z ≤ C.welfare lP s b) (hwR : w < gR) (hwC : w ≤ gC)
    (hF : C.Continues) (hM : 0 < Contract.mass C) (hQ : Q < q)
    (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b)
    (hN' : ∀ b, N ≤ W.gen b → chanceOf C E' b ≤ Q * Contract.mass C) (hs : (gR - w) * (1 - q) < (gC - w) * (1 - Q))
    (hq : (gR - z) / (gR - w) < q) :
    C.Superior lV l ∧ C.Superior lP l ∧ (lV ∈ C.feasible ∨ lP ∈ C.feasible → ¬ C.Justified l) := by
  have h1 : C.Superior lV l := guarded_from_a_date hR hRw hC hCw hwR.le hwC hF hM hQ hN hN' hs
  have h2 : C.Superior lP l := ban_from_a_date hR hRw hz hwR hF hM hq hN
  exact ⟨h1, h2, fun h hj => h.elim (fun h => hj.2 _ h h1) fun h => hj.2 _ h h2⟩

theorem cap_from_a_date {gx wx gy wy q : ℝ} {N : ℕ} (hx : TwoLevels C l E gx wx) (hy : TwoLevels C l' E gy wy) (hw : wx < wy)
    (hyh : wy ≤ gy) (hg : gy ≤ gx) (hF : C.Continues) (hM : 0 < Contract.mass C)
    (hq : (gx - gy) / ((gx - wx) - (gy - wy)) < q) (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b) :
    C.Superior l' l := by
  have hd : 0 < (gx - wx) - (gy - wy) := by linarith
  have hq0 : 0 < q := (div_nonneg (sub_nonneg.2 hg) hd.le).trans_lt hq
  refine (cap_superior_iff hx hy hw hyh hg (possible_of_late hF hM hq0 hN)).2 ((average_of_late hF hq hN hM).mono fun T hT => ?_)
  have h1 := mul_lt_mul_of_pos_left hT hd
  have e : ((gx - wx) - (gy - wy)) * ((gx - gy) / ((gx - wx) - (gy - wy)) * weight C T) = (gx - gy) * weight C T := by field_simp
  linarith

theorem least_cap_from_a_date {grid : Finset ℝ} {law : ℝ → C.Law} {gain harm : ℝ → ℝ} {m q : ℝ} {N : ℕ} (hm : m ∈ grid)
    (hfeas : ∀ l, l ∈ C.feasible ↔ ∃ x ∈ grid, l = law x)
    (hgives : ∀ x ∈ grid, TwoLevels C (law x) E (gain x) (gain x - harm x)) (hharm : 0 ≤ harm m)
    (hworse : ∀ x ∈ grid, x ≠ m → gain x - harm x < gain m - harm m) (hF : C.Continues) (hM : 0 < Contract.mass C) (hq0 : 0 < q)
    (hN : ∀ b, N ≤ W.gen b → q * Contract.mass C ≤ chanceOf C E b)
    (hq : ∀ x ∈ grid, x ≠ m → harm m < harm x ∧ (gain x - gain m) / (harm x - harm m) < q) {x : ℝ} (hx : x ∈ grid) :
    C.Justified (law x) ↔ x = m := by
  refine least_cap_only hm hfeas hgives (possible_of_late hF hM hq0 hN) hharm hworse (fun y hy hne => ?_) hx
  obtain ⟨h1, h2⟩ := hq y hy hne
  have hd : 0 < harm y - harm m := sub_pos.2 h1
  refine (average_of_late hF h2 hN hM).mono fun T hT => ?_
  have h3 := mul_lt_mul_of_pos_left hT hd
  have e : (harm y - harm m) * ((gain y - gain m) / (harm y - harm m) * weight C T) = (gain y - gain m) * weight C T := by
    field_simp
  linarith

theorem total_prefers_iff (h : TwoLevels C l E g w) (hz : ∀ s b, C.welfare l' s b = z) (T : ℕ) :
    (C.value T id l' < C.value T id l ↔ (g - w) * struck C E T < (g - z) * weight C T) ∧
      (C.value T id l' ≤ C.value T id l ↔ (g - w) * struck C E T ≤ (g - z) * weight C T) := by
  rw [value_two h, value_same hz]
  simp only [id]
  constructor <;> constructor <;> intro hh <;> linarith

theorem never_superior (hz : ∀ s b, z ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < z) : ¬ C.Superior l l' := by
  classical
  obtain ⟨s, b, hsb⟩ := hlow
  have hφ : Chooser fun y => min y z :=
    ⟨fun _ _ h => min_le_min_right z h, (concaveOn_id convex_univ).inf (concaveOn_const z convex_univ)⟩
  intro hs
  obtain ⟨T, hT, hg⟩ := ((hs.1.apply _ hφ).and (eventually_ge_atTop (W.gen b))).exists
  have h1 : ∀ s b, min (C.welfare l' s b) z = z := fun s b => min_eq_right (hz s b)
  have h2 : ∀ s b, C.prob s * C.chance b * min (C.welfare l s b) z ≤ C.prob s * C.chance b * min (C.welfare l' s b) z :=
    fun s b => mul_le_mul_of_nonneg_left (by rw [h1]; exact min_le_right _ _) (C.weight_pos s b).le
  refine absurd hT (not_le.2 ?_)
  unfold Contract.value
  refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => h2 x y) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun y _ => h2 s y) ⟨b, W.mem_upto.2 hg, mul_lt_mul_of_pos_left ?_ (C.weight_pos s b)⟩
  show min (C.welfare l s b) z < min (C.welfare l' s b) z
  rw [h1]
  exact min_lt_of_left_lt hsb

namespace Models

open LongRun.Models

def halfE (s : Fin 2 × Fin 2) (_ : ℕ × Fin 2) : Prop := s.2 = 1

noncomputable abbrev halfC (w0 : ℝ) (h : w0 ≤ 1) : Contract (world ℕ id finN) :=
  contract ℕ id finN w0 h fun s _ => decide (s.2 = 1)

theorem half_two (w0 : ℝ) (h : w0 ≤ 1) : TwoLevels (halfC w0 h) true halfE 1 w0 := fun s b => by
  constructor <;> intro hE
  · show wel w0 (fun s _ => decide (s.2 = 1)) true s (id b.1) = w0
    unfold halfE at hE
    simp [wel, hE]
  · show wel w0 (fun s _ => decide (s.2 = 1)) true s (id b.1) = 1
    unfold halfE at hE
    simp [wel, hE]

theorem half_chance (w0 : ℝ) (h : w0 ≤ 1) (b : ℕ × Fin 2) : BareHazard.chanceOf (halfC w0 h) halfE b = 1 / 2 := by
  have hs : (halfC w0 h).states = Finset.univ := rfl
  unfold BareHazard.chanceOf halfE
  rw [hs]
  change ∑ s : Fin 2 × Fin 2, (1 / 4 : ℝ) * _ = _
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

theorem half_mass (w0 : ℝ) (h : w0 ≤ 1) : Contract.mass (halfC w0 h) = 1 := sum_quarter

theorem half_goes_on (w0 : ℝ) (h : w0 ≤ 1) : (halfC w0 h).Continues := continues_endless w0 h _

theorem half_ban : (halfC (-2) (by norm_num)).Superior false true :=
  ban_from_a_date (E := halfE) (g := 1) (w := -2) (z := 1 / 4) (q := 1 / 2) (N := 0)
    (fun s b => by
      by_cases hE : halfE s b
      · rw [(half_two (-2) (by norm_num) s b).1 hE]; norm_num
      · rw [(half_two (-2) (by norm_num) s b).2 hE])
    (fun s b hE => ((half_two (-2) (by norm_num) s b).1 hE).le) (fun _ _ => le_rfl) (by norm_num) (half_goes_on _ _)
    (by rw [half_mass]; norm_num) (by norm_num) fun b _ => by rw [half_chance, half_mass]; norm_num

theorem half_no_ban : ¬ (halfC 0 (by norm_num)).Superior false true := by
  have hpos : ∃ s b, halfE s b := ⟨((0 : Fin 2), (1 : Fin 2)), (0, 0), rfl⟩
  intro h
  have h1 := (sure_superior_iff (half_two 0 (by norm_num)) (z := 1 / 4) (fun _ _ => rfl) (by norm_num) (by norm_num) hpos).1 h
  have h2 : ∀ T, struck (halfC 0 (by norm_num)) halfE T = 1 / 2 * weight (halfC 0 (by norm_num)) T := fun T => by
    rw [struck_eq, weight_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [half_chance, half_mass]; ring
  obtain ⟨T, hT, hW⟩ := (h1.and ((half_goes_on 0 (by norm_num)).eventually_gt_atTop 0)).exists
  rw [h2] at hT
  have h3 : weight (halfC 0 (by norm_num)) T = ∑ b ∈ (world ℕ id finN).upto T, (halfC 0 (by norm_num)).chance b := by
    rw [weight_eq]
    exact Finset.sum_congr rfl fun b _ => by rw [half_mass, mul_one]
  rw [h3] at hT
  linarith

example (T : ℕ) : struck (halfC (-2) (by norm_num)) (fun s b => halfE s b ∧ ¬ halfE s b) T = 0 ∧
    (halfC (-2) (by norm_num)).Superior false true :=
  ⟨nobody_left (C := halfC (-2) (by norm_num)) (E := halfE) (born := fun s b => ¬ halfE s b) (fun _ _ h => not_not.2 h) T, half_ban⟩

example : (halfC (-2) (by norm_num)).Superior false true :=
  guarded_from_a_date (E := halfE) (E' := fun _ _ => False) (gR := 1) (gC := 1 / 4) (w := -2) (q := 1 / 2) (Q := 0) (N := 0)
    (fun s b => by
      by_cases hE : halfE s b
      · rw [(half_two (-2) (by norm_num) s b).1 hE]; norm_num
      · rw [(half_two (-2) (by norm_num) s b).2 hE])
    (fun s b hE => ((half_two (-2) (by norm_num) s b).1 hE).le) (fun _ _ _ => le_rfl) (fun _ _ h => h.elim) (by norm_num)
    (by norm_num) (half_goes_on _ _) (by rw [half_mass]; norm_num) (by norm_num)
    (fun b _ => by rw [half_chance, half_mass]; norm_num) (fun b _ => by unfold BareHazard.chanceOf; simp) (by norm_num)

example (x : ℝ) (hx : x ∈ ({1, 2} : Finset ℝ)) :
    (halfC (-2) (by norm_num)).Justified (if x = 1 then false else true) ↔ x = 1 := by
  refine least_cap_from_a_date (C := halfC (-2) (by norm_num)) (E := halfE) (grid := {1, 2})
    (law := fun x => if x = 1 then false else true) (gain := fun x => if x = 1 then 1 / 4 else 1)
    (harm := fun x => if x = 1 then 0 else 3) (m := 1) (q := 1 / 2) (N := 0) (by simp) (fun l => ?_) (fun x _ s b => ?_)
    (by norm_num) (fun x _ h => by simp only [ite_eq_right h, ite_true]; norm_num) (half_goes_on _ _)
    (by rw [half_mass]; norm_num) (by norm_num) (fun b _ => by rw [half_chance, half_mass]; norm_num)
    (fun x _ h => by simp only [ite_eq_right h, ite_true]; norm_num) hx
  · refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    cases l
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by norm_num⟩
  · by_cases h : x = 1
    · subst h
      simp only [ite_true]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · show (1 / 4 : ℝ) = 1 / 4 - 0
        norm_num
      · rfl
    · simp only [ite_eq_right h]
      have := half_two (-2) (by norm_num) s b
      exact ⟨fun hE => (this.1 hE).trans (by norm_num), this.2⟩

end Models

end Lex.BareStrikes
