import Lex.TaxBases
import Lex.SocialInsurance
import Lex.SharesGain

open Finset Filter

namespace Lex.BasicIncome

open Contract
open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

section Tools

theorem sum3_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x : Fin 3 → ℝ} {m : ℝ} (h : ∑ b, x b ≤ 3 * m) :
    ∑ b, φ (x b) ≤ 3 * φ m := by
  have h1 := jensen_pool (J := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty hφ.2 x
  have hc : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
  rw [hc] at h1
  have h2 : φ ((∑ j, x j) / 3) ≤ φ m := hφ.1 (by rw [div_le_iff₀ (by norm_num)]; linarith)
  linarith

theorem sum3_min_lt {x : Fin 3 → ℝ} {m : ℝ} {b0 : Fin 3} (hb : x b0 < m) : ∑ b, min (x b) m < 3 * m := by
  have h0 : min (x b0) m < m := by rw [min_eq_left hb.le]; exact hb
  calc ∑ b, min (x b) m < ∑ _b : Fin 3, m :=
        Finset.sum_lt_sum (fun b _ => min_le_right _ _) ⟨b0, Finset.mem_univ _, h0⟩
    _ = 3 * m := by simp

theorem sum3_min_eq {x : Fin 3 → ℝ} {m : ℝ} (h : ∀ b, m ≤ x b) : ∑ b, min (x b) m = 3 * m := by
  simp only [fun b => min_eq_right (h b)]
  simp

theorem toward_bottom {φ : ℝ → ℝ} (hφ : Chooser φ) {f q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) :
    φ (f + q + u) + φ (f + u) + φ (f - 2 * u) ≤ φ (f + q) + 2 * φ f := by
  have hsep : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ![f + q, f, f] i < ![f + q + u, f + u, f - 2 * u] i →
        ![f + q + u, f + u, f - 2 * u] j < ![f + q, f, f] j → ![f + q, f, f] j ≤ ![f + q, f, f] i := by
    intro i _ j _ hi hj
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> linarith
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (fun _ => (1 : ℝ)) i * ![f + q + u, f + u, f - 2 * u] i ≤
      ∑ i ∈ (Finset.univ : Finset (Fin 3)), (fun _ => (1 : ℝ)) i * ![f + q, f, f] i := by
    simp [Fin.sum_univ_three]; linarith
  have h := Chooser.sum_chooser_le_of_noCross (fun _ _ => zero_le_one) hsep hsum hφ
  simp [Fin.sum_univ_three] at h
  linarith

noncomputable abbrev K3 (L : Type) (F : Set L) (v : L → B3 → ℝ) : Contract world :=
  econS L F (fun l _ b => v l b)

variable {L : Type} {F : Set L} {v : L → B3 → ℝ}

theorem K3_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) : (K3 L F v).value T φ l = 3 * ∑ b, φ (v l b) := by
  rw [econS_value hT]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem K3_not_superior_of_all {l l' : L} (h : ∀ φ, Chooser φ → ∑ b, φ (v l' b) ≤ ∑ b, φ (v l b)) :
    ¬ (K3 L F v).Superior l' l := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlt
  have := hN (max N 1) (le_max_left _ _)
  rw [K3_value (le_max_right _ _), K3_value (le_max_right _ _)] at this
  linarith [h φ hφ]

theorem K3_not_superior_of_lt {l l' : L} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hlt : ∑ b, φ (v l' b) < ∑ b, φ (v l b)) : ¬ (K3 L F v).Superior l' l :=
  not_superior_of_lt hφ (Filter.eventually_atTop.2 ⟨1, fun T hT => by
    rw [K3_value hT, K3_value hT]; linarith⟩)

theorem K3_superior {l l' : L} (h : ∀ φ, Chooser φ → ∑ b, φ (v l' b) ≤ ∑ b, φ (v l b))
    {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0) (hlt : ∑ b, φ0 (v l' b) < ∑ b, φ0 (v l b)) : (K3 L F v).Superior l l' := by
  refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, φ0, hφ0,
    Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
  · rw [K3_value hT, K3_value hT]; linarith [h φ hφ]
  · rw [K3_value hT, K3_value hT]; linarith

theorem K3_mono {l l' : L} (h : ∀ b, v l' b ≤ v l b) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ b, φ (v l' b) ≤ ∑ b, φ (v l b) :=
  Finset.sum_le_sum fun b _ => hφ.1 (h b)

theorem K3_badMinority : BadMinority (K3 L F v) := econS_badMinority

end Tools

section Equivalence

def ubiNet (g t e : ℝ) : ℝ := e + g - t * e

noncomputable def benefit (g t e : ℝ) : ℝ := max (g - t * e) 0

noncomputable def nitNet (g t e : ℝ) : ℝ := e + benefit g t e - max (t * e - g) 0

theorem ubi_eq_nit (g t e : ℝ) : ubiNet g t e = nitNet g t e := by
  unfold ubiNet nitNet benefit
  have := max_sub_max g (t * e)
  linarith

theorem ubi_budget_eq (g t : ℝ) : ubiNet g t = nitNet g t := funext (ubi_eq_nit g t)

theorem ubi_marginal (g t e Δ : ℝ) : nitNet g t (e + Δ) - nitNet g t e = (1 - t) * Δ := by
  rw [← ubi_eq_nit, ← ubi_eq_nit]
  unfold ubiNet
  ring

theorem g_sub_benefit (g t e : ℝ) : g - benefit g t e = min g (t * e) := by
  unfold benefit
  rcases le_total g (t * e) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]
    ring
  · rw [max_eq_left (by linarith), min_eq_right h]
    ring

theorem net_cost_eq {ι : Type*} (s : Finset ι) (e : ι → ℝ) (g t : ℝ) :
    ∑ i ∈ s, (benefit g t (e i) - max (t * e i - g) 0) = ∑ i ∈ s, (g - t * e i) ∧
      ∑ _i ∈ s, g - ∑ i ∈ s, benefit g t (e i) = ∑ i ∈ s, min g (t * e i) := by
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, ?_⟩
  · unfold benefit
    linarith [max_sub_max g (t * e i)]
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => g_sub_benefit g t (e i)

end Equivalence

section Admin

variable {ι : Type*} [Fintype ι] (g t ω κ σ : ℝ) (e : ι → ℝ) (claim : ι → Prop) [DecidablePred claim]

noncomputable def churn : ℝ := ∑ i, min g (t * e i)

noncomputable def unclaimed : ℝ := ∑ i ∈ univ.filter (fun i => ¬ claim i), benefit g t (e i)

noncomputable def nClaims : ℝ := ((univ.filter claim).card : ℝ)

noncomputable def uWel (i : ι) : ℝ := ubiNet g t (e i) - ω * churn g t e / Fintype.card ι

noncomputable def mWel (i : ι) : ℝ :=
  (if claim i then nitNet g t (e i) - σ else e i - max (t * e i - g) 0) +
    (unclaimed g t e claim - κ * nClaims claim) / Fintype.card ι

theorem mWel_eq (i : ι) : mWel g t κ σ e claim i =
    ubiNet g t (e i) - (if claim i then σ else benefit g t (e i)) +
      (unclaimed g t e claim - κ * nClaims claim) / Fintype.card ι := by
  unfold mWel
  rw [ubi_eq_nit]
  unfold nitNet
  split_ifs <;> ring

theorem admin_util [Nonempty ι] :
    ∑ i, uWel g t ω e i - ∑ i, mWel g t κ σ e claim i = (κ + σ) * nClaims claim - ω * churn g t e := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mWel_eq, uWel]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold unclaimed nClaims
  field_simp
  ring

theorem admin_nonclaimant (i : ι) (hi : ¬ claim i) :
    uWel g t ω e i - mWel g t κ σ e claim i =
      benefit g t (e i) + (κ * nClaims claim - unclaimed g t e claim - ω * churn g t e) / Fintype.card ι := by
  rw [mWel_eq, ite_eq_right hi]
  unfold uWel
  ring

theorem admin_claimant (i : ι) (hi : claim i) :
    uWel g t ω e i - mWel g t κ σ e claim i =
      σ + (κ * nClaims claim - unclaimed g t e claim - ω * churn g t e) / Fintype.card ι := by
  rw [mWel_eq, ite_eq_left hi]
  unfold uWel
  ring

theorem admin_pareto [Nonempty ι] (hσ : 0 ≤ σ)
    (h : ω * churn g t e + unclaimed g t e claim ≤ κ * nClaims claim) (i : ι) :
    mWel g t κ σ e claim i ≤ uWel g t ω e i := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ (κ * nClaims claim - unclaimed g t e claim - ω * churn g t e) / Fintype.card ι :=
    div_nonneg (by linarith) hN.le
  by_cases hi : claim i
  · have := admin_claimant g t ω κ σ e claim i hi
    linarith
  · have := admin_nonclaimant g t ω κ σ e claim i hi
    have hb : 0 ≤ benefit g t (e i) := le_max_right _ _
    linarith

end Admin

section Automation

noncomputable def nWork (w q p : ℝ) : ℝ := (if p ≤ w then 1 else 0) + (if p ≤ w - q then 1 else 0)

noncomputable def floorP (X w q p : ℝ) : ℝ := (X + p * nWork w q p) / 3

noncomputable def welA (X w q p : ℝ) (b : B3) : ℝ :=
  floorP X w q p +
    if b = 0 then (if p ≤ w then w - p else 0) else if b = 1 then (if p ≤ w - q then w - q - p else 0) else 0

theorem welA_zero (X w q p : ℝ) : welA X w q p 0 = floorP X w q p + (if p ≤ w then w - p else 0) := by
  simp [welA]

theorem welA_one (X w q p : ℝ) : welA X w q p 1 = floorP X w q p + (if p ≤ w - q then w - q - p else 0) := by
  simp [welA]

theorem welA_two (X w q p : ℝ) : welA X w q p 2 = floorP X w q p := by
  simp [welA]

theorem own_eq_partOwn (w q p : ℝ) : (if p ≤ w - q then w - q - p else 0) = TaxBases.partOwn w q p := by
  unfold TaxBases.partOwn
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

theorem sum_welA (X w q p : ℝ) :
    ∑ b, welA X w q p b = X + (if p ≤ w then w else 0) + (if p ≤ w - q then w - q else 0) := by
  rw [Fin.sum_univ_three, welA_zero, welA_one, welA_two]
  unfold floorP nWork
  split_ifs <;> ring

theorem welA_equal {X w q : ℝ} (hq : 0 < q) (b : B3) : welA X w q w b = (X + w) / 3 := by
  have h2 : ¬ w ≤ w - q := by linarith
  have e : nWork w q w = 1 := by unfold nWork; rw [ite_eq_left le_rfl, ite_eq_right h2]; norm_num
  fin_cases b
  · show welA X w q w 0 = _
    rw [welA_zero, ite_eq_left le_rfl, floorP, e]; ring
  · show welA X w q w 1 = _
    rw [welA_one, ite_eq_right h2, floorP, e]; ring
  · show welA X w q w 2 = _
    rw [welA_two, floorP, e]; ring

theorem floor_both {X w q p : ℝ} (hq : 0 ≤ q) (hp : p ≤ w - q) : floorP X w q p = (X + 2 * p) / 3 := by
  have h1 : p ≤ w := by linarith
  unfold floorP nWork
  rw [ite_eq_left h1, ite_eq_left hp]
  ring

theorem welA_keep {X w q : ℝ} (hq : 0 ≤ q) :
    welA X w q (w - q) 0 = (X + 2 * (w - q)) / 3 + q ∧ welA X w q (w - q) 1 = (X + 2 * (w - q)) / 3 ∧
      welA X w q (w - q) 2 = (X + 2 * (w - q)) / 3 := by
  have hf := floor_both (X := X) hq (le_refl (w - q))
  refine ⟨?_, ?_, ?_⟩
  · rw [welA_zero, ite_eq_left (by linarith), hf]; ring
  · rw [welA_one, ite_eq_left le_rfl, hf]; ring
  · rw [welA_two, hf]

theorem floor_lt {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (h2q : w < 2 * q) (hp : p ≠ w) :
    floorP X w q p < (X + w) / 3 := by
  unfold floorP nWork
  split_ifs with h1 h2 h2
  · nlinarith
  · have : p < w := lt_of_le_of_ne h1 hp
    nlinarith
  · linarith
  · nlinarith

noncomputable abbrev autoC (X w q : ℝ) : Contract world := K3 ℝ Set.univ (welA X w q)

theorem past_threshold_all {X w q : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hwq : w ≤ q) (p : ℝ) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : ∑ b, φ (welA X w q p b) ≤ ∑ b, φ (welA X w q w b) := by
  have e : ∑ b, φ (welA X w q w b) = 3 * φ ((X + w) / 3) := by
    simp only [welA_equal hq]
    simp
  rw [e]
  refine sum3_le hφ ?_
  rw [sum_welA]
  split_ifs <;> linarith

theorem past_threshold_justified {X w q : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hwq : w ≤ q) :
    (autoC X w q).Justified w :=
  ⟨Set.mem_univ _, fun _ _ => K3_not_superior_of_all fun _ hφ => past_threshold_all hq hw hwq _ hφ⟩

theorem ubi_superior {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (h2q : w < 2 * q) (hp : p ≠ w)
    (hsum : ∑ b, welA X w q p b ≤ X + w) : (autoC X w q).Superior w p := by
  have e : ∀ φ : ℝ → ℝ, ∑ b, φ (welA X w q w b) = 3 * φ ((X + w) / 3) := fun φ => by
    simp only [welA_equal hq]
    simp
  refine K3_superior (fun φ hφ => ?_) (chooser_min ((X + w) / 3)) ?_
  · rw [e]
    exact sum3_le hφ (by linarith)
  · have em : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
      simp only [welA_equal hq, min_self]
      simp
    rw [em]
    exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact floor_lt hq hw h2q hp)

theorem past_threshold_unique {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hwq : w ≤ q)
    (hj : (autoC X w q).Justified p) : p = w := by
  by_contra hp
  refine hj.2 w (Set.mem_univ _) (ubi_superior hq hw (by linarith) hp ?_)
  rw [sum_welA]
  split_ifs <;> linarith

theorem keepWork_justified {X w q : ℝ} (hq : 0 < q) (hqw : q < w) : (autoC X w q).Justified (w - q) := by
  obtain ⟨k0, k1, k2⟩ := welA_keep (X := X) hq.le
  set f' := (X + 2 * (w - q)) / 3 with hf'
  refine ⟨Set.mem_univ _, fun p _ => ?_⟩
  rcases lt_trichotomy p (w - q) with h | h | h
  · refine K3_not_superior_of_lt (chooser_min f') ?_
    have hr : ∑ b, min (welA X w q (w - q) b) f' = 3 * f' := by
      refine sum3_min_eq fun b => ?_
      fin_cases b
      · show f' ≤ welA X w q (w - q) 0
        rw [k0]; linarith
      · show f' ≤ welA X w q (w - q) 1
        exact le_of_eq k1.symm
      · show f' ≤ welA X w q (w - q) 2
        exact le_of_eq k2.symm
    rw [hr]
    refine sum3_min_lt (b0 := 2) ?_
    rw [welA_two, floor_both hq.le h.le]
    linarith
  · rw [h]
    exact superior_irrefl _
  · refine K3_not_superior_of_lt chooser_id ?_
    simp only [id]
    rw [sum_welA, sum_welA, ite_eq_right (not_le.2 h), ite_eq_left (by linarith : w - q ≤ w), ite_eq_left le_rfl]
    split_ifs <;> linarith

theorem ubi_rejected_above {X w q : ℝ} (hq : 0 < q) (h2q : 2 * q ≤ w) : ¬ (autoC X w q).Justified w := by
  obtain ⟨k0, k1, k2⟩ := welA_keep (X := X) hq.le
  have hle : ∀ b, welA X w q w b ≤ welA X w q (w - q) b := fun b => by
    rw [welA_equal hq]
    fin_cases b
    · show _ ≤ welA X w q (w - q) 0
      rw [k0]; linarith
    · show _ ≤ welA X w q (w - q) 1
      rw [k1]; linarith
    · show _ ≤ welA X w q (w - q) 2
      rw [k2]; linarith
  refine not_justified_of_superior (Set.mem_univ (w - q)) (K3_superior (fun φ hφ => K3_mono hle hφ) chooser_id ?_)
  simp only [id]
  rw [sum_welA, sum_welA, ite_eq_left le_rfl, ite_eq_right (by linarith : ¬ w ≤ w - q), ite_eq_left (by linarith : w - q ≤ w),
    ite_eq_left le_rfl]
  linarith

theorem ubi_justified_mid {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) (h2q : w < 2 * q) :
    (autoC X w q).Justified w := by
  refine ⟨Set.mem_univ _, fun p _ => ?_⟩
  by_cases hp : p = w
  · rw [hp]
    exact superior_irrefl _
  refine K3_not_superior_of_lt (chooser_min ((X + w) / 3)) ?_
  have e : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
    simp only [welA_equal hq, min_self]
    simp
  rw [e]
  exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact floor_lt hq hw h2q hp)

theorem justified_cases {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hj : (autoC X w q).Justified p) :
    p = w - q ∨ p = w := by
  rcases lt_trichotomy p (w - q) with h | h | h
  · exfalso
    obtain ⟨k0, k1, k2⟩ := welA_keep (X := X) hq.le
    set f' := (X + 2 * (w - q)) / 3 with hf'
    set u := (w - q - p) / 3 with hu
    have hu0 : 0 < u := by rw [hu]; linarith
    have hfb := floor_both (X := X) hq.le h.le
    have e0 : welA X w q p 0 = f' + q + u := by
      rw [welA_zero, ite_eq_left (by linarith), hfb, hf', hu]; ring
    have e1 : welA X w q p 1 = f' + u := by
      rw [welA_one, ite_eq_left h.le, hfb, hf', hu]; ring
    have e2 : welA X w q p 2 = f' - 2 * u := by
      rw [welA_two, hfb, hf', hu]; ring
    refine hj.2 (w - q) (Set.mem_univ _) (K3_superior (fun φ hφ => ?_) (chooser_min f') ?_)
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2, k0, k1, k2]
      have := toward_bottom hφ (f := f') hq.le hu0.le
      linarith
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2, k0, k1, k2]
      rw [min_eq_right (by linarith : f' ≤ f' + q + u), min_eq_right (by linarith : f' ≤ f' + u),
        min_eq_left (by linarith : f' - 2 * u ≤ f'), min_eq_right (by linarith : f' ≤ f' + q), min_self]
      linarith
  · exact Or.inl h
  · by_contra hne
    have hpw : p ≠ w := fun e => hne (Or.inr e)
    have hsum : ∑ b, welA X w q p b ≤ X + w := by
      rw [sum_welA, ite_eq_right (not_le.2 h)]
      split_ifs <;> linarith

    have hfl : floorP X w q p < (X + w) / 3 := by
      unfold floorP nWork
      rw [ite_eq_right (not_le.2 h)]
      split_ifs with h1
      · have : p < w := lt_of_le_of_ne h1 hpw
        linarith
      · linarith
    have e : ∀ φ : ℝ → ℝ, ∑ b, φ (welA X w q w b) = 3 * φ ((X + w) / 3) := fun φ => by
      simp only [welA_equal hq]
      simp
    refine hj.2 w (Set.mem_univ _) (K3_superior (fun φ hφ => ?_) (chooser_min ((X + w) / 3)) ?_)
    · rw [e]
      exact sum3_le hφ (by linarith)
    · have em : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
        simp only [welA_equal hq, min_self]
        simp
      rw [em]
      exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact hfl)

theorem automation_verdict {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    (w ≤ q → ∀ p, (autoC X w q).Justified p ↔ p = w) ∧
      (q < w → w < 2 * q → ∀ p, (autoC X w q).Justified p ↔ p = w - q ∨ p = w) ∧
      (2 * q ≤ w → ∀ p, (autoC X w q).Justified p ↔ p = w - q) := by
  refine ⟨fun hwq p => ⟨past_threshold_unique hq hw hwq, fun h => ?_⟩,
    fun hqw h2q p => ⟨justified_cases hq hw, ?_⟩, fun h2q p => ⟨fun hj => ?_, fun h => ?_⟩⟩
  · rw [h]
    exact past_threshold_justified hq hw.le hwq
  · rintro (h | h)
    · rw [h]
      exact keepWork_justified hq hqw
    · rw [h]
      exact ubi_justified_mid hq hw h2q
  · rcases justified_cases hq hw hj with h | h
    · exact h
    · rw [h] at hj
      exact absurd hj (ubi_rejected_above hq h2q)
  · rw [h]
    exact keepWork_justified hq (by linarith)

theorem split_mid {X w q : ℝ} (hq : 0 < q) (hqw : q < w) (h2q : w < 2 * q) :
    (∑ b, id (welA X w q w b) < ∑ b, id (welA X w q (w - q) b)) ∧
      (∑ b, min (welA X w q (w - q) b) ((X + w) / 3) < ∑ b, min (welA X w q w b) ((X + w) / 3)) := by
  have hw : 0 < w := by linarith
  constructor
  · simp only [id]
    rw [sum_welA, sum_welA, ite_eq_left le_rfl, ite_eq_right (by linarith : ¬ w ≤ w - q), ite_eq_left (by linarith : w - q ≤ w),
      ite_eq_left le_rfl]
    linarith
  · have e : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
      simp only [welA_equal hq, min_self]
      simp
    rw [e]
    exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact floor_lt hq hw h2q (by linarith))

theorem credit_not_justified {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hp : p < 0) :
    ¬ (autoC X w q).Justified p := by
  intro hj
  rcases le_or_gt w q with hwq | hqw
  · have := past_threshold_unique hq hw hwq hj
    linarith
  · rcases justified_cases hq hw hj with h | h <;> linarith

theorem induced_work_not_justified {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hwq : w ≤ q) (hp : p ≤ w - q) :
    ¬ (autoC X w q).Justified p := fun hj => by
  have := past_threshold_unique hq hw hwq hj
  linarith

end Automation

section Rents

noncomputable def divBurden (X R D : ℝ) : ℝ := (max (R - X + D) 0) ^ 2 / 2

theorem divBurden_zero {X R D : ℝ} (h : D ≤ X - R) : divBurden X R D = 0 := by
  unfold divBurden
  rw [max_eq_right (by linarith)]
  ring

theorem divBurden_lt {X R D D' : ℝ} (hD : D < D') (hpos : 0 < R - X + D') : divBurden X R D < divBurden X R D' := by
  unfold divBurden
  rw [max_eq_left hpos.le]
  have h0 : 0 ≤ max (R - X + D) 0 := le_max_right _ _
  have h1 : max (R - X + D) 0 < R - X + D' := max_lt (by linarith) hpos
  have : (max (R - X + D) 0) ^ 2 < (R - X + D') ^ 2 := by nlinarith
  linarith

variable {W : World} {C : Contract W}

theorem dividend_before_needs_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {lD l0 : C.Law} {X R D D' : ℝ} (hS : Contract.SharesGain C G lD l0)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ s, Contract.total C G lD s + divBurden X R D' = Contract.total C G l0 s + divBurden X R D)
    (hD : D < D') (hpos : 0 < R - X + D') : ¬ C.Justified lD := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s, divBurden_lt (X := X) (R := R) hD hpos]⟩

theorem dividend_before_needs_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {lD l0 : C.Law} {X R D D' : ℝ} (hl0 : l0 ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ s, total C G lD s + divBurden X R D' = total C G l0 s + divBurden X R D)
    (hD : D < D') (hpos : 0 < R - X + D') : ¬ C.Justified lD :=
  dividend_before_needs_not_justified_of_sharesGain
    (hTr.sharesGain hl0 fun s => by linarith [hacc s, divBurden_lt (X := X) (R := R) hD hpos]) hout hacc hD hpos

theorem earnings_financed_costs {w τ : ℝ} (h : τ * w ≠ 0) :
    0 < SocialInsurance.laborSurplus w w - SocialInsurance.laborSurplus w ((1 - τ) * w) := by
  rw [SocialInsurance.excess_burden]
  positivity

theorem dividend_ge_kind {m c : ℝ} (hc : 0 ≤ c) {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ}
    (hbest : ∀ q ∈ SocialInsurance.cashSet m c, U q ≤ U qC) {q : ℝ × ℝ} (hq : q ∈ SocialInsurance.kindSet m c) :
    U q ≤ U qC :=
  SocialInsurance.cash_ge_kind hc hbest hq

end Rents

section Unit

variable {W : World}

theorem lineage_dividend (C : Contract W) (d : ℝ) (L : W.Lineage) :
    ∑ b ∈ (W.finite_lineage L).toFinset, d * C.chance b = d * C.standing L := by
  rw [← Finset.mul_sum, C.standing_split]

theorem copy_share (C : Contract W) (d : ℝ) (b : W.Being) :
    d * C.chance b = d * C.standing (W.lineage b) / copies b := by
  have h := Contract.copies_mul_chance (C := C) b
  have hc : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hc.ne', ← h]
  ring

theorem persons_dividend_equal (C : Contract W) (d : ℝ) {b b' : W.Being} (hb : W.kind b ≠ .animal)
    (hb' : W.kind b' ≠ .animal) :
    ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, d * C.chance c =
      ∑ c ∈ (W.finite_lineage (W.lineage b')).toFinset, d * C.chance c := by
  rw [lineage_dividend, lineage_dividend, C.persons_equal b b' hb hb']

theorem per_copy_gain (R : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((k : ℝ) + 1) * R / (n + (k + 1)) - k * R / (n + k) = n * R / ((n + k) * (n + k + 1)) := by
  have h1 : (0 : ℝ) < n + k := by have : (0 : ℝ) < n := by exact_mod_cast hn
                                  positivity
  have h2 : (0 : ℝ) < n + (k + 1) := by linarith
  rw [div_sub_div _ _ h2.ne' h1.ne', div_eq_div_iff (mul_pos h2 h1).ne' (by positivity)]
  ring

theorem others_lose {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) : StrictAnti fun k : ℕ => (n : ℝ) * R / (n + k) := by
  intro k k' hkk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k : ℝ) < k' := by exact_mod_cast hkk
  have h1 : (0 : ℝ) < n + k := by positivity
  exact div_lt_div_of_pos_left (mul_pos hn' hR) h1 (by linarith)

theorem copy_for_dividend_iff (R κ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    κ < ((k : ℝ) + 1) * R / (n + (k + 1)) - k * R / (n + k) ↔ κ < n * R / ((n + k) * (n + k + 1)) := by
  rw [per_copy_gain R hn k]

end Unit

section Conditions

variable {W : World} {C : Contract W}

theorem workTest_not_justified {N R : Finset W.Being} {lU lT : C.Law} {v c : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lT s b = C.welfare lU s b + (v - c))
    (hR : ∀ s, ∀ b ∈ R, b ∉ N → C.welfare lT s b = C.welfare lU s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ R → C.welfare lT s b = C.welfare lU s b)
    (hvc : v < c) (hc : 0 ≤ c) {b₀ : W.Being} (hb₀ : b₀ ∈ N) (s₀ : C.State) (hU : lU ∈ C.feasible) :
    ¬ C.Justified lT :=
  SocialInsurance.screen_not_justified hN hR hout hvc hc hb₀ s₀ hU

theorem workTest_value_iff {g g' ε κ : ℝ} : g < (1 - ε) * g' - κ ↔ g + κ < (1 - ε) * g' := by
  constructor <;> intro h <;> linarith

end Conditions

namespace Models

noncomputable def eA : Fin 3 → ℝ := ![4, 0, 0]

def claimA (i : Fin 3) : Prop := i = 1

instance : DecidablePred claimA := fun i => inferInstanceAs (Decidable (i = 1))

theorem churnA : churn 1 (1 / 2) eA = 1 := by
  norm_num [churn, Fin.sum_univ_three, eA, min_def]

theorem unclaimedA : unclaimed 1 (1 / 2) eA claimA = 1 := by
  rw [unclaimed, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [claimA, eA, benefit]

theorem nClaimsA : nClaims claimA = 1 := by
  unfold nClaims
  rw [Finset.card_filter, Fin.sum_univ_three]
  norm_num [claimA]

noncomputable def vA1 (l : Bool) : B3 → ℝ := if l then ![89 / 30, 29 / 30, 29 / 30] else ![49 / 15, 7 / 6, 4 / 15]

theorem a1_from_clean : (∀ b, uWel 1 (1 / 2) (1 / 10) eA b = vA1 true b) ∧
    ∀ b, mWel 1 (1 / 2) (1 / 5) (1 / 10) eA claimA b = vA1 false b := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · fin_cases b <;> (rw [uWel, churnA]; norm_num [ubiNet, eA, vA1])
  · rw [mWel_eq, unclaimedA, nClaimsA]
    fin_cases b <;> norm_num [ubiNet, benefit, eA, vA1, claimA]

theorem a1_results : (K3 Bool Set.univ vA1).Superior true false ∧ (K3 Bool Set.univ vA1).Justified true ∧
    ¬ (K3 Bool Set.univ vA1).Justified false ∧ BadMinority (K3 Bool Set.univ vA1) := by
  have hsup : (K3 Bool Set.univ vA1).Superior true false := by
    refine K3_superior (fun φ hφ => ?_) chooser_id ?_
    · simp only [vA1, Fin.sum_univ_three]
      simp
      have h1 := spread_le hφ (a := 29 / 30) (b := 29 / 30) (a' := 4 / 15) (b' := 5 / 3) (by norm_num)
        (by norm_num) (by norm_num)
      have h2 := spread_le hφ (a := 5 / 3) (b := 89 / 30) (a' := 7 / 6) (b' := 49 / 15) (by norm_num)
        (by norm_num) (by norm_num)
      linarith
    · simp only [vA1, Fin.sum_univ_three, id]
      norm_num
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h.2 true (Set.mem_univ _) hsup, K3_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

noncomputable def vA2 (l : Bool) : B3 → ℝ := if l then ![17 / 6, 5 / 6, 5 / 6] else ![33 / 10, 13 / 10, 3 / 10]

theorem a2_from_clean : (∀ b, uWel 1 (1 / 2) (1 / 2) eA b = vA2 true b) ∧
    ∀ b, mWel 1 (1 / 2) (1 / 10) 0 eA claimA b = vA2 false b := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · fin_cases b <;> (rw [uWel, churnA]; norm_num [ubiNet, eA, vA2])
  · rw [mWel_eq, unclaimedA, nClaimsA]
    fin_cases b <;> norm_num [ubiNet, benefit, eA, vA2, claimA]

theorem a2_results : (K3 Bool Set.univ vA2).Justified true ∧ (K3 Bool Set.univ vA2).Justified false ∧
    (∑ b, id (vA2 true b) < ∑ b, id (vA2 false b)) ∧
    (∑ b, min (vA2 false b) (5 / 6) < ∑ b, min (vA2 true b) (5 / 6)) ∧ BadMinority (K3 Bool Set.univ vA2) := by
  have hu : ∑ b, id (vA2 true b) < ∑ b, id (vA2 false b) := by
    simp only [vA2, Fin.sum_univ_three, id]
    norm_num
  have hm : ∑ b, min (vA2 false b) (5 / 6) < ∑ b, min (vA2 true b) (5 / 6) := by
    simp only [vA2, Fin.sum_univ_three]
    norm_num [min_def]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, hu, hm, K3_badMinority⟩
  · cases l'
    · exact K3_not_superior_of_lt (chooser_min (5 / 6)) hm
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · exact K3_not_superior_of_lt chooser_id hu

theorem auto_instances :
    (∀ p, (autoC 1 (1 / 2) 1).Justified p ↔ p = 1 / 2) ∧
      (∀ p, (autoC 1 (3 / 2) 1).Justified p ↔ p = 3 / 2 - 1 ∨ p = 3 / 2) ∧
      (∀ p, (autoC 1 3 1).Justified p ↔ p = 3 - 1) ∧ BadMinority (autoC 1 (1 / 2) 1) := by
  refine ⟨(automation_verdict (X := 1) one_pos (by norm_num)).1 (by norm_num),
    (automation_verdict (X := 1) one_pos (by norm_num)).2.1 (by norm_num) (by norm_num),
    (automation_verdict (X := 1) one_pos (by norm_num)).2.2 (by norm_num), K3_badMinority⟩

open Worlds.Kinds (mkT mkT_transfers mkF_badMinority Tr)

noncomputable def wR (l : Bool) (_ _ : Fin 3) : ℝ := if l then -(1 / 24) else 0

noncomputable abbrev cR : Contract Worlds.Kinds.worldK := mkT Bool Set.univ wR

theorem r_results : Transfers cR Finset.univ ∧ (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cR.Justified (true, τ)) ∧
    BadMinority cR := by
  have : Nonempty cR.State := ⟨(0 : Fin 3)⟩
  have h0 : ((false, (0 : Tr)) : cR.Law) ∈ cR.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, fun τ hτ => ?_, mkF_badMinority⟩
  refine dividend_before_needs_not_justified (X := 1) (R := 1) (D := 0) (D' := 1 / 2) mkT_transfers h0
    (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) (by norm_num) (by norm_num)
  show ∑ b ∈ Finset.univ, (wR true s b + τ s b) + divBurden 1 1 (1 / 2) =
    ∑ b ∈ Finset.univ, (wR false s b + (0 : Tr) s b) + divBurden 1 1 0
  rw [Finset.sum_add_distrib, hτ s]
  norm_num [wR, divBurden, Fin.sum_univ_three]

noncomputable def vK (l : Bool) : B3 → ℝ := if l then ![1, 1, 1] else ![1, 1 / 2, 1 / 2]

theorem k_results : (K3 Bool Set.univ vK).Justified true ∧ ¬ (K3 Bool Set.univ vK).Justified false ∧
    BadMinority (K3 Bool Set.univ vK) := by
  have hle : ∀ b, vK false b ≤ vK true b := fun b => by fin_cases b <;> norm_num [vK]
  have hsup : (K3 Bool Set.univ vK).Superior true false :=
    K3_superior (fun φ hφ => K3_mono hle hφ) chooser_id (by simp only [vK, Fin.sum_univ_three, id]; norm_num)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h.2 true (Set.mem_univ _) hsup, K3_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

end Models

end Lex.BasicIncome
