import Lex.LambdaRatiosIII
import Lex.BequestFinite
import Lex.ChooserFacts

namespace Lex.NydMxiTax

open Finset

section NTypes

variable {v : ℕ → ℝ → ℝ} {n : ℕ} {c y : ℕ → ℝ}

theorem net_antitone (hbind : ∀ j < n, c j - v (j + 1) (y j) = c (j + 1) - v (j + 1) (y (j + 1)))
    (hnoe : ∀ j < n, v (j + 1) (y (j + 1)) - v (j + 1) (y j) ≤ y (j + 1) - y j) :
    ∀ i j, i ≤ j → j ≤ n → c j - y j ≤ c i - y i := by
  intro i j hij hjn
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h1 := hbind m (by omega)
    have h2 := hnoe m (by omega)
    have := ih (by omega)
    linarith

noncomputable def mass (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), w k

theorem mass_pos {w : ℕ → ℝ} (hw : ∀ k ≤ n, 0 < w k) : 0 < mass w n :=
  Finset.sum_pos (fun k hk => hw k (by have := Finset.mem_range.1 hk; omega)) ⟨0, by simp⟩

theorem lowest_receives {w : ℕ → ℝ} {E : ℝ} (hw : ∀ k ≤ n, 0 < w k)
    (hbind : ∀ j < n, c j - v (j + 1) (y j) = c (j + 1) - v (j + 1) (y (j + 1)))
    (hnoe : ∀ j < n, v (j + 1) (y (j + 1)) - v (j + 1) (y j) ≤ y (j + 1) - y j)
    (hB : ∑ k ∈ range (n + 1), w k * (c k - y k) + E = 0) : -E / mass w n ≤ c 0 - y 0 := by
  have hW := mass_pos hw
  rw [div_le_iff₀ hW]
  have : ∑ k ∈ range (n + 1), w k * (c k - y k) ≤ ∑ k ∈ range (n + 1), w k * (c 0 - y 0) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (net_antitone hbind hnoe 0 k (Nat.zero_le _) (by have := Finset.mem_range.1 hk; omega))
      (hw k (by have := Finset.mem_range.1 hk; omega)).le
  rw [← Finset.sum_mul] at this
  unfold mass
  linarith

theorem highest_pays {w : ℕ → ℝ} {E : ℝ} (hw : ∀ k ≤ n, 0 < w k)
    (hbind : ∀ j < n, c j - v (j + 1) (y j) = c (j + 1) - v (j + 1) (y (j + 1)))
    (hnoe : ∀ j < n, v (j + 1) (y (j + 1)) - v (j + 1) (y j) ≤ y (j + 1) - y j)
    (hB : ∑ k ∈ range (n + 1), w k * (c k - y k) + E = 0) : c n - y n ≤ -E / mass w n := by
  have hW := mass_pos hw
  rw [le_div_iff₀ hW]
  have : ∑ k ∈ range (n + 1), w k * (c n - y n) ≤ ∑ k ∈ range (n + 1), w k * (c k - y k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (net_antitone hbind hnoe k n (by have := Finset.mem_range.1 hk; omega) le_rfl)
      (hw k (by have := Finset.mem_range.1 hk; omega)).le
  rw [← Finset.sum_mul] at this
  unfold mass
  linarith

theorem lowest_receives_strict {w : ℕ → ℝ} {E : ℝ} (hw : ∀ k ≤ n, 0 < w k)
    (hbind : ∀ j < n, c j - v (j + 1) (y j) = c (j + 1) - v (j + 1) (y (j + 1)))
    (hnoe : ∀ j < n, v (j + 1) (y (j + 1)) - v (j + 1) (y j) ≤ y (j + 1) - y j)
    (hB : ∑ k ∈ range (n + 1), w k * (c k - y k) + E = 0) (hne : c n - y n < c 0 - y 0) :
    -E / mass w n < c 0 - y 0 := by
  have hW := mass_pos hw
  rw [div_lt_iff₀ hW]
  have : ∑ k ∈ range (n + 1), w k * (c k - y k) < ∑ k ∈ range (n + 1), w k * (c 0 - y 0) :=
    Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left
      (net_antitone hbind hnoe 0 k (Nat.zero_le _) (by have := Finset.mem_range.1 hk; omega))
      (hw k (by have := Finset.mem_range.1 hk; omega)).le)
      ⟨n, Finset.self_mem_range_succ n, mul_lt_mul_of_pos_left hne (hw n le_rfl)⟩
  rw [← Finset.sum_mul] at this
  unfold mass
  linarith

theorem highest_pays_strict {w : ℕ → ℝ} {E : ℝ} (hw : ∀ k ≤ n, 0 < w k)
    (hbind : ∀ j < n, c j - v (j + 1) (y j) = c (j + 1) - v (j + 1) (y (j + 1)))
    (hnoe : ∀ j < n, v (j + 1) (y (j + 1)) - v (j + 1) (y j) ≤ y (j + 1) - y j)
    (hB : ∑ k ∈ range (n + 1), w k * (c k - y k) + E = 0) (hne : c n - y n < c 0 - y 0) :
    c n - y n < -E / mass w n := by
  have hW := mass_pos hw
  rw [lt_div_iff₀ hW]
  have : ∑ k ∈ range (n + 1), w k * (c n - y n) < ∑ k ∈ range (n + 1), w k * (c k - y k) :=
    Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left
      (net_antitone hbind hnoe k n (by have := Finset.mem_range.1 hk; omega) le_rfl)
      (hw k (by have := Finset.mem_range.1 hk; omega)).le)
      ⟨0, by simp, mul_lt_mul_of_pos_left hne (hw 0 (Nat.zero_le _))⟩
  rw [← Finset.sum_mul] at this
  unfold mass
  linarith

end NTypes

section BandUnlike

open Lex.LambdaRatiosIII

noncomputable def heirK (A k K s β θ lam τ : ℝ) : ℝ :=
  A + (β - β * (θ * τ)) * k * (1 - τ) + lam * s * (τ * ((β - β * (θ * τ)) * K))

noncomputable def giverK (A k K s β θ lam τ : ℝ) : ℝ :=
  β * heirK A k K s β θ lam τ - k * (β - β * (θ * τ)) ^ 2 / 2

variable {ι : Type*} (F : Finset ι) (A k s : ι → ℝ)

theorem sum_heirK {β θ lam τ : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0) (hs : ∑ i ∈ F, s i = 1) :
    ∑ i ∈ F, heirK (A i) (k i) (∑ j ∈ F, k j) (s i) β θ lam τ =
      heirF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) (β * (θ * τ)) := by
  rw [← heirF_of_purse hβ hθ]
  unfold heirK
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [hs]
  ring

theorem sum_giverK {β θ lam τ : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0) (hs : ∑ i ∈ F, s i = 1) :
    ∑ i ∈ F, giverK (A i) (k i) (∑ j ∈ F, k j) (s i) β θ lam τ =
      giverF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) (β * (θ * τ)) := by
  unfold giverK giverF
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_heirK F A k s hβ hθ hs, ← Finset.sum_div, ← Finset.sum_mul]

noncomputable def pos (x : ℝ) : ℝ := max x 0
noncomputable def neg (x : ℝ) : ℝ := max (-x) 0

theorem pos_sub_neg (x : ℝ) : pos x - neg x = x := by
  unfold pos neg
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem sum_neg_ge {ι' : Type*} (S : Finset ι') (x : ι' → ℝ) : neg (∑ i ∈ S, x i) ≤ ∑ i ∈ S, neg (x i) := by
  unfold neg
  apply max_le
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => le_max_left _ _
  · exact Finset.sum_nonneg fun i _ => le_max_right _ _

def BeatsN (K β θ lam τ τ' : ℝ) : Prop :=
  lam * ∑ i ∈ F, (neg (heirK (A i) (k i) K (s i) β θ lam τ' - heirK (A i) (k i) K (s i) β θ lam τ) +
      neg (giverK (A i) (k i) K (s i) β θ lam τ' - giverK (A i) (k i) K (s i) β θ lam τ)) <
    ∑ i ∈ F, (pos (heirK (A i) (k i) K (s i) β θ lam τ' - heirK (A i) (k i) K (s i) β θ lam τ) +
      pos (giverK (A i) (k i) K (s i) β θ lam τ' - giverK (A i) (k i) K (s i) β θ lam τ))

theorem beat_of_totals {lam H G : ℝ} (hlam : 1 ≤ lam) (h : 0 < H + G - (lam - 1) * (neg H + neg G)) :
    lam * max (-G) 0 < H ∨ lam * max (-H) 0 < G := by
  unfold neg at h
  rcases le_total 0 H with hH | hH <;> rcases le_total 0 G with hG | hG
  · rw [max_eq_right (by linarith : -H ≤ 0), max_eq_right (by linarith : -G ≤ 0)] at h
    rcases (show 0 < H ∨ 0 < G by by_contra hc; push Not at hc; linarith [hc.1, hc.2]) with h1 | h1
    · left; rw [max_eq_right (by linarith : -G ≤ 0)]; linarith
    · right; rw [max_eq_right (by linarith : -H ≤ 0)]; linarith
  · left
    rw [max_eq_right (by linarith : -H ≤ 0), max_eq_left (by linarith : 0 ≤ -G)] at h
    rw [max_eq_left (by linarith : 0 ≤ -G)]; linarith
  · right
    rw [max_eq_left (by linarith : 0 ≤ -H), max_eq_right (by linarith : -G ≤ 0)] at h
    rw [max_eq_left (by linarith : 0 ≤ -H)]; linarith
  · exfalso
    rw [max_eq_left (by linarith : 0 ≤ -H), max_eq_left (by linarith : 0 ≤ -G)] at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ lam) (by linarith : (0 : ℝ) ≤ -(H + G))]

theorem beatsF_of_beatsN {β θ lam τ τ' : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0) (hlam : 1 ≤ lam)
    (hs : ∑ i ∈ F, s i = 1) (h : BeatsN F A k s (∑ j ∈ F, k j) β θ lam τ τ') :
    BeatsF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) lam (β * (θ * τ)) (β * (θ * τ')) := by
  unfold BeatsF
  let dh : ι → ℝ := fun i => heirK (A i) (k i) (∑ j ∈ F, k j) (s i) β θ lam τ' -
    heirK (A i) (k i) (∑ j ∈ F, k j) (s i) β θ lam τ
  let dg : ι → ℝ := fun i => giverK (A i) (k i) (∑ j ∈ F, k j) (s i) β θ lam τ' -
    giverK (A i) (k i) (∑ j ∈ F, k j) (s i) β θ lam τ
  have hH : heirF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) (β * (θ * τ')) -
      heirF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) (β * (θ * τ)) = ∑ i ∈ F, dh i := by
    rw [← sum_heirK F A k s hβ hθ hs, ← sum_heirK F A k s hβ hθ hs, ← Finset.sum_sub_distrib]
  have hG : giverF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) (β * (θ * τ')) -
      giverF (∑ i ∈ F, A i) (∑ i ∈ F, k i) β ((lam - 1) / (β * θ)) (β * (θ * τ)) = ∑ i ∈ F, dg i := by
    rw [← sum_giverK F A k s hβ hθ hs, ← sum_giverK F A k s hβ hθ hs, ← Finset.sum_sub_distrib]
  rw [hH, hG]
  apply beat_of_totals hlam
  have hB : lam * ∑ i ∈ F, (neg (dh i) + neg (dg i)) < ∑ i ∈ F, (pos (dh i) + pos (dg i)) := h
  have e1 : ∑ i ∈ F, (pos (dh i) + pos (dg i)) =
      ∑ i ∈ F, dh i + ∑ i ∈ F, dg i + ∑ i ∈ F, (neg (dh i) + neg (dg i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have a := pos_sub_neg (dh i); have b := pos_sub_neg (dg i); linarith
  have n1 := sum_neg_ge F dh
  have n2 := sum_neg_ge F dg
  have e2 : ∑ i ∈ F, (neg (dh i) + neg (dg i)) = ∑ i ∈ F, neg (dh i) + ∑ i ∈ F, neg (dg i) :=
    Finset.sum_add_distrib
  rw [e1, e2] at hB
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add n1 n2) (by linarith : (0 : ℝ) ≤ lam - 1)]

theorem band_unlike_survives {β θ lam τ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam)
    (hs : ∑ i ∈ F, s i = 1) (hK : 0 < ∑ i ∈ F, k i)
    (hin : BandF β ((lam - 1) / (β * θ)) lam (β * (θ * τ))) (τ' : ℝ) :
    ¬ BeatsN F A k s (∑ j ∈ F, k j) β θ lam τ τ' := fun h =>
  bandF_exact (A := ∑ i ∈ F, A i) hK (by linarith) (div_nonneg (by linarith) (by positivity)) hβ.le hin
    (β * (θ * τ')) (beatsF_of_beatsN F A k s hβ.ne' hθ.ne' hlam hs h)

theorem heirK_prop {A k K β θ lam τ : ℝ} (hK : K ≠ 0) (hβ : β ≠ 0) (hθ : θ ≠ 0) :
    heirK A k K (k / K) β θ lam τ = heirF A k β ((lam - 1) / (β * θ)) (β * (θ * τ)) := by
  rw [← heirF_of_purse hβ hθ]
  unfold heirK
  have hkK : k / K * K = k := div_mul_cancel₀ k hK
  have e : lam * (k / K) * (τ * ((β - β * (θ * τ)) * K)) = lam * (τ * ((β - β * (θ * τ)) * (k / K * K))) := by
    ring
  rw [e, hkK]

theorem giverK_prop {A k K β θ lam τ : ℝ} (hK : K ≠ 0) (hβ : β ≠ 0) (hθ : θ ≠ 0) :
    giverK A k K (k / K) β θ lam τ = giverF A k β ((lam - 1) / (β * θ)) (β * (θ * τ)) := by
  unfold giverK giverF
  rw [heirK_prop hK hβ hθ]

theorem heirF_scale (A k β ρ v v' : ℝ) :
    heirF A k β ρ v' - heirF A k β ρ v = k * (heirF 0 1 β ρ v' - heirF 0 1 β ρ v) := by
  rw [heirF_diff, heirF_diff]; ring

theorem giverF_scale (A k β ρ v v' : ℝ) :
    giverF A k β ρ v' - giverF A k β ρ v = k * (giverF 0 1 β ρ v' - giverF 0 1 β ρ v) := by
  rw [giverF_diff, giverF_diff]; ring

theorem pos_scale {k x : ℝ} (hk : 0 ≤ k) : pos (k * x) = k * pos x := by
  unfold pos; rw [mul_max_of_nonneg _ _ hk, mul_zero]

theorem neg_scale {k x : ℝ} (hk : 0 ≤ k) : neg (k * x) = k * neg x := by
  unfold neg; rw [mul_max_of_nonneg _ _ hk, mul_zero, mul_neg]

theorem posneg_of_beatsF {lam x y : ℝ} (hlam : 0 ≤ lam) (h : lam * max (-y) 0 < x ∨ lam * max (-x) 0 < y) :
    lam * (neg x + neg y) < pos x + pos y := by
  unfold pos neg
  rcases h with h | h
  · have hx : 0 < x := lt_of_le_of_lt (mul_nonneg hlam (le_max_right _ _)) h
    rw [max_eq_right (by linarith : -x ≤ 0), max_eq_left hx.le]
    have : 0 ≤ max y 0 := le_max_right _ _
    linarith
  · have hy : 0 < y := lt_of_le_of_lt (mul_nonneg hlam (le_max_right _ _)) h
    rw [max_eq_right (by linarith : -y ≤ 0), max_eq_left hy.le]
    have : 0 ≤ max x 0 := le_max_right _ _
    linarith

theorem beatsN_of_unit {β θ lam τ τ' : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0) (hlam : 0 ≤ lam)
    (hk : ∀ i ∈ F, 0 ≤ k i) (hK : 0 < ∑ i ∈ F, k i)
    (h : BeatsF 0 1 β ((lam - 1) / (β * θ)) lam (β * (θ * τ)) (β * (θ * τ'))) :
    BeatsN F A k (fun i => k i / ∑ j ∈ F, k j) (∑ j ∈ F, k j) β θ lam τ τ' := by
  have hu := posneg_of_beatsF hlam h
  have eh : ∀ i ∈ F, heirK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ' -
      heirK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ =
      k i * (heirF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ')) - heirF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ))) :=
    fun i _ => by rw [heirK_prop hK.ne' hβ hθ, heirK_prop hK.ne' hβ hθ, heirF_scale]
  have eg : ∀ i ∈ F, giverK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ' -
      giverK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ =
      k i * (giverF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ')) -
        giverF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ))) :=
    fun i _ => by rw [giverK_prop hK.ne' hβ hθ, giverK_prop hK.ne' hβ hθ, giverF_scale]
  unfold BeatsN
  set x := heirF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ')) - heirF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ))
  set y := giverF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ')) - giverF 0 1 β ((lam - 1) / (β * θ)) (β * (θ * τ))
  have sN : ∑ i ∈ F, (neg (heirK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ' -
        heirK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ) +
      neg (giverK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ' -
        giverK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ)) =
      (∑ i ∈ F, k i) * (neg x + neg y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eh i hi, eg i hi, neg_scale (hk i hi), neg_scale (hk i hi)]; ring
  have sP : ∑ i ∈ F, (pos (heirK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ' -
        heirK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ) +
      pos (giverK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ' -
        giverK (A i) (k i) (∑ j ∈ F, k j) (k i / ∑ j ∈ F, k j) β θ lam τ)) =
      (∑ i ∈ F, k i) * (pos x + pos y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eh i hi, eg i hi, pos_scale (hk i hi), pos_scale (hk i hi)]; ring
  rw [sN, sP]
  nlinarith [mul_lt_mul_of_pos_left hu hK]

theorem below_band_beaten_prop {β θ lam τ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam)
    (hk : ∀ i ∈ F, 0 ≤ k i) (hK : 0 < ∑ i ∈ F, k i)
    (hE : 0 < gm β ((lam - 1) / (β * θ)) (β * (θ * τ)) + lam * hm β ((lam - 1) / (β * θ)) (β * (θ * τ))) :
    ∃ τ', BeatsN F A k (fun i => k i / ∑ j ∈ F, k j) (∑ j ∈ F, k j) β θ lam τ τ' := by
  obtain ⟨v', hv'⟩ := belowF_beaten (A := 0) one_pos (by linarith) (div_nonneg (by linarith) (by positivity))
    hβ.le hE
  have hbt : β * θ ≠ 0 := (mul_pos hβ hθ).ne'
  refine ⟨v' / (β * θ), beatsN_of_unit F A k hβ.ne' hθ.ne' (by linarith) hk hK ?_⟩
  have : β * (θ * (v' / (β * θ))) = v' := by field_simp
  rw [this]; exact hv'

theorem above_band_beaten_prop {β θ lam τ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam)
    (hk : ∀ i ∈ F, 0 ≤ k i) (hK : 0 < ∑ i ∈ F, k i)
    (hF : hm β ((lam - 1) / (β * θ)) (β * (θ * τ)) + lam * gm β ((lam - 1) / (β * θ)) (β * (θ * τ)) < 0) :
    ∃ τ', BeatsN F A k (fun i => k i / ∑ j ∈ F, k j) (∑ j ∈ F, k j) β θ lam τ τ' := by
  obtain ⟨v', hv'⟩ := aboveF_beaten (A := 0) one_pos (by linarith) (div_nonneg (by linarith) (by positivity))
    hβ.le hF
  have hbt : β * θ ≠ 0 := (mul_pos hβ hθ).ne'
  refine ⟨v' / (β * θ), beatsN_of_unit F A k hβ.ne' hθ.ne' (by linarith) hk hK ?_⟩
  have : β * (θ * (v' / (β * θ))) = v' := by field_simp
  rw [this]; exact hv'

end BandUnlike

section LowerUnlike

open Lex.BequestFinite

variable {ι : Type*} (F : Finset ι) (A k cg ch : ι → ℝ)

theorem sum_heirE {θ Ab kb β σ τ : ℝ} (hA : (F.card : ℝ) * Ab = ∑ i ∈ F, A i)
    (hk : (F.card : ℝ) * kb = ∑ i ∈ F, k i) :
    ∑ i ∈ F, heirE θ (A i) (k i) Ab kb β σ τ = ∑ i ∈ F, A i + β * (1 - θ * τ) * ∑ i ∈ F, k i := by
  unfold heirE
  have e : ∀ i ∈ F, (1 - σ) * A i + σ * Ab + β * (1 - θ * τ) * ((1 - τ) * k i + τ * kb) =
      (1 - σ) * A i + σ * Ab + β * (1 - θ * τ) * (1 - τ) * k i + β * (1 - θ * τ) * τ * kb :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linear_combination σ * hA + β * (1 - θ * τ) * τ * hk

noncomputable def wel (θ Ab kb β σ τ : ℝ) (q : ι × Bool) : ℝ :=
  if q.2 then ch q.1 + heirE θ (A q.1) (k q.1) Ab kb β σ τ else cg q.1 + giverE θ (A q.1) (k q.1) Ab kb β σ τ

theorem sum_pos (f : ι × Bool → ℝ) : ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), f q = ∑ i ∈ F, (f (i, true) + f (i, false)) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]

theorem total_eq {θ Ab kb β σ τ : ℝ} (hA : (F.card : ℝ) * Ab = ∑ i ∈ F, A i)
    (hk : (F.card : ℝ) * kb = ∑ i ∈ F, k i) :
    ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), wel A k cg ch θ Ab kb β σ τ q =
      ∑ i ∈ F, (cg i + ch i) + (1 + β) * (∑ i ∈ F, A i + β * (1 - θ * τ) * ∑ i ∈ F, k i) -
        β ^ 2 * (1 - θ * τ) ^ 2 * (∑ i ∈ F, k i) / 2 := by
  rw [sum_pos]
  simp only [wel, ite_true, Bool.false_eq_true, ite_false]
  unfold giverE
  have e : ∀ i ∈ F, ch i + heirE θ (A i) (k i) Ab kb β σ τ +
      (cg i + (β * heirE θ (A i) (k i) Ab kb β σ τ - β ^ 2 * (1 - θ * τ) ^ 2 * k i / 2)) =
      (cg i + ch i) + (1 + β) * heirE θ (A i) (k i) Ab kb β σ τ - β ^ 2 * (1 - θ * τ) ^ 2 / 2 * k i :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_heirE F A k hA hk]
  ring

theorem total_lt_below {θ Ab kb β σ σ' τ t : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hK : 0 < ∑ i ∈ F, k i)
    (hA : (F.card : ℝ) * Ab = ∑ i ∈ F, A i) (hk : (F.card : ℝ) * kb = ∑ i ∈ F, k i)
    (hτt : τ < t) (ht : β * (θ * t) ≤ -1) :
    ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), wel A k cg ch θ Ab kb β σ τ q <
      ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), wel A k cg ch θ Ab kb β σ' t q := by
  rw [total_eq F A k cg ch hA hk, total_eq F A k cg ch hA hk]
  have hab : θ * τ < θ * t := mul_lt_mul_of_pos_left hτt hθ
  have e : ∑ i ∈ F, (cg i + ch i) + (1 + β) * (∑ i ∈ F, A i + β * (1 - θ * t) * ∑ i ∈ F, k i) -
        β ^ 2 * (1 - θ * t) ^ 2 * (∑ i ∈ F, k i) / 2 -
      (∑ i ∈ F, (cg i + ch i) + (1 + β) * (∑ i ∈ F, A i + β * (1 - θ * τ) * ∑ i ∈ F, k i) -
        β ^ 2 * (1 - θ * τ) ^ 2 * (∑ i ∈ F, k i) / 2) =
      β * (∑ i ∈ F, k i) * (θ * t - θ * τ) * (-1 - β * (θ * τ + θ * t) / 2) := by ring
  have h1 : 0 < -1 - β * (θ * τ + θ * t) / 2 := by nlinarith [mul_lt_mul_of_pos_left hab hβ]
  have := mul_pos (mul_pos (mul_pos hβ hK) (by linarith : (0 : ℝ) < θ * t - θ * τ)) h1
  linarith

theorem lower_end_unlike {φ : ℝ → ℝ} (hφ : Chooser φ) {θ Ab kb β σ σ' τ t : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hK : 0 < ∑ i ∈ F, k i) (hA : (F.card : ℝ) * Ab = ∑ i ∈ F, A i) (hk : (F.card : ℝ) * kb = ∑ i ∈ F, k i)
    (hτt : τ < t) (ht : β * (θ * t) ≤ -1)
    (hsep : ∀ q ∈ F ×ˢ (Finset.univ : Finset Bool), ∀ q' ∈ F ×ˢ (Finset.univ : Finset Bool),
      wel A k cg ch θ Ab kb β σ' t q < wel A k cg ch θ Ab kb β σ τ q →
      wel A k cg ch θ Ab kb β σ τ q' < wel A k cg ch θ Ab kb β σ' t q' →
      wel A k cg ch θ Ab kb β σ' t q' ≤ wel A k cg ch θ Ab kb β σ' t q) :
    ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), φ (wel A k cg ch θ Ab kb β σ τ q) ≤
      ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), φ (wel A k cg ch θ Ab kb β σ' t q) := by
  have h := Chooser.sum_chooser_le_of_noCross (S := F ×ˢ (Finset.univ : Finset Bool)) (w := fun _ => (1 : ℝ))
    (x := wel A k cg ch θ Ab kb β σ' t) (y := wel A k cg ch θ Ab kb β σ τ) (fun _ _ => zero_le_one) hsep
    (by simp only [one_mul]; exact (total_lt_below F A k cg ch hθ hβ hK hA hk hτt ht).le) hφ
  simpa only [one_mul] using h

end LowerUnlike

section Tagging

theorem screen_low_le {cL cH yL yH : ℝ} (hIC : cL - yL ^ 2 / 2 ≤ cH - yH ^ 2 / 2) (hB : cL + cH ≤ yL + yH) :
    cL - yL ^ 2 ≤ 1 / 3 := by
  nlinarith [sq_nonneg (yH - 1), sq_nonneg (yL - 1 / 3)]

theorem tagged : (5 / 8 : ℝ) - (1 / 2) ^ 2 = 3 / 8 ∧ (7 / 8 : ℝ) - 1 ^ 2 / 2 = 3 / 8 ∧
    (5 / 8 : ℝ) + 7 / 8 = 1 / 2 + 1 := by norm_num

theorem tagged_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {cL cH yL yH : ℝ} (hB : cL + cH ≤ yL + yH) :
    φ (cL - yL ^ 2) + φ (cH - yH ^ 2 / 2) ≤ φ (3 / 8) + φ (3 / 8) := by
  have hj := Chooser.jensen2 hφ (p := 1 / 2) (a := cL - yL ^ 2) (b := cH - yH ^ 2 / 2) (by norm_num) (by norm_num)
  have hm : φ (1 / 2 * (cL - yL ^ 2) + (1 - 1 / 2) * (cH - yH ^ 2 / 2)) ≤ φ (3 / 8) :=
    hφ.1 (by nlinarith [sq_nonneg (yL - 1 / 2), sq_nonneg (yH - 1)])
  linarith

theorem tagged_maximin {cL cH yL yH : ℝ} (hIC : cL - yL ^ 2 / 2 ≤ cH - yH ^ 2 / 2) (hB : cL + cH ≤ yL + yH) :
    min (cL - yL ^ 2) (cH - yH ^ 2 / 2) < min (3 / 8) (3 / 8) := by
  rw [min_self]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith [screen_low_le hIC hB])

end Tagging

end Lex.NydMxiTax
