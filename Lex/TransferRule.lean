import Lex.ClampedLeveling
import Lex.ExchangeMoves
import Lex.MinCascade
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact

namespace Lex.TransferRule

open Finset Contract FiniteLots ClampedLeveling MinCascade

variable {ι : Type*} {P : Finset ι} {w lo hi x y z : ι → ℝ} {S L θ k M δ : ℝ} {i j : ι}

def Open (P : Finset ι) (w lo hi x : ι → ℝ) : Prop := ∃ i ∈ P, ∃ j ∈ P, lo i < x i ∧ x j < hi j ∧ w i ≤ w j ∧ x j < x i

def Left (P : Finset ι) (w lo hi : ι → ℝ) (S : ℝ) : Set (ι → ℝ) := {x | Within P lo hi S x ∧ ¬ ∃ y, Within P lo hi S y ∧ Sup P w y x}

theorem left_iff (hw : ∀ i ∈ P, 0 < w i) : x ∈ Left P w lo hi S ↔ Within P lo hi S x ∧ ¬ Open P w lo hi x :=
  ⟨fun h => ⟨h.1, (division_undominated_iff hw h.1).1 h.2⟩, fun h => ⟨h.1, (division_undominated_iff hw h.1).2 h.2⟩⟩

def pain (θ : ℝ) (x : ι → ℝ) (i : ι) : ℝ := min (x i) θ - θ

open Classical in

noncomputable def move (x : ι → ℝ) (i j : ι) (δ : ℝ) (a : ι) : ℝ := if a = i then x i - δ else if a = j then x j + δ else x a

theorem move_from : move x i j δ i = x i - δ := by simp [move]
theorem move_to (h : j ≠ i) : move x i j δ j = x j + δ := by simp [move, h]
theorem move_else {a : ι} (h1 : a ≠ i) (h2 : a ≠ j) : move x i j δ a = x a := by simp [move, h1, h2]

theorem move_sum (hi : i ∈ P) (hj : j ∈ P) (hne : j ≠ i) (w : ι → ℝ) (g : ℝ → ℝ) :
    ∑ a ∈ P, w a * g (move x i j δ a) = ∑ a ∈ P, w a * g (x a) + (w i * (g (x i - δ) - g (x i)) + w j * (g (x j + δ) - g (x j))) := by
  have h := sum_eq_add_of_mem (s := P) (f := fun a => w a * g (move x i j δ a) - w a * g (x a)) i j hi hj hne.symm fun c _ hc => by rw [move_else hc.1 hc.2, sub_self]
  rw [sum_sub_distrib, move_from, move_to hne] at h
  linarith

theorem move_within (hx : Within P lo hi S x) (hi' : i ∈ P) (hj : j ∈ P) (hne : j ≠ i) (h0 : 0 ≤ δ) (h1 : δ ≤ x i - lo i) (h2 : δ ≤ hi j - x j) : Within P lo hi S (move x i j δ) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · by_cases hai : a = i
    · subst hai; rw [move_from]; have := hx.1 a ha; constructor <;> linarith
    · by_cases haj : a = j
      · subst haj; rw [move_to hne]; have := hx.1 a ha; constructor <;> linarith
      · rw [move_else hai haj]; exact hx.1 a ha
  · have h := move_sum (x := x) (δ := δ) hi' hj hne (fun _ => 1) id
    simp only [one_mul, id] at h
    rw [h, hx.2]; ring

theorem move_up (hw : ∀ i ∈ P, 0 < w i) (hi' : i ∈ P) (hj : j ∈ P) (hij : w i ≤ w j) (h0 : 0 < δ) (h : 2 * δ ≤ x i - x j) :
    Weak P w (move x i j δ) x ∧ ∑ a ∈ P, w a * -Real.exp (-x a) < ∑ a ∈ P, w a * -Real.exp (-move x i j δ a) := by
  have hne : j ≠ i := fun e => by subst e; linarith
  constructor
  · refine ExchangeMoves.exchange_weak (fun a ha => (hw a ha).le) (fun a _ b _ h1 h2 => ?_) ?_
    · have ha : a = j := by
        by_contra hc
        by_cases hai : a = i
        · subst hai; rw [move_from] at h1; linarith
        · rw [move_else hai hc] at h1; exact lt_irrefl _ h1
      have hb : b = i := by
        by_contra hc
        by_cases hbj : b = j
        · subst hbj; rw [move_to hne] at h2; linarith
        · rw [move_else hc hbj] at h2; exact lt_irrefl _ h2
      subst ha; subst hb
      rw [move_from, move_to hne]; constructor <;> linarith
    · have h1 := move_sum (x := x) (δ := δ) hi' hj hne w id
      simp only [id] at h1
      rw [h1]; nlinarith
  · rw [move_sum (x := x) (δ := δ) hi' hj hne w fun t => -Real.exp (-t)]
    have e1 : Real.exp (-(x i - δ)) = Real.exp δ * Real.exp (-x i) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-x j) = Real.exp δ * Real.exp (-(x j + δ)) := by rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-x i) < Real.exp (-(x j + δ)) := Real.exp_lt_exp.2 (by linarith)
    have h2 : 1 < Real.exp δ := Real.one_lt_exp_iff.2 h0
    have h3 := hw i hi'
    have h4 := Real.exp_pos (-x i)
    rw [e1, e2]
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h1), mul_pos h3 (mul_pos (sub_pos.2 h2) (sub_pos.2 h1)), mul_nonneg (sub_nonneg.2 hij) (mul_pos (sub_pos.2 h2) (Real.exp_pos (-(x j + δ)))).le]

theorem exists_left_above (hw : ∀ i ∈ P, 0 < w i) (hx : Within P lo hi S x) : ∃ z ∈ Left P w lo hi S, Weak P w z x := by
  classical
  set K : Set (ι → ℝ) := {z | (∀ a, a ∉ P → z a = x a) ∧ (∀ a, a ∈ P → lo a ≤ z a ∧ z a ≤ hi a) ∧ ∑ a ∈ P, z a = S ∧ ∀ k : ℝ, ∑ a ∈ P, w a * min (x a) k ≤ ∑ a ∈ P, w a * min (z a) k} with hK
  have hclosed : IsClosed K := by
    refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (continuous_apply a) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun _ => IsClosed.and (isClosed_le continuous_const (continuous_apply a)) (isClosed_le (continuous_apply a) continuous_const)
    · exact isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_finsetSum _ fun a _ => continuous_const.mul ((continuous_apply a).min continuous_const))
  have hcomp : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun a => isCompact_Icc (a := if a ∈ P then lo a else x a) (b := if a ∈ P then hi a else x a)) hclosed fun z hz a _ => ?_
    by_cases ha : a ∈ P
    · simp only [ha, ite_true]; exact hz.2.1 a ha
    · simp only [ha, ite_false]; rw [hz.1 a ha]; exact ⟨le_rfl, le_rfl⟩
  have hcont : Continuous fun z : ι → ℝ => ∑ a ∈ P, w a * -Real.exp (-z a) :=
    continuous_finsetSum _ fun a _ => continuous_const.mul (Real.continuous_exp.comp (continuous_apply a).neg).neg
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn ⟨x, fun _ _ => rfl, hx.1, hx.2, fun _ => le_rfl⟩ hcont.continuousOn
  have hzW : Within P lo hi S z := ⟨hz.2.1, hz.2.2.1⟩
  refine ⟨z, (left_iff hw).2 ⟨hzW, ?_⟩, weak_iff_caps.2 hz.2.2.2⟩
  rintro ⟨i, hi', j, hj, h1, h2, h3, h4⟩
  set δ := min ((z i - z j) / 2) (min (z i - lo i) (hi j - z j)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hd1 : δ ≤ (z i - z j) / 2 := min_le_left _ _
  have hd2 : δ ≤ z i - lo i := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ ≤ hi j - z j := (min_le_right _ _).trans (min_le_right _ _)
  have hne : j ≠ i := fun e => by subst e; exact lt_irrefl _ h4
  obtain ⟨hW, hlt⟩ := move_up hw hi' hj h3 hδ0 (by linarith : 2 * δ ≤ z i - z j)
  have hmem : move z i j δ ∈ K := by
    have hm := move_within hzW hi' hj hne hδ0.le hd2 hd3
    refine ⟨fun a ha => ?_, hm.1, hm.2, fun k => (hz.2.2.2 k).trans (weak_iff_caps.1 hW k)⟩
    rw [move_else (by rintro rfl; exact ha hi') (by rintro rfl; exact ha hj)]; exact hz.1 a ha
  exact absurd (hmax hmem) (not_le.2 hlt)

def nearest (L : ℝ) (lo hi : ι → ℝ) (i : ι) : ℝ := clamp L (lo i) (hi i)

theorem nearest_within (hlh : ∀ i ∈ P, lo i ≤ hi i) (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) : Within P lo hi S (nearest L lo hi) :=
  ⟨fun i hi' => ⟨le_max_left _ _, max_le (hlh i hi') (min_le_left _ _)⟩, hS⟩

theorem nearest_left (hw : ∀ i ∈ P, 0 < w i) (hlh : ∀ i ∈ P, lo i ≤ hi i) (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) : nearest L lo hi ∈ Left P w lo hi S := by
  refine (left_iff hw).2 ⟨nearest_within hlh hS, ?_⟩
  rintro ⟨i, _, j, _, h1, h2, -, h4⟩
  unfold nearest clamp at h1 h2 h4
  have h5 : max (lo i) (min (hi i) L) ≤ L := by
    rcases max_cases (lo i) (min (hi i) L) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h1; exact absurd h1 (lt_irrefl _)
    · rw [e]; exact min_le_right _ _
  have h6 : L ≤ max (lo j) (min (hi j) L) := by
    rcases min_cases (hi j) L with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h2; exact absurd (h2.trans_le' (le_max_right _ _)) (lt_irrefl _)
    · rw [e]; exact le_max_right _ _
  linarith

theorem nearest_floor (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) (hx : Within P lo hi S x) (h : ∀ i ∈ P, k ≤ x i) : ∀ i ∈ P, k ≤ nearest L lo hi i := fun i hi' => by
  obtain ⟨j, hj, hle⟩ := clamp_lowest (P := P) (w := fun _ => 1) (L := L) (fun _ _ => one_pos) (fun i hi => (hx.1 i hi).1) (fun i hi => (hx.1 i hi).2) (by simp only [one_mul]; rw [hS, hx.2]) hi'
  exact (h j hj).trans hle

theorem nearest_suffering (hw : ∀ i ∈ P, 0 < w i) (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) (hx : Within P lo hi S x) : ¬ Sup P w (pain θ x) (pain θ (nearest L lo hi)) := by
  intro hsup
  have cap : ∀ k ≤ L, ∀ i ∈ P, min (x i) k ≤ min (nearest L lo hi i) k := fun k hk i hi' => min_le_min_clamp (hx.1 i hi').2 hk
  rcases le_total θ L with h | h
  · obtain ⟨-, φ, hφ, hlt⟩ := hsup
    refine absurd hlt (not_lt.2 (sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hw i hi').le))
    exact sub_le_sub_right (cap θ h i hi') θ
  · have h1 := weak_iff_caps.1 hsup.1 (L - θ)
    have e : ∀ v : ι → ℝ, ∀ i, min (pain θ v i) (L - θ) = min (v i) L - θ := fun v i => by
      unfold pain; rw [min_sub_sub_right, min_assoc, min_eq_right h]
    simp only [e] at h1
    have hi_eq : ∀ i ∈ P, min (x i) L = min (nearest L lo hi i) L := by
      have h2 : ∀ i ∈ P, w i * (min (x i) L - θ) ≤ w i * (min (nearest L lo hi i) L - θ) := fun i hi' => mul_le_mul_of_nonneg_left (sub_le_sub_right (cap L le_rfl i hi') θ) (hw i hi').le
      have h3 := (sum_eq_sum_iff_of_le h2).1 (le_antisymm (sum_le_sum h2) h1)
      intro i hi'
      have := mul_left_cancel₀ (hw i hi').ne' (h3 i hi')
      linarith
    have hle : ∀ i ∈ P, nearest L lo hi i ≤ x i := fun i hi' => by
      have h2 := hi_eq i hi'
      rcases lt_or_ge (nearest L lo hi i) L with h3 | h3
      · rw [min_eq_left h3.le] at h2
        exact h2 ▸ min_le_left _ _
      · rw [min_eq_right h3] at h2
        have h4 : L ≤ x i := min_eq_right_iff.1 h2
        rcases le_total (nearest L lo hi i) L with h5 | h5
        · exact h5.trans h4
        · unfold nearest clamp at h5 ⊢
          rcases max_cases (lo i) (min (hi i) L) with ⟨e', _⟩ | ⟨e', _⟩
          · rw [e']; exact (hx.1 i hi').1
          · rw [e']; exact (min_le_right _ _).trans h4
    have heq := (sum_eq_sum_iff_of_le hle).1 (by unfold nearest; rw [hS, hx.2])
    obtain ⟨-, φ, -, hlt⟩ := hsup
    refine absurd hlt (not_lt.2 (le_of_eq (sum_congr rfl fun i hi' => ?_)))
    unfold pain; rw [heq i hi']

def Across (P : Finset ι) (lo hi : ι → ℝ) (θ : ℝ) (x : ι → ℝ) : Prop := ∃ i ∈ P, ∃ j ∈ P, lo i < x i ∧ θ < x i ∧ x j < hi j ∧ x j < θ

theorem pain_cap (a k : ℝ) : min (min a θ - θ) k = min a (min θ (k + θ)) - θ := by
  rw [← min_assoc, ← min_sub_sub_right (min a θ) (k + θ) θ, add_sub_cancel_right]

theorem pain_weak (h : Weak P w y x) : Weak P w (pain θ y) (pain θ x) := weak_iff_caps.2 fun k => by
  have h1 := weak_iff_caps.1 h (min θ (k + θ))
  simp only [pain, pain_cap, mul_sub, sum_sub_distrib]
  linarith

theorem le_of_weak (hw : ∀ i ∈ P, 0 < w i) (hx : Within P lo hi S x) (hno : ¬ Open P w lo hi x) (hy : ∀ i ∈ P, lo i ≤ y i ∧ y i ≤ hi i) (hs : ∑ i ∈ P, y i ≤ S) (h : Weak P w y x) : ∀ i ∈ P, y i ≤ x i := by
  set D := ∑ i ∈ P, (max (y i) (x i) - y i) with hD
  have h0 : ∀ i ∈ P, 0 ≤ max (y i) (x i) - y i := fun i _ => sub_nonneg.2 (le_max_left _ _)
  have hD0 : 0 ≤ D := sum_nonneg h0
  have hSD : S - ∑ i ∈ P, y i ≤ D := by
    rw [← hx.2, ← sum_sub_distrib]; exact sum_le_sum fun i _ => sub_le_sub_right (le_max_right _ _) _
  set s := (S - ∑ i ∈ P, y i) / D with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hD0
  have hs1 : s ≤ 1 := div_le_one_of_le₀ hSD hD0
  have hsD : s * D = S - ∑ i ∈ P, y i := by
    rcases hD0.eq_or_lt with e | e
    · rw [← e, mul_zero]; linarith
    · exact div_mul_cancel₀ _ e.ne'
  have hge : ∀ i ∈ P, y i ≤ y i + s * (max (y i) (x i) - y i) := fun i hi' => le_add_of_nonneg_right (mul_nonneg hs0 (h0 i hi'))
  have hz : Within P lo hi S fun i => y i + s * (max (y i) (x i) - y i) := by
    refine ⟨fun i hi' => ⟨(hy i hi').1.trans (hge i hi'), ?_⟩, ?_⟩
    · have h2 := mul_le_mul_of_nonneg_right hs1 (h0 i hi')
      have h3 : max (y i) (x i) ≤ hi i := max_le (hy i hi').2 (hx.1 i hi').2
      linarith
    · rw [sum_add_distrib, ← mul_sum, ← hD, hsD]; ring
  have hW : Weak P w (fun i => y i + s * (max (y i) (x i) - y i)) x := fun φ hφ =>
    (h φ hφ).trans (sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hφ.1 (hge i hi')) (hw i hi').le)
  intro i hi'
  by_contra hc
  refine division_kept hw hx hno hz ⟨i, hi', fun e => hc ?_⟩ hW
  have := hge i hi'
  linarith

theorem not_sup_of_le (hw : ∀ i ∈ P, 0 < w i) (h : ∀ i ∈ P, y i ≤ x i) : ¬ Sup P w y x := by
  rintro ⟨-, φ, hφ, hlt⟩
  exact absurd hlt (not_lt.2 (sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hφ.1 (h i hi')) (hw i hi').le))

theorem no_better (hw : ∀ i ∈ P, 0 < w i) (hx : x ∈ Left P w lo hi S) (h : ¬ Across P lo hi θ x) (hz : Within P lo hi S z) : ¬ Sup P w (pain θ z) (pain θ x) := by
  obtain ⟨hxW, hno⟩ := (left_iff hw).1 hx
  by_cases hB : ∃ j ∈ P, x j < hi j ∧ x j < θ
  ·
    obtain ⟨j, hj, hj1, hj2⟩ := hB
    have hA : ∀ i ∈ P, θ < x i → x i = lo i := fun i hi' h1 => by
      by_contra hc
      exact h ⟨i, hi', j, hj, lt_of_le_of_ne (hxW.1 i hi').1 (Ne.symm hc), h1, hj1, hj2⟩
    intro hsup
    classical
    set v : ι → ℝ := fun i => if x i ≤ θ then min (z i) θ else x i with hv
    have hvz : ∀ i ∈ P, v i ≤ z i := fun i hi' => by
      by_cases hc : x i ≤ θ
      · simp only [hv, hc, ite_true]; exact min_le_left _ _
      · simp only [hv, hc, ite_false]; rw [hA i hi' (not_le.1 hc)]; exact (hz.1 i hi').1
    have hvW : Weak P w v x := weak_iff_caps.2 fun k => by
      have h1 := weak_iff_caps.1 hsup.1 (k - θ)
      have e : ∀ i ∈ P, w i * min (v i) k - w i * min (x i) k = w i * min (pain θ z i) (k - θ) - w i * min (pain θ x i) (k - θ) := fun i hi' => by
        simp only [pain, min_sub_sub_right]
        by_cases hc : x i ≤ θ
        · simp only [hv, hc, ite_true, min_eq_left hc]; ring
        · have h2 : θ ≤ z i := by have := (hz.1 i hi').1; rw [← hA i hi' (not_le.1 hc)] at this; linarith [not_le.1 hc]
          simp only [hv, hc, ite_false, min_eq_right (not_le.1 hc).le, min_eq_right h2]; ring
      have h3 := sum_congr rfl e
      rw [sum_sub_distrib, sum_sub_distrib] at h3
      linarith
    have hle := le_of_weak hw hxW hno (fun i hi' => ⟨?_, (hvz i hi').trans (hz.1 i hi').2⟩) ((sum_le_sum hvz).trans_eq hz.2) hvW
    · refine not_sup_of_le hw (fun i hi' => ?_) hsup
      have h1 := hle i hi'
      unfold pain
      by_cases hc : x i ≤ θ
      · simp only [hv, hc, ite_true] at h1
        rw [min_eq_left hc]; linarith
      · rw [min_eq_right (not_le.1 hc).le]; exact sub_le_sub_right (min_le_right _ _) _
    · by_cases hc : x i ≤ θ
      · simp only [hv, hc, ite_true]; exact le_min (hz.1 i hi').1 ((hxW.1 i hi').1.trans hc)
      · simp only [hv, hc, ite_false]; exact (hxW.1 i hi').1
  ·
    refine not_sup_of_le hw fun i hi' => sub_le_sub_right ?_ θ
    rcases lt_or_ge (x i) θ with h1 | h1
    · have h2 : hi i ≤ x i := by by_contra hc; exact hB ⟨i, hi', not_le.1 hc, h1⟩
      exact min_le_min_right θ ((hz.1 i hi').2.trans h2)
    · rw [min_eq_right h1]; exact min_le_right _ _

theorem better (hw : ∀ i ∈ P, 0 < w i) (hx : x ∈ Left P w lo hi S) (h : Across P lo hi θ x) : ∃ z ∈ Left P w lo hi S, Sup P w (pain θ z) (pain θ x) := by
  obtain ⟨i, hi', j, hj, h1, h2, h3, h4⟩ := h
  have hne : j ≠ i := fun e => by subst e; linarith
  obtain ⟨δ, hδ0, d1, d2, d3, d4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ x i - lo i ∧ δ ≤ x i - θ ∧ δ ≤ hi j - x j ∧ δ ≤ θ - x j :=
    ⟨min (min (x i - lo i) (x i - θ)) (min (hi j - x j) (θ - x j)), lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨z, hz, hW⟩ := exists_left_above hw (move_within hx.1 hi' hj hne hδ0.le d1 d3)
  refine ⟨z, hz, ?_⟩
  have hle : ∀ a ∈ P, pain θ x a ≤ pain θ (move x i j δ) a := fun a _ => sub_le_sub_right (by
    by_cases hai : a = i
    · subst hai; rw [move_from, min_eq_right h2.le, min_eq_right (by linarith)]
    · by_cases haj : a = j
      · subst haj; rw [move_to hne]; exact min_le_min_right θ (by linarith)
      · rw [move_else hai haj]) θ
  have hlt : pain θ x j < pain θ (move x i j δ) j := by
    unfold pain; rw [move_to hne, min_eq_left h4.le, min_eq_left (by linarith)]; linarith
  have h5 := sup_of_le (fun a ha => (hw a ha).le) hle hj (hw j hj) hlt
  have h6 : Weak P w (pain θ z) (pain θ (move x i j δ)) := pain_weak hW
  obtain ⟨h7, φ, hφ, h8⟩ := h5
  exact ⟨fun ψ hψ => (h7 ψ hψ).trans (h6 ψ hψ), φ, hφ, h8.trans_le (h6 φ hφ)⟩

def Suffering (P : Finset ι) (w lo hi : ι → ℝ) (S θ : ℝ) (x : ι → ℝ) : Prop := ∀ z ∈ Left P w lo hi S, Sup P w (pain θ z) (pain θ x) → Weak P w x z

theorem suffering_iff (hw : ∀ i ∈ P, 0 < w i) (hx : x ∈ Left P w lo hi S) : Suffering P w lo hi S θ x ↔ ¬ Across P lo hi θ x := by
  refine ⟨fun h hA => ?_, fun h z hz hs => absurd hs (no_better hw hx h hz.1)⟩
  obtain ⟨z, hz, hs⟩ := better hw hx hA
  by_cases he : ∃ i ∈ P, x i ≠ z i
  · exact division_kept hw hz.1 ((left_iff hw).1 hz).2 hx.1 he (h z hz hs)
  · push Not at he
    exact not_sup_of_le hw (fun i hi' => by unfold pain; rw [he i hi']) hs

def Meets (P : Finset ι) (M t : ℝ) (x : ι → ℝ) : Prop := (∀ i ∈ P, t ≤ x i) ∧ t ≤ M

def kept (P : Finset ι) (w lo hi : ι → ℝ) (S θ M t : ℝ) : Set (ι → ℝ) := undom [Suffering P w lo hi S θ, fun _ => True, fun _ => True, Meets P M t] (Left P w lo hi S)

variable {t : ℝ}

theorem kept_iff (hw : ∀ i ∈ P, 0 < w i) (hlh : ∀ i ∈ P, lo i ≤ hi i) (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) (hx : x ∈ Left P w lo hi S) :
    x ∈ kept P w lo hi S θ M t ↔ ¬ Across P lo hi θ x ∧ (Meets P M t (nearest L lo hi) → Meets P M t x) := by
  have hn := nearest_left hw hlh hS
  have nS : Suffering P w lo hi S θ (nearest L lo hi) := fun z hz hs => absurd hs (nearest_suffering hw hS hz.1)
  have nF : ∀ z, Within P lo hi S z → Meets P M t z → Meets P M t (nearest L lo hi) := fun z hz h => ⟨nearest_floor hS hz h.1, h.2⟩
  constructor
  · rintro ⟨-, hd⟩
    have all : ∀ T ∈ [Suffering P w lo hi S θ, fun _ => True, fun _ => True, Meets P M t], T x → T (nearest L lo hi) := fun T hT hTx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [nS, trivial, trivial, nF x hx.1 hTx]
    constructor
    · intro hA
      exact hd _ hn ⟨all, _, List.mem_cons_self, nS, fun h => (suffering_iff hw hx).1 h hA⟩
    · intro h1
      by_contra h2
      exact hd _ hn ⟨all, Meets P M t, by simp, h1, h2⟩
  · rintro ⟨hA, hF⟩
    refine ⟨hx, fun y hy ⟨_, T, hT, hTy, hnT⟩ => hnT ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [(suffering_iff hw hx).2 hA, trivial, trivial, hF (nF y hy.1 hTy)]

theorem nearest_kept (hw : ∀ i ∈ P, 0 < w i) (hlh : ∀ i ∈ P, lo i ≤ hi i) (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) : nearest L lo hi ∈ kept P w lo hi S θ M t :=
  (kept_iff hw hlh hS (nearest_left hw hlh hS)).2 ⟨(suffering_iff hw (nearest_left hw hlh hS)).1 fun _ hz hs => absurd hs (nearest_suffering hw hS hz.1), id⟩

theorem kept_iff_sustainable {m : ℝ} (hw : ∀ i ∈ P, 0 < w i) (hlh : ∀ i ∈ P, lo i ≤ hi i) (hS : ∑ i ∈ P, clamp L (lo i) (hi i) = S) (hx : x ∈ Left P w lo hi S) (hm : ∀ i ∈ P, m ≤ nearest L lo hi i) :
    x ∈ kept P w lo hi S θ M (min m M) ↔ ¬ Across P lo hi θ x ∧ ((∀ i ∈ P, m ≤ x i) ∨ ∀ i ∈ P, M ≤ x i) := by
  rw [kept_iff hw hlh hS hx]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h _ => ⟨?_, min_le_right _ _⟩⟩
  · have h1 := (h ⟨fun i hi' => (min_le_left _ _).trans (hm i hi'), min_le_right _ _⟩).1
    rcases le_total m M with h2 | h2
    · rw [min_eq_left h2] at h1; exact Or.inl h1
    · rw [min_eq_right h2] at h1; exact Or.inr h1
  · rcases h with h | h
    · exact fun i hi' => (min_le_left _ _).trans (h i hi')
    · exact fun i hi' => (min_le_right _ _).trans (h i hi')

theorem loss_left {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 2) : ![10 + s, 10 - s] ∈ Left univ ![1, 1 / 2] (fun _ => 8) (fun _ => 12) 20 := by
  refine (left_iff (fun i _ => by fin_cases i <;> norm_num)).2 ⟨⟨fun i _ => by fin_cases i <;> constructor <;> simp <;> linarith, by simp [Fin.sum_univ_two]; ring⟩, ?_⟩
  rintro ⟨i, _, j, _, -, -, h4, h5⟩
  fin_cases i <;> fin_cases j
  · exact absurd h5 (lt_irrefl _)
  · norm_num at h4
  · simp at h5; linarith
  · exact absurd h5 (lt_irrefl _)

theorem loss_of_four {s M : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 2) (hθ : θ ≤ 8) :
    (10 ≤ M → (![10 + s, 10 - s] ∈ kept univ ![1, 1 / 2] (fun _ => 8) (fun _ => 12) 20 θ M (min 10 M) ↔ s = 0)) ∧
    ![10 + s, 10 - s] ∈ kept univ ![1, 1 / 2] (fun _ => 8) (fun _ => 12) 20 θ 7 (min 10 7) := by
  have hw : ∀ i ∈ (univ : Finset (Fin 2)), 0 < (![1, 1 / 2] : Fin 2 → ℝ) i := fun i _ => by fin_cases i <;> norm_num
  have hlh : ∀ i ∈ (univ : Finset (Fin 2)), (fun _ => (8 : ℝ)) i ≤ (fun _ => (12 : ℝ)) i := fun _ _ => by norm_num
  have hS : ∑ i ∈ (univ : Finset (Fin 2)), clamp 10 ((fun _ => (8 : ℝ)) i) ((fun _ => (12 : ℝ)) i) = 20 := by norm_num [clamp, Fin.sum_univ_two]
  have hm : ∀ i ∈ (univ : Finset (Fin 2)), (10 : ℝ) ≤ nearest 10 (fun _ => 8) (fun _ => 12) i := fun _ _ => by norm_num [nearest, clamp]
  have hA : ¬ Across univ (fun _ => 8) (fun _ => 12) θ ![10 + s, 10 - s] := by
    rintro ⟨_, _, j, _, _, _, _, h⟩
    fin_cases j <;> simp at h <;> linarith
  refine ⟨fun hM => ?_, ?_⟩
  · rw [kept_iff_sustainable hw hlh hS (loss_left h0 h1) hm]
    refine ⟨fun h => ?_, ?_⟩
    · rcases h.2 with h | h
      · have := h 1 (mem_univ _); simp at this; linarith
      · have := h 1 (mem_univ _); simp at this; linarith
    · rintro rfl
      exact ⟨hA, Or.inl fun i _ => by fin_cases i <;> norm_num⟩
  · rw [kept_iff_sustainable hw hlh hS (loss_left h0 h1) hm]
    exact ⟨hA, Or.inr fun i _ => by fin_cases i <;> simp <;> linarith⟩

theorem rewards {w : Fin 2 → ℝ} {M : ℝ} (hw : ∀ i ∈ (univ : Finset (Fin 2)), 0 < w i) :
    ![10 - 2 + 6, 20 - 6] ∈ kept univ w ![10, 12] ![16, 18] 28 θ M t ∧ ![20 - 2 + 2, 10 - 2] ∈ kept univ w ![20, 2] ![26, 8] 28 θ M t ∧ ![10 - 2 + 2, 12 - 2] ∈ kept univ w ![10, 4] ![16, 10] 20 θ M t := by
  refine ⟨?_, ?_, ?_⟩
  · have h := nearest_kept (P := univ) (L := 14) (lo := ![10, 12]) (hi := ![16, 18]) (S := 28) (θ := θ) (M := M) (t := t) hw (fun i _ => by fin_cases i <;> norm_num) (by norm_num [clamp, Fin.sum_univ_two])
    convert h using 1
    ext i; fin_cases i <;> norm_num [nearest, clamp]
  · have h := nearest_kept (P := univ) (L := 20) (lo := ![20, 2]) (hi := ![26, 8]) (S := 28) (θ := θ) (M := M) (t := t) hw (fun i _ => by fin_cases i <;> norm_num) (by norm_num [clamp, Fin.sum_univ_two])
    convert h using 1
    ext i; fin_cases i <;> norm_num [nearest, clamp]
  · have h := nearest_kept (P := univ) (L := 10) (lo := ![10, 4]) (hi := ![16, 10]) (S := 20) (θ := θ) (M := M) (t := t) hw (fun i _ => by fin_cases i <;> norm_num) (by norm_num [clamp, Fin.sum_univ_two])
    convert h using 1
    ext i; fin_cases i <;> norm_num [nearest, clamp]

end Lex.TransferRule
