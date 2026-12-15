import Lex.DerivedCivil
import Lex.StopLoss
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace UnequalShifts

section Clean

variable {ι : Type*}

theorem cut_ge_of_le {x y t : ℝ} (h : y ≤ x) : y - x ≤ min y t - min x t := by
  simp only [min_def]; split_ifs <;> linarith

theorem cut_nonneg_of_le {x y t : ℝ} (h : x ≤ y) : 0 ≤ min y t - min x t := by
  simp only [min_def]; split_ifs <;> linarith

def NoCross (S : Finset ι) (X Y : ι → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Y i < X i → X j < Y j → Y j ≤ Y i

theorem cutoff_ge_of_noCross {S : Finset ι} {w X Y : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hnc : NoCross S X Y) (hsum : ∑ i ∈ S, w i * X i ≤ ∑ i ∈ S, w i * Y i) (t : ℝ) :
    ∑ i ∈ S, w i * min (X i) t ≤ ∑ i ∈ S, w i * min (Y i) t :=
  Chooser.sum_chooser_le_of_noCross (x := Y) (y := X) hw hnc hsum (chooser_min t)

theorem exists_cutoff_above (S : Finset ι) (X Y : ι → ℝ) : ∃ t, ∀ i ∈ S, X i ≤ t ∧ Y i ≤ t := by
  refine ⟨∑ i ∈ S, (|X i| + |Y i|), fun i hi => ?_⟩
  have h := Finset.single_le_sum (f := fun i => |X i| + |Y i|) (fun j _ => by positivity) hi
  exact ⟨by linarith [le_abs_self (X i), abs_nonneg (Y i)], by linarith [le_abs_self (Y i), abs_nonneg (X i)]⟩

theorem sum_le_of_cutoff {S : Finset ι} {w X Y : ι → ℝ}
    (h : ∀ t, ∑ i ∈ S, w i * min (X i) t ≤ ∑ i ∈ S, w i * min (Y i) t) :
    ∑ i ∈ S, w i * X i ≤ ∑ i ∈ S, w i * Y i := by
  obtain ⟨t, ht⟩ := exists_cutoff_above S X Y
  have e1 : ∑ i ∈ S, w i * min (X i) t = ∑ i ∈ S, w i * X i :=
    Finset.sum_congr rfl fun i hi => by rw [min_eq_left (ht i hi).1]
  have e2 : ∑ i ∈ S, w i * min (Y i) t = ∑ i ∈ S, w i * Y i :=
    Finset.sum_congr rfl fun i hi => by rw [min_eq_left (ht i hi).2]
  rw [← e1, ← e2]
  exact h t

theorem cutoff_iff_of_noCross {S : Finset ι} {w X Y : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hnc : NoCross S X Y) :
    (∀ t, ∑ i ∈ S, w i * min (X i) t ≤ ∑ i ∈ S, w i * min (Y i) t) ↔
      ∑ i ∈ S, w i * X i ≤ ∑ i ∈ S, w i * Y i :=
  ⟨sum_le_of_cutoff, fun h t => cutoff_ge_of_noCross hw hnc h t⟩

theorem exists_cutoff_lt_of_noCross {S : Finset ι} {w X Y : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hnc : NoCross S X Y) {g : ι} (hg : g ∈ S) (hgain : X g < Y g) (hwg : 0 < w g) :
    ∃ t, ∑ i ∈ S, w i * min (X i) t < ∑ i ∈ S, w i * min (Y i) t :=
  ⟨Y g, Chooser.sum_cautious_lt_of_noCross (x := Y) (y := X) hw hnc hg hwg hgain⟩

theorem cutoff_gt_of_low_loser {S : Finset ι} {w X Y : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) {h : ι} (hh : h ∈ S)
    (hloss : Y h < X h) (hwh : 0 < w h) (hlow : ∀ j ∈ S, X j < Y j → X h ≤ X j) :
    ∑ i ∈ S, w i * min (Y i) (X h) < ∑ i ∈ S, w i * min (X i) (X h) := by
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ S, 0 ≤ w j * min (X j) (X h) - w j * min (Y j) (X h) := by
    intro j hj
    rw [← mul_sub]
    refine mul_nonneg (hw j hj) ?_
    rcases lt_or_ge (X j) (Y j) with hg | hge
    · have := hlow j hj hg
      rw [min_eq_right this, min_eq_right (by linarith), sub_self]
    · exact cut_nonneg_of_le hge
  have hgt : 0 < w h * min (X h) (X h) - w h * min (Y h) (X h) := by
    rw [← mul_sub, min_self, min_eq_left hloss.le]
    exact mul_pos hwh (by linarith)
  exact lt_of_lt_of_le hgt (Finset.single_le_sum hterm hh)

end Clean

section Contract

variable {W : World} {C : Contract W}

def NoCrossing (C : Contract W) (G : Finset W.Being) (lN lP : C.Law) : Prop :=
  NoCross (G ×ˢ C.states) (fun x => C.welfare lN x.2 x.1) (fun x => C.welfare lP x.2 x.1)

theorem weight_nonneg (x : W.Being × C.State) : 0 ≤ C.chance x.1 * C.prob x.2 :=
  mul_nonneg (C.chance_pos _).le (C.prob_pos _).le

theorem weight_pos (x : W.Being × C.State) : 0 < C.chance x.1 * C.prob x.2 :=
  mul_pos (C.chance_pos _) (C.prob_pos _)

theorem gsum_id_eq (G : Finset W.Being) (l : C.Law) :
    Contract.gsum C G id l = ∑ x ∈ G ×ˢ C.states, C.chance x.1 * C.prob x.2 * C.welfare l x.2 x.1 := by
  rw [DerivedCivil.gsum_eq_product]
  rfl

theorem prefers_iff_cutoffs {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) :
    C.Prefers lP lN ↔ ∀ t, ∑ x ∈ G ×ˢ C.states, C.chance x.1 * C.prob x.2 * min (C.welfare lN x.2 x.1) t ≤
      ∑ x ∈ G ×ˢ C.states, C.chance x.1 * C.prob x.2 * min (C.welfare lP x.2 x.1) t := by
  rw [General.prefers_iff_cutoffs G hout]
  simp only [General.gsum_eq_product]

theorem prefers_iff_noCrossing {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : NoCrossing C G lN lP) :
    C.Prefers lP lN ↔ Contract.gsum C G id lN ≤ Contract.gsum C G id lP :=
  General.prefers_iff_noCrossing G hout hnc

theorem superior_of_noCrossing {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : NoCrossing C G lN lP)
    (hsum : Contract.gsum C G id lN ≤ Contract.gsum C G id lP) {g : W.Being} (hg : g ∈ G) {s : C.State}
    (hgain : C.welfare lN s g < C.welfare lP s g) : C.Superior lP lN :=
  General.superior_of_noCrossing G hout hnc hsum hg hgain

theorem not_prefers_of_gsum_lt {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b)
    (hsum : Contract.gsum C G id lP < Contract.gsum C G id lN) : ¬ C.Prefers lP lN := by
  intro h
  rw [prefers_iff_cutoffs G hout] at h
  have := sum_le_of_cutoff h
  rw [gsum_id_eq, gsum_id_eq] at hsum
  linarith

theorem split_of_noCrossing {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : NoCrossing C G lN lP)
    (hsum : Contract.gsum C G id lP < Contract.gsum C G id lN) {g : W.Being} (hg : g ∈ G) {s : C.State}
    (hgain : C.welfare lN s g < C.welfare lP s g) : ¬ C.Prefers lP lN ∧ ¬ C.Prefers lN lP := by
  refine ⟨not_prefers_of_gsum_lt G hout hsum, fun h => ?_⟩
  rw [prefers_iff_cutoffs G (fun s b hb => (hout s b hb).symm)] at h
  obtain ⟨t, ht⟩ := exists_cutoff_lt_of_noCross (S := G ×ˢ C.states) (w := fun x => C.chance x.1 * C.prob x.2)
    (X := fun x => C.welfare lN x.2 x.1) (Y := fun x => C.welfare lP x.2 x.1) (fun x _ => weight_nonneg x) hnc
    (g := (g, s)) (Finset.mem_product.2 ⟨hg, C.mem_states s⟩) hgain (weight_pos _)
  have := h t
  linarith

theorem not_superior_self (l : C.Law) : ¬ C.Superior l l := fun ⟨_, _, _, h⟩ => by
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem both_justified_of_split {lN lP : C.Law} (hf : C.feasible = {lP, lN}) (h1 : ¬ C.Prefers lP lN)
    (h2 : ¬ C.Prefers lN lP) : C.Justified lP ∧ C.Justified lN :=
  General.Cascade.both_justified_of_pair (General.Cascade.mem_of_eq_pair_left hf)
    (General.Cascade.mem_of_eq_pair_right hf) (General.Cascade.cover_of_eq_pair hf) (fun hs => h2 hs.1)
    fun hs => h1 hs.1

theorem not_prefers_of_low_loser {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) {h : W.Being} (hh : h ∈ G) {s : C.State}
    (hloss : C.welfare lP s h < C.welfare lN s h)
    (hlow : ∀ b ∈ G, ∀ s', C.welfare lN s' b < C.welfare lP s' b → C.welfare lN s h ≤ C.welfare lN s' b) :
    ¬ C.Prefers lP lN := by
  rw [prefers_iff_cutoffs G hout]
  intro H
  have k := cutoff_gt_of_low_loser (S := G ×ˢ C.states) (w := fun x => C.chance x.1 * C.prob x.2)
    (X := fun x => C.welfare lN x.2 x.1) (Y := fun x => C.welfare lP x.2 x.1) (fun x _ => weight_nonneg x)
    (h := (h, s)) (Finset.mem_product.2 ⟨hh, C.mem_states s⟩) hloss (weight_pos _)
    (fun x hx hg => hlow x.1 (Finset.mem_product.1 hx).1 x.2 hg)
  beta_reduce at k
  have := H (C.welfare lN s h)
  linarith

end Contract

section Means

variable {W : World} {C : Contract W} [DecidableEq W.Being]

theorem pair_cut {A D m t : ℝ} (hm : 0 ≤ m) (h : A - m ≤ D) :
    min (A - m) t + min (D + m) t ≤ min A t + min D t := by
  simp only [min_def]; split_ifs <;> linarith

theorem pair_cut_lt {A D m : ℝ} (hm : 0 < m) (h : A - m < D) :
    min (A - m) D + min (D + m) D < min A D + min D D := by
  rw [min_eq_left h.le, min_eq_right (by linarith), min_self]
  have : A - m < min A D := lt_min (by linarith) h
  linarith

theorem gsum_pair_eq {p r : W.Being} (hpr : p ≠ r) (hch : C.chance p = C.chance r) (φ : ℝ → ℝ) (l : C.Law) :
    Contract.gsum C {p, r} φ l =
      C.chance p * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s p) + φ (C.welfare l s r)) := by
  unfold Contract.gsum Contract.expect
  rw [Finset.sum_pair hpr, ← hch, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

theorem shield_superior_of_means_fails {lShield lPay : C.Law} {p r : W.Being} (hpr : p ≠ r)
    (hch : C.chance p = C.chance r) (m : C.State → ℝ) (hm : ∀ s, 0 ≤ m s)
    (hp : ∀ s, C.welfare lPay s p = C.welfare lShield s p - m s)
    (hr : ∀ s, C.welfare lPay s r = C.welfare lShield s r + m s)
    (hfail : ∀ s, C.welfare lShield s p - m s ≤ C.welfare lShield s r)
    (hout : ∀ s b, b ∉ ({p, r} : Finset W.Being) → C.welfare lPay s b = C.welfare lShield s b)
    {s₀ : C.State} (hpos : 0 < m s₀) (hstrict : C.welfare lShield s₀ p - m s₀ < C.welfare lShield s₀ r) :
    C.Superior lShield lPay := by
  have hcp := C.chance_pos p
  have key : ∀ t, Contract.gsum C {p, r} (fun x => min x t) lPay ≤
      Contract.gsum C {p, r} (fun x => min x t) lShield := by
    intro t
    rw [gsum_pair_eq hpr hch, gsum_pair_eq hpr hch]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hcp.le
    refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    rw [hp s, hr s]
    exact pair_cut (hm s) (hfail s)
  refine DerivedCivil.superior_of_threshold {p, r} hout key (t₀ := C.welfare lShield s₀ r) ?_
  rw [gsum_pair_eq hpr hch, gsum_pair_eq hpr hch]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩) hcp
  · refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    rw [hp s, hr s]
    exact pair_cut (hm s) (hfail s)
  · refine mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)
    rw [hp s₀, hr s₀]
    exact pair_cut_lt hpos hstrict

theorem payment_not_justified_of_means_fails {lShield lPay : C.Law} {p r : W.Being} (hpr : p ≠ r)
    (hch : C.chance p = C.chance r) (m : C.State → ℝ) (hm : ∀ s, 0 ≤ m s)
    (hp : ∀ s, C.welfare lPay s p = C.welfare lShield s p - m s)
    (hr : ∀ s, C.welfare lPay s r = C.welfare lShield s r + m s)
    (hfail : ∀ s, C.welfare lShield s p - m s ≤ C.welfare lShield s r)
    (hout : ∀ s b, b ∉ ({p, r} : Finset W.Being) → C.welfare lPay s b = C.welfare lShield s b)
    {s₀ : C.State} (hpos : 0 < m s₀) (hstrict : C.welfare lShield s₀ p - m s₀ < C.welfare lShield s₀ r)
    (hf : lShield ∈ C.feasible) : ¬ C.Justified lPay := fun hj =>
  hj.2 lShield hf (shield_superior_of_means_fails hpr hch m hm hp hr hfail hout hpos hstrict)

end Means

section Step6

variable {W : World} {C : Contract W}

open Classical in

theorem expWelfare_shift {l l' : C.Law} (H : Bridges.Shift C l l') (b : W.Being) :
    C.expWelfare l b = C.expWelfare l' b + (if b ∈ H.G then Contract.mass C * H.gain b else 0) := by
  unfold Contract.expWelfare Contract.mass
  split_ifs with hb
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [H.after s b hb, H.before s b hb]; ring
  · rw [add_zero]
    exact Finset.sum_congr rfl fun s _ => by rw [H.outside s b hb]

open Classical in

theorem margin_shift [Nonempty C.State] {l l' : C.Law} (H : Bridges.Shift C l l') (V : Finset W.Being) :
    Contract.margin C V l l' = ∑ b ∈ V.filter (fun b => b ∈ H.G ∧ 0 < H.gain b), C.chance b -
      ∑ b ∈ V.filter (fun b => b ∈ H.G ∧ H.gain b < 0), C.chance b := by
  have hm := Contract.mass_pos (C := C)
  unfold Contract.margin
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
    rw [expWelfare_shift H b]
    by_cases hb : b ∈ H.G
    · simp only [hb, if_true, true_and, lt_add_iff_pos_right]
      exact ⟨fun h => pos_of_mul_pos_right h hm.le, fun h => mul_pos hm h⟩
    · simp [hb]
  · refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
    rw [expWelfare_shift H b]
    by_cases hb : b ∈ H.G
    · simp only [hb, if_true, true_and, add_lt_iff_neg_left]
      constructor
      · intro h
        by_contra hg
        push_neg at hg
        nlinarith [mul_nonneg hm.le hg]
      · intro h
        exact mul_neg_of_pos_of_neg hm h
    · simp [hb]

theorem step6_pair {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hO : Contract.Order C I t bySurrender irreversible = {l, l'})
    (hm : 0 < Contract.margin C (Contract.electorate C task j E) l l') :
    Contract.Decision C I t bySurrender irreversible task j E = {l} := by
  refine Contract.decision_eq_of_winner (by rw [hO]; exact Or.inl rfl) fun k hk hkl => ?_
  rw [hO] at hk
  rcases hk with rfl | hk
  · exact absurd rfl hkl
  · rw [Set.mem_singleton_iff] at hk
    subst hk
    exact hm

end Step6

end UnequalShifts
end Lex
