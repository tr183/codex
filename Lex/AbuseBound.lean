import Lex.RuleResidues
import Lex.TransportMeans

namespace Lex.AbuseBound

open Finset Filter Contract FiniteLots TransportMeans

theorem two_offices {p r c H : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c) (hH : 0 < H) :
    (Weak univ ![r, p - r, 1 - p] ![-H, -H, 0] ![-(H + c), -c, -c] ↔ (p - r) * H ≤ p * c) ∧
    (Weak univ ![r, p - r, 1 - p] ![-(H + c), -c, -c] ![-H, -H, 0] ↔ r = 0 ∧ c ≤ p * H) ∧
    (0 < r → (Sup univ ![r, p - r, 1 - p] ![-H, -H, 0] ![-(H + c), -c, -c] ↔ (p - r) * H ≤ p * c)) := by
  have a1 := mul_nonneg (sub_nonneg.2 hrp) hc.le
  have a2 := mul_nonneg (sub_nonneg.2 hp1) hc.le
  have a3 := mul_nonneg hr hc.le
  have a4 := mul_nonneg hr hH.le
  have A : Weak univ ![r, p - r, 1 - p] ![-H, -H, 0] ![-(H + c), -c, -c] ↔ (p - r) * H ≤ p * c := by
    rw [weak_iff_caps]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    constructor
    · intro h
      have h1 := h (-c)
      rw [min_eq_left (by linarith : -(H + c) ≤ -c), min_self, min_eq_right (by linarith : -c ≤ (0 : ℝ))] at h1
      rcases le_total c H with hcH | hcH
      · rw [min_eq_left (by linarith : -H ≤ -c)] at h1; nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hcH hp.le]
    · intro h k
      rcases le_total (-H) k with h1 | h1 <;> rcases le_total 0 k with h2 | h2 <;>
        rcases le_total (-c) k with h3 | h3 <;> rcases le_total (-(H + c)) k with h4 | h4 <;>
        simp only [h1, h2, h3, h4, min_eq_left, min_eq_right] <;>
        nlinarith [mul_nonneg (sub_nonneg.2 hrp) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 h2),
          mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 h3), mul_nonneg hr (sub_nonneg.2 h4),
          mul_nonneg hr (sub_nonneg.2 h1), mul_nonneg hr (sub_nonneg.2 h3),
          mul_nonneg (sub_nonneg.2 hrp) (sub_nonneg.2 h3)]
  have cut : r * min (-(H + c)) (-H) + (p - r) * min (-c) (-H) + (1 - p) * min (-c) (-H) ≤ -H - r * c := by
    rw [min_eq_left (by linarith : -(H + c) ≤ -H)]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (-c) (-H)) (sub_nonneg.2 hrp),
      mul_le_mul_of_nonneg_left (min_le_right (-c) (-H)) (sub_nonneg.2 hp1)]
  refine ⟨A, ⟨fun h => ?_, ?_⟩, fun hr0 => ⟨fun h => A.1 h.1, fun h => ⟨A.2 h, _, chooser_min (-H), ?_⟩⟩⟩
  · have h1 := weak_iff_caps.1 h (-H)
    have h2 := h id chooser_id
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, id] at h1 h2
    rw [min_self, min_eq_right (by linarith : -H ≤ (0 : ℝ))] at h1
    have h3 : r * c ≤ 0 := by linarith
    have h4 : r = 0 := le_antisymm (nonpos_of_mul_nonpos_left h3 hc) hr
    refine ⟨h4, ?_⟩
    rw [h4] at h2
    linarith
  · rintro ⟨h0, h1⟩ φ hφ
    have h2 := Chooser.jensen2 hφ (p := p) (a := -H) (b := 0) hp.le hp1
    have h3 := hφ.1 (show p * -H + (1 - p) * 0 ≤ -c by linarith)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h0]
    linarith
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [min_self, min_eq_right (by linarith : -H ≤ (0 : ℝ))]
    linarith [mul_pos hr0 hc]

variable {W : World} {C : Contract W}

open Classical in

noncomputable def shortMore (C : Contract W) (lR lS : C.Law) (G : Finset W.Being) (B : C.State → Prop) (y : ℝ) : ℝ :=
  ∑ s ∈ C.states with B s, C.prob s *
    ∑ b ∈ G, C.chance b * (max (y - C.welfare lR s b) 0 - max (y - C.welfare lS s b) 0)

theorem cap_sub_eq {lR lS : C.Law} (o : W.Being) (G : Finset W.Being) (y : ℝ) :
    ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * min (C.welfare lR q.1 q.2) y -
      ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * min (C.welfare lS q.1 q.2) y =
      shortMore C lS lR G (fun s => C.bad s o) y - shortMore C lR lS G (fun s => ¬ C.bad s o) y := by
  classical
  have hmin : ∀ x : ℝ, min x y = y - max (y - x) 0 := fun x => by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_product,
    ← Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o)]
  unfold shortMore
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr (by congr) fun s _ => ?_) (Finset.sum_congr (by congr) fun s _ => ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hmin, hmin]; ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hmin, hmin]; ring

theorem exception_prefers_iff {lR lS : C.Law} {o : W.Being} {G : Finset W.Being}
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b) :
    C.Prefers lR lS ↔
      ∀ y, shortMore C lR lS G (fun s => ¬ C.bad s o) y ≤ shortMore C lS lR G (fun s => C.bad s o) y := by
  refine (prefersP_iff (onLots_of_group fun s b hb => (hout s b hb).symm)).trans (weak_iff_caps.trans
    (forall_congr' fun y => ?_))
  have := cap_sub_eq (C := C) (lR := lR) (lS := lS) o G y
  constructor <;> intro h <;> linarith

theorem exception_superior_iff {lR lS : C.Law} {o : W.Being} {G : Finset W.Being}
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b) :
    C.Superior lR lS ↔
      (∀ y, shortMore C lR lS G (fun s => ¬ C.bad s o) y ≤ shortMore C lS lR G (fun s => C.bad s o) y) ∧
        ∃ y, shortMore C lR lS G (fun s => ¬ C.bad s o) y < shortMore C lS lR G (fun s => C.bad s o) y := by
  rw [FiniteLots.superior_iff (onLots_of_group fun s b hb => (hout s b hb).symm), sup_iff_caps]
  refine and_congr (forall_congr' fun y => ?_) (exists_congr fun y => ?_)
  all_goals
    have := cap_sub_eq (C := C) (lR := lR) (lS := lS) o G y
    constructor <;> intro h <;> linarith

theorem exception_bound_iff {lR lS : C.Law} {o : W.Being} {G : Finset W.Being} (ho : W.actor o)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b) {q : ℝ} (hq : q = pBad C o / Contract.mass C)
    {h A : ℝ → ℝ} (hh : ∀ y, h y = shortMore C lR lS G (fun s => ¬ C.bad s o) y / (Contract.mass C - pBad C o))
    (hAd : ∀ y, A y = shortMore C lS lR G (fun s => C.bad s o) y / pBad C o) (hA : ∀ y, 0 ≤ A y) :
    C.Prefers lR lS ↔ ∀ y, 0 < h y → h y / (h y + A y) ≤ q := by
  have hp : 0 < pBad C o := Contract.pBad_pos ho
  have hm : 0 < Contract.mass C := mass_pos_of_actor ho
  have hg : 0 < Contract.mass C - pBad C o := by
    classical
    obtain ⟨s, hs⟩ := (C.bad_possible o ho).2
    have h1 := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
    have h2 : 0 < ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o), C.prob s :=
      Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, hs⟩⟩
    unfold Contract.mass pBad
    linarith
  rw [exception_prefers_iff hout]
  refine forall_congr' fun y => ?_
  have e1 : shortMore C lR lS G (fun s => ¬ C.bad s o) y = (Contract.mass C - pBad C o) * h y := by
    rw [hh]; field_simp
  have e2 : shortMore C lS lR G (fun s => C.bad s o) y = pBad C o * A y := by rw [hAd]; field_simp
  have e3 : (Contract.mass C - pBad C o) * h y ≤ pBad C o * A y ↔ (1 - q) * h y ≤ q * A y := by
    have k : ∀ x, Contract.mass C * (q * x) = pBad C o * x := fun x => by rw [hq]; field_simp
    constructor
    · intro hle
      refine le_of_mul_le_mul_left ?_ hm
      rw [k, one_sub_mul, mul_sub, k]
      linarith
    · intro hle
      have := mul_le_mul_of_nonneg_left hle hm.le
      rw [k, one_sub_mul, mul_sub, k] at this
      linarith
  rw [e1, e2, e3]
  rcases lt_or_ge 0 (h y) with h0 | h0
  · rw [Chooser.two_error_le_iff (by linarith [hA y])]
    exact ⟨fun k _ => k, fun k => k h0⟩
  · refine ⟨fun _ hn => absurd hn (not_lt.2 h0), fun _ => ?_⟩
    have hq1 : q ≤ 1 := by rw [hq, div_le_one hm]; linarith
    have hq0 : 0 ≤ q := by rw [hq]; exact (div_pos hp hm).le
    nlinarith [mul_nonneg hq0 (hA y), mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 h0)]

theorem derogation_superior_iff {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) {lo hi : ℝ} (hB : Banded C lD lR lo hi) (hlh : lo < hi)
    (hd : RuleResidues.DeepestLoss C lD lR lo) :
    C.Superior lR lD ↔ honestE C o E hon ≤ abuseMass C o d E * A := by
  rw [RuleResidues.deep_superior_iff hB hlh hd]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hD.netGain_eq).exists
    linarith
  · exact fun h => hD.netGain_eq.mono fun T hT => by linarith

end Lex.AbuseBound
