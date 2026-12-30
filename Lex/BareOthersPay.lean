import Lex.BareGroups
import Lex.TwoPositions

namespace Lex.BareOthersPay

open Finset Contract BareGroups BareVerdicts

variable {W : World} {C : Contract W} {K O : C.Law} {T Q : Finset W.Being} {S S' E : W.Being → C.State → Prop}
  {a l b c n m : ℝ}

structure Pays (C : Contract W) (K O : C.Law) (T Q : Finset W.Being) (S S' E : W.Being → C.State → Prop)
    (a l b c : ℝ) : Prop where
  apart : Disjoint T Q
  struck : ∀ x ∈ T, ∀ s, S x s → C.welfare O s x = l
  spared : ∀ x ∈ T, ∀ s, ¬ S x s → C.welfare O s x = a
  still : ∀ x ∈ T, ∀ s, S' x s → C.welfare K s x = l
  safe : ∀ x ∈ T, ∀ s, ¬ S' x s → C.welfare K s x = a
  free : ∀ y ∈ Q, ∀ s, C.welfare O s y = b
  paid : ∀ y ∈ Q, ∀ s, E y s → C.welfare K s y = b - c
  unpaid : ∀ y ∈ Q, ∀ s, ¬ E y s → C.welfare K s y = b
  others : ∀ s x, x ∉ T → x ∉ Q → C.welfare K s x = C.welfare O s x

noncomputable def load (C : Contract W) (Q : Finset W.Being) (E : W.Being → C.State → Prop) : ℝ :=
  ∑ y ∈ Q, C.chance y * pr C (E y)

theorem pr_false : pr C (fun _ => False) = 0 := by unfold pr; simp

theorem Pays.outside (h : Pays C K O T Q S S' E a l b c) (s : C.State) (x : W.Being) (hx : x ∉ T.disjUnion Q h.apart) :
    C.welfare K s x = C.welfare O s x := by
  rw [mem_disjUnion, not_or] at hx; exact h.others s x hx.1 hx.2

theorem Pays.delta_eq (h : Pays C K O T Q S S' E a l b c) (φ : ℝ → ℝ) :
    delta C (T.disjUnion Q h.apart) φ K O = (φ a - φ l) * rarer C T S S' - (φ b - φ (b - c)) * load C Q E := by
  classical
  have hn : ∀ x ∈ T, x ∉ Q := fun x hx => disjoint_left.1 h.apart hx
  have hn' : ∀ y ∈ Q, y ∉ T := fun y hy => disjoint_right.1 h.apart hy
  have k := BareGroups.delta_eq (C := C) (l := O) (l' := K) (G := T) (Q := Q) (A := fun x s => x ∈ T ∧ S x s)
    (B := fun x s => (x ∈ T ∧ S' x s) ∨ (x ∈ Q ∧ E x s)) (w := a) (d := a - l) (v := b) (e := c) h.apart
    (fun x hx s => by
      by_cases q : S x s
      · rw [h.struck x hx s q, ite_eq_left ⟨hx, q⟩]; ring
      · rw [h.spared x hx s q, ite_eq_right fun r => q r.2]; ring)
    (fun x hx s => by
      by_cases q : S' x s
      · rw [h.still x hx s q, ite_eq_left (Or.inl ⟨hx, q⟩)]; ring
      · rw [h.safe x hx s q, ite_eq_right fun r => r.elim (fun r => q r.2) fun r => hn x hx r.1]; ring)
    (fun y hy s => by rw [h.free y hy s, ite_eq_right fun r => hn' y hy r.1]; ring)
    (fun y hy s => by
      by_cases q : E y s
      · rw [h.paid y hy s q, ite_eq_left (Or.inr ⟨hy, q⟩)]
      · rw [h.unpaid y hy s q, ite_eq_right fun r => r.elim (fun r => hn' y hy r.1) fun r => q r.2]; ring) φ
  have e1 : rarer C T (fun x s => x ∈ T ∧ S x s) (fun x s => (x ∈ T ∧ S' x s) ∨ (x ∈ Q ∧ E x s)) = rarer C T S S' := by
    unfold rarer
    refine sum_congr rfl fun x hx => ?_
    have q1 : (fun s => x ∈ T ∧ S x s) = S x := by funext s; simp [hx]
    have q2 : (fun s => (x ∈ T ∧ S' x s) ∨ (x ∈ Q ∧ E x s)) = S' x := by funext s; simp [hx, hn x hx]
    beta_reduce; rw [q1, q2]
  have e2 : rarer C Q (fun x s => (x ∈ T ∧ S' x s) ∨ (x ∈ Q ∧ E x s)) (fun x s => x ∈ T ∧ S x s) = load C Q E := by
    unfold rarer load
    refine sum_congr rfl fun y hy => ?_
    have q1 : (fun s => y ∈ T ∧ S y s) = fun _ => False := by funext s; simp [hn' y hy]
    have q2 : (fun s => (y ∈ T ∧ S' y s) ∨ (y ∈ Q ∧ E y s)) = E y := by funext s; simp [hy, hn' y hy]
    beta_reduce; rw [q1, q2, pr_false, sub_zero]
  rw [k, e1, e2, sub_sub_cancel]

theorem delta_swap (G : Finset W.Being) (φ : ℝ → ℝ) (k k' : C.Law) : delta C G φ k k' = -delta C G φ k' k := by
  unfold delta
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem Pays.superior_iff_not (h : Pays C K O T Q S S' E a l b c) :
    (C.Superior K O ↔ C.Prefers K O ∧ ¬ C.Prefers O K) ∧ (C.Superior O K ↔ C.Prefers O K ∧ ¬ C.Prefers K O) := by
  have key : ∀ {k k' : C.Law} (G : Finset W.Being) (_ : ∀ s x, x ∉ G → C.welfare k s x = C.welfare k' s x),
      (C.Superior k k' ↔ C.Prefers k k' ∧ ¬ C.Prefers k' k) := by
    intro k k' G ho
    rw [BurdensFunds.superior_iff_delta G ho, BurdensFunds.prefers_iff_delta G ho,
      BurdensFunds.prefers_iff_delta G fun s x hx => (ho s x hx).symm]
    refine and_congr_right fun _ => ?_
    push Not
    exact exists_congr fun φ => and_congr_right fun _ => by rw [delta_swap G φ k' k]; exact neg_lt_zero.symm
  exact ⟨key _ h.outside, key _ fun s x hx => (h.outside s x hx).symm⟩

theorem Pays.kept_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hm : 0 < load C Q E) :
    C.Prefers K O ↔ l ≤ b - c ∧ load C Q E * c ≤ rarer C T S S' * (min a b - l) := by
  rw [BurdensFunds.prefers_iff_delta _ h.outside]
  have g := RetreatRegion.gain_covers_iff (P := rarer C T S S') (Q := load C Q E) (f := a - l) (c := c) (wA := a) (wD := b)
    hn.le hm.le (sub_pos.2 hl).le hc.le
  unfold RetreatRegion.GainCovers at g
  rw [or_iff_right (mul_pos hm hc).ne'] at g
  have e1 : a - l - max (a - b) 0 = min a b - l := by
    rcases le_total a b with q | q
    · rw [max_eq_right (by linarith), min_eq_left q]; ring
    · rw [max_eq_left (by linarith), min_eq_right q]; ring
  rw [e1, sub_sub_cancel] at g
  rw [← g]
  exact forall_congr' fun φ => imp_congr_right fun _ => by
    rw [h.delta_eq φ]; exact ⟨fun q => by linarith, fun q => by linarith⟩

theorem Pays.dropped_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hm : 0 < load C Q E) :
    C.Prefers O K ↔ b - c ≤ l ∧ rarer C T S S' * (a - l) ≤ load C Q E * (min a b - (b - c)) := by
  rw [BurdensFunds.prefers_iff_delta _ fun s x hx => (h.outside s x hx).symm]
  have g := RetreatRegion.gain_covers_iff (P := load C Q E) (Q := rarer C T S S') (f := c) (c := a - l) (wA := b) (wD := a)
    hm.le hn.le hc.le (sub_pos.2 hl).le
  unfold RetreatRegion.GainCovers at g
  rw [or_iff_right (mul_pos hn (sub_pos.2 hl)).ne'] at g
  have e1 : c - max (b - a) 0 = min a b - (b - c) := by
    rcases le_total a b with q | q
    · rw [max_eq_left (by linarith), min_eq_left q]; ring
    · rw [max_eq_right (by linarith), min_eq_right q]; ring
  rw [e1, sub_sub_cancel] at g
  rw [← g]
  exact forall_congr' fun φ => imp_congr_right fun _ => by
    rw [delta_swap, h.delta_eq φ]; exact ⟨fun q => by linarith, fun q => by linarith⟩

theorem both_iff (hl : l < a) (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) :
    ((l ≤ b - c ∧ m * c ≤ n * (min a b - l)) ∧ (b - c ≤ l ∧ n * (a - l) ≤ m * (min a b - (b - c)))) ↔
      m = n ∧ a = b ∧ l = b - c := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have e : l = b - c := le_antisymm h1 h3
    subst e
    rcases le_total a b with q | q
    · rw [min_eq_left q] at h2 h4
      have h5 : n ≤ m := le_of_mul_le_mul_right h4 (by linarith)
      have h6 : m * c ≤ m * (a - (b - c)) := h2.trans (mul_le_mul_of_nonneg_right h5 (by linarith))
      have h7 : c ≤ a - (b - c) := le_of_mul_le_mul_left h6 hm
      have e : a = b := le_antisymm q (by linarith)
      subst e
      rw [sub_sub_cancel] at h2
      exact ⟨le_antisymm (le_of_mul_le_mul_right h2 hc) h5, rfl, rfl⟩
    · rw [min_eq_right q, sub_sub_cancel] at h2 h4
      have h5 : m ≤ n := le_of_mul_le_mul_right h2 hc
      have h6 : n * (a - (b - c)) ≤ n * c := h4.trans (mul_le_mul_of_nonneg_right h5 hc.le)
      have h7 : a - (b - c) ≤ c := le_of_mul_le_mul_left h6 hn
      have e : a = b := le_antisymm (by linarith) q
      subst e
      rw [sub_sub_cancel] at h4
      exact ⟨le_antisymm h5 (le_of_mul_le_mul_right h4 hc), rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [min_self]
    exact ⟨⟨le_rfl, by rw [sub_sub_cancel]⟩, le_rfl, le_rfl⟩

theorem Pays.kept_alone_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hm : 0 < load C Q E) :
    C.Superior K O ↔ (l ≤ b - c ∧ load C Q E * c ≤ rarer C T S S' * (min a b - l)) ∧
      ¬ (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c) := by
  rw [h.superior_iff_not.1, h.kept_iff hl hc hn hm, h.dropped_iff hl hc hn hm, ← both_iff hl hc hn hm]
  exact ⟨fun k => ⟨k.1, fun q => k.2 q.2⟩, fun k => ⟨k.1, fun q => k.2 ⟨k.1, q⟩⟩⟩

theorem Pays.dropped_alone_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hm : 0 < load C Q E) :
    C.Superior O K ↔ (b - c ≤ l ∧ rarer C T S S' * (a - l) ≤ load C Q E * (min a b - (b - c))) ∧
      ¬ (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c) := by
  rw [h.superior_iff_not.2, h.kept_iff hl hc hn hm, h.dropped_iff hl hc hn hm, ← both_iff hl hc hn hm]
  exact ⟨fun k => ⟨k.1, fun q => k.2 q.1⟩, fun k => ⟨k.1, fun q => k.2 ⟨q, k.1⟩⟩⟩

theorem short_kept (hc : 0 < c) (hn : 0 < n) (hw : n ≤ m) :
    (l ≤ b - c ∧ m * c ≤ n * (min a b - l)) ↔ m * c ≤ n * (min a b - l) := by
  refine and_iff_right_of_imp fun k => ?_
  have h1 : n * c ≤ n * (min a b - l) := (mul_le_mul_of_nonneg_right hw hc.le).trans k
  linarith [le_of_mul_le_mul_left h1 hn, min_le_right a b]

theorem short_dropped (hl : l < a) (hn : 0 < n) (hw : n ≤ m) :
    (b - c ≤ l ∧ n * (a - l) ≤ m * (min a b - (b - c))) ↔ b - c ≤ l ∧ n * (a - l) ≤ m * c := by
  refine and_congr_right fun k => ⟨fun q => q.trans ?_, fun q => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [min_le_right a b]) (hn.le.trans hw)
  · rcases le_total a b with r | r
    · rw [min_eq_left r]
      exact (mul_le_mul_of_nonneg_right hw (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (hn.le.trans hw))
    · rw [min_eq_right r, sub_sub_cancel]; exact q

theorem Pays.appeal_alone_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hw : rarer C T S S' ≤ load C Q E) :
    C.Superior K O ↔ load C Q E * c ≤ rarer C T S S' * (min a b - l) ∧
      ¬ (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c) := by
  rw [h.kept_alone_iff hl hc hn (hn.trans_le hw), short_kept hc hn hw]

theorem Pays.finality_alone_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hw : rarer C T S S' ≤ load C Q E) :
    C.Superior O K ↔ (b - c ≤ l ∧ rarer C T S S' * (a - l) ≤ load C Q E * c) ∧
      ¬ (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c) := by
  rw [h.dropped_alone_iff hl hc hn (hn.trans_le hw), short_dropped hl hn hw]

theorem appeal_menu (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hw : rarer C T S S' ≤ load C Q E) (hK : K ∈ C.feasible) (hO : O ∈ C.feasible) :
    ((C.JustifiedWithin {K, O} K ∧ ¬ C.JustifiedWithin {K, O} O) ↔
        load C Q E * c ≤ rarer C T S S' * (min a b - l) ∧ ¬ (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c)) ∧
      ((C.JustifiedWithin {K, O} O ∧ ¬ C.JustifiedWithin {K, O} K) ↔
        (b - c ≤ l ∧ rarer C T S S' * (a - l) ≤ load C Q E * c) ∧
          ¬ (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c)) ∧
      ((C.JustifiedWithin {K, O} K ∧ C.JustifiedWithin {K, O} O) ↔
        (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c) ∨
          (rarer C T S S' * (min a b - l) < load C Q E * c ∧
            (l < b - c ∨ load C Q E * c < rarer C T S S' * (a - l)))) := by
  have jK : C.JustifiedWithin {K, O} K ↔ ¬ C.Superior O K := TwoPositions.within_pair hK hO
  have jO : C.JustifiedWithin {K, O} O ↔ ¬ C.Superior K O := by rw [Set.pair_comm]; exact TwoPositions.within_pair hO hK
  have s1 := h.appeal_alone_iff hl hc hn hw
  have s2 := h.finality_alone_iff hl hc hn hw
  have as1 : C.Superior K O → ¬ C.Superior O K := fun q r =>
    (h.superior_iff_not.1.1 q).2 (h.superior_iff_not.2.1 r).1
  rw [jK, jO, not_not, not_not, ← s1, ← s2]
  refine ⟨⟨fun q => q.2, fun q => ⟨as1 q, q⟩⟩, ⟨fun q => q.2, fun q => ⟨fun r => as1 r q, q⟩⟩, ?_⟩
  rw [s1, s2]
  by_cases e : load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c
  · simp only [e, not_true, and_false, not_false_iff, true_or, and_self]
  · simp only [e, not_false_iff, and_true, false_or]
    rw [not_and_or, not_le, not_le, not_le]
    exact and_comm

theorem appeal_stands_iff (h : Pays C K O T Q S S' E a l b c) (hl : l < a) (hc : 0 < c) (hn : 0 < rarer C T S S')
    (hw : rarer C T S S' ≤ load C Q E) (hK : K ∈ C.feasible) (hO : O ∈ C.feasible) :
    C.JustifiedWithin {K, O} K ↔ load C Q E * c < rarer C T S S' * (a - l) ∨ l < b - c ∨
      (load C Q E = rarer C T S S' ∧ a = b ∧ l = b - c) := by
  rw [TwoPositions.within_pair hK hO, h.finality_alone_iff hl hc hn hw, not_and_or, not_and_or, not_not, not_le, not_le]
  tauto

section Removal

variable {holder : W.Being} {G : Finset W.Being} {ev bad : C.State → Prop} {g w H L π : ℝ}

theorem removal_sides (hπ : (pr C fun s => bad s ∧ ev s) = π * pr C ev) :
    rarer C G (fun _ s => bad s) (fun _ s => bad s ∧ ¬ ev s) = π * pr C ev * ∑ x ∈ G, C.chance x ∧
      load C {holder} (fun _ s => ev s) = C.chance holder * pr C ev := by
  constructor
  · unfold rarer
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [pr_split bad ev, add_sub_cancel_right, hπ]; ring
  · unfold load; rw [sum_singleton]

theorem removal_alone_iff
    (h : Pays C K O G {holder} (fun _ s => bad s) (fun _ s => bad s ∧ ¬ ev s) (fun _ s => ev s) g (g - H) w L)
    (hπ : (pr C fun s => bad s ∧ ev s) = π * pr C ev) (hπ0 : 0 < π) (hev : 0 < pr C ev) (hG : G.Nonempty) (hH : 0 < H)
    (hL : 0 < L) :
    C.Superior K O ↔ (g - H ≤ w - L ∧ C.chance holder * L ≤ π * (∑ x ∈ G, C.chance x) * min H (w - (g - H))) ∧
      ¬ (C.chance holder = π * ∑ x ∈ G, C.chance x ∧ g = w ∧ H = L) := by
  obtain ⟨e1, e2⟩ := removal_sides (C := C) (holder := holder) (G := G) hπ
  have hS : 0 < ∑ x ∈ G, C.chance x := sum_pos (fun x _ => C.chance_pos x) hG
  rw [h.kept_alone_iff (by linarith) hL (by rw [e1]; positivity) (by rw [e2]; exact mul_pos (C.chance_pos _) hev), e1, e2]
  have em : min g w - (g - H) = min H (w - (g - H)) := by
    rcases le_total g w with q | q
    · rw [min_eq_left q, min_eq_left (by linarith)]; ring
    · rw [min_eq_right q, min_eq_right (by linarith)]
  rw [em]
  refine and_congr (and_congr_right fun _ => ?_) (not_congr ?_)
  · rw [show C.chance holder * pr C ev * L = C.chance holder * L * pr C ev by ring,
      show π * pr C ev * (∑ x ∈ G, C.chance x) * min H (w - (g - H)) =
        π * (∑ x ∈ G, C.chance x) * min H (w - (g - H)) * pr C ev by ring]
    exact mul_le_mul_iff_of_pos_right hev
  · rw [show π * pr C ev * ∑ x ∈ G, C.chance x = (π * ∑ x ∈ G, C.chance x) * pr C ev by ring, mul_left_inj' hev.ne']
    exact and_congr_right fun _ => and_congr_right fun q => ⟨fun r => by linarith, fun r => by linarith⟩

theorem holder_alone_iff
    (h : Pays C K O G {holder} (fun _ s => bad s) (fun _ s => bad s ∧ ¬ ev s) (fun _ s => ev s) g (g - H) w L)
    (hπ : (pr C fun s => bad s ∧ ev s) = π * pr C ev) (hπ0 : 0 < π) (hev : 0 < pr C ev) (hG : G.Nonempty) (hH : 0 < H)
    (hL : 0 < L) :
    C.Superior O K ↔ (w - L ≤ g - H ∧ π * (∑ x ∈ G, C.chance x) * H ≤ C.chance holder * min L (g - (w - L))) ∧
      ¬ (C.chance holder = π * ∑ x ∈ G, C.chance x ∧ g = w ∧ H = L) := by
  obtain ⟨e1, e2⟩ := removal_sides (C := C) (holder := holder) (G := G) hπ
  have hS : 0 < ∑ x ∈ G, C.chance x := sum_pos (fun x _ => C.chance_pos x) hG
  rw [h.dropped_alone_iff (by linarith) hL (by rw [e1]; positivity) (by rw [e2]; exact mul_pos (C.chance_pos _) hev), e1, e2]
  have em : min g w - (w - L) = min L (g - (w - L)) := by
    rcases le_total g w with q | q
    · rw [min_eq_left q, min_eq_right (by linarith)]
    · rw [min_eq_right q, min_eq_left (by linarith)]; ring
  rw [em, sub_sub_cancel]
  refine and_congr (and_congr_right fun _ => ?_) (not_congr ?_)
  · rw [show C.chance holder * pr C ev * min L (g - (w - L)) = C.chance holder * min L (g - (w - L)) * pr C ev by ring,
      show π * pr C ev * (∑ x ∈ G, C.chance x) * H = π * (∑ x ∈ G, C.chance x) * H * pr C ev by ring]
    exact mul_le_mul_iff_of_pos_right hev
  · rw [show π * pr C ev * ∑ x ∈ G, C.chance x = (π * ∑ x ∈ G, C.chance x) * pr C ev by ring, mul_left_inj' hev.ne']
    exact and_congr_right fun _ => and_congr_right fun q => ⟨fun r => by linarith, fun r => by linarith⟩

end Removal

section Disputed

variable {x y : W.Being} {D harm : C.State → Prop} {u w H q : ℝ}

theorem disputed_sides (hq : (pr C fun s => D s ∧ harm s) = q * pr C D) :
    rarer C {x} (fun _ s => D s ∧ harm s) (fun _ _ => False) = C.chance x * (q * pr C D) ∧
      load C {y} (fun _ s => D s) = C.chance y * pr C D := by
  constructor
  · unfold rarer; rw [sum_singleton, pr_false, hq, sub_zero]
  · unfold load; rw [sum_singleton]

theorem disputed_iff (hch : C.chance x = C.chance y)
    (h : Pays C K O {x} {y} (fun _ s => D s ∧ harm s) (fun _ _ => False) (fun _ s => D s) u (u - H) w c)
    (hq : (pr C fun s => D s ∧ harm s) = q * pr C D) (hq0 : 0 < q) (h0 : 0 < pr C D) (hH : 0 < H) (hc : 0 < c) :
    C.Prefers K O ↔ u - H ≤ w - c ∧ c ≤ q * min H (w - (u - H)) := by
  obtain ⟨e1, e2⟩ := disputed_sides (C := C) (x := x) (y := y) hq
  have hy := C.chance_pos y
  rw [h.kept_iff (by linarith) hc (by rw [e1, hch]; positivity) (by rw [e2]; positivity), e1, e2, hch]
  have em : min u w - (u - H) = min H (w - (u - H)) := by
    rcases le_total u w with r | r
    · rw [min_eq_left r, min_eq_left (by linarith)]; ring
    · rw [min_eq_right r, min_eq_right (by linarith)]
  rw [em]
  refine and_congr_right fun _ => ?_
  rw [show C.chance y * pr C D * c = C.chance y * pr C D * c by ring,
    show C.chance y * (q * pr C D) * min H (w - (u - H)) =
      C.chance y * pr C D * (q * min H (w - (u - H))) by ring]
  exact mul_le_mul_iff_of_pos_left (mul_pos hy h0)

theorem disputed_one {u w H q c : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hc : 0 < c) :
    (u - H ≤ w - c ∧ c ≤ q * min H (w - (u - H))) ↔ c ≤ q * min H (w - (u - H)) := by
  refine and_iff_right_of_imp fun k => ?_
  have h1 : 0 < min H (w - (u - H)) := (pos_iff_pos_of_mul_pos (hc.trans_le k)).1 hq0
  have h2 : q * min H (w - (u - H)) ≤ 1 * min H (w - (u - H)) := mul_le_mul_of_nonneg_right hq1 h1.le
  linarith [min_le_right H (w - (u - H))]

theorem disputed_not_refused (hch : C.chance x = C.chance y)
    (h : Pays C K O {x} {y} (fun _ s => D s ∧ harm s) (fun _ _ => False) (fun _ s => D s) u (u - H) w c)
    (hq : (pr C fun s => D s ∧ harm s) = q * pr C D) (h0 : 0 < pr C D) (hlt : c < q * H) : ¬ C.Prefers O K := by
  obtain ⟨e1, e2⟩ := disputed_sides (C := C) (x := x) (y := y) hq
  rw [BurdensFunds.prefers_iff_delta _ fun s x hx => (h.outside s x hx).symm]
  intro k
  have := k id chooser_id
  rw [delta_swap, h.delta_eq, e1, e2, hch] at this
  simp only [id, sub_sub_cancel] at this
  have hy := mul_pos (C.chance_pos y) h0
  nlinarith [mul_lt_mul_of_pos_left hlt hy]

end Disputed

section Restriction

variable {k v : W.Being} {bad stopped : C.State → Prop} {H p d : ℝ}

theorem restriction_iff (hch : C.chance v = C.chance k)
    (h : Pays C K O {v} {k} (fun _ s => bad s) (fun _ s => bad s ∧ ¬ stopped s) (fun _ s => ¬ bad s) b (b - H) a c)
    (hp : pr C bad = p * pr C fun _ => True) (hp' : (pr C fun s => ¬ bad s) = (1 - p) * pr C fun _ => True)
    (hd : (pr C fun s => bad s ∧ ¬ stopped s) = (1 - d) * pr C bad) (hp0 : 0 < p) (hp1 : p < 1) (hd0 : 0 < d)
    (h0 : 0 < pr C fun _ => True) (hH : 0 < H) (hc : 0 < c) :
    C.Prefers K O ↔ b - H ≤ a - c ∧ (1 - p) * c ≤ p * d * min H (a - (b - H)) := by
  have hk := C.chance_pos k
  have e1 : rarer C {v} (fun _ s => bad s) (fun _ s => bad s ∧ ¬ stopped s) =
      C.chance k * (pr C fun _ => True) * (p * d) := by
    unfold rarer; rw [sum_singleton, hd, hp, hch]; ring
  have e2 : load C {k} (fun _ s => ¬ bad s) = C.chance k * (pr C fun _ => True) * (1 - p) := by
    unfold load; rw [sum_singleton, hp']; ring
  have q1 : 0 < 1 - p := by linarith
  rw [h.kept_iff (by linarith) hc (by rw [e1]; positivity) (by rw [e2]; positivity), e1, e2]
  have em : min b a - (b - H) = min H (a - (b - H)) := by
    rcases le_total b a with r | r
    · rw [min_eq_left r, min_eq_left (by linarith)]; ring
    · rw [min_eq_right r, min_eq_right (by linarith)]
  rw [em, mul_assoc, mul_assoc (C.chance k * pr C fun _ => True)]
  exact and_congr_right fun _ => mul_le_mul_iff_of_pos_left (mul_pos hk h0)

theorem restriction_enough (h : Pays C K O T Q S S' E b (b - H) a c) (hba : b ≤ a) (hcH : c ≤ H) (hH : 0 < H) (hc : 0 < c)
    (hn : 0 < rarer C T S S') (hm : 0 < load C Q E) (hle : load C Q E * c ≤ rarer C T S S' * H) : C.Prefers K O :=
  (h.kept_iff (by linarith) hc hn hm).2 ⟨by linarith, by rwa [min_eq_left hba, sub_sub_cancel]⟩

end Restriction

noncomputable def table (c : ℝ) (k : Bool) (s : Fin 3) (x : Fin 5) : ℝ :=
  if x = 2 then (if k = false ∧ s.val = 0 then 2 else 6) else if x = 3 then (if k = true ∧ s.val < 2 then 6 - c else 6) else 4

theorem table_pays (c : ℝ) : Pays (SmallTable.mk (table c)) true false ({(2 : Fin 5)} : Finset (Fin 5)) ({(3 : Fin 5)} : Finset (Fin 5))
    (fun _ (s : Fin 3) => s.val < 2 ∧ s.val = 0) (fun _ _ => False) (fun _ (s : Fin 3) => s.val < 2) 6 (6 - 4) 6 c := by
  have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
  refine ⟨by decide, fun x hx s hs => ?_, fun x hx s hs => ?_, fun _ _ _ hs => hs.elim, fun x hx s _ => ?_, fun y hy s => ?_,
    fun y hy s hs => ?_, fun y hy s hs => ?_, fun s x h2 h3 => ?_⟩
  · rw [mem_singleton.1 hx]; show table c false s 2 = _
    simp [table, hs.2]; norm_num
  · have hs' : s.val ≠ 0 := fun e => hs ⟨by omega, e⟩
    rw [mem_singleton.1 hx]; show table c false s 2 = _
    simp only [table, hs', and_false, ite_true, ite_false]
  · rw [mem_singleton.1 hx]; show table c true s 2 = _
    simp [table]
  · rw [mem_singleton.1 hy]; show table c false s 3 = _
    simp [table, q]
  · rw [mem_singleton.1 hy]; show table c true s 3 = _
    simp only [table, q, hs, and_self, ite_true, ite_false]
  · rw [mem_singleton.1 hy]; show table c true s 3 = _
    simp only [table, q, hs, and_false, ite_true, ite_false]
  · rw [mem_singleton] at h2 h3
    show table c true s x = table c false s x
    simp [table, h2, h3]

theorem table_chances (c : ℝ) : (pr (SmallTable.mk (table c)) fun s : Fin 3 => s.val < 2 ∧ s.val = 0) = 1 ∧
    (pr (SmallTable.mk (table c)) fun s : Fin 3 => s.val < 2) = 2 := by
  have hp : ∀ A : Fin 3 → Prop, pr (SmallTable.mk (table c)) A = ∑ s : Fin 3, (1 : ℝ) * (open Classical in if A s then 1 else 0) :=
    fun A => rfl
  constructor <;> rw [hp, Fin.sum_univ_three] <;> norm_num

theorem table_verdicts : (SmallTable.mk (table 1)).Prefers true false ∧ ¬ (SmallTable.mk (table 3)).Prefers true false := by
  have hq : ∀ c, (pr (SmallTable.mk (table c)) fun s : Fin 3 => s.val < 2 ∧ s.val = 0) =
      1 / 2 * pr (SmallTable.mk (table c)) fun s : Fin 3 => s.val < 2 := fun c => by
    rw [(table_chances c).1, (table_chances c).2]; norm_num
  have h0 : ∀ c, 0 < pr (SmallTable.mk (table c)) fun s : Fin 3 => s.val < 2 := fun c => by rw [(table_chances c).2]; norm_num
  constructor
  · exact (disputed_iff (C := SmallTable.mk (table 1)) (x := (2 : Fin 5)) (y := (3 : Fin 5)) (u := 6) (w := 6) (H := 4) (c := 1)
      rfl (table_pays 1) (hq 1) (by norm_num) (h0 1) (by norm_num)
      (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  · intro h
    have := ((disputed_iff (C := SmallTable.mk (table 3)) (x := (2 : Fin 5)) (y := (3 : Fin 5)) (u := 6) (w := 6) (H := 4) (c := 3)
      rfl (table_pays 3) (hq 3) (by norm_num) (h0 3) (by norm_num)
      (by norm_num)).1 h).2
    norm_num at this

end Lex.BareOthersPay
