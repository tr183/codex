import Lex.WeightedSides

namespace Lex.BareGainAndLoss

open Finset Contract WeightedSides

variable {W : World} {C : Contract W} {law none : C.Law} {F V : Finset W.Being} {E : C.State → Prop} {a g x L : ℝ}

structure Takes (C : Contract W) (law none : C.Law) (F V : Finset W.Being) (E : C.State → Prop) (a g x L : ℝ) : Prop where
  apart : Disjoint F V
  gain : ∀ s, E s → ∀ y ∈ F, C.welfare law s y = a + g
  start : ∀ s, E s → ∀ y ∈ F, C.welfare none s y = a
  harmed : ∀ s, E s → ∀ z ∈ V, C.welfare law s z = x
  whole : ∀ s, E s → ∀ z ∈ V, C.welfare none s z = x + L
  others : ∀ s y, (E s → y ∉ F ∧ y ∉ V) → C.welfare law s y = C.welfare none s y

noncomputable def share (C : Contract W) (G : Finset W.Being) : ℝ := ∑ y ∈ G, C.chance y

theorem share_pos {G : Finset W.Being} (h : G.Nonempty) : 0 < share C G := sum_pos (fun y _ => C.chance_pos y) h

theorem share_singleton (y : W.Being) : share C {y} = C.chance y := sum_singleton _ _

open Classical in

noncomputable def during (E : C.State → Prop) (G : Finset W.Being) (s : C.State) : Finset W.Being := if E s then G else ∅

theorem mem_during {G : Finset W.Being} {s : C.State} {y : W.Being} : y ∈ during E G s ↔ E s ∧ y ∈ G := by
  unfold during; by_cases h : E s <;> simp [h]

theorem mass_during (G : Finset W.Being) : WeightedSides.mass C (during E G) = WeightedSides.chanceOf C E * share C G := by
  classical
  unfold WeightedSides.mass WeightedSides.chanceOf share
  rw [sum_mul, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  unfold during
  by_cases h : E s <;> simp [h, mul_sum]

theorem chance_pos (hE : ∃ s, E s) : 0 < WeightedSides.chanceOf C E := by
  classical
  obtain ⟨s, hs⟩ := hE
  exact sum_pos (fun s _ => C.prob_pos s) ⟨s, mem_filter.2 ⟨C.mem_states s, hs⟩⟩

theorem Takes.sides (h : Takes C law none F V E a g x L) :
    LawSides C none law (during E F) (during E V) a (x + L) (a + g) x := by
  refine ⟨fun s => ?_, fun s y hy => ?_, fun s y hy => ?_, fun s y hy => ?_, fun s y hy => ?_, fun s y h1 h2 => ?_⟩
  · rw [disjoint_left]; intro y h1 h2
    exact disjoint_left.1 h.apart (mem_during.1 h1).2 (mem_during.1 h2).2
  · exact h.start s (mem_during.1 hy).1 y (mem_during.1 hy).2
  · exact h.whole s (mem_during.1 hy).1 y (mem_during.1 hy).2
  · exact h.gain s (mem_during.1 hy).1 y (mem_during.1 hy).2
  · exact h.harmed s (mem_during.1 hy).1 y (mem_during.1 hy).2
  · exact (h.others s y fun hs => ⟨fun k => h1 (mem_during.2 ⟨hs, k⟩), fun k => h2 (mem_during.2 ⟨hs, k⟩)⟩).symm

theorem Takes.none_iff (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hF : F.Nonempty) (hg : 0 < g) (hL : 0 < L) :
    C.Prefers none law ↔ x ≤ a ∧ share C F * g ≤ share C V * min L (a + g - x) := by
  have hc := chance_pos hE
  rw [WeightedSides.prefers_iff h.sides (by rw [mass_during]; exact mul_pos hc (share_pos hF)) (by linarith) (by linarith),
    mass_during, mass_during, add_sub_cancel_left, mul_assoc, mul_assoc]
  have e : min (x + L) (a + g) - x = min L (a + g - x) := by rw [← min_sub_sub_right, add_sub_cancel_left]
  rw [e]
  exact and_congr_right fun _ => mul_le_mul_iff_of_pos_left hc

theorem Takes.law_iff (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hV : V.Nonempty) (hg : 0 < g) (hL : 0 < L) :
    C.Prefers law none ↔ a ≤ x ∧ share C V * L ≤ share C F * min g (x + L - a) := by
  have hc := chance_pos hE
  rw [WeightedSides.prefers_iff h.sides.symm (by rw [mass_during]; exact mul_pos hc (share_pos hV)) (by linarith) (by linarith),
    mass_during, mass_during, add_sub_cancel_left, mul_assoc, mul_assoc]
  have e : min (a + g) (x + L) - a = min g (x + L - a) := by rw [← min_sub_sub_right, add_sub_cancel_left]
  rw [e]
  exact and_congr_right fun _ => mul_le_mul_iff_of_pos_left hc

theorem both_iff {f v : ℝ} (hf : 0 < f) (hv : 0 < v) (hg : 0 < g) (hL : 0 < L) :
    ((x ≤ a ∧ f * g ≤ v * min L (a + g - x)) ∧ (a ≤ x ∧ v * L ≤ f * min g (x + L - a))) ↔ f = v ∧ x = a ∧ g = L := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have e : x = a := le_antisymm h1 h3
    subst e
    rw [add_sub_cancel_left] at h2 h4
    rcases le_total L g with q | q
    · rw [min_eq_left q] at h2; rw [min_eq_right q] at h4
      have h5 : v ≤ f := le_of_mul_le_mul_right h4 hL
      have h6 : f * g ≤ f * L := h2.trans (mul_le_mul_of_nonneg_right h5 hL.le)
      have e : g = L := le_antisymm (le_of_mul_le_mul_left h6 hf) q
      subst e
      exact ⟨le_antisymm (le_of_mul_le_mul_right h2 hg) h5, rfl, rfl⟩
    · rw [min_eq_right q] at h2; rw [min_eq_left q] at h4
      have h5 : f ≤ v := le_of_mul_le_mul_right h2 hg
      have h6 : v * L ≤ v * g := h4.trans (mul_le_mul_of_nonneg_right h5 hg.le)
      have e : g = L := le_antisymm q (le_of_mul_le_mul_left h6 hv)
      subst e
      exact ⟨le_antisymm h5 (le_of_mul_le_mul_right h4 hg), rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [add_sub_cancel_left, min_self]
    exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

theorem Takes.none_alone_iff (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hF : F.Nonempty) (hV : V.Nonempty)
    (hg : 0 < g) (hL : 0 < L) :
    C.Superior none law ↔ (x ≤ a ∧ share C F * g ≤ share C V * min L (a + g - x)) ∧
      ¬ (share C F = share C V ∧ x = a ∧ g = L) := by
  rw [WeightedSides.superior_iff_not h.sides, h.none_iff hE hF hg hL, h.law_iff hE hV hg hL,
    ← both_iff (share_pos hF) (share_pos hV) hg hL]
  exact ⟨fun k => ⟨k.1, fun q => k.2 q.2⟩, fun k => ⟨k.1, fun q => k.2 ⟨k.1, q⟩⟩⟩

theorem Takes.law_alone_iff (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hF : F.Nonempty) (hV : V.Nonempty)
    (hg : 0 < g) (hL : 0 < L) :
    C.Superior law none ↔ (a ≤ x ∧ share C V * L ≤ share C F * min g (x + L - a)) ∧
      ¬ (share C F = share C V ∧ x = a ∧ g = L) := by
  rw [WeightedSides.superior_iff_not h.sides.symm, h.none_iff hE hF hg hL, h.law_iff hE hV hg hL,
    ← both_iff (share_pos hF) (share_pos hV) hg hL]
  exact ⟨fun k => ⟨k.1, fun q => k.2 q.1⟩, fun k => ⟨k.1, fun q => k.2 ⟨q, k.1⟩⟩⟩

theorem Takes.none_alone_of_equal (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hF : F.Nonempty) (hV : V.Nonempty)
    (hg : 0 < g) (hL : 0 < L) (hw : share C F = share C V) :
    C.Superior none law ↔ g ≤ L ∧ x ≤ a ∧ ¬ (x = a ∧ g = L) := by
  have hf := share_pos (C := C) hV
  rw [h.none_alone_iff hE hF hV hg hL, hw]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(le_of_mul_le_mul_left h2 hf).trans (min_le_left _ _), h1, fun q => h3 ⟨rfl, q⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, mul_le_mul_of_nonneg_left (le_min h1 (by linarith)) hf.le⟩, fun q => h3 q.2⟩

theorem Takes.law_alone_of_equal (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hF : F.Nonempty) (hV : V.Nonempty)
    (hg : 0 < g) (hL : 0 < L) (hw : share C F = share C V) :
    C.Superior law none ↔ L ≤ g ∧ a ≤ x ∧ ¬ (x = a ∧ g = L) := by
  have hf := share_pos (C := C) hV
  rw [h.law_alone_iff hE hF hV hg hL, hw]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(le_of_mul_le_mul_left h2 hf).trans (min_le_left _ _), h1, fun q => h3 ⟨rfl, q⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, mul_le_mul_of_nonneg_left (le_min h1 (by linarith)) hf.le⟩, fun q => h3 q.2⟩

theorem Takes.not_justified_of_equal (h : Takes C law none F V E a g x L) (hE : ∃ s, E s) (hF : F.Nonempty) (hV : V.Nonempty)
    (hg : 0 < g) (hL : 0 < L) (hw : share C F = share C V) (hf : none ∈ C.feasible) (h1 : g ≤ L) (h2 : x ≤ a)
    (h3 : ¬ (x = a ∧ g = L)) : ¬ C.Justified law := fun q =>
  q.2 none hf ((h.none_alone_of_equal hE hF hV hg hL hw).2 ⟨h1, h2, h3⟩)

section Land

variable {leave give : C.Law} {owners people : Finset W.Being} {X y v w : ℝ}

theorem share_of_equal {G : Finset W.Being} (hw : ∀ z ∈ G, C.chance z = w) : share C G = #G * w := by
  unfold share; rw [sum_congr rfl hw, sum_const, nsmul_eq_mul]

theorem land_left_iff (h : Takes C give leave people owners (fun _ => True) y (v / #people) (X - v / #owners) (v / #owners))
    (hs : Nonempty C.State) (hp : people.Nonempty) (ho : owners.Nonempty) (hv : 0 < v)
    (hwp : ∀ z ∈ people, C.chance z = w) (hwo : ∀ z ∈ owners, C.chance z = w) :
    C.Prefers leave give ↔ X - min (v / #owners) (v / #people) ≤ y := by
  have np : (0 : ℝ) < #people := Nat.cast_pos.2 (card_pos.2 hp)
  have no : (0 : ℝ) < #owners := Nat.cast_pos.2 (card_pos.2 ho)
  obtain ⟨z, hz⟩ := hp
  have hw : 0 < w := hwp z hz ▸ C.chance_pos z
  rw [h.none_iff (hs.elim fun s => ⟨s, trivial⟩) ⟨z, hz⟩ (div_pos hv np) (div_pos hv no), share_of_equal hwp, share_of_equal hwo]
  have e1 : (#people : ℝ) * w * (v / #people) = w * v := by field_simp
  have e2 : (#owners : ℝ) * w * (v / #owners) = w * v := by field_simp
  have key : (#people : ℝ) * w * (v / #people) ≤ #owners * w * min (v / #owners) (y + v / #people - (X - v / #owners)) ↔
      X - v / #people ≤ y := by
    rw [e1, ← e2, mul_le_mul_iff_of_pos_left (mul_pos no hw), le_min_iff, and_iff_right le_rfl]
    exact ⟨fun q => by linarith, fun q => by linarith⟩
  rw [key]
  rcases le_total (v / (#owners : ℝ)) (v / #people) with q | q
  · rw [min_eq_left q]; exact ⟨fun r => r.1, fun r => ⟨r, by linarith⟩⟩
  · rw [min_eq_right q]; exact ⟨fun r => r.2, fun r => ⟨by linarith, r⟩⟩

theorem land_given_iff (h : Takes C give leave people owners (fun _ => True) y (v / #people) (X - v / #owners) (v / #owners))
    (hs : Nonempty C.State) (hp : people.Nonempty) (ho : owners.Nonempty) (hv : 0 < v)
    (hwp : ∀ z ∈ people, C.chance z = w) (hwo : ∀ z ∈ owners, C.chance z = w) :
    C.Prefers give leave ↔ y ≤ X - max (v / #owners) (v / #people) := by
  have np : (0 : ℝ) < #people := Nat.cast_pos.2 (card_pos.2 hp)
  have no : (0 : ℝ) < #owners := Nat.cast_pos.2 (card_pos.2 ho)
  obtain ⟨z, hz⟩ := hp
  have hw : 0 < w := hwp z hz ▸ C.chance_pos z
  rw [h.law_iff (hs.elim fun s => ⟨s, trivial⟩) ho (div_pos hv np) (div_pos hv no), share_of_equal hwp, share_of_equal hwo]
  have e1 : (#people : ℝ) * w * (v / #people) = w * v := by field_simp
  have e2 : (#owners : ℝ) * w * (v / #owners) = w * v := by field_simp
  have key : (#owners : ℝ) * w * (v / #owners) ≤ #people * w * min (v / #people) (X - v / #owners + v / #owners - y) ↔
      y ≤ X - v / #people := by
    rw [e2, ← e1, mul_le_mul_iff_of_pos_left (mul_pos np hw), le_min_iff, and_iff_right le_rfl]
    exact ⟨fun q => by linarith, fun q => by linarith⟩
  rw [key]
  rcases le_total (v / (#owners : ℝ)) (v / #people) with q | q
  · rw [max_eq_right q]; exact ⟨fun r => r.2, fun r => ⟨by linarith, r⟩⟩
  · rw [max_eq_left q]; exact ⟨fun r => r.1, fun r => ⟨r, by linarith⟩⟩

end Land

section Consent

variable {consent taking : C.Law} {A B : Finset W.Being} {u r S p : ℝ}

theorem consent_iff (h : Takes C taking consent A B E (u + S - p) p r p) (hE : ∃ s, E s) (hA : A.Nonempty)
    (hp : 0 < p) (hw : share C A = share C B) : C.Prefers consent taking ↔ r + p ≤ u + S := by
  have hf := share_pos (C := C) hA
  rw [h.none_iff hE hA hp hp, ← hw, mul_le_mul_iff_of_pos_left hf, le_min_iff]
  exact ⟨fun q => by linarith [q.1], fun q => ⟨by linarith, le_rfl, by linarith⟩⟩

theorem taking_alone_iff (h : Takes C taking consent A B E (u + S - p) p r p) (hE : ∃ s, E s) (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < p) (hw : share C A = share C B) : C.Superior taking consent ↔ u + S < r + p := by
  have hf := share_pos (C := C) hA
  rw [h.law_alone_iff hE hA hB hp hp, ← hw, mul_le_mul_iff_of_pos_left hf, le_min_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    rcases lt_or_eq_of_le h1 with q | q
    · linarith
    · exact absurd ⟨rfl, q.symm, rfl⟩ h2
  · exact fun q => ⟨⟨by linarith, le_rfl, by linarith⟩, fun k => by linarith [k.2.1]⟩

end Consent

theorem equal_shares_alone_iff {equal keep : C.Law} {o k : W.Being} {b h : ℝ} (hok : o ≠ k) (hch : C.chance o = C.chance k)
    (hs : Nonempty C.State) (hh : 0 < h) (ko : ∀ s, C.welfare keep s o = b + h) (kk : ∀ s, C.welfare keep s k = a)
    (eo : ∀ s, C.welfare equal s o = b + h / 2) (ek : ∀ s, C.welfare equal s k = a + h / 2)
    (hrest : ∀ s y, y ≠ o → y ≠ k → C.welfare keep s y = C.welfare equal s y) :
    C.Superior equal keep ↔ a < b + h / 2 := by
  have t : Takes C keep equal {o} {k} (fun _ => True) (b + h / 2) (h / 2) a (h / 2) :=
    ⟨by simpa using hok, fun s _ y hy => by rw [mem_singleton.1 hy, ko]; ring, fun s _ y hy => by rw [mem_singleton.1 hy, eo],
      fun s _ y hy => by rw [mem_singleton.1 hy, kk], fun s _ y hy => by rw [mem_singleton.1 hy, ek],
      fun s y hy => hrest s y (by simpa using (hy trivial).1) (by simpa using (hy trivial).2)⟩
  rw [t.none_alone_of_equal (hs.elim fun s => ⟨s, trivial⟩) (singleton_nonempty _) (singleton_nonempty _) (by linarith)
    (by linarith) (by rw [share_singleton, share_singleton, hch])]
  exact ⟨fun q => lt_of_le_of_ne q.2.1 fun e => q.2.2 ⟨e, rfl⟩, fun q => ⟨le_rfl, q.le, fun e => q.ne e.1⟩⟩

section Bill

variable {bill : ℝ → C.Law} {t : W.Being} {Q : Finset W.Being} {X D b : ℝ}

structure Bill (C : Contract W) (bill : ℝ → C.Law) (t : W.Being) (Q : Finset W.Being) (E : C.State → Prop) (X D b : ℝ) : Prop where
  outside : t ∉ Q
  some_payer : Q.Nonempty
  alike : ∀ y ∈ Q, C.chance y = C.chance t
  own : ∀ σ s, E s → C.welfare (bill σ) s t = X - (1 - σ) * D
  part : ∀ σ s, E s → ∀ y ∈ Q, C.welfare (bill σ) s y = b - σ * D / #Q
  others : ∀ σ s y, (E s → y ≠ t ∧ y ∉ Q) → C.welfare (bill σ) s y = C.welfare (bill 0) s y

theorem Bill.takes (h : Bill C bill t Q E X D b) (σ : ℝ) :
    Takes C (bill σ) (bill 0) {t} Q E (X - D) (σ * D) (b - σ * D / #Q) (σ * D / #Q) :=
  ⟨by simpa using h.outside, fun s hs y hy => by rw [mem_singleton.1 hy, h.own σ s hs]; ring,
    fun s hs y hy => by rw [mem_singleton.1 hy, h.own 0 s hs]; ring, fun s hs y hy => h.part σ s hs y hy,
    fun s hs y hy => by rw [h.part 0 s hs y hy]; ring,
    fun s y hy => h.others σ s y fun hs => ⟨by simpa using (hy hs).1, (hy hs).2⟩⟩

theorem Bill.share_payers (h : Bill C bill t Q E X D b) : share C Q = #Q * C.chance t := share_of_equal h.alike

theorem Bill.card (h : Bill C bill t Q E X D b) : (1 : ℝ) ≤ #Q := Nat.one_le_cast.2 (card_pos.2 h.some_payer)

theorem own_cost_alone_iff (h : Bill C bill t Q E X D b) (hE : ∃ s, E s) (hD : 0 < D) :
    (∀ σ, 0 < σ → σ ≤ 1 → C.Superior (bill 0) (bill σ)) ↔ b ≤ X - D := by
  have m1 := h.card
  have m0 : (0 : ℝ) < #Q := by linarith
  have ht := C.chance_pos t
  have key : ∀ σ, 0 < σ → (C.Superior (bill 0) (bill σ) ↔ (b - σ * D / #Q ≤ X - D ∧ b ≤ X - D + σ * D) ∧
      ¬ (share C {t} = share C Q ∧ b - σ * D / #Q = X - D ∧ σ * D = σ * D / #Q)) := by
    intro σ hσ
    have hσD := mul_pos hσ hD
    rw [(h.takes σ).none_alone_iff hE (singleton_nonempty _) h.some_payer hσD (div_pos hσD m0)]
    refine and_congr_left fun _ => and_congr_right fun _ => ?_
    rw [share_singleton, h.share_payers]
    have e : C.chance t * (σ * D) = #Q * C.chance t * (σ * D / #Q) := by field_simp
    rw [e, mul_le_mul_iff_of_pos_left (mul_pos m0 ht), le_min_iff, and_iff_right le_rfl]
    exact ⟨fun q => by linarith, fun q => by linarith⟩
  constructor
  · intro H
    by_contra hc
    push Not at hc
    have hd : 0 < b - (X - D) := by linarith
    obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ * D < b - (X - D) := by
      refine ⟨min 1 ((b - (X - D)) / (2 * D)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
      calc min 1 ((b - (X - D)) / (2 * D)) * D ≤ (b - (X - D)) / (2 * D) * D :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
        _ = (b - (X - D)) / 2 := by field_simp
        _ < _ := by linarith
    linarith [((key σ h0).1 (H σ h0 h1)).1.2]
  · intro hb σ h0 _
    have h1 := mul_pos h0 hD
    have h2 := div_pos h1 m0
    exact (key σ h0).2 ⟨⟨by linarith, by linarith⟩, fun q => by linarith [q.2.1]⟩

theorem some_share_better (h : Bill C bill t Q E X D b) (hE : ∃ s, E s) (hD : 0 < D) (hb : X - D < b) :
    ∃ σ, 0 < σ ∧ σ ≤ 1 ∧ C.Superior (bill σ) (bill 0) := by
  have m1 := h.card
  have m0 : (0 : ℝ) < #Q := by linarith
  have ht := C.chance_pos t
  have hd : 0 < b - (X - D) := by linarith
  obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ * D < b - (X - D) := by
    refine ⟨min 1 ((b - (X - D)) / (2 * D)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc min 1 ((b - (X - D)) / (2 * D)) * D ≤ (b - (X - D)) / (2 * D) * D :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = (b - (X - D)) / 2 := by field_simp
      _ < _ := by linarith
  refine ⟨σ, h0, h1, ?_⟩
  have hσD := mul_pos h0 hD
  have h3 : σ * D / #Q ≤ σ * D := div_le_self hσD.le m1
  rw [(h.takes σ).law_alone_iff hE (singleton_nonempty _) h.some_payer hσD (div_pos hσD m0)]
  refine ⟨⟨by linarith, ?_⟩, fun q => by linarith [q.2.1]⟩
  rw [share_singleton, h.share_payers]
  have e : #Q * C.chance t * (σ * D / #Q) = C.chance t * (σ * D) := by field_simp
  rw [e, mul_le_mul_iff_of_pos_left ht]
  exact le_min le_rfl (by linarith)

end Bill

noncomputable def table (a g x L : ℝ) (k : Bool) (s : Fin 3) (y : Fin 5) : ℝ :=
  if y = 2 then (if k = true ∧ s.val = 0 then a + g else a) else if y = 3 then (if k = true ∧ s.val = 0 then x else x + L) else 4

theorem table_takes (a g x L : ℝ) : Takes (SmallTable.mk (table a g x L)) true false ({(2 : Fin 5)} : Finset (Fin 5))
    ({(3 : Fin 5)} : Finset (Fin 5)) (fun s : Fin 3 => s.val = 0) a g x L := by
  have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
  refine ⟨by decide, fun s hs y hy => ?_, fun s _ y hy => ?_, fun s hs y hy => ?_, fun s _ y hy => ?_, fun s y hy => ?_⟩
  · rw [mem_singleton.1 hy]; show table a g x L true s 2 = _
    simp [table, hs]
  · rw [mem_singleton.1 hy]; show table a g x L false s 2 = _
    simp [table]
  · rw [mem_singleton.1 hy]; show table a g x L true s 3 = _
    simp [table, hs, q]
  · rw [mem_singleton.1 hy]; show table a g x L false s 3 = _
    simp [table, q]
  · show table a g x L true s y = table a g x L false s y
    by_cases hs : s.val = 0
    · have h1 : y ≠ (2 : Fin 5) := by simpa using (hy hs).1
      have h2 : y ≠ (3 : Fin 5) := by simpa using (hy hs).2
      simp [table, h1, h2]
    · simp [table, hs]

theorem table_verdicts : (SmallTable.mk (table 5 1 2 3)).Superior false true ∧
    ¬ (SmallTable.mk (table 1 1 6 3)).Superior false true := by
  have hE : ∃ s : Fin 3, s.val = 0 := ⟨0, rfl⟩
  have hw : ∀ a g x L, share (SmallTable.mk (table a g x L)) ({(2 : Fin 5)} : Finset (Fin 5)) =
      share (SmallTable.mk (table a g x L)) ({(3 : Fin 5)} : Finset (Fin 5)) := fun a g x L => by
    unfold share; rw [sum_singleton, sum_singleton]
  constructor
  · exact ((table_takes 5 1 2 3).none_alone_of_equal hE (singleton_nonempty _) (singleton_nonempty _) (by norm_num)
      (by norm_num) (hw 5 1 2 3)).2 (by norm_num)
  · intro h
    have := (((table_takes 1 1 6 3).none_alone_of_equal hE (singleton_nonempty _) (singleton_nonempty _) (by norm_num)
      (by norm_num) (hw 1 1 6 3)).1 h).2.1
    norm_num at this

noncomputable def billTable (σ : ℝ) (_ : Fin 3) (y : Fin 5) : ℝ :=
  if y = 2 then 6 - (1 - σ) * 2 else if y = 3 then 3 - σ * 2 / 1 else 4

theorem bill_example : ∀ σ, 0 < σ → σ ≤ 1 → (SmallTable.mk billTable).Superior 0 σ := by
  have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
  have h : Bill (SmallTable.mk billTable) (fun σ : ℝ => σ) (2 : Fin 5) ({(3 : Fin 5)} : Finset (Fin 5)) (fun _ : Fin 3 => True) 6 2 3 := by
    refine ⟨by decide, singleton_nonempty _, fun _ _ => rfl, fun σ s _ => ?_, fun σ s _ y hy => ?_, fun σ s y hy => ?_⟩
    · show billTable σ s 2 = _
      simp [billTable]
    · rw [mem_singleton.1 hy, card_singleton]; show billTable σ s 3 = _
      simp [billTable, q]
    · show billTable σ s y = billTable 0 s y
      have h1 := (hy trivial).1
      have h2 : y ≠ (3 : Fin 5) := by simpa using (hy trivial).2
      simp [billTable, h1, h2]
  exact (own_cost_alone_iff h ⟨(0 : Fin 3), trivial⟩ (by norm_num)).2 (by norm_num)

end Lex.BareGainAndLoss
