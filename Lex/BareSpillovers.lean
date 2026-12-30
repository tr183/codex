import Lex.WeightedSides
import Lex.ReturnShares
import Lex.BareCivilCases

namespace Lex.BareSpillovers

open Finset Contract Filter WeightedSides BareExchange

variable {W : World} {C : Contract W}

theorem gain_harm {l l' : C.Law} {F P : C.State → Finset W.Being} (hd : ∀ s, Disjoint (F s) (P s)) (hF : ∃ s, (F s).Nonempty) (hP : ∃ s, (P s).Nonempty) {y z g x : ℝ} (hg : 0 < g) (hx : 0 < x)
    (h1 : ∀ s, ∀ b ∈ F s, C.welfare l s b = y ∧ C.welfare l' s b = y + g) (h2 : ∀ s, ∀ b ∈ P s, C.welfare l s b = z ∧ C.welfare l' s b = z - x) (h3 : ∀ s b, b ∉ F s → b ∉ P s → C.welfare l s b = C.welfare l' s b) :
    (C.Prefers l l' ↔ z - x ≤ y ∧ mass C F * g ≤ mass C P * (min z (y + g) - (z - x))) ∧
      (C.Prefers l' l ↔ y ≤ z - x ∧ mass C P * x ≤ mass C F * (min (y + g) z - y)) ∧
      (mass C F * g < mass C P * x → (C.Superior l l' ↔ z - x ≤ y ∧ mass C F * g ≤ mass C P * (min z (y + g) - (z - x)))) ∧
      (mass C P * x < mass C F * g → (C.Superior l' l ↔ y ≤ z - x ∧ mass C P * x ≤ mass C F * (min (y + g) z - y))) := by
  have a : LawSides C l l' F P y z (y + g) (z - x) := ⟨hd, fun s b hb => (h1 s b hb).1, fun s b hb => (h2 s b hb).1, fun s b hb => (h1 s b hb).2, fun s b hb => (h2 s b hb).2, h3⟩
  have b : LawSides C l' l P F (z - x) (y + g) z y := Sides.symm a
  obtain ⟨s, i, hi⟩ := hF
  obtain ⟨t, j, hj⟩ := hP
  have mF : 0 < mass C F := mass_pos hi
  have mP : 0 < mass C P := mass_pos hj
  refine ⟨?_, ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [prefers_iff a mF (by linarith) (by linarith), add_sub_cancel_left]
  · rw [prefers_iff b mP (by linarith) (by linarith), sub_sub_cancel]
  · rw [superior_iff a mF (by linarith) (by linarith) (by rw [add_sub_cancel_left, sub_sub_cancel]; exact ht), add_sub_cancel_left]
  · rw [superior_iff b mP (by linarith) (by linarith) (by rw [add_sub_cancel_left, sub_sub_cancel]; exact ht), sub_sub_cancel]

theorem cap_iff {lCap lFree : C.Law} {F P : C.State → Finset W.Being} (hd : ∀ s, Disjoint (F s) (P s)) (hF : ∃ s, (F s).Nonempty) (hP : ∃ s, (P s).Nonempty) {y z g x : ℝ} (hg : 0 < g) (hx : 0 < x)
    (borrowers : ∀ s, ∀ b ∈ F s, C.welfare lCap s b = y ∧ C.welfare lFree s b = y + g) (bystanders : ∀ s, ∀ b ∈ P s, C.welfare lCap s b = z ∧ C.welfare lFree s b = z - x)
    (others : ∀ s b, b ∉ F s → b ∉ P s → C.welfare lCap s b = C.welfare lFree s b) :
    (C.Prefers lCap lFree ↔ z - x ≤ y ∧ mass C F * g ≤ mass C P * (min z (y + g) - (z - x))) ∧
      (C.Prefers lFree lCap ↔ y ≤ z - x ∧ mass C P * x ≤ mass C F * (min (y + g) z - y)) :=
  have h := gain_harm hd hF hP hg hx borrowers bystanders others
  ⟨h.1, h.2.1⟩

open Classical in

theorem loans_superior {lCap lFree : C.Law} {G : Finset W.Being} {m : W.Being} (hm : m ∉ G) {gain back : W.Being → C.State → ℝ} {lent : W.Being → ℝ}
    (hG : ∀ s, ∀ i ∈ G, C.welfare lFree s i = C.welfare lCap s i + gain i s) (hgain : ∀ s, ∀ i ∈ G, 0 ≤ gain i s)
    (hlender : ∀ s, C.welfare lFree s m = C.welfare lCap s m + ∑ i ∈ G, back i s - ∑ i ∈ G, lent i) (heven : ∀ s, ∑ i ∈ G, lent i ≤ ∑ i ∈ G, back i s)
    (hrest : ∀ s b, b ∉ G → b ≠ m → C.welfare lCap s b ≤ C.welfare lFree s b) :
    C.Prefers lFree lCap ∧ (((∃ s, ∃ i ∈ G, 0 < gain i s) ∨ ∃ s, ∑ i ∈ G, lent i < ∑ i ∈ G, back i s) → C.Superior lFree lCap ∧ (lFree ∈ C.feasible → ¬ C.Justified lCap)) := by
  have h : ∀ s b, C.welfare lCap s b ≤ C.welfare lFree s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [hG s b hb]; linarith [hgain s b hb]
    · by_cases hbm : b = m
      · subst hbm; rw [hlender]; linarith [heven s]
      · exact hrest s b hb hbm
  refine ⟨prefers_of_le h, fun hs => ?_⟩
  have hS : C.Superior lFree lCap := superior_of_paretoBetter ⟨h, by
    rcases hs with ⟨s, i, hi, hlt⟩ | ⟨s, hlt⟩
    · exact ⟨s, i, by rw [hG s i hi]; linarith⟩
    · exact ⟨s, m, by rw [hlender]; linarith⟩⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem defense_superior {lStrict lDef : C.Law} {G : Finset W.Being} {base : C.State → W.Being → ℝ} {h : W.Being → ℝ} {r ℓ κ : ℝ} (hS : ∀ s, ∀ b ∈ G, C.welfare lStrict s b = base s b - (1 + ℓ) * r)
    (hD : ∀ s, ∀ b ∈ G, C.welfare lDef s b = base s b - (1 + κ) * h b) (hown : ∀ b ∈ G, (1 + κ) * h b ≤ (1 + ℓ) * r) (hout : ∀ s, ∀ b ∉ G, C.welfare lStrict s b ≤ C.welfare lDef s b) :
    C.Prefers lDef lStrict ∧ ((∃ _ : C.State, ∃ b ∈ G, (1 + κ) * h b < (1 + ℓ) * r) → C.Superior lDef lStrict ∧ (lDef ∈ C.feasible → ¬ C.Justified lStrict)) := by
  have hle : ∀ s b, C.welfare lStrict s b ≤ C.welfare lDef s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [hS s b hb, hD s b hb]; linarith [hown b hb]
    · exact hout s b hb
  refine ⟨prefers_of_le hle, fun ⟨s, b, hb, hlt⟩ => ?_⟩
  have h1 : C.Superior lDef lStrict := superior_of_paretoBetter ⟨hle, s, b, by rw [hS s b hb, hD s b hb]; linarith⟩
  exact ⟨h1, fun hf => not_justified_of_superior hf h1⟩

theorem unlike_buyers {lStrict lDef : C.Law} {F P : C.State → Finset W.Being} (hd : ∀ s, Disjoint (F s) (P s)) (hF : ∃ s, (F s).Nonempty) (hP : ∃ s, (P s).Nonempty) {v p g x : ℝ} (hg : 0 < g) (hx : 0 < x)
    (low : ∀ s, ∀ b ∈ F s, C.welfare lStrict s b = v - p ∧ C.welfare lDef s b = v - (p - g)) (high : ∀ s, ∀ b ∈ P s, C.welfare lStrict s b = v - p ∧ C.welfare lDef s b = v - (p + x))
    (others : ∀ s b, b ∉ F s → b ∉ P s → C.welfare lStrict s b = C.welfare lDef s b) :
    ¬ C.Prefers lDef lStrict ∧ (C.Prefers lStrict lDef ↔ mass C F * g ≤ mass C P * x) := by
  have h := gain_harm (y := v - p) (z := v - p) hd hF hP hg hx (fun s b hb => ⟨(low s b hb).1, by rw [(low s b hb).2]; ring⟩) (fun s b hb => ⟨(high s b hb).1, by rw [(high s b hb).2]; ring⟩) others
  refine ⟨fun k => ?_, h.1.trans ?_⟩
  · linarith [(h.2.1.1 k).1]
  · rw [min_eq_left (by linarith : v - p ≤ v - p + g), sub_sub_cancel]
    exact and_iff_right (by linarith)

theorem all_or_imports {lAll lImp : C.Law} {H N : C.State → Finset W.Being} (hd : ∀ s, Disjoint (H s) (N s)) (hH : ∃ s, (H s).Nonempty) (hN : ∃ s, (N s).Nonempty) {y z c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (buyers : ∀ s, ∀ b ∈ H s, C.welfare lAll s b = y - c ∧ C.welfare lImp s b = y) (neighbors : ∀ s, ∀ b ∈ N s, C.welfare lAll s b = z ∧ C.welfare lImp s b = z - h)
    (others : ∀ s b, b ∉ H s → b ∉ N s → C.welfare lAll s b = C.welfare lImp s b) :
    (C.Prefers lAll lImp ↔ z - h ≤ y - c ∧ mass C H * c ≤ mass C N * (min z y - (z - h))) ∧
      (C.Prefers lImp lAll ↔ y - c ≤ z - h ∧ mass C N * h ≤ mass C H * (min y z - (y - c))) ∧
      (mass C H * c < mass C N * h → (C.Superior lAll lImp ↔ z - h ≤ y - c ∧ mass C H * c ≤ mass C N * (min z y - (z - h)))) ∧
      (mass C N * h < mass C H * c → (C.Superior lImp lAll ↔ y - c ≤ z - h ∧ mass C N * h ≤ mass C H * (min y z - (y - c)))) := by
  have k := gain_harm (y := y - c) (z := z) hd hH hN hc hh (fun s b hb => ⟨(buyers s b hb).1, by rw [(buyers s b hb).2]; ring⟩) neighbors others
  rwa [sub_add_cancel] at k

theorem none_or_imports {lNone lImp : C.Law} {B N : C.State → Finset W.Being} (hd : ∀ s, Disjoint (N s) (B s)) (hB : ∃ s, (B s).Nonempty) (hN : ∃ s, (N s).Nonempty) {x z c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (buyers : ∀ s, ∀ b ∈ B s, C.welfare lNone s b = x ∧ C.welfare lImp s b = x - c) (neighbors : ∀ s, ∀ b ∈ N s, C.welfare lNone s b = z - h ∧ C.welfare lImp s b = z)
    (others : ∀ s b, b ∉ N s → b ∉ B s → C.welfare lNone s b = C.welfare lImp s b) :
    (C.Prefers lNone lImp ↔ x - c ≤ z - h ∧ mass C N * h ≤ mass C B * (min x z - (x - c))) ∧
      (C.Prefers lImp lNone ↔ z - h ≤ x - c ∧ mass C B * c ≤ mass C N * (min z x - (z - h))) ∧
      (mass C N * h < mass C B * c → (C.Superior lNone lImp ↔ x - c ≤ z - h ∧ mass C N * h ≤ mass C B * (min x z - (x - c)))) ∧
      (mass C B * c < mass C N * h → (C.Superior lImp lNone ↔ z - h ≤ x - c ∧ mass C B * c ≤ mass C N * (min z x - (z - h)))) := by
  have k := gain_harm (y := z - h) (z := x) hd hN hB hh hc (fun s b hb => ⟨(neighbors s b hb).1, by rw [(neighbors s b hb).2]; ring⟩) buyers others
  rwa [sub_add_cancel] at k

theorem imports_only {lAll lNone lImp : C.Law} (hfA : lAll ∈ C.feasible) (hfN : lNone ∈ C.feasible) {H N B M : C.State → Finset W.Being} {y z x w c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hd : ∀ s, Disjoint (H s) (N s)) (hH : ∃ s, (H s).Nonempty) (hN : ∃ s, (N s).Nonempty) (hd' : ∀ s, Disjoint (M s) (B s)) (hB : ∃ s, (B s).Nonempty) (hM : ∃ s, (M s).Nonempty)
    (homeBuyers : ∀ s, ∀ b ∈ H s, C.welfare lAll s b = y - c ∧ C.welfare lImp s b = y) (homeNeighbors : ∀ s, ∀ b ∈ N s, C.welfare lAll s b = z ∧ C.welfare lImp s b = z - h)
    (homeOthers : ∀ s b, b ∉ H s → b ∉ N s → C.welfare lAll s b = C.welfare lImp s b)
    (importBuyers : ∀ s, ∀ b ∈ B s, C.welfare lNone s b = x ∧ C.welfare lImp s b = x - c) (importNeighbors : ∀ s, ∀ b ∈ M s, C.welfare lNone s b = w - h ∧ C.welfare lImp s b = w)
    (importOthers : ∀ s b, b ∉ M s → b ∉ B s → C.welfare lNone s b = C.welfare lImp s b)
    (hcase : (mass C H * c < mass C N * h ∧ z - h ≤ y - c ∧ mass C H * c ≤ mass C N * (min z y - (z - h))) ∨
      (mass C M * h < mass C B * c ∧ x - c ≤ w - h ∧ mass C M * h ≤ mass C B * (min x w - (x - c)))) : ¬ C.Justified lImp := by
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact not_justified_of_superior hfA (((all_or_imports hd hH hN hc hh homeBuyers homeNeighbors homeOthers).2.2.1 h1).2 h2)
  · exact not_justified_of_superior hfN (((none_or_imports hd' hB hM hc hh importBuyers importNeighbors importOthers).2.2.1 h1).2 h2)

theorem auction_term {φ : ℝ → ℝ} (hφ : Chooser φ) {b L u n d : ℝ} (hn : 0 ≤ n) (hcase : (max 0 (L - b) ≤ d ∧ u ≤ d + n) ∨ (d = 0 ∧ u = 0)) :
    φ (b + u) ≤ φ (max b L + n) + ReturnShares.sg φ L * (d - max 0 (L - b)) := by
  rcases hcase with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
  · have e : max b L = b + max 0 (L - b) := by rcases le_total b L with h | h
                                               · rw [max_eq_right h, max_eq_right (by linarith)]; ring
                                               · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    have k1 := hφ.1 (show b + u ≤ max b L + n + (d - max 0 (L - b)) by rw [e]; linarith)
    have k2 := ReturnShares.supergrad hφ.2 (max b L + n) (max b L + n + (d - max 0 (L - b)))
    have k3 := ReturnShares.sg_anti hφ.2 (show L ≤ max b L + n by linarith [le_max_right b L])
    rw [add_sub_cancel_left] at k2
    linarith [mul_le_mul_of_nonneg_right k3 (sub_nonneg.2 h1)]
  · rcases le_total b L with h | h
    · have k1 := ReturnShares.supergrad hφ.2 L b
      have k2 := hφ.1 (show L ≤ L + n by linarith)
      rw [max_eq_right h, max_eq_right (show 0 ≤ L - b by linarith), add_zero]
      linarith
    · rw [max_eq_left h, max_eq_left (show L - b ≤ 0 by linarith), sub_zero, mul_zero, add_zero, add_zero]
      exact hφ.1 (by linarith)

open Classical in

theorem auction_state {ι : Type*} {G : Finset ι} {φ : ℝ → ℝ} (hφ : Chooser φ) {b w : ι → ℝ} {j k : ι} (hk : k ∈ G) {p L : ℝ} (hpw : p ≤ w j) (hsec : ∀ i ∈ G, i ≠ j → w i ≤ p)
    (hL : ∑ i ∈ G, max 0 (L - b i) = p) : ∑ i ∈ G, φ (b i + if i = k then w i else 0) ≤ ∑ i ∈ G, φ (max (b i) L + if i = j then w i - p else 0) := by
  have h : ∀ i ∈ G, φ (b i + if i = k then w i else 0) ≤ φ (max (b i) L + if i = j then w i - p else 0) + ReturnShares.sg φ L * ((if i = k then p else 0) - max 0 (L - b i)) := fun i hi => by
    refine auction_term hφ (by split_ifs with e; exacts [by subst e; linarith, le_rfl]) ?_
    by_cases hik : i = k
    · refine Or.inl ⟨?_, ?_⟩
      · rw [ite_eq_left hik, ← hL]
        exact Finset.single_le_sum (f := fun i => max 0 (L - b i)) (fun i _ => le_max_left _ _) hi
      · rw [ite_eq_left hik, ite_eq_left hik]
        split_ifs with e
        · linarith
        · linarith [hsec i hi e]
    · exact Or.inr ⟨ite_eq_right hik, ite_eq_right hik⟩
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hL, Finset.sum_ite_eq' G k, ite_eq_left hk, sub_self, mul_zero, add_zero]

open Classical in

theorem auction_superior {l l' : C.Law} {G : Finset W.Being} {c₀ : ℝ} (hc : ∀ i ∈ G, C.chance i = c₀) {b w : C.State → W.Being → ℝ} {j k : C.State → W.Being} {p L : C.State → ℝ} (hj : ∀ s, j s ∈ G) (hk : ∀ s, k s ∈ G)
    (hpw : ∀ s, p s ≤ w s (j s)) (hsec : ∀ s, ∀ i ∈ G, i ≠ j s → w s i ≤ p s) (hL : ∀ s, ∑ i ∈ G, max 0 (L s - b s i) = p s)
    (hpermit : ∀ s, ∀ i ∈ G, C.welfare l s i = b s i + if i = k s then w s i else 0) (hauction : ∀ s, ∀ i ∈ G, C.welfare l' s i = max (b s i) (L s) + if i = j s then w s i - p s else 0)
    (hout : ∀ s i, i ∉ G → C.welfare l s i ≤ C.welfare l' s i) :
    C.Prefers l' l ∧ (((∃ s, w s (k s) < w s (j s)) ∨ ∃ s, ∃ i ∈ G, i ≠ k s ∧ b s i < L s) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := by
  have split : ∀ (v : C.Law) (φ : ℝ → ℝ), ∑ q ∈ posG C G, wtP C q * φ (lev C v q) = ∑ s ∈ C.states, C.prob s * c₀ * ∑ i ∈ G, φ (C.welfare v s i) := fun v φ => by
    rw [show posG C G = C.states ×ˢ G from rfl, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by show C.prob s * C.chance i * φ (C.welfare v s i) = _; rw [hc i hi]
  have weak : ∀ φ, Chooser φ → ∀ s, ∑ i ∈ G, φ (C.welfare l s i) ≤ ∑ i ∈ G, φ (C.welfare l' s i) := fun φ hφ s => by
    rw [Finset.sum_congr rfl fun i hi => congrArg φ (hpermit s i hi), Finset.sum_congr rfl fun i hi => congrArg φ (hauction s i hi)]
    exact auction_state hφ (hk s) (hpw s) (hsec s) (hL s)
  have hW : FiniteLots.Weak (posG C G) (wtP C) (lev C l') (lev C l) := fun φ hφ => by
    rw [split, split]
    have h0 : ∀ s, 0 ≤ C.prob s * c₀ := fun s => mul_nonneg (C.prob_pos s).le (by rw [← hc _ (hk s)]; exact (C.chance_pos _).le)
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (weak φ hφ s) (h0 s)
  refine ⟨prefers_of_table hout hW, fun hs => ?_⟩
  have strict : ∃ φ, Chooser φ ∧ ∃ s, ∑ i ∈ G, φ (C.welfare l s i) < ∑ i ∈ G, φ (C.welfare l' s i) := by
    rcases hs with ⟨s, hlt⟩ | ⟨s, i, hi, hik, hlt⟩
    · refine ⟨id, chooser_id, s, ?_⟩
      have e1 : ∑ i ∈ G, id (C.welfare l s i) = ∑ i ∈ G, b s i + w s (k s) := by
        rw [Finset.sum_congr rfl fun i hi => congrArg id (hpermit s i hi)]; simp only [id]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' G (k s), ite_eq_left (hk s)]
      have e2 : ∑ i ∈ G, id (C.welfare l' s i) = ∑ i ∈ G, b s i + w s (j s) := by
        have e3 : ∀ i ∈ G, id (C.welfare l' s i) = b s i + max 0 (L s - b s i) + if i = j s then w s i - p s else 0 := fun i hi => by
          rw [id, hauction s i hi]
          rcases le_total (b s i) (L s) with h | h
          · rw [max_eq_right h, max_eq_right (by linarith)]; ring
          · rw [max_eq_left h, max_eq_left (by linarith)]; ring
        rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, Finset.sum_add_distrib, hL, Finset.sum_ite_eq' G (j s), ite_eq_left (hj s)]; ring
      rw [e1, e2]; linarith
    · refine ⟨_, chooser_min (L s), s, Finset.sum_lt_sum (fun a ha => ?_) ⟨i, hi, ?_⟩⟩
      · refine (min_le_right _ _).trans (le_min ?_ le_rfl)
        rw [hauction s a ha]
        have : 0 ≤ (if a = j s then w s a - p s else 0) := by split_ifs with e; exacts [by subst e; linarith [hpw s], le_rfl]
        linarith [le_max_right (b s a) (L s)]
      · rw [hpermit s i hi, ite_eq_right hik, add_zero, min_eq_left hlt.le, hauction s i hi, max_eq_right hlt.le]
        have : 0 ≤ (if i = j s then w s i - p s else 0) := by split_ifs with e; exacts [by subst e; linarith [hpw s], le_rfl]
        exact lt_min (by linarith) hlt
  obtain ⟨φ, hφ, s, hlt⟩ := strict
  have hS : C.Superior l' l := superior_of_table hout ⟨hW, φ, hφ, by
    rw [split, split]
    have h0 : ∀ s, 0 < C.prob s * c₀ := fun s => mul_pos (C.prob_pos s) (by rw [← hc _ (hk s)]; exact C.chance_pos _)
    exact Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (weak φ hφ t) (h0 t).le) ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hlt (h0 s)⟩⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

noncomputable def wB : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 5 else 5 + 2) else if b = 1 then (if l then 8 else 8 - 4) else 0

theorem mass_mk {Law : Type} (w : Law → Fin 3 → Fin 5 → ℝ) (G : Finset (Fin 5)) : mass (SmallTable.mk w) (fun _ => G) = 3 * G.card := by
  show ∑ _s : Fin 3, ∑ _x ∈ G, (1 : ℝ) * 1 = _
  simp

theorem numbers_cap : (SmallTable.mk wB).Prefers true false ∧ ¬ (SmallTable.mk wB).Prefers false true := by
  have h := cap_iff (C := SmallTable.mk wB) (lCap := true) (lFree := false) (F := fun _ => ({0} : Finset (Fin 5))) (P := fun _ => ({1} : Finset (Fin 5))) (y := 5) (z := 8) (g := 2) (x := 4) (fun _ => by decide)
    ⟨(0 : Fin 3), 0, by decide⟩ ⟨(0 : Fin 3), 1, by decide⟩ (by norm_num) (by norm_num) (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by simp [wB], by simp [wB]⟩)
    (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by simp [wB], by simp [wB]⟩) (fun s b h0 h1 => by
      have e0 : b ≠ (0 : Fin 5) := fun e => h0 (Finset.mem_singleton.2 e)
      have e1 : b ≠ (1 : Fin 5) := fun e => h1 (Finset.mem_singleton.2 e)
      simp [wB, e0, e1])
  rw [mass_mk, mass_mk] at h
  exact ⟨h.1.2 (by norm_num), fun k => by have := (h.2.1 k).1; norm_num at this⟩

noncomputable def wR : Bool → Fin 3 → Fin 5 → ℝ := fun l s b => if b.val < 3 then (if l then 5 + (if s.val = b.val then 1 else 2) else 5) else if b = 3 then 20 else 0

theorem numbers_loans : (SmallTable.mk wR).Superior true false ∧ ¬ (SmallTable.mk wR).Justified false := by
  have e3 : ∀ f : Fin 5 → ℝ, ∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), f i = f 0 + (f 1 + f 2) := fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h := (loans_superior (C := SmallTable.mk wR) (lCap := false) (lFree := true) (G := ({0, 1, 2} : Finset (Fin 5))) (m := (3 : Fin 5)) (by decide) (gain := fun (i : Fin 5) (s : Fin 3) => if s.val = i.val then 1 else 2)
    (back := fun (i : Fin 5) (s : Fin 3) => if s.val = i.val then 0 else 6) (lent := fun _ => 4) (fun s i hi => by show wR _ s i = wR _ s i + _; fin_cases hi <;> simp [wR]) (fun s i _ => by split_ifs <;> norm_num)
    (fun s => by show wR true s 3 = wR false s 3 + _ - _; rw [e3, e3]; fin_cases s <;> norm_num [wR]) (fun s => by rw [e3, e3]; fin_cases s <;> norm_num)
    (fun s b hb h3 => by show wR _ s b ≤ wR _ s b; fin_cases b <;> simp_all [wR])).2 (Or.inl ⟨(0 : Fin 3), (0 : Fin 5), by decide, by norm_num⟩)
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

noncomputable def wD : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 ∨ b = 1 then (if l then 8 else 15 / 2) else 0

theorem numbers_alike : (SmallTable.mk wD).Superior true false ∧ ¬ (SmallTable.mk wD).Justified false := by
  have h := (defense_superior (C := SmallTable.mk wD) (lStrict := false) (lDef := true) (G := ({0, 1} : Finset (Fin 5))) (base := fun _ _ => 10) (h := fun _ => 2) (r := 2) (ℓ := 1 / 4) (κ := 0)
    (fun s b hb => by show wD _ s b = _; fin_cases hb <;> norm_num [wD]) (fun s b hb => by show wD _ s b = _; fin_cases hb <;> norm_num [wD]) (fun _ _ => by norm_num)
    (fun s b hb => by
      show wD _ s b ≤ wD _ s b
      have h0 : b ≠ 0 := fun e => hb (by subst e; decide)
      have h1 : b ≠ 1 := fun e => hb (by subst e; decide)
      simp [wD, h0, h1])).2 ⟨(0 : Fin 3), (0 : Fin 5), by decide, by norm_num⟩
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

noncomputable def wU : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 9 else 39 / 5) else if b = 1 then (if l then 7 else 39 / 5) else 0

theorem numbers_unlike : ¬ (SmallTable.mk wU).Prefers true false ∧ ¬ (SmallTable.mk wU).Prefers false true := by
  have h := unlike_buyers (C := SmallTable.mk wU) (lStrict := false) (lDef := true) (F := fun _ => ({0} : Finset (Fin 5))) (P := fun _ => ({1} : Finset (Fin 5))) (v := 10) (p := 11 / 5) (g := 6 / 5) (x := 4 / 5) (fun _ => by decide)
    ⟨(0 : Fin 3), 0, by decide⟩ ⟨(0 : Fin 3), 1, by decide⟩ (by norm_num) (by norm_num) (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wU], by norm_num [wU]⟩)
    (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wU], by norm_num [wU]⟩) (fun s b h0 h1 => by
      have e0 : b ≠ (0 : Fin 5) := fun e => h0 (Finset.mem_singleton.2 e)
      have e1 : b ≠ (1 : Fin 5) := fun e => h1 (Finset.mem_singleton.2 e)
      simp [wU, e0, e1])
  rw [mass_mk, mass_mk] at h
  exact ⟨h.1, fun k => by have := h.2.1 k; norm_num at this⟩

noncomputable def wI : Fin 3 → Fin 3 → Fin 5 → ℝ := fun l _ b =>
  if b = 0 then (if l = 0 then 9 else 10) else if b = 1 then (if l = 0 then 9 else 7) else if b = 2 then (if l = 1 then 10 else 9) else if b = 3 then (if l = 1 then 7 else 9) else 0

theorem numbers_imports : ¬ (SmallTable.mk wI).Justified 2 := by
  refine imports_only (C := SmallTable.mk wI) (lAll := (0 : Fin 3)) (lNone := (1 : Fin 3)) (lImp := (2 : Fin 3)) (Set.mem_univ _) (Set.mem_univ _) (H := fun _ => ({0} : Finset (Fin 5))) (N := fun _ => ({1} : Finset (Fin 5)))
    (B := fun _ => ({2} : Finset (Fin 5))) (M := fun _ => ({3} : Finset (Fin 5))) (y := 10) (z := 9) (x := 10) (w := 9) (c := 1) (h := 2) (by norm_num) (by norm_num) (fun _ => by decide) ⟨(0 : Fin 3), 0, by decide⟩ ⟨(0 : Fin 3), 1, by decide⟩
    (fun _ => by decide) ⟨(0 : Fin 3), 2, by decide⟩ ⟨(0 : Fin 3), 3, by decide⟩ (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wI], by norm_num [wI]⟩)
    (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wI], by norm_num [wI]⟩) (fun s b h0 h1 => by
      have e0 : b ≠ (0 : Fin 5) := fun e => h0 (Finset.mem_singleton.2 e)
      have e1 : b ≠ (1 : Fin 5) := fun e => h1 (Finset.mem_singleton.2 e)
      simp [wI, e0, e1])
    (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wI], by norm_num [wI]⟩) (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wI], by norm_num [wI]⟩) (fun s b h0 h1 => by
      have e0 : b ≠ (3 : Fin 5) := fun e => h0 (Finset.mem_singleton.2 e)
      have e1 : b ≠ (2 : Fin 5) := fun e => h1 (Finset.mem_singleton.2 e)
      simp [wI, e0, e1]) (Or.inl ?_)
  rw [mass_mk, mass_mk]
  norm_num

noncomputable def wJ : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 0 else 1) else if b = 1 ∨ b = 2 then (if l then 9 else 8) else 0

theorem numbers_imports_split : ¬ (SmallTable.mk wJ).Prefers true false ∧ ¬ (SmallTable.mk wJ).Prefers false true := by
  have h := all_or_imports (C := SmallTable.mk wJ) (lAll := true) (lImp := false) (H := fun _ => ({0} : Finset (Fin 5))) (N := fun _ => ({1, 2} : Finset (Fin 5))) (y := 1) (z := 9) (c := 1) (h := 1) (fun _ => by decide)
    ⟨(0 : Fin 3), 0, by decide⟩ ⟨(0 : Fin 3), 1, by decide⟩ (by norm_num) (by norm_num) (fun s b hb => by obtain rfl := Finset.mem_singleton.1 hb; exact ⟨by norm_num [wJ], by norm_num [wJ]⟩)
    (fun s b hb => by show wJ _ s b = _ ∧ wJ _ s b = _; fin_cases hb <;> norm_num [wJ]) (fun s b h0 h1 => by
      have e0 : b ≠ (0 : Fin 5) := fun e => h0 (Finset.mem_singleton.2 e)
      have e1 : b ≠ (1 : Fin 5) := fun e => h1 (by subst e; decide)
      have e2 : b ≠ (2 : Fin 5) := fun e => h1 (by subst e; decide)
      simp [wJ, e0, e1, e2])
  rw [mass_mk, mass_mk, show (({1, 2} : Finset (Fin 5)).card) = 2 from rfl] at h
  exact ⟨fun k => by have := (h.1.1 k).1; norm_num at this, fun k => by have := (h.2.1.1 k).2; norm_num at this⟩

noncomputable def wA : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 4 else 1) else if b = 1 then (if l then 5 else 8) else if b = 2 then (if l then 7 else 6) else 0

theorem numbers_auction : (SmallTable.mk wA).Superior true false ∧ ¬ (SmallTable.mk wA).Justified false := by
  have e3 : ∀ f : Fin 5 → ℝ, ∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), f i = f 0 + (f 1 + f 2) := fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h := (auction_superior (C := SmallTable.mk wA) (l := false) (l' := true) (G := ({0, 1, 2} : Finset (Fin 5))) (c₀ := 1) (fun _ _ => rfl) (b := fun _ (i : Fin 5) => if i = 0 then 1 else if i = 1 then 5 else 6)
    (w := fun _ (i : Fin 5) => if i = 0 then 0 else if i = 1 then 3 else 4) (j := fun _ => (2 : Fin 5)) (k := fun _ => (1 : Fin 5)) (p := fun _ => 3) (L := fun _ => 4) (fun _ => by decide) (fun _ => by decide) (fun _ => by norm_num)
    (fun s i hi hne => by fin_cases hi <;> first | (norm_num; done) | exact absurd rfl hne) (fun s => by rw [e3]; norm_num)
    (fun s i hi => by show wA _ s i = _; rcases (by simpa using hi : i = (0 : Fin 5) ∨ i = (1 : Fin 5) ∨ i = (2 : Fin 5)) with rfl | rfl | rfl <;> norm_num [wA, show ¬ (2 : Fin 5) = 1 from by decide])
    (fun s i hi => by show wA _ s i = _; rcases (by simpa using hi : i = (0 : Fin 5) ∨ i = (1 : Fin 5) ∨ i = (2 : Fin 5)) with rfl | rfl | rfl <;> simp [wA] <;> norm_num) (fun s i hi => by show wA _ s i ≤ wA _ s i; fin_cases i <;> simp_all [wA])).2
      (Or.inl ⟨(0 : Fin 3), by norm_num⟩)
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

end Lex.BareSpillovers
