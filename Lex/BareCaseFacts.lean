import Lex.BareGroups
import Lex.BareOldCases
import Lex.BareSanctions
import Lex.DerivedCivilII
import Lex.CivilGapsII
import Lex.StandardsBurdens
import Lex.APGRows

namespace Lex.BareCaseFacts

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts

variable {W : World} {C : Contract W} {l l' : C.Law}

section Sanction

variable {base h h' x y : C.State → W.Being → ℝ}

theorem nothing_prevented (hl : ∀ s b, C.welfare l s b = base s b - h s b - y s b)
    (hl' : ∀ s b, C.welfare l' s b = base s b - h' s b - x s b) (hprev : ∀ s b, h' s b ≤ h s b)
    (hx : ∀ s b, x s b ≤ y s b) (hs : ∃ s b, x s b < y s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h1 : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by rw [hl, hl']; linarith [hprev s b, hx s b]
  have h2 : ∃ s b, C.welfare l s b < C.welfare l' s b := by
    obtain ⟨s, b, hb⟩ := hs
    exact ⟨s, b, by rw [hl, hl']; linarith [hprev s b]⟩
  exact ⟨superior_of_paretoBetter ⟨h1, h2⟩, fun hf => excess_not_justified hf h1 h2⟩

theorem nothing_prevented_avg {cap : W.Being → Prop} (hl : ∀ s b, C.welfare l s b = base s b - h s b - y s b)
    (hl' : ∀ s b, C.welfare l' s b = base s b - h' s b - x s b) (hprev : ∀ s b, h' s b ≤ h s b)
    (hx : ∀ s b, x s b ≤ y s b) (hs : ∃ s b, x s b < y s b) (hf : l' ∈ C.feasible) :
    ¬ APCommonFactor.JustifiedF C cap (APCommonFactor.kG C) l := by
  refine BareSanctions.idle_avg hf (fun s b => by rw [hl, hl']; linarith [hprev s b, hx s b]) ?_
  obtain ⟨s, b, hb⟩ := hs
  exact ⟨s, b, by rw [hl, hl']; linarith [hprev s b]⟩

theorem secret_excess {z : C.State → W.Being → ℝ} (hact : C.act l = C.act l')
    (hsame : C.act l = C.act l' → ∀ s b, C.welfare l s b = C.welfare l' s b - z s b) (hz : ∀ s b, 0 ≤ z s b)
    (hs : ∃ s b, 0 < z s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  nothing_prevented (base := C.welfare l') (h := fun _ _ => 0) (h' := fun _ _ => 0) (x := fun _ _ => 0) (y := z)
    (fun s b => by rw [hsame hact]; ring) (fun s b => by ring) (fun _ _ => le_rfl) hz hs

theorem secret_excess_avg {cap : W.Being → Prop} {z : C.State → W.Being → ℝ} (hact : C.act l = C.act l')
    (hsame : C.act l = C.act l' → ∀ s b, C.welfare l s b = C.welfare l' s b - z s b) (hz : ∀ s b, 0 ≤ z s b)
    (hs : ∃ s b, 0 < z s b) (hf : l' ∈ C.feasible) :
    ¬ APCommonFactor.JustifiedF C cap (APCommonFactor.kG C) l :=
  nothing_prevented_avg (base := C.welfare l') (h := fun _ _ => 0) (h' := fun _ _ => 0) (x := fun _ _ => 0) (y := z)
    (fun s b => by rw [hsame hact]; ring) (fun s b => by ring) (fun _ _ => le_rfl) hz hs hf

theorem secret_of_old {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S) (l : C.Law) :
    C.act l = C.act (S.prosp l) ∧ ∀ s b, C.welfare l s b =
      C.welfare (S.prosp l) s b - (S.sanction l s b - min (S.sanction l s b) (S.prescribed l s b)) := by
  obtain ⟨out, hout⟩ := hC.outcome
  exact ⟨(DueProcess.deters_nothing hA l).symm, fun s b => by
    rw [hout, hout, S.sanction_prosp, DueProcess.deters_nothing hA l]; ring⟩

theorem least_enough {l₀ : C.Law} (h0 : l₀ ∈ C.feasible) {harm pen : C.Law → C.State → W.Being → ℝ}
    (hw : ∀ k ∈ C.feasible, ∀ s b, C.welfare k s b = base s b - harm k s b - pen k s b) {S : Finset W.Being}
    (hS : ∀ k ∈ C.feasible, ∀ s b, b ∉ S → harm k s b = harm l₀ s b ∧ pen k s b = pen l₀ s b)
    (hm : ∀ k ∈ C.feasible, k = l₀ ∨
      ((∀ s b, harm l₀ s b ≤ harm k s b ∧ pen l₀ s b ≤ pen k s b) ∧ ∃ s b, pen l₀ s b < pen k s b) ∨
      net C S (pen l₀) (pen k) < net C S (harm k) (harm l₀)) : C.Justified l₀ := by
  refine (BareSanctions.least_sufficient h0 fun k hk => ?_).1
  rcases hm k hk with h | ⟨h, s, b, hb⟩ | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨fun s b => ?_, s, b, ?_⟩)
    · rw [hw k hk, hw l₀ h0]; linarith [(h s b).1, (h s b).2]
    · rw [hw k hk, hw l₀ h0]; linarith [(h s b).1]
  · refine Or.inr (Or.inr ⟨S, fun s b hb => ?_, ?_⟩)
    · rw [hw k hk, hw l₀ h0, (hS k hk s b hb).1, (hS k hk s b hb).2]
    · have e : net C S (C.welfare k) (C.welfare l₀) = net C S (pen l₀) (pen k) - net C S (harm k) (harm l₀) := by
        unfold net
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hw k hk, hw l₀ h0]; ring
      rw [e]; linarith

end Sanction

section Blows

variable {P : Finset W.Being} {q L : W.Being → ℝ} {wr wr' : W.Being → C.State → Prop}

open Classical in

theorem two_level {b : W.Being} (h1 : ∀ s, C.welfare l s b = q b - if wr b s then L b else 0)
    (h2 : ∀ s, C.welfare l' s b = q b - if wr' b s then L b else 0) :
    TwoLevel (C := C) (q b - L b) (q b) (C.welfare l') (C.welfare l) b ∧
      own C (C.welfare l') (C.welfare l) b = L b * (pr C (wr b) - pr C (wr' b)) := by
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · rw [h1]; split_ifs <;> simp
  · rw [h2]; split_ifs <;> simp
  · unfold own pr
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h1, h2]; split_ifs <;> ring

open Classical in

theorem fewer_blows (hL : ∀ b ∈ P, 0 < L b) (h1 : ∀ b ∈ P, ∀ s, C.welfare l s b = q b - if wr b s then L b else 0)
    (h2 : ∀ b ∈ P, ∀ s, C.welfare l' s b = q b - if wr' b s then L b else 0)
    (ho : ∀ s b, b ∉ P → C.welfare l' s b = C.welfare l s b) (hle : ∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b))
    (hlt : ∃ b ∈ P, pr C (wr' b) < pr C (wr b)) : C.Superior l' l := by
  obtain ⟨b₀, hb₀, h0⟩ := hlt
  have hown : ∀ b ∈ P, 0 ≤ own C (C.welfare l') (C.welfare l) b := fun b hb => by
    rw [(two_level (h1 b hb) (h2 b hb)).2]; exact mul_nonneg (hL b hb).le (sub_nonneg.2 (hle b hb))
  refine superior_of_pairs (P := P) (Q := ∅) (p := fun b => q b - L b) (q := q) (Finset.disjoint_empty_right _) ⟨b₀, hb₀⟩
    (fun b hb => by linarith [hL b hb]) (fun s b hb _ => (ho s b hb).ge)
    (fun b hb => ⟨(two_level (h1 b hb) (h2 b hb)).1, hown b hb⟩) (fun j hj => absurd hj (Finset.notMem_empty j)) ?_
  rw [net_eq_sum, Finset.sum_disjUnion, Finset.sum_empty, add_zero]
  refine Finset.sum_pos' (fun b hb => mul_nonneg (C.chance_pos b).le (hown b hb))
    ⟨b₀, hb₀, mul_pos (C.chance_pos b₀) ?_⟩
  rw [(two_level (h1 b₀ hb₀) (h2 b₀ hb₀)).2]
  exact mul_pos (hL b₀ hb₀) (sub_pos.2 h0)

open Classical in

theorem undoing_not_superior (hL : ∀ b ∈ P, 0 < L b) (h1 : ∀ b ∈ P, ∀ s, C.welfare l s b = q b - if wr b s then L b else 0)
    (h2 : ∀ b ∈ P, ∀ s, C.welfare l' s b = q b - if wr' b s then L b else 0) (hle : ∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b))
    {b₀ : W.Being} (hb₀ : b₀ ∈ P) (h0 : pr C (wr' b₀) < pr C (wr b₀)) {m : ℝ} (hm : q b₀ - L b₀ < m)
    (hpay : ∀ s x, x ∉ P → C.welfare l' s x < C.welfare l s x → m ≤ C.welfare l' s x) :
    (∀ x, Kept C m (C.welfare l') (C.welfare l) x) ∧ (∃ x, Raised C m (C.welfare l') (C.welfare l) x) ∧
      ¬ C.Superior l l' := by
  have k1 : ∀ x, Kept C m (C.welfare l') (C.welfare l) x := fun x => by
    by_cases hx : x ∈ P
    · refine Or.inr ⟨_, _, by linarith [hL x hx], (two_level (h1 x hx) (h2 x hx)).1, ?_⟩
      rw [(two_level (h1 x hx) (h2 x hx)).2]; exact mul_nonneg (hL x hx).le (sub_nonneg.2 (hle x hx))
    · exact Or.inl fun s => by
        by_cases hlt : C.welfare l' s x < C.welfare l s x
        · exact Or.inr (hpay s x hx hlt)
        · exact Or.inl (not_lt.1 hlt)
  have k2 : ∃ x, Raised C m (C.welfare l') (C.welfare l) x := by
    refine ⟨b₀, Or.inr ⟨_, _, by linarith [hL b₀ hb₀], hm, (two_level (h1 b₀ hb₀) (h2 b₀ hb₀)).1, ?_⟩⟩
    rw [(two_level (h1 b₀ hb₀) (h2 b₀ hb₀)).2]; exact mul_pos (hL b₀ hb₀) (sub_pos.2 h0)
  exact ⟨k1, k2, not_superior_back k1 k2⟩

open Classical in

theorem both_stand {S : Finset W.Being} (hf : C.feasible = {l, l'}) (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x)
    (hdear : net C S (C.welfare l') (C.welfare l) < 0) (hL : ∀ b ∈ P, 0 < L b)
    (h1 : ∀ b ∈ P, ∀ s, C.welfare l s b = q b - if wr b s then L b else 0)
    (h2 : ∀ b ∈ P, ∀ s, C.welfare l' s b = q b - if wr' b s then L b else 0) (hle : ∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b))
    {b₀ : W.Being} (hb₀ : b₀ ∈ P) (h0 : pr C (wr' b₀) < pr C (wr b₀)) {m : ℝ} (hm : q b₀ - L b₀ < m)
    (hpay : ∀ s x, x ∉ P → C.welfare l' s x < C.welfare l s x → m ≤ C.welfare l' s x) : C.Justified l ∧ C.Justified l' := by
  obtain ⟨k1, k2, -⟩ := undoing_not_superior hL h1 h2 hle hb₀ h0 hm hpay
  exact both_justified hf ho hdear k1 k2

theorem leaves_lower {k : C.Law} {m : ℝ} (hl : ∀ s x, C.welfare k s x ≠ C.welfare l s x → m ≤ C.welfare l s x)
    {s₀ : C.State} {x₀ : W.Being} (h0 : C.welfare k s₀ x₀ < m) (hlt : C.welfare k s₀ x₀ < C.welfare l s₀ x₀) :
    ¬ C.Superior k l := by
  refine not_superior_back (m := m) (fun x => Or.inl fun s => ?_) ⟨x₀, Or.inl ⟨fun s => ?_, s₀, hlt, h0⟩⟩
  · by_cases h : C.welfare k s x = C.welfare l s x
    · exact Or.inl h.le
    · exact Or.inr (hl s x h)
  · by_cases h : C.welfare k s x₀ = C.welfare l s x₀
    · exact Or.inl h.le
    · exact Or.inr (hl s x₀ h)

theorem justified_of_lowest (hf : l ∈ C.feasible) (h : ∀ k ∈ C.feasible, k = l ∨ ∃ m, (∀ s x, C.welfare k s x ≠ C.welfare l s x →
    m ≤ C.welfare l s x) ∧ ∃ s x, C.welfare k s x < m ∧ C.welfare k s x < C.welfare l s x) : C.Justified l := by
  refine ⟨hf, fun k hk hs => ?_⟩
  rcases h k hk with rfl | ⟨m, h1, s, x, h2, h3⟩
  · exact superior_irrefl _ hs
  · exact leaves_lower h1 h2 h3 hs

end Blows

theorem later_loan {n : W.Being} {est V I r : C.State → ℝ} {w0 : C.State → W.Being → ℝ}
    {share : W.Being → C.State → ℝ → ℝ} (hmono : ∀ e s, Monotone (share e s)) (h1 : ∀ s, I s ≤ r s) (h2 : ∀ s, r s ≤ V s)
    (hn : ∀ s, C.welfare l s n = w0 s n) (hn' : ∀ s, C.welfare l' s n = w0 s n + (r s - I s))
    (he : ∀ s e, e ≠ n → C.welfare l s e = w0 s e + share e s (est s))
    (he' : ∀ s e, e ≠ n → w0 s e + share e s (est s + (V s - r s)) ≤ C.welfare l' s e)
    (hs : ∃ s, I s < r s ∨ ∃ e, e ≠ n ∧ share e s (est s) < share e s (est s + (V s - r s))) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have g1 : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    by_cases hb : b = n
    · rw [hb, hn, hn']; linarith [h1 s]
    · rw [he s b hb]; linarith [he' s b hb, hmono b s (show est s ≤ est s + (V s - r s) by linarith [h2 s])]
  have g2 : ∃ s b, C.welfare l s b < C.welfare l' s b := by
    obtain ⟨s, hs | ⟨e, hen, hs⟩⟩ := hs
    · exact ⟨s, n, by rw [hn, hn']; linarith⟩
    · exact ⟨s, e, by rw [he s e hen]; linarith [he' s e hen]⟩
  exact ⟨superior_of_paretoBetter ⟨g1, g2⟩, fun hf => excess_not_justified hf g1 g2⟩

theorem cap_not_justified {G : Finset W.Being} {x : C.State → ℝ} {f H : ℝ → ℝ} {κ c : ℝ}
    (h1 : ∀ s, Contract.total C G l s = f (x s) - H (x s) + κ)
    (h2 : ∀ s, Contract.total C G l' s = f (min (x s) c) - H (min (x s) c) + κ)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ s, c < x s → f (x s) - f c ≤ H (x s) - H c) (hs : ∃ s, c < x s ∧ f (x s) - f c < H (x s) - H c)
    (hTU : Contract.TU C G) (hf : l' ∈ C.feasible) :
    (∀ s, Contract.total C G l s ≤ Contract.total C G l' s) ∧ ¬ C.Justified l := by
  have g : ∀ s, Contract.total C G l s ≤ Contract.total C G l' s := fun s => by
    rw [h1, h2]
    rcases le_or_gt (x s) c with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h.le]; linarith [hx s h]
  refine ⟨g, MarketFailures.not_justified_of_total_lt hTU hf hout g ?_⟩
  obtain ⟨s, h, hlt⟩ := hs
  exact ⟨s, by rw [h1, h2, min_eq_right h.le]; linarith⟩

section Commons

open Property

variable {G : Finset W.Being} {A : ℝ → ℝ} {c Xs : ℝ} {e : C.State → W.Being → ℝ}

theorem common_waste (hX : IsEfficient A c Xs) {s : C.State} {j : W.Being} (hej : 0 < e s j) (hY : 0 < tot G (e s) - e s j)
    (hbr : ∀ y, 0 ≤ y → y * (A (y + (tot G (e s) - e s j)) - c) ≤ e s j * (A (tot G (e s)) - c))
    {d : ℝ} (hd : d < 0) (hA : HasDerivAt A d (tot G (e s))) : surplus A c (tot G (e s)) < surplus A c Xs :=
  DerivedCivil.waste_one hX hej hY hbr hA hd

theorem quotas_better (hX : IsEfficient A c Xs) (he : ∀ s, ∀ b ∈ G, 0 ≤ e s b) {w0 : C.State → W.Being → ℝ}
    (htot : ∀ s, 0 < tot G (e s)) (h1 : ∀ s, ∀ b ∈ G, C.welfare l s b = w0 s b + e s b * (A (tot G (e s)) - c))
    (h2 : ∀ s, ∀ b ∈ G, C.welfare l' s b = w0 s b + e s b * Xs / tot G (e s) * (A Xs - c))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State} {j : W.Being} (hj : j ∈ G) (hej : 0 < e s₀ j)
    (hY : 0 < tot G (e s₀) - e s₀ j)
    (hbr : ∀ y, 0 ≤ y → y * (A (y + (tot G (e s₀) - e s₀ j)) - c) ≤ e s₀ j * (A (tot G (e s₀)) - c))
    {d : ℝ} (hd : d < 0) (hA : HasDerivAt A d (tot G (e s₀))) :
    C.ParetoBetter l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have g1 : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [h1 s b hb, h2 s b hb]
      linarith [proportional_quota_ge (A := A) (c := c) (htot s) (he s b hb) (hX.2 _ (htot s).le)]
    · exact hout s b hb
  have g2 : C.welfare l s₀ j < C.welfare l' s₀ j := by
    rw [h1 s₀ j hj, h2 s₀ j hj]
    linarith [proportional_quota_gt (A := A) (c := c) (htot s₀) hej (common_waste hX hej hY hbr hd hA)]
  exact ⟨⟨g1, s₀, j, g2⟩, fun hf => excess_not_justified hf g1 ⟨s₀, j, g2⟩⟩

end Commons

theorem prefers_of_states {S : Finset W.Being} (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) {lo hi : C.State → ℝ}
    (hle : ∀ s, lo s ≤ hi s) (hup : ∀ s, ∀ x ∈ S, C.welfare l s x < C.welfare l' s x → C.welfare l s x ≤ lo s)
    (hdown : ∀ s, ∀ x ∈ S, C.welfare l' s x < C.welfare l s x → lo s ≤ C.welfare l' s x ∧ hi s ≤ C.welfare l s x)
    (hnet : ∀ s, 0 ≤ ∑ x ∈ S, C.chance x * BareOldCases.upTo (hi s) (C.welfare l' s x) (C.welfare l s x)) : C.Prefers l' l := by
  classical
  have low : ∀ φ, Chooser φ → ∀ s, 0 ≤ ∑ x ∈ S, C.chance x * (φ (C.welfare l' s x) - φ (C.welfare l s x)) :=
    fun φ hφ s => by
      obtain ⟨k, hk0, h1, h2⟩ := exists_slope hφ (hle s)
      refine le_trans (mul_nonneg hk0 (hnet s)) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' : k * BareOldCases.upTo (hi s) (C.welfare l' s x) (C.welfare l s x) ≤
          φ (C.welfare l' s x) - φ (C.welfare l s x) := by
        unfold BareOldCases.upTo
        rcases lt_trichotomy (C.welfare l s x) (C.welfare l' s x) with h | h | h
        · rw [ite_eq_left h]
          have a := hup s x hx h
          have b := h1 _ _ (le_min h.le (a.trans (hle s))) a (min_le_right _ _)
          linarith [hφ.1 (min_le_left (C.welfare l' s x) (hi s))]
        · rw [h]; simp
        · rw [ite_eq_right (not_lt.2 h.le)]
          obtain ⟨a, b⟩ := hdown s x hx h
          have := h2 _ _ h.le a b
          linarith
      have := mul_le_mul_of_nonneg_left hx' (C.chance_pos x).le
      linarith
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT φ hφ
  have h : (0 : ℝ) ≤ valueP C T φ (C.welfare l') - valueP C T φ (C.welfare l) := by
    unfold Contract.valueP
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    have e : ∀ x, C.prob s * C.chance x * φ (C.welfare l' s x) - C.prob s * C.chance x * φ (C.welfare l s x) =
        C.prob s * (C.chance x * (φ (C.welfare l' s x) - φ (C.welfare l s x))) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => W.mem_upto.2 (hT c hc)) fun x _ hx =>
      mul_nonneg (C.prob_pos s).le (mul_nonneg (C.chance_pos x).le (sub_nonneg.2 (hφ.1 (ho s x hx)))))
    rw [← Finset.mul_sum]
    exact mul_nonneg (C.prob_pos s).le (low φ hφ s)
  exact sub_nonneg.1 h

theorem hoursCap_old {G : Finset W.Being} {b : W.Being} {lvl : C.Action → ℝ} {f H : ℝ → ℝ} {κ qs : ℝ}
    (hC : CivilGaps.HoursCap C G l l' b lvl f H κ qs) (hTU : Contract.TU C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  obtain ⟨s₀, hs₀⟩ := Contract.exists_selfish (C := C) hC.actor
  have hm := MarketFailures.act_level_max hC.actor hs₀ hC.level (hC.payoff s₀)
  have hge := CivilGaps.market_hours_ge hm hC.efficient (strictMono_of_deriv_pos hC.harm)
  have hlt := MarketFailures.market_inefficient hm hC.efficient (hC.smooth_payoff _) (hC.smooth_harm _) (hC.harm _)
  have hne : qs < lvl (C.act l s₀ b) := lt_of_le_of_ne hge fun h => by rw [← h] at hlt; exact lt_irrefl _ hlt
  exact (cap_not_justified (x := fun s => lvl (C.act l s b)) hC.uncapped hC.capped hC.outside
    (fun s _ => by linarith [hC.efficient (lvl (C.act l s b))]) ⟨s₀, hne, by linarith⟩ hTU hf).2

theorem purchaseMoney_old {f n d : W.Being} {A V D I : C.State → ℝ} {w : C.State → W.Being → ℝ}
    (h : CivilGapsII.PMFinance C l l' f n d A V D I w)
    (hf : l' ∈ C.feasible) :
    C.Superior l' l ∧ ¬ C.Justified l := by
  classical
  have hfd := h.fd
  have key := later_loan (C := C) (l := l) (l' := l') (n := n) (est := A) (V := fun s => max (V s) (I s)) (I := I) (r := I)
    (w0 := fun s b => if b = n ∨ b = f ∨ b = d then w s b else C.welfare l s b)
    (share := fun b s y => if b = f then min y (D s) else if b = d then max (y - D s) 0 else 0) (fun e s a b hab => ?_)
    (fun _ => le_rfl) (fun s => le_max_right _ _) (fun s => ?_) (fun s => ?_) (fun s e he => ?_) (fun s e he => ?_) ?_
  · exact ⟨key.1, key.2 hf⟩
  · dsimp only
    split_ifs
    · exact min_le_min_right _ hab
    · exact max_le_max_right _ (by linarith)
    · exact le_rfl
  · simp [h.newN]
  · have := h.hIV s
    rw [h.newP]
    simp [CommercialFinance.newPM, min_eq_right this]
  · by_cases h1 : e = f
    · subst h1; simp [h.firstN]
    · by_cases h2 : e = d
      · subst h2; simp [h.debtN, h1]
      · simp [h1, h2, he]
  · have hv := max_eq_left (h.hIV s)
    by_cases h1 : e = f
    · subst h1
      refine le_of_eq ?_
      rw [h.firstP]
      simp only [CommercialFinance.firstPM, hv, ite_true, or_true, true_or]
      rw [max_eq_left (sub_nonneg.2 (h.hIV s))]
    · by_cases h2 : e = d
      · subst h2
        refine le_of_eq ?_
        rw [h.debtP]
        simp only [h1, hv, ite_true, ite_false, or_true]
        rw [max_eq_left (sub_nonneg.2 (h.hIV s))]
      · simpa [h1, h2, he] using h.rest s e h1 he h2
  · obtain ⟨s, h1, h2⟩ := h.pays
    refine ⟨s, Or.inr ⟨f, h.fn, ?_⟩⟩
    simp only [ite_true, max_eq_left h1.le]
    rw [min_eq_left h2.le]
    exact lt_min (by linarith) h2

theorem dayFines_old {L : Ledger C} (Dy : Sanctions.DayFines L l' l) (hr : ∀ s b, L.receipt l' s b = L.receipt l s b)
    (hs : ∃ s b, Dy.conv s b ∧ Dy.k < Dy.flat b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine nothing_prevented (base := fun s b => L.out s (C.act l' s) b + L.receipt l' s b) (h := fun _ _ => 0) (h' := fun _ _ => 0)
    (x := L.burden l') (y := L.burden l) (fun s b => ?_) (fun s b => ?_) (fun _ _ => le_rfl) Dy.burden_le ?_
  · rw [L.welfare_eq, hr, Dy.same_conduct]; ring
  · rw [L.welfare_eq]; ring
  · obtain ⟨s, b, hc, hk⟩ := hs
    exact ⟨s, b, by rw [Dy.day_conv s b hc, Dy.flat_conv s b hc]; exact hk⟩

theorem fineCase_old (P : StandardsBurdens.FineCase C) (hall : ∀ k ∈ C.feasible, ∃ F, P.least ≤ F ∧ F ≤ P.wealth ∧ k = P.law F)
    (hlo : P.least ≤ P.raised) (hcc : ∃ s, P.commits s ∧ P.convicted s) : C.Justified (P.law P.raised) := by
  classical
  have hrw : P.raised ≤ P.wealth := min_le_left _ _
  have hrh : P.raised ≤ P.harm / 2 := min_le_right _ _
  obtain ⟨s₀, hc₀, hv₀⟩ := hcc
  refine justified_of_lowest (P.law_feasible _ hlo hrw) fun k hk => ?_
  obtain ⟨F, h1, h2, rfl⟩ := hall k hk
  rcases lt_trichotomy F P.raised with h | h | h
  · refine Or.inr ⟨P.w - P.harm + P.raised, fun s x hx => ?_, s₀, P.victim, ?_, ?_⟩
    · by_cases hxo : x = P.offender
      · subst hxo; rw [P.welfare_offender _ hlo hrw]; split_ifs <;> linarith [P.harm_pos]
      · by_cases hxv : x = P.victim
        · subst hxv
          rw [P.welfare_victim _ hlo hrw, P.welfare_victim _ h1 h2] at *
          have hm := min_eq_left hrh
          by_cases a : P.commits s
          · by_cases b : P.convicted s
            · simp only [a, b, and_true, ite_true]; linarith
            · simp [a, b] at hx
          · simp [a] at hx
        · exact absurd (P.welfare_other _ _ s x hxo hxv) hx
    · rw [P.welfare_victim _ h1 h2, ite_eq_left hc₀, ite_eq_left ⟨hc₀, hv₀⟩, min_eq_left (h.le.trans hrh)]; linarith
    · rw [P.welfare_victim _ h1 h2, P.welfare_victim _ hlo hrw, ite_eq_left hc₀, ite_eq_left ⟨hc₀, hv₀⟩, ite_eq_left ⟨hc₀, hv₀⟩,
        min_eq_left (h.le.trans hrh), min_eq_left hrh]; linarith
  · exact Or.inl (by rw [h])
  · refine Or.inr ⟨P.w - P.raised, fun s x hx => ?_, s₀, P.offender, ?_, ?_⟩
    · have hR : P.raised = P.harm / 2 := by
        by_contra hne
        have : P.raised = P.wealth := by
          unfold StandardsBurdens.FineCase.raised at hne ⊢
          rcases min_choice P.wealth (P.harm / 2) with h' | h' <;> [exact h'; exact absurd h' hne]
        linarith
      by_cases hxo : x = P.offender
      · subst hxo; rw [P.welfare_offender _ hlo hrw]; split_ifs <;> linarith [P.harm_pos]
      · by_cases hxv : x = P.victim
        · subst hxv
          exact absurd (by rw [P.welfare_victim _ hlo hrw, P.welfare_victim _ h1 h2, min_eq_right (hR ▸ h.le), min_eq_right hR.ge]) hx
        · exact absurd (P.welfare_other _ _ s x hxo hxv) hx
    · rw [P.welfare_offender _ h1 h2, ite_eq_left hv₀]; linarith
    · rw [P.welfare_offender _ h1 h2, P.welfare_offender _ hlo hrw, ite_eq_left hv₀, ite_eq_left hv₀]; linarith

open SmallTable

noncomputable def idle (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  8 - (if b = 3 ∧ s = 0 then 4 else 0) - (if b = 2 ∧ s ≠ 2 then (if l then 1 else 3) else 0)

example : ¬ (mk idle).Justified false := by
  refine (nothing_prevented (C := mk idle) (l := false) (l' := true) (base := fun _ _ => 8)
    (h := fun (s : Fin 3) (b : Fin 5) => if b = 3 ∧ s = 0 then 4 else 0)
    (h' := fun (s : Fin 3) (b : Fin 5) => if b = 3 ∧ s = 0 then 4 else 0)
    (y := fun (s : Fin 3) (b : Fin 5) => if b = 2 ∧ s ≠ 2 then 3 else 0)
    (x := fun (s : Fin 3) (b : Fin 5) => if b = 2 ∧ s ≠ 2 then 1 else 0) (fun s b => ?_) (fun s b => ?_) (fun _ _ => le_rfl)
    (fun s b => ?_) ⟨(0 : Fin 3), (2 : Fin 5), ?_⟩).2 trivial
  · show idle false s b = _
    simp [idle]
  · show idle true s b = _
    simp [idle]
  · show (if b = 2 ∧ s ≠ 2 then (1 : ℝ) else 0) ≤ if b = 2 ∧ s ≠ 2 then 3 else 0
    split_ifs <;> norm_num
  · show (if (2 : Fin 5) = 2 ∧ (0 : Fin 3) ≠ 2 then (1 : ℝ) else 0) < if (2 : Fin 5) = 2 ∧ (0 : Fin 3) ≠ 2 then 3 else 0
    norm_num

example : ¬ (mk tab).Superior false true := by
  classical
  have hp : ∀ A : Fin 3 → Prop, pr (mk tab) A = (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    simp only [one_mul, Fin.sum_univ_three]
  have e0 : pr (mk tab) (fun s : Fin 3 => s ≠ 2) = 2 := by rw [hp]; norm_num [Fin.ext_iff]
  have e1 : pr (mk tab) (fun s : Fin 3 => s = 2) = 1 := by rw [hp]; norm_num [Fin.ext_iff]
  refine (undoing_not_superior (C := mk tab) (l := false) (l' := true) (P := ({2} : Finset (Fin 5))) (q := fun _ => 10)
    (L := fun _ => 4) (wr := fun _ (s : Fin 3) => s ≠ 2) (wr' := fun _ (s : Fin 3) => s = 2) (fun _ _ => by norm_num)
    (fun b hb s => ?_) (fun b hb s => ?_) (fun b _ => ?_) (b₀ := (2 : Fin 5)) (Finset.mem_singleton_self _) ?_ (m := 9)
    (by norm_num) (fun s x hx hlt => ?_)).2.2
  · rw [Finset.mem_singleton.1 hb]
    show tab false s 2 = _
    fin_cases s <;> norm_num [tab, Fin.ext_iff]
  · rw [Finset.mem_singleton.1 hb]
    show tab true s 2 = _
    fin_cases s <;> norm_num [tab, Fin.ext_iff]
  · show pr (mk tab) (fun s : Fin 3 => s = 2) ≤ pr (mk tab) fun s : Fin 3 => s ≠ 2
    rw [e0, e1]; norm_num
  · show pr (mk tab) (fun s : Fin 3 => s = 2) < pr (mk tab) fun s : Fin 3 => s ≠ 2
    rw [e0, e1]; norm_num
  · show (9 : ℝ) ≤ tab true s x
    have hx' : x ≠ (2 : Fin 5) := fun h => hx (Finset.mem_singleton.2 h)
    by_cases h3 : x = (3 : Fin 5)
    · simp [tab, h3]
    · simp [tab, hx', h3]

example : ¬ (mk idle).Justified false := by
  refine (secret_excess (C := mk idle) (l := false) (l' := true)
    (z := fun (s : Fin 3) (b : Fin 5) => if b = 2 ∧ s ≠ 2 then 2 else 0) rfl (fun _ s b => ?_) (fun s b => ?_)
    ⟨(0 : Fin 3), (2 : Fin 5), ?_⟩).2 trivial
  · show idle false s b = idle true s b - _
    by_cases h : b = 2 ∧ s ≠ 2
    · simp only [idle, h, and_self, ite_true, ne_eq, not_false_eq_true]; norm_num
    · simp [idle, h]
  · show (0 : ℝ) ≤ if b = 2 ∧ s ≠ 2 then 2 else 0
    split_ifs <;> norm_num
  · show (0 : ℝ) < if (2 : Fin 5) = 2 ∧ (0 : Fin 3) ≠ 2 then 2 else 0
    norm_num

noncomputable def blows (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then 10 - (if (if l then s = 2 else s ≠ 2) then 4 else 0) else 9

example : (mk blows).Superior true false := by
  classical
  have hp : ∀ A : Fin 3 → Prop, pr (mk blows) A = (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    simp only [one_mul, Fin.sum_univ_three]
  have e0 : pr (mk blows) (fun s : Fin 3 => s ≠ 2) = 2 := by rw [hp]; norm_num [Fin.ext_iff]
  have e1 : pr (mk blows) (fun s : Fin 3 => s = 2) = 1 := by rw [hp]; norm_num [Fin.ext_iff]
  refine fewer_blows (C := mk blows) (l := false) (l' := true) (P := ({2} : Finset (Fin 5))) (q := fun _ => 10) (L := fun _ => 4)
    (wr := fun _ (s : Fin 3) => s ≠ 2) (wr' := fun _ (s : Fin 3) => s = 2) (fun _ _ => by norm_num) (fun b hb s => ?_)
    (fun b hb s => ?_) (fun s b hb => ?_) (fun b _ => ?_) ⟨(2 : Fin 5), Finset.mem_singleton_self _, ?_⟩
  · rw [Finset.mem_singleton.1 hb]
    show blows false s 2 = _
    fin_cases s <;> norm_num [blows, Fin.ext_iff]
  · rw [Finset.mem_singleton.1 hb]
    show blows true s 2 = _
    fin_cases s <;> norm_num [blows, Fin.ext_iff]
  · show blows true s b = blows false s b
    simp [blows, Finset.mem_singleton.not.1 hb]
  · show pr (mk blows) (fun s : Fin 3 => s = 2) ≤ pr (mk blows) fun s : Fin 3 => s ≠ 2
    rw [e0, e1]; norm_num
  · show pr (mk blows) (fun s : Fin 3 => s = 2) < pr (mk blows) fun s : Fin 3 => s ≠ 2
    rw [e0, e1]; norm_num

end Lex.BareCaseFacts
