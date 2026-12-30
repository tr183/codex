import Lex.TotalAsChooser
import Lex.AveragedRelief
import Lex.BareAtLeast

namespace Lex.ProtectionsThatCost

open Finset Filter Contract

variable {W : World} {C : Contract W} {S : Finset W.Being} {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem refused_only {u v : C.State → W.Being → ℝ} {s0 : C.State} {x0 : W.Being} (h0 : v s0 x0 < u s0 x0)
    (h : PrefersP C v u) : (∃ s x, u s x < v s x ∧ u s x ≤ v s0 x0) ∧
      ∀ S : Finset W.Being, (∀ s x, x ∉ S → u s x = v s x) → TotalAsChooser.total C S u ≤ TotalAsChooser.total C S v := by
  refine ⟨?_, fun S ho => ?_⟩
  · by_contra hn
    push Not at hn
    exact BareRelieved.not_prefersP_of_raised h0 hn h
  · by_contra hn
    exact TotalAsChooser.not_prefersP_of_group ho (not_le.1 hn) h

theorem refused_only_averaged {cap : W.Being → Prop} {s0 : C.State} {x0 : W.Being} (hx : ¬ cap x0)
    (h0 : C.welfare b s0 x0 < C.welfare a s0 x0) (h : C.SuperiorAPG cap b a) :
    (∃ s x, C.apgProfile cap (C.welfare a) s x < C.apgProfile cap (C.welfare b) s x ∧
      C.apgProfile cap (C.welfare a) s x ≤ C.welfare b s0 x0) ∧
      ∀ S : Finset W.Being, (∀ s x, x ∉ S → C.welfare a s x = C.welfare b s x) →
        TotalAsChooser.total C S (C.welfare a) ≤ TotalAsChooser.total C S (C.welfare b) := by
  have e : ∀ l : C.Law, C.apgProfile cap (C.welfare l) s0 x0 = C.welfare l s0 x0 := fun l => by
    simp only [apgProfile, hx, ite_false]
  obtain ⟨h1, h2⟩ := refused_only (s0 := s0) (x0 := x0) (by rw [e, e]; exact h0) h.1
  refine ⟨by rwa [e] at h1, fun S ho => ?_⟩
  have := h2 S (TotalAsChooser.same_apg ho cap)
  rwa [TotalAsChooser.total_apg, TotalAsChooser.total_apg] at this

theorem order_kept {s0 : C.State} {x0 : W.Being} (h0 : A (C.welfare b) s0 x0 < A (C.welfare a) s0 x0)
    (above : ∀ s x, A (C.welfare a) s x < A (C.welfare b) s x → A (C.welfare b) s0 x0 < A (C.welfare a) s x)
    (hs : AveragedRelief.Spared C A a b) (hF : FreedomTest C compt b → FreedomTest C compt a)
    (hR : AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) (hf : Floor C t b → Floor C t a) :
    ¬ SuperiorP C (A (C.welfare b)) (A (C.welfare a)) ∧ a ∈ OrderOfDecision C A {a, b} compt t ∧
      OrderOfDecision C A {a, b} compt t ≠ {b} := by
  have h := AveragedRelief.kept (t := t) ⟨s0, x0, h0, above⟩ hs hF hR hf
  refine ⟨h.1, h.2, fun e => ?_⟩
  have h2 := h.2
  rw [e] at h2
  rw [Set.mem_singleton_iff.1 h2] at h0
  exact lt_irrefl _ h0

section Numbers

open SmallTable TotalAsChooser

noncomputable def wc : Bool → Fin 3 → Fin 5 → ℝ := fun l s x =>
  if x = 0 then (if l then 10 else if s = 0 then 10 else 5) else if x = 1 then (if l then 4 else 10) else 10

theorem other_child_refuses : (mk wc).Superior false true :=
  (BareExchange.pair_superior (C := mk wc) (l := true) (l' := false) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (by decide) rfl
    (fun s => by
      change min (wc true s 0) (wc true s 1) ≤ min (wc false s 0) (wc false s 1)
      fin_cases s <;> norm_num [wc, Fin.ext_iff])
    (fun s => by
      change wc true s 0 + wc true s 1 ≤ wc false s 0 + wc false s 1
      fin_cases s <;> norm_num [wc, Fin.ext_iff])
    (fun s x h0 h1 => by
      change wc true s x ≤ wc false s x
      simp [wc, h0, h1])
    ⟨(0 : Fin 3), Or.inr (by
      change wc true 0 0 + wc true 0 1 < wc false 0 0 + wc false 0 1
      norm_num [wc, Fin.ext_iff])⟩).1

theorem other_child_splits : let C := mk (tb (L := Bool) (fun l => if l then 20 else 10) fun l => if l then 0 else 4)
    ¬ C.Prefers false true ∧ ¬ C.Prefers true false := by
  intro C
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := tb_prefers.1 h; norm_num at this
  · have := tb_prefers.1 h; norm_num at this

end Numbers

theorem standard_iff {u v : C.State → W.Being → ℝ} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hne : C.states.Nonempty) {e w c m : ℝ} (hm : 0 < m) (h1 : ∀ s, u s x = e - c) (h2 : ∀ s, u s y = w)
    (h3 : ∀ s, v s x = e) (h4 : ∀ s, v s y = w - m) (ho : ∀ s z, z ≠ x → z ≠ y → u s z = v s z) (l : C.Law) :
    PrefersP C v u ↔ m ≤ c ∧ e - c ≤ w - m := by
  rw [← BareAtLeast.pair_prefers (l' := l) (l := l),
    BareExchange.pair_exact (C := BareAtLeast.pair C l l v u) (l := false) (l' := true) hxy hch hne h1 h2 h3 h4 ho]
  constructor
  · rintro ⟨h, h'⟩
    have hmc : m ≤ c := by linarith
    refine ⟨hmc, not_lt.1 fun hlt => ?_⟩
    have := h.trans (min_le_right e (w - m))
    rcases min_le_iff.1 this with h | h <;> linarith
  · rintro ⟨h, h'⟩
    exact ⟨(min_le_left _ _).trans (le_min (by linarith) h'), by linarith⟩

theorem standard_averaged {cap : W.Being → Prop} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hne : C.states.Nonempty)
    {e w c m : ℝ} (hm : 0 < m) (h1 : ∀ s, C.apgProfile cap (C.welfare a) s x = e - c) (h2 : ∀ s, C.apgProfile cap (C.welfare a) s y = w)
    (h3 : ∀ s, C.apgProfile cap (C.welfare b) s x = e) (h4 : ∀ s, C.apgProfile cap (C.welfare b) s y = w - m)
    (ho : ∀ s z, z ≠ x → z ≠ y → C.apgProfile cap (C.welfare a) s z = C.apgProfile cap (C.welfare b) s z) :
    (C.PrefersAPG cap b a ↔ m ≤ c ∧ e - c ≤ w - m) ∧ (c < m ∨ w - m < e - c → ¬ C.SuperiorAPG cap b a) := by
  have k : C.PrefersAPG cap b a ↔ m ≤ c ∧ e - c ≤ w - m := standard_iff hxy hch hne hm h1 h2 h3 h4 ho a
  refine ⟨k, fun h hs => ?_⟩
  obtain ⟨h5, h6⟩ := k.1 hs.1
  rcases h with h | h <;> linarith

theorem rare_harm : (1 / 1000 * 1000 : ℝ) ≤ 2 ∧ (10 - 2 : ℝ) ≤ 10 - 1 / 1000 * 1000 := by norm_num

theorem rich_payer : ¬ ((1 / 100 * 1000 : ℝ) ≤ 11 ∧ (30 - 11 : ℝ) ≤ 10 - 1 / 100 * 1000) := by norm_num

theorem bad_employer {u v : C.State → W.Being → ℝ} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    {H : C.State → Prop} [DecidablePred H] (hH : ∃ s, H s) {e w c h : ℝ} (hh : 0 < h) (h1 : ∀ s, u s x = e - c) (h2 : ∀ s, u s y = w)
    (h3 : ∀ s, v s x = e) (h4 : ∀ s, v s y = if H s then w - h else w) (ho : ∀ s z, z ≠ x → z ≠ y → u s z = v s z)
    (above : w - h < e - c) : ¬ PrefersP C v u ∧
      ((∑ s ∈ C.states.filter H, C.prob s) * h < (∑ s ∈ C.states, C.prob s) * c → ¬ PrefersP C u v) := by
  classical
  obtain ⟨s0, hs0⟩ := hH
  constructor
  · refine BareRelieved.not_prefersP_of_raised (s0 := s0) (x0 := y) (by rw [h4, h2, ite_eq_left hs0]; linarith) fun s z hz => ?_
    rw [h4 s0, ite_eq_left hs0]
    by_cases e1 : z = x
    · rw [e1, h1]; exact above
    · by_cases e2 : z = y
      · rw [e2, h2]; linarith
      · rw [ho s z e1 e2] at hz; exact absurd hz (lt_irrefl _)
  · intro ht
    refine TotalAsChooser.not_prefersP_of_group (S := {x, y}) (fun s z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact (ho s z hz.1 hz.2).symm
    · have hy := C.chance_pos y
      have eu : TotalAsChooser.total C {x, y} u = C.chance y * ((∑ s ∈ C.states, C.prob s) * (e + w) - (∑ s ∈ C.states, C.prob s) * c) := by
        unfold TotalAsChooser.total
        rw [Finset.sum_product, ← mul_sub, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_pair hxy]; dsimp only; rw [h1, h2, hch]; ring
      have ev : TotalAsChooser.total C {x, y} v =
          C.chance y * ((∑ s ∈ C.states, C.prob s) * (e + w) - (∑ s ∈ C.states.filter H, C.prob s) * h) := by
        unfold TotalAsChooser.total
        rw [Finset.sum_product, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_pair hxy]; dsimp only; rw [h3, h4, hch]
        split_ifs <;> ring
      rw [eu, ev]
      exact mul_lt_mul_of_pos_left (by linarith) hy

open Classical in

theorem bad_employer_averaged {cap : W.Being → Prop} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hx : W.actor x)
    {e w c h : ℝ} (hh : 0 < h) (h1 : ∀ s, C.welfare a s x = e - c) (h2 : ∀ s, C.welfare a s y = w) (h3 : ∀ s, C.welfare b s x = e)
    (h4 : ∀ s, C.welfare b s y = if C.bad s x then w - h else w) (ho : ∀ s z, z ≠ x → z ≠ y → C.welfare a s z = C.welfare b s z)
    (above : w - h < e - c) : ¬ C.SuperiorAPG cap b a ∧
      ((∑ s ∈ C.states.filter (fun s => C.bad s x), C.prob s) * h < (∑ s ∈ C.states, C.prob s) * c → ¬ C.SuperiorAPG cap a b) := by
  have k : ∀ (l : C.Law) (z : W.Being), (∀ s s', C.conduct s = C.conduct s' → C.welfare l s z = C.welfare l s' z) →
      ∀ s, C.apgProfile cap (C.welfare l) s z = C.welfare l s z := fun l z hz s => by
    unfold apgProfile
    split_ifs
    · exact conductPart_of_const hz s
    · rfl
  have hy : ∀ s s', C.conduct s = C.conduct s' → C.welfare b s y = C.welfare b s' y := fun s s' hs => by
    rw [h4, h4]; simp only [bad_iff_of_conduct hs x]
  have hoA := TotalAsChooser.same_apg (C := C) (S := {x, y}) (u := C.welfare a) (v := C.welfare b) (fun s z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ho s z hz.1 hz.2) cap
  have m := bad_employer (C := C) (u := C.apgProfile cap (C.welfare a)) (v := C.apgProfile cap (C.welfare b)) hxy hch
    (H := fun s => C.bad s x) (C.bad_possible x hx).1 (e := e) (w := w) (c := c) hh
    (fun s => by rw [k a x (fun s s' _ => by rw [h1, h1]) s, h1]) (fun s => by rw [k a y (fun s s' _ => by rw [h2, h2]) s, h2])
    (fun s => by rw [k b x (fun s s' _ => by rw [h3, h3]) s, h3]) (fun s => by rw [k b y hy s, h4])
    (fun s z hz hz' => hoA s z (by simp [hz, hz'])) above
  exact ⟨fun hs => m.1 hs.1, fun ht hs => m.2 ht hs.1⟩

theorem waiting_iff {u v : C.State → W.Being → ℝ} (ho : ∀ s x, x ∉ S → u s x = v s x)
    (hstart : ∀ s x s' x', v s x < u s x → u s' x' < v s' x' → u s x ≤ v s' x')
    (hend : ∀ s x s' x', v s x < u s x → u s' x' < v s' x' → v s x ≤ u s' x') :
    PrefersP C u v ↔ TotalAsChooser.total C S v ≤ TotalAsChooser.total C S u := by
  rw [BareAnyTwo.prefersP_iff_net ho fun s x s' x' h h' => ⟨hend s x s' x' h h', hstart s x s' x' h h'⟩, BareAnyTwo.net_eq, sub_nonneg]
  exact Iff.rfl

theorem waiting_one_level [DecidableEq C.State] [DecidableEq W.Being] {u v : C.State → W.Being → ℝ} {B H : Finset (C.State × W.Being)}
    (hB : B ⊆ C.states ×ˢ S) (hH : H ⊆ C.states ×ˢ S) (hBH : Disjoint B H) {z l d : ℝ} (hd : 0 < d) (hdl : d ≤ l)
    (hu : ∀ s x, u s x = if (s, x) ∈ H then z - d else if (s, x) ∈ B then z else v s x)
    (hv : ∀ s x, (s, x) ∈ H → v s x = z) (hv' : ∀ s x, (s, x) ∈ B → v s x = z - l) :
    (PrefersP C u v ↔ (∑ i ∈ H, C.prob i.1 * C.chance i.2) * d ≤ (∑ i ∈ B, C.prob i.1 * C.chance i.2) * l) ∧
      ((∑ i ∈ H, C.prob i.1 * C.chance i.2) * d < (∑ i ∈ B, C.prob i.1 * C.chance i.2) * l ∨
        (∑ i ∈ H, C.prob i.1 * C.chance i.2) * d ≤ (∑ i ∈ B, C.prob i.1 * C.chance i.2) * l ∧ d < l ∧ B.Nonempty →
        SuperiorP C u v) := by
  have dis : ∀ i, i ∈ B → i ∉ H := fun i h h' => Finset.disjoint_left.1 hBH h h'
  have up : ∀ s x, v s x < u s x → (s, x) ∈ B := fun s x h => by
    by_contra hn
    rw [hu] at h
    by_cases hh : (s, x) ∈ H
    · rw [ite_eq_left hh, hv s x hh] at h; linarith
    · rw [ite_eq_right hh, ite_eq_right hn] at h; exact lt_irrefl _ h
  have down : ∀ s x, u s x < v s x → (s, x) ∈ H := fun s x h => by
    by_contra hn
    rw [hu, ite_eq_right hn] at h
    by_cases hh : (s, x) ∈ B
    · rw [ite_eq_left hh, hv' s x hh] at h; linarith
    · rw [ite_eq_right hh] at h; exact lt_irrefl _ h
  have uB : ∀ s x, (s, x) ∈ B → u s x = z := fun s x h => by rw [hu, ite_eq_right (dis _ h), ite_eq_left h]
  have uH : ∀ s x, (s, x) ∈ H → u s x = z - d := fun s x h => by rw [hu, ite_eq_left h]
  have ho : ∀ s x, x ∉ S → u s x = v s x := fun s x hx => by
    rw [hu, ite_eq_right fun h => hx (Finset.mem_product.1 (hH h)).2, ite_eq_right fun h => hx (Finset.mem_product.1 (hB h)).2]
  have borne : BareAnyTwo.Borne (C := C) u v := fun s x s' x' h h' => by
    have h1 := up s x h
    have h2 := down s' x' h'
    rw [hv' s x h1, uH s' x' h2, uB s x h1, hv s' x' h2]
    exact ⟨by linarith, le_rfl⟩
  have net : BareAnyTwo.net C S u v = (∑ i ∈ B, C.prob i.1 * C.chance i.2) * l - (∑ i ∈ H, C.prob i.1 * C.chance i.2) * d := by
    unfold BareAnyTwo.net
    rw [← Finset.sum_subset (Finset.union_subset hB hH) fun i _ hi => ?_, Finset.sum_union hBH, Finset.sum_mul, Finset.sum_mul, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    · congr 1
      · exact Finset.sum_congr rfl fun i hi => by rw [uB i.1 i.2 hi, hv' i.1 i.2 hi]; ring
      · exact Finset.sum_congr rfl fun i hi => by rw [uH i.1 i.2 hi, hv i.1 i.2 hi]; ring
    · have e : u i.1 i.2 = v i.1 i.2 := by
        rw [hu, ite_eq_right fun h => hi (Finset.mem_union_right _ h), ite_eq_right fun h => hi (Finset.mem_union_left _ h)]
      rw [e, sub_self, mul_zero]
  refine ⟨by rw [BareAnyTwo.prefersP_iff_net ho borne, net, sub_nonneg], fun h => BareAnyTwo.superiorP_of_net ho borne ?_⟩
  rw [net]
  rcases h with h | ⟨h, hl, i, hi⟩
  · exact Or.inl (sub_pos.2 h)
  · refine Or.inr ⟨sub_nonneg.2 h, i.1, i.2, (Finset.mem_product.1 (hB hi)).2, ?_, fun s' x' h' => ?_⟩
    · rw [uB i.1 i.2 hi, hv' i.1 i.2 hi]; linarith
    · rw [hv' i.1 i.2 hi, uH s' x' (down s' x' h')]; linarith

theorem waiting_not_all {u v : C.State → W.Being → ℝ} {s0 : C.State} {x0 : W.Being} (h0 : u s0 x0 < v s0 x0)
    (h : ∀ s x, v s x < u s x → u s0 x0 < v s x) : ¬ PrefersP C u v := BareRelieved.not_prefersP_of_raised h0 h

section Higher

open SmallTable

noncomputable def ws : Bool → Fin 3 → Fin 5 → ℝ := fun l s x =>
  if x = 0 then (if l then 4 else 5) else if x = 1 then (if l then 10 else if s = 0 then 4 else 10) else 10

theorem struck_from_higher : (∀ T, (mk ws).value T id false < (mk ws).value T id true) ∧ ¬ (mk ws).Prefers true false := by
  refine ⟨fun T => ?_, fun h => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num [ws, Fin.ext_iff]
  · obtain ⟨T, hT⟩ := h.exists
    have := hT _ (chooser_min 5)
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp only [Fin.sum_univ_three, Fin.sum_univ_five] at this
    norm_num [ws, Fin.ext_iff] at this

end Higher

end Lex.ProtectionsThatCost
