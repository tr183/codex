import Lex.BareAtLeast
import Lex.BareQuota
import Lex.ResidueRules

namespace Lex.BareFactsKept

open Contract Finset Filter FiniteLots BareAtLeast

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem harm_enough {t : W.Being} {E : C.State → Prop} [DecidablePred E] {d : ℝ} (hd : 0 ≤ d) {P : Finset W.Being} (htP : t ∉ P)
    {x : C.State → W.Being → ℝ} (ht : ∀ s, E s → C.welfare l s t + d ≤ C.welfare l' s t)
    (ht0 : ∀ s, ¬ E s → C.welfare l s t ≤ C.welfare l' s t) (hx : ∀ s, ∀ b ∈ P, 0 ≤ x s b)
    (ho : ∀ s, ∀ b ∈ P, C.welfare l s b ≤ C.welfare l' s b + x s b)
    (hout : ∀ s b, b ≠ t → b ∉ P → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : ∀ s s', ∀ b ∈ P, E s → 0 < x s' b →
      C.welfare l s t ≤ C.welfare l' s' b ∧ C.welfare l s t + d ≤ C.welfare l' s' b + x s' b)
    (hw : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * x s b < (∑ s ∈ C.states with E s, C.prob s) * C.chance t * d) :
    C.Superior l' l := by
  classical
  have hne : ∀ b ∈ P, b ≠ t := fun b hb h => htP (h ▸ hb)
  refine superior_of_bounds (insert t P)
    (z := fun s b => if b = t then (if E s then C.welfare l s t + d else C.welfare l s t) else C.welfare l' s b)
    (a := fun s b => if b = t then C.welfare l s t else C.welfare l' s b + x s b) ?_ ?_ ?_ ?_ ?_
  · intro b _ s
    split_ifs with h1 h2
    · subst h1; exact ht s h2
    · subst h1; exact ht0 s h2
    · exact le_rfl
  · intro b hb s
    split_ifs with h1
    · subst h1; exact le_rfl
    · exact ho s b ((Finset.mem_insert.1 hb).resolve_left h1)
  · intro b hb s
    rw [Finset.mem_insert, not_or] at hb
    exact hout s b hb.1 hb.2
  · intro b hb b' hb' s s' h1 h2
    by_cases e : b = t
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl] at h1
      have hE : E s := by by_contra h; rw [ite_eq_right h] at h1; exact lt_irrefl _ h1
      by_cases e' : b' = b
      · subst e'
        rw [ite_eq_left rfl, ite_eq_left rfl] at h2
        split_ifs at h2 <;> linarith
      · rw [ite_eq_right e', ite_eq_right e'] at h2
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hE, ite_eq_right e', ite_eq_right e']
        exact hlev s s' b' ((Finset.mem_insert.1 hb').resolve_left e') hE (by linarith)
    · rw [ite_eq_right e, ite_eq_right e] at h1
      linarith [hx s b ((Finset.mem_insert.1 hb).resolve_left e)]
  · have e : ∀ s ∈ C.states, ∑ b ∈ insert t P, C.prob s * C.chance b *
        ((if b = t then (if E s then C.welfare l s t + d else C.welfare l s t) else C.welfare l' s b) -
          (if b = t then C.welfare l s t else C.welfare l' s b + x s b)) =
        (if E s then C.prob s else 0) * C.chance t * d - ∑ b ∈ P, C.prob s * C.chance b * x s b := fun s _ => by
      rw [Finset.sum_insert htP]
      have e1 : ∑ b ∈ P, C.prob s * C.chance b *
          ((if b = t then (if E s then C.welfare l s t + d else C.welfare l s t) else C.welfare l' s b) -
            (if b = t then C.welfare l s t else C.welfare l' s b + x s b)) = -∑ b ∈ P, C.prob s * C.chance b * x s b := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (hne b hb), ite_eq_right (hne b hb)]; ring
      rw [e1, ite_eq_left rfl, ite_eq_left rfl]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter]
    linarith

theorem harm_stopped {t : W.Being} {E : C.State → Prop} (hE : ∃ s, E s) (ht : ∀ s, E s → C.welfare l s t < C.welfare l' s t)
    (hgain : ∀ s b, ¬ (b = t ∧ E s) → C.welfare l s b ≤ C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h : C.Superior l' l := superiorP_of_le (fun s b => by
    by_cases h : b = t ∧ E s
    · obtain ⟨rfl, hs⟩ := h; exact (ht s hs).le
    · exact hgain s b h) (let ⟨s, hs⟩ := hE; ⟨s, t, ht s hs⟩)
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem bad_actor_harm {k t : W.Being} {E : C.State → Prop} (hE : ∃ s, C.bad s k ∧ E s)
    (ht : ∀ s, C.bad s k → E s → C.welfare l s t < C.welfare l' s t)
    (hgain : ∀ s b, ¬ (b = t ∧ C.bad s k ∧ E s) → C.welfare l s b ≤ C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  harm_stopped (E := fun s => C.bad s k ∧ E s) hE (fun s h => ht s h.1 h.2) hgain

theorem of_harms {k t : W.Being} (hk : W.actor k) (h : C.Harms k t l l') : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  bad_actor_harm (k := k) (t := t) (E := fun _ => True) (let ⟨s, hs⟩ := exists_bad (C := C) hk; ⟨s, hs, trivial⟩)
    (fun s hs _ => h.lt_of_bad s hs) fun s b hb => by
      by_cases e : b = t
      · subst e; exact h.le s
      · exact h.others s b e

theorem joy_enough (P : Finset W.Being) {x : C.State → W.Being → ℝ}
    (hout : ∀ b, b ∉ P → ∀ s, C.welfare l s b + x s b ≤ C.welfare l' s b)
    (hlev : ∀ b ∈ P, ∀ b' ∈ P, ∀ s s', C.welfare l s b + x s b < C.welfare l' s b →
      C.welfare l' s' b' < C.welfare l s' b' + x s' b' →
      C.welfare l s b + x s b ≤ C.welfare l' s' b' ∧ C.welfare l' s b ≤ C.welfare l s' b' + x s' b')
    (hw : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * x s b <
      ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b)) :
    SuperiorP C (C.welfare l') (fun s b => C.welfare l s b + x s b) := by
  refine superiorP_of_bounds (C := C) P (z := C.welfare l') (a := fun s b => C.welfare l s b + x s b)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hout hlev ?_
  rw [← sub_pos, ← Finset.sum_sub_distrib] at hw
  refine lt_of_lt_of_eq hw (Finset.sum_congr rfl fun s _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem joy_count (P : Finset W.Being) {x : C.State → W.Being → ℝ} (hout : ∀ b, b ∉ P → ∀ s, C.welfare l' s b = C.welfare l s b + x s b)
    {m : ℝ} (hm : 0 < m) {H : C.State × W.Being → Prop} [DecidablePred H]
    (hH : ∀ i, H i → C.welfare l i.1 i.2 + x i.1 i.2 + m ≤ C.welfare l' i.1 i.2)
    (hlev : ∀ i, ∀ j : C.State × W.Being, H i → j.2 ∈ P → C.welfare l' j.1 j.2 < C.welfare l j.1 j.2 + x j.1 j.2 →
      C.welfare l i.1 i.2 + x i.1 i.2 ≤ C.welfare l' j.1 j.2)
    (h1 : BareShare.up (C.states ×ˢ P) (fun i => C.prob i.1 * C.chance i.2) (fun i => C.welfare l' i.1 i.2)
        (fun i => C.welfare l i.1 i.2 + x i.1 i.2) ≤ ∑ i ∈ C.states ×ˢ P with H i, C.prob i.1 * C.chance i.2)
    (h2 : BareQuota.toll (C.states ×ˢ P) (fun i => C.prob i.1 * C.chance i.2) (fun i => C.welfare l i.1 i.2 + x i.1 i.2)
        (fun i => C.welfare l' i.1 i.2) < m * ∑ i ∈ C.states ×ˢ P with H i, C.prob i.1 * C.chance i.2) :
    SuperiorP C (C.welfare l') (fun s b => C.welfare l s b + x s b) := by
  classical
  have hw : ∀ i ∈ C.states ×ˢ P, 0 ≤ C.prob i.1 * C.chance i.2 := fun i _ => (C.weight_pos i.1 i.2).le
  have hG : ∀ i ∈ (C.states ×ˢ P).filter H, H i := fun i hi => (Finset.mem_filter.1 hi).2
  have hc := BareQuota.of_count (I := C.states ×ˢ P) (G := (C.states ×ˢ P).filter H)
    (a := fun i => C.welfare l i.1 i.2 + x i.1 i.2) (b := fun i => C.welfare l' i.1 i.2) hw (Finset.filter_subset _ _) hm
    (fun i hi => by linarith [hH i (hG i hi)]) h1 h2.le
  refine (superiorP_iff (BareAnyTwo.onLots P fun s b hb => hout b hb s)).2 ?_
  exact BareQuota.sup_of_counted hw (Finset.filter_subset _ _) (fun i hi => by linarith [hH i (hG i hi)])
    (fun i hi j hj hj' => hlev i j (hG i hi) (Finset.mem_product.1 hj).2 hj') hc.1 hm.le (hc.2 (Or.inr h2))

theorem joy_limits : ¬ ∀ φ : ℝ → ℝ, Chooser φ → (1 : ℝ) * φ 0 + 3 * φ (0 + 10) ≤ 1 * φ 100 + 3 * φ 0 := fun h => by
  have := h _ (chooser_min 10)
  norm_num at this

theorem liberty_enough (D : Disapproval C) {b : W.Being} {P : Finset W.Being} (hbP : b ∉ P) {g : C.State → ℝ} {c : C.State → W.Being → ℝ}
    (hg : ∀ s, 0 ≤ g s) (hc : ∀ s, ∀ x ∈ P, 0 ≤ c s x) (hb : ∀ s, C.welfare l s b + g s ≤ C.welfare l' s b)
    (ho : ∀ s, ∀ x ∈ P, D.felt l s x - D.felt l' s x ≤ D.disapproval l' s x - D.disapproval l s x + c s x)
    (hout : ∀ s x, x ≠ b → x ∉ P → D.felt l s x - D.felt l' s x ≤ D.disapproval l' s x - D.disapproval l s x)
    (hlev : ∀ s s', ∀ x ∈ P, 0 < g s → 0 < c s' x →
      C.welfare l s b ≤ C.welfare l s' x - c s' x ∧ C.welfare l s b + g s ≤ C.welfare l s' x)
    (hw : ∑ s ∈ C.states, ∑ x ∈ P, C.prob s * C.chance x * c s x < ∑ s ∈ C.states, C.prob s * C.chance b * g s) :
    C.Superior l' l := by
  classical
  have hne : ∀ x ∈ P, x ≠ b := fun x hx h => hbP (h ▸ hx)
  refine superior_of_bounds (insert b P) (z := fun s x => if x = b then C.welfare l s b + g s else C.welfare l s x - c s x)
    (a := C.welfare l) ?_ (fun _ _ _ => le_rfl) ?_ ?_ ?_
  · intro x hx s
    split_ifs with h
    · subst h; exact hb s
    · have := ho s x ((Finset.mem_insert.1 hx).resolve_left h)
      rw [D.welfare_eq, D.welfare_eq]; linarith
  · intro x hx s
    rw [Finset.mem_insert, not_or] at hx
    have := hout s x hx.1 hx.2
    rw [D.welfare_eq, D.welfare_eq]; linarith
  · intro x hx x' hx' s s' h1 h2
    by_cases e : x = b
    · subst e
      rw [ite_eq_left rfl] at h1 ⊢
      by_cases e' : x' = x
      · subst e'; rw [ite_eq_left rfl] at h2; linarith [hg s']
      · rw [ite_eq_right e'] at h2 ⊢
        exact hlev s s' x' ((Finset.mem_insert.1 hx').resolve_left e') (by linarith) (by linarith)
    · rw [ite_eq_right e] at h1
      linarith [hc s x ((Finset.mem_insert.1 hx).resolve_left e)]
  · have e : ∀ s ∈ C.states, ∑ x ∈ insert b P, C.prob s * C.chance x *
        ((if x = b then C.welfare l s b + g s else C.welfare l s x - c s x) - C.welfare l s x) =
        C.prob s * C.chance b * g s - ∑ x ∈ P, C.prob s * C.chance x * c s x := fun s _ => by
      rw [Finset.sum_insert hbP]
      have e1 : ∑ x ∈ P, C.prob s * C.chance x *
          ((if x = b then C.welfare l s b + g s else C.welfare l s x - c s x) - C.welfare l s x) =
          -∑ x ∈ P, C.prob s * C.chance x * c s x := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (hne x hx)]; ring
      rw [e1, ite_eq_left rfl]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
    linarith

theorem burden_idle (L : Ledger C) (hact : C.act l = C.act l') (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b)
    (hle : ∀ s b, L.burden l s b ≤ L.burden l' s b) (hlt : ∃ s b, L.burden l s b < L.burden l' s b) :
    C.Superior l l' ∧ (l ∈ C.feasible → ¬ C.Justified l') := by
  have h : C.Superior l l' := superiorP_of_le (fun s b => by
      rw [L.welfare_eq, L.welfare_eq, hact]; linarith [hr s b, hle s b])
    (let ⟨s, b, h⟩ := hlt; ⟨s, b, by rw [L.welfare_eq, L.welfare_eq, hact]; linarith [hr s b]⟩)
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem option_keeps {lA lF : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    (ha : ∃ a, C.welfare lF s b ≤ C.payoffIf lA s b a) :
    C.welfare lF s b ≤ C.welfare lA s b + C.malice lA s b ∧ (¬ C.bad s b → C.welfare lF s b ≤ C.welfare lA s b) := by
  obtain ⟨a, ha⟩ := ha
  have h := C.self_interest lA s b hb hs a
  rw [C.payoff_act] at h
  exact ⟨ha.trans h, fun hg => by rw [C.malice_good lA s b hg, add_zero] at h; exact ha.trans h⟩

theorem appeal_enough {lA lF : C.Law} {s₀ : C.State} {b₀ : W.Being} {P : Finset W.Being} (hbP : b₀ ∈ P) {g : ℝ} {c : C.State → W.Being → ℝ}
    (hg : C.welfare lF s₀ b₀ + g ≤ C.welfare lA s₀ b₀) (hg0 : 0 ≤ g) (hc : ∀ s b, 0 ≤ c s b) (hcP : ∀ s b, b ∉ P → c s b = 0) (hc0 : c s₀ b₀ = 0)
    (ho : ∀ s b, ¬ (s = s₀ ∧ b = b₀) →
      (W.actor b ∧ C.selfish s b ∧ ¬ C.bad s b ∧ ∃ a, C.welfare lF s b ≤ C.payoffIf lA s b a) ∨
        C.welfare lF s b - c s b ≤ C.welfare lA s b)
    (hlev : ∀ s b, 0 < c s b → C.welfare lF s₀ b₀ ≤ C.welfare lF s b - c s b ∧ C.welfare lF s₀ b₀ + g ≤ C.welfare lF s b)
    (hw : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * c s b < C.prob s₀ * C.chance b₀ * g) : C.Superior lA lF := by
  classical
  have hlow : ∀ s b, ¬ (s = s₀ ∧ b = b₀) → C.welfare lF s b - c s b ≤ C.welfare lA s b := fun s b h => by
    rcases ho s b h with ⟨h1, h2, h3, h4⟩ | h1
    · linarith [(option_keeps h1 h2 h4).2 h3, hc s b]
    · exact h1
  refine superior_of_bounds P (z := fun s b => if s = s₀ ∧ b = b₀ then C.welfare lF s b + g else C.welfare lF s b - c s b)
    (a := C.welfare lF) ?_ (fun _ _ _ => le_rfl) ?_ ?_ ?_
  · intro b _ s
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact hg
    · exact hlow s b h
  · intro b hb s
    have h : ¬ (s = s₀ ∧ b = b₀) := fun h => hb (h.2 ▸ hbP)
    have := hlow s b h
    rwa [hcP s b hb, sub_zero] at this
  · intro b _ b' _ s s' h1 h2
    by_cases e : s = s₀ ∧ b = b₀
    · obtain ⟨rfl, rfl⟩ := e
      rw [ite_eq_left (show s = s ∧ b = b from ⟨rfl, rfl⟩)]
      by_cases e' : s' = s ∧ b' = b
      · rw [ite_eq_left e'] at h2; linarith
      · rw [ite_eq_right e'] at h2 ⊢
        exact hlev s' b' (by linarith)
    · rw [ite_eq_right e] at h1; linarith [hc s b]
  · have e : ∀ s b, C.prob s * C.chance b * ((if s = s₀ ∧ b = b₀ then C.welfare lF s b + g else C.welfare lF s b - c s b) -
        C.welfare lF s b) = (if s = s₀ then (if b = b₀ then C.prob s₀ * C.chance b₀ * g else 0) else 0) - C.prob s * C.chance b * c s b := by
      intro s b
      by_cases h1 : s = s₀ <;> by_cases h2 : b = b₀
      · subst h1 h2; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ite_eq_left rfl, hc0]; ring
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2]; ring
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; ring
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; ring
    simp_rw [e, Finset.sum_sub_distrib]
    have e2 : ∑ s ∈ C.states, ∑ b ∈ P, (if s = s₀ then (if b = b₀ then C.prob s₀ * C.chance b₀ * g else 0) else 0) =
        C.prob s₀ * C.chance b₀ * g := by
      rw [Finset.sum_eq_single_of_mem s₀ (C.mem_states s₀) fun s _ hs => Finset.sum_eq_zero fun b _ => ite_eq_right hs,
        Finset.sum_eq_single_of_mem b₀ hbP fun b _ hb => by rw [ite_eq_left rfl, ite_eq_right hb]]
      rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [e2]; linarith

end Lex.BareFactsKept

#print axioms Lex.BareFactsKept.harm_enough
#print axioms Lex.BareFactsKept.harm_stopped
#print axioms Lex.BareFactsKept.bad_actor_harm
#print axioms Lex.BareFactsKept.of_harms
#print axioms Lex.BareFactsKept.joy_enough
#print axioms Lex.BareFactsKept.joy_count
#print axioms Lex.BareFactsKept.joy_limits
#print axioms Lex.BareFactsKept.liberty_enough
#print axioms Lex.BareFactsKept.burden_idle
#print axioms Lex.BareFactsKept.option_keeps
#print axioms Lex.BareFactsKept.appeal_enough
