import Lex.BareCourtFacts

namespace Lex.BareFineRaised

open Finset Contract Filter BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being}

section Count

open Classical

variable {crime crime' : C.State → Prop} {T harm : C.State → ℝ} {χ : ℝ}

theorem net_eq (hχ : ∀ x ∈ S, C.chance x = χ) (h : ∀ s, ∑ x ∈ S, C.welfare l s x = T s - if crime s then harm s else 0)
    (h' : ∀ s, ∑ x ∈ S, C.welfare l' s x = T s - if crime' s then harm s else 0) :
    net C S (C.welfare l') (C.welfare l) = χ * ∑ s ∈ C.states, C.prob s * ((if crime s then harm s else 0) - if crime' s then harm s else 0) := by
  unfold net
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∑ x ∈ S, C.prob s * C.chance x * (C.welfare l' s x - C.welfare l s x) = C.prob s * χ * (∑ x ∈ S, C.welfare l' s x - ∑ x ∈ S, C.welfare l s x) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hχ x hx]
  rw [e, h, h']; ring

theorem prefers_iff_prevents (hS : S.Nonempty) (hχ : ∀ x ∈ S, C.chance x = χ) (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x)
    (h : ∀ s, ∑ x ∈ S, C.welfare l s x = T s - if crime s then harm s else 0) (h' : ∀ s, ∑ x ∈ S, C.welfare l' s x = T s - if crime' s then harm s else 0)
    (hharm : ∀ s, crime s → 0 < harm s) (hdet : ∀ s, crime' s → crime s) :
    (0 < net C S (C.welfare l') (C.welfare l) ↔ ∃ s, crime s ∧ ¬ crime' s) ∧
      ((∀ᶠ N in atTop, C.value N id l < C.value N id l') ↔ ∃ s, crime s ∧ ¬ crime' s) := by
  have hpos : 0 < χ := by obtain ⟨x, hx⟩ := hS; exact hχ x hx ▸ C.chance_pos x
  have h1 : 0 < net C S (C.welfare l') (C.welfare l) ↔ ∃ s, crime s ∧ ¬ crime' s := by
    rw [net_eq hχ h h', mul_pos_iff_of_pos_left hpos]
    have hnn : ∀ s ∈ C.states, 0 ≤ C.prob s * ((if crime s then harm s else 0) - if crime' s then harm s else 0) := fun s _ => by
      refine mul_nonneg (C.prob_pos s).le ?_
      by_cases hc' : crime' s
      · simp [hc', hdet s hc']
      · by_cases hc : crime s
        · simp [hc, hc', (hharm s hc).le]
        · simp [hc, hc']
    constructor
    · intro hlt
      by_contra hn
      push Not at hn
      refine absurd hlt (not_lt.2 (Finset.sum_nonpos fun s _ => ?_))
      by_cases hc : crime s
      · simp [hc, hn s hc]
      · have hc' : ¬ crime' s := fun h => hc (hdet s h)
        simp [hc, hc']
    · rintro ⟨s, hc, hc'⟩
      refine Finset.sum_pos' hnn ⟨s, C.mem_states s, mul_pos (C.prob_pos s) ?_⟩
      simp [hc, hc', hharm s hc]
  refine ⟨h1, ?_⟩
  rw [← h1]
  have e := BareAnyTwo.value_id_sub (C := C) (S := S) (l := l) (l' := l') ho
  constructor
  · intro hv
    obtain ⟨N, hN1, hN2⟩ := (hv.and e).exists
    linarith
  · intro hv
    filter_upwards [e] with N hN
    linarith

theorem fine_raised {O P : Finset W.Being} (hd : Disjoint O P) (hO : O.Nonempty) (hχ : ∀ x ∈ O ∪ P, C.chance x = χ) {q : C.State → W.Being → ℝ} {share : W.Being → ℝ} (hshare : ∑ x ∈ P, share x = 1)
    {F F' : ℝ} {conv conv' : C.State → W.Being → Prop}
    (hoff : ∀ s, ∀ x ∈ O, C.welfare l s x = q s x - (if conv s x then F else 0) ∧ C.welfare l' s x = q s x - (if conv' s x then F' else 0))
    (hpay : ∀ s, ∀ x ∈ P, C.welfare l s x = q s x - share x * ((if crime s then harm s else 0) - ∑ y ∈ O, if conv s y then F else 0) ∧
      C.welfare l' s x = q s x - share x * ((if crime' s then harm s else 0) - ∑ y ∈ O, if conv' s y then F' else 0))
    (ho : ∀ s x, x ∉ O → x ∉ P → C.welfare l' s x = C.welfare l s x) (hharm : ∀ s, crime s → 0 < harm s) (hdet : ∀ s, crime' s → crime s) :
    (0 < net C (O ∪ P) (C.welfare l') (C.welfare l) ↔ ∃ s, crime s ∧ ¬ crime' s) ∧
      ((∀ᶠ N in atTop, C.value N id l < C.value N id l') ↔ ∃ s, crime s ∧ ¬ crime' s) := by
  have key : ∀ (G : ℝ) (cv : C.State → W.Being → Prop) (cr : C.State → Prop) (k : C.Law) (s : C.State),
      (∀ x ∈ O, C.welfare k s x = q s x - (if cv s x then G else 0)) →
      (∀ x ∈ P, C.welfare k s x = q s x - share x * ((if cr s then harm s else 0) - ∑ y ∈ O, if cv s y then G else 0)) →
      ∑ x ∈ O ∪ P, C.welfare k s x = ∑ x ∈ O ∪ P, q s x - if cr s then harm s else 0 := fun G cv cr k s h1 h2 => by
    rw [Finset.sum_union hd, Finset.sum_union hd, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hshare]
    ring
  exact prefers_iff_prevents (S := O ∪ P) (T := fun s => ∑ x ∈ O ∪ P, q s x) (hO.mono Finset.subset_union_left) hχ
    (fun s x hx => by rw [Finset.mem_union, not_or] at hx; exact ho s x hx.1 hx.2)
    (fun s => key F conv crime l s (fun x hx => (hoff s x hx).1) fun x hx => (hpay s x hx).1)
    (fun s => key F' conv' crime' l' s (fun x hx => (hoff s x hx).2) fun x hx => (hpay s x hx).2) hharm hdet

end Count

section Numbers

open SmallTable

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 100 - (if l then (if s = 0 ∨ s = 2 then 40 else 0) else (if s = 0 then 10 else 0))
  else if b = 1 then 200 - 2 / 5 * (if l then (if s = 0 then -10 else if s = 1 then 0 else -40) else (if s = 0 then 20 else if s = 1 then 30 else 0))
  else if b = 2 then 300 - 3 / 5 * (if l then (if s = 0 then -10 else if s = 1 then 0 else -40) else (if s = 0 then 20 else if s = 1 then 30 else 0)) else 50

noncomputable def base (b : Fin 5) : ℝ := if b = 0 then 100 else if b = 1 then 200 else 300

noncomputable def part (b : Fin 5) : ℝ := if b = 1 then 2 / 5 else 3 / 5

def convicted (l : Bool) (s : Fin 3) : Prop := s = 0 ∨ (l = true ∧ s = 2)

def committed (l : Bool) (s : Fin 3) : Prop := s = 0 ∨ (l = false ∧ s = 1)

example : ∀ᶠ N in atTop, (mk tab).value N id false < (mk tab).value N id true := by
  classical
  refine (fine_raised (C := mk tab) (l := false) (l' := true) (O := ({0} : Finset (Fin 5))) (P := ({1, 2} : Finset (Fin 5))) (χ := 1) (by decide) ⟨_, Finset.mem_singleton_self _⟩ (fun _ _ => rfl)
    (q := fun _ b => base b) (share := part) ?_ (F := 10) (F' := 40)
    (conv := fun s _ => convicted false s) (conv' := fun s _ => convicted true s) (crime := committed false) (crime' := committed true)
    (harm := fun _ => 30) (fun s x hx => ?_) (fun s x hx => ?_) (fun s x h1 h2 => ?_) (fun _ _ => by norm_num) fun s h => ?_).2.2 ⟨(1 : Fin 3), Or.inr ⟨rfl, rfl⟩, ?_⟩
  · rw [Finset.sum_pair (by decide)]; norm_num [part]
  · rw [Finset.mem_singleton] at hx; subst hx
    refine ⟨?_, ?_⟩
    · show tab false s 0 = base 0 - if convicted false s then 10 else 0
      unfold tab base convicted; fin_cases s <;> norm_num
    · show tab true s 0 = base 0 - if convicted true s then 40 else 0
      unfold tab base convicted; fin_cases s <;> norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.sum_singleton, Finset.sum_singleton]
    refine ⟨?_, ?_⟩
    · show tab false s x = base x - part x * ((if committed false s then 30 else 0) - if convicted false s then 10 else 0)
      unfold tab base part committed convicted; rcases hx with rfl | rfl <;> fin_cases s <;> norm_num
    · show tab true s x = base x - part x * ((if committed true s then 30 else 0) - if convicted true s then 40 else 0)
      unfold tab base part committed convicted; rcases hx with rfl | rfl <;> fin_cases s <;> norm_num
  · rw [Finset.mem_singleton] at h1
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    show tab true s x = tab false s x
    simp [tab, h1, h2.1, h2.2]
  · rcases h with h | h
    · exact Or.inl h
    · exact absurd h.1 (by decide)
  · rintro (h | h)
    · exact absurd h (by decide)
    · exact absurd h.1 (by decide)

end Numbers

end Lex.BareFineRaised

#print axioms Lex.BareFineRaised.net_eq
#print axioms Lex.BareFineRaised.prefers_iff_prevents
#print axioms Lex.BareFineRaised.fine_raised
