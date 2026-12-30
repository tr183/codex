import Lex.BareDeals

namespace Lex.BareSated

open Finset Contract Markets

section Economy

variable {A Q : Type} [Fintype A] [Fintype Q] {E : Economy A Q} {x : A → Q → ℝ}

def Sated (E : Economy A Q) (x : A → Q → ℝ) (i : A) : Prop := ∀ y, 0 ≤ y → E.u i y ≤ E.u i (x i)

theorem equilibrium_of_sated [Nonempty A] (hx : E.ParetoEfficient x) (hu : ∀ i, Sated E x i ∨ LNS (E.u i))
    (hc : ∀ i, ¬ Sated E x i → ConvexPrefs (E.u i)) (hcont : ∀ i, ¬ Sated E x i → ContinuousOn (E.u i) {y | 0 ≤ y})
    (hint : ∀ i, ¬ Sated E x i → ∀ g, 0 < x i g) :
    ∃ ω : A → Q → ℝ, (∀ g, ∑ i, ω i g = ∑ i, E.endow i g) ∧ ∃ p, (E.withEndow ω).Equilibrium p x := by
  classical
  have hsplit : ∀ f : A → ℝ, ∑ i, f i = ∑ i : {i // ¬ Sated E x i}, f i + ∑ i : {i // ¬ ¬ Sated E x i}, f i := fun f =>
    (Fintype.sum_subtype_add_sum_subtype (fun i => ¬ Sated E x i) f).symm
  by_cases hne : Nonempty {i // ¬ Sated E x i}
  · obtain ⟨i₀⟩ := hne
    let d : Q → ℝ := fun g => ∑ i, E.endow i g - ∑ i, x i g
    let E' : Economy {i // ¬ Sated E x i} Q := ⟨fun i g => x i g + if i = i₀ then d g else 0, fun i => E.u i⟩
    have hend : ∀ g, ∑ i, E'.endow i g = ∑ i : {i // ¬ Sated E x i}, x i g + d g := fun g => by
      simp only [E', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hd : ∀ g, 0 ≤ d g := fun g => sub_nonneg.2 (hx.1.2 g)
    have hx' : E'.ParetoEfficient (fun i => x i) := by
      refine ⟨⟨fun i => hx.1.1 i, fun g => by rw [hend]; linarith [hd g]⟩, fun y hy ⟨hle, j, hj⟩ => ?_⟩
      let y' : A → Q → ℝ := fun i => if h : ¬ Sated E x i then y ⟨i, h⟩ else x i
      have e1 : ∀ i : {i // ¬ Sated E x i}, y' i = y i := fun i => by simp only [y', dif_pos i.2]
      have e2 : ∀ i : {i // ¬ ¬ Sated E x i}, y' i = x i := fun i => by simp only [y', dif_neg i.2]
      refine hx.2 y' ⟨fun i => ?_, fun g => ?_⟩ ⟨fun i => ?_, j, by rw [e1 j]; exact hj⟩
      · by_cases h : ¬ Sated E x i
        · rw [e1 ⟨i, h⟩]; exact hy.1 _
        · rw [e2 ⟨i, h⟩]; exact hx.1.1 i
      · have h1 := hy.2 g
        rw [hend] at h1
        have h2 := hsplit fun i => x i g
        have h3 : ∑ i : {i // ¬ Sated E x i}, y' i g = ∑ i, y i g := Finset.sum_congr rfl fun i _ => by rw [e1 i]
        have h4 : ∑ i : {i // ¬ ¬ Sated E x i}, y' i g = ∑ i : {i // ¬ ¬ Sated E x i}, x i g := Finset.sum_congr rfl fun i _ => by rw [e2 i]
        rw [hsplit fun i => y' i g, h3, h4]
        simp only [d] at h1
        linarith
      · by_cases h : ¬ Sated E x i
        · rw [e1 ⟨i, h⟩]; exact hle ⟨i, h⟩
        · rw [e2 ⟨i, h⟩]
    have : Nonempty {i // ¬ Sated E x i} := ⟨i₀⟩
    obtain ⟨ω', hω', p, hp, -, hmax⟩ := hx'.equilibrium_after_redistribution (fun i => (hu i).resolve_left i.2) (fun i => hc i i.2)
      (fun i => hcont i i.2) (fun i => hint i i.2)
    let ω : A → Q → ℝ := fun i => if h : ¬ Sated E x i then ω' ⟨i, h⟩ else x i
    have e1 : ∀ i : {i // ¬ Sated E x i}, ω i = ω' i := fun i => by simp only [ω, dif_pos i.2]
    have e2 : ∀ i : {i // ¬ ¬ Sated E x i}, ω i = x i := fun i => by simp only [ω, dif_neg i.2]
    have hω : ∀ g, ∑ i, ω i g = ∑ i, E.endow i g := fun g => by
      have h2 := hsplit fun i => x i g
      have h3 : ∑ i : {i // ¬ Sated E x i}, ω i g = ∑ i, ω' i g := Finset.sum_congr rfl fun i _ => by rw [e1 i]
      have h4 : ∑ i : {i // ¬ ¬ Sated E x i}, ω i g = ∑ i : {i // ¬ ¬ Sated E x i}, x i g := Finset.sum_congr rfl fun i _ => by rw [e2 i]
      rw [hsplit fun i => ω i g, h3, h4, hω', hend]
      simp only [d]
      linarith
    refine ⟨ω, hω, p, hp, ⟨hx.1.1, fun g => ?_⟩, fun i => ?_⟩
    · show ∑ i, x i g ≤ ∑ i, ω i g
      rw [hω]; exact hx.1.2 g
    · by_cases h : ¬ Sated E x i
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hmax ⟨i, h⟩
        have e : (E.withEndow ω).endow i = ω' ⟨i, h⟩ := e1 ⟨i, h⟩
        refine ⟨⟨h1, by rw [e]; exact h2⟩, fun y hy => h3 y ⟨hy.1, ?_⟩⟩
        have := hy.2
        rw [e] at this
        exact this
      · have e : (E.withEndow ω).endow i = x i := e2 ⟨i, h⟩
        exact ⟨⟨hx.1.1 i, by rw [e]⟩, fun y hy => not_not.1 h y hy.1⟩
  · have hs : ∀ i, Sated E x i := fun i => by
      by_contra h; exact hne ⟨⟨i, h⟩⟩
    have h0 : ∀ z : Q → ℝ, cost (0 : Q → ℝ) z = 0 := fun z => Finset.sum_eq_zero fun g _ => by simp
    exact ⟨E.endow, fun _ => rfl, 0, le_rfl, hx.1, fun i => ⟨⟨hx.1.1 i, by rw [h0, h0]⟩, fun y hy => hs i y hy.1⟩⟩

omit [Fintype A] [Fintype Q] in

theorem nonsatiated_case (h : ∀ i, LNS (E.u i)) (i : A) : Sated E x i ∨ LNS (E.u i) := Or.inr (h i)

end Economy

variable {W : World} {C : Contract W} {l : C.Law} {Q : Type} [Fintype Q] [Fintype W.Being] {E : C.State → Economy W.Being Q}
  {alloc : C.Law → C.State → W.Being → Q → ℝ}

theorem market_or_better [Nonempty W.Being] {s : C.State} (hf : (E s).Feasible (alloc l s))
    (hown : ∀ b, C.welfare l s b ≤ (E s).u b (alloc l s b)) (hu : ∀ b, Sated (E s) (alloc l s) b ∨ LNS ((E s).u b))
    (hc : ∀ b, ¬ Sated (E s) (alloc l s) b → ConvexPrefs ((E s).u b))
    (hcont : ∀ b, ¬ Sated (E s) (alloc l s) b → ContinuousOn ((E s).u b) {y | 0 ≤ y})
    (hint : ∀ b, ¬ Sated (E s) (alloc l s) b → ∀ g, 0 < alloc l s b g) :
    (∃ ω : W.Being → Q → ℝ, (∀ g, ∑ b, ω b g = ∑ b, (E s).endow b g) ∧
        ∃ p, ((E s).withEndow ω).Equilibrium p (alloc l s)) ∨
      ∃ y, (E s).Feasible y ∧ ∀ l', (∀ b, (E s).u b (y b) ≤ C.welfare l' s b) →
        (∀ s', s' ≠ s → ∀ b, C.welfare l s' b ≤ C.welfare l' s' b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  by_cases h : (E s).ParetoEfficient (alloc l s)
  · exact Or.inl (equilibrium_of_sated h hu hc hcont hint)
  · right
    unfold Economy.ParetoEfficient at h
    push Not at h
    obtain ⟨y, hy, hdom, b₀, hb₀⟩ := h hf
    refine ⟨y, hy, fun l' h1 h2 => ?_⟩
    have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s' b => by
      by_cases hs : s' = s
      · subst hs; exact (hown b).trans ((hdom b).trans (h1 b))
      · exact h2 s' hs b, s, b₀, (hown b₀).trans_lt (hb₀.trans_le (h1 b₀))⟩
    exact ⟨hS, fun hf' => not_justified_of_superior hf' hS⟩

theorem sated_example : ∃ E : Economy (Fin 2) (Fin 1), ∃ x, ¬ (∀ i, LNS (E.u i)) ∧ E.ParetoEfficient x ∧
    (∀ i, Sated E x i ∨ LNS (E.u i)) ∧ ∀ i, ¬ Sated E x i → ∀ g, 0 < x i g := by
  refine ⟨⟨fun _ _ => 1, fun i z => if i = 0 then 0 else z 0⟩, fun i _ => if i = 0 then 0 else 2, fun h => ?_, ⟨⟨fun i g => ?_, fun g => ?_⟩, ?_⟩, fun i => ?_, fun i hi g => ?_⟩
  · obtain ⟨y, -, -, hy⟩ := h 0 0 le_rfl 1 one_pos
    simp at hy
  · show (0 : ℝ) ≤ if i = 0 then 0 else 2
    split_ifs <;> norm_num
  · simp [Fin.sum_univ_two]
  · rintro y ⟨hy0, hy⟩ ⟨-, i, hi⟩
    have h1 := hy 0
    have h2 := hy0 0 0
    simp only [Fin.sum_univ_two, Pi.zero_apply] at h1 h2
    fin_cases i
    · simp at hi
    · simp at hi; linarith
  · fin_cases i
    · left; intro y _; simp
    · right
      intro z hz ε hε
      refine ⟨fun g => z g + ε / 2, fun g => ?_, fun g => ?_, ?_⟩
      · have := hz g; simp only [Pi.zero_apply] at this ⊢; linarith
      · simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith
      · simp; linarith
  · fin_cases i
    · exact absurd (fun y _ => by simp) hi
    · simp

end Lex.BareSated
