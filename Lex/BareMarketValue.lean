import Lex.BareAtCost
import Lex.BareSated
import Lex.BareAnySchedule

namespace Lex.BareMarketValue

open Finset Contract FiniteLots BareExchange Markets
open Lex.SmallTable (mk)

section Value

variable {W : World} {C : Contract W} [Fintype W.Being] {Q : Type} [Fintype Q] {l l' : C.Law}

theorem market_unbeaten {s : C.State} {p : Q → ℝ} {u : W.Being → (Q → ℝ) → ℝ} {w : W.Being → ℝ} {x y : W.Being → Q → ℝ}
    (hbest : ∀ b z, 0 ≤ z → cost p z ≤ w b → u b z ≤ u b (x b)) (hthrift : ∀ b z, 0 ≤ z → u b (x b) ≤ u b z → w b ≤ cost p z)
    (hown : ∀ b, u b (x b) ≤ C.welfare l s b) (hy : ∀ b, 0 ≤ y b) (hown' : ∀ b, C.welfare l' s b ≤ u b (y b))
    (hval : ∑ b, cost p (y b) ≤ ∑ b, w b) (hlt : ∃ b, C.welfare l s b < C.welfare l' s b) : ∃ b, C.welfare l' s b < C.welfare l s b := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := hlt
  refine absurd hval (not_le.2 (Finset.sum_lt_sum (fun c _ => hthrift c _ (hy c) ((hown c).trans ((hn c).trans (hown' c)))) ⟨b, Finset.mem_univ b, ?_⟩))
  by_contra hc
  exact absurd ((hbest b _ (hy b) (not_lt.1 hc)).trans (hown b)) (not_le.2 (hb.trans_le (hown' b)))

theorem market_judged_by_distribution {p : C.State → Q → ℝ} {u : C.State → W.Being → (Q → ℝ) → ℝ} {w : C.State → W.Being → ℝ} {x y : C.State → W.Being → Q → ℝ}
    (hbest : ∀ s b z, 0 ≤ z → cost (p s) z ≤ w s b → u s b z ≤ u s b (x s b)) (hthrift : ∀ s b z, 0 ≤ z → u s b (x s b) ≤ u s b z → w s b ≤ cost (p s) z)
    (hown : ∀ s b, u s b (x s b) ≤ C.welfare l s b) (hy : ∀ s b, 0 ≤ y s b) (hown' : ∀ s b, C.welfare l' s b ≤ u s b (y s b))
    (hval : ∀ s, ∑ b, cost (p s) (y s b) ≤ ∑ b, w s b) (hS : C.Superior l' l) : ∃ s b, C.welfare l' s b < C.welfare l s b := by
  by_contra hn
  push Not at hn
  by_cases h : ∃ s b, C.welfare l s b < C.welfare l' s b
  · obtain ⟨s, b, hb⟩ := h
    obtain ⟨c, hc⟩ := market_unbeaten (hbest s) (hthrift s) (hown s) (hy s) (hown' s) (hval s) ⟨b, hb⟩
    exact absurd (hn s c) (not_le.2 hc)
  · push Not at h
    exact Contract.not_superior_of_le h hS

theorem old_market_case {E : C.State → Economy W.Being Q} {alloc : C.Law → C.State → W.Being → Q → ℝ} (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc) (h3 : Nonsatiated C E)
    (hf : l' ∈ C.feasible) {s : C.State} {p : Q → ℝ} (hp : (E s).Equilibrium p (alloc l s)) :
    (∀ b z, 0 ≤ z → cost p z ≤ cost p ((E s).endow b) → (E s).u b z ≤ (E s).u b (alloc l s b)) ∧
      (∀ b z, 0 ≤ z → (E s).u b (alloc l s b) ≤ (E s).u b z → cost p ((E s).endow b) ≤ cost p z) ∧ (∀ b, (E s).u b (alloc l s b) ≤ C.welfare l s b) ∧
      (∀ b, 0 ≤ alloc l' s b) ∧ (∀ b, C.welfare l' s b ≤ (E s).u b (alloc l' s b)) ∧ ∑ b, cost p (alloc l' s b) ≤ ∑ b, cost p ((E s).endow b) :=
  ⟨fun b z h0 h => (hp.2.2 b).2 z ⟨h0, h⟩, fun b z h0 h => le_cost_of_lns hp.1 (h3 s b) (fun y hy hc => (hp.2.2 b).2 y ⟨hy, hc⟩) h0 h, fun b => (h1 l s b).ge, (h2 l' hf s).1,
    fun b => (h1 l' s b).le, sum_cost_le hp.1 (h2 l' hf s).2⟩

end Value

section Exchange

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem exchange_added {t e : C.State → W.Being → ℝ} (h : ∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b + t s b - e s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hend : ∀ s, ∀ a ∈ G, e s a < t s a → ∀ s', ∀ b ∈ G, t s' b < e s' b → C.welfare l' s a ≤ C.welfare l' s' b)
    (hsum : ∑ i ∈ posG C G, wtP C i * e i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * t i.1 i.2) (hs : ∃ s, ∃ a ∈ G, e s a < t s a) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := BareAtCost.at_cost h hout hend hsum hs

theorem exchange_free (hagree : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  BareAnySchedule.nobody_loses hout hagree hs

end Exchange

noncomputable def yM : Fin 5 → ℝ := fun b => if b = 0 then 3 else 1 / 2
noncomputable def wM : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if l then yM b else 1

theorem numbers_market : ∃ b, (mk wM).welfare true (0 : Fin 3) b < (mk wM).welfare false (0 : Fin 3) b := by
  have hc : ∀ z : Fin 1 → ℝ, cost (fun _ => 1) z = z 0 := fun z => by simp [cost]
  refine market_unbeaten (W := Checks.TwoOffices.world) (C := mk wM) (l := false) (l' := true) (s := (0 : Fin 3)) (Q := Fin 1) (p := fun _ => 1) (u := fun _ z => z 0) (w := fun _ => 1) (x := fun _ _ => 1)
    (y := fun b _ => yM b) (fun b z _ h => by rw [hc] at h; exact h) (fun b z _ h => by rw [hc]; exact h) (fun b => ?_) (fun b _ => ?_) (fun b => ?_) ?_ ⟨(0 : Fin 5), ?_⟩
  · exact le_of_eq rfl
  · show (0 : ℝ) ≤ yM b; unfold yM; split_ifs <;> norm_num
  · exact le_of_eq rfl
  · have : ∑ b : Fin 5, cost (fun _ : Fin 1 => (1 : ℝ)) (fun _ => yM b) ≤ ∑ _b : Fin 5, (1 : ℝ) := by
      rw [Finset.sum_congr rfl fun b _ => hc _, Fin.sum_univ_five, Fin.sum_univ_five]; norm_num [yM]
    exact this
  · show (1 : ℝ) < yM 0; norm_num [yM]

noncomputable def wX : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 9 else 10) else if b = 1 then (if l then 4 else 2) else if b = 2 then (if l then 4 else 2) else 0

theorem numbers_exchange : (mk wX).Superior true false ∧ ¬ (mk wX).Justified false := by
  have e20 : (2 : Fin 5) ≠ 0 := by decide
  have hrow : ∀ (f : Fin 3 × Fin 5 → ℝ), ∑ i ∈ posG (mk wX) ({0, 1, 2} : Finset (Fin 5)), f i = ∑ s : Fin 3, (f (s, 0) + f (s, 1) + f (s, 2)) := fun f => by
    rw [Finset.sum_product]; exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have r := exchange_added (C := mk wX) (G := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true) (t := fun _ b => if b = (0 : Fin 5) then 0 else 2) (e := fun _ b => if b = (0 : Fin 5) then 1 else 0)
    (fun s b hb => by
      show wX true s b = wX false s b + _ - _
      fin_cases hb <;> norm_num [wX, e20])
    (fun s b hb => by
      show wX false s b ≤ wX true s b
      have h0 : b ≠ 0 := fun e => hb (by subst e; decide)
      have h1 : b ≠ 1 := fun e => hb (by subst e; decide)
      have h2 : b ≠ 2 := fun e => hb (by subst e; decide)
      simp [wX, h0, h1, h2])
    (fun s a ha h1 s' b hb h2 => by
      show wX true s a ≤ wX true s' b
      fin_cases ha <;> fin_cases hb <;>
        first
        | (exfalso; norm_num at h1; done)
        | (exfalso; norm_num at h2; done)
        | norm_num [wX])
    (by rw [hrow, hrow]; exact Finset.sum_le_sum fun s _ => by
          show (1 : ℝ) * 1 * _ + 1 * 1 * _ + 1 * 1 * _ ≤ 1 * 1 * _ + 1 * 1 * _ + 1 * 1 * _
          norm_num [e20])
    ⟨(0 : Fin 3), (1 : Fin 5), by decide, by norm_num⟩
  exact ⟨r.1, r.2 (Set.mem_univ _)⟩

end Lex.BareMarketValue

#print axioms Lex.BareMarketValue.market_unbeaten
#print axioms Lex.BareMarketValue.market_judged_by_distribution
#print axioms Lex.BareMarketValue.old_market_case
#print axioms Lex.BareMarketValue.exchange_added
#print axioms Lex.BareMarketValue.exchange_free
#print axioms Lex.BareMarketValue.numbers_market
#print axioms Lex.BareMarketValue.numbers_exchange
