import Lex.BareAveraged
import Lex.TortsII
import Lex.ContractsII
import Lex.Obligations

namespace Lex.BareAtCost

open Finset Contract FiniteLots BareExchange HybridRisk APGRowsIINature
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {cap : W.Being → Prop}

theorem at_costP {u v spared cost : C.State → W.Being → ℝ} (h : ∀ s, ∀ b ∈ G, u s b = v s b + spared s b - cost s b)
    (hout : ∀ s b, b ∉ G → v s b ≤ u s b)
    (hend : ∀ s, ∀ a ∈ G, cost s a < spared s a → ∀ s', ∀ b ∈ G, spared s' b < cost s' b → u s a ≤ u s' b)
    (hsum : ∑ i ∈ posG C G, wtP C i * cost i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * spared i.1 i.2) (hs : ∃ s, ∃ a ∈ G, cost s a < spared s a) : SuperiorP C u v := by
  have hk : ∀ i ∈ posG C G, ∀ j ∈ posG C G, v i.1 i.2 < u i.1 i.2 → u j.1 j.2 < v j.1 j.2 → u i.1 i.2 ≤ u j.1 j.2 := fun i hi j hj h1 h2 => by
    have hi' := (Finset.mem_product.1 hi).2
    have hj' := (Finset.mem_product.1 hj).2
    exact hend i.1 i.2 hi' (by have := h i.1 i.2 hi'; linarith) j.1 j.2 hj' (by have := h j.1 j.2 hj'; linarith)
  obtain ⟨s, a, ha, h1⟩ := hs
  have hlt : v s a < u s a := by rw [h s a ha]; linarith
  refine superiorP_of_table hout (ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i) (fun i hi j hj h1 h2 => ?_) ?_
    (Or.inr ⟨(s, a), Finset.mem_product.2 ⟨C.mem_states s, ha⟩, C.weight_pos s a, hlt, fun j hj h2 => ?_⟩))
  · have := hk i hi j hj h1 h2; exact ⟨h1.le.trans this, this.trans h2.le⟩
  · have e : ∑ i ∈ posG C G, wtP C i * u i.1 i.2 = ∑ i ∈ posG C G, wtP C i * v i.1 i.2 +
        (∑ i ∈ posG C G, wtP C i * spared i.1 i.2 - ∑ i ∈ posG C G, wtP C i * cost i.1 i.2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [h i.1 i.2 (Finset.mem_product.1 hi).2]; ring
    show ∑ i ∈ posG C G, wtP C i * v i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * u i.1 i.2
    rw [e]; linarith
  · exact hlt.trans_le (hk (s, a) (Finset.mem_product.2 ⟨C.mem_states s, ha⟩) j hj hlt h2)

theorem at_cost {spared cost : C.State → W.Being → ℝ} (h : ∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b + spared s b - cost s b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hend : ∀ s, ∀ a ∈ G, cost s a < spared s a → ∀ s', ∀ b ∈ G, spared s' b < cost s' b → C.welfare l' s a ≤ C.welfare l' s' b)
    (hsum : ∑ i ∈ posG C G, wtP C i * cost i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * spared i.1 i.2) (hs : ∃ s, ∃ a ∈ G, cost s a < spared s a) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  have hS : C.Superior l' l := at_costP h hout hend hsum hs
  ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem at_cost_averaged {spared cost : C.State → W.Being → ℝ}
    (h : ∀ s, ∀ b ∈ G, C.apgProfile cap (C.welfare l') s b = C.apgProfile cap (C.welfare l) s b + spared s b - cost s b)
    (hout : ∀ s b, b ∉ G → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b)
    (hend : ∀ s, ∀ a ∈ G, cost s a < spared s a → ∀ s', ∀ b ∈ G, spared s' b < cost s' b →
      C.apgProfile cap (C.welfare l') s a ≤ C.apgProfile cap (C.welfare l') s' b)
    (hsum : ∑ i ∈ posG C G, wtP C i * cost i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * spared i.1 i.2) (hs : ∃ s, ∃ a ∈ G, cost s a < spared s a) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) :=
  have hS : C.SuperiorAPG cap l' l := at_costP h hout hend hsum hs
  ⟨hS, fun hf hj => hj.2 l' hf hS⟩

theorem cost_needed {spared cost : C.State → W.Being → ℝ} (h : ∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b + spared s b - cost s b)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hsum : ∑ i ∈ posG C G, wtP C i * spared i.1 i.2 < ∑ i ∈ posG C G, wtP C i * cost i.1 i.2) : ¬ C.Prefers l' l := fun hp => by
  obtain ⟨T, hT, hG⟩ := (hp.and (Filter.eventually_ge_atTop (G.sup W.gen))).exists
  have h1 : valueP C T id (C.welfare l) ≤ valueP C T id (C.welfare l') := hT id chooser_id
  rw [value_split (G := G) (fun b hb => (Finset.le_sup hb).trans hG) id (C.welfare l), value_split (G := G) (fun b hb => (Finset.le_sup hb).trans hG) id (C.welfare l')] at h1
  classical
  have e1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ G, C.prob s * C.chance b * id (C.welfare l' s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ G, C.prob s * C.chance b * id (C.welfare l s b) :=
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by rw [hout s b (Finset.mem_filter.1 hb).2]
  have e : ∑ i ∈ posG C G, wtP C i * id (C.welfare l' i.1 i.2) = ∑ i ∈ posG C G, wtP C i * id (C.welfare l i.1 i.2) +
      (∑ i ∈ posG C G, wtP C i * spared i.1 i.2 - ∑ i ∈ posG C G, wtP C i * cost i.1 i.2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by simp only [id]; rw [h i.1 i.2 (Finset.mem_product.1 hi).2]; ring
  rw [e1, e] at h1
  linarith

theorem better_at_cost {lP : C.Law} {κ : C.State → W.Being → ℝ} (hP : ∀ s b, C.welfare l s b ≤ C.welfare lP s b) (h : ∀ s b, C.welfare l' s b = C.welfare lP s b - κ s b)
    (hκ : ∀ s b, b ∉ G → κ s b = 0)
    (hend : ∀ s, ∀ a ∈ G, C.welfare l s a < C.welfare l' s a → ∀ s', ∀ b ∈ G, C.welfare l' s' b < C.welfare l s' b → C.welfare l' s a ≤ C.welfare l' s' b)
    (hsum : ∑ i ∈ posG C G, wtP C i * κ i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * (C.welfare lP i.1 i.2 - C.welfare l i.1 i.2))
    (hs : ∃ s, ∃ a ∈ G, C.welfare l s a < C.welfare l' s a) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine at_cost (G := G) (spared := fun s b => C.welfare lP s b - C.welfare l s b) (cost := κ) (fun s b _ => by rw [h]; ring)
    (fun s b hb => by rw [h, hκ s b hb, sub_zero]; exact hP s b) (fun s a ha h1 s' b hb h2 => hend s a ha ?_ s' b hb ?_) hsum (hs.imp fun s => Exists.imp fun a ⟨ha, h1⟩ => ⟨ha, ?_⟩)
  · rw [h]; linarith
  · rw [h]; linarith
  · rw [h] at h1; linarith

section Five

variable {lP : C.Law} {κ : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare l' s b = C.welfare lP s b - κ s b) (hκ : ∀ s b, b ∉ G → κ s b = 0)
  (hend : ∀ s, ∀ a ∈ G, C.welfare l s a < C.welfare l' s a → ∀ s', ∀ b ∈ G, C.welfare l' s' b < C.welfare l s' b → C.welfare l' s a ≤ C.welfare l' s' b)
  (hsum : ∑ i ∈ posG C G, wtP C i * κ i.1 i.2 ≤ ∑ i ∈ posG C G, wtP C i * (C.welfare lP i.1 i.2 - C.welfare l i.1 i.2))
  (hs : ∃ s, ∃ a ∈ G, C.welfare l s a < C.welfare l' s a)

include h hκ hend hsum hs

theorem vehicle_at_cost {k : W.Being} {V : Finset W.Being} {base : W.Being → ℝ} {hh a : ℝ} (hD : Corporations.Vehicle C k V l lP base hh a) (ha : 0 ≤ a) (hah : a ≤ hh) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine better_at_cost (fun s b => ?_) h hκ hend hsum hs
  by_cases hb : b ∈ V
  · rw [(hD.pierced s).1 b hb]
    by_cases hbad : C.bad s k
    · rw [(hD.shield_bad s hbad).1 b hb]; linarith
    · rw [(hD.shield_good s hbad).1 b hb]
  · by_cases hk : b = k
    · subst hk
      rw [(hD.pierced s).2]
      by_cases hbad : C.bad s b
      · rw [(hD.shield_bad s hbad).2]; have : 0 ≤ (V.card : ℝ) * a := by positivity
        linarith
      · rw [(hD.shield_good s hbad).2]
    · exact (hD.others s b hb hk).ge

theorem tenancy_at_cost {host b : W.Being} (hT : Contract.Tenancy C l lP host b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  better_at_cost (fun s c => by
    by_cases h1 : c = b
    · subst h1; exact hT.hosted_le s
    · by_cases h2 : c = host
      · subst h2; exact hT.host_le s
      · exact hT.others_le s c h1 h2) h hκ hend hsum hs

theorem rescue_at_cost {r v : W.Being} (hR : Obligations.RewardedRescue C r v l lP) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  better_at_cost (fun s c => by
    by_cases h1 : c = r
    · subst h1; exact hR.rescuer s
    · by_cases h2 : c = v
      · subst h2; exact hR.victim s
      · exact hR.rest s c h1 h2) h hκ hend hsum hs

theorem cap_at_cost {b : W.Being} (hR : ContractsII.CapRations C b l lP) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  better_at_cost hR.le h hκ hend hsum hs

theorem insurance_at_cost (hO : TortsII.OnlyInsures C lP l) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  better_at_cost hO.no_better h hκ hend hsum hs

end Five

theorem price_averaged [Nonempty C.State] {I : Finset W.Being} {w c k : ℝ} {r : C.State → ℝ} (hU : ∀ b ∈ I, cap b → ∀ s, C.welfare l s b = w + r s)
    (hL : ∀ b ∈ I, cap b → ∀ s, C.welfare l' s b = w + max (r s) (-c) - k) (hn : ∀ b ∈ I, cap b → NatureRisk C l b) (hn' : ∀ b ∈ I, cap b → NatureRisk C l' b)
    (hsame : ∀ b, ¬ (b ∈ I ∧ cap b) → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hk : k * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * Corporations.shortfall c (r s)) :
    (C.SuperiorAPG cap l' l ↔ (∃ b ∈ I, cap b) ∧ k * ∑ s ∈ C.states, C.prob s < ∑ s ∈ C.states, C.prob s * Corporations.shortfall c (r s)) ∧ ¬ C.SuperiorAPG cap l l' := by
  have e : ∀ b ∈ I, cap b → ex C (C.welfare l') b = ex C (C.welfare l) b + (∑ s ∈ C.states, C.prob s * Corporations.shortfall c (r s) - k * ∑ s ∈ C.states, C.prob s) := fun b hb hc => by
    unfold ex
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [hU b hb hc s, hL b hb hc s, Corporations.max_eq_add_shortfall]; ring
  obtain ⟨h1, h2⟩ := BareAveraged.nature_iff (cap := cap) hn hn' hsame fun b hb hc => by rw [e b hb hc]; linarith
  refine ⟨h1.trans ⟨fun ⟨b, hb, hc, hlt⟩ => ⟨⟨b, hb, hc⟩, ?_⟩, fun ⟨⟨b, hb, hc⟩, hlt⟩ => ⟨b, hb, hc, ?_⟩⟩, h2⟩
  · rw [e b hb hc] at hlt; linarith
  · rw [e b hb hc]; linarith

theorem burden_averaged [Nonempty C.State] {base : W.Being → ℝ} {K K' : C.State → ℝ}
    (hl : ∀ b ∈ G, cap b → ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (base b - K s))
    (hl' : ∀ b ∈ G, cap b → ∑ s ∈ C.states, C.prob s * C.welfare l' s b = ∑ s ∈ C.states, C.prob s * (base b - K' s))
    (hn : ∀ b ∈ G, cap b → NatureRisk C l b) (hn' : ∀ b ∈ G, cap b → NatureRisk C l' b)
    (hsame : ∀ b, ¬ (b ∈ G ∧ cap b) → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hK : ∑ s ∈ C.states, C.prob s * K' s ≤ ∑ s ∈ C.states, C.prob s * K s) :
    (C.SuperiorAPG cap l' l ↔ (∃ b ∈ G, cap b) ∧ ∑ s ∈ C.states, C.prob s * K' s < ∑ s ∈ C.states, C.prob s * K s) ∧ ¬ C.SuperiorAPG cap l l' := by
  have e : ∀ b ∈ G, cap b → ex C (C.welfare l') b = ex C (C.welfare l) b + (∑ s ∈ C.states, C.prob s * K s - ∑ s ∈ C.states, C.prob s * K' s) := fun b hb hc => by
    unfold ex
    rw [hl b hb hc, hl' b hb hc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨h1, h2⟩ := BareAveraged.nature_iff (cap := cap) hn hn' hsame fun b hb hc => by rw [e b hb hc]; linarith
  refine ⟨h1.trans ⟨fun ⟨b, hb, hc, hlt⟩ => ⟨⟨b, hb, hc⟩, ?_⟩, fun ⟨⟨b, hb, hc⟩, hlt⟩ => ⟨b, hb, hc, ?_⟩⟩, h2⟩
  · rw [e b hb hc] at hlt; linarith
  · rw [e b hb hc]; linarith

theorem form_averaged [Nonempty C.State] {lA lB lM : C.Law} {pick : W.Being → Bool} (hM : ∀ b ∈ G, cap b → ∀ s, C.welfare lM s b = if pick b then C.welfare lB s b else C.welfare lA s b)
    (hpick : ∀ b ∈ G, cap b → if pick b then ex C (C.welfare lA) b ≤ ex C (C.welfare lB) b else ex C (C.welfare lB) b ≤ ex C (C.welfare lA) b)
    (hn : ∀ b ∈ G, cap b → NatureRisk C lA b) (hn' : ∀ b ∈ G, cap b → NatureRisk C lM b) (hsame : ∀ b, ¬ (b ∈ G ∧ cap b) → ∀ s, C.welfare lM s b = C.welfare lA s b) :
    (C.SuperiorAPG cap lM lA ↔ ∃ b ∈ G, cap b ∧ ex C (C.welfare lA) b < ex C (C.welfare lB) b) ∧ ¬ C.SuperiorAPG cap lA lM := by
  have e : ∀ b ∈ G, cap b → ex C (C.welfare lM) b = max (ex C (C.welfare lA) b) (ex C (C.welfare lB) b) := fun b hb hc => by
    have h1 := hpick b hb hc
    have h2 : ex C (C.welfare lM) b = if pick b then ex C (C.welfare lB) b else ex C (C.welfare lA) b := by
      unfold ex
      by_cases hp : pick b = true
      · rw [ite_eq_left hp]; exact Finset.sum_congr rfl fun s _ => by rw [hM b hb hc s, ite_eq_left hp]
      · rw [ite_eq_right hp]; exact Finset.sum_congr rfl fun s _ => by rw [hM b hb hc s, ite_eq_right hp]
    by_cases hp : pick b = true
    · rw [ite_eq_left hp] at h1 h2; rw [h2, max_eq_right h1]
    · rw [ite_eq_right hp] at h1 h2; rw [h2, max_eq_left h1]
  obtain ⟨h1, h2⟩ := BareAveraged.nature_iff (cap := cap) hn hn' hsame fun b hb hc => by rw [e b hb hc]; exact le_max_left _ _
  refine ⟨h1.trans ⟨fun ⟨b, hb, hc, hlt⟩ => ⟨b, hb, hc, ?_⟩, fun ⟨b, hb, hc, hlt⟩ => ⟨b, hb, hc, ?_⟩⟩, h2⟩
  · rw [e b hb hc] at hlt; exact (lt_max_iff.1 hlt).resolve_left (lt_irrefl _)
  · rw [e b hb hc]; exact lt_max_of_lt_right hlt

noncomputable def wK : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 9 else 10) else if b = 1 then (if l then 5 else 2) else 0

theorem numbers_cost : (mk wK).Superior true false ∧ ¬ (mk wK).Justified false ∧ wK true 0 0 < wK false 0 0 := by
  have hrow : ∀ (f : Fin 3 × Fin 5 → ℝ), ∑ i ∈ posG (mk wK) ({0, 1} : Finset (Fin 5)), f i = ∑ s : Fin 3, (f (s, 0) + f (s, 1)) := fun f => by
    rw [Finset.sum_product]; exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_pair (by decide)]
  have r := at_cost (C := mk wK) (G := ({0, 1} : Finset (Fin 5))) (l := false) (l' := true) (spared := fun _ b => if b = (1 : Fin 5) then 3 else 0) (cost := fun _ b => if b = (0 : Fin 5) then 1 else 0)
    (fun s b hb => by
      show wK true s b = wK false s b + _ - _
      fin_cases hb <;> norm_num [wK])
    (fun s b hb => by
      show wK false s b ≤ wK true s b
      have h0 : b ≠ 0 := fun e => hb (by subst e; decide)
      have h1 : b ≠ 1 := fun e => hb (by subst e; decide)
      simp [wK, h0, h1])
    (fun s a ha h1 s' b hb h2 => by
      show wK true s a ≤ wK true s' b
      fin_cases ha <;> fin_cases hb <;>
        first
        | (exfalso; norm_num at h1; done)
        | (exfalso; norm_num at h2; done)
        | norm_num [wK])
    (by rw [hrow, hrow]; exact Finset.sum_le_sum fun s _ => by
          show (1 : ℝ) * 1 * _ + 1 * 1 * _ ≤ 1 * 1 * _ + 1 * 1 * _
          norm_num)
    ⟨(0 : Fin 3), (1 : Fin 5), by decide, by norm_num⟩
  exact ⟨r.1, r.2 (Set.mem_univ _), by norm_num [wK]⟩

end Lex.BareAtCost

#print axioms Lex.BareAtCost.at_cost
#print axioms Lex.BareAtCost.at_cost_averaged
#print axioms Lex.BareAtCost.cost_needed
#print axioms Lex.BareAtCost.better_at_cost
#print axioms Lex.BareAtCost.vehicle_at_cost
#print axioms Lex.BareAtCost.tenancy_at_cost
#print axioms Lex.BareAtCost.rescue_at_cost
#print axioms Lex.BareAtCost.cap_at_cost
#print axioms Lex.BareAtCost.insurance_at_cost
#print axioms Lex.BareAtCost.price_averaged
#print axioms Lex.BareAtCost.burden_averaged
#print axioms Lex.BareAtCost.form_averaged
#print axioms Lex.BareAtCost.numbers_cost
