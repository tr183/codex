import Lex.BareCivilCases

namespace Lex.BareFacts

open Finset Contract FiniteLots BareExchange

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem two_levels {x y g c : ℝ} (hc : 0 ≤ c) (hgc : g ≤ c) (hst : 0 < g → y ≤ x - g) :
    min x y ≤ min (x - g) (y + c) ∧ x + y ≤ x - g + (y + c) := by
  refine ⟨?_, by linarith⟩
  rcases le_or_gt g 0 with h | h
  · exact min_le_min (by linarith) (by linarith)
  · exact (min_le_right x y).trans (le_min (hst h) (by linarith))

theorem two_levels_strict {x y g c : ℝ} (hc : 0 < c) (h : g < c ∨ y < x - g) :
    min x y < min (x - g) (y + c) ∨ x + y < x - g + (y + c) := by
  rcases h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl ((min_le_right x y).trans_lt (lt_min h (by linarith)))

theorem undone_superior {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) {g c : C.State → ℝ}
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x - g s) (hy : ∀ s, C.welfare l' s y = C.welfare l s y + c s) (hc : ∀ s, 0 ≤ c s)
    (hgc : ∀ s, g s ≤ c s) (hst : ∀ s, 0 < g s → C.welfare l s y ≤ C.welfare l s x - g s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hocc : ∃ s, 0 < c s ∧ (g s < c s ∨ C.welfare l s y < C.welfare l s x - g s)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀, h0, h1⟩ := hocc
  refine pair_superior hxy hch (fun s => ?_) (fun s => ?_) hrest ⟨s₀, ?_⟩
  · rw [hx, hy]; exact (two_levels (hc s) (hgc s) (hst s)).1
  · rw [hx, hy]; exact (two_levels (hc s) (hgc s) (hst s)).2
  · rw [hx, hy]; exact two_levels_strict h0 h1

theorem undone_superiorAPG {cap : W.Being → Prop} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) {g c : C.State → ℝ}
    (hx : ∀ s, C.apgProfile cap (C.welfare l') s x = C.apgProfile cap (C.welfare l) s x - g s)
    (hy : ∀ s, C.apgProfile cap (C.welfare l') s y = C.apgProfile cap (C.welfare l) s y + c s) (hc : ∀ s, 0 ≤ c s) (hgc : ∀ s, g s ≤ c s)
    (hst : ∀ s, 0 < g s → C.apgProfile cap (C.welfare l) s y ≤ C.apgProfile cap (C.welfare l) s x - g s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b)
    (hocc : ∃ s, 0 < c s ∧ (g s < c s ∨ C.apgProfile cap (C.welfare l) s y < C.apgProfile cap (C.welfare l) s x - g s)) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  obtain ⟨s₀, h0, h1⟩ := hocc
  refine pair_superiorAPG hxy hch (fun s => ?_) (fun s => ?_) hrest ⟨s₀, ?_⟩
  · rw [hx, hy]; exact (two_levels (hc s) (hgc s) (hst s)).1
  · rw [hx, hy]; exact (two_levels (hc s) (hgc s) (hst s)).2
  · rw [hx, hy]; exact two_levels_strict h0 h1

theorem agreed_exchange_superior {x y : W.Being} {worth price cost : C.State → ℝ}
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x + (worth s - price s)) (hy : ∀ s, C.welfare l' s y = C.welfare l s y + (price s - cost s))
    (h1 : ∀ s, cost s ≤ price s) (h2 : ∀ s, price s ≤ worth s) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hocc : ∃ s, cost s < worth s) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀, h0⟩ := hocc
  have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by
    by_cases hbx : b = x
    · subst hbx; rw [hx]; linarith [h2 s]
    · by_cases hby : b = y
      · subst hby; rw [hy]; linarith [h1 s]
      · exact hrest s b hbx hby, by
    rcases lt_or_ge (price s₀) (worth s₀) with h | h
    · exact ⟨s₀, x, by rw [hx]; linarith⟩
    · exact ⟨s₀, y, by rw [hy]; linarith⟩⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem idle_rule_superior {κ : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare l s b = C.welfare l' s b - κ s b) (hκ : ∀ s b, 0 ≤ κ s b)
    (hocc : ∃ s b, 0 < κ s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀, b₀, h0⟩ := hocc
  have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by rw [h]; linarith [hκ s b], s₀, b₀, by rw [h]; linarith⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem choice_superior {G : Finset W.Being} {lA lB lM : C.Law} (hG : ∀ s, ∀ b ∈ G, C.welfare lM s b = max (C.welfare lA s b) (C.welfare lB s b))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lA s b) :
    C.Prefers lM lA ∧ ((∃ s, ∃ b ∈ G, C.welfare lA s b < C.welfare lB s b) → C.Superior lM lA) := by
  have h : ∀ s b, C.welfare lA s b ≤ C.welfare lM s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [hG s b hb]; exact le_max_left _ _
    · exact (hout s b hb).ge
  exact ⟨prefers_of_le h, fun ⟨s, b, hb, hlt⟩ => superior_of_paretoBetter ⟨h, s, b, by rw [hG s b hb]; exact hlt.trans_le (le_max_right _ _)⟩⟩

theorem control_superior {O : Finset W.Being} {θ base : W.Being → ℝ} {V u waste κ : ℝ} (hθ : ∀ b ∈ O, 0 ≤ θ b)
    (h : ∀ s, ∀ b ∈ O, C.welfare l s b = base b + θ b * (V - u - waste)) (h' : ∀ s, ∀ b ∈ O, C.welfare l' s b = base b + θ b * (V - u - κ))
    (hout : ∀ s b, b ∉ O → C.welfare l' s b = C.welfare l s b) (hκ : κ < waste) (hocc : ∃ b ∈ O, 0 < θ b) [Nonempty C.State] :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀, h0⟩ := hocc
  have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by
    by_cases hb : b ∈ O
    · rw [h s b hb, h' s b hb]
      linarith [mul_le_mul_of_nonneg_left (show V - u - waste ≤ V - u - κ by linarith) (hθ b hb)]
    · exact (hout s b hb).ge, s, b₀, by
    rw [h s b₀ hb₀, h' s b₀ hb₀]
    linarith [mul_lt_mul_of_pos_left (show V - u - waste < V - u - κ by linarith) h0]⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

variable {x y : W.Being}

def Facts (C : Contract W) (l l' : C.Law) (x y : W.Being) (s : C.State) : Prop :=
  C.welfare l s x - C.welfare l' s x ≤ C.welfare l' s y - C.welfare l s y ∧ C.welfare l s y ≤ C.welfare l' s y ∧
    (C.welfare l' s x < C.welfare l s x → C.welfare l s y ≤ C.welfare l' s x)

theorem consentDefect_facts (h : Contracts.ConsentDefect C x y l l') {s : C.State} (hs : C.bad s x) : Facts C l l' x y s :=
  ⟨by linarith [h.no_gain s hs], (h.victim_low s hs).2, fun _ => (h.victim_low s hs).1⟩

theorem exploitativeTerm_facts {g c : ℝ} (h : Contracts.ExploitativeTerm C x y g c l l') (hc : 0 ≤ c) (hgc : g ≤ c) (s : C.State) :
    Facts C l l' x y s := by
  have h1 := h.drafter s; have h2 := h.reader s; have h3 := h.weaker s
  exact ⟨by linarith, by linarith, fun _ => by linarith⟩

theorem knownMistake_facts {t : C.State → ℝ} (h : ContractsII.KnownMistake C x y l l' t) (s : C.State) : Facts C l l' x y s := by
  have h1 := h.knower s; have h2 := h.mistaken s; have h3 := h.nonneg s; have h4 := h.means s
  exact ⟨by linarith, by linarith, fun _ => by linarith⟩

theorem lossyTransfer_facts {w : C.State → Prop} (h : ContractsII.LossyTransfer C x y l l' w) {s : C.State} (hs : w s) : Facts C l l' x y s :=
  ⟨by linarith [h.loss s hs], (h.loser s hs).2, fun _ => (h.loser s hs).1⟩

theorem reimbursement_facts {r v : W.Being} {e : C.State → ℝ} (h : Obligations.Reimbursement C r v l l' e) (s : C.State) : Facts C l l' v r s := by
  have h1 := h.rescuer s; have h2 := h.victim s; have h3 := h.nonneg s; have h4 := h.means s
  exact ⟨by linarith, by linarith, fun _ => by linarith⟩

theorem bothSides_facts {a₁ a₂ : W.Being} {t : C.State → ℝ} (h : Obligations.BothSides C a₁ a₂ x y l l' t) (s : C.State) : Facts C l l' x y s := by
  have h1 := h.winner s; have h2 := h.loser s; have h3 := h.nonneg s; have h4 := h.means s
  exact ⟨by linarith, by linarith, fun _ => by linarith⟩

theorem superior_of_facts (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h : ∀ s, Facts C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hocc : ∃ s, C.welfare l s y < C.welfare l' s y ∧ (C.welfare l s x - C.welfare l' s x < C.welfare l' s y - C.welfare l s y ∨
      C.welfare l s y < C.welfare l' s x)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  undone_superior hxy hch (g := fun s => C.welfare l s x - C.welfare l' s x) (c := fun s => C.welfare l' s y - C.welfare l s y)
    (fun s => by ring) (fun s => by ring) (fun s => by linarith [(h s).2.1]) (fun s => (h s).1)
    (fun s hg => by linarith [(h s).2.2 (by linarith)]) hrest
    (hocc.imp fun s hs => ⟨by linarith [hs.1], hs.2.imp id fun k => by linarith⟩)

end Lex.BareFacts
