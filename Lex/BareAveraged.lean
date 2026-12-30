import Lex.BareTax
import Lex.CoreAPGBridge
import Lex.APGRowsIINature

namespace Lex.BareAveraged

open Finset Contract FiniteLots BareExchange HybridRisk APCommonFactor APGRowsIINature

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {l l' : C.Law}

theorem averaged_iff (h : ∀ s b, C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b) :
    (C.SuperiorAPG cap l' l ↔ ∃ s b, C.apgProfile cap (C.welfare l) s b < C.apgProfile cap (C.welfare l') s b) ∧
      ¬ C.SuperiorAPG cap l l' := by
  have hle : ∀ (T : ℕ) φ, Chooser φ → C.valueAPG cap T φ l ≤ C.valueAPG cap T φ l' := fun T φ hφ =>
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (C.weight_pos s b).le
  refine ⟨⟨fun hS => ?_, fun ⟨s, b, hlt⟩ => ?_⟩, fun hS => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨-, φ, -, hev⟩ := hS
    obtain ⟨T, hT⟩ := hev.exists
    have e : C.apgProfile cap (C.welfare l) = C.apgProfile cap (C.welfare l') :=
      funext fun s => funext fun b => le_antisymm (h s b) (hc s b)
    have : C.valueAPG cap T φ l = C.valueAPG cap T φ l' := by unfold Contract.valueAPG; rw [e]
    exact hT.ne this
  · have hw : ∀ φ, Chooser φ → ∑ q ∈ posG C {b}, wtP C q * φ (C.apgProfile cap (C.welfare l) q.1 q.2) ≤
        ∑ q ∈ posG C {b}, wtP C q * φ (C.apgProfile cap (C.welfare l') q.1 q.2) := fun φ hφ =>
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hφ.1 (h q.1 q.2)) (wtP_nonneg q)
    exact superiorP_of_table (G := {b}) (fun s b _ => h s b) ⟨hw, id, chooser_id,
      Finset.sum_lt_sum (fun q _ => mul_le_mul_of_nonneg_left (h q.1 q.2) (wtP_nonneg q))
        ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, Finset.mem_singleton_self b⟩, mul_lt_mul_of_pos_left hlt (C.weight_pos s b)⟩⟩
  · obtain ⟨-, φ, hφ, hev⟩ := hS
    obtain ⟨T, hT⟩ := hev.exists
    exact absurd (hle T φ hφ) (not_le.2 hT)

theorem profile_nature {m : C.Law} {b : W.Being} (hb : cap b) (h : NatureRisk C m b) (s : C.State) :
    C.apgProfile cap (C.welfare m) s b = ex C (C.welfare m) b := by
  unfold Contract.apgProfile
  rw [if_pos hb, CoreAPGBridge.conductPart_eq_cmean]; exact h s

theorem nature_iff [Nonempty C.State] {D : Finset W.Being} (hn : ∀ b ∈ D, cap b → NatureRisk C l b)
    (hn' : ∀ b ∈ D, cap b → NatureRisk C l' b) (hsame : ∀ b, ¬ (b ∈ D ∧ cap b) → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hm : ∀ b ∈ D, cap b → ex C (C.welfare l) b ≤ ex C (C.welfare l') b) :
    (C.SuperiorAPG cap l' l ↔ ∃ b ∈ D, cap b ∧ ex C (C.welfare l) b < ex C (C.welfare l') b) ∧ ¬ C.SuperiorAPG cap l l' := by
  have hrest : ∀ b, ¬ (b ∈ D ∧ cap b) → ∀ s, C.apgProfile cap (C.welfare l') s b = C.apgProfile cap (C.welfare l) s b := fun b hb s => by
    unfold Contract.apgProfile
    split_ifs
    · exact Contract.conductPart_col (hsame b hb) s
    · exact hsame b hb s
  have h : ∀ s b, C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b := fun s b => by
    by_cases hb : b ∈ D ∧ cap b
    · rw [profile_nature hb.2 (hn b hb.1 hb.2), profile_nature hb.2 (hn' b hb.1 hb.2)]; exact hm b hb.1 hb.2
    · exact (hrest b hb s).ge
  obtain ⟨h1, h2⟩ := averaged_iff h
  refine ⟨h1.trans ⟨fun ⟨s, b, hlt⟩ => ?_, fun ⟨b, hb, hc, hlt⟩ => ?_⟩, h2⟩
  · by_cases hb : b ∈ D ∧ cap b
    · rw [profile_nature hb.2 (hn b hb.1 hb.2), profile_nature hb.2 (hn' b hb.1 hb.2)] at hlt
      exact ⟨b, hb.1, hb.2, hlt⟩
    · exact absurd hlt (hrest b hb s).not_gt
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, b, by rw [profile_nature hc (hn b hb hc), profile_nature hc (hn' b hb hc)]; exact hlt⟩

theorem only_two (h : ∀ s b, C.apgProfile cap (C.welfare l) s b = C.apgProfile cap (C.welfare l') s b) (hf : l ∈ C.feasible)
    (htwo : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.JustifiedAPG cap l := by
  refine ⟨hf, fun m hm => ?_⟩
  rcases htwo m hm with rfl | rfl
  · exact (averaged_iff (l := m) (l' := m) fun s b => le_rfl).2
  · exact (averaged_iff (l := m) (l' := l) fun s b => (h s b).ge).2

theorem nature_only_two [Nonempty C.State] {D : Finset W.Being} (hn : ∀ b ∈ D, cap b → NatureRisk C l b)
    (hn' : ∀ b ∈ D, cap b → NatureRisk C l' b) (hsame : ∀ b, ¬ (b ∈ D ∧ cap b) → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hm : ∀ b ∈ D, cap b → ex C (C.welfare l) b = ex C (C.welfare l') b) (hf : l ∈ C.feasible)
    (htwo : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.JustifiedAPG cap l := by
  refine ⟨hf, fun m hm' => ?_⟩
  rcases htwo m hm' with rfl | rfl
  · exact (averaged_iff (l := m) (l' := m) fun s b => le_rfl).2
  · exact (nature_iff hn' hn (fun b hb s => (hsame b hb s).symm) fun b hb hc => (hm b hb hc).ge).2

theorem sure_superior [Nonempty C.State] (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} {u u' : ℝ}
    (hu : ∀ s, C.welfare l s b₀ = u) (hu' : ∀ s, C.welfare l' s b₀ = u') (hlt : u < u') :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  have hle : ∀ s b, C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b := fun s b => by
    unfold Contract.apgProfile
    split_ifs
    · exact Contract.conductPart_le fun x _ => h x b
    · exact h s b
  have e : ∀ (m : C.Law) (z : ℝ), (∀ s, C.welfare m s b₀ = z) → ∀ s, C.apgProfile cap (C.welfare m) s b₀ = z := fun m z hz s => by
    unfold Contract.apgProfile
    split_ifs
    · rw [Contract.conductPart_of_const fun a b _ => by rw [hz a, hz b]]; exact hz s
    · exact hz s
  obtain ⟨s⟩ := ‹Nonempty C.State›
  have hS := (averaged_iff hle).1.2 ⟨s, b₀, by rw [e l u hu, e l' u' hu']; exact hlt⟩
  exact ⟨hS, fun hf hj => hj.2 l' hf hS⟩

theorem cut_case {D : Finset W.Being} {t : W.Being → ℝ} (h : Contract.Cut C D l l' t) : ∀ b ∈ D, ex C (C.welfare l) b ≤ ex C (C.welfare l') b := h.mean

theorem charge_corrected [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool} {vL vH h : ℝ → ℝ} {p e E nL nH xo : ℝ} {A : Tax.SAlloc}
    (hnL : 0 < nL) (hnH : 0 < nH) (hG : G.Nonempty) (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (nL + nH)) * x < h xo - (p + e * (nL + nH)) * xo)
    (hl : BareTax.Gives C G ty l (Tax.SUL vL h A - TaxBases.harm e nL nH A) (Tax.SUH vH h A - TaxBases.harm e nL nH A))
    (hA : Tax.SAdmissible vL vH h h nL nH p E A) (hd : A.bL ≠ xo ∨ A.bH ≠ xo) :
    ∃ A', Tax.SAdmissible vL vH h h nL nH p E A' ∧ A'.bL = xo ∧ A'.bH = xo ∧
      ∀ l', BareTax.Offers C G ty l l' (Tax.SUL vL h A' - TaxBases.harm e nL nH A') (Tax.SUH vH h A' - TaxBases.harm e nL nH A') →
        C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  obtain ⟨A', hA', h1, h2, -, -, hL, hH⟩ := TaxBases.charge_exact_clean hnL hnH hxo0 hxo hA hd
  obtain ⟨b₀, hb₀⟩ := hG
  have key : ∀ i : Bool, (if i then Tax.SUH vH h A - TaxBases.harm e nL nH A else Tax.SUL vL h A - TaxBases.harm e nL nH A) <
      if i then Tax.SUH vH h A' - TaxBases.harm e nL nH A' else Tax.SUL vL h A' - TaxBases.harm e nL nH A' := by
    intro i; cases i
    · simpa using hL
    · simpa using hH
  refine ⟨A', hA', h1, h2, fun l' hl' => sure_superior (fun s b => ?_) (fun s => hl s b₀ hb₀) (fun s => hl'.1 s b₀ hb₀) (key (ty b₀))⟩
  by_cases hb : b ∈ G
  · rw [hl s b hb, hl'.1 s b hb]; exact (key (ty b)).le
  · exact hl'.2 s b hb

end Lex.BareAveraged
