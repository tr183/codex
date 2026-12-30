import Lex.BareExchange
import Lex.LambdaTC
import Lex.TaxGaps
import Lex.TaxBases
import Lex.NydVatCost

namespace Lex.BareTax

open Finset Contract FiniteLots BareExchange Tax

variable {W : World} {C : Contract W} {G : Finset W.Being} {ty : W.Being → Bool} {l l' : C.Law}

def Gives (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (l : C.Law) (uL uH : ℝ) : Prop :=
  ∀ s, ∀ b ∈ G, C.welfare l s b = if ty b then uH else uL

def Offers (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (l l' : C.Law) (uL' uH' : ℝ) : Prop :=
  Gives C G ty l' uL' uH' ∧ ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b

theorem table_gives {uL uH : ℝ} (h : Gives C G ty l uL uH) (φ : ℝ → ℝ) :
    ∑ i ∈ posG C G, wtP C i * φ (lev C l i) = Contract.mass C * (wt C G ty false * φ uL + wt C G ty true * φ uH) := by
  rw [Finset.sum_product]
  unfold Contract.mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := sum_by_type (C := C) G ty fun i => φ (if i then uH else uL)
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => by dsimp only [wtP, lev]; rw [h s b hb]; ring

theorem two_superior [Nonempty C.State] {uL uH uL' uH' : ℝ} (h : Gives C G ty l uL uH) (h' : Offers C G ty l l' uL' uH')
    (hle : ∀ φ, Chooser φ → wt C G ty false * φ uL + wt C G ty true * φ uH ≤ wt C G ty false * φ uL' + wt C G ty true * φ uH')
    (hlt : ∃ φ, Chooser φ ∧
      wt C G ty false * φ uL + wt C G ty true * φ uH < wt C G ty false * φ uL' + wt C G ty true * φ uH') :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  have hS : C.Superior l' l := superior_of_table h'.2 ⟨fun φ hφ => by
    rw [table_gives h φ, table_gives h'.1 φ]; exact mul_le_mul_of_nonneg_left (hle φ hφ) hP.le, by
    obtain ⟨φ, hφ, hlt⟩ := hlt
    exact ⟨φ, hφ, by rw [table_gives h φ, table_gives h'.1 φ]; exact mul_lt_mul_of_pos_left hlt hP⟩⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

variable {vL vH : ℝ → ℝ} {yLs yHs : ℝ}

theorem screening_iff : Screening vL vH yLs yHs ↔
    (∀ y y', 0 ≤ y → y ≤ y' → D vL vH y ≤ D vL vH y') ∧ 0 ≤ D vL vH 0 ∧
      (0 ≤ yHs ∧ ∀ y, 0 ≤ y → y ≠ yHs → y - vH y < yHs - vH yHs) ∧
      (0 ≤ yLs ∧ ∀ y, 0 ≤ y → y ≠ yLs → y - vL y < yLs - vL yLs) := by
  constructor
  · intro h
    exact ⟨h.cross_mono, h.cross_nonneg 0 le_rfl, ⟨h.top_nonneg, h.top_unique⟩, h.low_nonneg, h.low_unique⟩
  · rintro ⟨hm, h0, ⟨hH0, hH⟩, hL0, hL⟩
    refine ⟨hm, fun y hy => h0.trans (hm 0 y le_rfl hy), hH0, hH, hL0, ?_, hL, fun y hy => ?_⟩
    · by_contra hlt
      push Not at hlt
      have h1 := hL yHs hH0 hlt.ne
      have h2 := hH yLs hL0 hlt.ne'
      have h3 := hm yHs yLs hH0 hlt.le
      unfold D at h3
      linarith
    · have h1 : y - vH y ≤ yHs - vH yHs := by
        rcases eq_or_ne y yHs with rfl | hne
        · exact le_rfl
        · exact (hH y (hH0.trans hy) hne).le
      have h3 := hm yHs y hH0 hy
      unfold D at h3
      linarith

section Faults

variable [Nonempty C.State] {E nL nH : ℝ} {A : Alloc}

local notation "wLo" => wt C G ty false
local notation "wHi" => wt C G ty true

omit [Nonempty C.State] in
theorem pareto_beats (hwL : 0 < wLo) (hwH : 0 < wHi) {A' : Alloc} (h1 : UL vL A < UL vL A') (h2 : UH vH A < UH vH A') :
    (∀ φ, Chooser φ → wLo * φ (UL vL A) + wHi * φ (UH vH A) ≤ wLo * φ (UL vL A') + wHi * φ (UH vH A')) ∧
      ∃ φ, Chooser φ ∧ wLo * φ (UL vL A) + wHi * φ (UH vH A) < wLo * φ (UL vL A') + wHi * φ (UH vH A') :=
  have h := vval_pareto (vL := vL) (vH := vH) hwL hwH h1 h2
  ⟨h.1, id, chooser_id, h.2⟩

theorem top_corrected (hS : Screening vL vH yLs yHs) (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL) (hnH : 0 < nH)
    (hρ : wHi * nL ≤ wLo * nH) (hl : Gives C G ty l (UL vL A) (UH vH A)) (hA : Admissible vL vH nL nH E A) (hy : A.yH ≠ yHs) :
    ∃ A', Admissible vL vH nL nH E A' ∧ A'.yH = yHs ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', e, hle, hlt⟩ := TaxGaps.top_undistorted_w hS hwL hwH hnL hnH hρ hA hy
  exact ⟨A', hA', e, fun l' hl' => two_superior hl hl' hle ⟨id, chooser_id, hlt⟩⟩

theorem gap_corrected (hD : ∀ y, 0 ≤ y → vH y ≤ vL y) (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL) (hnH : 0 < nH)
    (hρ : wHi * nL ≤ wLo * nH) (hl : Gives C G ty l (UL vL A) (UH vH A)) (hA : Admissible vL vH nL nH E A)
    (hslack : D vL vH A.yL < UH vH A - UL vL A) :
    ∃ A', Admissible vL vH nL nH E A' ∧ UL vL A < UL vL A' ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', -, hup, hle, hlt⟩ := TaxGaps.ic_binds_w hwL hwH hnL hnH hρ (fun y hy => sub_nonneg.2 (hD y hy)) hA hslack
  exact ⟨A', hA', hup, fun l' hl' => two_superior hl hl' hle hlt⟩

theorem budget_corrected (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL) (hnH : 0 < nH)
    (hl : Gives C G ty l (UL vL A) (UH vH A)) (hA : Admissible vL vH nL nH E A)
    (hslack : nL * (A.cL - A.yL) + nH * (A.cH - A.yH) + E < 0) :
    ∃ A', Admissible vL vH nL nH E A' ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', h1, h2⟩ := budget_binds hnL hnH hA hslack
  exact ⟨A', hA', fun l' hl' => two_superior hl hl' (pareto_beats hwL hwH h1 h2).1 (pareto_beats hwL hwH h1 h2).2⟩

theorem pooled_corrected (hS : Screening vL vH yLs yHs) (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL) (hnH : 0 < nH)
    (hl : Gives C G ty l (UL vL A) (UH vH A)) (hA : Admissible vL vH nL nH E A) (hpool : A.yL = yHs) (hne : yLs ≠ yHs) :
    ∃ A', Admissible vL vH nL nH E A' ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', h1, h2⟩ := pooling_improves hS hnL hnH hA hpool hne
  exact ⟨A', hA', fun l' hl' => two_superior hl hl' (pareto_beats hwL hwH h1 h2).1 (pareto_beats hwL hwH h1 h2).2⟩

theorem overearning_corrected (hS : Screening vL vH yLs yHs) (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL) (hnH : 0 < nH)
    (hl : Gives C G ty l (UL vL A) (UH vH A)) (hA : Admissible vL vH nL nH E A) (hy : yLs < A.yL) :
    ∃ A', Admissible vL vH nL nH E A' ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', h1, h2⟩ := lower_to_first_best hS hnL hnH hA hy
  exact ⟨A', hA', fun l' hl' => two_superior hl hl' (pareto_beats hwL hwH h1 h2).1 (pareto_beats hwL hwH h1 h2).2⟩

theorem raised_corrected (hS : Screening vL vH yLs yHs) (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL) (hnH : 0 < nH)
    (hl : Gives C G ty l (UL vL A) (UH vH A)) (hA : Admissible vL vH nL nH E A) (hic : UH vH A - UL vL A = D vL vH A.yL)
    {y' : ℝ} (hy0 : 0 ≤ y') (hyH : y' ≤ yHs) (hD : D vL vH A.yL ≤ D vL vH y')
    (hf : nL * (A.yL - vL A.yL) - nH * D vL vH A.yL < nL * (y' - vL y') - nH * D vL vH y') :
    ∃ A', Admissible vL vH nL nH E A' ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', h1, h2⟩ := raise_bottom hS hnL hnH hA hic hy0 hyH hD hf
  exact ⟨A', hA', fun l' hl' => two_superior hl hl' (pareto_beats hwL hwH h1 h2).1 (pareto_beats hwL hwH h1 h2).2⟩

theorem laissezFaire_corrected (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) (hwL : 0 < wLo) (hwH : 0 < wHi) (hnL : 0 < nL)
    (hnH : 0 < nH) (hρ : wHi * nL ≤ wLo * nH)
    (hl : Gives C G ty l (UL vL (lf nL nH E yLs yHs)) (UH vH (lf nL nH E yLs yHs))) :
    ∃ A', Admissible vL vH nL nH E A' ∧ ∀ l', Offers C G ty l l' (UL vL A') (UH vH A') →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', hle, hlt⟩ := TaxGaps.costless_redistribution_w hS hne (E := E) hwL hwH hnL hnH hρ
  exact ⟨A', hA', fun l' hl' => two_superior hl hl' hle hlt⟩

end Faults

theorem levels_better [Nonempty C.State] {Θ : Type*} {tyT : W.Being → Θ} {u u' : Θ → ℝ}
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = u (tyT b)) (h' : ∀ s, ∀ b ∈ G, C.welfare l' s b = u' (tyT b))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hle : ∀ b ∈ G, u (tyT b) ≤ u' (tyT b))
    (hlt : ∃ b ∈ G, u (tyT b) < u' (tyT b)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀, h₀⟩ := hlt
  have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by
    by_cases hb : b ∈ G
    · rw [h s b hb, h' s b hb]; exact hle b hb
    · exact hout s b hb, s₀, b₀, by rw [h s₀ b₀ hb₀, h' s₀ b₀ hb₀]; exact h₀⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem gives_better [Nonempty C.State] {uL uH uL' uH' : ℝ} (h : Gives C G ty l uL uH) (h' : Offers C G ty l l' uL' uH')
    (key : ∀ i : Bool, (if i then uH else uL) < if i then uH' else uL') {b₀ : W.Being} (hb₀ : b₀ ∈ G) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  levels_better (tyT := ty) (u := fun i => if i then uH else uL) (u' := fun i => if i then uH' else uL') h h'.1 h'.2
    (fun b _ => (key (ty b)).le) ⟨b₀, hb₀, key (ty b₀)⟩

theorem rule_corrected [Nonempty C.State] {Θ : Type*} [Fintype Θ] {tyT : W.Being → Θ} {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ}
    {R : DoubleDistortion.Regime Θ} {bₑ : ℝ → ℝ} (hw : 0 < ∑ θ, w θ) (hG : G.Nonempty)
    {E : ℝ} (hS : DoubleDistortion.SelfSelects v Y R) (hB : DoubleDistortion.Budget w E R)
    (hΔ : DoubleDistortion.burden w bₑ R.y < DoubleDistortion.burden w R.b R.y)
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = DoubleDistortion.util v R (tyT b) (R.y (tyT b))) :
    ∃ R', R'.b = bₑ ∧ DoubleDistortion.SelfSelects v Y R' ∧ DoubleDistortion.Budget w E R' ∧
      ∀ l', (∀ s, ∀ b ∈ G, C.welfare l' s b = DoubleDistortion.util v R' (tyT b) (R'.y (tyT b))) →
        (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨hS', hB', -, hgain⟩ := DoubleDistortion.kaplow_shavell hw hS hB hΔ
  obtain ⟨b₀, hb₀⟩ := hG
  exact ⟨DoubleDistortion.ksReplace w R bₑ, rfl, hS', hB', fun l' h' hout =>
    levels_better (tyT := tyT) (u := fun θ => DoubleDistortion.util v R θ (R.y θ))
      (u' := fun θ => DoubleDistortion.util v (DoubleDistortion.ksReplace w R bₑ) θ ((DoubleDistortion.ksReplace w R bₑ).y θ))
      h h' hout (fun b _ => (hgain (tyT b)).le)
      ⟨b₀, hb₀, hgain (tyT b₀)⟩⟩

theorem charge_corrected [Nonempty C.State] {h : ℝ → ℝ} {p e E nL nH xo : ℝ} {A : SAlloc} (hnL : 0 < nL) (hnH : 0 < nH)
    (hG : G.Nonempty) (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (nL + nH)) * x < h xo - (p + e * (nL + nH)) * xo)
    (hl : Gives C G ty l (SUL vL h A - TaxBases.harm e nL nH A) (SUH vH h A - TaxBases.harm e nL nH A))
    (hA : SAdmissible vL vH h h nL nH p E A) (hd : A.bL ≠ xo ∨ A.bH ≠ xo) :
    ∃ A', SAdmissible vL vH h h nL nH p E A' ∧ A'.bL = xo ∧ A'.bH = xo ∧
      ∀ l', Offers C G ty l l' (SUL vL h A' - TaxBases.harm e nL nH A') (SUH vH h A' - TaxBases.harm e nL nH A') →
        C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', h1, h2, -, -, hL, hH⟩ := TaxBases.charge_exact_clean hnL hnH hxo0 hxo hA hd
  obtain ⟨b₀, hb₀⟩ := hG
  have key : ∀ i : Bool, (if i then SUH vH h A - TaxBases.harm e nL nH A else SUL vL h A - TaxBases.harm e nL nH A) <
      if i then SUH vH h A' - TaxBases.harm e nL nH A' else SUL vL h A' - TaxBases.harm e nL nH A' := by
    intro i; cases i
    · simpa using hL
    · simpa using hH
  exact ⟨A', hA', h1, h2, fun l' hl' => gives_better hl hl' key hb₀⟩

theorem saving_corrected [Nonempty C.State] {h : ℝ → ℝ} {p E nL nH bs : ℝ} {A : SAlloc} (hnL : 0 < nL) (hnH : 0 < nH)
    (hG : G.Nonempty) (hbs0 : 0 ≤ bs) (hbs : ∀ b, b ≠ bs → h b - p * b < h bs - p * bs)
    (hl : Gives C G ty l (SUL vL h A) (SUH vH h A)) (hA : SAdmissible vL vH h h nL nH p E A) (hd : A.bL ≠ bs ∨ A.bH ≠ bs) :
    ∃ A', SAdmissible vL vH h h nL nH p E A' ∧ A'.bL = bs ∧ A'.bH = bs ∧
      ∀ l', Offers C G ty l l' (SUL vL h A') (SUH vH h A') → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨A', hA', h1, h2, -, -, hL, hH⟩ := atkinson_stiglitz hnL hnH hbs0 hbs hA hd
  obtain ⟨b₀, hb₀⟩ := hG
  have key : ∀ i : Bool, (if i then SUH vH h A else SUL vL h A) < if i then SUH vH h A' else SUL vL h A' := by
    intro i; cases i
    · simpa using hL
    · simpa using hH
  exact ⟨A', hA', h1, h2, fun l' hl' => gives_better hl hl' key hb₀⟩

theorem top_corrected_many [Nonempty C.State] {tyN : W.Being → ℕ} {v : ℕ → ℝ → ℝ} {n : ℕ} {w : ℕ → ℝ} {E : ℝ} {c y : ℕ → ℝ} {ys : ℝ}
    (hG : G.Nonempty) (hty : ∀ b ∈ G, tyN b ≤ n) (hw : ∀ k ≤ n, 0 < w k) (hsc : TaxBases.SingleCrossing v)
    (htop : y n - v n (y n) < ys - v n ys) (h : ∀ s, ∀ b ∈ G, C.welfare l s b = c (tyN b) - v (tyN b) (y (tyN b)))
    (hIC : TaxBases.ICn v n c y) (hB : TaxBases.Budn w n E c y) (hy0 : 0 ≤ y n) (hlow : y n < ys) :
    ∃ c' y' : ℕ → ℝ, TaxBases.ICn v n c' y' ∧ TaxBases.Budn w n E c' y' ∧ y' n = ys ∧
      ∀ l', (∀ s, ∀ b ∈ G, C.welfare l' s b = c' (tyN b) - v (tyN b) (y' (tyN b))) →
        (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨c', y', h1, h2, h3, -, hgain⟩ := TaxBases.top_undistorted_n hsc hw hIC hB hy0 hlow htop
  obtain ⟨b₀, hb₀⟩ := hG
  exact ⟨c', y', h1, h2, h3, fun l' h' hout => levels_better (u := fun k => c k - v k (y k)) (u' := fun k => c' k - v k (y' k)) h h' hout
    (fun b hb => (hgain _ (hty b hb)).le) ⟨b₀, hb₀, hgain _ (hty b₀ hb₀)⟩⟩

theorem inheritance_corrected [Nonempty C.State] {xL xH AL AH t τ : ℝ} (hwL : 0 < wt C G ty false) (hwH : 0 < wt C G ty true)
    (hx : xL ≤ xH) (hA : AL < AH) (hτ : τ < 1)
    (hl : Gives C G ty l (heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xL AL t τ)
      (heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xH AH t τ))
    (hl' : Offers C G ty l l'
      (heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xL AL t 1)
      (heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xH AH t 1)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨hc, hord, hstrict⟩ := inheritance_contraction (t := t) hwL hwH hx hA.le hτ.le le_rfl
  have hs := hstrict hA hτ
  revert hl hl' hc hord hs
  generalize heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xL AL t τ = a
  generalize heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xH AH t τ = b
  generalize heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xL AL t 1 = a'
  generalize heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH) xH AH t 1 = b'
  intro hl hl' hc hord hs
  refine two_superior hl hl' hc ⟨fun z => min z a', chooser_min _, ?_⟩
  simp only [min_self, min_eq_right hord, min_eq_left hs.le]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_right b a') hwH.le, mul_lt_mul_of_pos_left hs hwL]

theorem earnings_corrected [Nonempty C.State] {X Ab xL xH AL AH t τ : ℝ} (hG : G.Nonempty) (hxL : 0 ≤ xL) (hxH : 0 ≤ xH) (hX : 0 < X)
    (ht : 1 / 2 < t) (ht1 : t ≤ 1) (hl : Gives C G ty l (heir X Ab xL AL t τ) (heir X Ab xH AH t τ))
    (hl' : Offers C G ty l l' (heir X Ab xL AL (1 / 2) τ) (heir X Ab xH AH (1 / 2) τ)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨b₀, hb₀⟩ := hG
  have key : ∀ i : Bool, (if i then heir X Ab xH AH t τ else heir X Ab xL AL t τ) <
      if i then heir X Ab xH AH (1 / 2) τ else heir X Ab xL AL (1 / 2) τ := by
    intro i; cases i
    · simpa using earned_laffer hxL hX ht ht1
    · simpa using earned_laffer hxH hX ht ht1
  exact gives_better hl hl' key hb₀

theorem wage_schedule_iff (g lam ω : ℝ) (V E : NydVatCost.Instr) (hd : E.d = V.d) :
    NydVatCost.unitCost g lam ω E < NydVatCost.unitCost g lam ω V ↔
      E.θ * g + E.c + lam * E.a + ω * E.f < V.θ * g + V.c + lam * V.a + ω * V.f := by
  unfold NydVatCost.unitCost; rw [hd]; constructor <;> intro h <;> linarith

theorem numbers_screening : Screening (fun y => y ^ 2 / 2) (fun y => y ^ 2 / 4) 1 2 :=
  screening_iff.2 ⟨fun y y' h0 h => by unfold D; nlinarith [mul_self_le_mul_self h0 h], by unfold D; norm_num,
    ⟨by norm_num, fun y _ hy => by nlinarith [sq_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hy)), sq_abs (y - 2)]⟩,
    by norm_num, fun y _ hy => by nlinarith [sq_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hy)), sq_abs (y - 1)]⟩

section CostOfMoney

variable {A Q : Type} [Fintype A] [Fintype Q]

omit [Fintype Q] in

theorem received_le_paid_add_unused (E : Markets.Economy A Q) {x x' : A → Q → ℝ} (hx' : E.Feasible x') (g : Q) :
    LambdaTC.recvG x x' g ≤ LambdaTC.paidG x x' g + (∑ i, E.endow i g - ∑ i, x i g) := by
  have h1 := LambdaTC.recv_sub_paid x x' g
  linarith [hx'.2 g]

omit [Fintype Q] in

theorem cost_at_least_one_iff [Nonempty A] (E : Markets.Economy A Q) {x : A → Q → ℝ} (hx : E.Feasible x) (g : Q) :
    (∀ x', E.Feasible x' → LambdaTC.recvG x x' g ≤ LambdaTC.paidG x x' g) ↔ ∑ i, x i g = ∑ i, E.endow i g := by
  classical
  constructor
  · intro h
    refine le_antisymm (hx.2 g) ?_
    obtain ⟨i₀⟩ := ‹Nonempty A›
    set d := ∑ i, E.endow i g - ∑ i, x i g with hd
    have hd0 : 0 ≤ d := sub_nonneg.2 (hx.2 g)
    have hsum : ∀ q, ∑ i, (x i q + if i = i₀ ∧ q = g then d else 0) = ∑ i, x i q + if q = g then d else 0 := fun q => by
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases hq : q = g <;> simp [hq]
    have hf : E.Feasible fun i q => x i q + if i = i₀ ∧ q = g then d else 0 := by
      refine ⟨fun i q => ?_, fun q => ?_⟩
      · have := hx.1 i q
        show (0 : ℝ) ≤ x i q + _
        split_ifs
        · exact add_nonneg this hd0
        · simpa using this
      · rw [hsum q]
        by_cases hq : q = g
        · subst hq; simp [hd]
        · simpa [hq] using hx.2 q
    have h1 := LambdaTC.recv_sub_paid x (fun i q => x i q + if i = i₀ ∧ q = g then d else 0) g
    rw [hsum g] at h1
    simp only [ite_true] at h1
    linarith [h _ hf]
  · intro h x' hx'
    linarith [received_le_paid_add_unused E (x := x) hx' g]

end CostOfMoney

end Lex.BareTax
