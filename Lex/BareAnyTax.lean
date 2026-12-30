import Lex.BareAnySchedule

namespace Lex.BareAnyTax

open Finset Contract FiniteLots BareExchange BareAnySchedule
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

def GivesGood (C : Contract W) (G : Finset W.Being) (ν : W.Being → ℝ) (base : C.State → W.Being → ℝ) (v : C.State → W.Being → ℝ → ℝ) (h : C.State → ℝ → ℝ) (e : C.State → ℝ)
    (m : C.Law) (c y g : C.State → W.Being → ℝ) : Prop :=
  ∀ s, ∀ b ∈ G, C.welfare m s b = base s b + (c s b + h s (g s b) - v s b (y s b)) - e s * ∑ a ∈ G, ν a * g s a

theorem goods_any {ν : W.Being → ℝ} {base : C.State → W.Being → ℝ} {v : C.State → W.Being → ℝ → ℝ} {h : C.State → ℝ → ℝ} {e p E xo : C.State → ℝ}
    {c y g : C.State → W.Being → ℝ} (hν : ∀ b ∈ G, 0 < ν b) (hl : GivesGood C G ν base v h e l c y g)
    (hS : ∀ s, Selects G (fun a (q : ℝ × ℝ) => h s q.2 - v s a q.1) (c s) (fun b => (y s b, g s b)))
    (hB : ∀ s, Within G ν (fun q : ℝ × ℝ => p s * q.2 - q.1) (E s) (c s) (fun b => (y s b, g s b)))
    (hxo : ∀ s, ∀ b ∈ G, h s (g s b) - (p s + e s * ∑ a ∈ G, ν a) * g s b ≤ h s (xo s) - (p s + e s * ∑ a ∈ G, ν a) * xo s)
    (hs : ∃ s, ∃ b ∈ G, h s (g s b) - (p s + e s * ∑ a ∈ G, ν a) * g s b < h s (xo s) - (p s + e s * ∑ a ∈ G, ν a) * xo s) :
    ∃ c' : C.State → W.Being → ℝ, (∀ s, Selects G (fun a (q : ℝ × ℝ) => h s q.2 - v s a q.1) (c' s) (fun b => (y s b, xo s))) ∧
      (∀ s, Within G ν (fun q : ℝ × ℝ => p s * q.2 - q.1) (E s) (c' s) (fun b => (y s b, xo s))) ∧
      ∀ l', GivesGood C G ν base v h e l' c' y (fun s _ => xo s) → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) →
        C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₁, b₁, hb₁, h₁⟩ := hs
  have hN : 0 < ∑ a ∈ G, ν a := Finset.sum_pos hν ⟨b₁, hb₁⟩

  let ε : C.State → ℝ := fun s => (∑ b ∈ G, ν b * ((h s (xo s) - p s * xo s) - (h s (g s b) - p s * g s b))) / ∑ a ∈ G, ν a
  have hε : ∀ s, (∑ a ∈ G, ν a) * ε s = ∑ b ∈ G, ν b * ((h s (xo s) - p s * xo s) - (h s (g s b) - p s * g s b)) := fun s => by
    show (∑ a ∈ G, ν a) * (_ / _) = _; field_simp
  refine ⟨fun s b => c s b + h s (g s b) - h s (xo s) + ε s, fun s a ha b hb => ?_, fun s => ?_, fun l' h' hout => ?_⟩
  · have := hS s a ha b hb; dsimp only at this ⊢; linarith
  · have hb := hB s
    unfold Within at hb ⊢
    dsimp only at hb ⊢
    have : ∑ b ∈ G, ν b * (c s b + h s (g s b) - h s (xo s) + ε s + (p s * xo s - y s b)) =
        ∑ b ∈ G, ν b * (c s b + (p s * g s b - y s b)) - ∑ b ∈ G, ν b * ((h s (xo s) - p s * xo s) - (h s (g s b) - p s * g s b)) + (∑ a ∈ G, ν a) * ε s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hε]; linarith
  ·
    have gain : ∀ s, ∀ b ∈ G, (∑ a ∈ G, ν a) * (C.welfare l' s b - C.welfare l s b) =
        ∑ a ∈ G, ν a * ((h s (xo s) - (p s + e s * ∑ a ∈ G, ν a) * xo s) - (h s (g s a) - (p s + e s * ∑ a ∈ G, ν a) * g s a)) := fun s b hb => by
      rw [hl s b hb, h' s b hb, ← Finset.sum_mul]
      have hN' : ∑ a ∈ G, ν a * (e s * ((∑ a ∈ G, ν a) * (xo s - g s a))) = (e s * ∑ a ∈ G, ν a) * ((∑ a ∈ G, ν a) * xo s - ∑ a ∈ G, ν a * g s a) := by
        generalize hNN : ∑ a ∈ G, ν a = N
        have e2 : N * xo s = ∑ a ∈ G, ν a * xo s := by rw [← Finset.sum_mul, hNN]
        rw [e2, ← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have e1 : ∑ a ∈ G, ν a * ((h s (xo s) - (p s + e s * ∑ a ∈ G, ν a) * xo s) - (h s (g s a) - (p s + e s * ∑ a ∈ G, ν a) * g s a)) =
          ∑ a ∈ G, ν a * ((h s (xo s) - p s * xo s) - (h s (g s a) - p s * g s a)) - (e s * ∑ a ∈ G, ν a) * ((∑ a ∈ G, ν a) * xo s - ∑ a ∈ G, ν a * g s a) := by
        rw [← hN', ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [e1, ← hε s]; ring
    have hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b := fun s b hb => by
      have h0 : 0 ≤ (∑ a ∈ G, ν a) * (C.welfare l' s b - C.welfare l s b) := by
        rw [gain s b hb]; exact Finset.sum_nonneg fun a ha => mul_nonneg (hν a ha).le (by linarith [hxo s a ha])
      linarith [nonneg_of_mul_nonneg_right h0 hN]
    refine nobody_loses hout hle ⟨s₁, b₁, hb₁, ?_⟩
    have h0 : 0 < (∑ a ∈ G, ν a) * (C.welfare l' s₁ b₁ - C.welfare l s₁ b₁) := by
      rw [gain s₁ b₁ hb₁]
      exact Finset.sum_pos' (fun a ha => mul_nonneg (hν a ha).le (by linarith [hxo s₁ a ha])) ⟨b₁, hb₁, mul_pos (hν b₁ hb₁) (by linarith)⟩
    linarith [(pos_iff_pos_of_mul_pos h0).1 hN]

theorem refund_any {base kept kept' : C.State → W.Being → ℝ} {R R' : C.State → ℝ} (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + kept s b + R s)
    (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = base s b + kept' s b + R' s) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hR : ∀ s, ∑ b ∈ G, C.chance b * (kept s b - kept' s b) ≤ ∑ b ∈ G, C.chance b * (R' s - R s))
    (hord : ∀ s, ∀ a ∈ G, ∀ b ∈ G, kept s a - kept' s a < R' s - R s → R' s - R s < kept s b - kept' s b → base s a + kept' s a ≤ base s b + kept' s b)
    (hs : ∃ s, ∃ a ∈ G, kept s a - kept' s a < R' s - R s) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  refine BareAnyStart.division_any_start (G := G) hout (fun s a ha b hb h1 h2 => ?_) (fun s => ?_) (Or.inr ?_)
  · rw [hl s a ha, hl' s a ha] at h1 ⊢
    rw [hl s b hb, hl' s b hb] at h2 ⊢
    have := hord s a ha b hb (by linarith) (by linarith)
    constructor <;> linarith
  · have e : ∑ b ∈ G, C.chance b * C.welfare l' s b = ∑ b ∈ G, C.chance b * C.welfare l s b +
        (∑ b ∈ G, C.chance b * (R' s - R s) - ∑ b ∈ G, C.chance b * (kept s b - kept' s b)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [hl s b hb, hl' s b hb]; ring
    rw [e]; linarith [hR s]
  · obtain ⟨s, a, ha, h⟩ := hs
    refine ⟨s, a, ha, by rw [hl s a ha, hl' s a ha]; linarith, fun b hb h2 => ?_⟩
    rw [hl s b hb, hl' s b hb] at h2
    have := hord s a ha b hb h (by linarith)
    rw [hl s a ha, hl' s b hb]; linarith

theorem inheritance_case {base A : C.State → W.Being → ℝ} {τ τ' : ℝ} {R R' : C.State → ℝ} (hτ : τ < τ') (hτ' : τ' ≤ 1)
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + (1 - τ) * A s b + R s) (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = base s b + (1 - τ') * A s b + R' s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hR : ∀ s, (τ' - τ) * ∑ b ∈ G, C.chance b * A s b ≤ (R' s - R s) * ∑ b ∈ G, C.chance b)
    (hord : ∀ s, ∀ a ∈ G, ∀ b ∈ G, A s a < A s b → base s a ≤ base s b)
    (hs : ∃ s, ∃ a ∈ G, (τ' - τ) * A s a < R' s - R s) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine refund_any (kept := fun s b => (1 - τ) * A s b) (kept' := fun s b => (1 - τ') * A s b) hl hl' hout (fun s => ?_) (fun s a ha b hb h1 h2 => ?_)
    (hs.imp fun s => Exists.imp fun a ⟨ha, h⟩ => ⟨ha, by linarith⟩)
  · calc _ = (τ' - τ) * ∑ b ∈ G, C.chance b * A s b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ _ := hR s
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  · have hab : A s a < A s b := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (not_lt.1 hn) (sub_pos.2 hτ).le
      linarith
    linarith [hord s a ha b hb hab, mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hτ')]

theorem rate_cut_any {base e e' : C.State → W.Being → ℝ} {κ : C.State → W.Being → ℝ → ℝ} {t t' : ℝ} {R R' : C.State → ℝ} (ht : t' < t)
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + ((1 - t) * e s b - κ s b (e s b)) + R s)
    (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = base s b + ((1 - t') * e' s b - κ s b (e' s b)) + R' s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (h0 : ∀ s, ∀ b ∈ G, 0 ≤ e s b)
    (hbest : ∀ s, ∀ b ∈ G, (1 - t') * e s b - κ s b (e s b) ≤ (1 - t') * e' s b - κ s b (e' s b)) (hR : ∀ s, R s ≤ R' s)
    (hs : ∃ s, ∃ b ∈ G, 0 < e s b ∨ R s < R' s) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine nobody_loses hout (fun s b hb => ?_) ?_
  · rw [hl s b hb, hl' s b hb]
    linarith [hbest s b hb, hR s, mul_nonneg (sub_pos.2 ht).le (h0 s b hb)]
  · obtain ⟨s, b, hb, h⟩ := hs
    refine ⟨s, b, hb, ?_⟩
    rw [hl s b hb, hl' s b hb]
    rcases h with h | h
    · linarith [hbest s b hb, hR s, mul_pos (sub_pos.2 ht) h]
    · linarith [hbest s b hb, mul_nonneg (sub_pos.2 ht).le (h0 s b hb)]

section Old

variable {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {yLs yHs E nL nH : ℝ} {A : Tax.Alloc}

def Corrected (C : Contract W) (G : Finset W.Being) {B : Type*} (val : C.State → W.Being → B → ℝ) (cost : B → ℝ) (ν : W.Being → ℝ) (E : ℝ) (l : C.Law) : Prop :=
  ∃ (c' : C.State → W.Being → ℝ) (x' : C.State → W.Being → B), (∀ s, Selects G (val s) (c' s) (x' s)) ∧ (∀ s, Within G ν cost E (c' s) (x' s)) ∧
    ∀ l', BareAnySchedule.Gives C G (fun _ _ => 0) val l' c' x' → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)

def two (ty : W.Being → Bool) (vL vH : ℝ → ℝ) : C.State → W.Being → ℝ → ℝ := fun _ b z => -(if ty b then vH z else vL z)

noncomputable def heads (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (nL nH : ℝ) : W.Being → ℝ := fun b =>
  C.chance b * if ty b then nH / Contract.wt C G ty true else nL / Contract.wt C G ty false

theorem sum_heads (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) (f : Bool → ℝ) :
    ∑ b ∈ G, heads C G ty nL nH b * f (ty b) = nL * f false + nH * f true := by
  have h := Contract.sum_by_type (C := C) G ty fun i => (if i then nH / Contract.wt C G ty true else nL / Contract.wt C G ty false) * f i
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [show ∑ b ∈ G, heads C G ty nL nH b * f (ty b) = ∑ b ∈ G, C.chance b * ((if ty b then nH / Contract.wt C G ty true else nL / Contract.wt C G ty false) * f (ty b)) from
    Finset.sum_congr rfl fun b _ => by unfold heads; ring, h]
  field_simp

theorem old_schedule (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) (hnL : 0 < nL) (hnH : 0 < nH)
    (hl : BareTax.Gives C G ty l (Tax.UL vL A) (Tax.UH vH A)) (hA : Tax.Admissible vL vH nL nH E A) :
    (∀ b ∈ G, 0 < heads C G ty nL nH b) ∧
      BareAnySchedule.Gives C G (fun _ _ => 0) (two ty vL vH) l (fun _ b => if ty b then A.cH else A.cL) (fun _ b => if ty b then A.yH else A.yL) ∧
      (∀ s, Selects G (two (C := C) ty vL vH s) (fun b => if ty b then A.cH else A.cL) (fun b => if ty b then A.yH else A.yL)) ∧
      Within G (heads C G ty nL nH) (fun z : ℝ => -z) E (fun b => if ty b then A.cH else A.cL) (fun b => if ty b then A.yH else A.yL) := by
  refine ⟨fun b _ => mul_pos (C.chance_pos b) (by split_ifs <;> positivity), fun s b hb => ?_, fun s a _ b _ => ?_, ?_⟩
  · rw [hl s b hb]; unfold two Tax.UL Tax.UH; rcases hb' : ty b with _ | _ <;> simp [hb', sub_eq_add_neg]
  · have h1 := hA.1.1
    have h2 := hA.1.2
    unfold Tax.UH at h1
    unfold Tax.UL at h2
    unfold two
    rcases ha' : ty a with _ | _ <;> rcases hb' : ty b with _ | _ <;> simp only [ha', hb', Bool.false_eq_true, ↓reduceIte] <;> linarith
  · unfold Within
    have h := sum_heads (nL := nL) (nH := nH) hwL hwH fun i => (if i then A.cH else A.cL) + -(if i then A.yH else A.yL)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    have := hA.2.1
    unfold Tax.Budget at this
    linarith

theorem wt_pick (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) : (∃ u ∈ G, ty u = true) ∧ ∃ a ∈ G, ty a = false := by
  constructor <;> by_contra hn <;> push Not at hn
  · exact absurd hwH (by rw [show Contract.wt C G ty true = 0 from Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.1 hb).2 (by simpa using hn b (Finset.mem_filter.1 hb).1)]; exact lt_irrefl 0)
  · exact absurd hwL (by rw [show Contract.wt C G ty false = 0 from Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.1 hb).2 (by simpa using hn b (Finset.mem_filter.1 hb).1)]; exact lt_irrefl 0)

theorem not_true_eq (hty : W.Being → Bool) : (G.filter fun b => ¬ hty b = true) = G.filter fun b => hty b = false := by ext b; simp

theorem sum_low (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) (K : ℝ) :
    ∑ b ∈ G with ty b = false, heads C G ty nL nH b * K = nL * K := by
  have h := sum_heads (nL := nL) (nH := nH) hwL hwH fun i => if i then 0 else K
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h
  rw [← h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => by cases ty b <;> simp

theorem sum_high (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) (K : ℝ) :
    ∑ b ∈ G with ty b = true, heads C G ty nL nH b * K = nH * K := by
  have h := sum_heads (nL := nL) (nH := nH) hwL hwH fun i => if i then K else 0
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add] at h
  rw [← h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => by cases ty b <;> simp

theorem old_faults [Nonempty C.State] (hS : Tax.Screening vL vH yLs yHs) (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) (hnL : 0 < nL)
    (hnH : 0 < nH) (hρ : Contract.wt C G ty true * nL ≤ Contract.wt C G ty false * nH) (hl : BareTax.Gives C G ty l (Tax.UL vL A) (Tax.UH vH A))
    (hA : Tax.Admissible vL vH nL nH E A)
    (hf : A.yH ≠ yHs ∨ yLs < A.yL ∨ Tax.D vL vH A.yL < Tax.UH vH A - Tax.UL vL A ∨ nL * (A.cL - A.yL) + nH * (A.cH - A.yH) + E < 0) :
    Corrected C G (two ty vL vH) (fun z => -z) (heads C G ty nL nH) E l := by
  obtain ⟨hν, hg, hsel, hB⟩ := old_schedule hwL hwH hnL hnH hl hA
  obtain ⟨⟨u₀, hu₀, hu₁⟩, ⟨a₀, ha₀, ha₁⟩⟩ := wt_pick hwL hwH
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hic1 := hA.1.1
  have hic2 := hA.1.2
  have hyL := hA.2.2.1
  have hyH := hA.2.2.2
  have hD0 := hS.cross_nonneg A.yL hyL

  have gap : Tax.D vL vH A.yL < Tax.UH vH A - Tax.UL vL A → Corrected C G (two ty vL vH) (fun z => -z) (heads C G ty nL nH) E l := fun h => by
    obtain ⟨c', h1, h2, -, h3⟩ := gap_any (cost := fun z : ℝ => -z) hν hg hsel (fun _ => hB) (fun _ b => ty b = true) (σ := fun _ => Tax.UH vH A - Tax.UL vL A - Tax.D vL vH A.yL)
      (fun _ => by linarith) (fun s u _ hu' a _ ha' => by
        have ha'' : ty a = false := by simpa using ha'
        unfold two; simp only [hu', ha'', Bool.false_eq_true, ↓reduceIte]
        unfold Tax.UH Tax.UL Tax.D; linarith)
      (fun s a ha ha' u hu hu' => by
        have ha'' : ty a = false := by simpa using ha'
        rw [hl s a ha, hl s u hu]; simp only [hu', ha'', Bool.false_eq_true, ↓reduceIte]; linarith)
      (fun s => by
        have e1 := sum_low (nL := nL) (nH := nH) hwL hwH 1
        have e2 := sum_high (nL := nL) (nH := nH) hwL hwH 1
        simp only [mul_one] at e1 e2
        rw [not_true_eq, e1, e2]; exact hρ)
      ⟨s₀, by linarith, ⟨u₀, hu₀, hu₁⟩, a₀, ha₀, by simp [ha₁]⟩
    exact ⟨c', _, h1, h2, h3⟩

  have low : Tax.D vL vH yLs ≤ Tax.UH vH A - Tax.UL vL A → A.yL ≠ yLs → Corrected C G (two ty vL vH) (fun z => -z) (heads C G ty nL nH) E l := fun h hne =>
    moved_any (cost := fun z : ℝ => -z) hν ⟨a₀, ha₀⟩ hg hsel (fun _ => hB) (fun _ b => ty b = false) (z := fun _ => yLs) (k := fun _ => Tax.UL vL A + vL yLs) (r := fun _ => 0) (fun _ => le_rfl)
      (fun s m _ hm => by unfold two; simp only [hm, Bool.false_eq_true, ↓reduceIte]; unfold Tax.UL; linarith)
      (fun s b _ hb => by
        have hb' : ty b = true := by simpa using hb
        unfold two; simp only [hb', ↓reduceIte]; unfold Tax.UL Tax.UH Tax.D at *; linarith)
      (fun s m _ hm b _ hb => by
        have hb' : ty b = true := by simpa using hb
        unfold two; simp only [hm, hb', Bool.false_eq_true, ↓reduceIte]; unfold Tax.UL at *; linarith)
      (fun s => by
        have e : ∑ b ∈ G with ty b = false, heads C G ty nL nH b * ((if ty b then A.cH else A.cL) + -(if ty b then A.yH else A.yL)) = nL * (A.cL + -A.yL) := by
          rw [← sum_low (nL := nL) (nH := nH) hwL hwH]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]; simp
        rw [e, sum_low hwL hwH, zero_mul, add_zero]
        refine mul_lt_mul_of_pos_left ?_ hnL
        have := hS.low_unique A.yL hyL hne
        unfold Tax.UL; linarith) ⟨s₀⟩
  rcases hf with h | h | h | h
  ·
    by_cases h1 : Tax.UH vH A - Tax.UL vL A ≤ Tax.D vL vH yHs
    · exact moved_any (cost := fun z : ℝ => -z) hν ⟨a₀, ha₀⟩ hg hsel (fun _ => hB) (fun _ b => ty b = true) (z := fun _ => yHs) (k := fun _ => Tax.UH vH A + vH yHs) (r := fun _ => 0)
        (fun _ => le_rfl)
        (fun s m _ hm => by unfold two; simp only [hm, ↓reduceIte]; unfold Tax.UH; linarith)
        (fun s b _ hb => by
          have hb' : ty b = false := by simpa using hb
          unfold two; simp only [hb', Bool.false_eq_true, ↓reduceIte]; unfold Tax.UL Tax.UH Tax.D at *; linarith)
        (fun s m _ hm b _ hb => by
          have hb' : ty b = false := by simpa using hb
          unfold two; simp only [hm, hb', Bool.false_eq_true, ↓reduceIte]; unfold Tax.UH at *; linarith)
        (fun s => by
          have e : ∑ b ∈ G with ty b = true, heads C G ty nL nH b * ((if ty b then A.cH else A.cL) + -(if ty b then A.yH else A.yL)) = nH * (A.cH + -A.yH) := by
            rw [← sum_high (nL := nL) (nH := nH) hwL hwH]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]; simp
          rw [e, sum_high hwL hwH, zero_mul, add_zero]
          refine mul_lt_mul_of_pos_left ?_ hnH
          have := hS.top_unique A.yH hyH h
          unfold Tax.UH; linarith) ⟨s₀⟩
    · rcases le_or_gt A.yL yHs with h2 | h2
      · exact gap ((hS.cross_mono _ _ hyL h2).trans_lt (not_le.1 h1))
      · exact low ((hS.cross_mono _ _ hS.low_nonneg hS.low_le).trans (not_le.1 h1).le) (hS.low_le.trans_lt h2).ne'
  · refine low ((hS.cross_mono _ _ hS.low_nonneg h.le).trans ?_) h.ne'
    unfold Tax.UH Tax.UL Tax.D at *; linarith
  · exact gap h
  · obtain ⟨c', h1, h2, h3⟩ := budget_any (cost := fun z : ℝ => -z) hν ⟨a₀, ha₀⟩ hg hsel (fun _ => hB) ⟨s₀, by
      have e := sum_heads (nL := nL) (nH := nH) hwL hwH fun i => (if i then A.cH else A.cL) + -(if i then A.yH else A.yL)
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      rw [e]; linarith⟩
    exact ⟨c', _, h1, h2, h3⟩

theorem old_raise [Nonempty C.State] (hS : Tax.Screening vL vH yLs yHs) (hwL : 0 < Contract.wt C G ty false) (hwH : 0 < Contract.wt C G ty true) (hnL : 0 < nL)
    (hnH : 0 < nH) (hl : BareTax.Gives C G ty l (Tax.UL vL A) (Tax.UH vH A)) (hA : Tax.Admissible vL vH nL nH E A) (htop : A.yH = yHs)
    (hic : Tax.UH vH A - Tax.UL vL A = Tax.D vL vH A.yL) {y' : ℝ} (hy0 : 0 ≤ y') (hyH : y' ≤ yHs) (hD : Tax.D vL vH A.yL ≤ Tax.D vL vH y')
    (hf : nL * (A.yL - vL A.yL) - nH * Tax.D vL vH A.yL < nL * (y' - vL y') - nH * Tax.D vL vH y') :
    Corrected C G (two ty vL vH) (fun z => -z) (heads C G ty nL nH) E l := by
  obtain ⟨hν, hg, hsel, hB⟩ := old_schedule hwL hwH hnL hnH hl hA
  obtain ⟨-, ⟨a₀, ha₀, -⟩⟩ := wt_pick hwL hwH
  have hm := hS.cross_mono y' A.yH hy0 (hyH.trans htop.ge)
  exact moved_any (cost := fun z : ℝ => -z) hν ⟨a₀, ha₀⟩ hg hsel (fun _ => hB) (fun _ b => ty b = false) (z := fun _ => y') (k := fun _ => Tax.UL vL A + vL y')
    (r := fun _ => Tax.D vL vH y' - Tax.D vL vH A.yL) (fun _ => by linarith)
    (fun s m _ hm => by unfold two; simp only [hm, Bool.false_eq_true, ↓reduceIte]; unfold Tax.UL; linarith)
    (fun s b _ hb => by
      have hb' : ty b = true := by simpa using hb
      unfold two; simp only [hb', ↓reduceIte]; unfold Tax.UL Tax.UH Tax.D at *; linarith)
    (fun s m _ hm' b _ hb => by
      have hb' : ty b = true := by simpa using hb
      unfold two; simp only [hm', hb', Bool.false_eq_true, ↓reduceIte]; unfold Tax.UL Tax.UH Tax.D at *; linarith)
    (fun s => by
      have e : ∑ b ∈ G with ty b = false, heads C G ty nL nH b * ((if ty b then A.cH else A.cL) + -(if ty b then A.yH else A.yL)) = nL * (A.cL + -A.yL) := by
        rw [← sum_low (nL := nL) (nH := nH) hwL hwH]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]; simp
      have e1 := sum_high (nL := nL) (nH := nH) hwL hwH 1
      have e2 : (G.filter fun b => ¬ ty b = false) = G.filter fun b => ty b = true := by ext b; simp
      simp only [mul_one] at e1
      rw [e, sum_low hwL hwH, e2, e1]
      unfold Tax.UL; nlinarith) ‹_›

end Old

noncomputable def inc : Fin 3 → ℝ := ![1, 2, 4]

noncomputable def eff : Fin 5 → Fin 3 → ℝ := ![![1 / 2, 3, 9], ![2 / 5, 1, 5], ![3 / 10, 9 / 5, 2], ![0, 0, 0], ![0, 0, 0]]

noncomputable def baseN : Fin 3 → Fin 5 → ℝ := ![![0, 0, 0, 0, 0], ![0, 0, 5, 0, 0], ![0, 1, 0, 0, 0]]

noncomputable def wN : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  baseN s b + if l then (![7 / 10, 9 / 10, 19 / 10, 0, 0] : Fin 5 → ℝ) b else (![1 / 2, 1, 2, 0, 0] : Fin 5 → ℝ) b

def own : Fin 5 → Fin 3 := ![0, 1, 2, 0, 0]

theorem numbers_three :
    (Selects ({0, 1, 2} : Finset (Fin 5)) (fun b i => -eff b i) (fun b => inc (own b)) own ∧
      Within ({0, 1, 2} : Finset (Fin 5)) (fun _ => 1) (fun i => -inc i) 0 (fun b => inc (own b)) own) ∧
    (Selects ({0, 1, 2} : Finset (Fin 5)) (fun b i => -eff b i) (fun b => inc (own b) + (![1 / 5, -1 / 10, -1 / 10, 0, 0] : Fin 5 → ℝ) b) own ∧
      Within ({0, 1, 2} : Finset (Fin 5)) (fun _ => 1) (fun i => -inc i) 0 (fun b => inc (own b) + (![1 / 5, -1 / 10, -1 / 10, 0, 0] : Fin 5 → ℝ) b) own) ∧
    (eff 1 1 - eff 1 0 < eff 2 1 - eff 2 0 ∧ eff 2 2 - eff 2 1 < eff 1 2 - eff 1 1) ∧
    (mk wN).Superior true false ∧ ¬ (mk wN).Justified false := by
  have hsum : ∀ f : Fin 5 → ℝ, ∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), f b = f 0 + f 1 + f 2 := fun f => by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, ⟨fun a ha b hb => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases ha <;> fin_cases hb <;> norm_num [eff, inc, own, Matrix.cons_val_two]
  · unfold Within; rw [hsum]; norm_num [inc, own]
  · fin_cases ha <;> fin_cases hb <;> norm_num [eff, inc, own, Matrix.cons_val_two]
  · unfold Within; rw [hsum]; norm_num [inc, own, Matrix.cons_val_two]
  · norm_num [eff, Matrix.cons_val_two]
  · have r := moved_down (C := mk wN) (G := ({0, 1, 2} : Finset (Fin 5))) (l := false) (l' := true) (fun _ b => b ≠ (0 : Fin 5)) (dL := fun _ => 1 / 5) (dU := fun _ => 1 / 10)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun s b hb => by
        show wN false s b ≤ wN true s b
        fin_cases b <;> first | exact absurd (by decide) hb | norm_num [wN, Matrix.cons_val_two])
      (fun s b hb => by
        show wN true s b = wN false s b + _
        have h2 : ¬ (2 : Fin 5) = 0 := by decide
        have h1 : ¬ (1 : Fin 5) = 0 := by decide
        fin_cases hb <;> norm_num [wN, h1, h2, Matrix.cons_val_two] <;> ring)
      (fun s a ha ha' u hu hu' => by
        show wN false s a + _ ≤ wN false s u
        obtain rfl : a = 0 := by simpa using ha'
        fin_cases s <;> fin_cases hu <;> first | exact absurd rfl hu' | norm_num [wN, baseN, Matrix.cons_val_two])
      (fun s => by
        have e1 : ({b ∈ ({0, 1, 2} : Finset (Fin 5)) | b ≠ (0 : Fin 5)}) = {1, 2} := by decide
        have e2 : ({b ∈ ({0, 1, 2} : Finset (Fin 5)) | ¬ b ≠ (0 : Fin 5)}) = {0} := by decide
        show (1 / 10 : ℝ) * ∑ b ∈ ({b ∈ ({0, 1, 2} : Finset (Fin 5)) | b ≠ (0 : Fin 5)}), (1 : ℝ) ≤ 1 / 5 * ∑ b ∈ ({b ∈ ({0, 1, 2} : Finset (Fin 5)) | ¬ b ≠ (0 : Fin 5)}), (1 : ℝ)
        rw [e1, e2]; norm_num)
      ⟨(0 : Fin 3), by norm_num, (0 : Fin 5), by decide, by simp⟩
    exact ⟨r.1, r.2 (Set.mem_univ _)⟩

end Lex.BareAnyTax

#print axioms Lex.BareAnyTax.goods_any
#print axioms Lex.BareAnyTax.refund_any
#print axioms Lex.BareAnyTax.inheritance_case
#print axioms Lex.BareAnyTax.rate_cut_any
#print axioms Lex.BareAnyTax.old_schedule
#print axioms Lex.BareAnyTax.old_faults
#print axioms Lex.BareAnyTax.old_raise
#print axioms Lex.BareAnyTax.numbers_three
