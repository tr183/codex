import Lex.BareAnyStart
import Lex.BareTax

namespace Lex.BareAnySchedule

open Finset Contract FiniteLots BareExchange
open Lex.SmallTable (mk)

section Finite

variable {ι A : Type*} {G : Finset ι} {val : ι → A → ℝ} {cost : A → ℝ} {ν : ι → ℝ} {E : ℝ} {c : ι → ℝ} {x : ι → A}

def Selects (G : Finset ι) (val : ι → A → ℝ) (c : ι → ℝ) (x : ι → A) : Prop := ∀ a ∈ G, ∀ b ∈ G, c b + val a (x b) ≤ c a + val a (x a)

def Within (G : Finset ι) (ν : ι → ℝ) (cost : A → ℝ) (E : ℝ) (c : ι → ℝ) (x : ι → A) : Prop := ∑ b ∈ G, ν b * (c b + cost (x b)) + E ≤ 0

theorem tax_selects {v : ι → ℝ → ℝ} {T : ℝ → ℝ} {y : ι → ℝ} (h : ∀ a ∈ G, ∀ z, z - T z - v a z ≤ y a - T (y a) - v a (y a)) :
    Selects G (fun a z => -v a z) (fun b => y b - T (y b)) y := fun a ha b _ => by have := h a ha (y b); linarith

theorem sum_shift (d : ι → ℝ) : ∑ b ∈ G, ν b * (c b + d b + cost (x b)) = ∑ b ∈ G, ν b * (c b + cost (x b)) + ∑ b ∈ G, ν b * d b := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring

theorem left_over (hν : ∀ b ∈ G, 0 < ν b) (hG : G.Nonempty) (hS : Selects G val c x) (hB : Within G ν cost E c x) :
    ∃ ε, 0 ≤ ε ∧ (∑ b ∈ G, ν b * (c b + cost (x b)) + E < 0 → 0 < ε) ∧ Selects G val (fun b => c b + ε) x ∧
      Within G ν cost E (fun b => c b + ε) x := by
  have hN : 0 < ∑ b ∈ G, ν b := Finset.sum_pos hν hG
  unfold Within at hB ⊢
  refine ⟨-(∑ b ∈ G, ν b * (c b + cost (x b)) + E) / ∑ b ∈ G, ν b, div_nonneg (by linarith) hN.le, fun h => div_pos (by linarith) hN,
    fun a ha b hb => by have := hS a ha b hb; dsimp only; linarith, ?_⟩
  rw [sum_shift (fun _ => _), ← Finset.sum_mul]
  have : (∑ b ∈ G, ν b) * (-(∑ b ∈ G, ν b * (c b + cost (x b)) + E) / ∑ b ∈ G, ν b) = -(∑ b ∈ G, ν b * (c b + cost (x b)) + E) := by field_simp
  rw [this]; linarith

open Classical in

theorem option_added (hS : Selects G val c x) (hB : Within G ν cost E c x) {z : A} {k : ℝ}
    (hrev : ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * (k + cost z) ≤ ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * (c b + cost (x b))) :
    Selects G val (fun b => if c b + val b (x b) < k + val b z then k else c b) (fun b => if c b + val b (x b) < k + val b z then z else x b) ∧
      Within G ν cost E (fun b => if c b + val b (x b) < k + val b z then k else c b) (fun b => if c b + val b (x b) < k + val b z then z else x b) := by
  constructor
  · intro a ha b hb
    have h1 := hS a ha b hb
    dsimp only
    split_ifs with h2 h3 <;> linarith
  · unfold Within at hB ⊢
    rw [← Finset.sum_filter_add_sum_filter_not G (fun b => c b + val b (x b) < k + val b z)] at hB ⊢
    have e1 : ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * ((if c b + val b (x b) < k + val b z then k else c b) +
        cost (if c b + val b (x b) < k + val b z then z else x b)) = ∑ b ∈ G with c b + val b (x b) < k + val b z, ν b * (k + cost z) :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.1 hb).2, ite_eq_left (Finset.mem_filter.1 hb).2]
    have e2 : ∑ b ∈ G with ¬ c b + val b (x b) < k + val b z, ν b * ((if c b + val b (x b) < k + val b z then k else c b) +
        cost (if c b + val b (x b) < k + val b z then z else x b)) = ∑ b ∈ G with ¬ c b + val b (x b) < k + val b z, ν b * (c b + cost (x b)) :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.1 hb).2, ite_eq_right (Finset.mem_filter.1 hb).2]
    rw [e1, e2]; linarith

theorem exists_small (P : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ P, 0 < f i) {Δ : ℝ} (hΔ : 0 < Δ) : ∃ ε, 0 < ε ∧ ε ≤ Δ ∧ ∀ i ∈ P, ε ≤ f i := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact ⟨Δ, hΔ, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · obtain ⟨i, hi, hmin⟩ := P.exists_min_image f hP
    exact ⟨min Δ (f i), lt_min hΔ (hf i hi), min_le_left _ _, fun j hj => (min_le_right _ _).trans (hmin j hj)⟩

theorem gap_moved (hν : ∀ b ∈ G, 0 < ν b) (hS : Selects G val c x) (hB : Within G ν cost E c x) (hi : ι → Prop) [DecidablePred hi] {σ : ℝ} (hσ : 0 ≤ σ)
    (hslack : ∀ u ∈ G, hi u → ∀ a ∈ G, ¬ hi a → c a + val u (x a) + σ ≤ c u + val u (x u)) :
    ∃ dL dU, 0 ≤ dL ∧ 0 ≤ dU ∧ dL + dU ≤ σ ∧ (0 < σ → (∃ u ∈ G, hi u) → 0 < dL) ∧
      (∀ χL χU, χU * ∑ b ∈ G with ¬ hi b, ν b ≤ χL * ∑ b ∈ G with hi b, ν b → dU * χU ≤ dL * χL) ∧
      Selects G val (fun b => c b + if hi b then -dU else dL) x ∧ Within G ν cost E (fun b => c b + if hi b then -dU else dL) x := by
  set nL := ∑ b ∈ G with ¬ hi b, ν b with hnL
  set nU := ∑ b ∈ G with hi b, ν b with hnU
  have h0L : 0 ≤ nL := Finset.sum_nonneg fun b hb => (hν b (Finset.mem_filter.1 hb).1).le
  have h0U : 0 ≤ nU := Finset.sum_nonneg fun b hb => (hν b (Finset.mem_filter.1 hb).1).le
  have hsum : σ * nU / (nU + nL) + σ * nL / (nU + nL) ≤ σ := by
    rcases (add_nonneg h0U h0L).eq_or_lt with h | h
    · rw [← h]; simpa using hσ
    · rw [← add_div, ← mul_add, mul_div_assoc, div_self h.ne', mul_one]
  have hL0 : 0 ≤ σ * nU / (nU + nL) := by positivity
  have hU0 : 0 ≤ σ * nL / (nU + nL) := by positivity
  refine ⟨σ * nU / (nU + nL), σ * nL / (nU + nL), hL0, hU0, hsum, fun h ⟨u, hu, hu'⟩ => ?_, fun χL χU h => ?_, fun a ha b hb => ?_, ?_⟩
  · have : 0 < nU := Finset.sum_pos (fun b hb => hν b (Finset.mem_filter.1 hb).1) ⟨u, Finset.mem_filter.2 ⟨hu, hu'⟩⟩
    positivity
  · have e1 : σ * nL / (nU + nL) * χU = σ / (nU + nL) * (χU * nL) := by ring
    have e2 : σ * nU / (nU + nL) * χL = σ / (nU + nL) * (χL * nU) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h1 := hS a ha b hb
    dsimp only
    by_cases h2 : hi a <;> by_cases h3 : hi b
    · rw [ite_eq_left h2, ite_eq_left h3]; linarith
    · have := hslack a ha h2 b hb h3
      rw [ite_eq_left h2, ite_eq_right h3]; linarith
    · rw [ite_eq_right h2, ite_eq_left h3]; linarith
    · rw [ite_eq_right h2, ite_eq_right h3]; linarith
  · unfold Within at hB ⊢
    rw [sum_shift (fun b => if hi b then _ else _), ← Finset.sum_filter_add_sum_filter_not G hi (fun b => ν b * if hi b then _ else _)]
    have e1 : ∑ b ∈ G with hi b, ν b * (if hi b then -(σ * nL / (nU + nL)) else σ * nU / (nU + nL)) = nU * -(σ * nL / (nU + nL)) := by
      rw [hnU, Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.1 hb).2]
    have e2 : ∑ b ∈ G with ¬ hi b, ν b * (if hi b then -(σ * nL / (nU + nL)) else σ * nU / (nU + nL)) = nL * (σ * nU / (nU + nL)) := by
      rw [hnL, Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.1 hb).2]
    rw [e1, e2]
    have : nU * -(σ * nL / (nU + nL)) + nL * (σ * nU / (nU + nL)) = 0 := by ring
    linarith

theorem equal_tax_slack {hi : ι → Prop} {σ : ℝ} (htax : ∀ u ∈ G, hi u → ∀ a ∈ G, ¬ hi a → c a + cost (x a) ≤ c u + cost (x u))
    (hown : ∀ u ∈ G, hi u → ∀ a ∈ G, ¬ hi a → val u (x a) - cost (x a) + σ ≤ val u (x u) - cost (x u)) :
    ∀ u ∈ G, hi u → ∀ a ∈ G, ¬ hi a → c a + val u (x a) + σ ≤ c u + val u (x u) := fun u hu h a ha h' => by
  have := htax u hu h a ha h'; have := hown u hu h a ha h'; linarith

end Finite

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem nobody_loses (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s, b, -, h⟩ := hlt
  have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by
    by_cases hb : b ∈ G
    · exact hle s b hb
    · exact hout s b hb, s, b, h⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem moved_down (hi : C.State → W.Being → Prop) [∀ s, DecidablePred (hi s)] {dL dU : C.State → ℝ} (hL : ∀ s, 0 ≤ dL s) (hU : ∀ s, 0 ≤ dU s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hch : ∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b + if hi s b then -dU s else dL s)
    (hord : ∀ s, ∀ a ∈ G, ¬ hi s a → ∀ u ∈ G, hi s u → C.welfare l s a + (dL s + dU s) ≤ C.welfare l s u)
    (hw : ∀ s, dU s * ∑ b ∈ G with hi s b, C.chance b ≤ dL s * ∑ b ∈ G with ¬ hi s b, C.chance b)
    (hs : ∃ s, 0 < dL s ∧ ∃ a ∈ G, ¬ hi s a) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have gain : ∀ s, ∀ a ∈ G, C.welfare l s a < C.welfare l' s a → ¬ hi s a := fun s a ha h h' => by
    rw [hch s a ha, ite_eq_left h'] at h; linarith [hU s]
  have lose : ∀ s, ∀ a ∈ G, C.welfare l' s a < C.welfare l s a → hi s a := fun s a ha h => by
    by_contra h'
    rw [hch s a ha, ite_eq_right h'] at h; linarith [hL s]
  refine BareAnyStart.division_any_start (G := G) hout (fun s a ha b hb h1 h2 => ?_) (fun s => ?_) (Or.inr ?_)
  · have ha' := gain s a ha h1
    have hb' := lose s b hb h2
    have := hord s a ha ha' b hb hb'
    rw [hch s a ha, hch s b hb, ite_eq_right ha', ite_eq_left hb']
    constructor <;> linarith [hL s, hU s]
  · have e : ∑ b ∈ G, C.chance b * C.welfare l' s b = ∑ b ∈ G, C.chance b * C.welfare l s b +
        (dL s * ∑ b ∈ G with ¬ hi s b, C.chance b - dU s * ∑ b ∈ G with hi s b, C.chance b) := by
      have e0 : ∑ b ∈ G, C.chance b * C.welfare l' s b = ∑ b ∈ G, C.chance b * C.welfare l s b + ∑ b ∈ G, C.chance b * (if hi s b then -dU s else dL s) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b hb => by rw [hch s b hb]; ring
      have e1 : ∑ b ∈ G with hi s b, C.chance b * (if hi s b then -dU s else dL s) = (∑ b ∈ G with hi s b, C.chance b) * -dU s := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.1 hb).2]
      have e2 : ∑ b ∈ G with ¬ hi s b, C.chance b * (if hi s b then -dU s else dL s) = (∑ b ∈ G with ¬ hi s b, C.chance b) * dL s := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.1 hb).2]
      rw [e0, ← Finset.sum_filter_add_sum_filter_not G (hi s) (fun b => C.chance b * if hi s b then -dU s else dL s), e1, e2]
      ring
    rw [e]; linarith [hw s]
  · obtain ⟨s, h0, a, ha, ha'⟩ := hs
    refine ⟨s, a, ha, by rw [hch s a ha, ite_eq_right ha']; linarith, fun b hb h2 => ?_⟩
    have hb' := lose s b hb h2
    have := hord s a ha ha' b hb hb'
    rw [hch s b hb, ite_eq_left hb']; linarith

variable {A : Type*} {base : C.State → W.Being → ℝ} {val : C.State → W.Being → A → ℝ} {cost : A → ℝ} {ν : W.Being → ℝ} {E : ℝ} {c : C.State → W.Being → ℝ}
  {x : C.State → W.Being → A}

def Gives (C : Contract W) (G : Finset W.Being) (base : C.State → W.Being → ℝ) (val : C.State → W.Being → A → ℝ) (m : C.Law) (c : C.State → W.Being → ℝ)
    (x : C.State → W.Being → A) : Prop := ∀ s, ∀ b ∈ G, C.welfare m s b = base s b + (c s b + val s b (x s b))

theorem budget_any (hν : ∀ b ∈ G, 0 < ν b) (hG : G.Nonempty) (hl : Gives C G base val l c x) (hS : ∀ s, Selects G (val s) (c s) (x s))
    (hB : ∀ s, Within G ν cost E (c s) (x s)) (hs : ∃ s, ∑ b ∈ G, ν b * (c s b + cost (x s b)) + E < 0) :
    ∃ c' : C.State → W.Being → ℝ, (∀ s, Selects G (val s) (c' s) (x s)) ∧ (∀ s, Within G ν cost E (c' s) (x s)) ∧
      ∀ l', Gives C G base val l' c' x → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  choose ε h0 hpos hS' hB' using fun s => left_over hν hG (hS s) (hB s)
  refine ⟨fun s b => c s b + ε s, hS', hB', fun l' h' hout => nobody_loses hout (fun s b hb => ?_) ?_⟩
  · rw [hl s b hb, h' s b hb]; linarith [h0 s]
  · obtain ⟨s, h⟩ := hs
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, hb, by rw [hl s b hb, h' s b hb]; linarith [hpos s h]⟩

open Classical in

theorem option_any (hl : Gives C G base val l c x) (hS : ∀ s, Selects G (val s) (c s) (x s)) (hB : ∀ s, Within G ν cost E (c s) (x s))
    {z : C.State → A} {k : C.State → ℝ}
    (hrev : ∀ s, ∑ b ∈ G with c s b + val s b (x s b) < k s + val s b (z s), ν b * (k s + cost (z s)) ≤
      ∑ b ∈ G with c s b + val s b (x s b) < k s + val s b (z s), ν b * (c s b + cost (x s b)))
    (hs : ∃ s, ∃ b ∈ G, c s b + val s b (x s b) < k s + val s b (z s)) :
    ∃ (c' : C.State → W.Being → ℝ) (x' : C.State → W.Being → A), (∀ s, Selects G (val s) (c' s) (x' s)) ∧ (∀ s, Within G ν cost E (c' s) (x' s)) ∧
      ∀ l', Gives C G base val l' c' x' → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine ⟨_, _, fun s => (option_added (hS s) (hB s) (hrev s)).1, fun s => (option_added (hS s) (hB s) (hrev s)).2, fun l' h' hout =>
    nobody_loses hout (fun s b hb => ?_) ?_⟩
  · rw [hl s b hb, h' s b hb]; dsimp only; split_ifs with h <;> linarith
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, hb, by rw [hl s b hb, h' s b hb]; dsimp only; rw [ite_eq_left h, ite_eq_left h]; linarith⟩

theorem income_any [Nonempty C.State] (hν : ∀ b ∈ G, 0 < ν b) (hl : Gives C G base val l c x) (hS : ∀ s, Selects G (val s) (c s) (x s))
    (hB : ∀ s, Within G ν cost E (c s) (x s)) {mv : C.State → W.Being → Prop} {z : C.State → A} {u : C.State → ℝ} {V : C.State → A → ℝ} {cu : C.State → ℝ} {xu : C.State → A}
    (hmv : ∀ s, ∀ b ∈ G, mv s b → c s b = cu s ∧ x s b = xu s ∧ val s b = V s) (hu : ∀ s, u s = cu s + V s (xu s))
    (hbetter : ∀ s, V s (xu s) - cost (xu s) < V s (z s) - cost (z s))
    (hrest : ∀ s, ∀ b ∈ G, ¬ mv s b → u s - V s (z s) + val s b (z s) < c s b + val s b (x s b)) (hs : ∃ s, ∃ b ∈ G, mv s b) :
    ∃ (c' : C.State → W.Being → ℝ) (x' : C.State → W.Being → A), (∀ s, Selects G (val s) (c' s) (x' s)) ∧ (∀ s, Within G ν cost E (c' s) (x' s)) ∧
      ∀ l', Gives C G base val l' c' x' → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  choose ε h0 h1 h2 using fun s => exists_small (G.filter fun b => ¬ mv s b) (f := fun b => c s b + val s b (x s b) - (u s - V s (z s) + val s b (z s)))
    (fun b hb => by have := hrest s b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2; linarith) (sub_pos.2 (hbetter s))
  have takes : ∀ s, ∀ b ∈ G, (c s b + val s b (x s b) < (u s - V s (z s) + ε s) + val s b (z s) ↔ mv s b) := fun s b hb => by
    constructor
    · intro h; by_contra hn
      have := h2 s b (Finset.mem_filter.2 ⟨hb, hn⟩); linarith
    · intro h
      obtain ⟨e1, e2, e3⟩ := hmv s b hb h
      rw [e1, e2, e3, ← hu s]; linarith [h0 s]
  refine option_any hl hS hB (z := z) (k := fun s => u s - V s (z s) + ε s) (fun s => Finset.sum_le_sum fun b hb => ?_) ?_
  · obtain ⟨hb, h⟩ := Finset.mem_filter.1 hb
    obtain ⟨e1, e2, -⟩ := hmv s b hb ((takes s b hb).1 h)
    refine mul_le_mul_of_nonneg_left ?_ (hν b hb).le
    rw [e1, e2, hu s]; linarith [h1 s]
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, hb, (takes s b hb).2 h⟩

theorem moved_any (hν : ∀ b ∈ G, 0 < ν b) (hG : G.Nonempty) (hl : Gives C G base val l c x) (hS : ∀ s, Selects G (val s) (c s) (x s))
    (hB : ∀ s, Within G ν cost E (c s) (x s)) (mv : C.State → W.Being → Prop) [∀ s, DecidablePred (mv s)] {z : C.State → A} {k r : C.State → ℝ} (hr : ∀ s, 0 ≤ r s)
    (h1 : ∀ s, ∀ m ∈ G, mv s m → c s m + val s m (x s m) ≤ k s + val s m (z s))
    (h2 : ∀ s, ∀ b ∈ G, ¬ mv s b → k s + val s b (z s) ≤ c s b + r s + val s b (x s b))
    (h3 : ∀ s, ∀ m ∈ G, mv s m → ∀ b ∈ G, ¬ mv s b → c s b + r s + val s m (x s b) ≤ k s + val s m (z s))
    (h4 : ∀ s, ∑ b ∈ G with mv s b, ν b * (k s + cost (z s)) + r s * ∑ b ∈ G with ¬ mv s b, ν b < ∑ b ∈ G with mv s b, ν b * (c s b + cost (x s b)))
    (hne : Nonempty C.State) :
    ∃ (c' : C.State → W.Being → ℝ) (x' : C.State → W.Being → A), (∀ s, Selects G (val s) (c' s) (x' s)) ∧ (∀ s, Within G ν cost E (c' s) (x' s)) ∧
      ∀ l', Gives C G base val l' c' x' → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hS0 : ∀ s, Selects G (val s) (fun b => if mv s b then k s else c s b + r s) (fun b => if mv s b then z s else x s b) := fun s a ha b hb => by
    dsimp only
    by_cases ha' : mv s a <;> by_cases hb' : mv s b
    · rw [ite_eq_left ha', ite_eq_left hb', ite_eq_left ha', ite_eq_left hb']
    · rw [ite_eq_right hb', ite_eq_right hb', ite_eq_left ha', ite_eq_left ha']; exact h3 s a ha ha' b hb hb'
    · rw [ite_eq_left hb', ite_eq_left hb', ite_eq_right ha', ite_eq_right ha']; exact h2 s a ha ha'
    · rw [ite_eq_right hb', ite_eq_right hb', ite_eq_right ha', ite_eq_right ha']; have := hS s a ha b hb; linarith
  have hB0 : ∀ s, ∑ b ∈ G, ν b * ((if mv s b then k s else c s b + r s) + cost (if mv s b then z s else x s b)) + E < 0 := fun s => by
    have hb := hB s
    unfold Within at hb
    rw [← Finset.sum_filter_add_sum_filter_not G (mv s)] at hb ⊢
    have e1 : ∑ b ∈ G with mv s b, ν b * ((if mv s b then k s else c s b + r s) + cost (if mv s b then z s else x s b)) = ∑ b ∈ G with mv s b, ν b * (k s + cost (z s)) :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.1 hb).2, ite_eq_left (Finset.mem_filter.1 hb).2]
    have e2 : ∑ b ∈ G with ¬ mv s b, ν b * ((if mv s b then k s else c s b + r s) + cost (if mv s b then z s else x s b)) =
        ∑ b ∈ G with ¬ mv s b, ν b * (c s b + cost (x s b)) + r s * ∑ b ∈ G with ¬ mv s b, ν b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.1 hb).2, ite_eq_right (Finset.mem_filter.1 hb).2]; ring
    rw [e1, e2]; linarith [h4 s]
  choose ε _ hpos hS' hB' using fun s => left_over hν hG (hS0 s) (hB0 s).le
  refine ⟨_, _, hS', hB', fun l' h' hout => ?_⟩
  have key : ∀ s, ∀ b ∈ G, C.welfare l s b < C.welfare l' s b := fun s b hb => by
    have := hpos s (hB0 s)
    rw [hl s b hb, h' s b hb]
    dsimp only
    by_cases hb' : mv s b
    · rw [ite_eq_left hb', ite_eq_left hb']; linarith [h1 s b hb hb']
    · rw [ite_eq_right hb', ite_eq_right hb']; linarith [hr s]
  obtain ⟨b, hb⟩ := hG
  obtain ⟨s⟩ := hne
  exact nobody_loses hout (fun s b hb => (key s b hb).le) ⟨s, b, hb, key s b hb⟩

theorem gap_any (hν : ∀ b ∈ G, 0 < ν b) (hl : Gives C G base val l c x) (hS : ∀ s, Selects G (val s) (c s) (x s)) (hB : ∀ s, Within G ν cost E (c s) (x s))
    (hi : C.State → W.Being → Prop) [∀ s, DecidablePred (hi s)] {σ : C.State → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    (hslack : ∀ s, ∀ u ∈ G, hi s u → ∀ a ∈ G, ¬ hi s a → c s a + val s u (x s a) + σ s ≤ c s u + val s u (x s u))
    (hord : ∀ s, ∀ a ∈ G, ¬ hi s a → ∀ u ∈ G, hi s u → C.welfare l s a + σ s ≤ C.welfare l s u)
    (hρ : ∀ s, (∑ b ∈ G with hi s b, C.chance b) * ∑ b ∈ G with ¬ hi s b, ν b ≤ (∑ b ∈ G with ¬ hi s b, C.chance b) * ∑ b ∈ G with hi s b, ν b)
    (hs : ∃ s, 0 < σ s ∧ (∃ u ∈ G, hi s u) ∧ ∃ a ∈ G, ¬ hi s a) :
    ∃ c' : C.State → W.Being → ℝ, (∀ s, Selects G (val s) (c' s) (x s)) ∧ (∀ s, Within G ν cost E (c' s) (x s)) ∧ (∀ s, ∀ a ∈ G, ¬ hi s a → c s a ≤ c' s a) ∧
      ∀ l', Gives C G base val l' c' x → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  choose dL dU hL hU hsum hpos hχ hS' hB' using fun s => gap_moved hν (hS s) (hB s) (hi s) (hσ s) (hslack s)
  refine ⟨_, hS', hB', fun s a _ ha' => by rw [ite_eq_right ha']; linarith [hL s], fun l' h' hout => moved_down hi hL hU hout (fun s b hb => ?_) (fun s a ha ha' u hu hu' => ?_)
    (fun s => hχ s _ _ (hρ s)) ?_⟩
  · rw [hl s b hb, h' s b hb]; ring
  · have := hord s a ha ha' u hu hu'; linarith [hsum s]
  · obtain ⟨s, h, hu, ha⟩ := hs
    exact ⟨s, hpos s h hu, ha⟩

theorem weights_alike {κ : ℝ} (h : ∀ b ∈ G, C.chance b = κ * ν b) (hi : W.Being → Prop) [DecidablePred hi] :
    (∑ b ∈ G with hi b, C.chance b) * ∑ b ∈ G with ¬ hi b, ν b ≤ (∑ b ∈ G with ¬ hi b, C.chance b) * ∑ b ∈ G with hi b, ν b := by
  rw [Finset.sum_congr rfl fun b hb => h b (Finset.mem_filter.1 hb).1, Finset.sum_congr (s₁ := {b ∈ G | ¬ hi b}) rfl fun b hb => h b (Finset.mem_filter.1 hb).1,
    ← Finset.mul_sum, ← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem equal_tax_any (hν : ∀ b ∈ G, 0 < ν b) (hl : Gives C G base val l c x) (hS : ∀ s, Selects G (val s) (c s) (x s)) (hB : ∀ s, Within G ν cost E (c s) (x s))
    (hi : C.State → W.Being → Prop) [∀ s, DecidablePred (hi s)] {σ : C.State → ℝ} (hσ : ∀ s, 0 ≤ σ s)
    (htax : ∀ s, ∀ u ∈ G, hi s u → ∀ a ∈ G, ¬ hi s a → c s a + cost (x s a) ≤ c s u + cost (x s u))
    (hown : ∀ s, ∀ u ∈ G, hi s u → ∀ a ∈ G, ¬ hi s a → val s u (x s a) - cost (x s a) + σ s ≤ val s u (x s u) - cost (x s u))
    (heff : ∀ s, ∀ u ∈ G, hi s u → ∀ a ∈ G, ¬ hi s a → base s a + val s a (x s a) ≤ base s u + val s u (x s a))
    (hρ : ∀ s, (∑ b ∈ G with hi s b, C.chance b) * ∑ b ∈ G with ¬ hi s b, ν b ≤ (∑ b ∈ G with ¬ hi s b, C.chance b) * ∑ b ∈ G with hi s b, ν b)
    (hs : ∃ s, 0 < σ s ∧ (∃ u ∈ G, hi s u) ∧ ∃ a ∈ G, ¬ hi s a) :
    ∃ c' : C.State → W.Being → ℝ, (∀ s, Selects G (val s) (c' s) (x s)) ∧ (∀ s, Within G ν cost E (c' s) (x s)) ∧ (∀ s, ∀ a ∈ G, ¬ hi s a → c s a ≤ c' s a) ∧
      ∀ l', Gives C G base val l' c' x → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hsl := fun s => equal_tax_slack (G := G) (hi := hi s) (htax s) (hown s)
  refine gap_any hν hl hS hB hi hσ hsl (fun s a ha ha' u hu hu' => ?_) hρ hs
  have h1 := hsl s u hu hu' a ha ha'
  have h2 := heff s u hu hu' a ha ha'
  rw [hl s a ha, hl s u hu]; linarith

end Lex.BareAnySchedule

#print axioms Lex.BareAnySchedule.tax_selects
#print axioms Lex.BareAnySchedule.moved_down
#print axioms Lex.BareAnySchedule.budget_any
#print axioms Lex.BareAnySchedule.option_any
#print axioms Lex.BareAnySchedule.income_any
#print axioms Lex.BareAnySchedule.moved_any
#print axioms Lex.BareAnySchedule.gap_any
#print axioms Lex.BareAnySchedule.weights_alike
#print axioms Lex.BareAnySchedule.equal_tax_any
