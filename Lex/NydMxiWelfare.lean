import Lex.Markets
import Lex.IntlGaps

namespace Lex.NydMxiWelfare

open Finset Filter Lex.Markets

section Support

variable {A G : Type} [Fintype A] [Fintype G]

def Supported (E : Economy A G) (x : A → G → ℝ) : Prop :=
  ∃ p : G → ℝ, 0 ≤ p ∧ p ≠ 0 ∧ cost p (∑ i, x i) = cost p (∑ i, E.endow i) ∧
    ∀ i y, 0 ≤ y → E.u i (x i) ≤ E.u i y → cost p (x i) ≤ cost p y

theorem equilibrium_of_supported [Nonempty A] {E : Economy A G} {x : A → G → ℝ} (hF : E.Feasible x)
    (hS : Supported E x) (hcont : ∀ i, ContinuousOn (E.u i) {y | 0 ≤ y}) (hint : ∀ i g, 0 < x i g) :
    ∃ ω : A → G → ℝ, (∀ g, ∑ i, ω i g = ∑ i, E.endow i g) ∧ ∃ p, (E.withEndow ω).Equilibrium p x := by
  classical
  obtain ⟨p, hp, hpne, hval, hsup⟩ := hS
  obtain ⟨i₀⟩ := ‹Nonempty A›
  let d : G → ℝ := fun g => ∑ i, E.endow i g - ∑ i, x i g
  let ω : A → G → ℝ := fun i g => x i g + if i = i₀ then d g else 0
  have hd : ∑ g, p g * d g = 0 := by
    have h := hval
    simp only [cost, Finset.sum_apply] at h
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hω : ∀ i, cost p (ω i) = cost p (x i) := fun i => by
    simp only [cost, ω, mul_add, Finset.sum_add_distrib]
    by_cases hi : i = i₀
    · simp only [ite_eq_left hi, hd, add_zero]
    · simp only [ite_eq_right hi, mul_zero, Finset.sum_const_zero, add_zero]
  have hωsum : ∀ g, ∑ i, ω i g = ∑ i, E.endow i g := fun g => by
    simp only [ω, d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  obtain ⟨g₀, hg₀⟩ : ∃ g, p g ≠ 0 := by
    by_contra! h
    exact hpne (funext h)
  have hpos : ∀ i, 0 < cost p (x i) := fun i => by
    have h1 : 0 < p g₀ * x i g₀ := mul_pos (lt_of_le_of_ne (hp g₀) (Ne.symm hg₀)) (hint i g₀)
    have h2 : p g₀ * x i g₀ ≤ cost p (x i) :=
      Finset.single_le_sum (f := fun g => p g * x i g) (fun g _ => mul_nonneg (hp g) (hF.1 i g))
        (Finset.mem_univ g₀)
    linarith
  refine ⟨ω, hωsum, p, hp, ⟨hF.1, fun g => ?_⟩, fun i => ⟨⟨hF.1 i, (hω i).ge⟩, fun y hy => ?_⟩⟩
  · show ∑ i, x i g ≤ ∑ i, ω i g
    rw [hωsum]
    exact hF.2 g
  · show E.u i y ≤ E.u i (x i)
    by_contra! hlt
    have hcy : cost p y ≤ cost p (x i) := (hω i) ▸ hy.2
    have hcw : ContinuousWithinAt (E.u i) {z : G → ℝ | 0 ≤ z} ((1 : ℝ) • y) := by
      rw [one_smul]
      exact hcont i y hy.1
    have hpath : ContinuousWithinAt (fun t : ℝ => E.u i (t • y)) (Set.Ici 0) 1 :=
      ContinuousWithinAt.comp (g := E.u i) (f := fun t : ℝ => t • y) hcw
        (continuous_id.smul continuous_const).continuousWithinAt
        (by intro t ht; exact fun g => mul_nonneg ht (hy.1 g))
    have hca : ContinuousAt (fun t : ℝ => E.u i (t • y)) 1 := hpath.continuousAt (Ici_mem_nhds zero_lt_one)
    have hev : ∀ᶠ t in nhds (1 : ℝ), E.u i (x i) < E.u i (t • y) :=
      continuousAt_const.eventually_lt hca (show E.u i (x i) < E.u i ((1 : ℝ) • y) by rwa [one_smul])
    obtain ⟨t, ht, htI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have h5 := hsup i (t • y) (fun g => mul_nonneg htI.1.le (hy.1 g)) ht.le
    rw [cost_smul] at h5
    have h6 : t * cost p y ≤ t * cost p (x i) := mul_le_mul_of_nonneg_left hcy htI.1.le
    have h7 : t * cost p (x i) < 1 * cost p (x i) := mul_lt_mul_of_pos_right htI.2 (hpos i)
    linarith

theorem supported_of_equilibrium [Nonempty A] {E : Economy A G} {x : A → G → ℝ} (hu : ∀ i, LNS (E.u i))
    {ω : A → G → ℝ} (hω : ∀ g, ∑ i, ω i g = ∑ i, E.endow i g) {p : G → ℝ}
    (hE : (E.withEndow ω).Equilibrium p x) : Supported E x := by
  obtain ⟨i₀⟩ := ‹Nonempty A›
  have hu' : ∀ i, LNS ((E.withEndow ω).u i) := hu

  have heq : ∀ i, cost p (x i) = cost p (ω i) := fun i =>
    le_antisymm (hE.2.2 i).1.2 (hE.le_cost (hu' i) (hE.2.1.1 i) le_rfl)
  refine ⟨p, hE.1, ?_, ?_, fun i y hy h => ?_⟩
  · intro hp0
    obtain ⟨y, hy, -, hlt⟩ := hu i₀ (x i₀) (hE.2.1.1 i₀) 1 one_pos
    have hb : (E.withEndow ω).Budget p i₀ y := ⟨hy, by simp [hp0, cost]⟩
    exact absurd ((hE.2.2 i₀).2 y hb) (not_le.2 hlt)
  · rw [cost_sum, cost_sum, Finset.sum_congr rfl fun i _ => heq i, ← cost_sum, ← cost_sum]
    congr 1
    funext g
    simp only [Finset.sum_apply]
    exact hω g
  · rw [heq i]
    exact hE.le_cost (hu' i) hy h

theorem market_iff_supported [Nonempty A] {E : Economy A G} {x : A → G → ℝ} (hF : E.Feasible x)
    (hu : ∀ i, LNS (E.u i)) (hcont : ∀ i, ContinuousOn (E.u i) {y | 0 ≤ y}) (hint : ∀ i g, 0 < x i g) :
    (∃ ω : A → G → ℝ, (∀ g, ∑ i, ω i g = ∑ i, E.endow i g) ∧ ∃ p, (E.withEndow ω).Equilibrium p x) ↔
      Supported E x :=
  ⟨fun ⟨_, hω, _, hE⟩ => supported_of_equilibrium hu hω hE, fun h => equilibrium_of_supported hF h hcont hint⟩

end Support

section Veil

variable {W : World} [Fintype W.Being] {G : Type} [Fintype G] {C : Contract W}
  {E : C.State → Economy W.Being G} {alloc : C.Law → C.State → W.Being → G → ℝ}

theorem justified_market_iff_supported [Nonempty W.Being] {l : C.Law} (hl : l ∈ C.feasible)
    (h2 : Scarce C E alloc) (h3 : Nonsatiated C E) (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y})
    (hint : ∀ s b g, 0 < alloc l s b g) :
    MarketAfterRedistribution C E alloc l ↔ ∀ s, Supported (E s) (alloc l s) :=
  ⟨fun h s => (market_iff_supported (h2 l hl s) (h3 s) (hcont s) (hint s)).1 (h s),
    fun h s => (market_iff_supported (h2 l hl s) (h3 s) (hcont s) (hint s)).2 (h s)⟩

theorem justified_not_market [Nonempty W.Being] {l : C.Law} (hl : l ∈ C.feasible)
    (h2 : Scarce C E alloc) (h3 : Nonsatiated C E) (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y})
    (hint : ∀ s b g, 0 < alloc l s b g) {s : C.State} (hns : ¬ Supported (E s) (alloc l s)) :
    ¬ MarketAfterRedistribution C E alloc l := fun h =>
  hns ((justified_market_iff_supported hl h2 h3 hcont hint).1 h s)

end Veil

section Extinction

variable {W : World} {C : Contract W}

open Classical in

theorem extinction_util_iff {z : ℝ} (N : Population.NeverCreated C z) {lK lE : C.Law} {S R : Finset W.Being}
    (hSR : Disjoint S R) (hE : ∀ b ∈ S, ¬ N.created lE b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lK s b = C.welfare lE s b) :
    ∀ᶠ T in atTop, (C.value T id lE ≤ C.value T id lK ↔
      0 ≤ ∑ s ∈ C.states, (∑ b ∈ S, C.prob s * C.chance b * (C.welfare lK s b - z) +
        ∑ b ∈ R, C.prob s * C.chance b * (C.welfare lK s b - C.welfare lE s b))) :=
  (IntlGaps.extinction_value_sub N hSR hE hout id).mono fun T hT => by
    rw [← sub_nonneg, hT]; rfl

end Extinction

section Menu

variable {W : World} {C : Contract W}

theorem protective_justified {l l' : C.Law} (hj : C.Justified l) (hl' : l' ∈ C.feasible) (hp : C.Prefers l' l) :
    C.Justified l' :=
  ⟨hl', fun l'' hl'' hs => hj.2 l'' hl'' (C.superior_of_superior_of_prefers hs hp)⟩

theorem justified_protective (Prot : C.Law → Prop)
    (hcover : ∀ l ∈ C.feasible, ¬ Prot l → ∃ l' ∈ C.feasible, Prot l' ∧ C.Superior l' l) {l : C.Law}
    (hj : C.Justified l) : Prot l := by
  by_contra hn
  obtain ⟨l', hl', -, hs⟩ := hcover l hj.1 hn
  exact hj.2 l' hl' hs

end Menu

section Stock

def stock (E0 R : ℝ) (use : ℕ → ℝ) : ℕ → ℝ
  | 0 => E0
  | n + 1 => stock E0 R use n + R - use n

theorem stock_sustained {E0 R : ℝ} {use : ℕ → ℝ} (h0 : 0 ≤ E0) (h : ∀ n, use n ≤ R) (n : ℕ) :
    E0 ≤ stock E0 R use n ∧ 0 ≤ stock E0 R use n := by
  induction n with
  | zero => exact ⟨le_rfl, h0⟩
  | succ n ih =>
    simp only [stock]
    have := h n
    constructor <;> linarith [ih.1]

theorem stock_exhausted {E0 u : ℝ} {use : ℕ → ℝ} (hu : 0 < u) (h : ∀ n, u ≤ use n) :
    ∃ n, stock E0 0 use n < 0 := by
  have key : ∀ n, stock E0 0 use n ≤ E0 - n * u := by
    intro n
    induction n with
    | zero => simp [stock]
    | succ n ih =>
      simp only [stock]
      have := h n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (E0 / u)
  refine ⟨n, lt_of_le_of_lt (key n) ?_⟩
  have : E0 < n * u := by rwa [div_lt_iff₀ hu] at hn
  linarith

end Stock

end Lex.NydMxiWelfare
