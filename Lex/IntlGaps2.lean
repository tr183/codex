import Lex.IntlGaps
import Lex.Freedom
import Lex.Speech
import Lex.AIGovernance

open Finset

namespace Lex.IntlGaps2

open Contract

section Occupation

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law}

theorem occupant_guardianship {l : C.Law} (h : C.Justified l) {b : W.Being} {x : W.Liberty}
    (hb : ∀ s, ¬ compt s b) (hf : lift l b x ∈ C.feasible) :
    ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l) :=
  Freedom.guardianship (compt := compt) (lift := lift) h hb hf

theorem occupant_no_paternalism {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ ExAnteFreedom C compt lift l :=
  Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf hothers hgain

theorem occupant_curtailment_not_justified {l l' : C.Law} {b : W.Being} (hf : l' ∈ C.feasible)
    (hb : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s, C.welfare l s b < C.welfare l' s b)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) : ¬ C.Justified l :=
  Contract.not_justified_of_unharmed hf hothers hb hlt

theorem occupant_extraction_not_every_chooser [Nonempty C.State] {lX lN : C.Law} (H : Bridges.Shift C lX lN)
    {h : W.Being} (hh : h ∈ H.G) (harm : H.gain h < 0) (hpoor : ∀ i ∈ H.G, 0 ≤ H.gain i → H.base h ≤ H.base i) :
    ¬ C.Prefers lX lN :=
  IntlGaps.Shift.not_prefers_of_low_loser H hh harm hpoor

theorem occupant_review_superior {lU lR : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lU lR k t) :
    C.Superior lR lU :=
  h.superior

end Occupation

section Detention

variable {W : World} {C : Contract W}

theorem detention_least_restrictive {lA lB : C.Law} {b : W.Being} (hf : lB ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lB s c) (hb : ∀ s, C.welfare lA s b ≤ C.welfare lB s b)
    (hlt : ∃ s, C.welfare lA s b < C.welfare lB s b) : ¬ C.Justified lA :=
  fun hj => hj.2 lB hf (AIGovernance.control_beats_suspension hothers hb hlt)

theorem memory_reading_boundary {lR lN : C.Law} {a d : W.Being} {D : Set W.Being} (h : C.Justified lR)
    (hf : lN ∈ C.feasible) (he : Speech.Exposure C lR lN a d) (hD : Speech.DirectHarmOnly C lR lN d D) :
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ lN c < C.expect φ lR c :=
  Speech.privacy_boundary h hf he hD

theorem memory_reading_not_justified {lR lN : C.Law} {a d : W.Being} (hf : lN ∈ C.feasible)
    (he : Speech.Exposure C lR lN a d) (hD : Speech.DirectHarmOnly C lR lN d ∅) : ¬ C.Justified lR :=
  Speech.not_justified_exposure hf he hD

end Detention

section RefugeeChoice

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]

def load (d : R → I) (i : I) : ℕ := (univ.filter fun r => d r = i).card

noncomputable def surplus (v : R → I → ℝ) (K : I → ℕ → ℝ) (d : R → I) : ℝ :=
  ∑ r, v r (d r) - ∑ i, K i (load d i)

theorem sum_price (p : I → ℝ) (d : R → I) : ∑ r, p (d r) = ∑ i, p i * (load d i : ℝ) := by
  rw [← Finset.sum_fiberwise univ d (fun r => p (d r))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const, nsmul_eq_mul, load,
    mul_comm]

theorem choice_market_efficient (v : R → I → ℝ) (K : I → ℕ → ℝ) (p : I → ℝ) (d : R → I)
    (hchoose : ∀ r i, v r i - p i ≤ v r (d r) - p (d r))
    (hsupply : ∀ i (n : ℕ), p i * n - K i n ≤ p i * load d i - K i (load d i)) (d' : R → I) :
    surplus v K d' ≤ surplus v K d := by
  have e : ∀ e : R → I, surplus v K e =
      ∑ r, (v r (e r) - p (e r)) + ∑ i, (p i * load e i - K i (load e i)) := by
    intro e
    rw [surplus, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_price]
    ring
  rw [e d', e d]
  exact add_le_add (Finset.sum_le_sum fun r _ => hchoose r (d' r))
    (Finset.sum_le_sum fun i _ => hsupply i (load d' i))

theorem choice_gain (v : R → I → ℝ) (K : I → ℕ → ℝ) {d d₀ : R → I} (hl : ∀ i, load d i = load d₀ i) :
    surplus v K d - surplus v K d₀ = ∑ r, v r (d r) - ∑ r, v r (d₀ r) := by
  unfold surplus
  have : ∑ i, K i (load d i) = ∑ i, K i (load d₀ i) := Finset.sum_congr rfl fun i _ => by rw [hl i]
  rw [this]
  ring

theorem choice_gain_strict (v : R → I → ℝ) (K : I → ℕ → ℝ) {d d₀ : R → I} (hl : ∀ i, load d i = load d₀ i)
    (hle : ∀ r, v r (d₀ r) ≤ v r (d r)) (hlt : ∃ r, v r (d₀ r) < v r (d r)) :
    surplus v K d₀ < surplus v K d := by
  have h := choice_gain v K hl
  obtain ⟨r, hr⟩ := hlt
  have : ∑ r, v r (d₀ r) < ∑ r, v r (d r) := Finset.sum_lt_sum (fun r _ => hle r) ⟨r, mem_univ r, hr⟩
  linarith

theorem swap_example (K : Fin 2 → ℕ → ℝ) :
    surplus (fun r i : Fin 2 => if r = i then (1 : ℝ) else 2) K (fun r => r) + 2 =
      surplus (fun r i : Fin 2 => if r = i then (1 : ℝ) else 2) K (fun r => 1 - r) := by
  have hl : ∀ i : Fin 2, load (fun r : Fin 2 => 1 - r) i = load (fun r : Fin 2 => r) i := by
    intro i; fin_cases i <;> decide
  have := choice_gain (fun r i : Fin 2 => if r = i then (1 : ℝ) else 2) K hl
  simp [Fin.sum_univ_two] at this
  linarith

end RefugeeChoice

section ClimateGenerations

variable {W : World} {C : Contract W}

theorem env_ge_of_use_le {lA l0 : C.Law} {s : C.State} {p : Place} (h0 : C.env l0 s p 0 ≤ C.env lA s p 0)
    (huse : ∀ n, C.use lA s p n ≤ C.use l0 s p n) : ∀ n, C.env l0 s p n ≤ C.env lA s p n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [C.env_step, C.env_step]
    have := C.regen_mono p ih
    linarith [huse n]

theorem env_gap {lA l0 : C.Law} {s : C.State} {p : Place} {ρ c A : ℝ} (hreg : ∀ e, C.regen p e = ρ * e + c)
    (h0 : C.env lA s p 0 = C.env l0 s p 0) (huse0 : C.use l0 s p 0 - C.use lA s p 0 = A)
    (huse : ∀ n, 0 < n → C.use lA s p n = C.use l0 s p n) :
    ∀ n, C.env lA s p (n + 1) - C.env l0 s p (n + 1) = ρ ^ n * A := by
  intro n
  induction n with
  | zero =>
    rw [C.env_step, C.env_step, hreg, hreg, h0]; simp; linarith
  | succ n ih =>
    rw [C.env_step lA, C.env_step l0, hreg, hreg, huse (n + 1) (Nat.succ_pos n), pow_succ]
    linear_combination ρ * ih

theorem abatement_benefit {lA l0 : C.Law} {s : C.State} {p : Place} {ρ c A γ : ℝ} {b : W.Being} {n : ℕ}
    (hreg : ∀ e, C.regen p e = ρ * e + c) (h0 : C.env lA s p 0 = C.env l0 s p 0)
    (huse0 : C.use l0 s p 0 - C.use lA s p 0 = A) (huse : ∀ n, 0 < n → C.use lA s p n = C.use l0 s p n)
    (hgood : ∀ x e, C.good b x e = C.good b x 0 + γ * e) (hp : W.place b = p) (hg : W.gen b = n + 1)
    (hshare : C.share lA s b = C.share l0 s b) (hsuf : C.suffering lA s b = C.suffering l0 s b) :
    C.welfare lA s b - C.welfare l0 s b = γ * (ρ ^ n * A) := by
  have e := env_gap hreg h0 huse0 huse n
  rw [C.welfare_eq, C.welfare_eq, hp, hg, hshare, hsuf, hgood _ (C.env lA s p (n + 1)),
    hgood _ (C.env l0 s p (n + 1))]
  linear_combination γ * e

theorem present_generation_no_benefit {lA l0 : C.Law} {s : C.State} {p : Place} {b : W.Being}
    (h0 : C.env lA s p 0 = C.env l0 s p 0) (hp : W.place b = p) (hg : W.gen b = 0)
    (hshare : C.share lA s b = C.share l0 s b) (hsuf : C.suffering lA s b = C.suffering l0 s b) :
    C.welfare lA s b = C.welfare l0 s b := by
  rw [C.welfare_eq, C.welfare_eq, hp, hg, hshare, hsuf, h0]

theorem present_polity_abates_nothing {ι : Type*} [Fintype ι] (E : International.Economy ι) {i : ι}
    (h : E.β i = 0) : E.aN i = 0 := by
  unfold International.Economy.aN; rw [h, zero_div]

end ClimateGenerations

end Lex.IntlGaps2
