import Lex.BareStopsAll

namespace Lex.BareSmallerLevel

open Finset Contract Filter Classical BareAnyTwo BareStops APCommonFactor

variable {W : World} {C : Contract W} {lcen lloc : C.Law}

section Needs

variable {P G : Type*} {home : W.Being → P} {fit : P → G} {u : C.State → W.Being → G → ℝ} {h : W.Being → ℝ}
  {m : C.State → W.Being → ℝ} {Q : Set W.Being} {g : G}

def missed (home : W.Being → P) (fit : P → G) (g : G) : Set W.Being := {b | fit (home b) ≠ g}

theorem one_is_missed {p q : P} (hd : fit p ≠ fit q) (g : G) :
    {b | home b = p} ⊆ missed home fit g ∨ {b | home b = q} ⊆ missed home fit g := by
  by_cases hp : fit p = g
  · exact Or.inr fun b hb => by
      show fit (home b) ≠ g
      rw [show home b = q from hb]; exact fun e => hd (hp.trans e.symm)
  · exact Or.inl fun b hb => by
      show fit (home b) ≠ g
      rw [show home b = p from hb]; exact hp

theorem needs_amounts (hcen : ∀ s b, C.welfare lcen s b ≤ u s b g)
    (hloc : ∀ s b, u s b (fit (home b)) ≤ C.welfare lloc s b + if b ∈ Q then m s b else 0)
    (hmiss : ∀ s b, fit (home b) ≠ g → u s b g + h b ≤ u s b (fit (home b))) (s : C.State) (b : W.Being) :
    C.welfare lcen s b + (if b ∈ missed home fit g then h b else 0) ≤
      C.welfare lloc s b + if b ∈ Q then m s b else 0 := by
  refine le_trans ?_ (hloc s b)
  by_cases hb : fit (home b) = g
  · rw [ite_eq_right (fun h' => h' hb), add_zero, hb]
    exact hcen s b
  · rw [ite_eq_left (show b ∈ missed home fit g from hb)]
    linarith [hcen s b, hmiss s b hb]

theorem outweighs_amounts {V : Set W.Being} (hlt : Outweighs C (fun _ => True) V Q h m) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * (if b ∈ Q then m s b else 0) <
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * (if b ∈ V then h b else 0) := by
  refine hlt.mono fun T hT => ?_
  have e : ∀ (S : Set W.Being) (f : W.Being → ℝ), ∑ b ∈ W.upto T, C.chance b * (if b ∈ S then f b else 0) =
      ∑ b ∈ (W.upto T).filter (· ∈ S), C.chance b * f b := fun S f => by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  simp only [e]
  refine lt_of_lt_of_eq hT ?_
  unfold Checks.mass
  rw [Finset.sum_mul]
  exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl

theorem needs_superior (hcen : ∀ s b, C.welfare lcen s b ≤ u s b g)
    (hloc : ∀ s b, u s b (fit (home b)) ≤ C.welfare lloc s b + if b ∈ Q then m s b else 0)
    (hmiss : ∀ s b, fit (home b) ≠ g → u s b g + h b ≤ u s b (fit (home b)))
    (hlev : Borne (C := C) (C.welfare lloc) (C.welfare lcen))
    (hlt : Outweighs C (fun _ => True) (missed home fit g) Q h m) : C.Superior lloc lcen :=
  superiorP_of_amounts (H := fun _ b => if b ∈ missed home fit g then h b else 0) (c := fun s b => if b ∈ Q then m s b else 0)
    (needs_amounts hcen hloc hmiss) hlev (outweighs_amounts hlt)

theorem needs_not_justified (hf : lloc ∈ C.feasible) (hcen : ∀ s b, C.welfare lcen s b ≤ u s b g)
    (hloc : ∀ s b, u s b (fit (home b)) ≤ C.welfare lloc s b + if b ∈ Q then m s b else 0)
    (hmiss : ∀ s b, fit (home b) ≠ g → u s b g + h b ≤ u s b (fit (home b)))
    (hlev : Borne (C := C) (C.welfare lloc) (C.welfare lcen))
    (hlt : Outweighs C (fun _ => True) (missed home fit g) Q h m) : ¬ C.Justified lcen :=
  fun hj => hj.2 lloc hf (needs_superior hcen hloc hmiss hlev hlt)

theorem outweighs_mono {E : C.State → Prop} {V V' : Set W.Being} (hV : V ⊆ V') (h0 : ∀ b, 0 ≤ h b) (hlt : Outweighs C E V Q h m) :
    Outweighs C E V' Q h m :=
  hlt.mono fun _ hT => hT.trans_le (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun _ _ hb => hV hb)
      fun b _ _ => mul_nonneg (C.chance_pos b).le (h0 b)) (Finset.sum_nonneg fun s _ => (C.prob_pos s).le))

theorem no_single_rule {cen : G → C.Law} (hf : lloc ∈ C.feasible) (hcen : ∀ g s b, C.welfare (cen g) s b ≤ u s b g)
    (hloc : ∀ s b, u s b (fit (home b)) ≤ C.welfare lloc s b + if b ∈ Q then m s b else 0)
    (hmiss : ∀ g s b, fit (home b) ≠ g → u s b g + h b ≤ u s b (fit (home b))) (h0 : ∀ b, 0 ≤ h b)
    (hlev : ∀ g, Borne (C := C) (C.welfare lloc) (C.welfare (cen g))) {p q : P} (hd : fit p ≠ fit q)
    (hp : Outweighs C (fun _ => True) {b | home b = p} Q h m) (hq : Outweighs C (fun _ => True) {b | home b = q} Q h m) (g : G) :
    ¬ C.Justified (cen g) :=
  needs_not_justified hf (hcen g) hloc (hmiss g) (hlev g)
    ((one_is_missed hd g).elim (fun hs => outweighs_mono hs h0 hp) fun hs => outweighs_mono hs h0 hq)

variable {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem needs_averaged (hf : lloc ∈ C.feasible) (hcen : ∀ s b, C.welfare lcen s b ≤ u s b g)
    (hloc : ∀ s b, u s b (fit (home b)) ≤ C.welfare lloc s b + if b ∈ Q then m s b else 0)
    (hmiss : ∀ s b, fit (home b) ≠ g → u s b g + h b ≤ u s b (fit (home b)))
    (hlev : Borne (C := C) (flatF C cap κ (C.welfare lloc)) (flatF C cap κ (C.welfare lcen)))
    (hlt : Outweighs C (fun _ => True) (missed home fit g) Q h m) : ¬ JustifiedF C cap κ lcen :=
  fun hj => hj.2 lloc hf (superiorF_of_amounts (H := fun _ b => if b ∈ missed home fit g then h b else 0)
    (c := fun s b => if b ∈ Q then m s b else 0) (needs_amounts hcen hloc hmiss) hlev (outweighs_amounts hlt))

end Needs

section Reach

variable {c : W.Being} {k : W.Being → W.Being} {w m hc hl : W.Being → ℝ}

theorem reach_superior (hcen : ∀ s b, C.welfare lcen s b ≤ w b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hsave : ∀ b, C.pBad (k b) * hl b + Checks.total C * m b ≤ C.pBad c * hc b)
    (hone : ∃ b, C.pBad (k b) * hl b + Checks.total C * m b < C.pBad c * hc b) : C.Superior lloc lcen := by
  have eY : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - if C.bad s c then hc b else 0) =
      Checks.total C * w b - C.pBad c * hc b := fun b => by
    have := sum_ite_bad (C := C) c (hc b) 0
    simp only [mul_sub, Finset.sum_sub_distrib, this, ← Finset.sum_mul, mul_zero, add_zero]
    rfl
  have eX : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - (if C.bad s (k b) then hl b else 0) - m b) =
      Checks.total C * w b - C.pBad (k b) * hl b - Checks.total C * m b := fun b => by
    have := sum_ite_bad (C := C) (k b) (hl b) 0
    simp only [mul_sub, Finset.sum_sub_distrib, this, ← Finset.sum_mul, mul_zero, add_zero]
    rfl
  refine superior_of_expect (fun φ hφ b => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := h0 b
    have hmid := two_point (S := C.states) (π := C.prob) (fun s _ => (C.prob_pos s).le) hφ
      (X := fun s => w b - (if C.bad s (k b) then hl b else 0) - m b) (Y := fun s => w b - if C.bad s c then hc b else 0)
      (a := w b) (c := w b - hc b) (by linarith)
      (fun s _ => by by_cases hb : C.bad s c <;> simp [hb])
      (fun s _ => by by_cases hb : C.bad s (k b) <;> simp only [hb, ite_true, ite_false] <;> constructor <;> linarith)
      (by rw [eY, eX]; linarith [hsave b])
    unfold Contract.expect
    refine (Finset.sum_le_sum fun s _ => ?_).trans (hmid.trans (Finset.sum_le_sum fun s _ => ?_))
    · exact mul_le_mul_of_nonneg_left (hφ.1 (hcen s b)) (C.prob_pos s).le
    · exact mul_le_mul_of_nonneg_left (hφ.1 (hloc s b)) (C.prob_pos s).le
  · obtain ⟨b, hb⟩ := hone
    refine ⟨b, ?_⟩
    unfold Contract.expect
    have h1 : ∑ s ∈ C.states, C.prob s * id (C.welfare lcen s b) ≤ ∑ s ∈ C.states, C.prob s * (w b - if C.bad s c then hc b else 0) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcen s b) (C.prob_pos s).le
    have h2 : ∑ s ∈ C.states, C.prob s * (w b - (if C.bad s (k b) then hl b else 0) - m b) ≤
        ∑ s ∈ C.states, C.prob s * id (C.welfare lloc s b) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hloc s b) (C.prob_pos s).le
    rw [eY] at h1
    rw [eX] at h2
    linarith

theorem reach_not_justified (hf : lloc ∈ C.feasible) (hcen : ∀ s b, C.welfare lcen s b ≤ w b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hsave : ∀ b, C.pBad (k b) * hl b + Checks.total C * m b ≤ C.pBad c * hc b)
    (hone : ∃ b, C.pBad (k b) * hl b + Checks.total C * m b < C.pBad c * hc b) : ¬ C.Justified lcen :=
  fun hj => hj.2 lloc hf (reach_superior hcen hloc h0 hsave hone)

variable {K : Type*} {cap : W.Being → Prop} {κ : W.Being → C.State → K}

theorem reach_averaged (hf : lloc ∈ C.feasible) (hr : NoOwnRiskF C cap κ (C.welfare lloc) (C.welfare lcen))
    (hcen : ∀ s b, C.welfare lcen s b ≤ w b - if C.bad s c then hc b else 0)
    (hloc : ∀ s b, w b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare lloc s b)
    (h0 : ∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b)
    (hsave : ∀ b, C.pBad (k b) * hl b + Checks.total C * m b ≤ C.pBad c * hc b)
    (hone : ∃ b, C.pBad (k b) * hl b + Checks.total C * m b < C.pBad c * hc b) : ¬ JustifiedF C cap κ lcen :=
  fun hj => hj.2 lloc hf ((superior_iff_superiorFL hr).1 (reach_superior hcen hloc h0 hsave hone))

end Reach

end Lex.BareSmallerLevel

#print axioms Lex.BareSmallerLevel.needs_superior
#print axioms Lex.BareSmallerLevel.needs_not_justified
#print axioms Lex.BareSmallerLevel.no_single_rule
#print axioms Lex.BareSmallerLevel.needs_averaged
#print axioms Lex.BareSmallerLevel.reach_superior
#print axioms Lex.BareSmallerLevel.reach_not_justified
#print axioms Lex.BareSmallerLevel.reach_averaged
