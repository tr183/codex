import Lex.BareExposure
import Lex.Bridges

namespace Lex.BareCapsTied

open Finset Contract Filter Classical Concentration BareExposure

variable {W : World} {C : Contract W} {l l' : C.Law} {X X' : C.State → W.Being → Prop}

theorem same_of_tied {φ : ℝ → ℝ} (hs : StrictMono φ) (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (h : ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l) (s : C.State) (b : W.Being) : C.welfare l s b = C.welfare l' s b := by
  by_contra hne
  have hlt := lt_of_le_of_ne (hle s b) hne
  obtain ⟨T, h1, h2⟩ := (h.and (eventually_ge_atTop (W.gen b))).exists
  refine absurd h1 (not_le.2 ?_)
  unfold Contract.value
  have hterm : ∀ s' b', C.prob s' * C.chance b' * φ (C.welfare l s' b') ≤ C.prob s' * C.chance b' * φ (C.welfare l' s' b') := fun s' b' =>
    mul_le_mul_of_nonneg_left (hs.monotone (hle s' b')) (Contract.weight_pos s' b').le
  exact Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun b' _ => hterm s' b') ⟨s, C.mem_states s,
    Finset.sum_lt_sum (fun b' _ => hterm s b') ⟨b, W.mem_upto.2 h2, mul_lt_mul_of_pos_left (hs hlt) (Contract.weight_pos s b)⟩⟩

section Caps

variable {ι : Type*} [LinearOrder ι] {law : ι → C.Law} {gain harm : ι → ℝ} {grid : Finset ι}

theorem least_best_justified {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) {x : ι} (hx : x ∈ grid) (hgv : ∀ y ∈ grid, Two (law y) X (gain y) (gain y - harm y))
    (hf : law x ∈ C.feasible) (hh : 0 ≤ harm x) (hg : ∀ y ∈ grid, x < y → gain x ≤ gain y)
    (hbest : ∀ y ∈ grid, ∀ᶠ T in atTop, C.value T φ (law y) ≤ C.value T φ (law x))
    (hleast : ∀ y ∈ grid, y < x → ∃ᶠ T in atTop, C.value T φ (law y) < C.value T φ (law x))
    (hcov : Bridges.Covers C {k | ∃ y ∈ grid, k = law y}) : C.Justified (law x) := by
  refine Bridges.justified_of_family hcov ⟨hf, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ _ ⟨y, hy, rfl⟩ hsup
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨T, h1, h2⟩ := ((hleast y hy hyx).and_eventually (hsup.1.apply φ hφ)).exists
    exact absurd h2 (not_le.2 h1)
  · exact superior_irrefl _ hsup
  · have hgy := hg y hy hxy
    by_cases hL : (∃ s b, X s b) ∧ gain y - harm y < gain x - harm x
    · obtain ⟨⟨s, b, hs'⟩, hL⟩ := hL
      refine not_superior_of_floor (t := gain x - harm x) (fun s b => ?_) ⟨s, b, ?_⟩ hsup
      · rw [hgv x hx s b]; split_ifs <;> linarith
      · rw [hgv y hy s b, ite_eq_left hs']; exact hL
    · have hle : ∀ s b, C.welfare (law x) s b ≤ C.welfare (law y) s b := fun s b => by
        rw [hgv x hx s b, hgv y hy s b]
        split_ifs with h
        · exact not_lt.1 fun h' => hL ⟨⟨s, b, h⟩, h'⟩
        · exact hgy
      have he := same_of_tied hs hle (hbest y hy)
      obtain ⟨-, ψ, hψ, hev⟩ := hsup
      obtain ⟨T, hT⟩ := hev.exists
      exact absurd hT (not_lt.2 (value_le_of_le (fun s b => (he s b).ge) hψ T))

end Caps

theorem two_justified_of_covers {t : ℝ} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) (hfl : ∀ s b, t ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < t)
    (hu : ∃ᶠ T in atTop, C.value T id l' < C.value T id l) (hcov : Bridges.Covers C {l, l'}) : C.Justified l ∧ C.Justified l' := by
  refine ⟨Bridges.justified_of_family hcov ⟨hf, Or.inl rfl, ?_⟩, Bridges.justified_of_family hcov ⟨hf', Or.inr rfl, ?_⟩⟩
  · rintro m _ (rfl | rfl) hsup
    · exact superior_irrefl _ hsup
    · obtain ⟨T, h1, h2⟩ := (hu.and_eventually (hsup.1.apply id chooser_id)).exists
      exact absurd h2 (not_le.2 h1)
  · rintro m _ (rfl | rfl) hsup
    · exact not_superior_of_floor hfl hlow hsup
    · exact superior_irrefl _ hsup

theorem one_or_split_justified {g gₛ D Dₛ : ℝ} (hl : Two l X g (g - D)) (hl' : Two l' X gₛ (gₛ - Dₛ)) (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) (hD : 0 ≤ Dₛ)
    (hstruck : ∃ s b, X s b) (hhi : g - gₛ < D - Dₛ) (hlo : ∃ᶠ T in atTop, mean C X T * (D - Dₛ) < g - gₛ) (hcov : Bridges.Covers C {l, l'}) :
    C.Justified l ∧ C.Justified l' := by
  obtain ⟨s, b, hs⟩ := hstruck
  refine two_justified_of_covers (t := gₛ - Dₛ) hf hf' (fun s b => ?_) ⟨s, b, ?_⟩ ?_ hcov
  · rw [hl' s b]; split_ifs <;> linarith
  · rw [hl s b, ite_eq_left hs]; linarith
  · refine (hlo.and_eventually (wt_pos (C := C) ⟨s⟩)).mono fun T hT => ?_
    rw [value_two hl hT.2, value_two hl' hT.2]
    refine mul_lt_mul_of_pos_left ?_ hT.2
    simp only [lv, id]
    linarith [hT.1]

section Numbers

open SmallTable

noncomputable def gains (x : Fin 3) : ℝ := if x = 0 then 90 else if x = 1 then 100 else 104

noncomputable def harms (x : Fin 3) : ℝ := if x = 0 then 0 else if x = 1 then 20 else 40

noncomputable def tab (x : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ := if hit s b then gains x - harms x else gains x

theorem tab_two (x : Fin 3) : Two (C := mk tab) x hit (gains x) (gains x - harms x) := fun _ _ => rfl

theorem worth (x : Fin 3) (T : ℕ) (hT : 0 < BareExposure.wt (mk tab) T) : (mk tab).value T id x = BareExposure.wt (mk tab) T * (gains x - harms x / 5) := by
  rw [value_two (tab_two x) hT, show mean (mk tab) hit T = 1 / 5 from mean_tab T]
  simp only [lv, id]; ring

example : (mk tab).Justified (1 : Fin 3) := by
  have hw := wt_pos (C := mk tab) ⟨(0 : Fin 3)⟩
  refine least_best_justified (C := mk tab) (law := fun x : Fin 3 => x) (grid := Finset.univ) (X := hit) (gain := gains) (harm := harms) chooser_id strictMono_id (x := 1) (Finset.mem_univ _)
    (fun y _ => tab_two y) trivial (by norm_num [harms]) (fun y _ h => ?_) (fun y _ => hw.mono fun T hT => ?_) (fun y _ h => (hw.mono fun T hT => ?_).frequently)
    (fun k _ hk => absurd ⟨k, Finset.mem_univ _, rfl⟩ hk)
  · fin_cases y <;> simp_all [gains]; norm_num
  · rw [worth y T hT, worth 1 T hT]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    fin_cases y <;> norm_num [gains, harms]
  · rw [worth y T hT, worth 1 T hT]
    refine mul_lt_mul_of_pos_left ?_ hT
    fin_cases y <;> simp_all [gains, harms] <;> norm_num

noncomputable def mid (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ := if l = 0 then (if hit s b then 40 else 100) else if l = 1 then (if hit s b then 60 else 80) else 50

example : (mk mid).Justified (0 : Fin 3) ∧ (mk mid).Justified (1 : Fin 3) := by
  refine one_or_split_justified (C := mk mid) (X := hit) (g := 100) (gₛ := 80) (D := 60) (Dₛ := 20) (fun s b => ?_) (fun s b => ?_) trivial trivial (by norm_num)
    ⟨(0 : Fin 3), (0 : Fin 5), Or.inl ⟨rfl, rfl⟩⟩ (by norm_num) (Eventually.of_forall fun T => ?_).frequently fun k _ hk => ⟨(1 : Fin 3), trivial, Or.inr rfl, ?_⟩
  · show mid 0 s b = _
    simp only [mid, ite_true]; norm_num
  · show mid 1 s b = _
    simp [mid]; norm_num
  · rw [show mean (mk mid) hit T = 1 / 5 from mean_tab T]; norm_num
  · have h2 : k = (2 : Fin 3) := by
      have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases h3 k with h | h | h
      · exact absurd (Or.inl h) hk
      · exact absurd (Or.inr h) hk
      · exact h
    subst h2
    refine Prefers.of_forall fun T φ hφ => value_le_of_le (fun s b => ?_) hφ T
    show mid 2 s b ≤ mid 1 s b
    simp only [mid]; split_ifs <;> norm_num at *

end Numbers

end Lex.BareCapsTied

#print axioms Lex.BareCapsTied.least_best_justified
#print axioms Lex.BareCapsTied.two_justified_of_covers
#print axioms Lex.BareCapsTied.one_or_split_justified
