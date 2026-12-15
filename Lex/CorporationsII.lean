import Lex.Securities
import Lex.Lineages
import Lex.SharesGain

open Finset Filter

namespace Lex.CorporationsII

open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

section PartnershipsClean

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

theorem form_price_neutral {w c k : ℝ} {r : σ → ℝ}
    (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * Corporations.shortfall c (r s)) :
    ∑ s ∈ S, π s * (w + max (r s) (-c) - k) = ∑ s ∈ S, π s * (w + r s) :=
  Corporations.priced_mean hk

def optOut {ι : Type*} [DecidableEq ι] (J : Finset ι) (n : ι → ℝ) (κ : ℝ) (d : ι) : ℝ :=
  ∑ j ∈ J, if j = d then 0 else κ * n j

theorem optOut_eq {ι : Type*} [DecidableEq ι] {J : Finset ι} {n : ι → ℝ} {κ : ℝ} {d : ι} (hd : d ∈ J) :
    optOut J n κ d = κ * (∑ j ∈ J, n j - n d) := by
  have e : ∀ j, (if j = d then (0 : ℝ) else κ * n j) = κ * n j - (if j = d then κ * n j else 0) := by
    intro j
    split_ifs <;> ring
  unfold optOut
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_ite_eq' J d, ← Finset.mul_sum]
  simp only [hd, ↓reduceIte]
  ring

theorem majoritarian_default_iff {ι : Type*} [DecidableEq ι] {J : Finset ι} {n : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {d d' : ι} (hd : d ∈ J) (hd' : d' ∈ J) : optOut J n κ d ≤ optOut J n κ d' ↔ n d' ≤ n d := by
  rw [optOut_eq hd, optOut_eq hd', mul_le_mul_iff_of_pos_left hκ, sub_le_sub_iff_left]

theorem symmetric_split {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hsum : ∑ i, α i = 1) (hsym : ∀ i j, α i = α j)
    (i : Fin n) : α i = 1 / n := by
  have h : (n : ℝ) * α i = 1 := by
    rw [← hsum, Finset.sum_congr rfl fun j _ => hsym j i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn']
  linarith

theorem proportional_split {n : ℕ} {c α : Fin n → ℝ} {k : ℝ} (hpos : 0 < ∑ i, c i) (hsum : ∑ i, α i = 1)
    (hk : ∀ i, α i = k * c i) (i : Fin n) : α i = c i / ∑ j, c j := by
  have h : k * ∑ j, c j = 1 := by
    rw [Finset.mul_sum, ← hsum]
    exact Finset.sum_congr rfl fun j _ => (hk j).symm
  rw [hk i, eq_div_iff hpos.ne']
  calc k * c i * ∑ j, c j = c i * (k * ∑ j, c j) := by ring
    _ = c i := by rw [h, mul_one]

theorem side_payments {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {g : ι → ℝ} (hg : 0 < ∑ j ∈ J, g j) :
    ∃ τ : ι → ℝ, ∑ j ∈ J, τ j = 0 ∧ ∀ j ∈ J, 0 < g j + τ j := by
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  refine ⟨fun j => (∑ k ∈ J, g k) / J.card - g j, ?_, fun j _ => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : (J.card : ℝ) * ((∑ k ∈ J, g k) / J.card) = ∑ k ∈ J, g k := by
      field_simp
    linarith
  · have e : g j + ((∑ k ∈ J, g k) / J.card - g j) = (∑ k ∈ J, g k) / J.card := by ring
    show 0 < g j + ((∑ k ∈ J, g k) / J.card - g j)
    rw [e]
    exact div_pos hg hc

theorem unanimity_adopts_iff {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {g : ι → ℝ} :
    (∃ τ : ι → ℝ, ∑ j ∈ J, τ j = 0 ∧ ∀ j ∈ J, 0 < g j + τ j) ↔ 0 < ∑ j ∈ J, g j := by
  constructor
  · rintro ⟨τ, hτ, hpos⟩
    have h := Finset.sum_pos (fun j hj => hpos j hj) hJ
    rw [Finset.sum_add_distrib, hτ, add_zero] at h
    exact h
  · exact side_payments hJ

theorem majority_can_waste : ∃ g : Fin 3 → ℝ, 0 < g 0 ∧ 0 < g 1 ∧ ∑ j, g j < 0 :=
  ⟨fun j => if j = 2 then -5 else 1, by norm_num, by norm_num, by simp [Fin.sum_univ_three]; norm_num⟩

end PartnershipsClean

section ErrorWrappers

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX ok : C.State → ι → Prop}

theorem not_justified_of_overshoot (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (herr : ∃ s, ∃ i ∈ I, goX s i ∧ v s i < 0)
    (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact Alloc.not_justified hX hE hout ⟨s, i, hi, Or.inl h⟩ hT hf

theorem not_justified_of_undershoot (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (herr : ∃ s, ∃ i ∈ I, ¬ goX s i ∧ 0 < v s i)
    (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact Alloc.not_justified hX hE hout ⟨s, i, hi, Or.inr h⟩ hT hf

theorem sorting_not_justified_of_overshoot (hS : Sorting v ok) (hX : Alloc C G lX I base v goX)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, goX s i ∧ ¬ ok s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inl h⟩ hT hf

theorem sorting_not_justified_of_undershoot (hS : Sorting v ok) (hX : Alloc C G lX I base v goX)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ goX s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inr h⟩ hT hf

end ErrorWrappers

section PartnershipsVeil

variable {W : World} {C : Contract W}

structure Menu (C : Contract W) (lA lB lM : C.Law) : Prop where
  geA : ∀ s b, C.welfare lA s b ≤ C.welfare lM s b
  geB : ∀ s b, C.welfare lB s b ≤ C.welfare lM s b

theorem Menu.prefers_left {lA lB lM : C.Law} (h : Menu C lA lB lM) : C.Prefers lM lA :=
  Contract.prefers_of_le h.geA

theorem Menu.prefers_right {lA lB lM : C.Law} (h : Menu C lA lB lM) : C.Prefers lM lB :=
  Contract.prefers_of_le h.geB

theorem Menu.not_justified_left {lA lB lM : C.Law} (h : Menu C lA lB lM)
    (hlt : ∃ s b, C.welfare lA s b < C.welfare lM s b) (hf : lM ∈ C.feasible) : ¬ C.Justified lA :=
  Contract.not_justified_of_superior hf (Contract.superior_of_paretoBetter ⟨h.geA, hlt⟩)

theorem Menu.not_justified_right {lA lB lM : C.Law} (h : Menu C lA lB lM)
    (hlt : ∃ s b, C.welfare lB s b < C.welfare lM s b) (hf : lM ∈ C.feasible) : ¬ C.Justified lB :=
  Contract.not_justified_of_superior hf (Contract.superior_of_paretoBetter ⟨h.geB, hlt⟩)

variable {G : Finset W.Being} {lU lM : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {g : C.State → ι → ℝ} {maj : C.State → ι → Prop}

theorem majorityFundamental_not_justified_of_sharesGain (hM : Alloc C G lM I base g maj)
    (hU : Alloc C G lU I base g fun s i => 0 < g s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lU s b)
    (herr : ∃ s, ∃ i ∈ I, maj s i ∧ g s i < 0) (hS : Contract.SharesGain C G lM lU) : ¬ C.Justified lM := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Contract.Alloc.not_justified_of_sharesGain hM hU hout ⟨s, i, hi, Or.inl ⟨h1, h2⟩⟩ hS

theorem majorityFundamental_not_justified (hM : Alloc C G lM I base g maj)
    (hU : Alloc C G lU I base g fun s i => 0 < g s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lU s b)
    (herr : ∃ s, ∃ i ∈ I, maj s i ∧ g s i < 0) (hT : Contract.Transfers C G) (hf : lU ∈ C.feasible) :
    ¬ C.Justified lM := by
  refine majorityFundamental_not_justified_of_sharesGain hM hU hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (Alloc.waste hM hU hout ⟨s, i, hi, Or.inl ⟨h1, h2⟩⟩).le

end PartnershipsVeil

section DistributionsClean

theorem distribution_total (A D d : ℝ) : min (A - d) D + (d + max (A - d - D) 0) = A := by
  rcases le_total D (A - d) with h | h
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring

theorem creditors_harmed_iff {A D d : ℝ} (hd : 0 ≤ d) : min (A - d) D < min A D ↔ 0 < d ∧ A - d < D := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h0
      have : d = 0 := le_antisymm (not_lt.1 h0) hd
      subst this
      simp at h
    · by_contra h1
      rw [min_eq_right (not_lt.1 h1), min_eq_right (by linarith [not_lt.1 h1])] at h
      exact lt_irrefl _ h
  · rintro ⟨hd0, hlt⟩
    rw [min_eq_left hlt.le]
    exact lt_min (by linarith) hlt

theorem harmless_iff {A D d : ℝ} (hd : 0 ≤ d) : min (A - d) D = min A D ↔ d = 0 ∨ d ≤ A - D := by
  have hle : min (A - d) D ≤ min A D := min_le_min (by linarith) le_rfl
  constructor
  · intro h
    by_cases h0 : d = 0
    · exact Or.inl h0
    · right
      by_contra h1
      have := (creditors_harmed_iff (A := A) (D := D) hd).2
        ⟨lt_of_le_of_ne hd (Ne.symm h0), by linarith [not_le.1 h1]⟩
      rw [h] at this
      exact lt_irrefl _ this
  · rintro (h0 | h1)
    · subst h0
      simp
    · exact le_antisymm hle (not_lt.1 fun h => by linarith [((creditors_harmed_iff hd).1 h).2])

theorem capital_blocks_harmless {A D K : ℝ} (hK : 0 < K) (hs : D < A) :
    ∃ d, 0 < d ∧ min (A - d) D = min A D ∧ A - D - K < d :=
  ⟨A - D, by linarith, (harmless_iff (by linarith)).2 (Or.inr le_rfl), by linarith⟩

theorem transfer_harm_iff {A D t v : ℝ} : min (A - t + v) D < min A D ↔ v < t ∧ A - t + v < D := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h1
      have := min_le_min (show A ≤ A - t + v by linarith [not_lt.1 h1]) (le_refl D)
      linarith
    · by_contra h2
      rw [min_eq_right (not_lt.1 h2)] at h
      linarith [min_le_right A D]
  · rintro ⟨hv, hlt⟩
    rw [min_eq_left hlt.le]
    exact lt_min (by linarith) hlt

theorem equivalent_value_harmless {A D t v : ℝ} (h : t ≤ v) : ¬ min (A - t + v) D < min A D :=
  fun hh => absurd (transfer_harm_iff.1 hh).1 (not_lt.2 h)

theorem avoidance_restores (A D t v : ℝ) : min (A - t + v + (t - v)) D = min A D := by
  rw [show A - t + v + (t - v) = A by ring]

theorem director_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

end DistributionsClean

section DistributionsVeil

variable {W : World} {C : Contract W}

theorem selfish_strips {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p d : ℝ}
    (h : Choice C l s b a a' p d) (hb : W.actor b) (hs : C.selfish s b) (hd : 0 < d) : C.act l s b ≠ a' :=
  h.takes hb hs hd

theorem liable_director_refrains {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) : C.act l s b ≠ a :=
  h.declines hb hs hg

variable {G : Finset W.Being} {lN lK lS : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {d : C.State → ι → ℝ} {slack : C.State → ℝ}

theorem noTest_not_justified_of_sharesGain (hS : Sorting v fun s i => d s i ≤ slack s)
    (hN : Alloc C G lN I base v fun _ _ => True) (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) (hSG : Contract.SharesGain C G lN lS) :
    ¬ C.Justified lN := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.all_not_justified_of_sharesGain hN hE hout ⟨s, i, hi, not_le.2 h1, h2⟩ hSG

theorem noTest_not_justified (hS : Sorting v fun s i => d s i ≤ slack s)
    (hN : Alloc C G lN I base v fun _ _ => True) (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) :
    ¬ C.Justified lN := by
  refine noTest_not_justified_of_sharesGain hS hN hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hN hE hout ⟨s, i, hi, Or.inl ⟨trivial, not_le.2 h1, h2⟩⟩).le

theorem capitalRule_not_justified_of_sharesGain {lK lS : C.Law} {d : C.State → ι → ℝ} {slack : C.State → ℝ}
    {K : ℝ} (hSo : Contract.Sorting v fun s i => d s i ≤ slack s)
    (hX : Contract.Alloc C G lK I base v fun s i => d s i ≤ slack s - K)
    (hE : Contract.Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s - K < d s i ∧ d s i ≤ slack s ∧ 0 < v s i)
    (hS : Contract.SharesGain C G lK lS) : ¬ C.Justified lK := by
  obtain ⟨s, i, hi, h1, h2, h3⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr ⟨h2, not_le.2 h1, h3⟩⟩ hS

theorem capitalRule_not_justified {K : ℝ} (hS : Sorting v fun s i => d s i ≤ slack s)
    (hX : Alloc C G lK I base v fun s i => d s i ≤ slack s - K)
    (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s - K < d s i ∧ d s i ≤ slack s ∧ 0 < v s i) (hT : Contract.Transfers C G)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lK := by
  refine capitalRule_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2, h3⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr ⟨h2, not_le.2 h1, h3⟩⟩).le

abbrev Stripping (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ) : Prop :=
  Contract.RegressiveTransfer C G lA lB m

theorem Stripping.not_justified {lA lB : C.Law} {m : ℝ} (h : Stripping C G lA lB m) (hB : lB ∈ C.feasible) :
    ¬ C.Justified lA :=
  Contract.RegressiveTransfer.not_justified h hB

variable {t val debt assets : C.State → ι → ℝ}

theorem noAvoidance_not_justified_of_sharesGain
    (hS : Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hN : Alloc C G lN I base v fun _ _ => True)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ v s i < 0)
    (hSG : Contract.SharesGain C G lN lS) : ¬ C.Justified lN := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.all_not_justified_of_sharesGain hN hE hout ⟨s, i, hi, not_not.2 h1, h2⟩ hSG

theorem noAvoidance_not_justified
    (hS : Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hN : Alloc C G lN I base v fun _ _ => True)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ v s i < 0)
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lN := by
  refine noAvoidance_not_justified_of_sharesGain hS hN hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hN hE hout ⟨s, i, hi, Or.inl ⟨trivial, not_not.2 h1, h2⟩⟩).le

theorem overAvoidance_not_justified_of_sharesGain
    (hS : Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hX : Alloc C G lK I base v fun _ _ => False)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ 0 < v s i)
    (hSG : Contract.SharesGain C G lK lS) : ¬ C.Justified lK :=
  hS.none_not_justified_of_sharesGain hX hE hout herr hSG

theorem overAvoidance_not_justified
    (hS : Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hX : Alloc C G lK I base v fun _ _ => False)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ 0 < v s i)
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lK := by
  refine overAvoidance_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩).le

end DistributionsVeil

section NonprofitsClean

noncomputable def npQuality (c σ P : ℝ) : ℝ := (1 - σ) * P / c

noncomputable def npSurplus (v c σ P : ℝ) : ℝ := v * npQuality c σ P - P

noncomputable def fpSurplus (v c P : ℝ) : ℝ := v * (P / c) - P

theorem fp_shirks {P c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) : P - c * q ≤ P - c * 0 := by
  nlinarith

theorem np_spends {c σ P : ℝ} (hc : c ≠ 0) : c * npQuality c σ P = (1 - σ) * P := by
  unfold npQuality
  field_simp

theorem np_gain_iff {v c σ P : ℝ} (hP : 0 < P) (hc : 0 < c) : 0 < npSurplus v c σ P ↔ c < v * (1 - σ) := by
  have e : npSurplus v c σ P = P / c * (v * (1 - σ) - c) := by
    unfold npSurplus npQuality
    field_simp
  rw [e, mul_pos_iff_of_pos_left (div_pos hP hc), sub_pos]

theorem fp_beats_np {v c σ P : ℝ} (hP : 0 < P) (hc : 0 < c) (hv : 0 < v) (hσ : 0 < σ) :
    npSurplus v c σ P < fpSurplus v c P := by
  unfold npSurplus fpSurplus npQuality
  have e : v * ((1 - σ) * P / c) = v * (P / c) - σ * (v * (P / c)) := by ring
  have hpos : 0 < σ * (v * (P / c)) := by positivity
  linarith

def ownCost {ι : Type*} [DecidableEq ι] (J : Finset ι) (m o : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ J, if j = i then o j else m j

theorem ownCost_eq {ι : Type*} [DecidableEq ι] {J : Finset ι} {m o : ι → ℝ} {i : ι} (hi : i ∈ J) :
    ownCost J m o i = ∑ j ∈ J, m j - m i + o i := by
  have e : ∀ j, (if j = i then o j else m j) = m j + (if j = i then o j - m j else 0) := by
    intro j
    split_ifs <;> ring
  unfold ownCost
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq' J i]
  simp only [hi, ↓reduceIte]
  ring

theorem ownership_efficient_iff {ι : Type*} [DecidableEq ι] {J : Finset ι} {m o : ι → ℝ} {i i' : ι} (hi : i ∈ J)
    (hi' : i' ∈ J) : ownCost J m o i ≤ ownCost J m o i' ↔ m i' - o i' ≤ m i - o i := by
  rw [ownCost_eq hi, ownCost_eq hi']
  constructor <;> intro h <;> linarith

theorem coop_of_highest {ι : Type*} [DecidableEq ι] {J : Finset ι} {m o : ι → ℝ} {i i' : ι} (hi : i ∈ J)
    (hi' : i' ∈ J) (ho : o i = o i') (hm : m i' ≤ m i) : ownCost J m o i ≤ ownCost J m o i' :=
  (ownership_efficient_iff hi hi').2 (by rw [ho]; linarith)

theorem hansmann_example : npSurplus 2 1 (1 / 4) 10 = 5 ∧ fpSurplus 2 1 10 = 10 := by
  unfold npSurplus fpSurplus npQuality
  norm_num

end NonprofitsClean

section NonprofitsVeil

variable {W : World} {C : Contract W}

theorem selfish_shirks {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p c q : ℝ}
    (h : Choice C l s b a a' p (c * q)) (hb : W.actor b) (hs : C.selfish s b) (hcq : 0 < c * q) :
    C.act l s b ≠ a' :=
  h.takes hb hs hcq

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {unver : C.State → ι → Prop}

theorem nonprofitBan_not_justified_of_sharesGain {unver : C.State → ι → Prop} (hSo : Contract.Sorting v unver)
    (hX : Contract.Alloc C G lX I base v fun _ _ => False) (hE : Contract.Alloc C G lE I base v unver)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, unver s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.none_not_justified_of_sharesGain hX hE hout herr hS

theorem nonprofitBan_not_justified (hS : Sorting v unver) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v unver) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, unver s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine nonprofitBan_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩).le

theorem nonprofitMandate_not_justified_of_sharesGain {unver : C.State → ι → Prop} (hSo : Contract.Sorting v unver)
    (hX : Contract.Alloc C G lX I base v fun _ _ => True) (hE : Contract.Alloc C G lE I base v unver)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ unver s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.all_not_justified_of_sharesGain hX hE hout herr hS

theorem nonprofitMandate_not_justified (hS : Sorting v unver) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v unver) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ unver s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine nonprofitMandate_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩).le

variable {cheaper : C.State → ι → Prop}

theorem investorOnly_not_justified_of_sharesGain {cheaper : C.State → ι → Prop} (hSo : Contract.Sorting v cheaper)
    (hX : Contract.Alloc C G lX I base v fun _ _ => False) (hE : Contract.Alloc C G lE I base v cheaper)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, cheaper s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.none_not_justified_of_sharesGain hX hE hout herr hS

theorem investorOnly_not_justified (hS : Sorting v cheaper) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v cheaper) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, cheaper s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine investorOnly_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩).le

end NonprofitsVeil

section Unbacked

theorem attachment_exists (W : World) : ∃ f : W.Entity → W.Being, ∀ e, f e ∈ W.members e :=
  ⟨fun e => (W.entity_backed e).some, fun e => (W.entity_backed e).some_mem⟩

theorem no_memberless (W : World) (e : W.Entity) : W.members e ≠ ∅ :=
  (W.entity_backed e).ne_empty

variable {X : Type*} {c q : X → ℝ} {h : ℝ}

theorem unattached_more_risk (hh : 0 < h) {xA xs : X} (hxA : Minimizes c xA) (hs : EfficientCare c q h xs) :
    q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hh (by rw [Corporations.assetless_subsidiary hh.le]; exact hxA) hs

theorem attached_efficient_iff {x : X} : Minimizes (fun y => c y + q y * h) x ↔ EfficientCare c q h x :=
  Corporations.mandatoryInsurance_iff

end Unbacked

section UnbackedVeil

variable {W : World} {C : Contract W} {G : Finset W.Being} {base : W.Being → ℝ}

theorem unattachedProgram_not_justified {X : Type*} {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : EfficientCare c q h xs) (hne : ¬ EfficientCare c q h xA) {lL lM : C.Law}
    (hR : Corporations.Reciprocal C G lL base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lM base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lL s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lM ∈ C.feasible) : C.Superior lM lL ∧ ¬ C.Justified lL :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

theorem founder_not_owner {lO lK : C.Law} {o b : W.Being} (h : Contract.HarmInBadHands C lO lK o b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lO :=
  Lineages.ownership_rejected h hK

end UnbackedVeil

section CodeterminationClean

variable {A : Type*}

theorem equal_weights_efficient (RO RW : A → ℝ) {w : ℝ} (hw : 0 < w) (a : A) :
    Maximizes (fun b => w * RO b + w * RW b) a ↔ Maximizes (fun b => RO b + RW b) a := by
  unfold Maximizes
  refine forall_congr' fun b => ?_
  dsimp only
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_iff_of_pos_left hw

theorem weights_efficient_iff {wO wW : ℝ} (hO : 0 < wO) (hW : 0 < wW) :
    (∀ (RO RW : Bool → ℝ) (a : Bool), Maximizes (fun b => wO * RO b + wW * RW b) a →
      Maximizes (fun b => RO b + RW b) a) ↔ wO = wW := by
  constructor
  · intro H
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e : wW * (wO / wW) = wO := by field_simp
      have key := H (fun b => if b then 1 else 0) (fun b => if b then 0 else wO / wW) false (fun b => by
        cases b <;> simp [e])
      have h1 := key true
      simp at h1
      have h2 : wO / wW < 1 := (div_lt_one hW).2 hlt
      linarith
    · have e : wO * (wW / wO) = wW := by field_simp
      have key := H (fun b => if b then 0 else wW / wO) (fun b => if b then 1 else 0) false (fun b => by
        cases b <;> simp [e])
      have h1 := key true
      simp at h1
      have h2 : wW / wO < 1 := (div_lt_one hO).2 hgt
      linarith
  · rintro rfl RO RW a h
    exact (equal_weights_efficient RO RW hO a).1 h

theorem owner_control_can_waste :
    Maximizes (fun b : Bool => if b then (1 : ℝ) else 0) true ∧
      ¬ Maximizes (fun b : Bool => (if b then (1 : ℝ) else 0) + (if b then 0 else 5)) true := by
  refine ⟨fun b => by cases b <;> norm_num, fun h => ?_⟩
  have := h false
  norm_num at this

theorem contract_protection_efficient (RO : A → ℝ) {F θ w : ℝ} (hθ : 0 < θ) (a : A) :
    Maximizes (fun b => w + θ * RO b) a ↔ Maximizes (fun b => RO b + F) a := by
  rw [Corporations.owner_control_efficient F RO hθ a]
  unfold Maximizes
  exact forall_congr' fun b => by dsimp only; rw [add_comm F, add_comm F]

theorem owners_disagree : ∃ R s₁ s₂ : Bool → ℝ,
    R false + s₁ false < R true + s₁ true ∧ R true + s₂ true < R false + s₂ false :=
  ⟨fun _ => 0, fun b => if b then 1 else 0, fun b => if b then 0 else 1, by norm_num, by norm_num⟩

end CodeterminationClean

section CodeterminationVeil

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {passes : C.State → ι → Prop}

theorem codeterminationMandate_not_justified_of_sharesGain {passes : C.State → ι → Prop}
    (hSo : Contract.Sorting v passes) (hX : Contract.Alloc C G lX I base v fun _ _ => True)
    (hE : Contract.Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.all_not_justified_of_sharesGain hX hE hout herr hS

theorem codeterminationMandate_not_justified (hS : Sorting v passes) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine codeterminationMandate_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩).le

theorem codeterminationBan_not_justified_of_sharesGain (hS : Sorting v passes)
    (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, passes s i ∧ 0 < v s i) (hSG : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hS.none_not_justified_of_sharesGain hX hE hout herr hSG

theorem codeterminationBan_not_justified (hS : Sorting v passes) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, passes s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  refine codeterminationBan_not_justified_of_sharesGain hS hX hE hout herr (hT.sharesGain hf ?_)
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact (hS.waste hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩).le

end CodeterminationVeil

namespace Models

open Insolvency.Models (B mk3u mkT mkT_transfers mkT_zero_feasible mk3u_badMinority TLaw)
open Securities.Models (gated_pos gated_neg)

noncomputable def vS : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 3 else if s = 1 then -3 else 0

def okS : Fin 3 → Unit → Prop := fun s _ => s ≠ 1

theorem sorting_S : Sorting vS okS := by
  refine ⟨fun s i h => ?_, fun s i h => ?_⟩
  · have h' : s ≠ 1 := h
    fin_cases s <;> simp_all [vS]
  · have h' : s = 1 := not_not.1 h
    subst h'
    norm_num [vS]

noncomputable def baseS1 : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 13 else 10
  | false, s, b => if s = 0 ∧ b = 0 then 13 else if s = 1 ∧ b = 0 then 7 else 10

theorem sorting_lets_through :
    Sorting vS okS ∧
    Alloc (mkT baseS1) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS (fun _ _ => True) ∧
    Alloc (mkT baseS1) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS ∧
    Contract.Transfers (mkT baseS1) Finset.univ ∧ ¬ (mkT baseS1).Justified (false, 0) ∧
    BadMinority (mkT baseS1) := by
  have hX : Alloc (mkT baseS1) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS
      (fun _ _ => True) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS1 false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated True (vS s i)
    fin_cases s <;> simp +decide [baseS1, vS, gated, Fin.sum_univ_three] <;> norm_num
  have hE : Alloc (mkT baseS1) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS1 true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (okS s i) (vS s i)
    fin_cases s <;> simp +decide [baseS1, vS, okS, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨sorting_S, hX, hE, mkT_transfers baseS1, ?_, mk3u_badMinority⟩
  exact sorting_S.all_not_justified hX hE (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨1, (), Finset.mem_univ _, fun h => h rfl, by norm_num [vS]⟩ (mkT_transfers baseS1)
    (mkT_zero_feasible baseS1 true)

noncomputable def baseS2 : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 13 else 10
  | false, _, _ => 10

theorem sorting_stops :
    Alloc (mkT baseS2) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS (fun _ _ => False) ∧
    Alloc (mkT baseS2) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS ∧
    Contract.Transfers (mkT baseS2) Finset.univ ∧ ¬ (mkT baseS2).Justified (false, 0) ∧
    BadMinority (mkT baseS2) := by
  have hX : Alloc (mkT baseS2) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS
      (fun _ _ => False) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS2 false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated False (vS s i)
    simp [baseS2, gated]
    norm_num
  have hE : Alloc (mkT baseS2) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS2 true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (okS s i) (vS s i)
    fin_cases s <;> simp +decide [baseS2, vS, okS, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨hX, hE, mkT_transfers baseS2, ?_, mk3u_badMinority⟩
  exact sorting_S.none_not_justified hX hE (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨0, (), Finset.mem_univ _, show (0 : Fin 3) ≠ 1 by decide, by norm_num [vS]⟩ (mkT_transfers baseS2)
    (mkT_zero_feasible baseS2 true)

noncomputable def wMN : Fin 3 → Fin 3 → B → ℝ := fun l s b =>
  if b = 0 then (if l = 2 then 6 else if l = 0 then (if s = 0 then 6 else 4) else (if s = 0 then 4 else 6)) else 5

noncomputable abbrev cMN : Contract Finance.Models.world := mk3u (Fin 3) Set.univ wMN

theorem menu_consistent : Menu cMN 0 1 2 ∧ ¬ cMN.Justified 0 ∧ ¬ cMN.Justified 1 ∧ BadMinority cMN := by
  have hM : Menu cMN 0 1 2 := by
    refine ⟨fun s b => ?_, fun s b => ?_⟩
    · show wMN 0 s b ≤ wMN 2 s b
      fin_cases s <;> fin_cases b <;> norm_num [wMN]
    · show wMN 1 s b ≤ wMN 2 s b
      fin_cases s <;> fin_cases b <;> norm_num [wMN]
  refine ⟨hM, hM.not_justified_left ⟨1, 0, ?_⟩ (Set.mem_univ _), hM.not_justified_right ⟨0, 0, ?_⟩ (Set.mem_univ _),
    mk3u_badMinority⟩
  · show wMN 0 1 0 < wMN 2 1 0
    norm_num [wMN]
  · show wMN 1 0 0 < wMN 2 0 0
    norm_num [wMN]

noncomputable def wMN0 : Fin 3 → Fin 3 → B → ℝ := fun l _ b =>
  if l = 2 then (if b = 0 then 7 else if b = 1 then 3 else 5) else 5

noncomputable abbrev cMN0 : Contract Finance.Models.world := mk3u (Fin 3) Set.univ wMN0

theorem menu_needed : ¬ Menu cMN0 0 1 2 ∧ cMN0.Justified 0 ∧ BadMinority cMN0 := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · have := h.geA 0 1
    change wMN0 0 0 1 ≤ wMN0 2 0 1 at this
    norm_num [wMN0] at this
  · fin_cases l'
    · exact Contract.superior_irrefl _
    · exact Contract.not_superior_of_le fun s b => by
        show wMN0 1 s b ≤ wMN0 0 s b
        norm_num [wMN0]
    · refine Contract.not_superior_of_floor (t := 5) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (5 : ℝ) ≤ wMN0 0 s b
        norm_num [wMN0]
      · show wMN0 2 0 1 < 5
        norm_num [wMN0]

end Models

@[deprecated (since := "2026-12-11")] alias Sorting := Contract.Sorting
@[deprecated (since := "2026-12-11")] alias Sorting.waste := Contract.Sorting.waste
@[deprecated (since := "2026-12-11")] alias Sorting.not_justified := Contract.Sorting.not_justified
@[deprecated (since := "2026-12-11")] alias Sorting.not_superior := Contract.Sorting.not_superior
@[deprecated (since := "2026-12-11")] alias Sorting.all_not_justified := Contract.Sorting.all_not_justified
@[deprecated (since := "2026-12-11")] alias Sorting.none_not_justified := Contract.Sorting.none_not_justified

end Lex.CorporationsII
