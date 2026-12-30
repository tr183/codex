import Lex.BareExchange
import Lex.BareAnyTwo
import Lex.Torts
import Lex.Corporations
import Lex.SmallTable

namespace Lex.BareTorts

open Finset Contract BareExchange

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

def Ordered (C : Contract W) (G : Finset W.Being) (l : C.Law) (M : W.Being → ℝ) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, mean C l a < M a → M b < mean C l b → mean C l a ≤ M b ∧ M a ≤ mean C l b

theorem ordered_alike {M : W.Being → ℝ} {m : ℝ} (h : ∀ b ∈ G, M b = m) : Ordered C G l M := fun a ha b hb h1 h2 => by
  rw [h a ha] at h1 ⊢; rw [h b hb] at h2 ⊢; exact ⟨h1.le, h2.le⟩

theorem ordered_of_le {M : W.Being → ℝ} (h : ∀ b ∈ G, mean C l b ≤ M b) : Ordered C G l M :=
  fun _ _ b hb _ h2 => absurd h2 (not_lt.2 (h b hb))

theorem dearer_superior {base : W.Being → ℝ} {k : C.State → ℝ} {k' : ℝ} (hG : G.Nonempty)
    (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b - k') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - k s))
    (hk : ∑ s ∈ C.states, C.prob s * k' < ∑ s ∈ C.states, C.prob s * k s) (ho : Ordered C G l fun b => base b - k') :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hne : C.states.Nonempty := by
    rcases C.states.eq_empty_or_nonempty with h | h
    · simp [h] at hk
    · exact h
  have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  have hlt : ∑ b ∈ G, C.chance b * mean C l b < ∑ b ∈ G, C.chance b * (base b - k') := by
    refine lt_of_mul_lt_mul_right ?_ hP.le
    have e1 : (∑ b ∈ G, C.chance b * mean C l b) * Contract.mass C = ∑ b ∈ G, C.chance b * C.expWelfare l b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, mean_mul hne]; rfl
    have e2 : (∑ b ∈ G, C.chance b * (base b - k')) * Contract.mass C =
        ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - k') := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, Contract.mass]; ring
    rw [e1, e2]
    refine hT.trans_lt (Finset.sum_lt_sum_of_nonempty hG fun b _ => mul_lt_mul_of_pos_left ?_ (C.chance_pos b))
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  exact BareExchange.insured_superior (M := fun b => base b - k') hne hI hout ho hlt.le (Or.inl hlt)

theorem cheaper_care_superior {A : Type*} {cost : A → ℝ} {x : C.State → A} {xs : A} (hs : Minimizes cost xs) {s0 : C.State}
    (hne : ¬ Minimizes cost (x s0)) {base : W.Being → ℝ} (hG : G.Nonempty)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - cost (x s)))
    (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b - cost xs) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (ho : Ordered C G l fun b => base b - cost xs) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine dearer_superior hG hI hout hT ?_ ho
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hs _) (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ((hs y).trans_lt (not_le.1 hy)) (C.prob_pos s0)⟩

theorem cheaper_care_alike {A : Type*} {cost : A → ℝ} {x : C.State → A} {xs : A} (hs : Minimizes cost xs) {s0 : C.State}
    (hne : ¬ Minimizes cost (x s0)) {β : ℝ} (hG : G.Nonempty)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (β - cost (x s)))
    (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = β - cost xs) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  cheaper_care_superior (base := fun _ => β) hs hne hG hT hI hout (ordered_alike fun _ _ => rfl)

theorem activity_superior {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE) (hsN : 0 ≤ sN)
    (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN) (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a)
    (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b) {base : W.Being → ℝ} (hG : G.Nonempty) (hst : C.states.Nonempty)
    (hT : ∑ x ∈ G, C.chance x * C.expWelfare l x ≤
      ∑ x ∈ G, C.chance x * ∑ s ∈ C.states, C.prob s * (base x - -(u sN - sN * b)))
    (hI : ∀ s, ∀ x ∈ G, C.welfare l' s x = base x - -(u sE - sE * b))
    (hout : ∀ s x, x ∉ G → C.welfare l s x ≤ C.welfare l' s x) (ho : Ordered C G l fun x => base x - -(u sE - sE * b)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hlt := (Torts.activity_strict hab hsE hsN huE huN hN hE).2
  exact dearer_superior (k := fun _ => -(u sN - sN * b)) hG hI hout hT
    (Finset.sum_lt_sum_of_nonempty hst fun s _ => mul_lt_mul_of_pos_left (by linarith) (C.prob_pos s)) ho

theorem careless_rule_not_justified {X : Type*} {cost priv : X → ℝ} {i : W.Being} (hi : W.actor i) {care : C.Action → X}
    (hcare : Function.Surjective care) {r : C.State → ℝ} (hpay : ∀ s a, C.payoffIf l s i a = r s - priv (care a))
    (hbad : ∀ x, Minimizes priv x → ¬ Minimizes cost x) {xs : X} (hs : Minimizes cost xs) {base : W.Being → ℝ}
    (hG : G.Nonempty)
    (hT : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤
      ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - cost (care (C.act l s i))))
    (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b - cost xs) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (ho : Ordered C G l fun b => base b - cost xs) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hi
  exact cheaper_care_superior (x := fun s => care (C.act l s i)) hs
    (hbad _ (Torts.care_minimizes hi hs0 hcare (hpay s0))) hG hT hI hout ho

theorem care_alone_bad {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, Torts.socialCost c π h y < Torts.socialCost c π h ⊥) :
    ∀ x, Minimizes c x → ¬ Minimizes (Torts.socialCost c π h) x := fun _ hx => Torts.none_inefficient hc hpays hx

theorem capped_bad {X : Type*} {c q : X → ℝ} {h A : ℝ} {y : X}
    (hy : ∀ x, Minimizes (Corporations.socialCost c q h) x → Corporations.cappedCost c q h A y < Corporations.cappedCost c q h A x) :
    ∀ x, Minimizes (Corporations.cappedCost c q h A) x → ¬ Minimizes (Corporations.socialCost c q h) x :=
  fun x hx hm => absurd (hx y) (not_le.2 (hy x hm))

theorem uninsured_alike_iff {m : ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = m)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    C.Superior l' l ↔ ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ m * (Contract.mass C * ∑ b ∈ G, C.chance b) ∧
      ∃ s, ∃ b ∈ G, C.welfare l s b ≠ m := insured_alike_superior_iff hI hout

theorem uninsured_superior {M : W.Being → ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = M b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (ho : Ordered C G l M)
    (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b) {s s' : C.State} {b : W.Being} (hb : b ∈ G)
    (hvar : C.welfare l s b ≠ C.welfare l s' b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine BareExchange.insured_superior ⟨s, C.mem_states s⟩ hI hout ho hm (Or.inr (Or.inl ?_))
  by_contra hn
  push Not at hn
  exact hvar ((hn s b hb).trans (hn s' b hb).symm)

theorem reciprocal_total {base : W.Being → ℝ} {k : C.State → ℝ} (hR : Torts.Reciprocal C G l base k) :
    ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - k s) :=
  Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hR.mean b hb).le (C.chance_pos b).le

theorem reciprocal_ordered {base : W.Being → ℝ} {k : C.State → ℝ} {k' : ℝ} (hR : Torts.Reciprocal C G l base k)
    (hne : C.states.Nonempty) (hk : ∀ s, k' ≤ k s) : Ordered C G l fun b => base b - k' :=
  ordered_of_le fun _ hb => hR.mean_le hk hb hne

theorem exposure_total {base : W.Being → ℝ} {K : ℝ} (hR : Corporations.Reciprocal C G l base K) :
    ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * (base b - K) :=
  reciprocal_total (k := fun _ => K) ⟨hR.mean⟩

theorem exposure_ordered {base : W.Being → ℝ} {K K' : ℝ} (hR : Corporations.Reciprocal C G l base K)
    (hne : C.states.Nonempty) (hk : K' ≤ K) : Ordered C G l fun b => base b - K' :=
  reciprocal_ordered (k := fun _ => K) ⟨hR.mean⟩ hne fun _ => hk

theorem compensation_borne {k : W.Being} {R : Finset W.Being} {y d : ℝ} (hC : Torts.Compensation C l l' k R y d) :
    BareAnyTwo.Borne (C := C) (C.welfare l') (C.welfare l) := by
  intro s b s' b' h1 h2
  have hb : b ∈ R := by
    by_contra hb
    by_cases hk : b = k
    · subst hk; rw [hC.payer, hC.payer'] at h1; linarith [hC.pays]
    · rw [hC.outside s b hk hb] at h1; exact lt_irrefl _ h1
  have hb' : b' = k := by
    by_contra hk
    by_cases hR : b' ∈ R
    · exact absurd (hC.gain s' b' hR) (not_le.2 h2)
    · rw [hC.outside s' b' hk hR] at h2; exact lt_irrefl _ h2
  subst hb'
  have ho := hC.order s b hb
  rw [hC.payer, hC.payer']
  exact ⟨h1.le.trans ho, by linarith [hC.pays]⟩

theorem compensation_outside [DecidableEq W.Being] {k : W.Being} {R : Finset W.Being} {y d : ℝ}
    (hC : Torts.Compensation C l l' k R y d) : ∀ s b, b ∉ insert k R → C.welfare l' s b = C.welfare l s b := fun s b hb => by
  rw [Finset.mem_insert, not_or] at hb
  exact hC.outside s b hb.1 hb.2

section Examples

open SmallTable

noncomputable def wT : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  if l then (if b = 0 ∨ b = 1 then 19 / 2 else 0) else if b = 0 then 10 else if b = 1 then (if s = 0 then 4 else 10) else 0

theorem numbers : (mk wT).Superior true false ∧ ¬ (mk wT).Justified false ∧
    ¬ ∃ base : Fin 5 → ℝ, ∃ k : Fin 3 → ℝ, base 0 = base 1 ∧ Torts.Reciprocal (mk wT) {0, 1} false base k := by
  have h := cheaper_care_alike (C := mk wT) (G := ({0, 1} : Finset (Fin 5))) (l := false) (l' := true)
    (cost := fun a : Bool => if a then (1 / 2 : ℝ) else 1) (x := fun _ => false) (xs := true) (β := 10)
    (fun a => by cases a <;> norm_num) (s0 := (0 : Fin 3)) (fun h => by have := h true; norm_num at this) ⟨0, by simp⟩
    (by
      change ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) * wT false s b ≤
        ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) * (10 - 1)
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp [wT, Fin.sum_univ_three]
      norm_num)
    (fun s b hb => by
      change wT true s b = _
      have : b = 0 ∨ b = 1 := by simpa using hb
      simp only [wT, this, ite_true]
      norm_num)
    (fun s b hb => by
      change wT false s b ≤ wT true s b
      have : ¬ (b = 0 ∨ b = 1) := by simpa using hb
      have h0 : b ≠ 0 := fun e => this (Or.inl e)
      have h1 : b ≠ 1 := fun e => this (Or.inr e)
      simp [wT, h0, h1])
  refine ⟨h.1, h.2 trivial, ?_⟩
  rintro ⟨base, k, hb, hR⟩
  have e0 := hR.mean 0 (by simp)
  have e1 := hR.mean 1 (by simp)
  change ∑ s : Fin 3, (1 : ℝ) * wT false s 0 = ∑ s : Fin 3, (1 : ℝ) * (base 0 - k s) at e0
  change ∑ s : Fin 3, (1 : ℝ) * wT false s 1 = ∑ s : Fin 3, (1 : ℝ) * (base 1 - k s) at e1
  rw [hb] at e0
  simp [wT, Fin.sum_univ_three] at e0 e1
  linarith

end Examples

end Lex.BareTorts
