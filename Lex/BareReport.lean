import Lex.BareLastDay

namespace Lex.BareReport

open Finset Filter FiniteLots BareDoubt BareLastDay

section Cells

variable {S K Act : Type*} [Fintype S] [Fintype K] [DecidableEq K] [Fintype Act] [Nonempty Act] {p : S → ℝ} {ρ : S → K}
  {u : Act → S → ℝ}

noncomputable def cell (p : S → ℝ) (ρ : S → K) (u : Act → S → ℝ) (k : K) (a : Act) : ℝ :=
  ∑ s, if ρ s = k then p s * u a s else 0

noncomputable def plan (p : S → ℝ) (ρ : S → K) (u : Act → S → ℝ) (f : K → Act) : ℝ := ∑ s, p s * u (f (ρ s)) s

noncomputable def fixed (p : S → ℝ) (u : Act → S → ℝ) (a : Act) : ℝ := ∑ s, p s * u a s

noncomputable def told (p : S → ℝ) (ρ : S → K) (u : Act → S → ℝ) : ℝ := ∑ k, univ.sup' univ_nonempty (cell p ρ u k)

noncomputable def perfect (p : S → ℝ) (u : Act → S → ℝ) : ℝ := ∑ s, p s * univ.sup' univ_nonempty fun a => u a s

theorem sum_cells (g : K → S → ℝ) : ∑ k, ∑ s, (if ρ s = k then g k s else 0) = ∑ s, g (ρ s) s := by
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_ite_eq]; simp

omit [Fintype Act] [Nonempty Act] in
theorem plan_eq (f : K → Act) : plan p ρ u f = ∑ k, cell p ρ u k (f k) :=
  (sum_cells fun k s => p s * u (f k) s).symm

theorem best_plan : (∀ f, plan p ρ u f ≤ told p ρ u) ∧ ∃ f, plan p ρ u f = told p ρ u := by
  constructor
  · intro f
    rw [plan_eq]
    exact sum_le_sum fun k _ => le_sup' (cell p ρ u k) (mem_univ (f k))
  · choose f hf using fun k => exists_mem_eq_sup' univ_nonempty (cell p ρ u k)
    exact ⟨f, by rw [plan_eq]; exact sum_congr rfl fun k _ => (hf k).2.symm⟩

theorem fixed_le_told (a : Act) : fixed p u a ≤ told p ρ u := best_plan.1 fun _ => a

omit [Fintype K] [DecidableEq K] in
theorem plan_le_perfect (hp : ∀ s, 0 ≤ p s) (f : K → Act) : plan p ρ u f ≤ perfect p u :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_sup' (fun a => u a s) (mem_univ _)) (hp s)

theorem le_perfect (hp : ∀ s, 0 ≤ p s) : told p ρ u ≤ perfect p u := by
  obtain ⟨-, f, hf⟩ := best_plan (p := p) (ρ := ρ) (u := u)
  exact hf ▸ plan_le_perfect hp f

theorem perfect_iff (hp : ∀ s, 0 ≤ p s) : told p ρ u = perfect p u ↔
    ∀ k, ∃ a, ∀ s, ρ s = k → 0 < p s → ∀ a', u a' s ≤ u a s := by
  constructor
  · intro h k
    obtain ⟨-, f, hf⟩ := best_plan (p := p) (ρ := ρ) (u := u)
    refine ⟨f k, fun s hs h0 a' => ?_⟩
    have h1 := (sum_eq_sum_iff_of_le fun s _ => mul_le_mul_of_nonneg_left
      (le_sup' (fun a => u a s) (mem_univ (f (ρ s)))) (hp s)).1 (hf.trans h) s (mem_univ s)
    have h2 := mul_left_cancel₀ h0.ne' h1
    rw [← hs, h2]
    exact le_sup' (fun a => u a s) (mem_univ a')
  · intro h
    choose f hf using h
    refine le_antisymm (le_perfect hp) ?_
    refine le_trans (sum_le_sum fun s _ => ?_) (best_plan.1 f)
    rcases (hp s).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (sup'_le _ _ fun a' _ => hf (ρ s) s rfl h0 a') h0.le

theorem worth_iff (c : ℝ) : (∃ f, ∀ a, fixed p u a ≤ plan p ρ u f - c) ↔
    c ≤ told p ρ u - univ.sup' univ_nonempty (fixed p u) := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 : univ.sup' univ_nonempty (fixed p u) ≤ plan p ρ u f - c := sup'_le _ _ fun a _ => hf a
    linarith [(best_plan (p := p) (ρ := ρ) (u := u)).1 f]
  · intro h
    obtain ⟨-, f, hf⟩ := best_plan (p := p) (ρ := ρ) (u := u)
    exact ⟨f, fun a => by rw [hf]; linarith [le_sup' (fixed p u) (mem_univ a)]⟩

theorem worth_after_iff (u' : Act → S → ℝ) : (∃ f, ∀ a, fixed p u a ≤ plan p ρ u' f) ↔
    univ.sup' univ_nonempty (fixed p u) ≤ told p ρ u' := by
  constructor
  · rintro ⟨f, hf⟩
    exact (sup'_le _ _ fun a _ => hf a).trans (best_plan.1 f)
  · intro h
    obtain ⟨-, f, hf⟩ := best_plan (p := p) (ρ := ρ) (u := u')
    exact ⟨f, fun a => (le_sup' (fixed p u) (mem_univ a)).trans (h.trans hf.ge)⟩

noncomputable def sureOrRisky (a : Option Bool) (s : Bool) : ℝ := a.elim 5 fun b => if b = s then 8 else 0

theorem cost_on_welfare : let p : Bool → ℝ := fun _ => 1 / 2
    (¬ ∃ f, ∀ a, fixed p (fun a s => min (sureOrRisky a s) 5) a ≤
      plan p id (fun a s => min (sureOrRisky a s) 5) f - 2) ∧
      ∃ f, ∀ a, fixed p (fun a s => min (sureOrRisky a s) 5) a ≤ plan p id (fun a s => min (sureOrRisky a s - 2) 5) f := by
  intro p
  constructor
  · rintro ⟨f, hf⟩
    have h1 := hf none
    have h2 : plan p id (fun a s => min (sureOrRisky a s) 5) f ≤ ∑ _s : Bool, 1 / 2 * 5 :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have h3 : fixed p (fun a s => min (sureOrRisky a s) 5) none = 5 := by
      simp [fixed, p, sureOrRisky]
    rw [h3] at h1
    norm_num at h2
    linarith
  · refine ⟨fun s => some s, fun a => ?_⟩
    have h1 : plan p id (fun a s => min (sureOrRisky a s - 2) 5) (fun s => some s) = 5 := by
      simp [plan, p, sureOrRisky]; norm_num
    rw [h1]
    have h2 : fixed p (fun a s => min (sureOrRisky a s) 5) a ≤ ∑ _s : Bool, 1 / 2 * 5 :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    norm_num at h2
    exact h2

theorem overpay : let p : Bool → ℝ := fun _ => 1 / 2; let u : Bool → Bool → ℝ := fun a s => if a = s then 4 else 0
    perfect p u - univ.sup' univ_nonempty (fixed p u) = 2 ∧ told p id u - univ.sup' univ_nonempty (fixed p u) = 2 ∧
      told p (fun _ => ()) u - univ.sup' univ_nonempty (fixed p u) = 0 := by
  have hs : ∀ g : Bool → ℝ, univ.sup' univ_nonempty g = max (g true) (g false) := fun g => by
    apply le_antisymm
    · exact sup'_le _ _ fun b _ => by cases b; exacts [le_max_right _ _, le_max_left _ _]
    · exact max_le (le_sup' g (mem_univ _)) (le_sup' g (mem_univ _))
  refine ⟨?_, ?_, ?_⟩ <;> simp [perfect, told, fixed, cell] <;> norm_num

end Cells

section Day

variable {J κ : Type*} [Fintype J] [Fintype κ] {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ}
  {p : Θ → C.State → ℝ} {l l' : C.Law} {D : ℕ} {Q : Finset W.Being} {e : ℕ → J × κ → W.Being} {wt : J → κ → ℝ}
  {lev : Bool → Bool → J → κ → ℝ} {real after : C.State → J → Bool} {ban : J → Bool}

theorem each_shown (hshow : ∀ s j, after s j = ban j ∨ after s j = real s j) (q : C.State → ℝ) (t : ℝ) :
    each C q (fun k : J × κ => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
      (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z t) =
      ∑ s ∈ C.states, q s * ∑ j, (if after s j = ban j then 0 else cost wt lev j (real s j) t) := by
  rw [each_eq]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold turn
  rcases hshow s j with h | h
  · simp [h]
  · by_cases hb : after s j = ban j
    · simp [hb]
    · simp [h, h ▸ hb]

theorem last_day_report_iff (h : LastDay C l' l D Q e wt lev real after ban)
    (hshow : ∀ s j, after s j = ban j ∨ after s j = real s j) (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {z : ℝ}
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hhurt : ∀ j r t, z < t → 0 < cost wt lev j r t) (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b) :
    AdmittedPriors.Beats C A p l' l ↔ ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ j, after s j ≠ ban j := by
  have hpos : ∀ θ ∈ A, (∃ s, 0 < p θ s ∧ ∃ j, after s j ≠ ban j) → ∀ t, z < t →
      0 < each C (p θ) (fun k : J × κ => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
        (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun x => min x t) := by
    rintro θ hθ ⟨s, hs, j, hj⟩ t ht
    rw [each_shown hshow]
    refine sum_pos' (fun s _ => mul_nonneg (hp θ hθ s) (sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, hright _ _ _]))
      ⟨s, C.mem_states s, mul_pos hs (sum_pos' (fun j _ => by split_ifs; exacts [le_rfl, hright _ _ _])
        ⟨j, mem_univ j, ?_⟩)⟩
    rw [ite_eq_right hj]
    exact hhurt j _ t ht
  constructor
  · intro hB θ hθ
    by_contra hno
    push Not at hno
    have hw := (weak_repeats_iff h (p θ)).2 (((beats_repeats_iff h).1 hB).1 θ hθ)
    obtain ⟨T, h1, h2⟩ := (hw.and (eventually_long h)).exists
    have h3 := h2 (p θ) id
    have h0 : each C (p θ) (fun k : J × κ => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
        (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) id = 0 := sum_eq_zero fun k _ => by
      rcases (hp θ hθ k.1).eq_or_lt with h4 | h4
      · simp only [← h4, zero_mul]
      · simp only [hno k.1 h4 k.2.1, sub_self, mul_zero]
    rw [h0, mul_zero, zero_add] at h3
    have h4 := once_neg (hp θ hθ) (hp1 θ hθ) (fun s b hb => (hpay s b hb).2) hcost
    have h5 := h1 id chooser_id
    linarith
  · intro hw
    refine (beats_repeats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
    · rcases le_or_gt t z with ht | ht
      · have h0 : 0 ≤ each C (p θ) (fun k : J × κ => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
            (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun x => min x t) := by
          rw [each_shown hshow]
          exact sum_nonneg fun s _ => mul_nonneg (hp θ hθ s)
            (sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, hright _ _ _])
        exact h0.lt_or_eq.imp_right fun h0 => ⟨h0.symm, (once_nil ht hpay).ge⟩
      · exact Or.inl (hpos θ hθ (hw θ hθ) t ht)
    · obtain ⟨θ, hθ⟩ := hA
      exact ⟨θ, hθ, z + 1, Or.inl (hpos θ hθ (hw θ hθ) _ (by linarith))⟩

theorem silent_report (h : LastDay C l' l D Q e wt lev real after ban)
    (hshow : ∀ s j, after s j = ban j ∨ after s j = real s j) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hp1 : ∀ θ ∈ A, ∃ s, 0 < p θ s) (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {z : ℝ}
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hhurt : ∀ j r t, z < t → 0 < cost wt lev j r t) (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b)
    {θ : Θ} (hθ : θ ∈ A) (hno : ∀ s, 0 < p θ s → ∀ j, after s j = ban j) : ¬ AdmittedPriors.Beats C A p l' l := fun hB => by
  obtain ⟨s, hs, j, hj⟩ := (last_day_report_iff h hshow ⟨θ, hθ⟩ hp hp1 hright hpay hhurt hcost).1 hB θ hθ
  exact hj (hno s hs j)

theorem two_places_report (h : LastDay C l' l D Q e wt lev real after ban)
    (hshow : ∀ s j, after s j = ban j ∨ after s j = real s j) (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {z : ℝ}
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hhurt : ∀ j r t, z < t → 0 < cost wt lev j r t) (hcost : ∃ b ∈ Q, ∀ s, C.welfare l' s b < C.welfare l s b)
    {j j' : J} (hj : ban j ≠ ban j') (hs : ∀ s, real s j = real s j')
    (htell : ∀ θ ∈ A, ∃ s, 0 < p θ s ∧ after s j = real s j ∧ after s j' = real s j') :
    AdmittedPriors.Beats C A p l' l := by
  refine (last_day_report_iff h hshow hA hp (fun θ hθ => (htell θ hθ).imp fun s h => h.1) hright hpay hhurt hcost).2
    fun θ hθ => ?_
  obtain ⟨s, h0, h1, h2⟩ := htell θ hθ
  refine ⟨s, h0, ?_⟩
  by_contra hno
  push Not at hno
  exact hj ((hno j).symm.trans (h1.trans ((hs s).trans (h2.symm.trans (hno j')))))

noncomputable def netR (C : Contract W) (real after : C.State → J → Bool) (ban : J → Bool) (q : C.State → ℝ) (j : J)
    (r : Bool) : ℝ := ∑ s ∈ C.states, if real s j = r then q s * turn (ban j) r (after s j) else 0

theorem each_net (q : C.State → ℝ) (t : ℝ) : each C q (fun k : J × κ => wt k.1 k.2)
    (fun s k => lev (after s k.1) (real s k.1) k.1 k.2) (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z t) =
      ∑ j, ∑ r : Bool, netR C real after ban q j r * cost wt lev j r t := by
  rw [each_eq]
  simp only [mul_sum, netR, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  rcases real s j <;> simp [mul_assoc]

theorem report_net_beats (h : LastDay C l' l D Q e wt lev real after ban) (hA : A.Nonempty)
    (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {z : ℝ}
    (hpay : ∀ s, ∀ b ∈ Q, z ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b)
    (hhurt : ∀ j r t, z < t → 0 < cost wt lev j r t)
    (hnet : ∀ θ ∈ A, (∀ j r, 0 ≤ netR C real after ban (p θ) j r) ∧ ∃ j r, 0 < netR C real after ban (p θ) j r) :
    AdmittedPriors.Beats C A p l' l := by
  have hpos : ∀ θ ∈ A, ∀ t, z < t → 0 < each C (p θ) (fun k : J × κ => wt k.1 k.2)
      (fun s k => lev (after s k.1) (real s k.1) k.1 k.2) (fun s k => lev (ban k.1) (real s k.1) k.1 k.2)
      (fun x => min x t) := fun θ hθ t ht => by
    obtain ⟨h1, j, r, h2⟩ := hnet θ hθ
    rw [each_net]
    refine sum_pos' (fun j _ => sum_nonneg fun r _ => mul_nonneg (h1 j r) (hright j r t)) ⟨j, mem_univ j, ?_⟩
    exact sum_pos' (fun r _ => mul_nonneg (h1 j r) (hright j r t)) ⟨r, mem_univ r, mul_pos h2 (hhurt j r t ht)⟩
  refine (beats_repeats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
  · rcases le_or_gt t z with ht | ht
    · have h0 : 0 ≤ each C (p θ) (fun k : J × κ => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
          (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun x => min x t) := by
        rw [each_net]
        exact sum_nonneg fun j _ => sum_nonneg fun r _ => mul_nonneg ((hnet θ hθ).1 j r) (hright j r t)
      exact h0.lt_or_eq.imp_right fun h0 => ⟨h0.symm, (once_nil ht hpay).ge⟩
    · exact Or.inl (hpos θ hθ t ht)
  · obtain ⟨θ, hθ⟩ := hA
    exact ⟨θ, hθ, z + 1, Or.inl (hpos θ hθ _ (by linarith))⟩

theorem report_net_fails (h : LastDay C l' l D Q e wt lev real after ban) (hright : ∀ j r t, 0 ≤ cost wt lev j r t) {θ : Θ}
    (hθ : θ ∈ A) (hp : ∀ s, 0 ≤ p θ s) (hp1 : ∃ s, 0 < p θ s) (hpay : ∀ s, ∀ b ∈ Q, C.welfare l' s b < C.welfare l s b)
    (hQ : Q.Nonempty) (hnet : ∀ j r, netR C real after ban (p θ) j r ≤ 0) : ¬ AdmittedPriors.Beats C A p l' l := by
  intro hB
  obtain ⟨b, hb⟩ := hQ
  obtain ⟨s, hs⟩ := hp1
  have h1 := once_neg_cap (t := C.welfare l s b) hp hs hb (fun s b hb => (hpay s b hb).le) (hpay s b hb) (hpay s b hb)
  have h2 := ((beats_repeats_iff h).1 hB).1 θ hθ (C.welfare l s b)
  have h3 : each C (p θ) (fun k : J × κ => wt k.1 k.2) (fun s k => lev (after s k.1) (real s k.1) k.1 k.2)
      (fun s k => lev (ban k.1) (real s k.1) k.1 k.2) (fun z => min z (C.welfare l s b)) ≤ 0 := by
    rw [each_net]
    exact sum_nonpos fun j _ => sum_nonpos fun r _ => mul_nonpos_of_nonpos_of_nonneg (hnet j r) (hright j r _)
  rcases h2 with h2 | ⟨-, h2⟩ <;> linarith

end Day

end Lex.BareReport
