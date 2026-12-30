import Lex.BareRepay

namespace Lex.BareLevy

open Finset Contract BareTransfers BareRepay

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' l'' : C.Law} {lam : ℝ}

theorem rate_lt_one_iff {R M : ℝ} (hM : 0 < M) : lam * R / M * M = lam * R ∧ (lam * R / M < 1 ↔ lam * R < M) :=
  ⟨div_mul_cancel₀ _ hM.ne', div_lt_one hM⟩

theorem rejected_of_measured {m r : C.State → W.Being → ℝ} (hl'' : l'' ∈ C.feasible)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + r s b - lam * (∑ c ∈ G, r s c) / (∑ c ∈ G, m s c) * m s b ≤ C.welfare l'' s b)
    (hm0 : ∀ s, ∀ b ∈ G, 0 ≤ m s b) (hm : ∀ s, ∀ b ∈ G, m s b ≤ max (C.welfare l' s b - C.welfare l s b) 0)
    (hr0 : ∀ s, ∀ b ∈ G, 0 ≤ r s b) (hr : ∀ s, ∀ b ∈ G, C.welfare l s b - C.welfare l' s b ≤ r s b) (hlam : 0 ≤ lam)
    (hcount : ∀ s, lam * ∑ b ∈ G, r s b ≤ ∑ b ∈ G, m s b) {s₀ : C.State} (hs₀ : lam * ∑ b ∈ G, r s₀ b < ∑ b ∈ G, m s₀ b) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  have hM : ∀ s, 0 ≤ ∑ c ∈ G, m s c := fun s => Finset.sum_nonneg fun b hb => hm0 s b hb
  have hR : ∀ s, 0 ≤ lam * ∑ c ∈ G, r s c := fun s => mul_nonneg hlam (Finset.sum_nonneg fun b hb => hr0 s b hb)
  have h1 : ∀ s, lam * (∑ c ∈ G, r s c) / (∑ c ∈ G, m s c) ≤ 1 := fun s => div_le_one_of_le₀ (hcount s) (hM s)
  have key : ∀ s, ∀ b ∈ G, C.welfare l s b + (1 - lam * (∑ c ∈ G, r s c) / (∑ c ∈ G, m s c)) * m s b ≤ C.welfare l'' s b := by
    intro s b hb
    refine le_trans ?_ (hin s b hb)
    rcases le_total (C.welfare l' s b) (C.welfare l s b) with h | h
    · have h0 : m s b = 0 := le_antisymm ((hm s b hb).trans_eq (max_eq_right (sub_nonpos.2 h))) (hm0 s b hb)
      rw [h0]; linarith [hr s b hb]
    · have h2 := hm s b hb
      rw [max_eq_left (sub_nonneg.2 h)] at h2
      linarith [hr0 s b hb]
  have hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b := fun s b hb =>
    le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (h1 s)) (hm0 s b hb))) (key s b hb)
  have hpos : 0 < ∑ c ∈ G, m s₀ c := lt_of_le_of_lt (hR s₀) hs₀
  obtain ⟨b₀, hb₀, hmb⟩ := Finset.exists_lt_of_sum_lt (s := G) (f := fun _ => (0 : ℝ)) (g := m s₀) (by simpa using hpos)
  refine not_justified_of_levels hl'' (fun b => Or.inl fun s => ?_) ⟨b₀, ?_⟩
  · by_cases hb : b ∈ G
    exacts [hle s b hb, hout s b hb]
  · refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s b₀ hb₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (key s₀ b₀ hb₀)) (C.prob_pos s₀)⟩
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 ((div_lt_one hpos).2 hs₀)) hmb)

theorem count_of_cover (s : C.State) : (lam * ∑ b ∈ G, max (C.welfare l s b - C.welfare l' s b) 0 ≤ ∑ b ∈ G, max (C.welfare l' s b - C.welfare l s b) 0 ↔
      lam * lossOf C G l l' s ≤ gainOf C G l l' s) ∧
    (lam * ∑ b ∈ G, max (C.welfare l s b - C.welfare l' s b) 0 < ∑ b ∈ G, max (C.welfare l' s b - C.welfare l s b) 0 ↔
      lam * lossOf C G l l' s < gainOf C G l l' s) := ⟨Iff.rfl, Iff.rfl⟩

theorem rejected_of_cover (hl'' : l'' ∈ C.feasible) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + max (C.welfare l s b - C.welfare l' s b) 0 -
      lam * lossOf C G l l' s / gainOf C G l l' s * max (C.welfare l' s b - C.welfare l s b) 0 ≤ C.welfare l'' s b)
    (hlam : 0 ≤ lam) (hcount : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s) (hlt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l :=
  let ⟨_, hs₀⟩ := hlt
  rejected_of_measured hl'' hout hin (fun _ _ _ => le_max_right _ _) (fun _ _ _ => le_rfl) (fun _ _ _ => le_max_right _ _)
    (fun _ _ _ => le_max_left _ _) hlam hcount hs₀

open Classical in

theorem rejected_of_classes {P R : Finset W.Being} {g h : C.State → ℝ} (hPG : P ⊆ G) (hRG : R ⊆ G) (hP : P.Nonempty)
    (hl'' : l'' ∈ C.feasible) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + (if b ∈ R then h s else 0) - (if b ∈ P then lam * (R.card * h s) / P.card else 0) ≤ C.welfare l'' s b)
    (hg0 : ∀ s, 0 < g s) (hg : ∀ s, ∀ b ∈ P, g s ≤ C.welfare l' s b - C.welfare l s b) (hh0 : ∀ s, 0 ≤ h s)
    (hh : ∀ s, ∀ b ∈ R, C.welfare l s b - C.welfare l' s b ≤ h s) (hno : ∀ s, ∀ b ∈ G, b ∉ R → C.welfare l s b ≤ C.welfare l' s b)
    (hlam : 0 ≤ lam) (hcount : ∀ s, lam * (R.card * h s) ≤ P.card * g s) (hlt : ∃ s, lam * (R.card * h s) < P.card * g s) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  obtain ⟨s₀, hs₀⟩ := hlt
  have hPc : (0 : ℝ) < P.card := Nat.cast_pos.2 hP.card_pos
  have e1 : ∀ s, ∑ b ∈ G, (if b ∈ R then h s else 0) = R.card * h s := fun s => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRG, Finset.sum_const, nsmul_eq_mul]
  have e2 : ∀ s, ∑ b ∈ G, (if b ∈ P then g s else 0) = P.card * g s := fun s => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hPG, Finset.sum_const, nsmul_eq_mul]
  refine rejected_of_measured (l' := l') (lam := lam) (m := fun s b => if b ∈ P then g s else 0) (r := fun s b => if b ∈ R then h s else 0) hl'' hout
    (fun s b hb => ?_) (fun s b _ => ?_) (fun s b _ => ?_) (fun s b _ => ?_) (fun s b hb => ?_) hlam (fun s => ?_) (s₀ := s₀) ?_
  · refine le_trans (le_of_eq ?_) (hin s b hb)
    rw [e1, e2]
    by_cases hbP : b ∈ P
    · rw [ite_eq_left hbP, ite_eq_left hbP]
      have := (hg0 s).ne'
      field_simp
    · rw [ite_eq_right hbP, ite_eq_right hbP, mul_zero]
  · split_ifs; exacts [(hg0 s).le, le_rfl]
  · split_ifs with hbP; exacts [(hg s b hbP).trans (le_max_left _ _), le_max_right _ _]
  · split_ifs; exacts [hh0 s, le_rfl]
  · split_ifs with hbR; exacts [hh s b hbR, sub_nonpos.2 (hno s b hb hbR)]
  · rw [e1, e2]; exact hcount s
  · rw [e1, e2]; exact hs₀

theorem rejected_of_own_payment {g h r p : C.State → W.Being → ℝ} (hl' : l' ∈ C.feasible)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l s b + g s b - h s b + r s b - p s b ≤ C.welfare l' s b)
    (hr : ∀ s, ∀ b ∈ G, h s b ≤ r s b) (hp : ∀ s, ∀ b ∈ G, p s b ≤ g s b) (hlt : ∃ s, ∃ b ∈ G, p s b < g s b) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  obtain ⟨s₀, b₀, hb₀, h0⟩ := hlt
  have hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b := fun s b hb => by linarith [hin s b hb, hr s b hb, hp s b hb]
  refine not_justified_of_levels hl' (fun b => Or.inl fun s => ?_) ⟨b₀, ?_⟩
  · by_cases hb : b ∈ G
    exacts [hle s b hb, hout s b hb]
  · exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s b₀ hb₀) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (by linarith [hin s₀ b₀ hb₀, hr s₀ b₀ hb₀]) (C.prob_pos s₀)⟩

open Classical in

theorem rejected_of_premium [hne : Nonempty C.State] {P : Finset W.Being} {a y : W.Being → ℝ} {r : C.State → W.Being → ℝ} {R : ℝ} (hl'' : l'' ∈ C.feasible)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hP : ∀ s, ∀ b ∈ P, y b - lam * R / (∑ c ∈ P, a c) * a b ≤ C.welfare l'' s b)
    (hrest : ∀ s, ∀ b ∈ G, b ∉ P → C.welfare l' s b + r s b ≤ C.welfare l'' s b)
    (ha0 : ∀ b ∈ P, 0 ≤ a b) (ha : ∀ b ∈ P, mass C * a b ≤ ∑ s ∈ C.states, C.prob s * (y b - C.welfare l s b))
    (hr : ∀ s, ∀ b ∈ G, b ∉ P → C.welfare l s b - C.welfare l' s b ≤ r s b)
    (hR0 : 0 ≤ R) (_hR : ∀ s, ∑ b ∈ G \ P, r s b ≤ R) (hlam : 0 ≤ lam) (hcount : lam * R < ∑ b ∈ P, a b) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  have hS : 0 < ∑ c ∈ P, a c := lt_of_le_of_lt (mul_nonneg hlam hR0) hcount
  have h1 : lam * R / (∑ c ∈ P, a c) < 1 := (div_lt_one hS).2 hcount
  have hm : (0 : ℝ) < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) (hne.elim fun s => ⟨s, C.mem_states s⟩)
  have hmean : ∀ b, ∑ s ∈ C.states, C.prob s * (y b - C.welfare l s b) = mass C * y b - ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b => by
    rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => mul_sub _ _ _
  have hle : ∀ b ∈ P, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * (y b - lam * R / (∑ c ∈ P, a c) * a b) := fun b hb => by
    have h2 := ha b hb
    rw [hmean b] at h2
    have h3 : lam * R / (∑ c ∈ P, a c) * a b ≤ a b := mul_le_of_le_one_left (ha0 b hb) h1.le
    nlinarith [mul_le_mul_of_nonneg_left h3 hm.le]
  obtain ⟨b₀, hb₀, hab⟩ := Finset.exists_lt_of_sum_lt (s := P) (f := fun _ => (0 : ℝ)) (g := a) (by simpa using hS)
  refine not_justified_of_levels hl'' (fun b => ?_) ⟨b₀, ?_⟩
  · by_cases hbP : b ∈ P
    · exact Or.inr ⟨_, fun s => hP s b hbP, hle b hbP⟩
    · refine Or.inl fun s => ?_
      by_cases hb : b ∈ G
      exacts [by linarith [hrest s b hb hbP, hr s b hb hbP], hout s b hb]
  · have h2 := ha b₀ hb₀
    rw [hmean b₀] at h2
    have h3 : lam * R / (∑ c ∈ P, a c) * a b₀ < a b₀ := by nlinarith
    have h4 : mass C * (y b₀ - lam * R / (∑ c ∈ P, a c) * a b₀) ≤ ∑ s ∈ C.states, C.prob s * C.welfare l'' s b₀ := by
      rw [mass, Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hP s b₀ hb₀) (C.prob_pos s).le
    have h5 := mul_lt_mul_of_pos_left h3 hm
    change ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < ∑ s ∈ C.states, C.prob s * C.welfare l'' s b₀
    linarith

theorem rejected_of_observed {Sig : Type*} {sig : C.State → W.Being → Sig} {f g : C.State → Sig → ℝ}
    (hmenu : ∀ p q : C.State → Sig → ℝ, (∀ s x, 0 ≤ p s x) → (∀ s x, 0 ≤ q s x) →
      (∀ s, ∀ b ∉ G, p s (sig s b) = 0 ∧ q s (sig s b) = 0) → (∀ s, lam * ∑ b ∈ G, p s (sig s b) ≤ ∑ b ∈ G, q s (sig s b)) →
      ∃ l'' ∈ C.feasible, ∀ s b, C.welfare l' s b + p s (sig s b) - q s (sig s b) ≤ C.welfare l'' s b)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b ∧ f s (sig s b) = 0 ∧ g s (sig s b) = 0) (hf0 : ∀ s x, 0 ≤ f s x) (hg0 : ∀ s x, 0 ≤ g s x)
    (hf : ∀ s, ∀ b ∈ G, f s (sig s b) ≤ max (C.welfare l' s b - C.welfare l s b) 0)
    (hg : ∀ s, ∀ b ∈ G, C.welfare l s b - C.welfare l' s b ≤ g s (sig s b)) (hlam : 0 ≤ lam)
    (hcount : ∀ s, lam * ∑ b ∈ G, g s (sig s b) ≤ ∑ b ∈ G, f s (sig s b))
    {s₀ : C.State} (hs₀ : lam * ∑ b ∈ G, g s₀ (sig s₀ b) < ∑ b ∈ G, f s₀ (sig s₀ b)) :
    ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l := by
  have hM : ∀ s, 0 ≤ ∑ c ∈ G, f s (sig s c) := fun s => Finset.sum_nonneg fun b _ => hf0 s _
  have hR : ∀ s, 0 ≤ lam * ∑ c ∈ G, g s (sig s c) := fun s => mul_nonneg hlam (Finset.sum_nonneg fun b _ => hg0 s _)
  obtain ⟨l'', hl'', h⟩ := hmenu g (fun s x => lam * (∑ c ∈ G, g s (sig s c)) / (∑ c ∈ G, f s (sig s c)) * f s x) hg0
    (fun s x => mul_nonneg (div_nonneg (hR s) (hM s)) (hf0 s x)) (fun s b hb => ⟨(hout s b hb).2.2, by rw [(hout s b hb).2.1, mul_zero]⟩) fun s => by
      rw [← Finset.mul_sum]
      rcases (hM s).eq_or_lt with h0 | h0
      · have := hcount s
        rw [← h0] at this ⊢
        simpa using this
      · exact (div_mul_cancel₀ _ h0.ne').ge
  refine rejected_of_measured (l' := l') (lam := lam) (m := fun s b => f s (sig s b)) (r := fun s b => g s (sig s b)) hl'' (fun s b hb => ?_)
    (fun s b _ => h s b) (fun s b _ => hf0 s _) hf (fun s b _ => hg0 s _) hg hlam hcount hs₀
  have h1 := h s b
  obtain ⟨h2, h3, _⟩ := hout s b hb
  simp only [h3, mul_zero, sub_zero] at h1
  linarith [hg0 s (sig s b)]

namespace Models

open Worlds.Gen3 (world B3 econS econS_value)

noncomputable def wLevy (l : Option Bool) (s : Fin 3) (b : B3) : ℝ :=
  l.elim (![![17 / 4, 9 / 4, 1] s, 1, 0] b) fun l => if l then ![![5, 3, 1] s, ![1 / 2, 1 / 2, 1] s, 0] b else ![1, 1, 0] b

noncomputable abbrev cLevy : Contract world := econS (Option Bool) Set.univ wLevy

theorem with_numbers : ¬ cLevy.Justified (some false) ∧ ∀ cap, ¬ cLevy.JustifiedAPG cap (some false) := by
  refine rejected_of_measured (C := cLevy) (G := {0, 1}) (l := some false) (l' := some true) (l'' := none) (lam := 3 / 2)
    (m := fun s b => ![(![3, 2, 0] : Fin 3 → ℝ) s, 0, 0] b) (r := fun s b => ![0, (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) s, 0] b) (Set.mem_univ _)
    (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (by norm_num)
    (fun s => ?_) (s₀ := (0 : Fin 3)) ?_
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [wLevy]
  all_goals first
    | (change Fin 3 at s; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
       try rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
       rcases hb with rfl | rfl <;> fin_cases s <;> norm_num [wLevy])
    | (change Fin 3 at s; rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; fin_cases s <;> norm_num)
    | (rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num)

noncomputable def wPremium (l : Option Bool) (s : Fin 3) (b : B3) : ℝ :=
  l.elim (![13 / 4, 5 / 2, 0] b) fun l => if l then ![4, 2, 0] b else ![(![4, 4, 0] : Fin 3 → ℝ) s, 5 / 2, 0] b

noncomputable abbrev cPremium : Contract world := econS (Option Bool) Set.univ wPremium

theorem premium_with_numbers : ¬ cPremium.Justified (some false) ∧ ∀ cap, ¬ cPremium.JustifiedAPG cap (some false) := by
  have : Nonempty cPremium.State := ⟨(0 : Fin 3)⟩
  refine rejected_of_premium (C := cPremium) (G := {0, 1}) (P := {0}) (l := some false) (l' := some true) (l'' := none) (lam := 3 / 2) (R := 1 / 2)
    (a := fun _ => 4 / 3) (y := fun _ => 4) (r := fun _ _ => 1 / 2) (Set.mem_univ _) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb hb' => ?_)
    (fun b _ => by norm_num) (fun b hb => ?_) (fun s b hb hb' => ?_) (by norm_num) (fun s => ?_) (by norm_num) (by norm_num)
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [wPremium]
  · rw [Finset.mem_singleton] at hb; subst hb; norm_num [wPremium]
  · fin_cases b
    · simp at hb'
    · norm_num [wPremium]
    · simp at hb
  · rw [Finset.mem_singleton] at hb; subst hb
    simp only [mass, wPremium]
    norm_num
    change (4 : ℝ) ≤ 12 - ∑ x : Fin 3, (![4, 4, 0] : Fin 3 → ℝ) x
    norm_num [Fin.sum_univ_three]
  · fin_cases b
    · simp at hb'
    · norm_num [wPremium]
    · simp at hb
  · refine (Finset.sum_congr (s₂ := ({1} : Finset B3)) (by ext x; fin_cases x <;> simp) fun _ _ => rfl).trans_le ?_
    rw [Finset.sum_singleton]

noncomputable def wHidden (l : Option ℝ) (_ : Fin 3) (b : B3) : ℝ := l.elim (![2, 2, 0] b) fun t => ![5 + t, 1 + t, 0] b

noncomputable abbrev cHidden : Contract world := econS (Option ℝ) {l | ∀ t, l = some t → t ≤ 0} wHidden

theorem hidden_gain : (∀ s, 3 * lossOf cHidden {0, 1} none (some 0) s = gainOf cHidden {0, 1} none (some 0) s) ∧
    cHidden.Justified none ∧ cHidden.Justified (some 0) := by
  refine ⟨fun s => ?_, ⟨fun t h => (Option.some_ne_none t h.symm).elim, fun l' hl' hs => ?_⟩,
    ⟨fun t h => (Option.some.inj h).ge, fun l' hl' hs => ?_⟩⟩
  · unfold gainOf lossOf
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [wHidden]
  · rcases l' with _ | t
    · exact superior_irrefl _ hs
    · have ht : t ≤ 0 := hl' t rfl
      obtain ⟨T, hT, h1⟩ := ((hs.1.apply _ (chooser_min 2)).and (Filter.eventually_ge_atTop 1)).exists
      rw [econS_value h1, econS_value h1] at hT
      simp only [wHidden, Fin.sum_univ_three, Option.elim_none, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hT
      have h3 : min (5 + t) 2 ≤ 2 := min_le_right _ _
      have h4 : min (1 + t) 2 ≤ 1 + t := min_le_left _ _
      norm_num at hT
      linarith
  · rcases l' with _ | t
    · obtain ⟨T, hT, h1⟩ := ((hs.1.apply _ chooser_id).and (Filter.eventually_ge_atTop 1)).exists
      rw [econS_value h1, econS_value h1] at hT
      norm_num [wHidden, Fin.sum_univ_three] at hT
    · have ht : t ≤ 0 := hl' t rfl
      rcases ht.lt_or_eq with h | rfl
      · obtain ⟨T, hT, h1⟩ := ((hs.1.apply _ chooser_id).and (Filter.eventually_ge_atTop 1)).exists
        rw [econS_value h1, econS_value h1] at hT
        norm_num [wHidden, Fin.sum_univ_three] at hT
        linarith
      · exact superior_irrefl _ hs

noncomputable def wShown (l : Option (Fin 3 → B3 → ℝ)) (s : Fin 3) (b : B3) : ℝ := l.elim (![2, 2, 0] b) fun t => ![5, 1, 0] b + t s b

noncomputable abbrev cShown : Contract world := econS (Option (Fin 3 → B3 → ℝ)) {l | ∀ t, l = some t → ∀ s, ∑ b, t s b ≤ 0} wShown

theorem shown_gain : ¬ cShown.Justified none ∧ ∀ cap, ¬ cShown.JustifiedAPG cap none := by
  refine rejected_of_observed (C := cShown) (G := {0, 1}) (l := none) (l' := some fun _ _ => 0) (lam := 3 / 2) (Sig := B3) (sig := fun _ b => b)
    (f := fun _ => ![3, 0, 0]) (g := fun _ => ![0, 1, 0]) (fun p q hp hq h0 hb => ?_) (fun s b hb => ?_) (fun s x => ?_) (fun s x => ?_)
    (fun s b hb => ?_) (fun s b hb => ?_) (by norm_num) (fun s => ?_) (s₀ := (0 : Fin 3)) ?_
  · refine ⟨some fun s b => p s b - q s b, fun t ht s => ?_, fun s b => ?_⟩
    · obtain rfl := Option.some.inj ht
      have h1 := hb s
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h1
      obtain ⟨h2, h3⟩ := h0 s 2 (by decide)
      rw [Fin.sum_univ_three]
      linarith [hp s 0, hp s 1]
    · simp only [wShown, Option.elim_some]; linarith
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [wShown]
  · fin_cases x <;> norm_num
  · fin_cases x <;> norm_num
  · fin_cases b
    · norm_num [wShown]
    · norm_num [wShown]
    · simp at hb
  · fin_cases b
    · norm_num [wShown]
    · norm_num [wShown]
    · simp at hb
  · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num
  · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num

end Models

end Lex.BareLevy
