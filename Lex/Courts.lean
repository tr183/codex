import Lex.Assemble
import Lex.Majority
import Lex.GeneralTheorems

open Finset

namespace Lex.Courts

variable {W : World} {C : Contract W}

theorem slope_left {φ : ℝ → ℝ} (hφ : Chooser φ) {t k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) {a b : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) : k * (b - a) ≤ φ b - φ a := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  rcases hbt.eq_or_lt with rfl | hbt'
  · have := hk a; linarith
  have hs := Chooser.secant_le hφ hab' hbt' hab'.le hbt'.le
  have h1 : k * (t - b) ≤ φ t - φ b := by linarith [hk b]
  have k1 : (t - b) * (k * (b - a)) ≤ (t - b) * (φ b - φ a) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ b - a)]
  exact le_of_mul_le_mul_left k1 (by linarith)

theorem slope_right {φ : ℝ → ℝ} (hφ : Chooser φ) {t k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) {a b : ℝ}
    (hta : t ≤ a) (hab : a ≤ b) : φ b - φ a ≤ k * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  rcases hta.eq_or_lt with rfl | hta'
  · have := hk b; linarith
  have hs := Chooser.secant_le hφ hta' hab' hta'.le hab'.le
  have h1 : φ a - φ t ≤ k * (a - t) := by linarith [hk a]
  have k1 : (a - t) * (φ b - φ a) ≤ (a - t) * (k * (b - a)) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ b - a)]
  exact le_of_mul_le_mul_left k1 (by linarith)

theorem expect_sub_ge_of {l l' : C.Law} {b : W.Being} {φ : ℝ → ℝ} {k : ℝ}
    (h : ∀ s, k * (C.welfare l' s b - C.welfare l s b) ≤ φ (C.welfare l' s b) - φ (C.welfare l s b)) :
    k * (C.expect id l' b - C.expect id l b) ≤ C.expect φ l' b - C.expect φ l b := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have h' := mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le
  simp only [id]
  linarith

theorem expect_sub_two_point {l l' : C.Law} {b : W.Being} {φ : ℝ → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (h : ∀ s, (C.welfare l s b = lo ∨ C.welfare l s b = hi) ∧
      (C.welfare l' s b = lo ∨ C.welfare l' s b = hi)) :
    C.expect φ l' b - C.expect φ l b =
      (φ hi - φ lo) / (hi - lo) * (C.expect id l' b - C.expect id l b) := by
  have key : ∀ x, (x = lo ∨ x = hi) → φ x = φ lo + (φ hi - φ lo) / (hi - lo) * (x - lo) := by
    rintro x (rfl | rfl)
    · ring
    · rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      ring
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [key _ (h s).1, key _ (h s).2]
  simp only [id]
  ring

def Separated (C : Contract W) (t : ℝ) (l l' : C.Law) (b : W.Being) : Prop :=
  (∀ s, C.welfare l' s b = C.welfare l s b) ∨
  (∀ s, C.welfare l s b ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ t) ∨
  (∀ s, t ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ C.welfare l s b) ∨
  ∃ lo hi, lo ≤ hi ∧ hi ≤ t ∧
    (∀ s, (C.welfare l s b = lo ∨ C.welfare l s b = hi) ∧ (C.welfare l' s b = lo ∨ C.welfare l' s b = hi)) ∧
    C.expect id l b ≤ C.expect id l' b

theorem Separated.expect_sub {t : ℝ} {l l' : C.Law} {b : W.Being} (h : Separated C t l l' b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) {k : ℝ} (hk : ∀ y, φ y ≤ φ t + k * (y - t)) :
    k * (C.expect id l' b - C.expect id l b) ≤ C.expect φ l' b - C.expect φ l b := by
  rcases h with h | h | h | ⟨lo, hi, hle, hit, h2, hm⟩
  · apply expect_sub_ge_of
    intro s
    rw [h s]
    simp
  · apply expect_sub_ge_of
    intro s
    exact slope_left hφ hk (h s).1 (h s).2
  · apply expect_sub_ge_of
    intro s
    have := slope_right hφ hk (h s).1 (h s).2
    linarith
  · rcases hle.eq_or_lt with rfl | hlt
    · have e : ∀ s, C.welfare l' s b = C.welfare l s b := fun s => by
        rcases (h2 s).1 with h1 | h1 <;> rcases (h2 s).2 with h3 | h3 <;> rw [h1, h3]
      apply expect_sub_ge_of
      intro s
      rw [e s]
      simp
    · rw [expect_sub_two_point (φ := φ) hlt h2]
      have hm' : k ≤ (φ hi - φ lo) / (hi - lo) := by
        rw [le_div_iff₀ (sub_pos.2 hlt)]
        exact slope_left hφ hk hle hit
      exact mul_le_mul_of_nonneg_right hm' (sub_nonneg.2 hm)

theorem value_sub_ge {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Separated C t l l' b) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∃ k, 0 ≤ k ∧ ∀ T, k * (C.value T id l' - C.value T id l) ≤ C.value T φ l' - C.value T φ l := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  refine ⟨k, hk0, fun T => ?_⟩
  rw [Contract.value_eq, Contract.value_eq, Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have := mul_le_mul_of_nonneg_left ((hsep b).expect_sub hφ hk) (C.chance_pos b).le
  linarith

theorem prefers_iff_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Separated C t l l' b) :
    C.Prefers l' l ↔ ∀ᶠ T in Filter.atTop, C.value T id l ≤ C.value T id l' := by
  refine ⟨fun h => h.apply id chooser_id, fun h => ?_⟩
  refine h.mono fun T hT φ hφ => ?_
  obtain ⟨k, hk0, hk⟩ := value_sub_ge hsep hφ
  have h1 := hk T
  have h2 := mul_nonneg hk0 (sub_nonneg.2 hT)
  linarith

theorem superior_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Separated C t l l' b)
    (h : ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l') : C.Superior l' l :=
  ⟨(prefers_iff_of_separated hsep).2 (h.mono fun _ hT => hT.le), id, chooser_id, h⟩

section Mass

open Classical

noncomputable def mass (C : Contract W) (E : C.State → W.Being → Prop) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, if E s b then C.prob s else 0

theorem mass_nonneg (E : C.State → W.Being → Prop) (b : W.Being) : 0 ≤ mass C E b :=
  Finset.sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem expect_ite {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop}
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect id l b = (∑ s ∈ C.states, C.prob s) * w - L * mass C E b := by
  unfold Contract.expect mass
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  simp only [id]
  split_ifs <;> ring

theorem welfare_le_of_ite {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop} (hL : 0 ≤ L)
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) (s : C.State) : C.welfare l s b ≤ w := by
  rw [h s]
  split_ifs <;> linarith

structure Reform (C : Contract W) (l l' : C.Law) where
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers

  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  w_le : ∀ b ∈ parties, w b ≤ t
  L_nonneg : ∀ b ∈ parties, 0 ≤ L b
  wrong : C.State → W.Being → Prop
  wrong' : C.State → W.Being → Prop
  party_l : ∀ s, ∀ b ∈ parties, C.welfare l s b = w b - if wrong s b then L b else 0
  party_l' : ∀ s, ∀ b ∈ parties, C.welfare l' s b = w b - if wrong' s b then L b else 0
  cost : C.State → W.Being → ℝ
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  payer_l' : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - cost s j
  other : ∀ s b, b ∉ parties → b ∉ payers → C.welfare l' s b = C.welfare l s b

end Mass

theorem eventually_subset (F : Finset W.Being) : ∀ᶠ T in Filter.atTop, F ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨F.sup W.gen, fun _ hT _ hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

theorem sum_split {P Q : Finset W.Being} (hPQ : Disjoint P Q) {T : ℕ} (hP : P ⊆ W.upto T)
    (hQ : Q ⊆ W.upto T) (f : W.Being → ℝ) (h0 : ∀ b, b ∉ P → b ∉ Q → f b = 0) :
    ∑ b ∈ W.upto T, f b = ∑ b ∈ P, f b + ∑ b ∈ Q, f b := by
  classical
  rw [← Finset.sum_union hPQ]
  exact (Finset.sum_subset (Finset.union_subset hP hQ) fun b _ hb =>
    h0 b (fun h => hb (Finset.mem_union_left _ h)) (fun h => hb (Finset.mem_union_right _ h))).symm

theorem eventually_subset₂ (P Q : Finset W.Being) : ∀ᶠ T in Filter.atTop, P ⊆ W.upto T ∧ Q ⊆ W.upto T :=
  (eventually_subset P).and (eventually_subset Q)

namespace Reform

variable {l l' : C.Law} (R : Reform C l l')

noncomputable def gain : ℝ :=
  ∑ b ∈ R.parties, C.chance b * R.L b * (mass C R.wrong b - mass C R.wrong' b)

noncomputable def burden : ℝ :=
  ∑ j ∈ R.payers, C.chance j * ∑ s ∈ C.states, C.prob s * R.cost s j

def Progressive : Prop := ∀ s, ∀ j ∈ R.payers, R.t ≤ C.welfare l' s j

def Lowers : Prop := ∀ b ∈ R.parties, mass C R.wrong' b ≤ mass C R.wrong b

theorem payer_le {s : C.State} {j : W.Being} (hj : j ∈ R.payers) : C.welfare l' s j ≤ C.welfare l s j := by
  rw [R.payer_l' s j hj]
  linarith [R.cost_nonneg s j]

theorem party_le_t {b : W.Being} (hb : b ∈ R.parties) (s : C.State) :
    C.welfare l s b ≤ R.t ∧ C.welfare l' s b ≤ R.t :=
  ⟨(welfare_le_of_ite (R.L_nonneg b hb) (fun s => R.party_l s b hb) s).trans (R.w_le b hb),
    (welfare_le_of_ite (R.L_nonneg b hb) (fun s => R.party_l' s b hb) s).trans (R.w_le b hb)⟩

theorem separated (hp : R.Progressive) (hl : R.Lowers) (b : W.Being) : Separated C R.t l l' b := by
  by_cases hb : b ∈ R.parties
  · refine Or.inr (Or.inr (Or.inr ⟨R.w b - R.L b, R.w b, by linarith [R.L_nonneg b hb], R.w_le b hb,
      fun s => ⟨?_, ?_⟩, ?_⟩))
    · rw [R.party_l s b hb]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (sub_zero _)
    · rw [R.party_l' s b hb]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (sub_zero _)
    · rw [expect_ite (fun s => R.party_l s b hb), expect_ite (fun s => R.party_l' s b hb)]
      have := mul_le_mul_of_nonneg_left (hl b hb) (R.L_nonneg b hb)
      linarith
  · by_cases hj : b ∈ R.payers
    · exact Or.inr (Or.inr (Or.inl fun s => ⟨hp s b hj, R.payer_le hj⟩))
    · exact Or.inl fun s => R.other s b hb hj

theorem diff_party {b : W.Being} (hb : b ∈ R.parties) :
    C.expect id l' b - C.expect id l b = R.L b * (mass C R.wrong b - mass C R.wrong' b) := by
  rw [expect_ite (fun s => R.party_l s b hb), expect_ite (fun s => R.party_l' s b hb)]
  ring

theorem diff_payer {j : W.Being} (hj : j ∈ R.payers) :
    C.expect id l' j - C.expect id l j = -∑ s ∈ C.states, C.prob s * R.cost s j := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.payer_l' s j hj]
  simp only [id]
  ring

theorem diff_other (φ : ℝ → ℝ) {b : W.Being} (hb : b ∉ R.parties) (hj : b ∉ R.payers) :
    C.expect φ l' b = C.expect φ l b := by
  unfold Contract.expect
  exact Finset.sum_congr rfl fun s _ => by rw [R.other s b hb hj]

theorem value_id_sub {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.gain - R.burden := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by rw [R.diff_other id hb hj, sub_self]]
  have e1 : ∑ b ∈ R.parties, (C.chance b * C.expect id l' b - C.chance b * C.expect id l b) = R.gain := by
    unfold gain
    exact Finset.sum_congr rfl fun b hb => by rw [← mul_sub, R.diff_party hb]; ring
  have e2 : ∑ j ∈ R.payers, (C.chance j * C.expect id l' j - C.chance j * C.expect id l j) = -R.burden := by
    unfold burden
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [← mul_sub, R.diff_payer hj]; ring
  rw [e1, e2]
  ring

theorem eventually_value_id_sub :
    ∀ᶠ T in Filter.atTop, C.value T id l' - C.value T id l = R.gain - R.burden :=
  (eventually_subset₂ R.parties R.payers).mono fun _ hT => R.value_id_sub hT.1 hT.2

theorem prefers_iff (hp : R.Progressive) (hl : R.Lowers) : C.Prefers l' l ↔ R.burden ≤ R.gain := by
  rw [prefers_iff_of_separated (R.separated hp hl)]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and R.eventually_value_id_sub).exists
    linarith
  · intro h
    exact R.eventually_value_id_sub.mono fun T hT => by linarith

theorem superior (hp : R.Progressive) (hl : R.Lowers) (h : R.burden < R.gain) : C.Superior l' l :=
  superior_of_separated (R.separated hp hl) (R.eventually_value_id_sub.mono fun T hT => by linarith)

theorem not_superior (h : R.gain < R.burden) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and R.eventually_value_id_sub).exists
  linarith

theorem value_min_sub (hp : R.Progressive) {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T (fun x => min x R.t) l' - C.value T (fun x => min x R.t) l = R.gain := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by rw [R.diff_other _ hb hj, sub_self]]
  have e1 : ∀ b ∈ R.parties, C.expect (fun x => min x R.t) l' b - C.expect (fun x => min x R.t) l b =
      C.expect id l' b - C.expect id l b := by
    intro b hb
    unfold Contract.expect
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
    · simp only [min_eq_left (R.party_le_t hb s).2, id]
    · simp only [min_eq_left (R.party_le_t hb s).1, id]
  have e2 : ∑ j ∈ R.payers, (C.chance j * C.expect (fun x => min x R.t) l' j -
      C.chance j * C.expect (fun x => min x R.t) l j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have e : C.expect (fun x => min x R.t) l' j = C.expect (fun x => min x R.t) l j := by
      unfold Contract.expect
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := hp s j hj
      have h2 := h1.trans (R.payer_le hj)
      simp only [min_eq_right h1, min_eq_right h2]
    rw [e, sub_self]
  rw [e2, add_zero]
  unfold gain
  exact Finset.sum_congr rfl fun b hb => by rw [← mul_sub, e1 b hb, R.diff_party hb]; ring

theorem eventually_value_min_sub (hp : R.Progressive) :
    ∀ᶠ T in Filter.atTop,
      C.value T (fun x => min x R.t) l' - C.value T (fun x => min x R.t) l = R.gain :=
  (eventually_subset₂ R.parties R.payers).mono fun _ hT => R.value_min_sub hp hT.1 hT.2

theorem superior_of_le (hp : R.Progressive) (hl : R.Lowers) (h : R.burden ≤ R.gain) (hg : 0 < R.gain) :
    C.Superior l' l :=
  ⟨(R.prefers_iff hp hl).2 h, _, chooser_min R.t,
    (R.eventually_value_min_sub hp).mono fun T hT => by linarith⟩

theorem not_superior_back (hp : R.Progressive) (hg : 0 < R.gain) : ¬ C.Superior l l' := by
  rintro ⟨hpr, -⟩
  obtain ⟨T, h1, h2⟩ := ((hpr.apply _ (chooser_min R.t)).and (R.eventually_value_min_sub hp)).exists
  linarith

theorem justified_new (hfeas : C.feasible = {l, l'}) (hp : R.Progressive) (hl : R.Lowers)
    (h : R.burden ≤ R.gain) (hg : 0 < R.gain) : C.Justified l' ∧ ¬ C.Justified l := by
  refine ⟨⟨by rw [hfeas]; exact Or.inr rfl, fun k hk => ?_⟩, fun hj => hj.2 l' ?_ (R.superior_of_le hp hl h hg)⟩
  · rw [hfeas] at hk
    rcases hk with rfl | hk
    · exact R.not_superior_back hp hg
    · rw [Set.mem_singleton_iff.1 hk]; exact Contract.superior_irrefl _
  · rw [hfeas]; exact Or.inr rfl

theorem justified_old (hfeas : C.feasible = {l, l'}) (h : R.gain < R.burden) : C.Justified l := by
  refine ⟨by rw [hfeas]; exact Or.inl rfl, fun k hk => ?_⟩
  rw [hfeas] at hk
  rcases hk with rfl | hk
  · exact Contract.superior_irrefl _
  · rw [Set.mem_singleton_iff.1 hk]; exact R.not_superior h

noncomputable def stake (case : W.Being → ℝ) : ℝ := ∑ b ∈ R.parties, C.chance b * R.L b * case b

theorem gain_rates {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) :
    R.gain = (E - E') * R.stake case := by
  unfold gain stake
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [(h b hb).1, (h b hb).2]; ring

theorem lowers_of_rates {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) : R.Lowers := fun b hb => by
  rw [(h b hb).1, (h b hb).2]
  exact mul_le_mul_of_nonneg_right hE (hc b hb)

theorem prefers_iff_rates (hp : R.Progressive) {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) : C.Prefers l' l ↔ R.burden ≤ (E - E') * R.stake case := by
  rw [R.prefers_iff hp (R.lowers_of_rates h hE hc), R.gain_rates h]

theorem superior_rates (hp : R.Progressive) {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior hp (R.lowers_of_rates h hE hc) (by rw [R.gain_rates h]; exact hlt)

theorem superior_rates_le (hp : R.Progressive) {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b) (hE : E' ≤ E)
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) (hle : R.burden ≤ (E - E') * R.stake case)
    (hpos : 0 < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_of_le hp (R.lowers_of_rates h hE hc) (by rw [R.gain_rates h]; exact hle)
    (by rw [R.gain_rates h]; exact hpos)

theorem not_superior_rates {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hlt : (E - E') * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior (by rw [R.gain_rates h]; exact hlt)

end Reform

structure Transfer (C : Contract W) (l l' : C.Law) where
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  fee : C.State → W.Being → ℝ
  tax : C.State → W.Being → ℝ
  fee_nonneg : ∀ s b, 0 ≤ fee s b
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  party_l' : ∀ s, ∀ b ∈ parties, C.welfare l' s b = C.welfare l s b + fee s b
  party_le : ∀ s, ∀ b ∈ parties, C.welfare l' s b ≤ t
  payer_l' : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - tax s j
  other : ∀ s b, b ∉ parties → b ∉ payers → C.welfare l' s b = C.welfare l s b

namespace Transfer

variable {l l' : C.Law} (R : Transfer C l l')

noncomputable def relief : ℝ := ∑ b ∈ R.parties, C.chance b * ∑ s ∈ C.states, C.prob s * R.fee s b

noncomputable def levy : ℝ := ∑ j ∈ R.payers, C.chance j * ∑ s ∈ C.states, C.prob s * R.tax s j

def Progressive : Prop := ∀ s, ∀ j ∈ R.payers, R.t ≤ C.welfare l' s j

theorem separated (hp : R.Progressive) (b : W.Being) : Separated C R.t l l' b := by
  by_cases hb : b ∈ R.parties
  · refine Or.inr (Or.inl fun s => ⟨?_, R.party_le s b hb⟩)
    rw [R.party_l' s b hb]
    linarith [R.fee_nonneg s b]
  · by_cases hj : b ∈ R.payers
    · refine Or.inr (Or.inr (Or.inl fun s => ⟨hp s b hj, ?_⟩))
      rw [R.payer_l' s b hj]
      linarith [R.tax_nonneg s b]
    · exact Or.inl fun s => R.other s b hb hj

theorem expect_sub_eq (φ : ℝ → ℝ) (b : W.Being) (f : C.State → ℝ)
    (h : ∀ s, φ (C.welfare l' s b) = φ (C.welfare l s b) + f s) :
    C.expect φ l' b - C.expect φ l b = ∑ s ∈ C.states, C.prob s * f s := by
  unfold Contract.expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [h s]; ring

theorem value_id_sub {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.relief - R.levy := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by
      rw [← mul_sub, expect_sub_eq id b (fun _ => 0) fun s => by rw [R.other s b hb hj]; simp]; simp]
  have e1 : ∑ b ∈ R.parties, (C.chance b * C.expect id l' b - C.chance b * C.expect id l b) = R.relief := by
    unfold relief
    exact Finset.sum_congr rfl fun b hb => by
      rw [← mul_sub, expect_sub_eq id b (R.fee · b) fun s => by rw [R.party_l' s b hb]; rfl]
  have e2 : ∑ j ∈ R.payers, (C.chance j * C.expect id l' j - C.chance j * C.expect id l j) = -R.levy := by
    unfold levy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_sub, expect_sub_eq id j (fun s => -R.tax s j) fun s => by
      rw [R.payer_l' s j hj]; simp only [id]; ring]
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [e1, e2]
  ring

theorem value_min_sub (hp : R.Progressive) {T : ℕ} (hP : R.parties ⊆ W.upto T) (hQ : R.payers ⊆ W.upto T) :
    C.value T (fun x => min x R.t) l' - C.value T (fun x => min x R.t) l = R.relief := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    sum_split R.disjoint hP hQ _ fun b hb hj => by
      rw [← mul_sub, expect_sub_eq _ b (fun _ => 0) fun s => by rw [R.other s b hb hj]; simp]; simp]
  have e2 : ∑ j ∈ R.payers,
      (C.chance j * C.expect (fun x => min x R.t) l' j - C.chance j * C.expect (fun x => min x R.t) l j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [← mul_sub, expect_sub_eq _ j (fun _ => 0) fun s => by
        have h1 := hp s j hj
        have h2 : R.t ≤ C.welfare l s j := by rw [R.payer_l' s j hj] at h1; linarith [R.tax_nonneg s j]
        simp only [min_eq_right h1, min_eq_right h2, add_zero]]
      simp
  rw [e2, add_zero]
  unfold relief
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_sub, expect_sub_eq _ b (R.fee · b) fun s => by
    have h1 := R.party_le s b hb
    have h2 : C.welfare l s b ≤ R.t := by rw [R.party_l' s b hb] at h1; linarith [R.fee_nonneg s b]
    show min (C.welfare l' s b) R.t = min (C.welfare l s b) R.t + R.fee s b
    rw [min_eq_left h1, min_eq_left h2, R.party_l' s b hb]]

theorem prefers_iff (hp : R.Progressive) : C.Prefers l' l ↔ R.levy ≤ R.relief := by
  rw [prefers_iff_of_separated (R.separated hp)]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and (eventually_subset₂ R.parties R.payers)).exists
    linarith [R.value_id_sub h2.1 h2.2]
  · intro h
    exact (eventually_subset₂ R.parties R.payers).mono fun T hT => by linarith [R.value_id_sub hT.1 hT.2]

theorem superior (hp : R.Progressive) (h : R.levy ≤ R.relief) (hr : 0 < R.relief) : C.Superior l' l :=
  ⟨(R.prefers_iff hp).2 h, _, chooser_min R.t,
    (eventually_subset₂ R.parties R.payers).mono fun T hT => by linarith [R.value_min_sub hp hT.1 hT.2]⟩

end Transfer

def drop (E : ℕ → ℝ) (n : ℕ) : ℝ := E n - E (n + 1)

theorem sub_le_mul_drop {E : ℕ → ℝ} (hΔ : Antitone (drop E)) (n d : ℕ) :
    E n - E (n + d) ≤ d * drop E n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hΔ (Nat.le_add_right n d)
    unfold drop at h ih ⊢
    rw [show n + (d + 1) = n + d + 1 by omega]
    push_cast
    linarith

theorem exists_first {g : ℕ → ℝ} {B : ℝ} (h : ∃ k, g k < B) : ∃ k, (∀ j < k, B ≤ g j) ∧ g k < B := by
  classical
  exact ⟨Nat.find h, fun j hj => not_lt.1 (Nat.find_min h hj), Nat.find_spec h⟩

theorem util_best {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hΔ : Antitone (drop E)) {k : ℕ}
    (hk1 : ∀ j < k, B ≤ V * drop E j) (hk2 : V * drop E k < B) (n : ℕ) :
    V * E k + B * k ≤ V * E n + B * n := by
  rcases le_total n k with hnk | hkn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have key : ∀ i ≤ d, V * E (n + i) + B * ((n + i : ℕ) : ℝ) ≤ V * E n + B * n := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hk1 (n + i) (by omega)
        unfold drop at h2
        rw [show n + (i + 1) = n + i + 1 by omega]
        push_cast at h1 ⊢
        linarith
    exact key d le_rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 := mul_le_mul_of_nonneg_left (sub_le_mul_drop hΔ k d) hV
    have h3 := mul_le_mul_of_nonneg_left hk2.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    push_cast
    nlinarith

theorem util_best_lt {E : ℕ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hΔ : Antitone (drop E)) {k : ℕ}
    (hk2 : V * drop E k < B) {n : ℕ} (hn : k < n) : V * E k + B * k < V * E n + B * n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 := mul_le_mul_of_nonneg_left (sub_le_mul_drop hΔ k d) hV
  have h3 := mul_lt_mul_of_pos_left hk2 hd
  push_cast
  nlinarith

section LadderDef

open Classical

structure Ladder (C : Contract W) where
  lay : ℕ → C.Law
  K : ℕ
  feasible_lay : ∀ n ≤ K, lay n ∈ C.feasible
  only_lay : ∀ l ∈ C.feasible, ∃ n ≤ K, l = lay n
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  w_le : ∀ b ∈ parties, w b ≤ t
  L_nonneg : ∀ b ∈ parties, 0 ≤ L b
  case : W.Being → ℝ
  case_nonneg : ∀ b ∈ parties, 0 ≤ case b
  E : ℕ → ℝ
  wrong : ℕ → C.State → W.Being → Prop
  wrong_mass : ∀ n ≤ K, ∀ b ∈ parties, mass C (wrong n) b = E n * case b
  party : ∀ n ≤ K, ∀ s, ∀ b ∈ parties, C.welfare (lay n) s b = w b - if wrong n s b then L b else 0
  tax : C.State → W.Being → ℝ
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  payer : ∀ n ≤ K, ∀ s, ∀ j ∈ payers, C.welfare (lay n) s j = C.welfare (lay 0) s j - n * tax s j
  other : ∀ n ≤ K, ∀ s b, b ∉ parties → b ∉ payers → C.welfare (lay n) s b = C.welfare (lay 0) s b

end LadderDef

namespace Ladder

variable (Lad : Ladder C)

noncomputable def stake : ℝ := ∑ b ∈ Lad.parties, C.chance b * Lad.L b * Lad.case b

noncomputable def perRung : ℝ := ∑ j ∈ Lad.payers, C.chance j * ∑ s ∈ C.states, C.prob s * Lad.tax s j

def Progressive : Prop := ∀ s, ∀ j ∈ Lad.payers, Lad.t ≤ C.welfare (Lad.lay Lad.K) s j

noncomputable def reform (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ Lad.K) : Reform C (Lad.lay m) (Lad.lay n) where
  parties := Lad.parties
  payers := Lad.payers
  disjoint := Lad.disjoint
  t := Lad.t
  w := Lad.w
  L := Lad.L
  w_le := Lad.w_le
  L_nonneg := Lad.L_nonneg
  wrong := Lad.wrong m
  wrong' := Lad.wrong n
  party_l := Lad.party m (hmn.trans hn)
  party_l' := Lad.party n hn
  cost s j := ((n : ℝ) - m) * Lad.tax s j
  cost_nonneg s j := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hmn)) (Lad.tax_nonneg s j)
  payer_l' s j hj := by
    rw [Lad.payer n hn s j hj, Lad.payer m (hmn.trans hn) s j hj]
    ring
  other s b hb hj := by rw [Lad.other n hn s b hb hj, Lad.other m (hmn.trans hn) s b hb hj]

variable {Lad}

theorem reform_progressive (hp : Lad.Progressive) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).Progressive := by
  intro s j hj
  have h1 := hp s j hj
  show Lad.t ≤ C.welfare (Lad.lay n) s j
  rw [Lad.payer n hn s j hj]
  rw [Lad.payer Lad.K le_rfl s j hj] at h1
  have : (n : ℝ) * Lad.tax s j ≤ Lad.K * Lad.tax s j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (Lad.tax_nonneg s j)
  linarith

theorem reform_rates {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    ∀ b ∈ (Lad.reform m n hmn hn).parties, mass C (Lad.reform m n hmn hn).wrong b = Lad.E m * Lad.case b ∧
      mass C (Lad.reform m n hmn hn).wrong' b = Lad.E n * Lad.case b :=
  fun b hb => ⟨Lad.wrong_mass m (hmn.trans hn) b hb, Lad.wrong_mass n hn b hb⟩

theorem reform_gain {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).gain = (Lad.E m - Lad.E n) * Lad.stake := by
  rw [Reform.gain_rates _ (reform_rates hmn hn)]
  rfl

theorem reform_burden {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).burden = ((n : ℝ) - m) * Lad.perRung := by
  unfold Reform.burden perRung
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show C.chance j * ∑ s ∈ C.states, C.prob s * (((n : ℝ) - m) * Lad.tax s j) = _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem reform_lowers (hE : Antitone Lad.E) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Lad.K) :
    (Lad.reform m n hmn hn).Lowers :=
  Reform.lowers_of_rates _ (reform_rates hmn hn) (hE hmn) Lad.case_nonneg

theorem justified_iff (hp : Lad.Progressive) (hE : StrictAnti Lad.E) (hΔ : Antitone (drop Lad.E))
    (hV : 0 < Lad.stake) {k : ℕ} (hk1 : ∀ j < k, Lad.perRung ≤ Lad.stake * drop Lad.E j)
    (hk2 : Lad.stake * drop Lad.E k < Lad.perRung) {n : ℕ} (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n := by
  constructor
  · intro hj
    by_contra hlt
    push Not at hlt
    have hnk : n < k := lt_of_lt_of_le hlt (min_le_left _ _)
    have hnK : n + 1 ≤ Lad.K := lt_of_lt_of_le hlt (min_le_right _ _)
    have hg := reform_gain (Lad := Lad) (Nat.le_succ n) hnK
    have hb := reform_burden (Lad := Lad) (Nat.le_succ n) hnK
    have hd : 0 < drop Lad.E n := sub_pos.2 (hE (Nat.lt_succ_self n))
    refine hj.2 _ (Lad.feasible_lay _ hnK) ((Lad.reform n (n + 1) (Nat.le_succ n) hnK).superior_of_le
      (reform_progressive hp _ hnK) (reform_lowers hE.antitone _ hnK) ?_ ?_)
    · rw [hg, hb]
      have := hk1 n hnk
      unfold drop at this
      push_cast
      linarith
    · rw [hg]
      exact mul_pos hd hV
  · intro hkn
    refine ⟨Lad.feasible_lay n hn, fun l' hl' hsup => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · refine (Lad.reform m n hmn.le hn).not_superior_back (reform_progressive hp _ hn) ?_ hsup
      rw [reform_gain]
      exact mul_pos (sub_pos.2 (hE hmn)) hV
    · exact Contract.superior_irrefl _ hsup
    · have hkn' : k ≤ n := by
        rcases le_total k Lad.K with h | h
        · rwa [min_eq_left h] at hkn
        · rw [min_eq_right h] at hkn
          omega
      refine (Lad.reform n m hnm.le hm).not_superior ?_ hsup
      rw [reform_gain, reform_burden]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have h1 := sub_le_mul_drop hΔ n d
      have h2 := hΔ hkn'
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
        (Nat.cast_nonneg d))) hV.le
      have h4 := mul_lt_mul_of_pos_left hk2 (lt_of_lt_of_le one_pos hd)
      push_cast
      nlinarith

end Ladder

noncomputable def errAfter (e r e' : ℝ) : ℕ → ℝ
  | 0 => e
  | n + 1 => errAfter e r e' n * (1 - r) + (1 - errAfter e r e' n) * e'

variable {e r e' : ℝ}

theorem errAfter_succ (n : ℕ) : errAfter e r e' (n + 1) = e' + (1 - r - e') * errAfter e r e' n := by
  simp only [errAfter]
  ring

theorem appeal_lowers_iff : errAfter e r e' 1 < errAfter e r e' 0 ↔ (1 - e) * e' < e * r := by
  simp only [errAfter]
  constructor <;> intro h <;> linarith

theorem drop_errAfter_zero : drop (errAfter e r e') 0 = e * r - (1 - e) * e' := by
  simp only [drop, errAfter]
  ring

theorem drop_errAfter_succ (n : ℕ) :
    drop (errAfter e r e') (n + 1) = (1 - r - e') * drop (errAfter e r e') n := by
  simp only [drop, errAfter_succ]
  ring

theorem drop_errAfter (n : ℕ) :
    drop (errAfter e r e') n = (e * r - (1 - e) * e') * (1 - r - e') ^ n := by
  induction n with
  | zero => rw [drop_errAfter_zero, pow_zero, mul_one]
  | succ n ih => rw [drop_errAfter_succ, ih, pow_succ]; ring

theorem second_layer : drop (errAfter e r e') 1 = (1 - r - e') * drop (errAfter e r e') 0 :=
  drop_errAfter_succ 0

theorem errAfter_eq (h : r + e' ≠ 0) (n : ℕ) :
    errAfter e r e' n = e' / (r + e') + (1 - r - e') ^ n * (e - e' / (r + e')) := by
  induction n with
  | zero => simp [errAfter]
  | succ n ih =>
    rw [errAfter_succ, ih, pow_succ]
    field_simp
    ring

theorem drop_errAfter_antitone (hD : 0 ≤ e * r - (1 - e) * e') (hρ0 : 0 ≤ 1 - r - e') (hρ1 : 1 - r - e' ≤ 1) :
    Antitone (drop (errAfter e r e')) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [drop_errAfter_succ]
  have h0 : 0 ≤ drop (errAfter e r e') n := by
    rw [drop_errAfter]
    exact mul_nonneg hD (pow_nonneg hρ0 n)
  nlinarith

theorem errAfter_strictAnti (hD : 0 < e * r - (1 - e) * e') (hρ0 : 0 < 1 - r - e') :
    StrictAnti (errAfter e r e') := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  have h := drop_errAfter (e := e) (r := r) (e' := e') n
  unfold drop at h
  have : 0 < (e * r - (1 - e) * e') * (1 - r - e') ^ n := mul_pos hD (pow_pos hρ0 n)
  linarith

theorem exists_layer_not_worth {V B : ℝ} (hB : 0 < B) (hρ1 : 1 - r - e' < 1) :
    ∃ k, (∀ j < k, B ≤ V * drop (errAfter e r e') j) ∧ V * drop (errAfter e r e') k < B := by
  obtain ⟨k, hk⟩ := General.exists_mul_pow_lt_once (a := V * (e * r - (1 - e) * e')) hρ1 hB
  exact exists_first ⟨k, by rw [drop_errAfter, ← mul_assoc]; exact hk⟩

theorem appeal_prefers_iff {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = e * case b ∧ mass C R.wrong' b = errAfter e r e' 1 * case b)
    (hD : 0 ≤ e * r - (1 - e) * e') :
    C.Prefers l' l ↔ R.burden ≤ (e * r - (1 - e) * e') * R.stake case := by
  have e1 : errAfter e r e' 1 = e - (e * r - (1 - e) * e') := by simp only [errAfter]; ring
  rw [R.prefers_iff_rates hp h (by rw [e1]; linarith) hc, e1, sub_sub_cancel]

theorem appeal_rejected {l l' : C.Law} (R : Reform C l l') {case : W.Being → ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = e * case b ∧ mass C R.wrong' b = errAfter e r e' 1 * case b)
    (hlt : (e * r - (1 - e) * e') * R.stake case < R.burden) : ¬ C.Superior l' l := by
  refine R.not_superior ?_
  rw [R.gain_rates h]
  simp only [errAfter] at hlt ⊢
  linarith [show (e - (e * (1 - r) + (1 - e) * e')) = e * r - (1 - e) * e' by ring]

theorem appeal_layers (Lad : Ladder C) (hE : Lad.E = errAfter e r e') (hp : Lad.Progressive)
    (hD : 0 < e * r - (1 - e) * e') (hρ0 : 0 < 1 - r - e') (hρ1 : 1 - r - e' < 1) (hV : 0 < Lad.stake)
    (hB : 0 < Lad.perRung) :
    ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * drop (errAfter e r e') j) ∧
      Lad.stake * drop (errAfter e r e') k < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) := by
  obtain ⟨k, hk1, hk2⟩ := exists_layer_not_worth (V := Lad.stake) hB hρ1
  refine ⟨k, hk1, hk2, fun n hn => ?_⟩
  have hS : StrictAnti Lad.E := by rw [hE]; exact errAfter_strictAnti hD hρ0
  have hA : Antitone (drop Lad.E) := by rw [hE]; exact drop_errAfter_antitone hD.le hρ0.le hρ1.le
  exact Ladder.justified_iff hp hS hA hV (by rw [hE]; exact hk1) (by rw [hE]; exact hk2) hn

theorem single_reviewer_same_pool {p rg eg : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hrg : rg ≤ 1) (heg : 0 ≤ eg) :
    p * ((1 - p) * rg) - (1 - p) * (p + (1 - p) * eg) ≤ 0 := by
  have h1 := mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg hp0 (sub_nonneg.2 hrg))
  have h2 := mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg (sub_nonneg.2 hp1) heg)
  nlinarith

theorem appeal_value_under_G (p ε rg eg : ℝ) :
    (p + (1 - p) * ε) * ((1 - p) * rg) - (1 - (p + (1 - p) * ε)) * (p + (1 - p) * eg) =
      (1 - p) * ((p + (1 - p) * ε) * rg - (1 - ε) * (p + (1 - p) * eg)) := by
  ring

theorem appeal_value_panel (p P : ℝ) : p * (1 - P) - (1 - p) * P = p - P := by
  ring

def JuryLaw (R : ℕ → ℝ) (q : ℝ) : Prop :=
  R 0 = q ∧ ∀ m, R (m + 1) - R m = ((2 * m + 1).choose m : ℝ) * q ^ (m + 1) * (1 - q) ^ (m + 1) * (q - (1 - q))

noncomputable def juryRec (q : ℝ) : ℕ → ℝ
  | 0 => q
  | m + 1 => juryRec q m + ((2 * m + 1).choose m : ℝ) * q ^ (m + 1) * (1 - q) ^ (m + 1) * (q - (1 - q))

theorem juryRec_law (q : ℝ) : JuryLaw (juryRec q) q :=
  ⟨rfl, fun m => by simp only [juryRec]; ring⟩

theorem juryLaw_jury (q : ℝ) : JuryLaw (Majority.jury q) q :=
  ⟨Majority.jury_zero q, Majority.jury_succ_sub q⟩

theorem choose_step (m : ℕ) :
    ((m : ℝ) + 2) * ((2 * (m + 1) + 1).choose (m + 1) : ℝ) = 2 * (2 * m + 3) * ((2 * m + 1).choose m : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 2) m
  have h2 := Nat.choose_mul_succ_eq (2 * m + 1) m
  rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring]
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 1 + 1 - m = m + 2 by omega] at h2
  have h1' : ((2 * m + 2 + 1 : ℕ) : ℝ) * ((2 * m + 2).choose m : ℝ) =
      ((2 * m + 2 + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((2 * m + 1).choose m : ℝ) * ((2 * m + 2 : ℕ) : ℝ) =
      ((2 * m + 2).choose m : ℝ) * ((m + 2 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  have key : ((m : ℝ) + 1) * (((m : ℝ) + 2) * ((2 * m + 2 + 1).choose (m + 1) : ℝ) -
      2 * (2 * m + 3) * ((2 * m + 1).choose m : ℝ)) = 0 := by
    linear_combination (-((m : ℝ) + 2)) * h1' - (2 * (m : ℝ) + 3) * h2'
  rcases mul_eq_zero.1 key with h | h
  · linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  · linarith

variable {R : ℕ → ℝ} {q : ℝ}

theorem jury_inc_step (hR : JuryLaw R q) (m : ℕ) :
    ((m : ℝ) + 2) * (R (m + 2) - R (m + 1)) = 2 * (2 * m + 3) * (q * (1 - q)) * (R (m + 1) - R m) := by
  rw [hR.2 (m + 1), hR.2 m]
  have := choose_step m
  calc ((m : ℝ) + 2) * (((2 * (m + 1) + 1).choose (m + 1) : ℝ) * q ^ (m + 1 + 1) * (1 - q) ^ (m + 1 + 1) *
        (q - (1 - q)))
      = (((m : ℝ) + 2) * ((2 * (m + 1) + 1).choose (m + 1) : ℝ)) * q ^ (m + 1 + 1) * (1 - q) ^ (m + 1 + 1) *
        (q - (1 - q)) := by ring
    _ = _ := by rw [this]; ring

theorem jury_inc_pos (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) : 0 < R (m + 1) - R m := by
  rw [hR.2 m]
  have h4 : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < q - (1 - q) := by linarith
  have h3 : 0 < q := by linarith
  positivity

theorem jury_inc_lt (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    R (m + 2) - R (m + 1) < R (m + 1) - R m := by
  have h := jury_inc_step hR m
  have hpos := jury_inc_pos hR hq hq1 m
  have hqq : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k1 : 2 * (2 * (m : ℝ) + 3) * (q * (1 - q)) * (R (m + 1) - R m) ≤
      2 * (2 * m + 3) * (1 / 4) * (R (m + 1) - R m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq (by positivity)) hpos.le
  nlinarith

theorem jury_inc_le_geom (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    R (m + 2) - R (m + 1) ≤ 4 * (q * (1 - q)) * (R (m + 1) - R m) := by
  have h := jury_inc_step hR m
  have hpos := jury_inc_pos hR hq hq1 m
  have hqq : 0 ≤ q * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k : 2 * (2 * (m : ℝ) + 3) * (q * (1 - q)) * (R (m + 1) - R m) ≤
      ((m : ℝ) + 2) * (4 * (q * (1 - q)) * (R (m + 1) - R m)) := by
    have := mul_nonneg hqq hpos.le
    nlinarith
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  rw [← h] at k
  exact le_of_mul_le_mul_left k hm2

theorem drop_benchErr (m : ℕ) : drop (fun m => 1 - R m) m = R (m + 1) - R m := by
  simp only [drop]
  ring

theorem benchErr_strictAnti (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) :
    StrictAnti fun m => 1 - R m :=
  strictAnti_nat_of_succ_lt fun m => by linarith [jury_inc_pos hR hq hq1 m]

theorem benchErr_drop_antitone (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) :
    Antitone (drop fun m => 1 - R m) :=
  antitone_nat_of_succ_le fun m => by
    rw [drop_benchErr, drop_benchErr]
    exact (jury_inc_lt hR hq hq1 m).le

theorem exists_bench_not_worth (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) {V B : ℝ} (hB : 0 < B) :
    ∃ k, (∀ j < k, B ≤ V * drop (fun m => 1 - R m) j) ∧ V * drop (fun m => 1 - R m) k < B := by
  apply exists_first
  set ρ := 4 * (q * (1 - q)) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hρ1 : ρ < 1 := by rw [hρ]; nlinarith [sq_nonneg (q - 1 / 2), sq_pos_of_pos (show 0 < q - 1 / 2 by linarith)]
  have hgeom : ∀ m, drop (fun m => 1 - R m) m ≤ ρ ^ m * (R 1 - R 0) := by
    intro m
    induction m with
    | zero => rw [drop_benchErr]; simp
    | succ m ih =>
      rw [drop_benchErr] at ih ⊢
      have := jury_inc_le_geom hR hq hq1 m
      rw [pow_succ]
      nlinarith
  have hd0 := jury_inc_pos hR hq hq1 0
  by_cases hV : V ≤ 0
  · refine ⟨0, ?_⟩
    rw [drop_benchErr]
    nlinarith
  · push Not at hV
    obtain ⟨k, hk⟩ := General.exists_mul_pow_lt_once (a := V * (R 1 - R 0)) hρ1 hB
    refine ⟨k, ?_⟩
    have := mul_le_mul_of_nonneg_left (hgeom k) hV.le
    nlinarith

theorem bench_size (Lad : Ladder C) (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1)
    (hE : Lad.E = fun m => 1 - R m) (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) :
    ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * (R (j + 1) - R j)) ∧ Lad.stake * (R (k + 1) - R k) < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) := by
  obtain ⟨k, hk1, hk2⟩ := exists_bench_not_worth hR hq hq1 (V := Lad.stake) hB
  refine ⟨k, fun j hj => by rw [← drop_benchErr]; exact hk1 j hj, by rw [← drop_benchErr]; exact hk2,
    fun n hn => ?_⟩
  have hS : StrictAnti Lad.E := by rw [hE]; exact benchErr_strictAnti hR hq hq1
  have hA : Antitone (drop Lad.E) := by rw [hE]; exact benchErr_drop_antitone hR hq hq1
  exact Ladder.justified_iff hp hS hA hV (by rw [hE]; exact hk1) (by rw [hE]; exact hk2) hn

theorem panel_review_helps (hR : JuryLaw R q) (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < (1 - q) * (1 - (1 - R m)) - (1 - (1 - q)) * (1 - R m) := by
  have hmono : ∀ n, R 1 ≤ R (n + 1) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [jury_inc_pos hR hq hq1 (n + 1)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h0 := jury_inc_pos hR hq hq1 0
  rw [hR.1] at h0
  have := hmono n
  nlinarith

noncomputable def tail (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => q * tail q N j + (1 - q) * tail q N (j + 1)

theorem even_bench_eq_odd (htail : ∀ N j, tail q N j - tail q N (j + 1) =
    (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j)) (m : ℕ) :
    (tail q (2 * m + 2) (m + 1) + tail q (2 * m + 2) (m + 2)) / 2 = tail q (2 * m + 1) (m + 1) := by
  have e1 : tail q (2 * m + 2) (m + 1) = q * tail q (2 * m + 1) m + (1 - q) * tail q (2 * m + 1) (m + 1) := by
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring]
    simp only [tail]
  have e2 : tail q (2 * m + 2) (m + 2) =
      q * tail q (2 * m + 1) (m + 1) + (1 - q) * tail q (2 * m + 1) (m + 1 + 1) := by
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, show m + 2 = m + 1 + 1 by ring]
    simp only [tail]
  have h1 := htail (2 * m + 1) m
  have h2 := htail (2 * m + 1) (m + 1)
  rw [show 2 * m + 1 - m = m + 1 by omega] at h1
  rw [show 2 * m + 1 - (m + 1) = m by omega, Nat.choose_symm_half] at h2
  rw [e1, e2]
  linear_combination (1 / 2) * (q * h1 - (1 - q) * h2)

theorem tail_eq_majority (q : ℝ) (N j : ℕ) : tail q N j = Majority.tail q N j := by
  induction N generalizing j with
  | zero => cases j <;> simp [tail, Majority.tail]
  | succ N ih => cases j <;> simp [tail, Majority.tail, ih]

theorem tail_sub_succ_eq (q : ℝ) (N j : ℕ) :
    tail q N j - tail q N (j + 1) = (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) := by
  rw [tail_eq_majority, tail_eq_majority]
  exact Majority.tail_sub_succ q N j

theorem even_bench_eq_odd_jury (q : ℝ) (m : ℕ) :
    (tail q (2 * m + 2) (m + 1) + tail q (2 * m + 2) (m + 2)) / 2 = tail q (2 * m + 1) (m + 1) :=
  even_bench_eq_odd (fun N j => tail_sub_succ_eq q N j) m

theorem jury_inc_lt_jury (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    Majority.jury q (m + 2) - Majority.jury q (m + 1) < Majority.jury q (m + 1) - Majority.jury q m :=
  jury_inc_lt (juryLaw_jury q) hq hq1 m

theorem jury_inc_le_geom_jury (hq : 1 / 2 < q) (hq1 : q < 1) (m : ℕ) :
    Majority.jury q (m + 2) - Majority.jury q (m + 1) ≤
      4 * (q * (1 - q)) * (Majority.jury q (m + 1) - Majority.jury q m) :=
  jury_inc_le_geom (juryLaw_jury q) hq hq1 m

theorem benchErr_strictAnti_jury (hq : 1 / 2 < q) (hq1 : q < 1) : StrictAnti fun m => 1 - Majority.jury q m :=
  benchErr_strictAnti (juryLaw_jury q) hq hq1

theorem benchErr_drop_antitone_jury (hq : 1 / 2 < q) (hq1 : q < 1) :
    Antitone (drop fun m => 1 - Majority.jury q m) :=
  benchErr_drop_antitone (juryLaw_jury q) hq hq1

theorem exists_bench_not_worth_jury (hq : 1 / 2 < q) (hq1 : q < 1) {V B : ℝ} (hB : 0 < B) :
    ∃ k, (∀ j < k, B ≤ V * drop (fun m => 1 - Majority.jury q m) j) ∧
      V * drop (fun m => 1 - Majority.jury q m) k < B :=
  exists_bench_not_worth (juryLaw_jury q) hq hq1 hB

theorem bench_size_jury (Lad : Ladder C) (hq : 1 / 2 < q) (hq1 : q < 1)
    (hE : Lad.E = fun m => 1 - Majority.jury q m) (hp : Lad.Progressive) (hV : 0 < Lad.stake)
    (hB : 0 < Lad.perRung) :
    ∃ k, (∀ j < k, Lad.perRung ≤ Lad.stake * (Majority.jury q (j + 1) - Majority.jury q j)) ∧
      Lad.stake * (Majority.jury q (k + 1) - Majority.jury q k) < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) :=
  bench_size Lad (juryLaw_jury q) hq hq1 hE hp hV hB

theorem panel_review_helps_jury (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < (1 - q) * (1 - (1 - Majority.jury q m)) - (1 - (1 - q)) * (1 - Majority.jury q m) :=
  panel_review_helps (juryLaw_jury q) hq hq1 hm

theorem bench_size_of_badMinority (Lad : Ladder C) (hG : BadMinority C) {j : W.Being} (hj : W.actor j)
    (hE : Lad.E = fun m => 1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m)
    (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) :
    ∃ k, (∀ i < k, Lad.perRung ≤
        Lad.stake * (Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) (i + 1) -
          Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) i)) ∧
      Lad.stake * (Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) (k + 1) -
        Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) k) < Lad.perRung ∧
      ∀ n ≤ Lad.K, (C.Justified (Lad.lay n) ↔ min k Lad.K ≤ n) :=
  bench_size_jury Lad (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj) hE hp hV hB

theorem benchErr_strictAnti_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) :
    StrictAnti fun m => 1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m :=
  benchErr_strictAnti_jury (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj)

theorem panel_review_helps_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) {m : ℕ}
    (hm : 1 ≤ m) :
    0 < (1 - (1 - C.pBad j / ∑ s ∈ C.states, C.prob s)) *
        (1 - (1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m)) -
      (1 - (1 - (1 - C.pBad j / ∑ s ∈ C.states, C.prob s))) *
        (1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) m) :=
  panel_review_helps_jury (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj) hm

theorem merits_of_insulated {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {merits : C.Action} (h : ∀ a, a ≠ merits → C.payoffIf l s j a < C.payoffIf l s j merits) :
    C.act l s j = merits := by
  by_contra hne
  have h1 := h _ hne
  have h2 := C.self_interest l s j hj hs merits
  linarith

theorem dependence_rate (e₀ β : ℝ) : (e₀ + β * (1 - e₀)) - e₀ = β * (1 - e₀) := by ring

theorem insulation_prefers_iff {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ mass C R.wrong' b = e₀ * case b) :
    C.Prefers l' l ↔ R.burden ≤ β * (1 - e₀) * R.stake case := by
  rw [R.prefers_iff_rates hp h (by nlinarith) hc, dependence_rate]

theorem insulation_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧ mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (by nlinarith) hc (by rw [dependence_rate]; exact hlt)

theorem assignment_rates (p e₀ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    (p + (1 - p) * e₀) - (p / N + (1 - p / N) * e₀) = p * (1 - 1 / N) * (1 - e₀) ∧
      (p / N + (1 - p / N) * e₀) - e₀ = p / N * (1 - e₀) := by
  constructor <;> field_simp <;> ring

theorem assignment_lowers {p e₀ N : ℝ} (hp : 0 < p) (he₀ : e₀ < 1) (hN : 1 < N) :
    p / N + (1 - p / N) * e₀ < p + (1 - p) * e₀ ∧ e₀ < p / N + (1 - p / N) * e₀ := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨h1, h2⟩ := assignment_rates p e₀ hN0.ne'
  have k1 : 0 < 1 - 1 / N := by rw [sub_pos, div_lt_one hN0]; exact hN
  have k2 : 0 < p / N := div_pos hp hN0
  constructor
  · have := mul_pos (mul_pos hp k1) (sub_pos.2 he₀)
    linarith
  · have := mul_pos k2 (sub_pos.2 he₀)
    linarith

theorem random_assignment_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 1 ≤ N)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (p + (1 - p) * e₀) * case b ∧
      mass C R.wrong' b = (p / N + (1 - p / N) * e₀) * case b)
    (hlt : R.burden < p * (1 - 1 / N) * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨h1, -⟩ := assignment_rates p e₀ hN0.ne'
  have k1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  refine R.superior_rates hp h ?_ hc (by rw [h1]; exact hlt)
  have := mul_nonneg (mul_nonneg hp0 k1) (sub_nonneg.2 he₀)
  linarith

theorem recusal_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p e₀ N : ℝ} (hp0 : 0 ≤ p) (he₀ : e₀ ≤ 1) (hN : 0 < N)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (p / N + (1 - p / N) * e₀) * case b ∧
      mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < p / N * (1 - e₀) * R.stake case) : C.Superior l' l := by
  obtain ⟨-, h2⟩ := assignment_rates p e₀ hN.ne'
  refine R.superior_rates hp h ?_ hc (by rw [h2]; exact hlt)
  have := mul_nonneg (div_nonneg hp0 hN.le) (sub_nonneg.2 he₀)
  linarith

theorem stake_investigates_more {X : Type*} (a cost : X → ℝ) {S κ : ℝ} {xP xJ : X}
    (hP : ∀ x, S * a x - cost x ≤ S * a xP - cost xP) (hJ : ∀ x, κ * a x - cost x ≤ κ * a xJ - cost xJ)
    (hκ : κ < S) : a xJ ≤ a xP := by
  have h1 := hP xJ
  have h2 := hJ xP
  by_contra h
  push Not at h
  have : 0 < (S - κ) * (a xJ - a xP) := mul_pos (sub_pos.2 hκ) (sub_pos.2 h)
  nlinarith

theorem procedure_rates (f α β : ℝ) :
    (1 - β) / 2 - (1 - f * α) / 2 = (f * α - β) / 2 ∧ ((1 - f * α) / 2 < (1 - β) / 2 ↔ β < f * α) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith

theorem adversarial_prefers {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {α β : ℝ} (hαβ : β ≤ α)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (1 - β) / 2 * case b ∧ mass C R.wrong' b = (1 - 1 * α) / 2 * case b)
    (hle : R.burden ≤ (α - β) / 2 * R.stake case) : C.Prefers l' l := by
  rw [R.prefers_iff_rates hp h (by linarith) hc, (procedure_rates 1 α β).1, one_mul]
  exact hle

theorem inquisitorial_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {f α β : ℝ} (hlt : f * α < β)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = (1 - f * α) / 2 * case b ∧ mass C R.wrong' b = (1 - β) / 2 * case b)
    (hc' : R.burden < (β - f * α) / 2 * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (by linarith) hc (by
    rw [show (1 - f * α) / 2 - (1 - β) / 2 = (β - f * α) / 2 by ring]; exact hc')

theorem aid_restores {f α β : ℝ} (hαβ : β ≤ α) :
    (1 - 1 * α) / 2 ≤ (1 - β) / 2 ∧ (1 - f * α) / 2 - (1 - 1 * α) / 2 = (1 - f) * α / 2 := by
  constructor
  · linarith
  · ring

theorem counsel_prefers_iff {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eu ec : ℝ} (hle : ec ≤ eu)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = eu * case b ∧ mass C R.wrong' b = ec * case b) :
    C.Prefers l' l ↔ R.burden ≤ (eu - ec) * R.stake case :=
  R.prefers_iff_rates hp h hle hc

theorem counsel_superior {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eu ec : ℝ} (hle : ec ≤ eu)
    (h : ∀ b ∈ R.parties, mass C R.wrong b = eu * case b ∧ mass C R.wrong' b = ec * case b)
    (hlt : R.burden < (eu - ec) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hle hc hlt

theorem public_counsel_superior {l l' : C.Law} (R : Transfer C l l') (hp : R.Progressive) (h : R.levy ≤ R.relief)
    (hr : 0 < R.relief) : C.Superior l' l :=
  R.superior hp h hr

theorem self_funded_not_superior {l l' : C.Law} {b₀ : W.Being} {s₀ : C.State} {w L fee : ℝ}
    (hfl : ∀ s b, w - L ≤ C.welfare l s b) (hwrong : C.welfare l' s₀ b₀ = w - L - fee) (hfee : 0 < fee) :
    ¬ C.Superior l' l :=
  Contract.not_superior_of_floor hfl ⟨s₀, b₀, by rw [hwrong]; linarith⟩

section Models

abbrev two : World where
  Being := Fin 2
  Entity := Empty
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party _ h := by cases h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

theorem upto_two (k : ℕ) : two.upto k = univ :=
  eq_univ_of_forall fun _ => two.mem_upto.2 (Nat.zero_le k)

theorem fin2_ne_succ (k : Fin 2) : ¬ k = k + 1 := by fin_cases k <;> decide

theorem fin2_succ_ne (k : Fin 2) : ¬ k + 1 = k := by fin_cases k <;> decide

open Classical in

noncomputable abbrev court (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 2 × Fin (n + 1) → Fin 2 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract two :=
  Assemble.assemble L feas
    { State := Fin 2 × Fin (n + 1), states := univ, prob := fun s => luck s.2 / 2
      prob_pos := fun s => div_pos (hluck s.2) two_pos, bad := fun s b => s.1 = b, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, fin2_ne_succ s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, 0), rfl⟩, (b + 1, 0), fin2_succ_ne b⟩
      standing_split := fun L => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
        exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.pain σ hσ fun _ _ _ h => absurd trivial h)
    { Action := Unit, act := fun _ _ _ => ()
      payoffIf := fun l s b x => if x = () then -σ l s b else -σ l s b - 1
      malice := fun _ _ _ => 0, malice_nonneg := fun _ _ _ => le_rfl, malice_good := fun _ _ _ _ => rfl
      payoff_act := fun _ _ _ => by simp, selfish := fun _ _ => True
      self_interest := fun _ _ _ _ _ x => by cases x; exact le_rfl
      mostly_selfish := fun b hb => Assemble.Veil.lt_two_mul_filter _ b hb _ fun _ => trivial }
    (.basic (chk := False) (nd := ∅))

theorem court_not_badMinority (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 2 × Fin (n + 1) → Fin 2 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) :
    ¬ BadMinority (court n luck hluck L feas σ hσ) :=
  fun h => h.not_two (a := 0) (b := 1) trivial trivial fun x _ => by fin_cases x <;> simp

noncomputable def luck4 : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 4, 1 / 2]

theorem luck4_pos (z : Fin 4) : 0 < luck4 z := by fin_cases z <;> norm_num [luck4]

theorem mass_court4 {L : Type} {feas : Set L} {σ : L → Fin 2 × Fin 4 → Fin 2 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {m : ℕ} (hm : m ≤ 2) (b : Fin 2) :
    mass (court 3 luck4 luck4_pos L feas σ hσ) (fun s _ => (s.2 : ℕ) + m < 3) b = errAfter (1 / 2) (1 / 2) 0 m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_four, luck4, errAfter] <;> norm_num

theorem total_court4 {L : Type} {feas : Set L} {σ : L → Fin 2 × Fin 4 → Fin 2 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (τ : ℝ) : ∑ s ∈ (court 3 luck4 luck4_pos L feas σ hσ).states,
      (court 3 luck4 luck4_pos L feas σ hσ).prob s * τ = τ := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, luck4]
  ring

noncomputable def σD (τ : ℝ) (l : Fin 3) (s : Fin 2 × Fin 4) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if l = 2 then τ else 0) + (if (s.2 : ℕ) + (if l = 0 then 0 else 1) < 3 then 1 else 0)
  else (if l = 1 then τ else 0)

theorem σD_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (l : Fin 3) (s : Fin 2 × Fin 4) (b : Fin 2) : 0 ≤ σD τ l s b := by
  unfold σD
  split_ifs <;> linarith

noncomputable abbrev CD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Contract two :=
  court 3 luck4 luck4_pos (Fin 3) feas (σD τ) (σD_nonneg hτ)

theorem disj01 : Disjoint ({0} : Finset (Fin 2)) {1} := Finset.disjoint_singleton.2 (by decide)

theorem not_mem01 {b : Fin 2} (h0 : b ∉ ({0} : Finset (Fin 2))) (h1 : b ∉ ({1} : Finset (Fin 2))) : False := by
  fin_cases b <;> simp_all

noncomputable def RD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Reform (CD τ hτ feas) 0 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := (s.2 : ℕ) + 0 < 3
  wrong' s _ := (s.2 : ℕ) + 1 < 3
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 0 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  cost _ _ := τ
  cost_nonneg _ _ := hτ
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 0 s 1 - τ
    simp [σD]
  other _ _ hb hj := (not_mem01 hb hj).elim

theorem RD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) : (RD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

theorem RD_rates {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    ∀ b ∈ (RD τ hτ feas).parties, mass (CD τ hτ feas) (RD τ hτ feas).wrong b = 1 / 2 * 1 ∧
      mass (CD τ hτ feas) (RD τ hτ feas).wrong' b = 1 / 4 * 1 := by
  intro b _
  refine ⟨?_, ?_⟩
  · rw [show (RD τ hτ feas).wrong = fun s _ => (s.2 : ℕ) + 0 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]
  · rw [show (RD τ hτ feas).wrong' = fun s _ => (s.2 : ℕ) + 1 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]

theorem RD_stake {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).stake (fun _ => 1) = 1 := by
  simp [Reform.stake, RD]

theorem RD_burden {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).burden = τ := by
  unfold Reform.burden
  rw [show (RD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem RD_gain {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).gain = 1 / 4 := by
  rw [Reform.gain_rates _ (RD_rates hτ feas), RD_stake]
  norm_num

noncomputable def TD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Transfer (CD τ hτ feas) 2 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  fee _ _ := τ
  tax _ _ := τ
  fee_nonneg _ _ := hτ
  tax_nonneg _ _ := hτ
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = -σD τ 2 s 0 + τ
    simp only [σD]
    split_ifs <;> norm_num at *
    ring
  party_le s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 ≤ -1
    simp only [σD]
    split_ifs <;> norm_num at *
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 2 s 1 - τ
    simp [σD]
  other _ _ hb hj := (not_mem01 hb hj).elim

theorem TD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) :
    (TD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

theorem TD_relief {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (TD τ hτ feas).relief = τ := by
  unfold Transfer.relief
  rw [show (TD τ hτ feas).parties = {0} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem TD_levy {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (TD τ hτ feas).levy = τ := by
  unfold Transfer.levy
  rw [show (TD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem model_public_reform {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le Set.univ).Justified 1 ∧ ¬ (CD τ hτ0.le Set.univ).Justified 0 ∧
      ¬ (CD τ hτ0.le Set.univ).Justified 2 := by
  have hp := RD_progressive hτ0.le (by linarith) Set.univ
  have hl : (RD τ hτ0.le Set.univ).Lowers :=
    Reform.lowers_of_rates _ (RD_rates hτ0.le Set.univ) (by norm_num) (fun _ _ => zero_le_one)
  have hsup10 : (CD τ hτ0.le Set.univ).Superior 1 0 :=
    (RD τ hτ0.le Set.univ).superior hp hl (by rw [RD_burden, RD_gain]; exact hτ)
  have hsup12 : (CD τ hτ0.le Set.univ).Superior 1 2 :=
    (TD τ hτ0.le Set.univ).superior (TD_progressive hτ0.le (by linarith) Set.univ)
      (by rw [TD_levy, TD_relief]) (by rw [TD_relief]; exact hτ0)
  refine ⟨⟨trivial, fun k _ hk => ?_⟩, fun hj => hj.2 1 trivial hsup10, fun hj => hj.2 1 trivial hsup12⟩
  fin_cases k
  · exact (RD τ hτ0.le Set.univ).not_superior_back hp (by rw [RD_gain]; norm_num) hk
  · exact Contract.superior_irrefl _ hk
  · exact Contract.superior_asymm hsup12 hk

theorem progressive_needed {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le {0, 2}).Justified 0 ∧
      ∀ T, (CD τ hτ0.le {0, 2}).value T id 0 < (CD τ hτ0.le {0, 2}).value T id 2 := by
  constructor
  · refine ⟨Or.inl rfl, fun k hk => ?_⟩
    rcases hk with rfl | hk
    · exact Contract.superior_irrefl _
    · rw [Set.mem_singleton_iff.1 hk]
      refine self_funded_not_superior (w := -1) (L := 1) (fee := τ) (b₀ := 0) (s₀ := (0, 0)) ?_ ?_ hτ0
      · intro s b
        show (-1 : ℝ) - 1 ≤ -σD τ 0 s b
        simp only [σD]
        split_ifs <;> norm_num at *
      · show -σD τ 2 (0, 0) 0 = -1 - 1 - τ
        simp [σD]
        ring
  · intro T
    have h1 := (RD τ hτ0.le {0, 2}).value_id_sub (T := T) (by simp [upto_two]) (by simp [upto_two])
    have h2 := (TD τ hτ0.le {0, 2}).value_id_sub (T := T) (by simp [upto_two]) (by simp [upto_two])
    rw [RD_gain, RD_burden] at h1
    rw [TD_relief, TD_levy] at h2
    linarith

theorem worth_needed {τ : ℝ} (hτ0 : 1 / 4 < τ) (hτ1 : τ ≤ 1) :
    (CD τ (by linarith) {0, 1}).Justified 0 ∧ (RD τ (by linarith) {0, 1}).Progressive :=
  ⟨(RD τ (by linarith) {0, 1}).justified_old rfl (by rw [RD_gain, RD_burden]; exact hτ0),
    RD_progressive (by linarith) hτ1 _⟩

theorem parts_consistent :
    (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (appeal_prefers_iff (e := 1 / 2) (r := 1 / 2) (e' := 0) _ hp hc (fun b hb' => ?_) (by norm_num)).2 ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num [errAfter]
    · rw [hb, hs]; norm_num
  · refine insulation_superior (e₀ := 1 / 4) (β := 1 / 3) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine random_assignment_superior (p := 1 / 2) (e₀ := 0) (N := 2) _ hp hc (by norm_num) (by norm_num)
      (by norm_num) (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine adversarial_prefers (α := 1 / 2) (β := 0) _ hp hc (by norm_num) (fun b hb' => ?_) ?_
    · rw [(hr b hb').1, (hr b hb').2]; norm_num
    · rw [hb, hs]; norm_num
  · refine counsel_superior (eu := 1 / 2) (ec := 1 / 4) _ hp hc (by norm_num) (fun b hb' => hr b hb') ?_
    rw [hb, hs]; norm_num

noncomputable def σA (τ : ℝ) (m : ℕ) (s : Fin 2 × Fin 4) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 3 then 1 else 0) else m * τ

theorem σA_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 2 × Fin 4) (b : Fin 2) : 0 ≤ σA τ m s b := by
  unfold σA
  split_ifs <;> positivity

noncomputable abbrev CA (τ : ℝ) (hτ : 0 ≤ τ) : Contract two :=
  court 3 luck4 luck4_pos ℕ {m | m ≤ 2} (σA τ) (σA_nonneg hτ)

noncomputable def LA (τ : ℝ) (hτ : 0 ≤ τ) : Ladder (CA τ hτ) where
  lay m := m
  K := 2
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := errAfter (1 / 2) (1 / 2) 0
  wrong m s _ := (s.2 : ℕ) + m < 3
  wrong_mass m hm b _ := (mass_court4 hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σA τ m s 0 = _
    simp only [σA]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σA τ m s 1 = -σA τ 0 s 1 - m * τ
    simp [σA]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem LA_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) : (LA τ hτ).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σA τ 2 s 1
  simp only [σA]
  norm_num
  linarith

theorem LA_stake {τ : ℝ} (hτ : 0 ≤ τ) : (LA τ hτ).stake = 1 := by
  simp [Ladder.stake, LA]

theorem LA_perRung {τ : ℝ} (hτ : 0 ≤ τ) : (LA τ hτ).perRung = τ := by
  unfold Ladder.perRung
  rw [show (LA τ hτ).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem model_appeal_layers (n : ℕ) (hn : n ≤ 2) : (CA (3 / 16) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hD : (0 : ℝ) < 1 / 2 * (1 / 2) - (1 - 1 / 2) * 0 := by norm_num
  have hρ0 : (0 : ℝ) < 1 - 1 / 2 - 0 := by norm_num
  have h := Ladder.justified_iff (Lad := LA (3 / 16) (by norm_num)) (k := 1)
    (LA_progressive (by norm_num) (by norm_num)) (errAfter_strictAnti hD hρ0)
    (drop_errAfter_antitone hD.le hρ0.le (by norm_num)) (by rw [LA_stake]; norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [LA_perRung, LA_stake, show (LA (3 / 16) (by norm_num)).E = errAfter (1 / 2) (1 / 2) 0 from rfl,
        drop_errAfter_zero]
      norm_num)
    (by
      rw [LA_perRung, LA_stake, show (LA (3 / 16) (by norm_num)).E = errAfter (1 / 2) (1 / 2) 0 from rfl,
        drop_errAfter]
      norm_num) hn
  exact h

theorem model_appeal_util (n : ℕ) :
    1 * errAfter (1 / 2) (1 / 2) 0 1 + 3 / 16 * ((1 : ℕ) : ℝ) ≤ 1 * errAfter (1 / 2) (1 / 2) 0 n + 3 / 16 * n := by
  have hD : (0 : ℝ) ≤ 1 / 2 * (1 / 2) - (1 - 1 / 2) * 0 := by norm_num
  refine util_best zero_le_one (drop_errAfter_antitone hD (by norm_num) (by norm_num)) (fun j hj => ?_) ?_ n
  · obtain rfl : j = 0 := by omega
    rw [drop_errAfter_zero]
    norm_num
  · rw [drop_errAfter]
    norm_num

noncomputable def luck3 : Fin 3 → ℝ := ![5 / 32, 3 / 32, 3 / 4]

theorem luck3_pos (z : Fin 3) : 0 < luck3 z := by fin_cases z <;> norm_num [luck3]

noncomputable def σB (τ : ℝ) (m : ℕ) (s : Fin 2 × Fin 3) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 2 then 1 else 0) else m * τ

theorem σB_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 2 × Fin 3) (b : Fin 2) : 0 ≤ σB τ m s b := by
  unfold σB
  split_ifs <;> positivity

noncomputable abbrev CB (τ : ℝ) (hτ : 0 ≤ τ) : Contract two :=
  court 2 luck3 luck3_pos ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

theorem mass_bench {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 2) :
    mass (CB τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = 1 - juryRec (3 / 4) m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_three, luck3, juryRec] <;> norm_num

noncomputable def LB (τ : ℝ) (hτ : 0 ≤ τ) : Ladder (CB τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E m := 1 - juryRec (3 / 4) m
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := (mass_bench hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem model_bench (n : ℕ) (hn : n ≤ 1) : (CB (1 / 16) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hR := juryRec_law (3 / 4)
  have hq : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  have hq1 : (3 : ℝ) / 4 < 1 := by norm_num
  have hp : (LB (1 / 16) (by norm_num)).Progressive := by
    intro s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB (1 / 16) 1 s 1
    simp only [σB]
    norm_num
  have hstake : (LB (1 / 16) (by norm_num)).stake = 1 := by simp [Ladder.stake, LB]
  have hrung : (LB (1 / 16) (by norm_num)).perRung = 1 / 16 := by
    unfold Ladder.perRung
    rw [show (LB (1 / 16) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
    show 1 * ∑ s : Fin 2 × Fin 3, luck3 s.2 / 2 * (1 / 16) = 1 / 16
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, luck3]
    norm_num
  have hE : (LB (1 / 16) (by norm_num)).E = fun m => 1 - juryRec (3 / 4) m := rfl
  have h := Ladder.justified_iff (Lad := LB (1 / 16) (by norm_num)) (k := 1) hp
    (by rw [hE]; exact benchErr_strictAnti hR hq hq1) (by rw [hE]; exact benchErr_drop_antitone hR hq hq1)
    (by rw [hstake]; norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [hrung, hstake, hE, drop_benchErr, hR.2 0]
      norm_num)
    (by
      rw [hrung, hstake, hE, drop_benchErr, hR.2 1]
      norm_num) hn
  exact h

end Models

end Lex.Courts

namespace Lex.Courts

open Finset
variable {W : World} {C : Contract W}

open Classical in

structure ErrorComp (C : Contract W) (l l' : C.Law) where
  injured : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint injured payers

  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  k : W.Being → ℝ
  w_le : ∀ b ∈ injured, w b ≤ t
  k_nonneg : ∀ b, 0 ≤ k b

  k_le : ∀ b ∈ injured, k b ≤ L b
  err : C.State → W.Being → Prop
  found : C.State → W.Being → Prop

  found_err : ∀ s b, found s b → err s b
  injured_l : ∀ s, ∀ b ∈ injured, C.welfare l s b = w b - if err s b then L b else 0
  injured_l' : ∀ s, ∀ b ∈ injured, C.welfare l' s b = C.welfare l s b + if found s b then k b else 0
  tax : C.State → W.Being → ℝ
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  payer_l' : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - tax s j
  other : ∀ s b, b ∉ injured → b ∉ payers → C.welfare l' s b = C.welfare l s b

namespace ErrorComp

variable {l l' : C.Law} (E : ErrorComp C l l')

open Classical in

noncomputable def toTransfer : Transfer C l l' where
  parties := E.injured
  payers := E.payers
  disjoint := E.disjoint
  t := E.t
  fee s b := if E.found s b then E.k b else 0
  tax := E.tax
  fee_nonneg s b := by split_ifs; exacts [E.k_nonneg b, le_rfl]
  tax_nonneg := E.tax_nonneg
  party_l' s b hb := E.injured_l' s b hb
  party_le s b hb := by
    rw [E.injured_l' s b hb, E.injured_l s b hb]
    have hk := E.k_le b hb
    have hk0 := E.k_nonneg b
    have hw := E.w_le b hb
    by_cases hf : E.found s b
    · have he := E.found_err s b hf
      simp only [he, hf, ↓reduceIte]
      linarith
    · simp only [hf, ↓reduceIte]
      split_ifs <;> linarith
  payer_l' := E.payer_l'
  other := E.other

theorem relief_eq :
    E.toTransfer.relief = ∑ b ∈ E.injured, C.chance b * (E.k b * Courts.mass C E.found b) := by
  classical
  unfold Transfer.relief Courts.mass
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show C.prob s * (if E.found s b then E.k b else 0) = E.k b * (if E.found s b then C.prob s else 0)
  split_ifs <;> ring

theorem superior (hp : E.toTransfer.Progressive) (h : E.toTransfer.levy ≤ E.toTransfer.relief)
    (hr : 0 < E.toTransfer.relief) : C.Superior l' l :=
  E.toTransfer.superior hp h hr

theorem uncompensated_not_justified (hp : E.toTransfer.Progressive) (h : E.toTransfer.levy ≤ E.toTransfer.relief)
    (hr : 0 < E.toTransfer.relief) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (E.superior hp h hr)

theorem prefers_iff (hp : E.toTransfer.Progressive) :
    C.Prefers l' l ↔ E.toTransfer.levy ≤ E.toTransfer.relief :=
  E.toTransfer.prefers_iff hp

end ErrorComp

open Classical in

theorem mass_le_of_imp {E E' : C.State → W.Being → Prop} (h : ∀ s b, E' s b → E s b) (b : W.Being) :
    mass C E' b ≤ mass C E b := by
  unfold mass
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h1 : E' s b
  · simp only [h1, h s b h1, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact (C.prob_pos s).le
    · exact le_rfl

open Classical in

theorem mass_sub_undetected (E : C.State → W.Being → Prop) (det : C.State → Prop) (b : W.Being) :
    mass C E b - mass C (fun s b => E s b ∧ ¬ det s) b =
      mass C (fun s b => E s b ∧ det s) b := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : E s b <;> by_cases h2 : det s <;> simp [h1, h2]

def finalErr (p e : ℝ) : ℝ := p + (1 - p) * e

theorem finalErr_mono {p p' e e' : ℝ} (hp : p ≤ p') (he : e ≤ e') (he1 : e' ≤ 1) (hp1 : p' ≤ 1) :
    finalErr p e ≤ finalErr p' e' := by
  unfold finalErr
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ 1 - e),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p') (sub_nonneg.2 he)]

theorem capture_eq (p β e : ℝ) : finalErr (p + (1 - p) * β) e = finalErr p (β + (1 - β) * e) := by
  unfold finalErr
  ring

section ReformRates

variable {W : World} {C : Contract W}

theorem Reform.burden_nonneg {l l' : C.Law} (R : Reform C l l') : 0 ≤ R.burden := by
  unfold Reform.burden
  exact Finset.sum_nonneg fun j _ => mul_nonneg (C.chance_pos j).le
    (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (R.cost_nonneg s j))

theorem Reform.stake_nonneg {l l' : C.Law} (R : Reform C l l') {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) : 0 ≤ R.stake case := by
  unfold Reform.stake
  exact Finset.sum_nonneg fun b hb => mul_nonneg (mul_nonneg (C.chance_pos b).le (R.L_nonneg b hb)) (hc b hb)

theorem Reform.superior_of_rates {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hE hc hlt

theorem Reform.not_superior_of_raises {l l' : C.Law} (R : Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hE : E < E') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  R.not_superior_rates h (lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith) hs) (Reform.burden_nonneg R))

theorem Reform.not_justified_of_rates {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Reform.superior_of_rates R hp hc h hE hlt)

end ReformRates

section Mathews

def mathewsLoss (e L h : ℝ) : ℝ := e * L + h

theorem mathews_iff (e₀ e₁ L h : ℝ) : mathewsLoss e₁ L h < mathewsLoss e₀ L 0 ↔ h < (e₀ - e₁) * L := by
  unfold mathewsLoss
  constructor <;> intro h <;> nlinarith

theorem mathews_mono_stake {e₀ e₁ L L' h : ℝ} (he : e₁ ≤ e₀) (hL : L ≤ L') (hh : h < (e₀ - e₁) * L) :
    h < (e₀ - e₁) * L' := by
  nlinarith [mul_le_mul_of_nonneg_left hL (sub_nonneg.2 he)]

theorem mathews_mono_risk {e₀ e₁ e₁' L h : ℝ} (hL : 0 ≤ L) (he : e₁' ≤ e₁) (hh : h < (e₀ - e₁) * L) :
    h < (e₀ - e₁') * L := by
  nlinarith [mul_le_mul_of_nonneg_right he hL]

def preLoss (e₁ L h q D : ℝ) : ℝ := e₁ * L + h + q * D

def postLoss (e₀ e₁ L h ℓ : ℝ) : ℝ := e₁ * L + h + e₀ * ℓ

theorem pre_better_iff (e₀ e₁ L h q D ℓ : ℝ) : preLoss e₁ L h q D < postLoss e₀ e₁ L h ℓ ↔ q * D < e₀ * ℓ := by
  unfold preLoss postLoss
  constructor <;> intro h <;> linarith

theorem post_of_emergency {e₀ e₁ L h q D ℓ : ℝ} (hD : e₀ * ℓ < q * D) :
    postLoss e₀ e₁ L h ℓ < preLoss e₁ L h q D := by
  unfold preLoss postLoss
  linarith

theorem pre_vs_none_iff (e₀ e₁ L h q D : ℝ) :
    preLoss e₁ L h q D < mathewsLoss e₀ L 0 ↔ h + q * D < (e₀ - e₁) * L := by
  unfold preLoss mathewsLoss
  constructor <;> intro h <;> nlinarith

noncomputable def noReview (q L e : ℝ) : ℝ := q * min L e

noncomputable def withReview (q r L e h : ℝ) : ℝ := q * (1 - r) * min L e + h

theorem review_worth_iff (q r L e h : ℝ) : withReview q r L e h < noReview q L e ↔ h < q * r * min L e := by
  have hx : withReview q r L e h = noReview q L e - q * r * min L e + h := by
    unfold withReview noReview
    ring
  rw [hx]
  constructor <;> intro h' <;> linarith

theorem review_value_mono_exit {q r L e e' : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (he : e ≤ e') :
    q * r * min L e ≤ q * r * min L e' :=
  mul_le_mul_of_nonneg_left (min_le_min le_rfl he) (mul_nonneg hq hr)

theorem cheap_exit_review_idle {q r L e h : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hcheap : q * r * e ≤ h) :
    ¬ withReview q r L e h < noReview q L e := by
  rw [review_worth_iff]
  have := mul_le_mul_of_nonneg_left (min_le_right L e) (mul_nonneg hq hr)
  linarith

theorem sole_gate_review_iff {q r L e h : ℝ} (he : L ≤ e) :
    withReview q r L e h < noReview q L e ↔ h < q * r * L := by
  rw [review_worth_iff, min_eq_left he]

end Mathews

section ReformGap

variable {W : World} {C : Contract W}

theorem Reform.superior_of_gap {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' g : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hg0 : 0 ≤ g) (hg : g ≤ E - E') (hlt : R.burden < g * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (by linarith) hc
    (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hg (Reform.stake_nonneg R hc)))

theorem Reform.not_justified_of_gap {l l' : C.Law} (R : Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' g : ℝ}
    (h : ∀ b ∈ R.parties, mass C R.wrong b = E * case b ∧ mass C R.wrong' b = E' * case b)
    (hg0 : 0 ≤ g) (hg : g ≤ E - E') (hlt : R.burden < g * R.stake case) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Reform.superior_of_gap R hp hc h hg0 hg hlt)

theorem Reform.band_both_justified {l l' : C.Law} (R : Reform C l l') (hfeas : C.feasible = {l, l'})
    (hp : R.Progressive) (hg : 0 < R.gain) (hlt : R.gain < R.burden) : C.Justified l ∧ C.Justified l' := by
  refine ⟨R.justified_old hfeas hlt, ⟨by rw [hfeas]; exact Or.inr rfl, fun k hk => ?_⟩⟩
  rw [hfeas] at hk
  rcases hk with rfl | hk
  · exact R.not_superior_back hp hg
  · rw [Set.mem_singleton_iff.1 hk]; exact Contract.superior_irrefl _

end ReformGap

section Together

variable {W : World} {C : Contract W}

theorem together_mass {a b : W.Being} (h : ∀ s, C.bad s a ↔ C.bad s b) (x : W.Being) :
    mass C (fun s _ => C.bad s a ∧ C.bad s b) x = mass C (fun s _ => C.bad s a) x := by
  unfold mass
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases ha : C.bad s a
  · simp [ha, (h s).1 ha]
  · simp [ha]

end Together

end Lex.Courts
