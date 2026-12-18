import Lex.CheckFunding
import Lex.CoreAPGCases

open Finset Filter

namespace Lex.CheckFundingAPG

open Contract MinCascade

theorem sum_le_of_pairs_w {ι : Type*} (I : Finset ι) {φ : ℝ → ℝ} (hφ : Chooser φ) (α w w' : ι → ℝ)
    (hα : ∀ i ∈ I, 0 ≤ α i) (hsum : ∑ i ∈ I, α i * w i ≤ ∑ i ∈ I, α i * w' i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, w i < w' i → w' j < w j → w i ≤ w' j ∧ w' i ≤ w j) :
    ∑ i ∈ I, α i * φ (w i) ≤ ∑ i ∈ I, α i * φ (w' i) := by
  have e : ∀ i, w i + max (w' i - w i) 0 - max (w i - w' i) 0 = w' i := by
    intro i
    rcases le_total (w' i) (w i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have key := Checks.transfer I hφ α w (fun i => max (w' i - w i) 0) (fun i => max (w i - w' i) 0) hα
    (fun i _ => le_max_right _ _) (fun i _ => le_max_right _ _) ?_ ?_
  · have e' : ∀ i, φ (w i + max (w' i - w i) 0 - max (w i - w' i) 0) = φ (w' i) := fun i => by rw [e i]
    simp only [e'] at key
    exact key
  · have d : ∀ i, α i * max (w i - w' i) 0 = α i * max (w' i - w i) 0 - α i * (w' i - w i) := by
      intro i
      rcases le_total (w' i) (w i) with h | h
      · rw [max_eq_right (by linarith : w' i - w i ≤ 0), max_eq_left (by linarith : 0 ≤ w i - w' i)]; ring
      · rw [max_eq_left (by linarith : 0 ≤ w' i - w i), max_eq_right (by linarith : w i - w' i ≤ 0)]; ring
    rw [Finset.sum_congr rfl (fun i _ => d i), Finset.sum_sub_distrib]
    have : ∑ i ∈ I, α i * (w' i - w i) = ∑ i ∈ I, α i * w' i - ∑ i ∈ I, α i * w i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  · intro i hiI j hjI hg hd
    have hi : w i < w' i := by
      by_contra h
      rw [max_eq_right (by linarith [not_lt.1 h])] at hg
      exact lt_irrefl _ hg
    have hj : w' j < w j := by
      by_contra h
      rw [max_eq_right (by linarith [not_lt.1 h])] at hd
      exact lt_irrefl _ hd
    obtain ⟨h1, h2⟩ := hpair i hiI j hjI hi hj
    rw [max_eq_right (by linarith : w' j - w j ≤ 0), max_eq_left (by linarith : 0 ≤ w' i - w i),
      max_eq_left (by linarith : 0 ≤ w j - w' j)]
    exact ⟨by linarith, by linarith⟩

section General

variable {W : World} {C : Contract W} {l l' : C.Law} {cap : W.Being → Prop}

theorem superiorAPG_of_gap (R : ChecksOrder.EventRemedy C l l') (hp : R.Progressive) (hw : R.Worth)
    (hg : C.NoMoreNature cap l' l) : C.SuperiorAPG cap l' l :=
  superiorAPG_of_superior_gap (R.superior hp hw) hg

theorem unchecked_not_justifiedAPG_of_gap (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hg : C.NoMoreNature cap l' l) : ¬ C.JustifiedAPG cap l :=
  fun h => h.2 l' hf (superiorAPG_of_gap R hp hw hg)

theorem unchecked_not_keptAPG_of_gap (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hg : C.NoMoreNature cap l' l) {S : Set C.Law}
    (hS : ∀ m ∈ S, C.JustifiedAPG cap m) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    l ∉ OrderOfDecision C A S compt lift t :=
  fun h => unchecked_not_justifiedAPG_of_gap R hf hp hw hg (hS l h.1)

theorem unchecked_not_justifiedAPG_of_natureFree (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hl : C.NatureFree cap l) : ¬ C.JustifiedAPG cap l :=
  unchecked_not_justifiedAPG_of_gap R hf hp hw (noMoreNature_of_natureFree hl)

theorem unchecked_not_keptAPG_of_natureFree (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hl : C.NatureFree cap l) {S : Set C.Law}
    (hS : ∀ m ∈ S, C.JustifiedAPG cap m) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    l ∉ OrderOfDecision C A S compt lift t :=
  unchecked_not_keptAPG_of_gap R hf hp hw (noMoreNature_of_natureFree hl) hS A compt lift t

theorem unchecked_not_justifiedAPG_of_sep (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible)
    (hp : R.Progressive) (hw : R.Worth) (hs : C.Separating) : ¬ C.JustifiedAPG cap l :=
  unchecked_not_justifiedAPG_of_natureFree R hf hp hw (natureFree_of_sep hs cap l)

variable (C) in

def ProgressiveAPG (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  ∀ s b s' b', C.apgProfile cap (C.welfare l) s b < C.apgProfile cap (C.welfare l') s b →
    C.apgProfile cap (C.welfare l') s' b' < C.apgProfile cap (C.welfare l) s' b' →
      C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s' b' ∧
        C.apgProfile cap (C.welfare l') s b ≤ C.apgProfile cap (C.welfare l) s' b'

theorem prefersAPG_of_progressiveAPG (R : ChecksOrder.EventRemedy C l l') (hp : ProgressiveAPG C cap l l')
    (hw : R.burden ≤ R.gain) : C.PrefersAPG cap l' l := by
  filter_upwards [R.eventually_affected] with T hT φ hφ
  have h1 := valueAPG_id cap T l
  have h2 := valueAPG_id cap T l'
  have h3 := R.value_id_sub hT
  unfold valueAPG valueP at h1 h2 ⊢
  unfold value at h1 h2 h3
  simp only [id] at h1 h2 h3
  have key := sum_le_of_pairs_w (C.states ×ˢ W.upto T) hφ (fun i => C.prob i.1 * C.chance i.2)
    (fun i => C.apgProfile cap (C.welfare l) i.1 i.2) (fun i => C.apgProfile cap (C.welfare l') i.1 i.2)
    (fun i _ => (weight_pos i.1 i.2).le) (by simp only [Finset.sum_product]; linarith)
    (fun i _ j _ hi hj => hp i.1 i.2 j.1 j.2 hi hj)
  simp only [Finset.sum_product] at key
  exact key

theorem superiorAPG_of_progressiveAPG (R : ChecksOrder.EventRemedy C l l') (hp : ProgressiveAPG C cap l l')
    (hw : R.Worth) : C.SuperiorAPG cap l' l := by
  refine ⟨prefersAPG_of_progressiveAPG R hp hw.le, id, chooser_id, ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  rw [valueAPG_id, valueAPG_id]
  have := R.value_id_sub hT
  unfold ChecksOrder.EventRemedy.Worth at hw
  linarith

theorem unchecked_not_justifiedAPG_of_progressiveAPG (R : ChecksOrder.EventRemedy C l l')
    (hf : l' ∈ C.feasible) (hp : ProgressiveAPG C cap l l') (hw : R.Worth) : ¬ C.JustifiedAPG cap l :=
  fun h => h.2 l' hf (superiorAPG_of_progressiveAPG R hp hw)

theorem unchecked_not_keptAPG_of_progressiveAPG (R : ChecksOrder.EventRemedy C l l')
    (hf : l' ∈ C.feasible) (hp : ProgressiveAPG C cap l l') (hw : R.Worth) {S : Set C.Law}
    (hS : ∀ m ∈ S, C.JustifiedAPG cap m) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    l ∉ OrderOfDecision C A S compt lift t :=
  fun h => unchecked_not_justifiedAPG_of_progressiveAPG R hf hp hw (hS l h.1)

end General

section Model

open Checks.TwoOffices CheckFunding

variable {H c : ℝ} {hH : 0 ≤ H} {hc : 0 ≤ c}

theorem cmI_separating : (cmI H c hH hc).Separating := by
  intro s s' h
  have h0 := bad_iff_of_conduct h 0
  have h1 := bad_iff_of_conduct h 1
  change badT s 0 ↔ badT s' 0 at h0
  change badT s 1 ↔ badT s' 1 at h1
  rcases s with ⟨_ | _, _ | _⟩ <;> rcases s' with ⟨_ | _, _ | _⟩ <;> simp [badT] at h0 h1 ⊢

theorem justifiedAPG_iff (cap : world.Being → Prop) (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (h4 : 4 * c < H) (L : LawI) :
    (cmI H c hH hc).JustifiedAPG cap L ↔ L = rev :=
  (justifiedAPG_iff_of_sep cmI_separating cap).trans (justified_iff hc0 hc2 h4 L)

theorem unchecked_not_justifiedAPG_cmI (cap : world.Being → Prop) (hc0 : 0 < c) (hc2 : c ≤ 1 / 2)
    (h4 : 4 * c < H) (r : Bool) : ¬ (cmI H c hH hc).JustifiedAPG cap (unchecked r) := by
  rw [justifiedAPG_iff cap hc0 hc2 h4]
  simp [rev, unchecked]

theorem od_justifiedAPG (cap : world.Being → Prop) (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (h4 : 4 * c < H)
    (A : ((cmI H c hH hc).State → world.Being → ℝ) → (cmI H c hH hc).State → world.Being → ℝ)
    (compt : (cmI H c hH hc).State → world.Being → Prop)
    (lift : (cmI H c hH hc).Law → world.Being → world.Liberty → (cmI H c hH hc).Law) (t : ℝ) :
    OrderOfDecision (cmI H c hH hc) A {L | (cmI H c hH hc).JustifiedAPG cap L} compt lift t = {rev} := by
  have : {L | (cmI H c hH hc).JustifiedAPG cap L} = ({rev} : Set LawI) := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; exact justifiedAPG_iff cap hc0 hc2 h4 L
  rw [this]
  exact undom_singleton _ _

end Model

section Counter

open CoreAPGCases

noncomputable def tabC : Fin 2 → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s b =>
  if b = 1 then (if l = 1 then 3 / 4 else 1) else
    if s.2 = 1 then 3 else (if l = 1 then 1 else 0)

noncomputable abbrev M := model (Set.univ : Set (Fin 2)) tabC

noncomputable def checkC : ChecksOrder.EventRemedy M 0 1 where
  stops s := s.2 = 0
  affected := Finset.univ
  harm b := if b = 0 then 1 else 0
  cost _ b := if b = 1 then 1 / 4 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg _ b := by split_ifs <;> norm_num
  harm_out b hb := absurd (Finset.mem_univ b) hb
  cost_out _ b hb := absurd (Finset.mem_univ b) hb
  welfare_eq s b := by
    change tabC 1 s b = tabC 0 s b + _ - _
    obtain ⟨i, e⟩ := s
    fin_cases b <;> fin_cases e <;> simp [tabC] <;> norm_num

theorem checkC_progressive : checkC.Progressive := by
  intro s b s' b' h1 h2
  obtain ⟨i, e⟩ := s
  obtain ⟨i', e'⟩ := s'
  simp only [ChecksOrder.EventRemedy.prevented, checkC] at h1 h2 ⊢
  change _ < (if b' = 1 then (1 / 4 : ℝ) else 0) at h2
  change tabC 0 (i, e) b ≤ tabC 1 (i', e') b' ∧ tabC 0 (i, e) b + _ ≤ tabC 0 (i', e') b' + _
  fin_cases b <;> fin_cases b' <;> fin_cases e <;> fin_cases e' <;> simp [tabC] at h1 h2 ⊢ <;> norm_num

theorem checkC_worth : checkC.Worth := by
  unfold ChecksOrder.EventRemedy.Worth ChecksOrder.EventRemedy.burden ChecksOrder.EventRemedy.gain
    ChecksOrder.EventRemedy.prevented
  simp only [checkC, one_mul]
  simp [Fin.sum_univ_two]
  decide

theorem valueAPG_min (T : ℕ) (l : Fin 2) :
    M.valueAPG cap0 T (fun x => min x 1) l = if l = 1 then 7 else 8 := by
  unfold valueAPG
  rw [valueP_eq4]
  simp only [apg0, apg1]
  fin_cases l <;> simp [tabC] <;> norm_num

theorem counterexample :
    checkC.Progressive ∧ checkC.Worth ∧ ¬ M.Justified 0 ∧ ¬ M.SuperiorAPG cap0 1 0 ∧ M.JustifiedAPG cap0 0 := by
  have hns : ¬ M.SuperiorAPG cap0 1 0 := by
    rintro ⟨hp, -⟩
    obtain ⟨T, hT⟩ := hp.exists
    have := hT (fun x => min x 1) (chooser_min 1)
    rw [valueAPG_min, valueAPG_min] at this
    norm_num at this
  refine ⟨checkC_progressive, checkC_worth,
    CheckFunding.unchecked_not_justified checkC (Set.mem_univ _) checkC_progressive checkC_worth, hns,
    Set.mem_univ _, fun l' _ hs => ?_⟩
  fin_cases l'
  · obtain ⟨-, φ, -, h2⟩ := hs
    obtain ⟨T, hT⟩ := h2.exists
    exact lt_irrefl _ hT
  · exact hns hs

end Counter

end Lex.CheckFundingAPG
