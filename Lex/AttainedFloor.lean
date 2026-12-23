import Lex.SplitIdentify
import Lex.GaarPlans
import Lex.FloorScope
import Lex.TaxMoneyPairs

namespace Lex.AttainedFloor

open Contract MinCascade Set Finset

section Averaged

variable {W : World} {C : Contract W}

theorem apgProfile_ge {cap : W.Being → Prop} {l : C.Law} {t : ℝ} (h : Floor C t l) (s : C.State) (b : W.Being) :
    t ≤ C.apgProfile cap (C.welfare l) s b := by
  unfold Contract.apgProfile
  split_ifs
  · rw [Contract.conductPart_eq, le_div_iff₀ (Contract.classWeight_pos s)]
    unfold Contract.classSum Contract.classWeight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h x b) (C.prob_pos x).le
  · exact h s b

theorem ge_of_prefersP {w w' : C.State → W.Being → ℝ} {t : ℝ} (h : PrefersP C w w') (hw : ∀ s b, t ≤ w' s b)
    (s : C.State) (b : W.Being) : t ≤ w s b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hg⟩ := ((h.apply (fun x => min x t) (chooser_min t)).and
    (Filter.eventually_ge_atTop (W.gen b))).exists
  refine absurd hT (not_le.2 ?_)
  unfold Contract.valueP
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s, C.mem_states s, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s b).le
    dsimp only
    rw [min_eq_right (hw s b)]
    exact min_le_right _ _
  · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b, W.mem_upto.2 hg, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s b).le
      dsimp only
      rw [min_eq_right (hw s b)]
      exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s b)
      dsimp only
      rw [min_eq_right (hw s b), min_eq_left hlt.le]
      exact hlt

theorem exists_justifiedAPG_floor (cap : W.Being → Prop) (hfin : C.feasible.Finite)
    (hN : ∀ l, C.JustifiedAPG cap l → C.NatureFree cap l) {t : ℝ} (h : ∃ l ∈ C.feasible, Floor C t l) :
    ∃ l, C.JustifiedAPG cap l ∧ Floor C t l := by
  obtain ⟨l₀, hl₀, hf₀⟩ := h
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above (fun l l' : C.Law => C.SuperiorAPG cap l l')
    (fun l h => CoreOD.superiorP_irrefl _ h) (fun _ _ _ h₁ h₂ => CoreOD.superiorP_trans h₁ h₂) hfin hl₀
  have hj : C.JustifiedAPG cap m := ⟨hm, hmax⟩
  refine ⟨m, hj, ?_⟩
  rcases hm0 with rfl | hsup
  · exact hf₀
  · intro s b
    have := ge_of_prefersP hsup.1 (apgProfile_ge (cap := cap) hf₀) s b
    rwa [Contract.apgProfile_of_natureFree (hN m hj)] at this

theorem sustainable_of_justified_pairAPG (cap : W.Being → Prop) (hfin : C.feasible.Finite) {a b : C.Law}
    (hJ : {k | C.JustifiedAPG cap k} = {a, b}) (ha : C.NatureFree cap a) (hb : C.NatureFree cap b) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hle : ma ≤ mb) :
    Sustainable.SustainableLevel C mb := by
  have hmem : ∀ k, C.JustifiedAPG cap k ↔ k = a ∨ k = b := fun k => by
    have := Set.ext_iff.1 hJ k
    simpa using this
  have hN : ∀ l, C.JustifiedAPG cap l → C.NatureFree cap l := fun l hl => by
    rcases (hmem l).1 hl with rfl | rfl <;> assumption
  refine ⟨⟨b, ((hmem b).2 (Or.inr rfl)).1, (hfb mb).2 le_rfl⟩, fun l hl t' hf => ?_⟩
  obtain ⟨k, hk, hfk⟩ := exists_justifiedAPG_floor cap hfin hN ⟨l, hl, hf⟩
  rcases (hmem k).1 hk with rfl | rfl
  · exact ((hfa t').1 hfk).trans hle
  · exact (hfb t').1 hfk

end Averaged

namespace I13

open Identify SplitIdentify

def met : Set SplitIdentify.Completion := {ω | ω.2 = false}

theorem guaranteed_eq : guaranteed met kept = {Law2.act} := by
  ext v
  simp only [guaranteed, met, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have := h (false, false) rfl
    simpa [kept] using this
  · rintro rfl ⟨l, f⟩ hf
    cases f
    · cases l <;> simp [kept]
    · exact absurd hf (by simp)

theorem possible_eq : possible met kept = Set.univ := by
  ext v
  simp only [possible, met, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
  exact ⟨(true, false), rfl, by cases v <;> simp [kept]⟩

theorem selects_empty : Selects met obs kept ∅ :=
  (selects_empty_iff ⟨(false, false), rfl⟩).2 ⟨Law2.act, by rw [guaranteed_eq]; rfl⟩

theorem settles_kept_iff (T : Set Fact) : Settles met obs kept T ↔ Fact.loss ∈ T := by
  constructor
  · intro h
    by_contra hn
    exact kept_ne_ff_tf (h (false, false) rfl (true, false) rfl fun f hf => by
      cases f
      · exact absurd hf hn
      · rfl)
  · rintro hl ⟨l₁, f₁⟩ h₁ ⟨l₂, f₂⟩ h₂ hag
    have h := hag Fact.loss hl
    simp only [met, Set.mem_ofPred_eq, obs] at h₁ h₂ h
    subst h₁ h₂ h
    rfl

theorem minSettling_loss :
    MinSettling (Ωk := met) (obs := obs) (ans := kept) cost {Fact.loss} ∧
      ∑ f ∈ ({Fact.loss} : Finset Fact), cost f = 4 := by
  refine ⟨⟨(settles_kept_iff _).2 (by simp), fun T' hT' => ?_⟩, by simp [cost]⟩
  have h : Fact.loss ∈ T' := by simpa using (settles_kept_iff _).1 hT'
  exact Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.2 h)

end I13

namespace X39

open Identify GaarPlans

def met : Set GaarPlans.Completion := {ω | ω.2 = true}

theorem P_eq {ω : GaarPlans.Completion} (h : ω ∈ met) : P ω = {GaarPlans.Law.rule} := by
  obtain ⟨l, f⟩ := ω
  simp only [met, Set.mem_ofPred_eq] at h
  subst h
  cases l <;> rfl

theorem settles_empty : Settles met obs P ∅ := fun _ h₁ _ h₂ _ => by rw [P_eq h₁, P_eq h₂]

end X39

end Lex.AttainedFloor
