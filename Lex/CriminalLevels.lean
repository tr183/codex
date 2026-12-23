import Lex.WeightedSides
import Lex.OrdinalSuffering
import Lex.CriminalGaps
import Lex.GroupLift
import Lex.WrongfulConvictions

open Filter

namespace Lex.CriminalLevels

open Contract MinCascade Finset

variable {W : World} {C : Contract W}

section Lead

open RetreatRegion

theorem retreat_lead {lS lR : C.Law} {att vic : C.State → W.Being} {c f w δ : ℝ}
    (h : RetreatAt C lS lR att vic c f w (w + δ)) (hδ : 0 ≤ δ) (hc : 0 < c) (hf : 0 < f)
    (hF : 0 < foughtMass C lS lR att vic c f w (w + δ)) :
    (C.Prefers lR lS ↔ attackMass C lS lR att vic c f w (w + δ) * c ≤ foughtMass C lS lR att vic c f w (w + δ) * f) ∧
      (C.Prefers lS lR ↔ f + δ ≤ c) ∧
      (¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR ↔
        foughtMass C lS lR att vic c f w (w + δ) * f < attackMass C lS lR att vic c f w (w + δ) * c ∧ c < f + δ) := by
  obtain ⟨e1, e2, -, -⟩ := retreat_exact h hc.le hf.le
  have hFM := foughtMass_le (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := w)
    (wD := w + δ)
  set F := foughtMass C lS lR att vic c f w (w + δ)
  set M := attackMass C lS lR att vic c f w (w + δ)
  have hM : 0 < M := hF.trans_le hFM
  have k1 : C.Prefers lR lS ↔ M * c ≤ F * f := by
    rw [e1]
    unfold GainCovers
    rw [show max (w - (w + δ)) 0 = 0 from max_eq_right (by linarith), sub_zero]
    constructor
    · rintro (h0 | h0)
      · exact absurd h0 (mul_pos hM hc).ne'
      · exact h0.2
    · intro k
      refine Or.inr ⟨?_, k⟩
      have : c ≤ f := by
        by_contra hn
        push Not at hn
        nlinarith [mul_le_mul_of_nonneg_right hFM hf.le, mul_lt_mul_of_pos_left hn hM]
      linarith
  have k2 : C.Prefers lS lR ↔ f + δ ≤ c := by
    rw [e2]
    unfold GainCovers
    rw [show max (w + δ - w) 0 = δ by rw [add_sub_cancel_left]; exact max_eq_left hδ]
    constructor
    · rintro (h0 | h0)
      · exact absurd h0 (mul_pos hF hf).ne'
      · linarith [h0.1]
    · intro k
      refine Or.inr ⟨by linarith, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right hFM hf.le, mul_le_mul_of_nonneg_left (show f ≤ c - δ by linarith) hM.le]
  exact ⟨k1, k2, by rw [k1, k2, not_le, not_le]⟩

end Lead

section Review

open WeightedSides

variable {none review : C.Law} {D P : C.State → Finset W.Being} {wd wp L κ t : ℝ}

theorem review_rejected_iff (h : LawSides C none review D P (wd - L) wp wd (wp - κ)) (hD : 0 < mass C D) (hL : 0 < L)
    (hκ : 0 < κ) :
    (C.Prefers none review ↔ wp - κ ≤ wd - L ∧ mass C D * L ≤ mass C P * (κ - max (wp - wd) 0)) ∧
      (C.Superior none review ↔ (wp - κ ≤ wd - L ∧ mass C D * L ≤ mass C P * (κ - max (wp - wd) 0)) ∧
        ¬ C.Prefers review none) := by
  have e : C.Prefers none review ↔ wp - κ ≤ wd - L ∧ mass C D * L ≤ mass C P * (κ - max (wp - wd) 0) := by
    rw [WeightedSides.prefers_iff h hD (by linarith) (by linarith), sub_sub_cancel]
    have : min wp wd - (wp - κ) = κ - max (wp - wd) 0 := by
      rcases le_total wp wd with q | q
      · rw [min_eq_left q, max_eq_right (by linarith)]; ring
      · rw [min_eq_right q, max_eq_left (by linarith)]; ring
    rw [this]
  exact ⟨e, by rw [WeightedSides.superior_iff_not h, e]⟩

variable {compt : C.State → W.Being → Prop}

theorem review_kept (h : LawSides C none review D P (wd - L) wp wd (wp - κ)) (hL : 0 < L)
    (hfree : ∀ x y, C.free review x y) (hR : RightsTest C review ↔ RightsTest C none)
    (hS : SuperiorP C (negS C review) (negS C none)) (hx : ¬ C.Prefers none review) :
    ((∃ s x, C.welfare none s x ≤ wp - κ) → OrderOfDecision C id {review, none} compt t = {review}) ∧
      ((∃ s, (P s).Nonempty) → wp - κ < t → Floor C t none →
        OrderOfDecision C id {review, none} compt t = {review, none}) := by
  have k := OrdinalSuffering.plain_sup (compt := compt) (t := t) hfree hR hS hx
  constructor
  · rintro ⟨s₀, x₀, h0⟩
    refine k.1 ?_
    by_cases hf : Floor C t none
    · refine Or.inl fun s x => ?_
      by_cases hxD : x ∈ D s
      · have e := h.fst_u s x hxD
        have := hf s x
        rw [h.fst_v s x hxD]; linarith
      · by_cases hxP : x ∈ P s
        · rw [h.snd_v s x hxP]; exact (hf s₀ x₀).trans h0
        · rw [← h.others s x hxD hxP]; exact hf s x
    · exact Or.inr hf
  · rintro ⟨s, x, hx'⟩ hlt hf
    refine k.2 hf fun hr => ?_
    have := hr s x
    rw [h.snd_v s x hx'] at this
    linarith

end Review

theorem controller_deterred_iff {α g s π π₀ K c F : ℝ} :
    g - α * (π * (K + c * F)) - s ≤ -(α * (π₀ * (c * F))) ↔
      g - α * WrongfulConvictions.extraCost π π₀ K c F ≤ s := by
  unfold WrongfulConvictions.extraCost
  constructor <;> intro h <;> linarith

theorem added_numbers : (1 / 2 : ℝ) * (100 + 1 * 40) = 70 ∧ (1 / 5 : ℝ) * (1 * 40) = 8 ∧
    WrongfulConvictions.extraCost (1 / 2) (1 / 5) 100 1 40 = 62 ∧
    ∀ s : ℝ, (70 - 1 / 2 * (1 / 2 * (100 + 1 * 40)) - s ≤ -(1 / 2 * (1 / 5 * (1 * 40))) ↔ 39 ≤ s) := by
  refine ⟨by norm_num, by norm_num, by unfold WrongfulConvictions.extraCost; norm_num, fun s => ?_⟩
  constructor <;> intro h <;> linarith

section Fine

variable (P : CriminalGaps.FundN C)

theorem fine_equal_best {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hguilty : ∀ s, P.convicted F s → P.commits F s)
    (heq : ∀ j ∈ P.payers, P.wP j - P.share j * (P.harm - F') = P.wO - F') :
    C.Prefers (P.law F') (P.law F) ∧ ((∃ s, P.convicted F s) → F ≠ F' → C.Superior (P.law F') (P.law F)) := by
  classical

  have on : ∀ s, P.convicted F s → P.off F s = P.wO - F ∧ P.off F' s = P.wO - F' ∧
      ∀ j ∈ P.payers, P.pay F' s j = P.wO - F' ∧ P.pay F s j = P.wO - F' + P.share j * (F - F') := by
    intro s h
    have h' := (hv s).2 h
    have k := hguilty s h
    have k' := (hc s).2 k
    refine ⟨by simp [CriminalGaps.FundN.off, h], by simp [CriminalGaps.FundN.off, h'], fun j hj => ?_⟩
    have e := heq j hj
    refine ⟨by simp only [CriminalGaps.FundN.pay, h', k', ite_true]; exact e, ?_⟩
    simp only [CriminalGaps.FundN.pay, h, k, ite_true]
    linarith
  have off' : ∀ s, ¬ P.convicted F s → P.off F' s = P.off F s ∧ ∀ j ∈ P.payers, P.pay F' s j = P.pay F s j := by
    intro s h
    have h' : ¬ P.convicted F' s := fun k => h ((hv s).1 k)
    refine ⟨by simp [CriminalGaps.FundN.off, h, h'], fun j _ => ?_⟩
    simp only [CriminalGaps.FundN.pay, h, h', ite_false, hc s]
  have term : ∀ φ, Chooser φ → ∀ s, 0 ≤ (φ (P.off F' s) - φ (P.off F s)) +
      ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j)) := by
    intro φ hφ s
    by_cases h : P.convicted F s
    · obtain ⟨e1, e2, e3⟩ := on s h
      obtain ⟨k, -, hk⟩ := chooser_supergradient hφ (P.wO - F')
      have h1 := hk (P.wO - F)
      have h2 : ∑ j ∈ P.payers, -(k * (P.share j * (F - F'))) ≤ ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j)) :=
        sum_le_sum fun j hj => by
          rw [(e3 j hj).1, (e3 j hj).2]
          have := hk (P.wO - F' + P.share j * (F - F'))
          rw [add_sub_cancel_left] at this
          linarith
      have h3 : ∑ j ∈ P.payers, -(k * (P.share j * (F - F'))) = -(k * (F - F')) := by
        rw [sum_neg_distrib, ← mul_sum, ← sum_mul, P.share_sum, one_mul]
      rw [e1, e2]
      nlinarith
    · obtain ⟨e1, e2⟩ := off' s h
      rw [e1, sub_self, zero_add]
      exact sum_nonneg fun j hj => by rw [e2 j hj, sub_self]
  have nn : ∀ φ, Chooser φ → 0 ≤ Contract.delta C (insert P.offender P.payers) φ (P.law F') (P.law F) := fun φ hφ => by
    rw [P.delta_eq hF hF']
    exact mul_nonneg (C.chance_pos _).le (sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (term φ hφ s))
  refine ⟨Contract.prefers_of_delta _ (P.outside hF hF') nn, ?_⟩
  rintro ⟨s₀, h₀⟩ hne
  refine (BurdensFunds.superior_iff_delta _ (P.outside hF hF')).2 ⟨nn, _, chooser_min (P.wO - F'), ?_⟩
  rw [P.delta_eq hF hF']
  refine mul_pos (C.chance_pos _) (sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (term _ (chooser_min _) s))
    ⟨s₀, C.mem_states s₀, mul_pos (C.prob_pos s₀) ?_⟩)
  obtain ⟨e1, e2, e3⟩ := on s₀ h₀
  have tl : ∀ j ∈ P.payers, 0 ≤ min (P.pay F' s₀ j) (P.wO - F') - min (P.pay F s₀ j) (P.wO - F') := fun j hj => by
    rw [(e3 j hj).1, min_self]; exact sub_nonneg.2 (min_le_right _ _)
  rw [e1, e2, min_self]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·
    have h1 : min (P.wO - F) (P.wO - F') = P.wO - F' := min_eq_right (by linarith)
    rw [h1, sub_self, zero_add]
    obtain ⟨j, hj, hs⟩ : ∃ j ∈ P.payers, 0 < P.share j := by
      by_contra hn
      push Not at hn
      have := sum_nonpos hn
      rw [P.share_sum] at this
      linarith
    refine sum_pos' tl ⟨j, hj, ?_⟩
    rw [(e3 j hj).1, (e3 j hj).2, min_self, min_eq_left (by nlinarith)]
    nlinarith
  · have h1 : min (P.wO - F) (P.wO - F') = P.wO - F := min_eq_left (by linarith)
    rw [h1]
    have := sum_nonneg tl
    linarith

theorem equal_fine_iff {k wo wp R F : ℝ} (hk : 0 < k) :
    (wp - 1 / k * (R - F) = wo - F ↔ F = (k * (wo - wp) + R) / (k + 1)) ∧
      (wp - 1 / 1 * (R - F) = wo - F ↔ F = (R + wo - wp) / 2) := by
  constructor
  · rw [eq_div_iff (by linarith)]
    constructor
    · intro h
      have := congrArg (· * k) h
      field_simp at this
      linarith
    · intro h
      field_simp
      linarith
  · constructor <;> intro h <;> linarith

theorem fine_numbers : ((60 - 20) + 100 - 100 : ℝ) / 2 = 20 ∧ (100 - 20 : ℝ) = 80 ∧ (100 - ((60 - 20) - 20) : ℝ) = 80 ∧
    (100 - 30 : ℝ) = 70 ∧ (100 - ((60 - 20) - 30) : ℝ) = 90 ∧ (∀ φ, Chooser φ → φ 70 + φ 90 ≤ φ 80 + φ 80) ∧
    ∃ φ, Chooser φ ∧ φ 70 + φ 90 < φ 80 + φ 80 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun φ hφ => ?_, _, chooser_min 80, ?_⟩
  · obtain ⟨k, -, hk⟩ := chooser_supergradient hφ 80
    linarith [hk 70, hk 90]
  · norm_num

end Fine

theorem barred_not_kept {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ} {d d' : C.Law} {b : W.Being} {x : W.Liberty} (hb : ¬ C.free d b x)
    (hl : ExactLift C d b x d') (hf : d' ∈ C.feasible) (hS : d' ∈ S) (hw : C.welfare d' = C.welfare d)
    (hs : negS C d' = negS C d) (hF : FreedomTest C compt d') (hT : AlikeReading.TiedAlike C A d' d) :
    d ∉ OrderOfDecision C A S compt t := by
  rintro ⟨-, hnd⟩
  have hu : ∃ᶠ T in atTop, 0 ≤ GroupLift.change C T d d' := by
    refine (Eventually.of_forall fun T => ?_).frequently
    unfold GroupLift.change Contract.value
    rw [hw, sub_self]
  have fd : ¬ FreedomTest C compt d := GroupLift.fails_of_lift hb hl hf hu
  refine hnd d' hS ⟨fun P hP hPd => ?_, FreedomTest C compt, ?_, hF, fd⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · intro l hlS hsup
      have := hPd l hlS (by rw [← hs]; exact hsup)
      unfold ExcusedV at this ⊢
      rwa [hw]
    · exact absurd hPd fd
    · exact (AlikeReading.rightsTestR_congr hl.holds_eq hT).2 hPd
    · intro s c
      rw [hw]; exact hPd s c
  · exact (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))

section Checked

variable {c u : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

def NoLower (C : Contract W) (c u : C.Law) : Prop :=
  ∀ s x, C.welfare u s x ≤ C.welfare c s x ∨ ∃ s' x', C.welfare u s' x' ≤ C.welfare c s x

theorem NoLower.floor (h : NoLower C c u) (hf : Floor C t u) : Floor C t c := fun s x => by
  rcases h s x with k | ⟨s', x', k⟩
  · exact (hf s x).trans k
  · exact (hf s' x').trans k

theorem checked_alone (hfree : ∀ x y, C.free c x y) (hR : RightsTest C c ↔ RightsTest C u)
    (hS : SuperiorP C (negS C c) (negS C u)) (hx : ¬ C.Prefers u c) (hlow : NoLower C c u) :
    OrderOfDecision C id {c, u} compt t = {c} := by
  refine (OrdinalSuffering.plain_sup (compt := compt) (t := t) hfree hR hS hx).1 ?_
  by_cases h : Floor C t u
  · exact Or.inl (hlow.floor h)
  · exact Or.inr h

theorem checked_goods {mc mu : ℝ} (hfc : ∀ x y, C.free c x y) (hfu : ∀ x y, C.free u x y)
    (hR : RightsTest C c ↔ RightsTest C u) (hS : negS C c = negS C u) (hmc : ∀ r : ℝ, Floor C r c ↔ r ≤ mc)
    (hmu : ∀ r : ℝ, Floor C r u ↔ r ≤ mu) :
    (mc = mu → OrderOfDecision C id {c, u} compt (max mc mu) = {c, u}) ∧
      (mu < mc → OrderOfDecision C id {c, u} compt (max mc mu) = {c}) ∧
      (mc < mu → OrderOfDecision C id {c, u} compt (max mc mu) = {u}) := by
  have n1 : ¬ SuperiorP C (negS C c) (negS C u) := hS ▸ ConstRangesPairs.superiorP_irrefl _
  have n2 : ¬ SuperiorP C (negS C u) (negS C c) := hS ▸ ConstRangesPairs.superiorP_irrefl _
  have k1 := OrdinalSuffering.plain_neither (compt := compt) (t := max mc mu) hfc hfu hR n1 n2
  have k2 := OrdinalSuffering.plain_neither (compt := compt) (t := max mc mu) hfu hfc hR.symm n2 n1
  refine ⟨fun h => k1.1 (by rw [hmc, hmu, h]), fun h => ?_, fun h => ?_⟩
  · rw [max_eq_left h.le] at k1 ⊢
    exact k1.2 ((hmc _).2 le_rfl) fun k => absurd ((hmu _).1 k) (not_le.2 h)
  · rw [max_eq_right h.le] at k2 ⊢
    rw [Set.pair_comm]
    exact k2.2 ((hmu _).2 le_rfl) fun k => absurd ((hmc _).1 k) (not_le.2 h)

end Checked

section Sharing

variable {m l : C.Law} {N : Finset W.Being} {base : C.State → W.Being → ℝ} {M : C.State → ℝ}

theorem cost_cutoff {x y b : W.Being → ℝ} {r : ℝ} (hy : ∀ i ∈ N, y i ≤ b i)
    (hx : ∀ i ∈ N, x i = r ∨ (b i ≤ r ∧ x i = b i)) (hsum : ∑ i ∈ N, x i = ∑ i ∈ N, y i) :
    (∀ z, ∑ i ∈ N, min (y i) z ≤ ∑ i ∈ N, min (x i) z) ∧
      ((∃ i ∈ N, x i ≠ y i) → ∑ i ∈ N, min (y i) r < ∑ i ∈ N, min (x i) r) := by
  have hle : ∀ i ∈ N, x i ≤ r := fun i hi => by rcases hx i hi with h | h; exacts [h.le, h.2.le.trans h.1]
  constructor
  · intro z
    rcases le_total r z with hz | hz
    · calc _ ≤ ∑ i ∈ N, y i := sum_le_sum fun i _ => min_le_left _ _
        _ = ∑ i ∈ N, x i := hsum.symm
        _ = _ := sum_congr rfl fun i hi => (min_eq_left ((hle i hi).trans hz)).symm
    · refine sum_le_sum fun i hi => ?_
      rcases hx i hi with h | h
      · rw [h, min_eq_right hz]; exact min_le_right _ _
      · rw [h.2]; exact min_le_min (hy i hi) le_rfl
  · rintro ⟨i, hi, hne⟩
    have ex : ∑ i ∈ N, min (x i) r = ∑ i ∈ N, y i := by
      rw [← hsum]; exact sum_congr rfl fun i hi => min_eq_left (hle i hi)
    rw [ex]

    obtain ⟨j, hj, hlt⟩ : ∃ j ∈ N, x j < y j := by
      by_contra hn
      push Not at hn
      have : ∑ i ∈ N, y i < ∑ i ∈ N, x i := sum_lt_sum hn ⟨i, hi, lt_of_le_of_ne (hn i hi) (Ne.symm hne)⟩
      linarith
    refine sum_lt_sum (fun i _ => min_le_left _ _) ⟨j, hj, ?_⟩
    rcases hx j hj with h | h
    · rw [min_eq_right (by linarith)]; linarith
    · linarith [hy j hj, h.2]

theorem gain_cutoff {x y b : W.Being → ℝ} {r : ℝ} (hy : ∀ i ∈ N, b i ≤ y i)
    (hx : ∀ i ∈ N, x i = r ∨ (r ≤ b i ∧ x i = b i)) (hsum : ∑ i ∈ N, x i = ∑ i ∈ N, y i) :
    (∀ z, ∑ i ∈ N, min (y i) z ≤ ∑ i ∈ N, min (x i) z) ∧
      ((∃ i ∈ N, x i ≠ y i) → ∑ i ∈ N, min (y i) r < ∑ i ∈ N, min (x i) r) := by
  have hge : ∀ i ∈ N, r ≤ x i := fun i hi => by rcases hx i hi with h | h; exacts [h.ge, h.2 ▸ h.1]
  constructor
  · intro z
    rcases le_total z r with hz | hz
    · exact sum_le_sum fun i hi => by rw [min_eq_right (hz.trans (hge i hi))]; exact min_le_right _ _
    · have : ∑ i ∈ N, (min (y i) z - min (x i) z) ≤ ∑ i ∈ N, (y i - x i) := by
        refine sum_le_sum fun i hi => ?_
        rcases hx i hi with h | h
        · rw [h, min_eq_left hz]; linarith [min_le_left (y i) z]
        · have hh := hy i hi
          rw [h.2]
          rcases le_total (b i) z with q | q
          · rw [min_eq_left q]; linarith [min_le_left (y i) z]
          · rw [min_eq_right q, min_eq_right (q.trans hh)]; linarith
      rw [sum_sub_distrib, sum_sub_distrib, hsum] at this
      linarith
  · rintro ⟨i, hi, hne⟩
    have ex : ∑ i ∈ N, min (x i) r = ∑ i ∈ N, r := sum_congr rfl fun i hi => min_eq_right (hge i hi)
    rw [ex]
    obtain ⟨j, hj, hlt⟩ : ∃ j ∈ N, y j < x j := by
      by_contra hn
      push Not at hn
      have : ∑ i ∈ N, x i < ∑ i ∈ N, y i := sum_lt_sum hn ⟨i, hi, lt_of_le_of_ne (hn i hi) hne⟩
      linarith
    refine sum_lt_sum (fun i _ => min_le_right _ _) ⟨j, hj, ?_⟩
    rcases hx j hj with h | h
    · rw [min_eq_left (by linarith)]; linarith
    · linarith [hy j hj, h.2]

theorem share_of_cutoff (hch : ∀ i ∈ N, ∀ j ∈ N, C.chance i = C.chance j)
    (hout : ∀ s x, x ∉ N → C.welfare m s x = C.welfare l s x)
    (h1 : ∀ s, ∀ z, ∑ i ∈ N, min (C.welfare l s i) z ≤ ∑ i ∈ N, min (C.welfare m s i) z)
    (h2 : ∀ s, (∃ i ∈ N, C.welfare m s i ≠ C.welfare l s i) →
      ∑ i ∈ N, min (C.welfare l s i) (M s) < ∑ i ∈ N, min (C.welfare m s i) (M s)) :
    C.Prefers m l ∧ ((∃ s, ∃ i ∈ N, C.welfare m s i ≠ C.welfare l s i) → C.Superior m l) := by
  classical
  rcases N.eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
  · subst he
    refine ⟨Contract.prefers_of_delta ∅ (fun s b _ => hout s b (by simp)) fun φ _ => by simp [Contract.delta], ?_⟩
    rintro ⟨s, i, hi, -⟩; simp at hi
  have term : ∀ φ : ℝ → ℝ, ∀ s, ∑ i ∈ N, C.prob s * C.chance i * (φ (C.welfare m s i) - φ (C.welfare l s i)) =
      C.prob s * C.chance i₀ * (∑ i ∈ N, φ (C.welfare m s i) - ∑ i ∈ N, φ (C.welfare l s i)) := fun φ s => by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i hi => by rw [hch i hi i₀ hi₀]
  have all : ∀ φ, Chooser φ → ∀ s, ∑ i ∈ N, φ (C.welfare l s i) ≤ ∑ i ∈ N, φ (C.welfare m s i) := fun φ hφ s => by
    have := Chooser.chooser_le_of_breakpoints N (fun _ => 1) (C.welfare m s) (C.welfare l s)
      (fun z _ => by simpa only [one_mul] using h1 s z) φ hφ
    simpa only [one_mul] using this
  have nn : ∀ φ, Chooser φ → 0 ≤ Contract.delta C N φ m l := fun φ hφ => by
    unfold Contract.delta
    refine sum_nonneg fun s _ => ?_
    rw [term]
    exact mul_nonneg (Contract.weight_pos s i₀).le (sub_nonneg.2 (all φ hφ s))
  refine ⟨Contract.prefers_of_delta N hout nn, ?_⟩
  rintro ⟨s₀, hs₀⟩
  refine (BurdensFunds.superior_iff_delta N hout).2 ⟨nn, _, chooser_min (M s₀), ?_⟩
  unfold Contract.delta
  refine sum_pos' (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact le_of_le_of_eq (mul_nonneg (Contract.weight_pos s i₀).le (sub_nonneg.2 (all _ (chooser_min (M s₀)) s)))
      (term (fun x => min x (M s₀)) s).symm
  · exact lt_of_lt_of_eq (mul_pos (Contract.weight_pos s₀ i₀) (sub_pos.2 (h2 s₀ hs₀)))
      (term (fun x => min x (M s₀)) s₀).symm

theorem share_cost (hch : ∀ i ∈ N, ∀ j ∈ N, C.chance i = C.chance j)
    (hout : ∀ s x, x ∉ N → C.welfare m s x = C.welfare l s x) (hl : ∀ s, ∀ i ∈ N, C.welfare l s i ≤ base s i)
    (hm : ∀ s, ∀ i ∈ N, C.welfare m s i = M s ∨ (base s i ≤ M s ∧ C.welfare m s i = base s i))
    (hsum : ∀ s, ∑ i ∈ N, C.welfare m s i = ∑ i ∈ N, C.welfare l s i) :
    C.Prefers m l ∧ ((∃ s, ∃ i ∈ N, C.welfare m s i ≠ C.welfare l s i) → C.Superior m l) :=
  share_of_cutoff (M := M) hch hout (fun s => (cost_cutoff (hl s) (hm s) (hsum s)).1)
    fun s => (cost_cutoff (hl s) (hm s) (hsum s)).2

theorem share_gain (hch : ∀ i ∈ N, ∀ j ∈ N, C.chance i = C.chance j)
    (hout : ∀ s x, x ∉ N → C.welfare m s x = C.welfare l s x) (hl : ∀ s, ∀ i ∈ N, base s i ≤ C.welfare l s i)
    (hm : ∀ s, ∀ i ∈ N, C.welfare m s i = M s ∨ (M s ≤ base s i ∧ C.welfare m s i = base s i))
    (hsum : ∀ s, ∑ i ∈ N, C.welfare m s i = ∑ i ∈ N, C.welfare l s i) :
    C.Prefers m l ∧ ((∃ s, ∃ i ∈ N, C.welfare m s i ≠ C.welfare l s i) → C.Superior m l) :=
  share_of_cutoff (M := M) hch hout (fun s => (gain_cutoff (hl s) (hm s) (hsum s)).1)
    fun s => (gain_cutoff (hl s) (hm s) (hsum s)).2

end Sharing

namespace Example

open Lex.Checks.TwoOffices (world)

noncomputable def est (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 3 else 3 / 2) else if b = 1 then (if l then 3 else 9 / 2) else 0

theorem estate : (SmallTable.mk est).Superior true false := by
  refine (share_gain (C := SmallTable.mk est) (N := ({0, 1} : Finset (Fin 5))) (m := true) (l := false)
    (base := fun _ (b : Fin 5) => if b = 1 then 3 else 0) (M := fun _ => 3) (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_).2
    ⟨(0 : Fin 3), (0 : Fin 5), by simp, ?_⟩
  · show ∀ (s : Fin 3) (x : Fin 5), x ∉ ({0, 1} : Finset (Fin 5)) → est true s x = est false s x
    intro s x hx; fin_cases x <;> simp_all [est]
  · show ∀ (s : Fin 3), ∀ x ∈ ({0, 1} : Finset (Fin 5)), (if x = 1 then (3 : ℝ) else 0) ≤ est false s x
    intro s x hx; fin_cases x <;> simp_all [est] <;> norm_num
  · show ∀ (s : Fin 3), ∀ x ∈ ({0, 1} : Finset (Fin 5)), est true s x = 3 ∨ _
    intro s x hx; left; fin_cases x <;> simp_all [est]
  · show ∀ (s : Fin 3), ∑ x ∈ ({0, 1} : Finset (Fin 5)), est true s x = ∑ x ∈ ({0, 1} : Finset (Fin 5)), est false s x
    intro s
    rw [sum_pair (by decide), sum_pair (by decide)]
    simp [est]; norm_num
  · show est true 0 0 ≠ est false 0 0
    simp only [est, ite_true, Bool.false_eq_true, ite_false]; norm_num

end Example

end Lex.CriminalLevels
