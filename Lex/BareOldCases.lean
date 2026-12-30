import Lex.BareCourtCases
import Lex.Litigation
import Lex.BenchmarkGaps
import Lex.ReadingsDerived
import Lex.Derived

namespace Lex.BareOldCases

open Finset Contract Filter BareAnyTwo BareReform

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being}

noncomputable def upTo (h a b : ℝ) : ℝ := if b < a then min a h - b else a - b

theorem superior_of_states (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) {lo hi : C.State → ℝ}
    (hle : ∀ s, lo s ≤ hi s) (hup : ∀ s, ∀ x ∈ S, C.welfare l s x < C.welfare l' s x → C.welfare l s x ≤ lo s)
    (hdown : ∀ s, ∀ x ∈ S, C.welfare l' s x < C.welfare l s x → lo s ≤ C.welfare l' s x ∧ hi s ≤ C.welfare l s x)
    (hnet : ∀ s, 0 ≤ ∑ x ∈ S, C.chance x * upTo (hi s) (C.welfare l' s x) (C.welfare l s x))
    (hsome : ∃ s, 0 < ∑ x ∈ S, C.chance x * (C.welfare l' s x - C.welfare l s x)) : C.Superior l' l := by
  classical
  have key : ∀ᶠ T in atTop, ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s *
      ∑ x ∈ S, C.chance x * (φ (C.welfare l' s x) - φ (C.welfare l s x)) ≤ C.value T φ l' - C.value T φ l := by
    filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT φ hφ
    change _ ≤ valueP C T φ (C.welfare l') - valueP C T φ (C.welfare l)
    unfold Contract.valueP
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have e : ∀ x, C.prob s * C.chance x * φ (C.welfare l' s x) - C.prob s * C.chance x * φ (C.welfare l s x) =
        C.prob s * (C.chance x * (φ (C.welfare l' s x) - φ (C.welfare l s x))) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => W.mem_upto.2 (hT c hc)) fun x _ hx =>
      mul_nonneg (C.prob_pos s).le (mul_nonneg (C.chance_pos x).le (sub_nonneg.2 (hφ.1 (ho s x hx))))
  have low : ∀ φ, Chooser φ → ∀ s, 0 ≤ ∑ x ∈ S, C.chance x * (φ (C.welfare l' s x) - φ (C.welfare l s x)) :=
    fun φ hφ s => by
      obtain ⟨k, hk0, h1, h2⟩ := exists_slope hφ (hle s)
      refine le_trans (mul_nonneg hk0 (hnet s)) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' : k * upTo (hi s) (C.welfare l' s x) (C.welfare l s x) ≤ φ (C.welfare l' s x) - φ (C.welfare l s x) := by
        unfold upTo
        rcases lt_trichotomy (C.welfare l s x) (C.welfare l' s x) with h | h | h
        · rw [ite_eq_left h]
          have a := hup s x hx h
          have b := h1 _ _ (le_min h.le (a.trans (hle s))) a (min_le_right _ _)
          linarith [hφ.1 (min_le_left (C.welfare l' s x) (hi s))]
        · rw [h]; simp
        · rw [ite_eq_right (not_lt.2 h.le)]
          obtain ⟨a, b⟩ := hdown s x hx h
          have := h2 _ _ h.le a b
          linarith
      have := mul_le_mul_of_nonneg_left hx' (C.chance_pos x).le
      linarith
  refine ⟨key.mono fun T hT φ hφ => ?_, id, chooser_id, key.mono fun T hT => ?_⟩
  · linarith [hT φ hφ, Finset.sum_nonneg fun s (_ : s ∈ C.states) => mul_nonneg (C.prob_pos s).le (low φ hφ s)]
  · obtain ⟨s₀, h0⟩ := hsome
    have : 0 < ∑ s ∈ C.states, C.prob s * ∑ x ∈ S, C.chance x * (id (C.welfare l' s x) - id (C.welfare l s x)) :=
      Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (low id chooser_id s))
        ⟨s₀, C.mem_states s₀, mul_pos (C.prob_pos s₀) h0⟩
    linarith [hT id chooser_id]

theorem superior_of_two {p g : W.Being} (hne : p ≠ g)
    (ho : ∀ s x, x ≠ p → x ≠ g → C.welfare l s x ≤ C.welfare l' s x)
    (hp : ∀ s, C.welfare l' s p ≤ C.welfare l s p) (hg : ∀ s, C.welfare l s g ≤ C.welfare l' s g)
    (hstart : ∀ s, C.welfare l' s p < C.welfare l s p ∨ C.welfare l s g < C.welfare l' s g →
      C.welfare l s g ≤ C.welfare l' s p)
    (hworth : ∀ s, C.chance p * (C.welfare l s p - C.welfare l' s p) ≤
      C.chance g * (min (C.welfare l' s g) (max (C.welfare l s p) (C.welfare l s g)) - C.welfare l s g))
    (hsome : ∃ s, C.chance p * (C.welfare l s p - C.welfare l' s p) < C.chance g * (C.welfare l' s g - C.welfare l s g)) :
    C.Superior l' l := by
  classical
  refine superior_of_states (S := {p, g}) (fun s b hb => ?_) (lo := fun s => C.welfare l' s p)
    (hi := fun s => C.welfare l s p) hp (fun s b hb hlt => ?_) (fun s b hb hlt => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact ho s b hb.1 hb.2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact absurd hlt (not_lt.2 (hp s))
    · exact hstart s (Or.inr hlt)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨le_rfl, le_rfl⟩
    · exact absurd hlt (not_lt.2 (hg s))
  · rw [Finset.sum_pair hne]
    have h1 := hworth s
    have e1 : upTo (C.welfare l s p) (C.welfare l' s p) (C.welfare l s p) = C.welfare l' s p - C.welfare l s p := by
      unfold upTo; rw [ite_eq_right (not_lt.2 (hp s))]
    rw [e1]
    unfold upTo
    split_ifs with h
    · rw [max_eq_left ((hstart s (Or.inr h)).trans (hp s))] at h1
      linarith
    · have : C.welfare l' s g = C.welfare l s g := le_antisymm (not_lt.1 h) (hg s)
      rw [this, min_eq_left (le_max_right _ _), sub_self, mul_zero] at h1
      rw [this, sub_self, mul_zero]
      linarith
  · obtain ⟨s, hs⟩ := hsome
    exact ⟨s, by rw [Finset.sum_pair hne]; linarith⟩

theorem concealment_superior {x y : W.Being} {k L : ℝ} {hide : C.State → Prop} {lN lD : C.Law}
    (h : Litigation.Concealment C x y k L hide lN lD) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hk : 0 ≤ k)
    (hkL : k < L) (he : ∃ s, hide s) : C.Superior lD lN := by
  classical
  refine superior_of_two hxy h.rest (fun s => ?_) (fun s => ?_) (fun s hs => ?_) (fun s => ?_) ?_
  · rw [h.holder s]; split_ifs <;> linarith
  · rw [h.opponent s]; split_ifs <;> linarith
  · by_cases hh : hide s
    · rw [h.opponent s, ite_eq_left hh]; exact h.weaker s hh
    · rw [h.holder s, h.opponent s, ite_eq_right hh, ite_eq_right hh] at hs
      rcases hs with hs | hs <;> linarith
  · rw [hch]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos y).le
    have h1 := h.holder s
    have h2 := h.opponent s
    by_cases hh : hide s
    · rw [ite_eq_left hh] at h1 h2
      have h3 := h.weaker s hh
      have : C.welfare lN s y + k ≤ min (C.welfare lD s y) (max (C.welfare lN s x) (C.welfare lN s y)) :=
        le_min (by linarith) (le_max_of_le_left (by linarith))
      linarith
    · rw [ite_eq_right hh] at h1 h2
      have : C.welfare lN s y ≤ min (C.welfare lD s y) (max (C.welfare lN s x) (C.welfare lN s y)) :=
        le_min (by linarith) (le_max_right _ _)
      linarith
  · obtain ⟨s, hs⟩ := he
    refine ⟨s, ?_⟩
    rw [hch]
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos y)
    have h1 := h.holder s
    have h2 := h.opponent s
    rw [ite_eq_left hs] at h1 h2
    linarith

theorem release_superior {x t : W.Being} {k : ℝ} {dmg : C.State → ℝ} {lB lP : C.Law}
    (h : Litigation.Release C x t k dmg lB lP) (hxt : x ≠ t) (hch : C.chance x = C.chance t) (hk : 0 ≤ k)
    (hd : ∃ s, 0 < dmg s) : C.Superior lP lB := by
  refine superior_of_two hxt h.rest (fun s => by rw [h.injurer s]; linarith)
    (fun s => by rw [h.third s]; linarith [h.dmg_nonneg s]) (fun s _ => ?_) (fun s => ?_) ?_
  · rw [h.third s]; linarith [h.weaker s, h.dmg_nonneg s]
  · rw [hch]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos t).le
    have h1 := h.injurer s
    have h2 := h.third s
    have h3 := h.weaker s
    have h4 := h.dmg_nonneg s
    have : C.welfare lB s t + k ≤ min (C.welfare lP s t) (max (C.welfare lB s x) (C.welfare lB s t)) :=
      le_min (by linarith) (le_max_of_le_left (by linarith))
    linarith
  · obtain ⟨s, hs⟩ := hd
    refine ⟨s, ?_⟩
    rw [hch]
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos t)
    linarith [h.injurer s, h.third s]

theorem superior_of_sure {G : Finset W.Being} {x : W.Being → ℝ} (hsure : ∀ b ∈ G, ∀ s, x b ≤ C.welfare l' s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hsome : ∃ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b < mass C * x b) : C.Superior l' l := by
  refine ⟨prefers_of_sure hsure hmean hout, id, chooser_id, ?_⟩
  have g : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b := fun b => by
    by_cases hb : b ∈ G
    · refine (hmean b hb).trans ?_
      unfold mass
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsure b hb s) (C.prob_pos s).le
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hout s b hb) (C.prob_pos s).le
  obtain ⟨b₀, hb₀, hlt⟩ := hsome
  have g0 : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < ∑ s ∈ C.states, C.prob s * C.welfare l' s b₀ := by
    refine hlt.trans_le ?_
    unfold mass
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsure b₀ hb₀ s) (C.prob_pos s).le
  have e : ∀ T k, C.value T id k = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * C.welfare k s b :=
    fun T k => by
      unfold Contract.value
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
  filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
  rw [e, e]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (g b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left g0 (C.chance_pos b₀)⟩

theorem hearing_prefers_iff (H : BenchmarkGaps.Hearing C l l') : C.Prefers l' l ↔ H.burden ≤ H.worth := by
  classical
  have hm : ∀ x ∈ H.parties.disjUnion H.payers H.disjoint, Move C H.t H.t (C.welfare l') (C.welfare l) x := fun x hx => by
    rcases Finset.mem_disjUnion.1 hx with hx | hx
    · refine Or.inl fun s => ⟨fun hlt => ⟨hlt.le.trans (H.party_le s x hx), H.party_le s x hx⟩, fun hlt => ?_⟩
      linarith [H.party_ge s x hx, H.voice_nonneg x hx]
    · refine Or.inl fun s => ⟨fun hlt => ?_, fun hlt => ?_⟩
      · linarith [H.payer s x hx, H.cost_nonneg s x]
      · exact ⟨H.progressive s x hx, (H.progressive s x hx).trans hlt.le⟩
  rw [prefers_iff_of_moves (S := H.parties.disjUnion H.payers H.disjoint) (fun s x hx => by
    rw [Finset.mem_disjUnion, not_or] at hx
    exact H.other s x hx.1 hx.2) le_rfl hm]
  have : net C (H.parties.disjUnion H.payers H.disjoint) (C.welfare l') (C.welfare l) = H.worth - H.burden := by
    rw [net_eq_sum, Finset.sum_disjUnion, BenchmarkGaps.Hearing.worth, BenchmarkGaps.Hearing.burden, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      unfold own Contract.expect
      rw [← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
    · refine Finset.sum_congr rfl fun x hx => ?_
      unfold own
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by rw [H.payer s x hx]; ring
  rw [this, sub_nonneg]

theorem principles_burdens {l : C.Law} (I : Institutions C) (h : C.Justified l) (h1 : EqualRights.PremiseAmong C C.AlikeV)
    (h3 : Checks.CheckPremiseC C I.holder I.toControl) (h4 : Subsidiarity.Reassign C I.move I.can)
    (h5 : Subsidiarity.DevolutionC C I.move I.can) (h6 : Subsidiarity.UnableC C I.move I.can)
    (h7 : Suffering.TriageAt C l) (h8 : Freedom.Sovereign C I.competent I.lift) :
    C.EqualRightsAmong C.AlikeV l ∧ ReadingsDerived.ProportionateB C l ∧ C.CheckedC I.holder I.toControl l ∧
      C.SubsidiaryCapable I.move I.can l ∧ C.ProtectsExAnte l ∧ C.Efficient l ∧ C.ExAnteFreedom I.competent I.lift l :=
  ⟨Derived.p1_equalRights h h1, ReadingsDerived.proportionateB_of_justified h, Derived.p3_checksC I h h3,
    Derived.p4_subsidiarity I h h4 h5 h6, Derived.p5_triageAt h h7, Derived.p6_efficiency h, Derived.p7_freedom I h h8⟩

open SmallTable

noncomputable def pays (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (![10, 4, 7] : Fin 3 → ℝ) s - (if l then (![1, 1, 0] : Fin 3 → ℝ) s else 0)
  else if b = 3 then (![5, 1, 2] : Fin 3 → ℝ) s + (if l then (![3, 2, 0] : Fin 3 → ℝ) s else 0) else 9

example : (mk pays).Superior true false := by
  refine superior_of_two (C := mk pays) (p := (2 : Fin 5)) (g := (3 : Fin 5)) (by decide) (fun s x h1 h2 => ?_) (fun s => ?_)
    (fun s => ?_) (fun s h => ?_) (fun s => ?_) ⟨(0 : Fin 3), ?_⟩
  · show pays false s x ≤ pays true s x
    simp [pays, h1, h2]
  · show pays true s 2 ≤ pays false s 2
    fin_cases s <;> norm_num [pays]
  · show pays false s 3 ≤ pays true s 3
    fin_cases s <;> norm_num [pays]
  · change pays true s 2 < pays false s 2 ∨ pays false s 3 < pays true s 3 at h
    show pays false s 3 ≤ pays true s 2
    revert h
    fin_cases s <;> norm_num [pays]
  · show (1 : ℝ) * (pays false s 2 - pays true s 2) ≤ 1 * (min (pays true s 3) (max (pays false s 2) (pays false s 3)) - pays false s 3)
    fin_cases s <;> norm_num [pays]
  · show (1 : ℝ) * (pays false 0 2 - pays true 0 2) < 1 * (pays true 0 3 - pays false 0 3)
    norm_num [pays]

noncomputable def settle (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l then 5 else (![12, 0, 0] : Fin 3 → ℝ) s) else if b = 3 then (if l then 7 else (![0, 9, 9] : Fin 3 → ℝ) s) else 9

example : (mk settle).Superior true false := by
  have hm : mass (mk settle) = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    simp
  refine superior_of_sure (C := mk settle) (G := ({2, 3} : Finset (Fin 5))) (x := fun b : Fin 5 => if b = 2 then 5 else 7)
    (fun b hb s => ?_) (fun b hb => ?_) (fun s b hb => ?_) ⟨(2 : Fin 5), by decide, ?_⟩
  · show _ ≤ settle true s b
    rcases Finset.mem_insert.1 hb with rfl | hb
    · norm_num [settle]
    · rw [Finset.mem_singleton.1 hb]; norm_num [settle]
  · rw [hm]
    show ∑ s : Fin 3, (1 : ℝ) * settle false s b ≤ _
    rcases Finset.mem_insert.1 hb with rfl | hb
    · norm_num [settle, Fin.sum_univ_three]
    · rw [Finset.mem_singleton.1 hb]; norm_num [settle, Fin.sum_univ_three]
  · show settle false s b ≤ settle true s b
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [settle, hb.1, hb.2]
  · rw [hm]
    show ∑ s : Fin 3, (1 : ℝ) * settle false s 2 < _
    norm_num [settle, Fin.sum_univ_three]

end Lex.BareOldCases
