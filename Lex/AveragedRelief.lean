import Lex.BareRelieved
import Lex.CoreAPGCases
import Lex.GoodsAgainstSuffering
import Lex.InfoGuarantee

namespace Lex.AveragedRelief

open Contract

variable {W : World} {C : Contract W} {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {cap : W.Being → Prop}

def Raised {S B : Type} (u v : S → B → ℝ) : Prop :=
  ∃ s0 x0, v s0 x0 < u s0 x0 ∧ ∀ s x, u s x < v s x → v s0 x0 < u s x

def Spared (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (a b : C.Law) : Prop :=
  (∀ s x, A (negS C b) s x ≤ A (negS C a) s x) ∨ Raised (A (negS C a)) (A (negS C b))

theorem raised_id : Raised (C.welfare a) (C.welfare b) ↔ BareRelieved.Raised C a b := Iff.rfl

theorem spared_id : Spared C id a b ↔ BareRelieved.Relieved C a b := by
  unfold Spared BareRelieved.Relieved Raised
  simp only [id, negS, neg_le_neg_iff, neg_lt_neg_iff]

theorem Raised.not_prefersP {u v : C.State → W.Being → ℝ} (h : Raised u v) : ¬ PrefersP C v u :=
  let ⟨_, _, h0, h⟩ := h; BareRelieved.not_prefersP_of_raised h0 h

theorem not_rejected (hl : Raised (A (C.welfare a)) (A (C.welfare b))) : ¬ SuperiorP C (A (C.welfare b)) (A (C.welfare a)) :=
  fun hs => hl.not_prefersP hs.1

theorem Spared.not_superior (h : Spared C A a b) : ¬ SuperiorP C (A (negS C b)) (A (negS C a)) := by
  rcases h with h | h
  · rintro ⟨-, φ, hφ, hlt⟩
    obtain ⟨T, hT⟩ := hlt.exists
    exact absurd hT (not_lt.2 (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (h s x)) (mul_pos (C.prob_pos s) (C.chance_pos x)).le))
  · exact fun hs => h.not_prefersP hs.1

theorem floor_of_low (h : ∀ s x, C.welfare a s x < C.welfare b s x → ∃ s' x', C.welfare b s' x' ≤ C.welfare a s x)
    (hf : Floor C t b) : Floor C t a := fun s x => by
  rcases lt_or_ge (C.welfare a s x) (C.welfare b s x) with hl | hl
  · obtain ⟨s', x', h'⟩ := h s x hl
    exact (hf s' x').trans h'
  · exact (hf s x).trans hl

theorem kept_menu {M : Set C.Law} (ha : a ∈ M) (h : ∀ b ∈ M, b ≠ a → Raised (A (C.welfare a)) (A (C.welfare b)) ∧
    Spared C A a b ∧ (FreedomTest C compt b → FreedomTest C compt a) ∧
    (AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) ∧ (Floor C t b → Floor C t a)) :
    (∀ b ∈ M, ¬ SuperiorP C (A (C.welfare b)) (A (C.welfare a))) ∧ a ∈ OrderOfDecision C A M compt t := by
  refine ⟨fun b hb => ?_, ha, ?_⟩
  · by_cases e : b = a
    · rw [e]; exact OrdinalSuffering.not_superiorP_self _
    · exact not_rejected (h b hb e).1
  rintro b hb ⟨-, P, hP, h2, h3⟩
  by_cases e : b = a
  · rw [e] at h2; exact h3 h2
  · obtain ⟨-, -, hF, hR, hf⟩ := h b hb e
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · refine h3 fun c hc hsup => ?_
      by_cases e' : c = a
      · rw [e'] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
      · exact absurd hsup (h c hc e').2.1.not_superior
    · exact h3 (hF h2)
    · exact h3 (hR h2)
    · exact h3 (hf h2)

theorem kept (hl : Raised (A (C.welfare a)) (A (C.welfare b))) (hs : Spared C A a b)
    (hF : FreedomTest C compt b → FreedomTest C compt a)
    (hR : AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) (hf : Floor C t b → Floor C t a) :
    ¬ SuperiorP C (A (C.welfare b)) (A (C.welfare a)) ∧ a ∈ OrderOfDecision C A {a, b} compt t :=
  ⟨not_rejected hl, (kept_menu (Or.inl rfl) fun c hc e => by
    rcases hc with hc | hc
    · exact absurd hc e
    · rw [Set.mem_singleton_iff.1 hc]; exact ⟨hl, hs, hF, hR, hf⟩).2⟩

theorem suff_pass (h : ¬ SuperiorP C (A (negS C b)) (A (negS C a))) : SufferingTest C A {a, b} a := by
  intro c hc hsup
  rcases hc with hc | hc
  · rw [hc] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
  · rw [Set.mem_singleton_iff.1 hc] at hsup; exact absurd hsup h

theorem other_beside_iff (hl : Raised (A (C.welfare a)) (A (C.welfare b))) (hs : Spared C A a b)
    (hF : FreedomTest C compt a ↔ FreedomTest C compt b)
    (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) (hf : Floor C t b → Floor C t a) :
    b ∈ OrderOfDecision C A {a, b} compt t ↔
      ¬ SuperiorP C (A (negS C a)) (A (negS C b)) ∧ (Floor C t a → Floor C t b) := by
  have sa : SufferingTest C A {a, b} a := suff_pass hs.not_superior
  constructor
  · intro h
    rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
    · exact absurd sa h.2
    · exact absurd (hF.2 h.1) h.2
    · exact absurd (hR.2 h.1) h.2
    · exact absurd (hf h.1) h.2
    · exact ⟨fun h' => hl.not_prefersP (h.1 sa a (Or.inl rfl) h'), h.2.2.2⟩
  · rintro ⟨h1, h2⟩
    refine WithheldPower.mem_od_pair_four'.2 (Or.inr ⟨fun _ => ?_, hF.1, hR.1, h2⟩)
    rw [Set.pair_comm]; exact suff_pass h1

theorem kept_alone (hl : Raised (A (C.welfare a)) (A (C.welfare b))) (hs : SuperiorP C (A (negS C a)) (A (negS C b)))
    (hF : FreedomTest C compt b → FreedomTest C compt a)
    (hR : AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) (hf : Floor C t b → Floor C t a) :
    OrderOfDecision C A {a, b} compt t = {a} := by
  have sa : SufferingTest C A {a, b} a := suff_pass (CrossingLottery.superiorP_asymm hs)
  have sb : ¬ SufferingTest C A {a, b} b := fun h => hl.not_prefersP (h a (Or.inl rfl) hs)
  ext l
  constructor
  · intro h
    rcases h.1 with rfl | e
    · rfl
    · rw [Set.mem_singleton_iff.1 e] at h
      rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
      · exact absurd h.1 sb
      · exact absurd (hF h.1) h.2
      · exact absurd (hR h.1) h.2
      · exact absurd (hf h.1) h.2
      · exact absurd (h.1 sa) sb
  · intro h; rw [Set.mem_singleton_iff.1 h]
    exact WithheldPower.mem_od_pair_four.2 (Or.inr ⟨fun _ => sa, hF, hR, hf⟩)

theorem lt_conductPart {w : C.State → W.Being → ℝ} {k : ℝ} {s s' : C.State} {x : W.Being} (h : ∀ r, k ≤ w r x)
    (hs : C.conduct s' = C.conduct s) (hk : k < w s' x) : k < C.conductPart w s x := by
  rw [conductPart_eq, lt_div_iff₀ (classWeight_pos s)]
  unfold classSum classWeight
  rw [Finset.mul_sum]
  exact Finset.sum_lt_sum (fun r _ => by rw [mul_comm k]; exact mul_le_mul_of_nonneg_left (h r) (C.prob_pos r).le)
    ⟨s', mem_conductClass.2 hs, by rw [mul_comm k]; exact mul_lt_mul_of_pos_left hk (C.prob_pos s')⟩

theorem raised_of_lowest {u v : C.State → W.Being → ℝ} {s0 : C.State} {x0 : W.Being} (low : ∀ s x, v s0 x0 ≤ v s x)
    (up : v s0 x0 < u s0 x0) (own : cap x0 → ∀ s, C.conduct s = C.conduct s0 → v s x0 = v s0 x0)
    (above : ∀ s x, u s x < v s x → v s0 x0 < u s x) : Raised (C.apgProfile cap u) (C.apgProfile cap v) := by
  have hu : ∀ s x, v s0 x0 ≤ u s x := fun s x => by
    rcases lt_or_ge (u s x) (v s x) with h | h
    · exact (above s x h).le
    · exact (low s x).trans h
  have ev : C.apgProfile cap v s0 x0 = v s0 x0 := by
    unfold apgProfile
    split_ifs with hc
    · rw [conductPart_eq, classSum_const (f := fun r => v r x0) (own hc), mul_div_cancel_right₀ _ (classWeight_pos s0).ne']
    · rfl
  refine ⟨s0, x0, ?_, fun s x hlt => ?_⟩
  · rw [ev]
    unfold apgProfile
    split_ifs
    · exact lt_conductPart (fun r => hu r x0) rfl up
    · exact up
  · rw [ev]
    unfold apgProfile at hlt ⊢
    split_ifs at hlt ⊢ with hc
    · by_contra hn
      have hall : ∀ r, C.conduct r = C.conduct s → v r x ≤ u r x := fun r hr => by
        by_contra hc'
        exact hn (lt_conductPart (fun r => hu r x) hr (above r x (not_le.1 hc')))
      exact absurd hlt (not_lt.2 (conductPart_le hall))
    · exact above s x hlt

theorem kept_of_lowest {s0 : C.State} {x0 : W.Being} (low : ∀ s x, C.welfare b s0 x0 ≤ C.welfare b s x)
    (up : C.welfare b s0 x0 < C.welfare a s0 x0)
    (own : cap x0 → ∀ s, C.conduct s = C.conduct s0 → C.welfare b s x0 = C.welfare b s0 x0)
    (above : ∀ s x, C.welfare a s x < C.welfare b s x → C.welfare b s0 x0 < C.welfare a s x)
    (hs : (∀ s x, C.suffering a s x ≤ C.suffering b s x) ∨ ∃ s1 x1, (∀ s x, C.suffering b s x ≤ C.suffering b s1 x1) ∧
      C.suffering a s1 x1 < C.suffering b s1 x1 ∧
      (cap x1 → ∀ s, C.conduct s = C.conduct s1 → C.suffering b s x1 = C.suffering b s1 x1) ∧
      ∀ s x, C.suffering b s x < C.suffering a s x → C.suffering a s x < C.suffering b s1 x1)
    (hF : FreedomTest C compt b → FreedomTest C compt a)
    (hR : AlikeReading.RightsTestR C (C.apgProfile cap) b → AlikeReading.RightsTestR C (C.apgProfile cap) a) (t : ℝ) :
    ¬ C.SuperiorAPG cap b a ∧ a ∈ OrderOfDecision C (C.apgProfile cap) {a, b} compt t := by
  refine kept (raised_of_lowest low up own above) ?_ hF hR (floor_of_low fun s x h => ⟨s0, x0, (above s x h).le⟩)
  rcases hs with h | ⟨s1, x1, h1, h2, h3, h4⟩
  · refine Or.inl fun s x => ?_
    unfold apgProfile
    split_ifs
    · exact conductPart_le fun r _ => neg_le_neg (h r x)
    · exact neg_le_neg (h s x)
  · exact Or.inr (raised_of_lowest (u := negS C a) (v := negS C b) (s0 := s1) (x0 := x1) (fun s x => neg_le_neg (h1 s x))
      (neg_lt_neg h2) (fun hc s hs => congrArg Neg.neg (h3 hc s hs)) fun s x h => neg_lt_neg (h4 s x (neg_lt_neg_iff.1 h)))

section Needed

open CoreAPGCases

def wr : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s x => if x = 1 then -1 else if l then 4 else if s.2 = 0 then 10 else 0

theorem lowest_must_be_raised : let C := model Set.univ wr
    BareRelieved.Raised C true false ∧ BareRelieved.Relieved C true false ∧ ¬ cap0 1 ∧
      (∀ s x, C.welfare false (0, 0) 1 ≤ C.welfare false s x) ∧ C.SuperiorAPG cap0 false true ∧ ¬ C.JustifiedAPG cap0 true := by
  intro C
  have hc : ¬ cap0 1 := by simp [cap0]
  have hs : C.SuperiorAPG cap0 false true := by
    refine superiorP_of_le (fun s x => ?_) ⟨((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2), ?_⟩
    · fin_cases x
      · change C.apgProfile cap0 (wr true) s 0 ≤ C.apgProfile cap0 (wr false) s 0
        rw [apg0, apg0]; norm_num [wr]
      · change C.apgProfile cap0 (wr true) s 1 ≤ C.apgProfile cap0 (wr false) s 1
        rw [apg1, apg1]; norm_num [wr]
    · change C.apgProfile cap0 (wr true) (0, 0) 0 < C.apgProfile cap0 (wr false) (0, 0) 0
      rw [apg0, apg0]; norm_num [wr]
  refine ⟨⟨((0 : Fin 2), (1 : Fin 2)), (0 : Fin 2), ?_, fun s x h => ?_⟩, Or.inl fun s x => ?_, hc, fun s x => ?_, hs,
    fun hj => hj.2 _ (Set.mem_univ _) hs⟩
  · change wr false (0, 1) 0 < wr true (0, 1) 0; norm_num [wr]
  · change wr true s x < wr false s x at h
    change wr false (0, 1) 0 < wr true s x
    fin_cases x
    · norm_num [wr]
    · norm_num [wr] at h
  · change max (-(wr true s x)) 0 ≤ max (-(wr false s x)) 0
    fin_cases x
    · refine max_le ((?_ : -(wr true s 0) ≤ 0).trans (le_max_right _ _)) (le_max_right _ _)
      norm_num [wr]
    · exact le_rfl
  · change wr false (0, 0) 1 ≤ wr false s x
    unfold wr; split_ifs <;> simp_all; norm_num

noncomputable def wt : Bool → Fin 3 → Worlds.Space4.B4 → ℝ := fun l ω b =>
  if b = 0 then (if l then 8 else if ω = 0 then 0 else 10) else if b = 3 then (if l then 8 else if ω = 1 then 0 else 10) else 10

theorem wt_pos : ∀ ω : Fin 3, (0 : ℝ) < ![1, 1, 8] ω := fun ω => by fin_cases ω <;> norm_num

theorem two_at_ten : let C := InfoGuarantee.natC (Fin 3) ![1, 1, 8] wt_pos Bool Set.univ wt
    BareRelieved.Raised C true false ∧ BareRelieved.Relieved C true false ∧ C.SuperiorAPG (fun _ => True) false true ∧
      ¬ C.JustifiedAPG (fun _ => True) true := by
  intro C
  have h0 : ∀ l ω b, 0 ≤ wt l ω b := fun l ω b => by unfold wt; split_ifs <;> norm_num
  have hs : C.SuperiorAPG (fun _ => True) false true := by
    refine (InfoGuarantee.superiorAPG_iff_sup2 wt_pos (c := 10) (fun k ω => ⟨rfl, rfl⟩) true false).2 ?_
    refine InfoGuarantee.sup2_iff.2 ?_
    unfold InfoGuarantee.dm InfoGuarantee.vm InfoGuarantee.mean
    simp only [wt, Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
  refine ⟨⟨((0 : Fin 4), (0 : Fin 3)), (0 : Fin 4), ?_, fun s x h => ?_⟩, Or.inl fun s x => ?_, hs, fun hj => hj.2 _ (Set.mem_univ _) hs⟩
  · change wt false 0 0 < wt true 0 0; norm_num [wt]
  · change wt false 0 0 < wt true s.2 x
    have h1 : wt false 0 0 = 0 := by norm_num [wt]
    rw [h1]; unfold wt; split_ifs <;> first | (norm_num; done) | simp_all
  · change max (-(wt true s.2 x)) 0 ≤ max (-(wt false s.2 x)) 0
    exact max_le ((neg_nonpos.2 (h0 _ _ _)).trans (le_max_right _ _)) (le_max_right _ _)

def wf : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s x => if x = 1 then 30 else if l then (if s.2 = 0 then 20 else 0) else 5

theorem floor_needed (compt : Fin 2 × Fin 2 → Fin 2 → Prop) : let C := model Set.univ wf
    Raised (C.apgProfile cap0 (C.welfare true)) (C.apgProfile cap0 (C.welfare false)) ∧
      Spared C (C.apgProfile cap0) true false ∧ true ∉ OrderOfDecision C (C.apgProfile cap0) {true, false} compt 5 := by
  intro C
  have h0 : ∀ l s x, 0 ≤ wf l s x := fun l s x => by unfold wf; split_ifs <;> norm_num
  have hn : ∀ l, negS C l = fun _ _ => 0 := fun l => by
    funext s x
    change -max (-(wf l s x)) 0 = 0
    rw [max_eq_right (by linarith [h0 l s x]), neg_zero]
  have hs : Spared C (C.apgProfile cap0) true false := Or.inl fun s x => by rw [hn, hn]
  have ss : ∀ l : Bool, SufferingTest C (C.apgProfile cap0) {true, false} l := fun l m _ hsup => by
    rw [hn, hn] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
  have hf : Floor C 5 false := fun s x => by change 5 ≤ wf false s x; fin_cases x <;> norm_num [wf]
  have hnf : ¬ Floor C 5 true := fun h => by
    have := h ((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2)
    change 5 ≤ wf true (0, 1) 0 at this
    norm_num [wf] at this
  refine ⟨⟨((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2), ?_, fun s x h => ?_⟩, hs, fun h => ?_⟩
  · change C.apgProfile cap0 (wf false) (0, 0) 0 < C.apgProfile cap0 (wf true) (0, 0) 0
    rw [apg0, apg0]; norm_num [wf]
  · exfalso
    change C.apgProfile cap0 (wf true) s x < C.apgProfile cap0 (wf false) s x at h
    fin_cases x
    · change C.apgProfile cap0 (wf true) s 0 < C.apgProfile cap0 (wf false) s 0 at h
      rw [apg0, apg0] at h; norm_num [wf] at h
    · change C.apgProfile cap0 (wf true) s 1 < C.apgProfile cap0 (wf false) s 1 at h
      rw [apg1, apg1] at h; norm_num [wf] at h
  · have F : ∀ l, FreedomTest C compt l := fun l => freedomTest_of_free _ fun _ _ => trivial
    have R : ∀ l, AlikeReading.RightsTestR C (C.apgProfile cap0) l := fun l _ _ _ _ _ _ => Iff.rfl
    rcases WithheldPower.mem_od_pair_four.1 h with (h | h | h | h) | h
    · exact h.2 (ss _)
    · exact h.2 (F _)
    · exact h.2 (R _)
    · exact hnf h.1
    · exact hnf (h.2.2.2 hf)

end Needed

end Lex.AveragedRelief
