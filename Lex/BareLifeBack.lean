import Lex.BareLifeFacts
import Lex.BareAlike
import Lex.BareRescue
import Lex.PremiseUT
import Lex.Policing
import Lex.DeepSplitOrder
import Lex.RuleResidues

namespace Lex.BareLifeBack

open Finset Filter Contract BareAnyTwo
open BareLosses (prefers_iff_net_of_borne borne_of_banded pair_superior lost)
open BareLifeBans (massOf massOf_nonneg ban_iff)

variable {W : World} {C : Contract W}

theorem old_superior_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi)
    (hnet : ∀ᶠ T in atTop, netGain C l l' T < 0) : C.Superior l' l :=
  ⟨(prefers_iff_net_of_borne (borne_of_banded hB)).2 (hnet.mono fun _ h => h.le), id, chooser_id,
    hnet.mono fun T h => by have := value_id_sub (C := C) l l' T; linarith⟩

theorem old_above_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi) {h : ℝ}
    (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) (h0 : 0 ≤ h) (hA : 0 < A)
    (hp : h / (h + A) < pBad C o / mass C) : C.Superior lR lS :=
  old_superior_of_banded hB (hE.netGain_eq.mono fun T hT => by
    have := (honestTotal_le hh).trans_lt (above_bound (mass_pos_of_actor hE.official) hA h0 hp)
    rw [hT]; linarith)

theorem old_guardianCheck {k t : W.Being} {lU lC : C.Law} (h : GuardianCheck C k t lU lC) (hk : W.actor k) :
    C.Superior lC lU := superior_of_paretoBetter (BareLifeCases.guardianCheck_better h hk)

theorem animal_better {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : HumansOnly.AnimalConcern C lP lN cost concern) (hle : ∀ s b, cost s b ≤ concern s b)
    (hlt : ∃ s b, cost s b < concern s b) : C.ParetoBetter lP lN :=
  ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b], let ⟨s, b, x⟩ := hlt; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

theorem old_animalConcern {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : HumansOnly.AnimalConcern C lP lN cost concern) (hle : ∀ s b, cost s b ≤ concern s b)
    (hlt : ∃ s b, cost s b < concern s b) : C.Superior lP lN := superior_of_paretoBetter (animal_better h hle hlt)

theorem old_protection_rejected {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : HumansOnly.AnimalConcern C lP lN cost concern) (hN : lN ∈ C.feasible)
    (hle : ∀ s b, concern s b ≤ cost s b) (hlt : ∃ s b, concern s b < cost s b) : ¬ C.Justified lP :=
  BareLifeCases.not_justified_of_worse hN ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b],
    let ⟨s, b, x⟩ := hlt; ⟨s, b, by rw [h.welfare_eq]; linarith⟩⟩

theorem old_forfeiture {lF lK : C.Law} {b : W.Being} (h : PersonalRights.ConductSuffices C lF lK b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lF :=
  BareLifeCases.not_justified_of_worse hK (BareLifeCases.conductSuffices_better h)

theorem old_torture {lT lB : C.Law} (M : RankedRules.Torture C lT lB) (hU : M.Unreliable) :
    RankedRules.Verdict C lB lT :=
  RankedRules.verdict_of_superior (superior_of_paretoBetter (BareLifeCases.unreliable_iff.1 ⟨M, hU⟩))

theorem old_selfKnowledge {lC lL : C.Law} {b : W.Being} (M : RankedRules.SelfKnowledge C lC lL b) :
    RankedRules.Verdict C lL lC :=
  RankedRules.verdict_of_superior (superior_of_paretoBetter
    (let ⟨h1, s, h2⟩ := BareLifeCases.selfKnowledge_iff.1 ⟨M⟩; ⟨h1, s, b, h2⟩))

theorem old_easyRescue {lN lD : C.Law} {x y : W.Being} (h : CriminalGeneral.EasyRescue C lN lD x y) :
    C.Superior lD lN := by
  refine pair_superior (x := fun _ => x) (y := fun _ => y) (fun _ => h.ne) h.others (BareRescue.easyRescue_pays h) ?_
  obtain ⟨s, hs⟩ := h.gain
  refine ⟨s, Or.inl ?_⟩
  rw [h.chance_eq, ← mul_add]
  exact mul_pos (C.chance_pos y) (by linarith)

theorem old_resistance {lN lR : C.Law} {captured : C.State → Prop} {u v : C.State → W.Being}
    (h : Defence.LastResort C lN lR captured u v) : C.Superior lR lN := by
  refine pair_superior h.ne (fun s b h1 h2 => ?_) (BareRescue.lastResort_pays h) ?_
  · by_cases hc : captured s
    · exact h.others s hc b h1 h2
    · exact (h.outside s b hc).ge
  · obtain ⟨s, -, hs | hs⟩ := h.saves
    · refine ⟨s, Or.inl ?_⟩
      rw [h.alike s, ← mul_add]
      exact mul_pos (C.chance_pos _) (by linarith)
    · exact ⟨s, Or.inr hs⟩

theorem old_justified_protects {unprot : C.Law → Prop} {lift : C.Law → C.Law}
    {cost concern : C.Law → C.State → W.Being → ℝ} (h : ConstGaps.ProtectsEverywhere C unprot lift cost concern)
    {l : C.Law} (hl : C.Justified l) : ¬ unprot l := fun hu =>
  let ⟨hf, hb⟩ := BareLifeCases.protects_iff.1 ⟨cost, concern, h⟩ l hl.1 hu
  BareLifeCases.not_justified_of_worse hf hb hl

theorem old_limit_b {totalBan : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, totalBan l → ∃ l' ∈ C.feasible, ¬ totalBan l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, VeilAnimals.AWL C l l' cost concern) {l : C.Law}
    (hj : C.Justified l) : ¬ totalBan l := fun hb =>
  let ⟨l', hf, _, _, _, ha⟩ := h l hj.1 hb
  hj.2 l' hf (BareLifeCases.beaten_of_awl ha)

theorem old_equalRights {l : C.Law} (h : C.Justified l) (hp : EqualRights.PremiseAmong C C.AlikeV) :
    EqualRightsAmong C C.AlikeV l :=
  BareAlike.rights_equal (fun _ _ => AlikeReading.AlikeO.symm) h (BareAlike.rights_of_premiseAmong hp h.1)

theorem tie_of_uniform {I : Institutions C} {t : ℝ} {l l' : C.Law} (hJ : {k | C.Justified k} = {l, l'})
    (h0 : VeiledProtects C l ↔ VeiledProtects C l')
    (h1 : WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l')
    (h2 : CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l')
    (hl : ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r))
    (hl' : ∀ r x y, W.capable x r → W.capable y r → (C.holds l' x r ↔ C.holds l' y r))
    (h4 : Floor C t l ↔ Floor C t l') : C.Cascade I t = {l, l'} :=
  SettledFamilies.tie_pair hJ h0 h1 h2
    (iff_of_true (fun r x y hx hy _ => hl r x y hx hy) fun r x y hx hy _ => hl' r x y hx hy) h4

theorem equal_of_uniform {l : C.Law} (h : ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r))
    (R : W.Being → W.Being → Prop) : EqualRightsAmong C R l := fun r x y hx hy _ => h r x y hx hy

theorem cascade_eq_of_uniform {I : Institutions C} {t : ℝ}
    (h0 : ∀ l l', C.Justified l → C.Justified l' → (VeiledProtects C l ↔ VeiledProtects C l'))
    (h1 : ∀ l l', C.Justified l → C.Justified l' →
      (WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l'))
    (h2 : ∀ l l', C.Justified l → C.Justified l' → (CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l'))
    (h3 : ∀ l, C.Justified l → ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r))
    (h4 : ∀ l l', C.Justified l → C.Justified l' → (Floor C t l ↔ Floor C t l')) : C.Cascade I t = {l | C.Justified l} :=
  SettledFamilies.cascade_eq_of_alike h0 h1 h2
    (fun l l' hl hl' => iff_of_true (equal_of_uniform (h3 l hl) _) (equal_of_uniform (h3 l' hl') _)) h4

theorem mem_cascade_uniform {I : Institutions C} {t : ℝ} {l l' : C.Law} (hJ : C.Justified l ↔ C.Justified l')
    (h0 : VeiledProtects C l ↔ VeiledProtects C l')
    (h1 : WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l')
    (h2 : CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l')
    (hl : ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r))
    (hl' : ∀ r x y, W.capable x r → W.capable y r → (C.holds l' x r ↔ C.holds l' y r))
    (h4 : Floor C t l ↔ Floor C t l') : l ∈ C.Cascade I t ↔ l' ∈ C.Cascade I t :=
  SettledFamilies.mem_cascade_congr hJ h0 h1 h2 (iff_of_true (equal_of_uniform hl _) (equal_of_uniform hl' _)) h4

theorem mem_cascade_of_uniform {I : Institutions C} {t : ℝ} {l : C.Law} (h : C.Justified l) (h0 : VeiledProtects C l)
    (h1 : WeighedFreedomStrict C I.competent I.lift l) (h2 : CheckedC C I.holder I.toControl l)
    (h3 : ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r)) (h4 : Floor C t l) : l ∈ Cascade C I t :=
  mem_cascade h h0 h1 h2 (equal_of_uniform h3 _) h4

theorem consented_uniform {permits : C.Law → Prop} {lP : C.Law} (hj : C.Justified lP)
    (hc : ∀ l' ∈ C.feasible, ConsentExcused C lP l') {I : Institutions C} {t : ℝ}
    (h1 : WeighedFreedomStrict C I.competent I.lift lP) (h2 : CheckedC C I.holder I.toControl lP)
    (h3 : ∀ r x y, W.capable x r → W.capable y r → (C.holds lP x r ↔ C.holds lP y r)) (h4 : Floor C t lP) :
    lP ∈ OrderL C I t (TRules C permits) ∧
      (permits lP → (∃ l' ∈ C.feasible, ¬ permits l') → lP ∉ OrderL C I t (TRulesV9 C permits)) :=
  ⟨TRulesCut.consented_admitted10 hj hc h1 h2 (equal_of_uniform h3 _) h4,
    fun hp hex => (TRulesCut.consented_verdict_changes hj hc h1 h2 (equal_of_uniform h3 _) h4 hp hex).2⟩

theorem chord {z h x k : ℝ} (h0 : 0 ≤ h) (h1 : z - h ≤ x) (h2 : x ≤ z) :
    h * (min z k - min x k) ≤ (z - x) * (min z k - min (z - h) k) := by
  rcases le_total z k with a | a
  · rw [min_eq_left a, min_eq_left (h2.trans a), min_eq_left (by linarith)]; linarith
  rcases le_total k (z - h) with c | c
  · rw [min_eq_right a, min_eq_right (c.trans h1), min_eq_right c]; linarith
  rw [min_eq_right a, min_eq_left c]
  rcases le_total x k with d | d
  · rw [min_eq_left d]; nlinarith [mul_nonneg (sub_nonneg.2 a) (by linarith : 0 ≤ x - (z - h))]
  · rw [min_eq_right d]; nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 c)]

theorem ban_of_deepest {u v : C.State → W.Being → ℝ} {G : Finset W.Being} {victim : C.State → W.Being → Prop} {z h : ℝ}
    (h0 : 0 < h) (hout : ∀ s b, b ∉ G → u s b = v s b)
    (hP : ∀ s, ∀ b ∈ G, v s b ≤ z) (hV : ∀ s, ∀ b ∈ G, victim s b → v s b ≤ z - h)
    (hB : ∀ s, ∀ b ∈ G, z - h ≤ u s b ∧ u s b ≤ z)
    (total : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (z - u s b) ≤ massOf C G victim * h) :
    PrefersP C u v := by
  classical
  refine (prefersP_iff_caps (S := G) hout).2 fun k => ?_
  set Δ := min z k - min (z - h) k with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (min_le_min_right k (by linarith))
  rw [Finset.sum_product, Finset.sum_product]
  have e1 : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (v s b) k ≤
      ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min z k - massOf C G victim * Δ := by
    unfold BareLifeBans.massOf
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    have hw := (C.weight_pos s b).le
    by_cases hv : victim s b
    · have := mul_le_mul_of_nonneg_left (min_le_min_right k (hV s b hb hv)) hw
      rw [ite_eq_left hv]
      calc _ ≤ C.prob s * C.chance b * min (z - h) k := this
        _ = _ := by rw [hΔ]; ring
    · have := mul_le_mul_of_nonneg_left (min_le_min_right k (hP s b hb)) hw
      rw [ite_eq_right hv]
      linarith
  have e2 : h * (∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min z k -
      ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (u s b) k) ≤
      (∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (z - u s b)) * Δ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    have := mul_le_mul_of_nonneg_left (chord (k := k) h0.le (hB s b hb).1 (hB s b hb).2) (C.weight_pos s b).le
    calc _ = C.prob s * C.chance b * (h * (min z k - min (u s b) k)) := by ring
      _ ≤ _ := this
      _ = _ := by rw [hΔ]; ring
  have e3 := mul_le_mul_of_nonneg_right total hΔ0
  have e4 : h * (∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min z k -
      ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (u s b) k) ≤ h * (massOf C G victim * Δ) := by
    calc _ ≤ _ := e2
      _ ≤ _ := e3
      _ = _ := by ring
  have e5 := le_of_mul_le_mul_left e4 h0
  linarith

theorem ban_of_deepest_laws {lB lP : C.Law} {G : Finset W.Being} {victim : C.State → W.Being → Prop} {z h : ℝ}
    (h0 : 0 < h) (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lP s b)
    (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b ≤ z) (hV : ∀ s, ∀ b ∈ G, victim s b → C.welfare lP s b ≤ z - h)
    (hB : ∀ s, ∀ b ∈ G, z - h ≤ C.welfare lB s b ∧ C.welfare lB s b ≤ z)
    (total : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (z - C.welfare lB s b) ≤ massOf C G victim * h) :
    C.Prefers lB lP := ban_of_deepest h0 hout hP hV hB total

theorem ban_of_deepest_averaged {cap : W.Being → Prop} {lB lP : C.Law} {G : Finset W.Being}
    {victim : C.State → W.Being → Prop} {z h : ℝ} (h0 : 0 < h)
    (hout : ∀ s b, b ∉ G → C.apgProfile cap (C.welfare lB) s b = C.apgProfile cap (C.welfare lP) s b)
    (hP : ∀ s, ∀ b ∈ G, C.apgProfile cap (C.welfare lP) s b ≤ z)
    (hV : ∀ s, ∀ b ∈ G, victim s b → C.apgProfile cap (C.welfare lP) s b ≤ z - h)
    (hB : ∀ s, ∀ b ∈ G, z - h ≤ C.apgProfile cap (C.welfare lB) s b ∧ C.apgProfile cap (C.welfare lB) s b ≤ z)
    (total : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (z - C.apgProfile cap (C.welfare lB) s b) ≤
      massOf C G victim * h) : C.PrefersAPG cap lB lP := ban_of_deepest h0 hout hP hV hB total

theorem deeper_splits {lB lP : C.Law} {G : Finset W.Being} {victim spared : C.State → W.Being → Prop} {z h D : ℝ}
    (hh : 0 ≤ h) (hG : ∀ s b, victim s b ∨ spared s b → b ∈ G)
    (hv : ∀ s b, victim s b → C.welfare lB s b = z ∧ C.welfare lP s b = z - h)
    (hs : ∀ s b, spared s b → C.welfare lB s b = z - D ∧ C.welfare lP s b = z)
    (ho : ∀ s b, ¬ victim s b → ¬ spared s b → C.welfare lB s b = C.welfare lP s b)
    (hK : 0 < massOf C G spared) (hdeep : h < D) : ¬ C.Prefers lB lP := fun hp =>
  absurd (((ban_iff hh (hh.trans hdeep.le) hG hv hs ho).1 hp).2 hK) (not_le.2 hdeep)

section Models

open SmallTable

def dread (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 then (if l then (if b = 3 then -6 else 0) else (if b = 2 then -5 else -1)) else 0

theorem dread_splits : (1 : ℝ) * 4 / 5 < (1 + 4 / 5) / (1 + 1 / 2) ∧
    (∀ T, (mk dread).value T id false < (mk dread).value T id true) ∧ ¬ (mk dread).Prefers true false := by
  refine ⟨by norm_num, fun T => ?_, fun h => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    simp only [id, Fin.sum_univ_three, Fin.sum_univ_five, dread]
    norm_num
  · obtain ⟨T, hT⟩ := h.exists
    have := hT (fun x => min x (-5)) (chooser_min (-5))
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, dread] at this
    norm_num at this

def calm (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 then (if l then (if b = 3 then -5 else 0) else (if b = 2 then -5 else -1)) else 0

example : (mk calm).Prefers true false := by
  classical
  refine ban_of_deepest_laws (C := mk calm) (lB := true) (lP := false) (G := Finset.univ)
    (victim := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ b = 2) (z := 0) (h := 5) (by norm_num)
    (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s b _ => ?_) (fun s b _ hv => ?_) (fun s b _ => ?_) ?_
  · show calm false s b ≤ 0
    unfold calm; split_ifs <;> norm_num at *
  · show calm false s b ≤ 0 - 5
    obtain ⟨rfl, rfl⟩ := hv
    norm_num [calm]
  · show 0 - 5 ≤ calm true s b ∧ calm true s b ≤ 0
    unfold calm; split_ifs <;> norm_num at *
  · have e1 : massOf (mk calm) Finset.univ (fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ b = 2) =
        ∑ s : Fin 3, ∑ b : Fin 5, if s = 0 ∧ b = 2 then (1 : ℝ) else 0 := by
      unfold BareLifeBans.massOf
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      have h1 : (mk calm).prob s * (mk calm).chance b = 1 := by show (1 : ℝ) * 1 = 1; norm_num
      rw [h1, one_mul]
      by_cases hc : s = 0 ∧ b = 2
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc]
    have e2 : ∑ s ∈ (mk calm).states, ∑ b ∈ (Finset.univ : Finset (Fin 5)), (mk calm).prob s * (mk calm).chance b *
        (0 - (mk calm).welfare true s b) = ∑ s : Fin 3, ∑ b : Fin 5, (0 - calm true s b) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      show (1 : ℝ) * 1 * _ = _
      rw [one_mul, one_mul]
    refine e2.trans_le (le_of_le_of_eq ?_ (congrArg (· * (5 : ℝ)) e1.symm))
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, calm]
    norm_num

end Models

theorem borne_iff_deepest {lB lP : C.Law} {victim spared : C.State → W.Being → Prop} {z h D : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hv : ∀ s b, victim s b → C.welfare lB s b = z ∧ C.welfare lP s b = z - h)
    (hs : ∀ s b, spared s b → C.welfare lB s b = z - D ∧ C.welfare lP s b = z)
    (ho : ∀ s b, ¬ victim s b → ¬ spared s b → C.welfare lB s b = C.welfare lP s b)
    (v₀ : ∃ s b, victim s b) (s₀ : ∃ s b, spared s b) :
    Borne (C := C) (C.welfare lB) (C.welfare lP) ↔ D ≤ h := by
  constructor
  · intro hb
    obtain ⟨s, b, h1⟩ := v₀
    obtain ⟨s', b', h2⟩ := s₀
    obtain ⟨e1, e2⟩ := hv s b h1
    obtain ⟨e3, e4⟩ := hs s' b' h2
    have := (hb s b s' b' (by linarith) (by linarith)).1
    linarith
  · intro hDh s b s' b' h1 h2
    have k1 : victim s b := by
      by_contra hn
      by_cases hsp : spared s b
      · obtain ⟨e3, e4⟩ := hs s b hsp; linarith
      · linarith [ho s b hn hsp]
    have k2 : spared s' b' := by
      by_contra hn
      by_cases hvi : victim s' b'
      · obtain ⟨e1, e2⟩ := hv s' b' hvi; linarith
      · linarith [ho s' b' hvi hn]
    obtain ⟨e1, e2⟩ := hv s b k1
    obtain ⟨e3, e4⟩ := hs s' b' k2
    constructor <;> linarith

theorem triage_condition_is_conclusion {l : C.Law} (hj : C.Justified l) :
    (∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b → ¬ C.consents l s b →
      C.expWelfare l b < C.expWelfare l' b →
      (∀ b', Contract.expSuffering C l b' < Contract.expSuffering C l' b' →
        Contract.expSuffering C l' b' < Contract.expSuffering C l b) →
      (∀ᶠ T in atTop, ∀ k, lost C l l' T k ≤ lost C l' l T k) ∧ ∃ k, ∀ᶠ T in atTop, lost C l l' T k < lost C l' l T k) ↔
      Contract.ProtectsExAnte C l := by
  refine ⟨BareRescue.protects_of_losses hj, fun hp s b l' hl' hlt h1 h2 h3 => ?_⟩
  rcases hp s b l' hl' hlt with h | h | ⟨b', h4, h5⟩
  · exact (h1 h).elim
  · exact absurd h2 (not_lt.2 h)
  · exact absurd (h3 b' h4) (not_lt.2 h5)

theorem rule_idle_of_superior {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l) {l : C.Law} :
    C.JustifiedWithin (TortureRule C permits) l ↔ C.Justified l ∧ ¬ permits l :=
  RankedRules.rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, hs⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, RankedRules.verdict_of_superior hs⟩

theorem split_kept {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ} {p : W.Being} {x : W.Liberty}
    (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hnp : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) (ha : Floor C t a) (hb : ¬ Floor C t b) :
    OrderOfDecision C id {a, b} compt t = {a, b} := by
  obtain ⟨h1, h2⟩ := CrossingLottery.curb_lottery_free (compt := compt) (t := t) hx hl hf hfb hR
    (DeepSplitOrder.value_le_of_net hnet)
  by_cases hs : SuperiorP C (negS C a) (negS C b)
  · exact h1 hs hnp
  · exact (h2 hs fun _ => DeepSplitOrder.not_all_prefer_ban hnet).2 ha hb

theorem split_other_floor {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ} {p : W.Being} {x : W.Liberty}
    (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hnp : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T) (hfl : Floor C t b ∨ ¬ Floor C t a) :
    (SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (¬ SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt t = {b}) := by
  obtain ⟨h1, h2⟩ := CrossingLottery.curb_lottery_free (compt := compt) (t := t) hx hl hf hfb hR
    (DeepSplitOrder.value_le_of_net hnet)
  exact ⟨fun hs => h1 hs hnp, fun hs => (h2 hs fun _ => DeepSplitOrder.not_all_prefer_ban hnet).1 hfl⟩

section Split

variable {lP lB : C.Law}

def FallsLowest (C : Contract W) (lP lB : C.Law) : Prop :=
  ∃ k, (∀ s b, C.welfare lB s b < C.welfare lP s b → k ≤ C.welfare lB s b) ∧
    ∃ s b, C.welfare lP s b < C.welfare lB s b ∧ C.welfare lP s b < k

theorem fallsLowest_of_banded {lo hi : ℝ} (hB : Banded C lP lB lo hi) (hd : RuleResidues.DeepestLoss C lP lB lo) :
    FallsLowest C lP lB := by
  obtain ⟨s, b, h1, h2⟩ := hd
  exact ⟨lo, fun s b h => ((hB s b).2 h).1, s, b, h2, h1⟩

theorem never_beaten (hlow : FallsLowest C lP lB) : ¬ C.Superior lP lB ∧ (lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB) := by
  obtain ⟨k, h1, h2⟩ := hlow
  have h : ¬ C.Superior lP lB := fun hs => BareLifeFacts.lowest_objects h1 h2 hs.1
  exact ⟨h, fun hB => RankedRules.justifiedWithin_pair hB h⟩

theorem split_facts (hlow : FallsLowest C lP lB) (hnet : ∀ᶠ T in atTop, 0 < netGain C lP lB T) (hFB : lB ∈ C.feasible)
    (hFP : lP ∈ C.feasible) :
    (¬ C.Superior lP lB ∧ ¬ C.Superior lB lP) ∧ C.JustifiedWithin {lB, lP} lB ∧ C.JustifiedWithin {lB, lP} lP := by
  have h1 := never_beaten hlow
  have h2 : ¬ C.Superior lB lP := fun hs => DeepSplitOrder.not_all_prefer_ban hnet hs.1
  exact ⟨⟨h1.1, h2⟩, h1.2 hFB, by rw [Set.pair_comm]; exact RankedRules.justifiedWithin_pair hFP h2⟩

variable {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ} {p : W.Being} {x : W.Liberty}

theorem split_kept_facts (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hlow : FallsLowest C b a) (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T)
    (ha : Floor C t a) (hb : ¬ Floor C t b) : OrderOfDecision C id {a, b} compt t = {a, b} := by
  obtain ⟨k, h1, h2⟩ := hlow
  exact split_kept hx hl hf hfb hR (BareLifeFacts.lowest_objects h1 h2) hnet ha hb

theorem split_other_floor_facts (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hlow : FallsLowest C b a) (hnet : ∀ᶠ T in atTop, 0 < netGain C b a T)
    (hfl : Floor C t b ∨ ¬ Floor C t a) :
    (SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (¬ SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt t = {b}) := by
  obtain ⟨k, h1, h2⟩ := hlow
  exact split_other_floor hx hl hf hfb hR (BareLifeFacts.lowest_objects h1 h2) hnet hfl

end Split

end Lex.BareLifeBack
