import Lex.TotalAsChooser
import Lex.PairsAcrossModels
import Lex.DoorShutOnFew
import Lex.GroupLift
import Lex.Worlds

namespace Lex.HungerAndSale

open Finset Filter Contract FiniteLots

section Method

variable {W : World} {C : Contract W} {rule free : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

theorem rule_fails_freedom {b : W.Being} {x : W.Liberty} (hx : ¬ C.free rule b x) (hl : ExactLift C rule b x free)
    (hf : free ∈ C.feasible) (h : ∃ᶠ T in atTop, C.value T id rule ≤ C.value T id free) : ¬ FreedomTest C compt rule :=
  GroupLift.fails_of_lift hx hl hf (h.mono fun _ h => sub_nonneg.2 h)

theorem rule_not_superior (h : ∃ᶠ T in atTop, C.value T id rule < C.value T id free) :
    ¬ C.Superior rule free ∧ ∀ cap, ¬ C.SuperiorAPG cap rule free :=
  ⟨(TotalAsChooser.not_prefers h).2, fun cap => (TotalAsChooser.not_prefersAPG cap h).2⟩

theorem without_rule_kept {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} (hr : ¬ FreedomTest C compt rule)
    (hf : FreedomTest C compt free) (hR : AlikeReading.RightsTestR C A free ↔ AlikeReading.RightsTestR C A rule)
    (h : ∃ᶠ T in atTop, valueP C T id (A (negS C rule)) < valueP C T id (A (negS C free))) :
    ¬ SuperiorP C (A (negS C rule)) (A (negS C free)) ∧ free ∈ OrderOfDecision C A {free, rule} compt t ∧
      (rule ∈ OrderOfDecision C A {free, rule} compt t ↔ Floor C t rule ∧ ¬ Floor C t free) := by
  have hs : ¬ SuperiorP C (A (negS C rule)) (A (negS C free)) := fun hs => TotalAsChooser.not_prefersP h hs.1
  have sf : SufferingTest C A {free, rule} free := AveragedRelief.suff_pass hs
  refine ⟨hs, PairsAcrossModels.first_kept hf hr, (PairsAcrossModels.second_iff hf hr hR).trans ?_⟩
  exact ⟨fun h => h.resolve_left fun h => h.2 sf, Or.inr⟩

theorem both_totals {H K : Finset W.Being} (hd : Disjoint H K)
    (ho : ∀ s b, b ∉ H → b ∉ K → C.welfare rule s b = C.welfare free s b ∧ C.suffering rule s b = C.suffering free s b)
    (hH : ∀ s, ∀ b ∈ H, C.suffering rule s b - C.suffering free s b ≤ C.welfare free s b - C.welfare rule s b)
    (hK : ∀ s, ∀ b ∈ K, C.suffering free s b - C.suffering rule s b ≤ C.welfare rule s b - C.welfare free s b)
    (h : TotalAsChooser.total C K (C.welfare rule) - TotalAsChooser.total C K (C.welfare free) <
      TotalAsChooser.total C H (negS C free) - TotalAsChooser.total C H (negS C rule)) :
    (∀ᶠ T in atTop, C.value T id rule < C.value T id free) ∧
      ∀ᶠ T in atTop, valueP C T id (negS C rule) < valueP C T id (negS C free) := by
  classical
  have un : ∀ w, TotalAsChooser.total C (H ∪ K) w = TotalAsChooser.total C H w + TotalAsChooser.total C K w := fun w => by
    unfold TotalAsChooser.total
    rw [Finset.product_union, Finset.sum_union]
    exact Finset.disjoint_product.2 (Or.inr hd)
  have cmp : ∀ (S : Finset W.Being) (p q r u : C.State → W.Being → ℝ), (∀ s, ∀ b ∈ S, p s b - q s b ≤ r s b - u s b) →
      TotalAsChooser.total C S p - TotalAsChooser.total C S q ≤ TotalAsChooser.total C S r - TotalAsChooser.total C S u :=
    fun S p q r u hS => by
      unfold TotalAsChooser.total
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hS i.1 i.2 (Finset.mem_product.1 hi).2) (C.weight_pos i.1 i.2).le
  have k1 := cmp H (negS C free) (negS C rule) (C.welfare free) (C.welfare rule) fun s b hb => by
    have := hH s b hb; unfold negS; linarith
  have k2 := cmp K (negS C rule) (negS C free) (C.welfare rule) (C.welfare free) fun s b hb => by
    have := hK s b hb; unfold negS; linarith
  have out : ∀ s b, b ∉ H ∪ K → C.welfare rule s b = C.welfare free s b ∧ C.suffering rule s b = C.suffering free s b :=
    fun s b hb => by rw [Finset.mem_union, not_or] at hb; exact ho s b hb.1 hb.2
  constructor
  · refine TotalAsChooser.eventually_of_total (S := H ∪ K) (fun s b hb => (out s b hb).1.symm) ?_
    rw [un, un]; linarith
  · refine TotalAsChooser.eventually_of_total (S := H ∪ K) (fun s b hb => congrArg Neg.neg (out s b hb).2.symm) ?_
    rw [un, un]; linarith

theorem kept_for_suffering (hs : SuperiorP C (negS C rule) (negS C free)) (hn : ¬ C.Prefers free rule)
    (hr : ¬ FreedomTest C compt rule) (hf : FreedomTest C compt free) (hR : RightsTest C free ↔ RightsTest C rule) :
    rule ∈ OrderOfDecision C id {free, rule} compt t := by
  refine (PairsAcrossModels.second_iff hf hr hR).2 (Or.inl ⟨?_, fun hp => hn (hp rule (Or.inr rfl) hs)⟩)
  rw [Set.pair_comm]
  exact AveragedRelief.suff_pass (A := id) (CrossingLottery.superiorP_asymm hs)

theorem total_averaged (cap : W.Being → Prop) (T : ℕ) (w : C.State → W.Being → ℝ) :
    valueP C T id (C.apgProfile cap w) = valueP C T id w := by
  rw [valueP_eq_beings, valueP_eq_beings]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true, id, conductPart_eq]
    exact tower (fun x => w x b)
  · simp only [hb, ite_false]

theorem without_rule_kept_averaged (cap : W.Being → Prop) (hr : ¬ FreedomTest C compt rule) (hf : FreedomTest C compt free)
    (hR : AlikeReading.RightsTestR C (C.apgProfile cap) free ↔ AlikeReading.RightsTestR C (C.apgProfile cap) rule)
    (h : ∃ᶠ T in atTop, valueP C T id (negS C rule) < valueP C T id (negS C free)) :
    free ∈ OrderOfDecision C (C.apgProfile cap) {free, rule} compt t ∧
      (rule ∈ OrderOfDecision C (C.apgProfile cap) {free, rule} compt t ↔ Floor C t rule ∧ ¬ Floor C t free) :=
  (without_rule_kept hr hf hR (h.mono fun T hT => by rwa [total_averaged, total_averaged])).2

end Method

namespace Catch

open Worlds.Small

noncomputable def wt (α : ℝ) (b : Fin 5) : ℝ := if b = 4 then α else 1

def lv (a k z h c s : ℝ) (l : Bool) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then a - h else a) else if b = 1 then (if l then k else k - c) else if b = 4 then (if l then z else z - s) else a

noncomputable abbrev catch_ {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (a k z h c s : ℝ) : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := S, states := Finset.univ, bad := bad
      bad_actor := fun s b h => by
        show b.val < 3
        have h1 := s.1.isLt
        have h2 : b.val = s.1.val := h
        omega
      some_bad := by decide, some_good := by decide, bad_possible := by decide
      chance := wt α, chance_pos := fun b => by unfold wt; split_ifs <;> linarith, standing := wt α
      standing_split := fun L => by simp, copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kindF, wt]
      animal_lower := fun b b' hb hb' => by apply le_of_lt; fin_cases b <;> fin_cases b' <;> simp_all [kindF, wt] }
    (.table (fun l _ b => lv a k z h c s l b) fun _ _ _ h => (h trivial).elim)
    (N := { free := fun l b _ => b = 0 → l = false, Measure := Empty, without := fun _ m => m.elim, needs := fun _ _ => ∅ })

variable {α : ℝ} {hα : 0 < α} {hα1 : α < 1} {a k z h c s : ℝ}

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (v : Fin 5 → ℝ) :
    valueP (catch_ hα hα1 a k z h c s) T φ (fun _ => v) = 6 * (φ (v 0) + φ (v 1) + φ (v 2) + φ (v 3) + α * φ (v 4)) := by
  change ∑ s ∈ (Finset.univ : Finset S), ∑ b ∈ world.upto T, (1 : ℝ) * wt α b * φ (v b) = _
  rw [upto_all, Finset.sum_const]
  simp [Fin.sum_univ_five, wt]
  ring

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : Bool) : (catch_ hα hα1 a k z h c s).value T φ l =
    6 * (φ (if l then a - h else a) + φ (if l then k else k - c) + φ a + φ a + α * φ (if l then z else z - s)) :=
  valueP_eq T φ (lv a k z h c s l)

theorem negS_eq (l : Bool) : negS (catch_ hα hα1 a k z h c s) l = fun _ b => min (lv a k z h c s l b) 0 := by
  funext s' b
  change -max (-(lv a k z h c s l b)) 0 = _
  rw [← min_neg_neg, neg_neg, neg_zero]

theorem suffering_total (T : ℕ) (l : Bool) : valueP (catch_ hα hα1 a k z h c s) T id (negS (catch_ hα hα1 a k z h c s) l) =
    6 * (min (if l then a - h else a) 0 + min (if l then k else k - c) 0 + min a 0 + min a 0 + α * min (if l then z else z - s) 0) := by
  rw [negS_eq]; exact valueP_eq T id fun b => min (lv a k z h c s l b) 0

theorem rights (l : Bool) : RightsTest (catch_ hα hα1 a k z h c s) l := rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl

theorem free_passes (compt) : FreedomTest (catch_ hα hα1 a k z h c s) compt false := freedomTest_of_free _ fun _ _ _ => rfl

theorem lift : ExactLift (catch_ hα hα1 a k z h c s) true (0 : Fin 5) () false :=
  ⟨fun _ => rfl, fun b y hn => by
    have hb : b ≠ 0 := fun e => hn ⟨e, rfl⟩
    exact iff_of_true (fun e => absurd e hb) fun e => absurd e hb,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun m => m.elim⟩

theorem bound : ¬ (catch_ hα hα1 a k z h c s).free true (0 : Fin 5) () := fun e => absurd (e rfl) (by simp)

theorem total_iff (T : ℕ) : (catch_ hα hα1 a k z h c s).value T id true < (catch_ hα hα1 a k z h c s).value T id false ↔
    c + α * s < h := by
  rw [value_eq, value_eq]
  simp only [id, ite_true, Bool.false_eq_true, ite_false]
  constructor <;> intro h <;> nlinarith

theorem rule_freedom_iff (hh : 0 ≤ h) (compt) : FreedomTest (catch_ hα hα1 a k z h c s) compt true ↔ h < c + α * s := by
  constructor
  · intro hF
    by_contra hc
    refine rule_fails_freedom bound lift (Set.mem_univ _) (Eventually.of_forall fun T => ?_).frequently hF
    rw [value_eq, value_eq]
    simp only [id, ite_true, Bool.false_eq_true, ite_false]
    push Not at hc
    nlinarith
  · intro hc x y hx l' _ hl
    have hx0 : x = (0 : Fin 5) := by
      by_contra hn
      exact hx fun e => absurd e hn
    subst hx0
    cases l' with
    | true => exact absurd hl.frees hx
    | false =>
      refine Eventually.of_forall fun T => ?_
      have ej : judged (catch_ hα hα1 a k z h c s) compt true false (0 : Fin 5) = (catch_ hα hα1 a k z h c s).welfare false := by
        funext s' x
        unfold judged
        split_ifs with hq
        · rw [hq.1]
          refine max_eq_left ?_
          change a - h ≤ a
          linarith
        · rfl
      rw [ej]
      change (catch_ hα hα1 a k z h c s).value T id false < _
      rw [value_eq, value_eq]
      simp only [id, ite_true, Bool.false_eq_true, ite_false]
      nlinarith

theorem verdict (hs : 0 ≤ s) (hh : 0 ≤ h) (hhs : α * s < h) (compt) (t : ℝ) :
    let C := catch_ hα hα1 0 0 0 h 0 s
    ¬ FreedomTest C compt true ∧ ¬ C.Superior true false ∧ false ∈ OrderOfDecision C id {false, true} compt t ∧
      (true ∈ OrderOfDecision C id {false, true} compt t ↔ t ≤ -h ∧ -s < t) := by
  intro C
  have hF : ¬ FreedomTest C compt true := fun hF => by have := (rule_freedom_iff hh compt).1 hF; linarith
  have key := without_rule_kept (C := C) (A := id) (rule := true) (free := false) (t := t) hF (free_passes compt)
    (iff_of_true (rights _) (rights _)) (Eventually.of_forall fun T => by
      change valueP C T id (negS C true) < valueP C T id (negS C false)
      rw [suffering_total, suffering_total]
      simp only [ite_true, Bool.false_eq_true, ite_false, zero_sub, neg_zero, min_self, min_eq_left (neg_nonpos.2 hh),
        min_eq_left (neg_nonpos.2 hs)]
      nlinarith).frequently
  refine ⟨hF, (rule_not_superior (Eventually.of_forall fun T => (total_iff T).2 (by linarith)).frequently).1, key.2.1,
    key.2.2.trans ?_⟩
  have f1 : Floor C t true ↔ t ≤ -h := by
    constructor
    · intro hf; have := hf ((0, 0) : S) (0 : Fin 5); change t ≤ 0 - h at this; linarith
    · intro ht s' b
      change t ≤ lv 0 0 0 h 0 s true b
      unfold lv; split_ifs <;> simp_all <;> linarith
  have f2 : Floor C t false ↔ t ≤ -s := by
    constructor
    · intro hf; have := hf ((0, 0) : S) (4 : Fin 5); change t ≤ 0 - s at this; linarith
    · intro ht s' b
      change t ≤ lv 0 0 0 h 0 s false b
      unfold lv; split_ifs <;> simp_all <;> linarith
  rw [f1, f2, not_le]

theorem other_weight : (∀ compt, ¬ FreedomTest (catch_ (α := 1 / 4) (by norm_num) (by norm_num) 0 0 0 2 0 6) compt true) ∧
    (catch_ (α := 1 / 2) (by norm_num) (by norm_num) 0 0 0 2 0 6).Superior true false := by
  refine ⟨fun compt hF => ?_, Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · have := (rule_freedom_iff (by norm_num) compt).1 hF; norm_num at this
  · rw [value_eq, value_eq]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have hc := hφ.2.2 (Set.mem_univ (-6)) (Set.mem_univ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm := hφ.1 (by norm_num : (1 / 2 : ℝ) • (-6 : ℝ) + (1 / 2 : ℝ) • (0 : ℝ) ≤ 0 - 2)
    simp only [smul_eq_mul] at hc hm
    have e : (0 : ℝ) - 6 = -6 := by norm_num
    have e' : (0 : ℝ) - 0 = 0 := by norm_num
    rw [e, e']
    linarith
  · rw [value_eq, value_eq]; norm_num

theorem carer_turns_it : (1 / 2 : ℝ) * 2 < 3 / 2 ∧
    (catch_ (α := 1 / 2) (by norm_num) (by norm_num) 10 10 10 (3 / 2) 2 2).Superior true false := by
  refine ⟨by norm_num, Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [value_eq, value_eq]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have h1 := hφ.1 (by norm_num : (10 : ℝ) - 2 ≤ 10 - 3 / 2)
    have h2 := hφ.1 (by norm_num : (10 : ℝ) - 2 ≤ 10)
    generalize φ (10 - 3 / 2) = p at *
    generalize φ (10 - 2) = q at *
    generalize φ 10 = r at *
    linarith
  · rw [value_eq, value_eq]; norm_num

theorem suffering_alone (compt) : let C := catch_ (α := 1 / 2) (by norm_num) (by norm_num) 0 10 0 (3 / 2) 2 2
    (∀ T, valueP C T id (negS C true) < valueP C T id (negS C false)) ∧ FreedomTest C compt true := by
  refine ⟨fun T => ?_, (rule_freedom_iff (by norm_num) compt).2 (by norm_num)⟩
  rw [suffering_total, suffering_total]; norm_num

theorem loss_that_is_no_suffering (compt) (t : ℝ) : let C := catch_ (α := 1 / 2) (by norm_num) (by norm_num) 10 10 0 3 0 2
    (∀ T, C.value T id true < C.value T id false) ∧ ¬ FreedomTest C compt true ∧
      true ∈ OrderOfDecision C id {false, true} compt t := by
  intro C
  have tot : ∀ T, C.value T id true < C.value T id false := fun T => (total_iff T).2 (by norm_num)
  have hF : ¬ FreedomTest C compt true := fun hF => by have := (rule_freedom_iff (by norm_num) compt).1 hF; norm_num at this
  refine ⟨tot, hF, kept_for_suffering ?_ (fun hp => ?_) hF (free_passes compt) (iff_of_true (rights _) (rights _))⟩
  · rw [negS_eq, negS_eq]
    refine superiorP_of_le (fun s' b => ?_) ⟨((0, 0) : S), (4 : Fin 5), ?_⟩
    · unfold lv; split_ifs <;> simp_all
      norm_num
    · unfold lv; norm_num
  · obtain ⟨T, hT⟩ := hp.exists
    have h1 := hT _ (chooser_min 0)
    rw [value_eq, value_eq] at h1
    norm_num at h1

end Catch

section Count

variable {ι : Type*} {I : Finset ι} {w x y : ι → ℝ}

def NoLess (I : Finset ι) (w x y : ι → ℝ) : Prop :=
  ∀ e : ι → ℝ, (∀ i ∈ I, 0 ≤ e i ∧ e i ≤ w i) →
    ∃ f : ι → ℝ, (∀ i ∈ I, 0 ≤ f i ∧ f i ≤ w i) ∧ ∑ i ∈ I, f i = ∑ i ∈ I, e i ∧ ∑ i ∈ I, f i * y i ≤ ∑ i ∈ I, e i * x i

theorem count_iff (hw : ∀ i ∈ I, 0 ≤ w i) : Weak I w x y ↔ NoLess I w x y := by
  have e1 : NoLess I w x y ↔ DoorShutOnFew.WorstFirst I w (fun i => -x i) fun i => -y i := by
    unfold NoLess DoorShutOnFew.WorstFirst
    refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
  have e2 : ∀ (u : ι → ℝ) (k : ℝ), ∑ i ∈ I, w i * min (u i) k = k * ∑ i ∈ I, w i - DoorShutOnFew.excess I w (fun i => -u i) (-k) := by
    intro u k
    have := DoorShutOnFew.sum_min I w (fun _ => 0) (fun i => -u i) k
    simp only [zero_sub, neg_neg] at this
    exact this
  rw [e1, DoorShutOnFew.worstFirst_iff hw, weak_iff_caps]
  constructor
  · intro h r
    have := h (-r)
    rw [e2, e2, neg_neg] at this
    linarith
  · intro h k
    rw [e2, e2]
    linarith [h (-k)]

theorem count_superior_iff (hw : ∀ i ∈ I, 0 ≤ w i) : Sup I w x y ↔ NoLess I w x y ∧ ∃ f : ι → ℝ, (∀ i ∈ I, 0 ≤ f i ∧ f i ≤ w i) ∧
    ∀ e : ι → ℝ, (∀ i ∈ I, 0 ≤ e i ∧ e i ≤ w i) → ∑ i ∈ I, e i = ∑ i ∈ I, f i → ∑ i ∈ I, f i * y i < ∑ i ∈ I, e i * x i := by
  have e : Sup I w x y ↔ Weak I w x y ∧ ¬ Weak I w y x := by
    unfold Sup
    refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ hc => absurd (hc φ hφ) (not_le.2 h), fun h => ?_⟩
    unfold Weak at h
    push Not at h
    exact h
  rw [e, count_iff hw, count_iff hw]
  refine and_congr_right fun _ => ?_
  unfold NoLess
  push Not
  rfl

theorem caps_of_likelier {K : ℝ} (h : ∀ r < K, ∑ i ∈ I, (if x i ≤ r then w i else 0) ≤ ∑ i ∈ I, if y i ≤ r then w i else 0) :
    ∀ (n : ℕ) (k : ℝ), k ≤ K → ((I.image x ∪ I.image y).filter (· < k)).card = n →
      ∑ i ∈ I, w i * max (k - x i) 0 ≤ ∑ i ∈ I, w i * max (k - y i) 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hn
    set V := (I.image x ∪ I.image y).filter (· < k) with hV
    rcases V.eq_empty_or_nonempty with h0 | hne
    · have z : ∀ u : ι → ℝ, (∀ i ∈ I, u i ∈ I.image x ∪ I.image y) → ∑ i ∈ I, w i * max (k - u i) 0 = 0 := fun u hu =>
        Finset.sum_eq_zero fun i hi => by
          have : ¬ u i < k := fun hlt => by
            have : u i ∈ V := Finset.mem_filter.2 ⟨hu i hi, hlt⟩
            rw [h0] at this; exact absurd this (Finset.notMem_empty _)
          rw [max_eq_right (by linarith [not_lt.1 this]), mul_zero]
      rw [z x fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem x hi),
        z y fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem y hi)]
    · set v := V.max' hne with hv
      have hvV : v ∈ V := V.max'_mem hne
      have hvk : v < k := (Finset.mem_filter.1 hvV).2
      have step : ∀ u : ι → ℝ, (∀ i ∈ I, u i ∈ I.image x ∪ I.image y) → ∑ i ∈ I, w i * max (k - u i) 0 =
          ∑ i ∈ I, w i * max (v - u i) 0 + (k - v) * ∑ i ∈ I, if u i ≤ v then w i else 0 := fun u hu => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases hc : u i ≤ v
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · have : ¬ u i < k := fun hlt => hc (V.le_max' _ (Finset.mem_filter.2 ⟨hu i hi, hlt⟩))
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc), max_eq_right (by linarith [not_lt.1 this]), max_eq_right (by linarith [not_le.1 hc])]; ring
      rw [step x fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem x hi),
        step y fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem y hi)]
      have hlt : ((I.image x ∪ I.image y).filter (· < v)).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun q hq => ?_, fun hs => ?_⟩
        · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans hvk⟩
        · exact absurd (Finset.mem_filter.1 (hs hvV)).2 (lt_irrefl _)
      have h1 := ih _ hlt v (hvk.le.trans hk) rfl
      have h2 := mul_le_mul_of_nonneg_left (h v (lt_of_lt_of_le hvk hk)) (sub_pos.2 hvk).le
      linarith

theorem same_liberty (hw : ∀ i ∈ I, 0 ≤ w i) {K : ℝ} (top : ∀ i ∈ I, x i ≤ K)
    (h : ∀ r < K, ∑ i ∈ I, (if x i ≤ r then w i else 0) ≤ ∑ i ∈ I, if y i ≤ r then w i else 0)
    (mean : ∑ i ∈ I, w i * y i < ∑ i ∈ I, w i * x i) : Sup I w x y := by
  have e : ∀ (u : ι → ℝ) (k : ℝ), ∑ i ∈ I, w i * min (u i) k = k * ∑ i ∈ I, w i - ∑ i ∈ I, w i * max (k - u i) 0 := fun u k => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (u i) k with hc | hc
    · rw [min_eq_left hc, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hc, max_eq_right (by linarith)]; ring
  refine ⟨weak_iff_caps.2 fun k => ?_, id, chooser_id, mean⟩
  rcases le_total k K with hk | hk
  · rw [e, e]
    linarith [caps_of_likelier h _ k hk rfl]
  · refine ((Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left (y i) k) (hw i hi)).trans mean.le).trans_eq ?_
    exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left ((top i hi).trans hk)]

theorem others_lose [DecidableEq ι] {P Q : Finset ι} (hPQ : Disjoint P Q) (hw : ∀ i ∈ Q, 0 ≤ w i) (hs : Sup P w x y) {M : ℝ}
    (hx : ∀ i ∈ P, x i ≤ M) (hy : ∀ i ∈ P, y i ≤ M) (hQ : ∀ i ∈ Q, x i < y i → M ≤ x i)
    (h : ∑ i ∈ Q, w i * max (y i - x i) 0 ≤ ∑ i ∈ P, w i * (x i - y i)) : Sup (P ∪ Q) w x y := by
  obtain ⟨h1, k0, h2⟩ := sup_iff_caps.1 hs
  have full : ∀ k, M ≤ k → ∀ u : ι → ℝ, (∀ i ∈ P, u i ≤ M) → ∑ i ∈ P, w i * min (u i) k = ∑ i ∈ P, w i * u i := fun k hk u hu =>
    Finset.sum_congr rfl fun i hi => by rw [min_eq_left ((hu i hi).trans hk)]
  have low : ∀ k ≤ M, ∑ i ∈ Q, w i * min (y i) k ≤ ∑ i ∈ Q, w i * min (x i) k := fun k hk =>
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
      rcases lt_or_ge (x i) (y i) with hc | hc
      · rw [min_eq_right (hk.trans (hQ i hi hc))]; exact min_le_right _ _
      · exact min_le_min_right k hc) (hw i hi)
  refine sup_iff_caps.2 ⟨fun k => ?_, min k0 M, ?_⟩
  · rw [Finset.sum_union hPQ, Finset.sum_union hPQ]
    rcases le_total k M with hk | hk
    · exact add_le_add (h1 k) (low k hk)
    · rw [full k hk x hx, full k hk y hy]
      have hl : ∑ i ∈ Q, w i * min (y i) k ≤ ∑ i ∈ Q, w i * min (x i) k + ∑ i ∈ Q, w i * max (y i - x i) 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
        rcases le_total (y i) (x i) with hc | hc
        · exact (min_le_min_right k hc).trans (le_add_of_nonneg_right (le_max_right _ _))
        · rw [max_eq_left (by linarith)]
          rcases le_total (x i) k with hc' | hc'
          · rw [min_eq_left hc']; linarith [min_le_left (y i) k]
          · rw [min_eq_right hc']; linarith [min_le_right (y i) k]
      simp only [mul_sub, Finset.sum_sub_distrib] at h
      linarith
  · rw [Finset.sum_union hPQ, Finset.sum_union hPQ]
    refine add_lt_add_of_lt_of_le ?_ (low _ (min_le_right _ _))
    rcases le_total k0 M with hk | hk
    · rwa [min_eq_left hk]
    · rw [min_eq_right hk, full M le_rfl x hx, full M le_rfl y hy]
      rwa [full k0 hk x hx, full k0 hk y hy] at h2

end Count

section Said

variable {W : World} {C : Contract W} {ban free : C.State → W.Being → ℝ}

theorem serves_better_iff (S : Finset W.Being) (ho : ∀ s b, b ∉ S → ban s b = free s b) :
    SuperiorP C ban free ↔ NoLess (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => ban i.1 i.2) (fun i => free i.1 i.2) ∧
      ∃ f : C.State × W.Being → ℝ, (∀ i ∈ C.states ×ˢ S, 0 ≤ f i ∧ f i ≤ C.prob i.1 * C.chance i.2) ∧
        ∀ e : C.State × W.Being → ℝ, (∀ i ∈ C.states ×ˢ S, 0 ≤ e i ∧ e i ≤ C.prob i.1 * C.chance i.2) →
          ∑ i ∈ C.states ×ˢ S, e i = ∑ i ∈ C.states ×ˢ S, f i →
            ∑ i ∈ C.states ×ˢ S, f i * free i.1 i.2 < ∑ i ∈ C.states ×ˢ S, e i * ban i.1 i.2 := by
  rw [superiorP_iff (BareAnyTwo.onLots S ho), count_superior_iff BareAnyTwo.wt_nonneg]

theorem others_lose_contract [DecidableEq W.Being] {b₀ : W.Being} {K : Finset W.Being} (hb : b₀ ∉ K)
    (ho : ∀ s b, b ≠ b₀ → b ∉ K → ban s b = free s b)
    (hs : Sup (C.states ×ˢ {b₀}) (fun i => C.prob i.1 * C.chance i.2) (fun i => ban i.1 i.2) fun i => free i.1 i.2) {M : ℝ}
    (h1 : ∀ s, ban s b₀ ≤ M) (h2 : ∀ s, free s b₀ ≤ M) (hK : ∀ s, ∀ b ∈ K, ban s b < free s b → M ≤ ban s b)
    (h : ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * max (free i.1 i.2 - ban i.1 i.2) 0 ≤
      ∑ i ∈ C.states ×ˢ ({b₀} : Finset W.Being), C.prob i.1 * C.chance i.2 * (ban i.1 i.2 - free i.1 i.2)) :
    SuperiorP C ban free := by
  classical
  rw [superiorP_iff (BareAnyTwo.onLots ({b₀} ∪ K) fun s b hn => by
    rw [Finset.mem_union, Finset.mem_singleton, not_or] at hn; exact ho s b hn.1 hn.2), Finset.product_union]
  refine others_lose ?_ BareAnyTwo.wt_nonneg hs (M := M) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => hK i.1 i.2 (Finset.mem_product.1 hi).2) h
  · rw [Finset.disjoint_left]
    rintro ⟨s, b⟩ h1 h2
    exact hb (Finset.mem_singleton.1 (Finset.mem_product.1 h1).2 ▸ (Finset.mem_product.1 h2).2)
  · rw [Finset.mem_singleton.1 (Finset.mem_product.1 hi).2]; exact h1 _
  · rw [Finset.mem_singleton.1 (Finset.mem_product.1 hi).2]; exact h2 _

theorem rejects {l l' : C.Law} (hf : l ∈ C.feasible) (h : C.Superior l l') : ¬ C.Justified l' := fun hj => hj.2 l hf h

end Said

namespace Buyer

def lv (v u : Bool → Fin 4 → ℝ) (l : Bool) (s b : Fin 4) : ℝ := if b = 0 then v l s else if b = 1 then u l s else 30

noncomputable abbrev sale (v u : Bool → Fin 4 → ℝ) : Contract (Worlds.pers 4 (fun _ => .human) fun _ => by decide) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit (lv v u) (fun _ _ _ => ()) fun l b => b = 0 → l = false

variable {v u : Bool → Fin 4 → ℝ}

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : Bool) : (sale v u).value T φ l =
    (φ (v l 0) + φ (v l 1) + φ (v l 2) + φ (v l 3)) + (φ (u l 0) + φ (u l 1) + φ (u l 2) + φ (u l 3)) + 8 * φ 30 := by
  rw [Worlds.mkPersOneBad_value]; simp [lv, Fin.sum_univ_four]; ring

theorem split {φ ψ : ℝ → ℝ} (hφ : Chooser φ) (hψ : Chooser ψ) (h1 : ∀ T, (sale v u).value T φ true < (sale v u).value T φ false)
    (h2 : ∀ T, (sale v u).value T ψ false < (sale v u).value T ψ true) :
    ¬ (sale v u).Superior true false ∧ ¬ (sale v u).Superior false true :=
  ⟨not_superior_of_lt hφ (Eventually.of_forall h1), not_superior_of_lt hψ (Eventually.of_forall h2)⟩

def vUnlike : Bool → Fin 4 → ℝ := fun l => if l then ![8, 17, 17, 24] else ![8, 19, 19, 19]

theorem liberty_worth_unlike : (∀ s, vUnlike true s = 24 - (![16, 7, 7, 0] : Fin 4 → ℝ) s) ∧ (∀ s, vUnlike false s ≤ 24) ∧
    (∀ r < (24 : ℝ) - (16 + 7 + 7 + 0) / 4, ∑ s, (if vUnlike true s ≤ r then (1 : ℝ) else 0) ≤ ∑ s, if vUnlike false s ≤ r then 1 else 0) ∧
    ∑ s, vUnlike false s < ∑ s, vUnlike true s ∧
    ¬ (sale vUnlike fun _ _ => 30).Superior true false ∧ ¬ (sale vUnlike fun _ _ => 30).Superior false true := by
  refine ⟨fun s => by fin_cases s <;> norm_num [vUnlike], fun s => by fin_cases s <;> norm_num [vUnlike], fun r hr => ?_,
    by norm_num [vUnlike, Fin.sum_univ_four], split (chooser_min 19) chooser_id (fun T => ?_) fun T => ?_⟩
  · simp only [vUnlike, Fin.sum_univ_four, ite_true, Bool.false_eq_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h1 : ¬ (17 : ℝ) ≤ r := by linarith
    have h2 : ¬ (24 : ℝ) ≤ r := by linarith
    have h3 : ¬ (19 : ℝ) ≤ r := by linarith
    simp only [h1, h2, h3, ite_false]
    exact le_rfl
  · rw [value_eq, value_eq]; norm_num [vUnlike]
  · rw [value_eq, value_eq]; norm_num [vUnlike]

def vMean : Bool → Fin 4 → ℝ := fun l => if l then ![12, 12, 12, 1] else ![5, 5, 10, 10]

theorem average_alone : ∑ s, vMean false s < ∑ s, vMean true s ∧
    ¬ (sale vMean fun _ _ => 30).Superior true false ∧ ¬ (sale vMean fun _ _ => 30).Superior false true := by
  refine ⟨by norm_num [vMean, Fin.sum_univ_four], split (chooser_min 5) chooser_id (fun T => ?_) fun T => ?_⟩ <;>
    rw [value_eq, value_eq] <;> norm_num [vMean]

def vLib (q : ℝ) : Bool → Fin 4 → ℝ := fun l => if l then ![10 - q, 10 - q, 10 - q, 10 - q] else ![5, 5, 10, 10]

theorem liberty_left_out : (sale (vLib 0) fun _ _ => 30).Superior true false ∧
    ¬ (sale (vLib 3) fun _ _ => 30).Superior true false ∧ ¬ (sale (vLib 3) fun _ _ => 30).Superior false true := by
  refine ⟨⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩,
    split chooser_id (chooser_min 7) (fun T => ?_) fun T => ?_⟩
  · have := hφ.1 (by norm_num : (5 : ℝ) ≤ 10)
    rw [value_eq, value_eq]; simp [vLib]; linarith
  · rw [value_eq, value_eq]; norm_num [vLib]
  · rw [value_eq, value_eq]; norm_num [vLib]
  · rw [value_eq, value_eq]; norm_num [vLib]

def uLow : Bool → Fin 4 → ℝ := fun l _ => if l then 2 else 3

theorem other_stands_lower : ¬ (sale (vLib 0) uLow).Superior true false ∧ ¬ (sale (vLib 0) uLow).Superior false true :=
  split (chooser_min 3) chooser_id (fun T => by rw [value_eq, value_eq]; norm_num [vLib, uLow])
    fun T => by rw [value_eq, value_eq]; norm_num [vLib, uLow]

end Buyer

end Lex.HungerAndSale
