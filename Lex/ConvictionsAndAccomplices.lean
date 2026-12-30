import Lex.AveragedRelief
import Lex.TotalAsChooser
import Lex.Worlds
import Lex.WithheldPower
import Lex.CrossingLottery
import Lex.CrimPairs

namespace Lex.ConvictionsAndAccomplices

open Finset Contract AveragedRelief

variable {W : World} {C : Contract W} {n c : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

private theorem logic {p q r s : Prop} : ¬ (q ∧ ¬ p ∨ s ∧ ¬ r ∨ (p → q) ∧ (r → s)) ↔
    (p ∧ ¬ q) ∧ (s → r) ∨ (r ∧ ¬ s) ∧ (q → p) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp [*]

theorem dropped_iff (hF : FreedomTest C compt n ↔ FreedomTest C compt c)
    (hR : AlikeReading.RightsTestR C A n ↔ AlikeReading.RightsTestR C A c) :
    c ∉ OrderOfDecision C A {n, c} compt t ↔
      ((SufferingTest C A {n, c} n ∧ ¬ SufferingTest C A {n, c} c) ∧ (Floor C t c → Floor C t n)) ∨
      ((Floor C t n ∧ ¬ Floor C t c) ∧ (SufferingTest C A {n, c} c → SufferingTest C A {n, c} n)) := by
  rw [WithheldPower.mem_od_pair' hF hR]
  exact logic

theorem graver_falls_avg (low : Raised (A (C.welfare n)) (A (C.welfare c))) (hs : SuperiorP C (A (negS C n)) (A (negS C c)))
    (hF : FreedomTest C compt c → FreedomTest C compt n)
    (hR : AlikeReading.RightsTestR C A c → AlikeReading.RightsTestR C A n)
    (hf : ∀ s x, C.welfare n s x < C.welfare c s x → ∃ s' x', C.welfare c s' x' ≤ C.welfare n s x) :
    ¬ SuperiorP C (A (C.welfare c)) (A (C.welfare n)) ∧ ∀ t, OrderOfDecision C A {n, c} compt t = {n} :=
  ⟨not_rejected low, fun _ => kept_alone low hs hF hR (floor_of_low hf)⟩

theorem graver_falls {s0 : C.State} {x0 : W.Being} (h0 : C.welfare c s0 x0 < C.welfare n s0 x0)
    (above : ∀ s x, C.welfare n s x < C.welfare c s x → C.welfare c s0 x0 < C.welfare n s x)
    (hs : SuperiorP C (negS C n) (negS C c)) (hF : FreedomTest C compt c → FreedomTest C compt n)
    (hR : RightsTest C c → RightsTest C n) :
    ¬ C.Superior c n ∧ ∀ t, OrderOfDecision C id {n, c} compt t = {n} :=
  graver_falls_avg (A := id) ⟨s0, x0, h0, above⟩ hs hF hR fun s x h => ⟨s0, x0, (above s x h).le⟩

theorem prison_falls (hfree : ∀ b x, C.free n b x) {s0 : C.State} {x0 : W.Being} (h0 : C.welfare c s0 x0 < C.welfare n s0 x0)
    (above : ∀ s x, C.welfare n s x < C.welfare c s x → C.welfare c s0 x0 < C.welfare n s x)
    (hs : ∀ s x, C.suffering n s x ≤ C.suffering c s x) (hs' : ∃ s x, C.suffering n s x < C.suffering c s x)
    (hR : RightsTest C c → RightsTest C n) :
    ¬ C.Superior c n ∧ ∀ t, OrderOfDecision C id {n, c} compt t = {n} :=
  graver_falls h0 above
    (superiorP_of_le (fun s x => neg_le_neg (hs s x)) (hs'.imp fun _ h => h.imp fun _ h => neg_lt_neg h))
    (fun _ => freedomTest_of_free C hfree) hR

theorem beside (hfree : ∀ b x, C.free n b x) (h1 : ¬ SuperiorP C (A (negS C n)) (A (negS C c)))
    (h2 : ¬ SuperiorP C (A (negS C c)) (A (negS C n)))
    (hR : AlikeReading.RightsTestR C A n ↔ AlikeReading.RightsTestR C A c) (hf : Floor C t c → Floor C t n) :
    n ∈ OrderOfDecision C A {n, c} compt t ∧
      (c ∈ OrderOfDecision C A {n, c} compt t ↔ FreedomTest C compt c ∧ (Floor C t n → Floor C t c)) := by
  have sn : SufferingTest C A {n, c} n := suff_pass h2
  have sc : SufferingTest C A {n, c} c := by rw [Set.pair_comm]; exact suff_pass h1
  have fn : FreedomTest C compt n := freedomTest_of_free C hfree
  rw [WithheldPower.mem_od_pair_four, WithheldPower.mem_od_pair_four']
  refine ⟨Or.inr ⟨fun _ => sn, fun _ => fn, hR.2, hf⟩, ?_, fun h => Or.inr ⟨fun _ => sc, fun _ => h.1, hR.1, h.2⟩⟩
  rintro ((h | h | h | h) | h)
  · exact absurd sn h.2
  · exact absurd fn h.2
  · exact absurd (hR.2 h.1) h.2
  · exact absurd (hf h.1) h.2
  · exact ⟨h.2.1 fn, h.2.2.2⟩

theorem neither_of_same (h : ∀ s x, C.suffering n s x = C.suffering c s x) :
    ¬ SuperiorP C (negS C n) (negS C c) ∧ ¬ SuperiorP C (negS C c) (negS C n) := by
  have e : negS C n = negS C c := funext fun s => funext fun x => congrArg Neg.neg (h s x)
  rw [e]
  exact ⟨OrdinalSuffering.not_superiorP_self _, OrdinalSuffering.not_superiorP_self _⟩

theorem floor_up {s0 : C.State} {x0 : W.Being} (above : ∀ s x, C.welfare n s x < C.welfare c s x → C.welfare c s0 x0 < C.welfare n s x)
    (hf : Floor C t c) : Floor C t n :=
  floor_of_low (fun s x h => ⟨s0, x0, (above s x h).le⟩) hf

theorem floor_with_outsider {s0 : C.State} {x0 : W.Being} (lowest : ∀ s x, C.welfare c s x < C.welfare n s x → C.welfare c s0 x0 ≤ C.welfare c s x)
    (outside : ∃ s x, C.welfare n s x ≤ C.welfare c s0 x0) (hf : Floor C t n) : Floor C t c := by
  obtain ⟨s1, x1, h1⟩ := outside
  exact floor_of_low (fun s x h => ⟨s1, x1, h1.trans (lowest s x h)⟩) hf

theorem floor_without_outsider {s0 : C.State} {x0 : W.Being} (h : ∀ s x, t ≤ C.welfare n s x) (h0 : C.welfare c s0 x0 < t) :
    Floor C t n ∧ ¬ Floor C t c :=
  ⟨h, fun hf => absurd (hf s0 x0) (not_le.2 h0)⟩

theorem fine_beside (hfree : ∀ b x, C.free n b x) (hF : FreedomTest C compt c)
    (same : ∀ s x, C.suffering n s x = C.suffering c s x) (hR : RightsTest C n ↔ RightsTest C c) {s0 : C.State} {x0 : W.Being}
    (lowest : ∀ s x, C.welfare c s x < C.welfare n s x → C.welfare c s0 x0 ≤ C.welfare c s x)
    (above : ∀ s x, C.welfare n s x < C.welfare c s x → C.welfare c s0 x0 < C.welfare n s x) :
    (∀ t, n ∈ OrderOfDecision C id {n, c} compt t) ∧
      ((∃ s x, C.welfare n s x ≤ C.welfare c s0 x0) → ∀ t, OrderOfDecision C id {n, c} compt t = {n, c}) ∧
      ∀ t, (∀ s x, t ≤ C.welfare n s x) → C.welfare c s0 x0 < t → OrderOfDecision C id {n, c} compt t = {n} := by
  obtain ⟨h1, h2⟩ := neither_of_same same
  have key : ∀ t, _ := fun t => beside (A := id) (compt := compt) (t := t) hfree h1 h2 hR (floor_up above)
  refine ⟨fun t => (key t).1, fun ho t => ?_, fun t hn h0 => ?_⟩
  · exact CrimPairs.od_eq_both (key t).1 ((key t).2.2 ⟨hF, floor_with_outsider lowest ho⟩)
  · obtain ⟨fn, fc⟩ := floor_without_outsider hn h0
    exact CrimPairs.od_eq_left (key t).1 fun h => fc (((key t).2.1 h).2 fn)

theorem harm_spared (hs : SuperiorP C (A (negS C c)) (A (negS C n))) (hw : ¬ PrefersP C (A (C.welfare n)) (A (C.welfare c)))
    (hF : FreedomTest C compt n ↔ FreedomTest C compt c)
    (hR : AlikeReading.RightsTestR C A n ↔ AlikeReading.RightsTestR C A c) :
    ((Floor C t n → Floor C t c) → OrderOfDecision C A {n, c} compt t = {c}) ∧
      (Floor C t n → ¬ Floor C t c → OrderOfDecision C A {n, c} compt t = {n, c}) := by
  have sn : ¬ SufferingTest C A {n, c} n := fun h => hw (h c (Or.inr rfl) hs)
  have sc : SufferingTest C A {n, c} c := by rw [Set.pair_comm]; exact suff_pass (CrossingLottery.superiorP_asymm hs)
  have mn := WithheldPower.mem_od_pair (t := t) (A := A) hF hR
  have mc := WithheldPower.mem_od_pair' (t := t) (A := A) hF hR
  constructor
  · intro hf
    refine CrimPairs.od_eq_right (fun h => ?_) (mc.2 (Or.inl ⟨sc, sn⟩))
    rcases mn.1 h with h | h | h
    · exact sn h.1
    · exact h.2 (hf h.1)
    · exact sn (h.1 sc)
  · intro h1 h2
    exact CrimPairs.od_eq_both (mn.2 (Or.inr (Or.inl ⟨h1, h2⟩))) (mc.2 (Or.inl ⟨sc, sn⟩))

theorem averaged_certain (cap : W.Being → Prop) (f : W.Being → ℝ) :
    C.apgProfile cap (fun _ b => f b) = fun _ b => f b := by
  funext s b
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, classSum_const (f := fun _ => f b) fun _ _ => rfl, mul_div_cancel_right₀ _ (classWeight_pos s).ne']
  · rfl

namespace Town

def lv (m : ℕ) (e a b o : ℝ) (l : Bool) : Fin (m + 2) → ℝ :=
  Fin.cons (if l then e - a else e) (Fin.cons o fun _ => if l then e else e - b)

noncomputable abbrev town (m : ℕ) (e a b o : ℝ) : Contract (Worlds.pers (m + 2) (fun _ => .human) fun _ => by decide) :=
  Worlds.mkPersOneBad (by omega) Bool Unit (fun l _ => lv m e a b o l) (fun _ _ _ => ()) fun l b => b = 0 → l = false

variable {m : ℕ} {e a b o : ℝ}

theorem valueP_town (T : ℕ) (φ : ℝ → ℝ) (x y z : ℝ) :
    valueP (town m e a b o) T φ (fun _ => (Fin.cons x (Fin.cons y fun _ => z) : Fin (m + 2) → ℝ)) =
      (m + 2) * (φ x + φ y + m * φ z) := by
  unfold Contract.valueP
  simp only [Worlds.upto_pers]
  have e1 : ∀ s : Fin (m + 2), ∑ i : Fin (m + 2), (town m e a b o).prob s * (town m e a b o).chance i *
      φ ((Fin.cons x (Fin.cons y fun _ => z) : Fin (m + 2) → ℝ) i) = φ x + φ y + m * φ z := fun s => by
    simp only [one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  refine (Finset.sum_congr rfl fun s _ => e1 s).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  change ((Finset.univ : Finset (Fin (m + 2))).card : ℝ) = _
  simp

theorem value_town (T : ℕ) (φ : ℝ → ℝ) (l : Bool) : (town m e a b o).value T φ l =
    (m + 2) * (φ (if l then e - a else e) + φ o + m * φ (if l then e else e - b)) := valueP_town T φ _ _ _

theorem negS_town (l : Bool) : negS (town m e a b o) l =
    fun _ => (Fin.cons (min (if l then e - a else e) 0) (Fin.cons (min o 0) fun _ => min (if l then e else e - b) 0) :
      Fin (m + 2) → ℝ) := by
  funext s x
  have h : ∀ y : ℝ, -max (-y) 0 = min y 0 := fun y => by rw [← min_neg_neg, neg_neg, neg_zero]
  change -max (-(lv m e a b o l x)) 0 = _
  rw [h]
  unfold lv
  refine Fin.cases rfl (fun x => ?_) x
  refine Fin.cases rfl (fun x => ?_) x
  rfl

theorem rights (A) (l : Bool) : AlikeReading.RightsTestR (town m e a b o) A l :=
  AlikeReading.rightsTestR_of_same_holds fun _ _ _ _ _ => Iff.rfl

theorem free_without (x : Fin (m + 2)) (y : Unit) : (town m e a b o).free false x y := fun _ => rfl

theorem takes_liberty : ¬ (town m e a b o).free true (0 : Fin (m + 2)) () := fun h => absurd (h rfl) (by simp)

theorem total_iff (T : ℕ) : (town m e a b o).value T id false < (town m e a b o).value T id true ↔ a < m * b := by
  rw [value_town, value_town]
  have : (0 : ℝ) < m + 2 := by positivity
  rw [mul_lt_mul_iff_right₀ this]
  simp only [id, ite_true, Bool.false_eq_true, ite_false]
  constructor <;> intro h <;> linarith

theorem conviction_passes_freedom (h : a < m * b) (ha : 0 ≤ a) (compt : (town m e a b o).State → Fin (m + 2) → Prop) :
    FreedomTest (town m e a b o) compt false ∧ FreedomTest (town m e a b o) compt true := by
  refine ⟨freedomTest_of_free _ free_without, fun x y hx l' _ hl => ?_⟩
  have hx0 : x = (0 : Fin (m + 2)) := by
    by_contra hc
    exact hx fun e => absurd e hc
  subst hx0
  cases l' with
  | true => exact absurd hl.frees hx
  | false =>
    refine Filter.Eventually.of_forall fun T => ?_
    have ej : judged (town m e a b o) compt true false (0 : Fin (m + 2)) = (town m e a b o).welfare false := by
      funext s c
      unfold judged
      split_ifs with hc
      · rw [hc.1]
        refine max_eq_left ?_
        change (if true = true then e - a else e) ≤ if false = true then e - a else e
        simp only [ite_true, Bool.false_eq_true, ite_false]; linarith
      · rfl
    rw [ej]
    exact (total_iff T).2 h

theorem raised (hb : 0 < b) (hab : b < a) : Raised ((town m e a b o).welfare false) ((town m e a b o).welfare true) := by
  refine ⟨(0 : Fin (m + 2)), (0 : Fin (m + 2)), ?_, fun s x => ?_⟩
  · change (if true = true then e - a else e) < if false = true then e - a else e
    simp only [ite_true, Bool.false_eq_true, ite_false]; linarith
  · change lv m e a b o false x < lv m e a b o true x → (if true = true then e - a else e) < lv m e a b o false x
    unfold lv
    refine Fin.cases ?_ (fun x => ?_) x
    · simp only [Fin.cons_zero, ite_true, Bool.false_eq_true, ite_false]; intro; linarith
    · refine Fin.cases ?_ (fun x => ?_) x
      · simp
      · simp only [Fin.cons_succ, ite_true, Bool.false_eq_true, ite_false]; intro; linarith

theorem both_unrejected (hb : 0 < b) (hab : b < a) (h : a < m * b) :
    ((town m e a b o).Justified true ∧ (town m e a b o).Justified false) ∧
      ∀ cap, (town m e a b o).JustifiedAPG cap true ∧ (town m e a b o).JustifiedAPG cap false := by
  have low := raised (m := m) (e := e) (o := o) hb hab
  have tot : ∃ᶠ T in Filter.atTop, (town m e a b o).value T id false < (town m e a b o).value T id true :=
    (Filter.Eventually.of_forall fun T => (total_iff T).2 h).frequently
  have id' : ∀ (cap : Fin (m + 2) → Prop) (l : Bool), (town m e a b o).apgProfile cap ((town m e a b o).welfare l) =
      (town m e a b o).welfare l := fun cap l => averaged_certain (C := town m e a b o) cap (lv m e a b o l)
  have irr : ∀ l : Bool, ¬ (town m e a b o).Superior l l := fun l => superior_irrefl _
  have n1 : ¬ (town m e a b o).Superior true false := not_rejected (A := id) low
  have n2 : ¬ (town m e a b o).Superior false true := (TotalAsChooser.not_prefers tot).2
  have sup : ∀ (cap : Fin (m + 2) → Prop) (l l' : Bool), (town m e a b o).SuperiorAPG cap l l' → (town m e a b o).Superior l l' := by
    intro cap l l' hs
    have hs' : SuperiorP (town m e a b o) ((town m e a b o).apgProfile cap ((town m e a b o).welfare l))
      ((town m e a b o).apgProfile cap ((town m e a b o).welfare l')) := hs
    rw [id', id'] at hs'
    exact hs'
  have j : ∀ l l' : Bool, ¬ (town m e a b o).Superior l' l := by
    intro l l'; cases l <;> cases l' <;> first | exact irr _ | assumption
  exact ⟨⟨⟨Set.mem_univ _, fun l' _ => j _ l'⟩, ⟨Set.mem_univ _, fun l' _ => j _ l'⟩⟩,
    fun cap => ⟨⟨Set.mem_univ _, fun l' _ hs => j _ l' (sup cap _ _ hs)⟩, ⟨Set.mem_univ _, fun l' _ hs => j _ l' (sup cap _ _ hs)⟩⟩⟩

theorem spread {φ : ℝ → ℝ} (hφ : Chooser φ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : m * p ≤ q) :
    φ (-q) + m * φ 0 ≤ φ 0 + m * φ (-p) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simpa using hφ.1 (by linarith : -q ≤ 0)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h0
  have hpq : p ≤ q := by nlinarith
  have hc := hφ.2.2 (Set.mem_univ (-q)) (Set.mem_univ 0) (div_nonneg hp hq.le) (sub_nonneg.2 ((div_le_one hq).2 hpq)) (by ring)
  have e1 : (p / q) • -q + (1 - p / q) • (0 : ℝ) = -p := by simp only [smul_eq_mul]; field_simp; ring
  rw [e1] at hc
  simp only [smul_eq_mul] at hc
  have hd : 0 ≤ φ 0 - φ (-q) := sub_nonneg.2 (hφ.1 (by linarith))
  have hr : m * (p / q) ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one hq).2 h
  have := mul_le_mul_of_nonneg_right hr hd
  have h2 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)
  nlinarith

theorem suffering_superior (he : 0 ≤ e) (hq : e < a) (h : m * max (b - e) 0 ≤ a - e) (hb : b < a) :
    SuperiorP (town m e a b o) (negS (town m e a b o) false) (negS (town m e a b o) true) := by
  have e1 : min (e - b) 0 = -max (b - e) 0 := by rw [← min_neg_neg, neg_sub, neg_zero]
  have hm : (0 : ℝ) < m + 2 := by positivity
  rw [negS_town, negS_town]
  simp only [ite_true, Bool.false_eq_true, ite_false, min_eq_right he, min_eq_left (sub_nonpos.2 hq.le), e1]
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, fun x => min x (-max (b - e) 0), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [valueP_town, valueP_town]
    refine mul_le_mul_of_nonneg_left ?_ hm.le
    have := spread (m := m) hφ (le_max_right (b - e) 0) (sub_pos.2 hq) h
    rw [neg_sub] at this
    linarith
  · rw [valueP_town, valueP_town]
    refine mul_lt_mul_of_pos_left ?_ hm
    have h0 : 0 ≤ max (b - e) 0 := le_max_right _ _
    have h1 : max (b - e) 0 < a - e := max_lt (by linarith) (by linarith)
    rw [min_eq_left (by linarith : e - a ≤ -max (b - e) 0), min_eq_right (by linarith : -max (b - e) 0 ≤ 0), min_self]
    linarith

theorem suffering_neither (he : 0 ≤ e) (hab : b < a) (h : a ≤ e ∨ a - e < m * max (b - e) 0) :
    ¬ SuperiorP (town m e a b o) (negS (town m e a b o) false) (negS (town m e a b o) true) ∧
      ¬ SuperiorP (town m e a b o) (negS (town m e a b o) true) (negS (town m e a b o) false) := by
  have hm : (0 : ℝ) < m + 2 := by positivity
  by_cases hq : a ≤ e
  · have : negS (town m e a b o) false = negS (town m e a b o) true := by
      rw [negS_town, negS_town]
      simp only [ite_true, Bool.false_eq_true, ite_false, min_eq_right he, min_eq_right (sub_nonneg.2 hq),
        min_eq_right (by linarith : 0 ≤ e - b)]
    rw [this]
    exact ⟨OrdinalSuffering.not_superiorP_self _, OrdinalSuffering.not_superiorP_self _⟩
  replace h := h.resolve_left hq
  push Not at hq
  have e1 : min (e - b) 0 = -max (b - e) 0 := by rw [← min_neg_neg, neg_sub, neg_zero]
  have h0 : 0 ≤ max (b - e) 0 := le_max_right _ _
  have h1 : max (b - e) 0 < a - e := max_lt (by linarith) (by linarith)
  constructor <;> rintro ⟨hp, -⟩
  · obtain ⟨T, hT⟩ := hp.exists
    have := hT id chooser_id
    rw [negS_town, negS_town] at this
    simp only [ite_true, Bool.false_eq_true, ite_false, min_eq_right he, min_eq_left (sub_nonpos.2 hq.le), e1] at this
    rw [valueP_town, valueP_town] at this
    have := le_of_mul_le_mul_left this hm
    simp only [id] at this
    linarith
  · obtain ⟨T, hT⟩ := hp.exists
    have := hT _ (chooser_min (-max (b - e) 0))
    rw [negS_town, negS_town] at this
    simp only [ite_true, Bool.false_eq_true, ite_false, min_eq_right he, min_eq_left (sub_nonpos.2 hq.le), e1] at this
    rw [valueP_town, valueP_town] at this
    have := le_of_mul_le_mul_left this hm
    rw [min_eq_left (by linarith : e - a ≤ -max (b - e) 0), min_eq_right (by linarith : -max (b - e) 0 ≤ 0), min_self] at this
    linarith

theorem floor_iff (l : Bool) (hm : 0 < m) : Floor (town m e a b o) t l ↔
    t ≤ (if l then e - a else e) ∧ t ≤ o ∧ t ≤ if l then e else e - b := by
  constructor
  · intro h
    exact ⟨h (0 : Fin (m + 2)) (0 : Fin (m + 2)), h (0 : Fin (m + 2)) (Fin.succ 0),
      h (0 : Fin (m + 2)) (Fin.succ (Fin.succ (⟨0, hm⟩ : Fin m)))⟩
  · rintro ⟨h1, h2, h3⟩ s x
    change t ≤ lv m e a b o l x
    unfold lv
    exact Fin.cases h1 (Fin.cases h2 fun _ => h3) x

theorem order_same (compt : (town m e a b o).State → Fin (m + 2) → Prop) (t : ℝ) (cap : Fin (m + 2) → Prop) :
    OrderOfDecision (town m e a b o) ((town m e a b o).apgProfile cap) {false, true} compt t =
      OrderOfDecision (town m e a b o) id {false, true} compt t := by
  have ew : ∀ l : Bool, (town m e a b o).apgProfile cap ((town m e a b o).welfare l) = (town m e a b o).welfare l :=
    fun l => averaged_certain (C := town m e a b o) cap (lv m e a b o l)
  have es : ∀ l : Bool, (town m e a b o).apgProfile cap (negS (town m e a b o) l) = negS (town m e a b o) l := fun l => by
    rw [negS_town]; exact averaged_certain (C := town m e a b o) cap _
  have hS : ∀ l : Bool, SufferingTest (town m e a b o) ((town m e a b o).apgProfile cap) {false, true} l ↔
      SufferingTest (town m e a b o) id {false, true} l := fun l => by
    unfold SufferingTest ExcusedV
    exact forall_congr' fun l' => by rw [es l, es l', ew l, ew l']; rfl
  have hR : ∀ l : Bool, AlikeReading.RightsTestR (town m e a b o) ((town m e a b o).apgProfile cap) l ↔
      AlikeReading.RightsTestR (town m e a b o) id l := fun l => iff_of_true (rights _ l) (rights _ l)
  ext l
  cases l
  · rw [WithheldPower.mem_od_pair_four, WithheldPower.mem_od_pair_four, hS, hS, hR, hR]
  · rw [WithheldPower.mem_od_pair_four', WithheldPower.mem_od_pair_four', hS, hS, hR, hR]

theorem alone (hb : 0 < b) (hab : b < a) (he : 0 ≤ e) (hq : e < a) (hs : m * max (b - e) 0 ≤ a - e)
    (compt : (town m e a b o).State → Fin (m + 2) → Prop) (t : ℝ) :
    OrderOfDecision (town m e a b o) id {false, true} compt t = {false} := by
  have low := raised (m := m) (e := e) (o := o) hb hab
  obtain ⟨s0, x0, -, k⟩ := id low
  exact (graver_falls_avg (C := town m e a b o) (A := id) (n := false) (c := true) (compt := compt) low
    (suffering_superior (m := m) (o := o) he hq hs hab) (fun _ => freedomTest_of_free _ free_without)
    (fun _ => rights _ _) fun s x h => ⟨s0, x0, (k s x h).le⟩).2 t

section Verdicts

variable (hb : 0 < b) (hab : b < a) (h : a < m * b)
include hb hab h

theorem m_pos : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; norm_num at h; linarith
  · exact h0

theorem beside_iff (he : 0 ≤ e) (hs : a ≤ e ∨ a - e < m * max (b - e) 0) (compt : (town m e a b o).State → Fin (m + 2) → Prop)
    (t : ℝ) : false ∈ OrderOfDecision (town m e a b o) id {false, true} compt t ∧
      (true ∈ OrderOfDecision (town m e a b o) id {false, true} compt t ↔ (t ≤ e - b → t ≤ o → t ≤ e - a)) := by
  have hm := m_pos hb hab h
  obtain ⟨h1, h2⟩ := suffering_neither (o := o) he hab hs
  have fr := conviction_passes_freedom (e := e) (o := o) h (by linarith) compt
  have key := beside (C := town m e a b o) (A := id) (n := false) (c := true) (compt := compt) (t := t) free_without h1 h2
    (iff_of_true (rights _ _) (rights _ _)) (by
      rw [floor_iff _ hm, floor_iff _ hm]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2, by linarith⟩)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [floor_iff _ hm, floor_iff _ hm]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨-, k⟩ k1 k2; exact (k ⟨by linarith, k2, k1⟩).1
  · intro k; exact ⟨fr.2, fun ⟨k1, k2, k3⟩ => ⟨k k3 k2, k2, k1⟩⟩

theorem both (he : 0 ≤ e) (hs : a ≤ e ∨ a - e < m * max (b - e) 0) (ho : o ≤ e - a)
    (compt : (town m e a b o).State → Fin (m + 2) → Prop) (t : ℝ) :
    OrderOfDecision (town m e a b o) id {false, true} compt t = {false, true} := by
  obtain ⟨h1, h2⟩ := beside_iff hb hab h (o := o) he hs compt t
  exact CrimPairs.od_eq_both h1 (h2.2 fun _ k => k.trans ho)

theorem not_beside (he : 0 ≤ e) (hs : a ≤ e ∨ a - e < m * max (b - e) 0) (h1 : e - a < t) (h2 : t ≤ e - b) (h3 : t ≤ o)
    (compt : (town m e a b o).State → Fin (m + 2) → Prop) :
    OrderOfDecision (town m e a b o) id {false, true} compt t = {false} := by
  obtain ⟨k1, k2⟩ := beside_iff hb hab h (o := o) he hs compt t
  exact CrimPairs.od_eq_left k1 fun k => absurd (k2.1 k h2 h3) (not_le.2 h1)

end Verdicts

theorem sixty_thefts (o : ℝ) (compt : (town 60 1 49 1 o).State → Fin 62 → Prop) :
    ((town 60 1 49 1 o).Justified true ∧ (town 60 1 49 1 o).Justified false) ∧
      (FreedomTest (town 60 1 49 1 o) compt false ∧ FreedomTest (town 60 1 49 1 o) compt true) ∧
      (∀ t, OrderOfDecision (town 60 1 49 1 o) id {false, true} compt t = {false}) ∧
      ∀ cap t, OrderOfDecision (town 60 1 49 1 o) ((town 60 1 49 1 o).apgProfile cap) {false, true} compt t = {false} := by
  have key := alone (m := 60) (e := 1) (a := 49) (b := 1) (o := o) one_pos (by norm_num) zero_le_one (by norm_num)
    (by norm_num) compt
  exact ⟨(both_unrejected (m := 60) one_pos (by norm_num) (by norm_num)).1,
    conviction_passes_freedom (m := 60) (by norm_num) (by norm_num) compt, key,
    fun cap t => (order_same (m := 60) compt t cap).trans (key t)⟩

theorem sixty_thefts_fine :
    (∀ o ≤ 51, ∀ compt t, OrderOfDecision (town 60 100 49 1 o) id {false, true} compt t = {false, true}) ∧
      ∀ o ≥ 99, ∀ compt, OrderOfDecision (town 60 100 49 1 o) id {false, true} compt 99 = {false} :=
  ⟨fun o ho compt t => both (m := 60) one_pos (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by linarith) compt t,
    fun o ho compt => not_beside (m := 60) one_pos (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)
      (by norm_num) (by linarith) compt⟩

theorem sixty_harms :
    (∀ o ≤ -49, ∀ compt t, OrderOfDecision (town 60 0 49 1 o) id {false, true} compt t = {false, true}) ∧
      ∀ o ≥ -1, ∀ compt, OrderOfDecision (town 60 0 49 1 o) id {false, true} compt (-1) = {false} :=
  ⟨fun o ho compt t => both (m := 60) one_pos (by norm_num) (by norm_num) le_rfl (Or.inr (by norm_num)) (by linarith) compt t,
    fun o ho compt => not_beside (m := 60) one_pos (by norm_num) (by norm_num) le_rfl (Or.inr (by norm_num)) (by norm_num)
      (by norm_num) (by linarith) compt⟩

theorem graver_example (o : ℝ) (compt : (town 60 1 71 2 o).State → Fin 62 → Prop) :
    ((town 60 1 71 2 o).Justified true ∧ (town 60 1 71 2 o).Justified false) ∧
      SuperiorP (town 60 1 71 2 o) (negS (town 60 1 71 2 o) false) (negS (town 60 1 71 2 o) true) ∧
      ∀ t, OrderOfDecision (town 60 1 71 2 o) id {false, true} compt t = {false} :=
  ⟨(both_unrejected (m := 60) two_pos (by norm_num) (by norm_num)).1,
    suffering_superior (m := 60) zero_le_one (by norm_num) (by norm_num) (by norm_num),
    alone (m := 60) two_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) compt⟩

end Town

namespace Accomplices

def lv (l : Bool) (s b : Fin 4) : ℝ :=
  if b = 0 then (if s = 0 ∨ s = 1 ∨ (s = 2 ∧ l = false) then -100 else 0)
  else if b = 1 then (if s = 3 then 0 else -100)
  else if b = 3 then (if l = true ∧ (s = 0 ∨ s = 1) then -40 else 0) else 0

noncomputable abbrev killings : Contract (Worlds.pers 4 (fun _ => .human) fun _ => by decide) :=
  Worlds.mkPersOneBad (by norm_num) Bool Unit lv (fun _ _ _ => ()) fun l b => b = 2 ∨ b = 3 → l = false

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) : killings.value T φ false = 6 * φ (-100) + 10 * φ 0 ∧
    killings.value T φ true = 5 * φ (-100) + 2 * φ (-40) + 9 * φ 0 := by
  constructor <;> rw [Worlds.mkPersOneBad_value] <;> simp [lv, Fin.sum_univ_four] <;> ring

theorem above_own_part : ((3 : ℝ) / 4 - 2 / 4) * 100 < 40 ∧ killings.Superior true false ∧ killings.Justified true ∧
    ¬ killings.Justified false := by
  have hs : killings.Superior true false := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · rw [(value_eq T φ).1, (value_eq T φ).2]
      have hc := hφ.2.2 (Set.mem_univ (-100)) (Set.mem_univ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      have hm := hφ.1 (by norm_num : (1 / 2 : ℝ) • (-100 : ℝ) + (1 / 2 : ℝ) • (0 : ℝ) ≤ -40)
      simp only [smul_eq_mul] at hc hm
      linarith
    · rw [(value_eq T id).1, (value_eq T id).2]; norm_num
  refine ⟨by norm_num, hs, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h.2 true (Set.mem_univ _) hs⟩
  cases l'
  · exact CrossingLottery.superiorP_asymm hs
  · exact superior_irrefl _

end Accomplices

end Lex.ConvictionsAndAccomplices
