import Lex.PairModels
import Lex.OrdinalSuffering
import Lex.Sustainable

namespace Lex.CrimPairs

open Finset Contract MinCascade

section Pair

variable {W : World} {C : Contract W}
variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem dom_iff {x y : C.Law} :
    Dom (odTests C A {a, b} compt lift t) x y ↔
      ((SufferingTest C A {a, b} x → SufferingTest C A {a, b} y) ∧
        (WeighedFreedomStrict C compt lift x → WeighedFreedomStrict C compt lift y) ∧
        (RightsTest C x → RightsTest C y) ∧ (Floor C t x → Floor C t y)) ∧
      ((SufferingTest C A {a, b} y ∧ ¬ SufferingTest C A {a, b} x) ∨
        (WeighedFreedomStrict C compt lift y ∧ ¬ WeighedFreedomStrict C compt lift x) ∨
        (RightsTest C y ∧ ¬ RightsTest C x) ∨ (Floor C t y ∧ ¬ Floor C t x)) := by
  simp only [Dom, odTests, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left]

theorem mem_left_iff :
    a ∈ OrderOfDecision C A {a, b} compt lift t ↔ ¬ Dom (odTests C A {a, b} compt lift t) a b := by
  unfold OrderOfDecision undom
  constructor
  · rintro ⟨-, h⟩; exact h b (Or.inr rfl)
  · intro h
    refine ⟨Or.inl rfl, ?_⟩
    rintro c (rfl | rfl)
    · exact Sustainable.dom_irrefl _ _
    · exact h

theorem mem_right_iff :
    b ∈ OrderOfDecision C A {a, b} compt lift t ↔ ¬ Dom (odTests C A {a, b} compt lift t) b a := by
  unfold OrderOfDecision undom
  constructor
  · rintro ⟨-, h⟩; exact h a (Or.inl rfl)
  · intro h
    refine ⟨Or.inr rfl, ?_⟩
    rintro c (rfl | rfl)
    · exact h
    · exact Sustainable.dom_irrefl _ _

theorem od_subset : OrderOfDecision C A {a, b} compt lift t ⊆ {a, b} := fun _ h => h.1

theorem od_eq_left (ha : a ∈ OrderOfDecision C A {a, b} compt lift t)
    (hb : b ∉ OrderOfDecision C A {a, b} compt lift t) : OrderOfDecision C A {a, b} compt lift t = {a} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact ha⟩
  rcases od_subset hx with rfl | hx'
  · rfl
  · rw [Set.mem_singleton_iff.1 hx'] at hx; exact absurd hx hb

theorem od_eq_right (ha : a ∉ OrderOfDecision C A {a, b} compt lift t)
    (hb : b ∈ OrderOfDecision C A {a, b} compt lift t) : OrderOfDecision C A {a, b} compt lift t = {b} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact hb⟩
  rcases od_subset hx with rfl | hx'
  · exact absurd hx ha
  · exact hx'

theorem od_eq_both (ha : a ∈ OrderOfDecision C A {a, b} compt lift t)
    (hb : b ∈ OrderOfDecision C A {a, b} compt lift t) : OrderOfDecision C A {a, b} compt lift t = {a, b} := by
  refine Set.Subset.antisymm od_subset ?_
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

theorem two_bits (sa : SufferingTest C A {a, b} a) (sb : SufferingTest C A {a, b} b)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (a ∈ OrderOfDecision C A {a, b} compt lift t ↔
      ¬ ((WeighedFreedomStrict C compt lift a → WeighedFreedomStrict C compt lift b) ∧ (Floor C t a → Floor C t b) ∧
        ((WeighedFreedomStrict C compt lift b ∧ ¬ WeighedFreedomStrict C compt lift a) ∨
          (Floor C t b ∧ ¬ Floor C t a)))) ∧
    (b ∈ OrderOfDecision C A {a, b} compt lift t ↔
      ¬ ((WeighedFreedomStrict C compt lift b → WeighedFreedomStrict C compt lift a) ∧ (Floor C t b → Floor C t a) ∧
        ((WeighedFreedomStrict C compt lift a ∧ ¬ WeighedFreedomStrict C compt lift b) ∨
          (Floor C t a ∧ ¬ Floor C t b)))) := by
  rw [mem_left_iff, mem_right_iff, dom_iff, dom_iff, iff_true_intro sa, iff_true_intro sb, hR]
  generalize WeighedFreedomStrict C compt lift a = fa
  generalize WeighedFreedomStrict C compt lift b = fb
  generalize Floor C t a = la
  generalize Floor C t b = lb
  generalize RightsTest C b = rb
  constructor <;> constructor <;> intro h hh <;> apply h <;> tauto

def domB (sx fx lx sy fy ly : Bool) : Bool :=
  (!sx || sy) && (!fx || fy) && (!lx || ly) && ((sy && !sx) || (fy && !fx) || (ly && !lx))

theorem od_bool {sa sb fa fb la lb : Bool} (hsa : SufferingTest C A {a, b} a ↔ sa = true)
    (hsb : SufferingTest C A {a, b} b ↔ sb = true) (hfa : WeighedFreedomStrict C compt lift a ↔ fa = true)
    (hfb : WeighedFreedomStrict C compt lift b ↔ fb = true) (hla : Floor C t a ↔ la = true)
    (hlb : Floor C t b ↔ lb = true) (hR : RightsTest C a ↔ RightsTest C b) :
    (a ∈ OrderOfDecision C A {a, b} compt lift t ↔ domB sa fa la sb fb lb = false) ∧
    (b ∈ OrderOfDecision C A {a, b} compt lift t ↔ domB sb fb lb sa fa la = false) := by
  rw [mem_left_iff, mem_right_iff, dom_iff, dom_iff, hsa, hsb, hfa, hfb, hla, hlb, hR]
  generalize RightsTest C b = r
  cases sa <;> cases sb <;> cases fa <;> cases fb <;> cases la <;> cases lb <;> simp [domB]

theorem bitT {P : Prop} (h : P) : P ↔ true = true := iff_of_true h rfl

theorem bitF {P : Prop} (h : ¬ P) : P ↔ false = true := iff_of_false h (by decide)

end Pair

section Floor

theorem crossing_floor {g o x y : ℝ} (hxy : y < x) :
    min (g - x) o ≤ min (g - y) o ∧ (min (g - y) o ≤ min (g - x) o ↔ o ≤ g - x) := by
  refine ⟨min_le_min_right o (by linarith), ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    push Not at hc
    rw [min_eq_left hc.le] at h
    have : g - x < min (g - y) o := lt_min (by linarith) hc
    linarith
  · rw [min_eq_right h, min_eq_right (by linarith)]

theorem oneLevel_floor_graver {u x y o : ℝ} (hxy : y < x) :
    min (u - x) o ≤ min (u - y) o ∧ (min (u - x) o = min (u - y) o ↔ o ≤ u - x) := by
  obtain ⟨h1, h2⟩ := crossing_floor (g := u) (o := o) hxy
  exact ⟨h1, ⟨fun h => h2.1 h.ge, fun h => le_antisymm h1 (h2.2 h)⟩⟩

theorem oneLevel_floor_lesser {u x y o : ℝ} (hxy : x < y) :
    min (u - y) o ≤ min (u - x) o ∧ (min (u - y) o < min (u - x) o ↔ u - y < o) := by
  obtain ⟨h1, h2⟩ := crossing_floor (g := u) (o := o) hxy
  refine ⟨h1, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc; push Not at hc; exact absurd (h2.2 hc) (not_le.2 h)
  · exact lt_of_le_of_ne h1 fun he => absurd (h2.1 he.ge) (not_le.2 h)

theorem split_floor_lesser {u x y o : ℝ} (hxy : x < y) :
    min (u - y) o ≤ min (u - x) o ∧ (min (u - x) o ≤ min (u - y) o ↔ o ≤ u - y) :=
  crossing_floor hxy

theorem raise_guarantee_ge {ι : Type*} [Fintype ι] [Nonempty ι] (wR wF : ι → ℝ) (θ o : ℝ)
    (h : ∀ i, wF i ≤ wR i ∨ θ ≤ wR i) (hj : ∃ j, wF j < θ) :
    min (Finset.univ.inf' Finset.univ_nonempty wF) o ≤ min (Finset.univ.inf' Finset.univ_nonempty wR) o := by
  refine min_le_min_right o ?_
  obtain ⟨j, hjθ⟩ := hj
  have hm : Finset.univ.inf' Finset.univ_nonempty wF ≤ wF j := Finset.inf'_le _ (Finset.mem_univ j)
  refine Finset.le_inf' _ _ fun i _ => ?_
  rcases h i with hi | hi
  · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans hi
  · linarith

end Floor

section Profiles

variable {W : World} {C : Contract W}
variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

open OrdinalSuffering

theorem crossing_kept_curb_conc {g o x : ℝ} (sa : SufferingTest C A {a, b} a) (sb : SufferingTest C A {a, b} b)
    (fa : WeighedFreedomStrict C compt lift a) (fb : WeighedFreedomStrict C compt lift b)
    (hR : RightsTest C a ↔ RightsTest C b) (lb : Floor C t b) (la : Floor C t a ↔ o ≤ g - x) :
    (g - x < o → OrderOfDecision C A {a, b} compt lift t = {b}) ∧
      (o ≤ g - x → OrderOfDecision C A {a, b} compt lift t = {a, b}) := by
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have k := od_bool (bitT sa) (bitT sb) (bitT fa) (bitT fb) (bitF fun h => (not_le.2 ho) (la.1 h)) (bitT lb) hR
    exact od_eq_right (fun h => absurd (k.1.1 h) (by decide)) (k.2.2 (by decide))
  · have k := od_bool (bitT sa) (bitT sb) (bitT fa) (bitT fb) (bitT (la.2 ho)) (bitT lb) hR
    exact od_eq_both (k.1.2 (by decide)) (k.2.2 (by decide))

theorem crossing_kept_curb_spread {g o x : ℝ} (sa : SufferingTest C A {a, b} a) (sb : SufferingTest C A {a, b} b)
    (fa : ¬ WeighedFreedomStrict C compt lift a) (fb : WeighedFreedomStrict C compt lift b)
    (hR : RightsTest C a ↔ RightsTest C b) (la : Floor C t a) (lb : Floor C t b ↔ o ≤ g - x) :
    (g - x < o → OrderOfDecision C A {a, b} compt lift t = {a, b}) ∧
      (o ≤ g - x → OrderOfDecision C A {a, b} compt lift t = {b}) := by
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have k := od_bool (bitT sa) (bitT sb) (bitF fa) (bitT fb) (bitT la) (bitF fun h => (not_le.2 ho) (lb.1 h)) hR
    exact od_eq_both (k.1.2 (by decide)) (k.2.2 (by decide))
  · have k := od_bool (bitT sa) (bitT sb) (bitF fa) (bitT fb) (bitT la) (bitT (lb.2 ho)) hR
    exact od_eq_right (fun h => absurd (k.1.1 h) (by decide)) (k.2.2 (by decide))

theorem rescue_kept {r c o : ℝ} (sa : SufferingTest C A {a, b} a) (sb : ¬ SufferingTest C A {a, b} b)
    (fa : WeighedFreedomStrict C compt lift a) (fb : WeighedFreedomStrict C compt lift b)
    (ra : RightsTest C a) (rb : RightsTest C b) (la : Floor C t a ↔ o ≤ r - c) (lb : Floor C t b) :
    (r - c < o → OrderOfDecision C A {a, b} compt lift t = {a, b}) ∧
      (o ≤ r - c → OrderOfDecision C A {a, b} compt lift t = {a}) := by
  have hR : RightsTest C a ↔ RightsTest C b := iff_of_true ra rb
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have k := od_bool (bitT sa) (bitF sb) (bitT fa) (bitT fb) (bitF fun h => (not_le.2 ho) (la.1 h)) (bitT lb) hR
    exact od_eq_both (k.1.2 (by decide)) (k.2.2 (by decide))
  · have k := od_bool (bitT sa) (bitF sb) (bitT fa) (bitT fb) (bitT (la.2 ho)) (bitT lb) hR
    exact od_eq_left (k.1.2 (by decide)) (fun h => absurd (k.2.1 h) (by decide))

theorem raise_kept_alone (sa : SufferingTest C A {a, b} a) (sb : ¬ SufferingTest C A {a, b} b)
    (hF : WeighedFreedomStrict C compt lift b → WeighedFreedomStrict C compt lift a)
    (hR : RightsTest C a ↔ RightsTest C b) (hL : Floor C t b → Floor C t a) :
    OrderOfDecision C A {a, b} compt lift t = {a} := by
  refine od_eq_left (mem_left_iff.2 fun h => sb ((dom_iff.1 h).1.1 sa)) fun h => mem_right_iff.1 h ?_
  exact dom_iff.2 ⟨⟨fun _ => sa, hF, hR.2, hL⟩, Or.inl ⟨sa, sb⟩⟩

theorem entity_kept {e p : C.Law} (se : SufferingTest C A {e, p} e) (hle : Floor C t e)
    (hF : WeighedFreedomStrict C compt lift p → WeighedFreedomStrict C compt lift e)
    (hR : RightsTest C e ↔ RightsTest C p) :
    ((¬ SufferingTest C A {e, p} p ∨ (WeighedFreedomStrict C compt lift e ∧ ¬ WeighedFreedomStrict C compt lift p) ∨
        ¬ Floor C t p) → OrderOfDecision C A {e, p} compt lift t = {e}) ∧
      ((SufferingTest C A {e, p} p ∧ (WeighedFreedomStrict C compt lift e ↔ WeighedFreedomStrict C compt lift p) ∧
        Floor C t p) → OrderOfDecision C A {e, p} compt lift t = {e, p}) := by
  have he : e ∈ OrderOfDecision C A {e, p} compt lift t := by
    rw [mem_left_iff, dom_iff]
    rintro ⟨-, h | h | h | h⟩
    · exact h.2 se
    · exact h.2 (hF h.1)
    · exact h.2 (hR.2 h.1)
    · exact h.2 hle
  refine ⟨fun hx => od_eq_left he fun hp => ?_, fun ⟨sp, hFF, lp⟩ => od_eq_both he ?_⟩
  · rw [mem_right_iff, dom_iff] at hp
    apply hp
    refine ⟨⟨fun _ => se, hF, hR.2, fun _ => hle⟩, ?_⟩
    rcases hx with h | h | h
    · exact Or.inl ⟨se, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨hle, h⟩))
  · rw [mem_right_iff, dom_iff]
    rintro ⟨-, h | h | h | h⟩
    · exact h.2 sp
    · exact h.2 (hFF.1 h.1)
    · exact h.2 (hR.1 h.1)
    · exact h.2 lp

theorem tie_curb_free_alone (hab : PrefersP C (C.welfare a) (C.welfare b))
    (hba : PrefersP C (C.welfare b) (C.welfare a)) (hfb : ∀ x y, C.free b x y)
    (hF : ¬ WeighedFreedomStrict C compt lift a) (hR : RightsTest C a ↔ RightsTest C b)
    (hL : Floor C t a ↔ Floor C t b) : OrderOfDecision C id {a, b} compt lift t = {b} := by
  have refl : ∀ w : C.State → W.Being → ℝ, PrefersP C w w :=
    fun w => Filter.Eventually.of_forall fun _ _ _ => le_rfl
  have sa : SufferingTest C id {a, b} a := by
    rintro l' (rfl | hl') -
    · exact refl _
    · rw [Set.mem_singleton_iff.1 hl']; exact hab
  have sb : SufferingTest C id {a, b} b := by
    rintro l' (rfl | hl') -
    · exact hba
    · rw [Set.mem_singleton_iff.1 hl']; exact refl _
  have fb := PairModels.freedom_free compt lift hfb
  refine od_eq_right (fun h => mem_left_iff.1 h ?_) (mem_right_iff.2 fun h => hF ((dom_iff.1 h).1.2.1 fb))
  exact dom_iff.2 ⟨⟨fun _ => sb, fun _ => fb, hR.1, hL.1⟩, Or.inr (Or.inl ⟨fb, hF⟩)⟩

theorem curb_freedom_fails_cases (hF : ¬ WeighedFreedomStrict C compt lift a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
      OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
    (¬ SuperiorP C (negS C a) (negS C b) →
      (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b)) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) := by
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hs hnx => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
    ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) (suff_pass_pref hs.1) (suff_fail_sup hs hnx) fb hF,
    fun hna hsplit => ?_⟩
  by_cases hba : SuperiorP C (negS C b) (negS C a)
  · exact curb_harm_sup hfb hR hba (hsplit hba)
  obtain ⟨sa, sb⟩ := suff_both_of_neither hna hba
  refine ⟨fun hfl => ?_, fun h1 h2 => PairModels.od_conflict
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb hF⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
    intro P hP hPa
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact absurd hPa hF
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  rw [hS] at key ⊢
  exact PairModels.od_left ⟨key, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, hF⟩

theorem curb_freedom_passes_cases (hF : WeighedFreedomStrict C compt lift a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) :
    (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b})) := by
  have fb := PairModels.freedom_free compt lift hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hs hnx => ?_, fun hs hnx => curb_harm_sup hfb hR hs hnx, fun hab hba => ?_⟩
  · have sa : SufferingTest C id {a, b} a := suff_pass_pref hs.1
    have sb : ¬ SufferingTest C id {a, b} b := suff_fail_sup hs hnx
    refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
      fun h1 h2 => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl))
        ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) sa sb h1 h2⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact absurd hPb sb
    · exact hF
    · exact hR.2 hPb
    · rcases hfl with h | h
      · exact h
      · exact absurd hPb h
  · obtain ⟨sa, sb⟩ := suff_both_of_neither hab hba
    refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
      Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun h1 h2 => ?_⟩
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact iff_of_true sa sb
      · exact iff_of_true hF fb
      · exact hR
      · exact hfl
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sa
      · exact hF
      · exact hR.2 hPb
      · exact h1
    · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt lift t, P a → P b := by
        intro P hP hPa
        rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        · exact sb
        · exact fb
        · exact hR.1 hPa
        · exact absurd hPa h2
      rw [hS] at key ⊢
      exact PairModels.od_left ⟨key, Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

theorem curb_freedom_cases (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    (¬ WeighedFreedomStrict C compt lift a →
      (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
        OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      (¬ SuperiorP C (negS C a) (negS C b) →
        (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b)) →
        ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
          (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}))) ∧
    (WeighedFreedomStrict C compt lift a →
      (SuperiorP C (negS C a) (negS C b) → ¬ PrefersP C (C.welfare b) (C.welfare a) →
        ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
          (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
      (SuperiorP C (negS C b) (negS C a) → ¬ PrefersP C (C.welfare a) (C.welfare b) →
        ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
          (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
      (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) →
        ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
          (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
          (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {b}))) :=
  ⟨fun hF => curb_freedom_fails_cases hF hfb hR, fun hF => curb_freedom_passes_cases hF hfb hR⟩

end Profiles

section Content

variable {W : World} {C : Contract W}

theorem rights_of_uniform {l : C.Law} (h : ∀ x y r, C.holds l x r ↔ C.holds l y r) : RightsTest C l :=
  fun r x y _ _ _ => h x y r

theorem suff_both_of_justified_neg (hneg : ∀ l s x, C.welfare l s x = - C.suffering l s x) {a b : C.Law}
    (ja : C.Justified a) (jb : C.Justified b) :
    SufferingTest C id {a, b} a ∧ SufferingTest C id {a, b} b := by
  have key : ∀ {x y : C.Law}, C.Justified x → C.Justified y → SuperiorP C (id (negS C y)) (id (negS C x)) → False := by
    intro x y jx jy hs
    have hs' : VSuperior C y x := hs
    exact jx.2 y jy.1 ((vSuperior_iff_superior_of_neg hneg).1 hs')
  refine ⟨fun l' hl' hs => ?_, fun l' hl' hs => ?_⟩
  · rcases hl' with rfl | hl'
    · exact (key ja ja hs).elim
    · rw [Set.mem_singleton_iff.1 hl'] at hs; exact (key ja jb hs).elim
  · rcases hl' with rfl | hl'
    · exact (key jb ja hs).elim
    · rw [Set.mem_singleton_iff.1 hl'] at hs; exact (key jb jb hs).elim

end Content

section Arith

theorem two_mass_superior_iff {n A c L T : ℝ} (hn : 0 < n) (hA : 0 < A) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    (∀ k, A * min (-L) k + (T - A) * min 0 k ≤ n * min (-c) k + (T - n) * min 0 k) ↔ (c ≤ L ∧ n * c ≤ A * L) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (-L)
    rw [min_eq_left (by linarith : -L ≤ 0), min_self, min_eq_left (by linarith : -c ≤ 0)] at h0
    rw [min_self, min_eq_right (by linarith : -L ≤ 0)] at h1
    refine ⟨?_, by linarith⟩
    by_contra hcl
    push Not at hcl
    rw [min_eq_left (by linarith : -c ≤ -L)] at h1
    nlinarith
  · rintro ⟨hcl, hnc⟩ k
    rcases le_total 0 k with hk | hk
    · rw [min_eq_left (by linarith : -L ≤ k), min_eq_left hk, min_eq_left (by linarith : -c ≤ k)]
      linarith
    rw [min_eq_right hk]
    rcases le_total (-c) k with hck | hck
    · rw [min_eq_left hck, min_eq_left (by linarith : -L ≤ k)]
      rcases le_total n A with hnA | hnA
      · nlinarith [mul_nonneg (sub_nonneg.2 hnA) (by linarith : (0 : ℝ) ≤ k + c)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hnA) (by linarith : (0 : ℝ) ≤ -k)]
    · rw [min_eq_right hck]
      rcases le_total (-L) k with hlk | hlk
      · rw [min_eq_left hlk]
        nlinarith [mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ k + L)]
      · rw [min_eq_right hlk]
        linarith

theorem dominates_two_point_iff {ι : Type*} (P : Finset ι) (w x : ι → ℝ) {m c : ℝ} (hc : 0 < c)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hsum : ∑ i ∈ P, w i = 2 * m) (hx : ∀ i ∈ P, x i ≤ 0) :
    (∀ k, ∑ i ∈ P, w i * max (k - x i) 0 ≤ m * max (k + c) 0 + m * max k 0) ↔
      ((∀ i ∈ P, 0 < w i → -c ≤ x i) ∧ -c * m ≤ ∑ i ∈ P, w i * x i) := by
  have hm : 0 ≤ m := by
    have : 0 ≤ ∑ i ∈ P, w i := Finset.sum_nonneg hw
    linarith
  constructor
  · intro h
    refine ⟨fun i hi hwi => ?_, ?_⟩
    · have h1 := h (-c)
      rw [show -c + c = 0 by ring, max_self, max_eq_right (by linarith : -c ≤ 0)] at h1
      simp only [mul_zero, add_zero] at h1
      by_contra hlt
      push Not at hlt
      have hpos : 0 < w i * max (-c - x i) 0 :=
        mul_pos hwi (lt_max_of_lt_left (by linarith))
      have hle : w i * max (-c - x i) 0 ≤ ∑ j ∈ P, w j * max (-c - x j) 0 :=
        Finset.single_le_sum (f := fun j => w j * max (-c - x j) 0)
          (fun j hj => mul_nonneg (hw j hj) (le_max_right _ _)) hi
      linarith
    · have h0 := h 0
      rw [zero_add, max_eq_left hc.le, max_self] at h0
      have e : ∑ i ∈ P, w i * max (0 - x i) 0 = - ∑ i ∈ P, w i * x i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [max_eq_left (by linarith [hx i hi])]; ring
      rw [e] at h0
      linarith
  · rintro ⟨hlo, htot⟩ k
    set Ak := max (k + c) 0 with hAk
    set Bk := max k 0 with hBk

    have term : ∀ i ∈ P, w i * (c * max (k - x i) 0) ≤ w i * (Ak * -x i + Bk * (c + x i)) := by
      intro i hi
      rcases (hw i hi).lt_or_eq with hwi | hwi
      · refine mul_le_mul_of_nonneg_left ?_ hwi.le
        have hxi := hlo i hi hwi
        have hx0 := hx i hi
        rcases le_total 0 k with hk | hk
        · rw [hAk, hBk, max_eq_left (by linarith : 0 ≤ k + c), max_eq_left hk,
            max_eq_left (by linarith : 0 ≤ k - x i)]
          nlinarith
        · rw [hBk, max_eq_right hk]
          rcases le_total 0 (k + c) with hkc | hkc
          · rw [hAk, max_eq_left hkc]
            rcases le_total 0 (k - x i) with hkx | hkx
            · rw [max_eq_left hkx]
              nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -k) (by linarith : (0 : ℝ) ≤ c + x i)]
            · rw [max_eq_right hkx]
              nlinarith [mul_nonneg hkc (by linarith : (0 : ℝ) ≤ -x i)]
          · rw [hAk, max_eq_right hkc, max_eq_right (by linarith : k - x i ≤ 0)]
            simp
      · rw [← hwi]; simp
    have hsumeq : ∑ i ∈ P, w i * (Ak * -x i + Bk * (c + x i)) =
        Ak * -(∑ i ∈ P, w i * x i) + Bk * (c * ∑ i ∈ P, w i + ∑ i ∈ P, w i * x i) := by
      have e1 : ∀ i ∈ P, w i * (Ak * -x i + Bk * (c + x i)) = Ak * -(w i * x i) + Bk * (c * w i + w i * x i) :=
        fun i _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hle := Finset.sum_le_sum term
    rw [hsumeq, hsum] at hle
    have hlhs : ∑ i ∈ P, w i * (c * max (k - x i) 0) = c * ∑ i ∈ P, w i * max (k - x i) 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hlhs] at hle
    have hAB : Bk ≤ Ak := max_le_max (by linarith) le_rfl
    have hB0 : 0 ≤ Bk := le_max_right _ _
    have hfin : c * ∑ i ∈ P, w i * max (k - x i) 0 ≤ c * (m * Ak + m * Bk) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hAB) (by linarith : (0 : ℝ) ≤ (∑ i ∈ P, w i * x i) + c * m)]
    exact le_of_mul_le_mul_left hfin hc

theorem lot_beaten_by_mean {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (w s l t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * φ (w - s) + t * φ (w - l) ≤ φ (w - ((1 - t) * s + t * l)) := by
  have := hφ.2 (Set.mem_univ (w - s)) (Set.mem_univ (w - l)) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 - t) * (w - s) + t * (w - l) = w - ((1 - t) * s + t * l) := by ring
  rw [e] at this
  exact this

theorem lot_beaten_by_mean_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) (w s l t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1) (hsl : s ≠ l) :
    (1 - t) * φ (w - s) + t * φ (w - l) < φ (w - ((1 - t) * s + t * l)) := by
  have := hφ.2 (Set.mem_univ (w - s)) (Set.mem_univ (w - l)) (by intro h; exact hsl (by linarith))
    (by linarith : 0 < 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 - t) * (w - s) + t * (w - l) = w - ((1 - t) * s + t * l) := by ring
  rw [e] at this
  exact this

theorem rvS_split_ban {n P Q d D : ℝ} (hd : 0 < d) (hdD : d ≤ D) (hQn : Q ≤ n)
    (htot : Q * D + (n - Q) * d ≤ P * D) {φ : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ φ) (hm : Monotone φ) :
    P * φ (-D) + (n - P) * φ 0 ≤ Q * φ (-D) + (n - Q) * φ (-d) := by
  have hD : 0 < D := lt_of_lt_of_le hd hdD
  set α := d / D with hα
  have hα0 : 0 ≤ α := div_nonneg hd.le hD.le
  have hα1 : α ≤ 1 := (div_le_one hD).2 hdD
  have hconv := hc.2 (Set.mem_univ (-D)) (Set.mem_univ 0) hα0 (by linarith : 0 ≤ 1 - α) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hconv
  have e : α * -D = -d := by rw [hα]; field_simp
  rw [e] at hconv
  have hmono : φ (-D) ≤ φ 0 := hm (by linarith)
  have hκ : (n - Q) * α - (P - Q) ≤ 0 := by
    have : (n - Q) * d ≤ (P - Q) * D := by linarith
    have : (n - Q) * α ≤ P - Q := by
      rw [hα, mul_div_assoc', div_le_iff₀ hD]; linarith
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hconv (by linarith : (0 : ℝ) ≤ n - Q),
    mul_nonneg (by linarith : (0 : ℝ) ≤ -((n - Q) * α - (P - Q))) (sub_nonneg.2 hmono)]

theorem reward_rejected {p q W : ℝ} (hW : 0 ≤ W) (h1 : q - W ≤ p) (h2 : q ≤ p + W) {φ : ℝ → ℝ}
    (hc : ConcaveOn ℝ Set.univ φ) :
    φ (p + W) + φ (q - W) ≤ φ p + φ q ∧ (q - W < p → 0 < W → min (p + W) (q - W) < min p q) := by
  refine ⟨?_, fun h3 h4 => ?_⟩
  · rcases (show q - W ≤ p + W by linarith).lt_or_eq with hlt | heq
    · set L := (p + W) - (q - W) with hL
      have hLpos : 0 < L := by linarith
      set u₁ := ((p + W) - p) / L
      set u₂ := ((p + W) - q) / L
      have hu₁0 : 0 ≤ u₁ := div_nonneg (by linarith) hLpos.le
      have hu₁1 : u₁ ≤ 1 := (div_le_one hLpos).2 (by linarith)
      have hu₂0 : 0 ≤ u₂ := div_nonneg (by linarith) hLpos.le
      have hu₂1 : u₂ ≤ 1 := (div_le_one hLpos).2 (by linarith)
      have hp : u₁ * (q - W) + (1 - u₁) * (p + W) = p := by
        simp only [u₁]; field_simp; ring
      have hq : u₂ * (q - W) + (1 - u₂) * (p + W) = q := by
        simp only [u₂]; field_simp; ring
      have c1 := hc.2 (Set.mem_univ (q - W)) (Set.mem_univ (p + W)) hu₁0 (by linarith : 0 ≤ 1 - u₁) (by ring)
      have c2 := hc.2 (Set.mem_univ (q - W)) (Set.mem_univ (p + W)) hu₂0 (by linarith : 0 ≤ 1 - u₂) (by ring)
      simp only [smul_eq_mul] at c1 c2
      rw [hp] at c1
      rw [hq] at c2
      have hsum : u₁ + u₂ = 1 := by
        simp only [u₁, u₂]; rw [← add_div, div_eq_one_iff_eq hLpos.ne']; ring
      have : φ (p + W) + φ (q - W) = (u₁ + u₂) * φ (q - W) + ((1 - u₁) + (1 - u₂)) * φ (p + W) := by
        linear_combination (φ (p + W) - φ (q - W)) * hsum
      linarith
    · have hW0 : W = 0 := by linarith
      subst hW0
      simp
  · calc min (p + W) (q - W) ≤ q - W := min_le_right _ _
      _ < min p q := lt_min h3 (by linarith)

theorem leveling_division {m r x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : r < m) {l : ℝ} (_hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    min (m - l * x) (r + l * y) ≤ min (m - min 1 ((m - r) / (x + y)) * x) (r + min 1 ((m - r) / (x + y)) * y) ∧
      (l ≠ min 1 ((m - r) / (x + y)) →
        min (m - l * x) (r + l * y) < min (m - min 1 ((m - r) / (x + y)) * x) (r + min 1 ((m - r) / (x + y)) * y)) := by
  have hxy : 0 < x + y := by linarith
  set c := (m - r) / (x + y) with hcdef
  have hc0 : 0 < c := div_pos (by linarith) hxy
  have hcross : m - c * x = r + c * y := by
    rw [hcdef]; field_simp; ring
  rcases le_total c 1 with hc1 | hc1
  · rw [min_eq_right hc1, hcross, min_self]
    refine ⟨?_, fun hne => ?_⟩
    · rcases le_total l c with hlc | hlc
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact (min_le_left _ _).trans (by nlinarith)
    · rcases lt_or_gt_of_ne hne with hlc | hlc
      · exact (min_le_right _ _).trans_lt (by nlinarith)
      · exact (min_le_left _ _).trans_lt (by nlinarith)
  · rw [min_eq_left hc1]
    have hend : r + 1 * y ≤ m - 1 * x := by
      have : 1 * (x + y) ≤ m - r := by rw [hcdef, le_div_iff₀ hxy] at hc1; linarith
      linarith
    rw [min_eq_right hend]
    refine ⟨?_, fun hne => ?_⟩
    · exact (min_le_right _ _).trans (by nlinarith)
    · have : l < 1 := lt_of_le_of_ne hl1 hne
      exact (min_le_right _ _).trans_lt (by nlinarith)

theorem r1_conflict_example :
    (∀ k : ℝ, max (k - 0) 0 + max (k - 0) 0 ≤ max (k - 0) 0 + max (k - (-3)) 0) ∧
      (max ((-1 : ℝ) - 0) 0 + max (-1 - 0) 0 < max ((-1 : ℝ) - 0) 0 + max (-1 - (-3)) 0) ∧
      ((10 : ℝ) + 10 < 14 + 7 ∧ (10 : ℝ) + 10 < 14 + 10) ∧ (7 : ℝ) < 10 := by
  refine ⟨fun k => ?_, by norm_num, by norm_num, by norm_num⟩
  have : max (k - 0) 0 ≤ max (k - (-3)) 0 := max_le_max (by linarith) le_rfl
  linarith

end Arith

end Lex.CrimPairs
