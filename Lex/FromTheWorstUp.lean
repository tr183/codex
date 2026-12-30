import Lex.AdmittedPriors
import Lex.CoreAPG
import Lex.LowestSums
import Lex.OrderInForce

namespace Lex.FromTheWorstUp

open Finset FiniteLots Contract Filter
open OrdinalSuffering (shortfall sum_min_eq)

section Share

variable {ι : Type*} {P : Finset ι} {w x y t : ι → ℝ} {q c : ℝ}

def Part (P : Finset ι) (w : ι → ℝ) (q : ℝ) : Set (ι → ℝ) := {t | (∀ i ∈ P, 0 ≤ t i ∧ t i ≤ w i) ∧ ∑ i ∈ P, t i = q}

noncomputable def worst (P : Finset ι) (w x : ι → ℝ) (q : ℝ) : ℝ := sInf ((fun t => ∑ i ∈ P, t i * x i) '' Part P w q)

def Bottom (P : Finset ι) (w x t : ι → ℝ) (c : ℝ) : Prop := ∀ i ∈ P, (x i < c → t i = w i) ∧ (c < x i → t i = 0)

theorem dual (ht : t ∈ Part P w q) (x : ι → ℝ) (c : ℝ) : c * q - shortfall P w x c ≤ ∑ i ∈ P, t i * x i := by
  have h1 : ∑ i ∈ P, t i * (c - x i) ≤ shortfall P w x c := sum_le_sum fun i hi =>
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (ht.1 i hi).1).trans (mul_le_mul_of_nonneg_right (ht.1 i hi).2 (le_max_right _ _))
  have h2 : ∑ i ∈ P, t i * (c - x i) = c * q - ∑ i ∈ P, t i * x i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht.2]
    ring
  linarith

theorem bottom_eq (ht : t ∈ Part P w q) (hb : Bottom P w x t c) : ∑ i ∈ P, t i * x i = c * q - shortfall P w x c := by
  have h1 : ∑ i ∈ P, t i * (c - x i) = shortfall P w x c := sum_congr rfl fun i hi => by
    rcases lt_trichotomy (x i) c with h | h | h
    · rw [(hb i hi).1 h, max_eq_left (by linarith)]
    · rw [h, sub_self, max_self, mul_zero, mul_zero]
    · rw [(hb i hi).2 h, max_eq_right (by linarith), zero_mul, mul_zero]
  have h2 : ∑ i ∈ P, t i * (c - x i) = c * q - ∑ i ∈ P, t i * x i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht.2]
    ring
  linarith

theorem worst_eq (ht : t ∈ Part P w q) (hb : Bottom P w x t c) : worst P w x q = ∑ i ∈ P, t i * x i :=
  IsLeast.csInf_eq ⟨⟨t, ht, rfl⟩, by rintro _ ⟨t', ht', rfl⟩; exact (bottom_eq ht hb).trans_le (dual ht' x c)⟩

theorem exists_bottom (x : ι → ℝ) (P : Finset ι) : (∀ i ∈ P, 0 ≤ w i) → ∀ q, 0 ≤ q → q ≤ ∑ i ∈ P, w i → ∃ t c, t ∈ Part P w q ∧ Bottom P w x t c := by
  classical
  refine Finset.induction_on_max_value x P ?_ ?_
  · intro _ q h0 h1
    rw [sum_empty] at h1
    exact ⟨fun _ => 0, 0, ⟨fun i hi => absurd hi (notMem_empty i), by rw [sum_empty]; exact le_antisymm h0 h1⟩, fun i hi => absurd hi (notMem_empty i)⟩
  · intro a s ha hmax ih hw q h0 h1
    have hs : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    rw [sum_insert ha] at h1
    rcases le_total q (∑ i ∈ s, w i) with h | h
    ·
      obtain ⟨t, c, ⟨h2, h3⟩, h4⟩ := ih hws q h0 h
      refine ⟨Function.update t a 0, min c (x a), ⟨fun i hi => ?_, ?_⟩, fun i hi => ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]; exact ⟨le_rfl, hw i (mem_insert_self i s)⟩
        · rw [Function.update_of_ne (hs i hi)]; exact h2 i hi
      · rw [sum_insert ha, Function.update_self, zero_add, ← h3]
        exact sum_congr rfl fun i hi => Function.update_of_ne (hs i hi) _ _
      · rcases mem_insert.1 hi with rfl | hi
        · exact ⟨fun h5 => absurd (h5.trans_le (min_le_right _ _)) (lt_irrefl _), fun _ => Function.update_self _ _ _⟩
        · rw [Function.update_of_ne (hs i hi)]
          refine ⟨fun h5 => (h4 i hi).1 (h5.trans_le (min_le_left _ _)), fun h5 => (h4 i hi).2 ?_⟩
          rcases min_lt_iff.1 h5 with h6 | h6
          · exact h6
          · exact absurd (hmax i hi) (not_le.2 h6)
    ·
      refine ⟨Function.update w a (q - ∑ i ∈ s, w i), x a, ⟨fun i hi => ?_, ?_⟩, fun i hi => ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]; exact ⟨sub_nonneg.2 h, by linarith⟩
        · rw [Function.update_of_ne (hs i hi)]; exact ⟨hws i hi, le_rfl⟩
      · rw [sum_insert ha, Function.update_self, sum_congr rfl fun i hi => Function.update_of_ne (hs i hi) _ _]
        ring
      · rcases mem_insert.1 hi with rfl | hi
        · exact ⟨fun h5 => absurd h5 (lt_irrefl _), fun h5 => absurd h5 (lt_irrefl _)⟩
        · rw [Function.update_of_ne (hs i hi)]
          exact ⟨fun _ => rfl, fun h5 => absurd (hmax i hi) (not_le.2 h5)⟩

theorem worst_dual (hw : ∀ i ∈ P, 0 ≤ w i) (x : ι → ℝ) (h0 : 0 ≤ q) (h1 : q ≤ ∑ i ∈ P, w i) :
    (∀ c, c * q - shortfall P w x c ≤ worst P w x q) ∧ ∃ c, worst P w x q = c * q - shortfall P w x c := by
  obtain ⟨t, c, ht, hb⟩ := exists_bottom x P hw q h0 h1
  rw [worst_eq ht hb]
  exact ⟨dual ht x, c, bottom_eq ht hb⟩

def Never (P : Finset ι) (w x y : ι → ℝ) : Prop := ∀ q, 0 ≤ q → q ≤ ∑ i ∈ P, w i → worst P w y q ≤ worst P w x q

def More (P : Finset ι) (w x y : ι → ℝ) : Prop := ∃ q, 0 ≤ q ∧ q ≤ ∑ i ∈ P, w i ∧ worst P w y q < worst P w x q

theorem never_iff_not_more : Never P w x y ↔ ¬ More P w y x := by
  simp only [Never, More, not_exists, not_and, not_lt]

theorem weak_iff (hw : ∀ i ∈ P, 0 ≤ w i) : Weak P w x y ↔ Never P w x y := by
  classical
  have e : Weak P w x y ↔ ∀ c, shortfall P w x c ≤ shortfall P w y c := by
    rw [weak_iff_caps]
    refine forall_congr' fun c => ?_
    rw [sum_min_eq, sum_min_eq]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h q h0 h1
    obtain ⟨c, hc⟩ := (worst_dual hw y h0 h1).2
    have := (worst_dual hw x h0 h1).1 c
    linarith [h c]
  · intro h c

    let t : ι → ℝ := fun i => if x i ≤ c then w i else 0
    have ht : t ∈ Part P w (∑ i ∈ P, t i) := ⟨fun i hi => by
      show 0 ≤ (if x i ≤ c then w i else 0) ∧ (if x i ≤ c then w i else 0) ≤ w i
      split_ifs
      · exact ⟨hw i hi, le_rfl⟩
      · exact ⟨le_rfl, hw i hi⟩, rfl⟩
    have hb : Bottom P w x t c := fun i _ => ⟨fun h1 => ite_eq_left h1.le, fun h1 => ite_eq_right (not_le.2 h1)⟩
    have h0 : 0 ≤ ∑ i ∈ P, t i := sum_nonneg fun i hi => (ht.1 i hi).1
    have h1 : ∑ i ∈ P, t i ≤ ∑ i ∈ P, w i := sum_le_sum fun i hi => (ht.1 i hi).2
    have h2 := h _ h0 h1
    rw [worst_eq ht hb, bottom_eq ht hb] at h2
    have := (worst_dual hw y h0 h1).1 c
    linarith

theorem some_iff (hw : ∀ i ∈ P, 0 ≤ w i) : (∃ φ, Chooser φ ∧ ∑ i ∈ P, w i * φ (y i) < ∑ i ∈ P, w i * φ (x i)) ↔ More P w x y := by
  rw [← not_iff_not, ← never_iff_not_more, ← weak_iff hw]
  simp only [Weak, not_exists, not_and, not_lt]

theorem sup_iff (hw : ∀ i ∈ P, 0 ≤ w i) : Sup P w x y ↔ Never P w x y ∧ More P w x y := and_congr (weak_iff hw) (some_iff hw)

theorem worst_heads [Fintype ι] {A : Finset ι} (h1 : ∀ i ∈ A, x i ≤ c) (h2 : ∀ i ∉ A, c ≤ x i) : worst univ (fun _ => 1) x (#A : ℝ) = ∑ i ∈ A, x i := by
  classical
  have ht : (fun i => if i ∈ A then (1 : ℝ) else 0) ∈ Part univ (fun _ => 1) (#A : ℝ) := ⟨fun i _ => by
    show 0 ≤ (if i ∈ A then (1 : ℝ) else 0) ∧ (if i ∈ A then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> simp, by simp⟩
  have hb : Bottom univ (fun _ => (1 : ℝ)) x (fun i => if i ∈ A then (1 : ℝ) else 0) c := fun i _ =>
    ⟨fun h => ite_eq_left (by by_contra hi; exact absurd (h2 i hi) (not_le.2 h)), fun h => ite_eq_right fun hi => absurd (h1 i hi) (not_le.2 h)⟩
  rw [worst_eq ht hb]
  simp

end Share

theorem one_chooser (k : ℕ → ℝ) : ∃ φ, Chooser φ ∧ ∀ {ι : Type} (P : Finset ι) (w x y : ι → ℝ), (∀ c, ∑ i ∈ P, w i * min (y i) c ≤ ∑ i ∈ P, w i * min (x i) c) →
    (∃ n, ∑ i ∈ P, w i * min (y i) (k n) < ∑ i ∈ P, w i * min (x i) (k n)) → ∑ i ∈ P, w i * φ (y i) < ∑ i ∈ P, w i * φ (x i) := by
  let f : ℕ → ℝ → ℝ := fun n z => (1 / 2 : ℝ) ^ n * (min z (k n) - min 0 (k n))
  have hpos : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => pow_pos (by norm_num) n
  have hs : ∀ z, HasSum (fun n => f n z) (∑' n, f n z) := fun z => by
    refine Summable.hasSum (Summable.of_norm_bounded (summable_geometric_two.mul_right |z|) fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos n)]
    refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max z (k n) 0 (k n)).trans ?_) (hpos n).le
    rw [sub_zero, sub_self, abs_zero]
    exact max_le le_rfl (abs_nonneg z)
  refine ⟨fun z => ∑' n, f n z, ⟨fun a b hab => hasSum_le (fun n => ?_) (hs a) (hs b), convex_univ, fun a _ b _ α β hα hβ hαβ => ?_⟩, fun P w x y hle ⟨n, hn⟩ => ?_⟩
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_min_right _ hab) _) (hpos n).le
  · refine hasSum_le (fun n => ?_) (((hs a).mul_left α).add ((hs b).mul_left β)) (hs (α • a + β • b))
    have h1 := (chooser_min (k n)).2.2 (Set.mem_univ a) (Set.mem_univ b) hα hβ hαβ
    simp only [smul_eq_mul] at h1
    show α * ((1 / 2 : ℝ) ^ n * (min a (k n) - min 0 (k n))) + β * ((1 / 2 : ℝ) ^ n * (min b (k n) - min 0 (k n))) ≤ (1 / 2 : ℝ) ^ n * (min (α • a + β • b) (k n) - min 0 (k n))
    have h2 : β = 1 - α := by linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (hpos n).le
    simp only [smul_eq_mul]
    rw [h2] at h3 ⊢
    linarith
  · have hsum : ∀ z : _ → ℝ, HasSum (fun n => ∑ i ∈ P, w i * f n (z i)) (∑ i ∈ P, w i * ∑' n, f n (z i)) := fun z => hasSum_sum fun i _ => (hs (z i)).mul_left (w i)
    have e : ∀ (n : ℕ) (z : _ → ℝ), ∑ i ∈ P, w i * f n (z i) = (1 / 2 : ℝ) ^ n * (∑ i ∈ P, w i * min (z i) (k n) - ∑ i ∈ P, w i * min 0 (k n)) := fun n z => by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    refine hasSum_lt (i := n) (fun m => ?_) ?_ (hsum y) (hsum x)
    · show ∑ i ∈ P, w i * f m (y i) ≤ ∑ i ∈ P, w i * f m (x i)
      rw [e, e]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hle _) _) (hpos m).le
    · show ∑ i ∈ P, w i * f n (y i) < ∑ i ∈ P, w i * f n (x i)
      rw [e, e]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hn _) (hpos n)

section InContract

variable {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ} {a b l : C.Law}

noncomputable def places (C : Contract W) (T : ℕ) : Finset (C.State × W.Being) := C.states ×ˢ W.upto T

def chanceOf (C : Contract W) (p : C.State × W.Being) : ℝ := C.prob p.1 * C.chance p.2

theorem chanceOf_nonneg (p : C.State × W.Being) : 0 ≤ chanceOf C p := (C.weight_pos p.1 p.2).le

def at_ (u : C.State → W.Being → ℝ) (p : C.State × W.Being) : ℝ := u p.1 p.2

theorem valueP_places (T : ℕ) (φ : ℝ → ℝ) (u : C.State → W.Being → ℝ) : valueP C T φ u = ∑ p ∈ places C T, chanceOf C p * φ (at_ u p) := by
  unfold places
  rw [sum_product]
  rfl

theorem prefersP_iff : PrefersP C u v ↔ ∀ᶠ T in atTop, Never (places C T) (chanceOf C) (at_ u) (at_ v) := by
  refine eventually_congr (Eventually.of_forall fun T => ?_)
  rw [← weak_iff fun p _ => chanceOf_nonneg p]
  refine forall₂_congr fun φ _ => ?_
  rw [valueP_places, valueP_places]

theorem superiorP_iff : SuperiorP C u v ↔ (∀ᶠ T in atTop, Never (places C T) (chanceOf C) (at_ u) (at_ v)) ∧ ∀ᶠ T in atTop, More (places C T) (chanceOf C) (at_ u) (at_ v) := by
  classical
  unfold SuperiorP
  rw [← prefersP_iff]
  refine and_congr_right fun hp => ⟨?_, fun hm => ?_⟩
  · rintro ⟨φ, hφ, h⟩
    refine h.mono fun T hT => (some_iff fun p _ => chanceOf_nonneg p).1 ⟨φ, hφ, ?_⟩
    rwa [valueP_places, valueP_places] at hT
  ·
    have hcap : ∀ T, More (places C T) (chanceOf C) (at_ u) (at_ v) → ∃ c, ∑ p ∈ places C T, chanceOf C p * min (at_ v p) c < ∑ p ∈ places C T, chanceOf C p * min (at_ u p) c := fun T h => by
      by_contra hn
      simp only [not_exists, not_lt] at hn
      exact never_iff_not_more.1 ((weak_iff fun p _ => chanceOf_nonneg p).1 (weak_iff_caps.2 hn)) h
    let k : ℕ → ℝ := fun T => if h : More (places C T) (chanceOf C) (at_ u) (at_ v) then (hcap T h).choose else 0
    obtain ⟨φ, hφ, H⟩ := one_chooser k
    refine ⟨φ, hφ, (hp.and hm).mono fun T hT => ?_⟩
    rw [valueP_places, valueP_places]
    refine H _ _ _ _ (fun c => ?_) ⟨T, ?_⟩
    · have := hT.1 _ (chooser_min c)
      rwa [valueP_places, valueP_places] at this
    · have e : k T = (hcap T hT.2).choose := dite_eq_left hT.2
      rw [e]
      exact (hcap T hT.2).choose_spec

theorem superior_iff_horizon : C.Superior a b ↔ (∀ᶠ T in atTop, Never (places C T) (chanceOf C) (at_ (C.welfare a)) (at_ (C.welfare b))) ∧ ∀ᶠ T in atTop, More (places C T) (chanceOf C) (at_ (C.welfare a)) (at_ (C.welfare b)) :=
  superiorP_iff

variable [Fintype W.Being]

def allPlaces (C : Contract W) : Finset (C.State × W.Being) := C.states ×ˢ univ

def CountsMore (C : Contract W) (a b : C.Law) : Prop :=
  Never (allPlaces C) (chanceOf C) (at_ (C.welfare a)) (at_ (C.welfare b)) ∧ More (allPlaces C) (chanceOf C) (at_ (C.welfare a)) (at_ (C.welfare b))

theorem places_eq : ∀ᶠ T in atTop, places C T = allPlaces C :=
  eventually_atTop.2 ⟨univ.sup W.gen, fun T hT => by
    unfold places allPlaces
    congr 1
    exact eq_univ_iff_forall.2 fun b => W.mem_upto.2 ((le_sup (mem_univ b)).trans hT)⟩

theorem prefers_iff : C.Prefers a b ↔ Never (allPlaces C) (chanceOf C) (at_ (C.welfare a)) (at_ (C.welfare b)) := by
  refine (prefersP_iff (u := C.welfare a) (v := C.welfare b)).trans ⟨fun h => ?_, fun h => places_eq.mono fun T hT => by rw [hT]; exact h⟩
  obtain ⟨T, h1, h2⟩ := (h.and (places_eq (C := C))).exists
  rwa [h2] at h1

theorem superior_iff : C.Superior a b ↔ CountsMore C a b := by
  refine superior_iff_horizon.trans (and_congr ⟨fun h => ?_, fun h => places_eq.mono fun T hT => by rw [hT]; exact h⟩ ⟨fun h => ?_, fun h => places_eq.mono fun T hT => by rw [hT]; exact h⟩)
  all_goals
    obtain ⟨T, h1, h2⟩ := (h.and (places_eq (C := C))).exists
    rwa [h2] at h1

theorem justified_iff : C.Justified l ↔ l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ CountsMore C l' l :=
  and_congr_right fun _ => forall₂_congr fun _ _ => not_congr superior_iff

theorem superiorAPG_iff {cap : W.Being → Prop} : C.SuperiorAPG cap a b ↔
    Never (allPlaces C) (chanceOf C) (at_ (C.apgProfile cap (C.welfare a))) (at_ (C.apgProfile cap (C.welfare b))) ∧
      More (allPlaces C) (chanceOf C) (at_ (C.apgProfile cap (C.welfare a))) (at_ (C.apgProfile cap (C.welfare b))) := by
  refine (superiorP_iff (u := C.apgProfile cap (C.welfare a)) (v := C.apgProfile cap (C.welfare b))).trans
    (and_congr ⟨fun h => ?_, fun h => places_eq.mono fun T hT => by rw [hT]; exact h⟩ ⟨fun h => ?_, fun h => places_eq.mono fun T hT => by rw [hT]; exact h⟩)
  all_goals
    obtain ⟨T, h1, h2⟩ := (h.and (places_eq (C := C))).exists
    rwa [h2] at h1

def chanceIn (C : Contract W) (p : C.State → ℝ) (q : C.State × W.Being) : ℝ := p q.1 * C.chance q.2

theorem beats_iff {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) : AdmittedPriors.Beats C A p a b ↔
    (∀ θ ∈ A, Never (allPlaces C) (chanceIn C (p θ)) (at_ (C.welfare a)) (at_ (C.welfare b))) ∧
      ∃ θ ∈ A, More (allPlaces C) (chanceIn C (p θ)) (at_ (C.welfare a)) (at_ (C.welfare b)) := by
  have hc : ∀ θ ∈ A, ∀ q ∈ allPlaces C, 0 ≤ chanceIn C (p θ) q := fun θ hθ q _ => mul_nonneg (hp θ hθ q.1) (C.chance_pos q.2).le
  have e : ∀ᶠ T in atTop, ∀ θ φ (l : C.Law), AdmittedPriors.valueP C (p θ) T φ l = ∑ q ∈ allPlaces C, chanceIn C (p θ) q * φ (at_ (C.welfare l) q) :=
    places_eq.mono fun T hT θ φ l => by
      rw [← hT]
      unfold AdmittedPriors.valueP places
      rw [sum_product]
      rfl
  unfold AdmittedPriors.Beats
  refine and_congr ⟨fun h θ hθ => ?_, fun h => ?_⟩ (exists_congr fun θ => and_congr_right fun hθ => ⟨?_, fun h => ?_⟩)
  · obtain ⟨T, h1, h2⟩ := (h.and e).exists
    exact (weak_iff (hc θ hθ)).1 fun φ hφ => by rw [← h2, ← h2]; exact h1 θ hθ φ hφ
  · exact e.mono fun T h2 θ hθ φ hφ => by rw [h2, h2]; exact (weak_iff (hc θ hθ)).2 (h θ hθ) φ hφ
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨T, h1, h2⟩ := (h.and e).exists
    exact (some_iff (hc θ hθ)).1 ⟨φ, hφ, by rw [← h2, ← h2]; exact h1⟩
  · obtain ⟨φ, hφ, h1⟩ := (some_iff (hc θ hθ)).2 h
    exact ⟨φ, hφ, e.mono fun T h2 => by rw [h2, h2]; exact h1⟩

theorem across_iff {L Θ : Type*} {M : OrderInForce.Family W L Θ} {A : Set Θ} {cap : W.Being → Prop} {l l' : L} : OrderInForce.Family.Beats A (M.welf cap) l l' ↔
    (∀ θ ∈ A, Never (allPlaces (M.C θ)) (chanceOf (M.C θ)) (at_ (M.welf cap θ l)) (at_ (M.welf cap θ l'))) ∧
      ∃ θ ∈ A, More (allPlaces (M.C θ)) (chanceOf (M.C θ)) (at_ (M.welf cap θ l)) (at_ (M.welf cap θ l')) := by
  have key : ∀ θ, PrefersP (M.C θ) (M.welf cap θ l) (M.welf cap θ l') ↔ Never (allPlaces (M.C θ)) (chanceOf (M.C θ)) (at_ (M.welf cap θ l)) (at_ (M.welf cap θ l')) := fun θ => by
    refine prefersP_iff.trans ⟨fun h => ?_, fun h => places_eq.mono fun T hT => by rw [hT]; exact h⟩
    obtain ⟨T, h1, h2⟩ := (h.and (places_eq (C := M.C θ))).exists
    rwa [h2] at h1
  constructor
  · rintro ⟨h1, θ, hθ, h2⟩
    refine ⟨fun θ' hθ' => (key θ').1 (h1 θ' hθ'), θ, hθ, ?_⟩
    obtain ⟨T, h3, h4⟩ := ((superiorP_iff.1 h2).2.and (places_eq (C := M.C θ))).exists
    rwa [h4] at h3
  · rintro ⟨h1, θ, hθ, h2⟩
    exact ⟨fun θ' hθ' => (key θ').2 (h1 θ' hθ'), θ, hθ, superiorP_iff.2 ⟨prefersP_iff.1 ((key θ).2 (h1 θ hθ)), places_eq.mono fun T hT => by rw [hT]; exact h2⟩⟩

end InContract

end Lex.FromTheWorstUp
