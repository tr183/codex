import Lex.HigherMinimum

namespace Lex.AlwaysKept

open Finset Contract FiniteLots HigherMinimum

variable {W : World} {C : Contract W} {a b : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem kept_of_freedom_menu {S : Set C.Law} (ha : a ∈ S) (fa : FreedomTest C compt a)
    (h : ∀ m ∈ S, m ≠ a → ¬ FreedomTest C compt m) : a ∈ OrderOfDecision C A S compt t := by
  refine ⟨ha, fun m hm hd => ?_⟩
  by_cases e : m = a
  · obtain ⟨-, P, -, h1, h2⟩ := hd
    exact h2 (e ▸ h1)
  · exact h m hm e (hd.1 _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) fa)

theorem kept_of_freedom (fa : FreedomTest C compt a) (fb : ¬ FreedomTest C compt b) :
    a ∈ OrderOfDecision C A {a, b} compt t :=
  kept_of_freedom_menu (Or.inl rfl) fa fun m hm hne => by
    rcases hm with rfl | hm
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.1 hm]; exact fb

theorem kept_against_ban {c : C.Law} {p : W.Being} {x : W.Liberty} (hfa : ∀ q z, C.free a q z) (hx : ¬ C.free b p x)
    (hl : ExactLift C b p x c) (hc : c ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b ≤ C.value T id c) : a ∈ OrderOfDecision C A {a, b} compt t :=
  kept_of_freedom (freedomTest_of_free C hfa) (PairModels.freedom_fail hx hl hc hu)

section Higher

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {s : ℝ → ℝ} {M : ℝ}

structure TestedLaws (C : Contract W) (a b : C.Law) (P : Finset ι) (w x y : ι → ℝ) (s : ℝ → ℝ) (M : ℝ) : Prop
    extends Higher P w x y where
  gives : OnLots C (C.welfare a) (C.welfare b) P w x y
  suf : OnLots C (negS C a) (negS C b) P w (fun i => -s (x i)) (fun i => -s (y i))
  s0 : ∀ x, 0 ≤ s x
  anti : Antitone s
  strict : ∀ x y, x < y → 0 < s x → s y < s x
  rights : RightsTest C a ↔ RightsTest C b
  floorA : ∀ t, Floor C t a ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ x i
  floorB : ∀ t, Floor C t b ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ y i

theorem of_laws (L : Laws C a b P w x y s M) : TestedLaws C a b P w x y s M :=
  ⟨L.toHigher, L.gives, L.suf, L.s0, L.anti, L.strict, L.rights, L.floorA, L.floorB⟩

variable (L : TestedLaws C a b P w x y s M)
include L

theorem not_superior : ¬ C.Superior b a := fun h => L.not_sup ((superior_iff L.gives.symm).1 h)

theorem not_prefers : ¬ PrefersP C (C.welfare b) (C.welfare a) := fun h => L.not_weak ((prefersP_iff L.gives.symm).1 h)

theorem suffering_not_superior : ¬ SuperiorP C (negS C b) (negS C a) := fun h =>
  L.suffering_not_sup L.s0 L.anti L.strict ((superiorP_iff L.suf.symm).1 h)

theorem floor_up (h : Floor C t b) : Floor C t a := by
  obtain ⟨i, hi, hlow⟩ := L.low
  obtain ⟨h1, h2⟩ := (L.floorB t).1 h
  exact (L.floorA t).2 ⟨h1, fun j hj => (h2 i hi).trans (hlow j hj).le⟩

theorem suff_higher : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_not (suffering_not_superior L)

theorem suff_lower_iff : SufferingTest C id {a, b} b ↔ ¬ SuperiorP C (negS C a) (negS C b) :=
  ⟨fun h hs => OrdinalSuffering.suff_fail_sup hs (not_prefers L) h, fun h => by
    rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_not h⟩

theorem higher_kept_of_freedom (hf : FreedomTest C compt b → FreedomTest C compt a) :
    a ∈ OrderOfDecision C id {a, b} compt t := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro l (rfl | hl) ⟨-, P, hP, h2, h3⟩
  · exact h3 h2
  · rw [Set.mem_singleton_iff.1 hl] at h2
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h3 (suff_higher L)
    · exact h3 (hf h2)
    · exact h3 (L.rights.2 h2)
    · exact h3 (floor_up L h2)

theorem higher_kept_of_free (hfa : ∀ p z, C.free a p z) : a ∈ OrderOfDecision C id {a, b} compt t :=
  higher_kept_of_freedom L fun _ => freedomTest_of_free C hfa

theorem beside_iff : b ∈ OrderOfDecision C id {a, b} compt t ↔ ¬ SuperiorP C (negS C a) (negS C b) ∧
      (Floor C t a → Floor C t b) ∧ (FreedomTest C compt a → FreedomTest C compt b) ∨
    ¬ FreedomTest C compt a ∧ FreedomTest C compt b := by
  constructor
  · rintro ⟨-, hn⟩
    by_cases hfab : ¬ FreedomTest C compt a ∧ FreedomTest C compt b
    · exact Or.inr hfab
    have hf : FreedomTest C compt b → FreedomTest C compt a := fun h => by
      by_contra hc; exact hfab ⟨hc, h⟩
    have hall : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P b → P a := by
      intro P hP h
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact suff_higher L
      · exact hf h
      · exact L.rights.2 h
      · exact floor_up L h
    have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := fun P hP h => by
      by_contra hc; exact hn a (Or.inl rfl) ⟨hall, P, hP, h, hc⟩
    exact Or.inl ⟨(suff_lower_iff L).1 (key _ ((PairModels.mem_odTests C).2 (Or.inl rfl)) (suff_higher L)),
      key _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))),
      key _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)))⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · refine ⟨Or.inr rfl, ?_⟩
      rintro l (rfl | hl) ⟨-, P, hP, h4, h5⟩
      · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
        · exact h5 ((suff_lower_iff L).2 h1)
        · exact h5 (h3 h4)
        · exact h5 (L.rights.1 h4)
        · exact h5 (h2 h4)
      · rw [Set.mem_singleton_iff.1 hl] at h4; exact h5 h4
    · rw [Set.pair_comm]; exact kept_of_freedom h2 h1

theorem ban_beside_iff (fa : ¬ FreedomTest C compt a) (fb : FreedomTest C compt b) :
    a ∈ OrderOfDecision C id {a, b} compt t ↔
      SuperiorP C (negS C a) (negS C b) ∨ (Floor C t a ∧ ¬ Floor C t b) := by
  constructor
  · rintro ⟨-, hn⟩
    by_contra hc
    push Not at hc
    refine hn b (Or.inr rfl) ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact (suff_lower_iff L).2 hc.1
    · exact fb
    · exact L.rights.1 h
    · exact hc.2 h
  · intro h
    refine ⟨Or.inl rfl, ?_⟩
    rintro l (rfl | hl) ⟨h1, P, -, h2, h3⟩
    · exact h3 h2
    · rw [Set.mem_singleton_iff.1 hl] at h1
      rcases h with hs | ⟨h4, h5⟩
      · exact (suff_lower_iff L).1 (h1 _ ((PairModels.mem_odTests C).2 (Or.inl rfl)) (suff_higher L)) hs
      · exact h5 (h1 _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) h4)

theorem higher_alone (fa : FreedomTest C compt a) (fb : ¬ FreedomTest C compt b) :
    OrderOfDecision C id {a, b} compt t = {a} := by
  refine PairModels.od_left ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fa, fb⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact suff_higher L
  · exact fa
  · exact L.rights.2 h
  · exact floor_up L h

theorem sustainable {j : ι} (hj : j ∈ P) (hmin : ∀ i ∈ P, x j ≤ x i) :
    Sustainable.SustainableOn C {a, b} (min (x j) M) := by
  have ha : Floor C (min (x j) M) a := (L.floorA _).2 ⟨min_le_right _ _, fun i hi => (min_le_left _ _).trans (hmin i hi)⟩
  refine ⟨⟨a, Or.inl rfl, ha⟩, ?_⟩
  have key : ∀ t', Floor C t' a → t' ≤ min (x j) M := fun t' h => by
    obtain ⟨h1, h2⟩ := (L.floorA t').1 h; exact le_min (h2 j hj) h1
  rintro l (rfl | hl) t' h
  · exact key t' h
  · rw [Set.mem_singleton_iff.1 hl] at h; exact key t' (floor_up L h)

theorem floor_at_guarantee {j : ι} (hj : j ∈ P) (hmin : ∀ i ∈ P, x j ≤ x i) (ht : t = min (x j) M) :
    Floor C t a ∧ (Floor C t b ↔ ∀ i ∈ P, M ≤ y i) := by
  refine ⟨by rw [ht]; exact (L.floorA _).2 ⟨min_le_right _ _, fun i hi => (min_le_left _ _).trans (hmin i hi)⟩, ?_⟩
  obtain ⟨i, hi, hlow⟩ := L.low
  rw [L.floorB t]
  constructor
  · rintro ⟨-, h2⟩
    have hM : M ≤ x j := by
      by_contra hc
      have := h2 i hi
      rw [ht, min_eq_left (not_le.1 hc).le] at this
      exact absurd (hlow j hj) (not_lt.2 this)
    rw [ht, min_eq_right hM] at h2; exact h2
  · intro h
    have : t ≤ M := ht.le.trans (min_le_right _ _)
    exact ⟨this, fun i hi => this.trans (h i hi)⟩

theorem beside_iff_guarantee (fa : FreedomTest C compt a) (fb : FreedomTest C compt b) {j : ι} (hj : j ∈ P)
    (hmin : ∀ i ∈ P, x j ≤ x i) (ht : t = min (x j) M) :
    b ∈ OrderOfDecision C id {a, b} compt t ↔ ¬ SuperiorP C (negS C a) (negS C b) ∧ ∀ i ∈ P, M ≤ y i := by
  obtain ⟨h1, h2⟩ := floor_at_guarantee L hj hmin ht
  rw [beside_iff L, h2]
  exact ⟨fun h => h.elim (fun h => ⟨h.1, h.2.1 h1⟩) fun h => absurd fa h.1,
    fun h => Or.inl ⟨h.1, fun _ => h.2, fun _ => fb⟩⟩

theorem ban_beside_iff_guarantee (fa : ¬ FreedomTest C compt a) (fb : FreedomTest C compt b) {j : ι} (hj : j ∈ P)
    (hmin : ∀ i ∈ P, x j ≤ x i) (ht : t = min (x j) M) :
    a ∈ OrderOfDecision C id {a, b} compt t ↔ SuperiorP C (negS C a) (negS C b) ∨ ∃ i ∈ P, y i < M := by
  obtain ⟨h1, h2⟩ := floor_at_guarantee L hj hmin ht
  rw [ban_beside_iff L fa fb, h2]
  simp only [h1, true_and, not_forall, not_le, exists_prop]

end Higher

namespace Example

open Checks.TwoOffices (world)
open HigherMinimum.Example (short short_nonneg short_anti short_strict tab lots)

def lib (l : Bool) (c : Fin 5) : Prop := c = 0 → l = true

noncomputable abbrev con (X : Bool → Fin 5 → ℝ) : Contract world := SmallTable.mk (tab X) lib

variable {X : Bool → Fin 5 → ℝ} {M : ℝ}

theorem free_true (p : world.Being) (z : world.Liberty) : (con X).free true p z := fun _ => rfl

theorem not_free_false : ¬ (con X).free false (0 : Fin 5) () := fun h => absurd (h rfl) (by decide)

theorem lift : ExactLift (con X) false (0 : Fin 5) () true := by
  refine ⟨fun _ => rfl, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl⟩
  have hc : c ≠ 0 := fun e => hn ⟨e, rfl⟩
  exact iff_of_true (fun e => absurd e hc) fun e => absurd e hc

theorem total (l : Bool) (T : ℕ) : (con X).value T id l = 3 * ∑ c, X l c := by
  rw [SmallTable.value_eq]
  show ∑ _s : Fin 3, ∑ c, X l c = _
  rw [Fin.sum_univ_three]; ring

theorem free_passes (compt : Fin 3 → Fin 5 → Prop) : FreedomTest (con X) compt true :=
  freedomTest_of_free _ free_true

theorem ban_fails (compt : Fin 3 → Fin 5 → Prop) (h : ∑ c, X false c ≤ ∑ c, X true c) :
    ¬ FreedomTest (con X) compt false :=
  PairModels.freedom_fail not_free_false lift (Set.mem_univ _) (Filter.Eventually.of_forall fun T => by
    rw [total, total]; linarith)

theorem ban_passes (compt : Fin 3 → Fin 5 → Prop) (h0 : X false 0 ≤ X true 0) (h : ∑ c, X true c < ∑ c, X false c) :
    FreedomTest (con X) compt false := by
  intro p z hp l' _ hl
  have e0 : p = (0 : Fin 5) := by by_contra hc; exact hp fun e => absurd e hc
  subst e0
  cases l' with
  | false => exact absurd hl.frees hp
  | true =>
    have e : judged (con X) compt false true (0 : Fin 5) = (con X).welfare true := by
      funext s c
      unfold judged
      split_ifs with hc
      · rw [hc.1]; exact max_eq_left h0
      · rfl
    refine Filter.Eventually.of_forall fun T => ?_
    rw [e]
    show (con X).value T id true < (con X).value T id false
    rw [total, total]; linarith

theorem tested {a b : Bool} {P : Finset (Fin 5)} (hlow : ∃ i ∈ P, ∀ j ∈ P, X b i < X a j)
    (ho : ∀ c, c ∉ P → X a c = M ∧ X b c = M) (hout : ∃ c, c ∉ P) :
    TestedLaws (con X) a b P (fun _ => 3) (X a) (X b) short M := by
  have hf : ∀ l, (∀ c, c ∉ P → X l c = M) → ∀ t, Floor (con X) t l ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ X l i := by
    intro l hl t
    constructor
    · intro h
      have h' : ∀ b : Fin 5, t ≤ X l b := fun b => h (0 : Fin 3) b
      obtain ⟨c, hc⟩ := hout
      exact ⟨hl c hc ▸ h' c, fun i _ => h' i⟩
    · rintro ⟨h1, h2⟩ s b
      show t ≤ X l b
      by_cases hb : b ∈ P
      · exact h2 b hb
      · rw [hl b hb]; exact h1
  refine ⟨⟨fun _ _ => by norm_num, hlow⟩, lots P (fun _ _ => rfl) (fun _ _ => rfl) fun c hc => ?_,
    lots P (fun _ _ => rfl) (fun _ _ => rfl) fun c hc => ?_, short_nonneg, short_anti, short_strict,
    iff_of_true (SmallTable.rights _) (SmallTable.rights _), hf a fun c hc => (ho c hc).1, hf b fun c hc => (ho c hc).2⟩
  · rw [(ho c hc).1, (ho c hc).2]
  · show -short (X a c) = -short (X b c); rw [(ho c hc).1, (ho c hc).2]

noncomputable def lev (L p q r u : ℝ) : Bool → Fin 5 → ℝ
  | true => ![p - L, q - L, 0 - L, 0 - L, 0 - L]
  | false => ![r - L, u - L, 0 - L, 0 - L, 0 - L]

theorem freeLaws {L p q r u : ℝ} (h : r < p ∧ r < q ∨ u < p ∧ u < q) :
    TestedLaws (con (lev L p q r u)) true false {0, 1} (fun _ => 3) (lev L p q r u true) (lev L p q r u false) short
      (0 - L) := by
  refine tested ?_ (fun c hc => by fin_cases c <;> simp [lev] at hc ⊢) ⟨2, by decide⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨0, by decide, fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd hj (by decide) | (simp [lev]; linarith)
  · refine ⟨1, by decide, fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd hj (by decide) | (simp [lev]; linarith)

theorem banLaws {L p q r u : ℝ} (h : p < r ∧ p < u ∨ q < r ∧ q < u) :
    TestedLaws (con (lev L p q r u)) false true {0, 1} (fun _ => 3) (lev L p q r u false) (lev L p q r u true) short
      (0 - L) := by
  refine tested ?_ (fun c hc => by fin_cases c <;> simp [lev] at hc ⊢) ⟨2, by decide⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨0, by decide, fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd hj (by decide) | (simp [lev]; linarith)
  · refine ⟨1, by decide, fun j hj => ?_⟩
    fin_cases j <;> first | exact absurd hj (by decide) | (simp [lev]; linarith)

theorem not_superior_of_total {l l' : Bool} (h : ∑ c, X l c < ∑ c, X l' c) : ¬ (con X).Superior l l' := fun hs => by
  obtain ⟨T, hT⟩ := (hs.1.apply id chooser_id).exists
  rw [total, total] at hT; linarith

theorem passing_ban_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    FreedomTest (con (lev 5 3 3 1 6)) compt false ∧
      (¬ (con (lev 5 3 3 1 6)).Superior true false ∧ ¬ (con (lev 5 3 3 1 6)).Superior false true) ∧
      true ∈ OrderOfDecision (con (lev 5 3 3 1 6)) id {true, false} compt t := by
  have L := freeLaws (L := 5) (p := 3) (q := 3) (r := 1) (u := 6) (Or.inl (by norm_num))
  have hu : ∑ c, lev 5 3 3 1 6 true c < ∑ c, lev 5 3 3 1 6 false c := by norm_num [lev, Fin.sum_univ_five]
  exact ⟨ban_passes compt (by norm_num [lev]) hu, ⟨not_superior_of_total hu, not_superior L⟩,
    higher_kept_of_freedom L fun _ => free_passes compt⟩

theorem passing_beside_example (compt : Fin 3 → Fin 5 → Prop) :
    Sustainable.SustainableOn (con (lev 10 3 3 1 6)) {true, false} (0 - 10) ∧
      OrderOfDecision (con (lev 10 3 3 1 6)) id {true, false} compt (0 - 10) = {true, false} := by
  have L := freeLaws (L := 10) (p := 3) (q := 3) (r := 1) (u := 6) (Or.inl (by norm_num))
  have hF := ban_passes (X := lev 10 3 3 1 6) compt (by norm_num [lev]) (by norm_num [lev, Fin.sum_univ_five])
  have hmin : ∀ i ∈ ({0, 1} : Finset (Fin 5)), lev 10 3 3 1 6 true 0 ≤ lev 10 3 3 1 6 true i := fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | norm_num [lev]
  have e : min (lev 10 3 3 1 6 true 0) (0 - 10) = 0 - 10 := by norm_num [lev]
  refine ⟨e ▸ sustainable L (j := 0) (by decide) hmin, Set.Subset.antisymm (fun _ h => h.1) ?_⟩
  rintro l (rfl | hl)
  · exact higher_kept_of_freedom L fun _ => free_passes compt
  · rw [Set.mem_singleton_iff.1 hl]
    refine (beside_iff_guarantee L (free_passes compt) hF (j := 0) (by decide) hmin e.symm).2 ⟨fun hs => ?_, fun i hi => ?_⟩
    · have := ((superiorP_iff L.suf).1 hs).1.mean
      norm_num [lev, short] at this
    · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [lev]

theorem ban_beside_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    (¬ (con (lev 5 6 1 3 3)).Superior true false ∧ ¬ (con (lev 5 6 1 3 3)).Superior false true) ∧
      ¬ FreedomTest (con (lev 5 6 1 3 3)) compt false ∧
      OrderOfDecision (con (lev 5 6 1 3 3)) id {false, true} compt t = {false, true} := by
  have L := banLaws (L := 5) (p := 6) (q := 1) (r := 3) (u := 3) (Or.inr (by norm_num))
  have hu : ∑ c, lev 5 6 1 3 3 false c < ∑ c, lev 5 6 1 3 3 true c := by norm_num [lev, Fin.sum_univ_five]
  have hF := ban_fails compt hu.le
  refine ⟨⟨not_superior L, not_superior_of_total hu⟩, hF, Set.Subset.antisymm (fun _ h => h.1) ?_⟩
  rintro l (rfl | hl)
  · refine (ban_beside_iff L hF (free_passes compt)).2
      (Or.inl ((superiorP_iff L.suf).2 (sup_iff_caps.2 ⟨fun k => ?_, -2, ?_⟩)))
    · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have e1 : short (lev 5 6 1 3 3 false 0) = 2 := by norm_num [lev, short]
      have e2 : short (lev 5 6 1 3 3 false 1) = 2 := by norm_num [lev, short]
      have e3 : short (lev 5 6 1 3 3 true 0) = 0 := by norm_num [lev, short]
      have e4 : short (lev 5 6 1 3 3 true 1) = 4 := by norm_num [lev, short]
      rw [e1, e2, e3, e4]
      norm_num only [min_def]
      split_ifs <;> linarith
    · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [lev, short]
  · rw [Set.mem_singleton_iff.1 hl, Set.pair_comm]; exact kept_of_freedom (free_passes compt) hF

theorem ban_dropped_example (compt : Fin 3 → Fin 5 → Prop) :
    (¬ (con (lev 10 7 1 3 3)).Superior true false ∧ ¬ (con (lev 10 7 1 3 3)).Superior false true) ∧
      Sustainable.SustainableOn (con (lev 10 7 1 3 3)) {false, true} (0 - 10) ∧
      true ∈ OrderOfDecision (con (lev 10 7 1 3 3)) id {false, true} compt (0 - 10) ∧
      false ∉ OrderOfDecision (con (lev 10 7 1 3 3)) id {false, true} compt (0 - 10) := by
  have L := banLaws (L := 10) (p := 7) (q := 1) (r := 3) (u := 3) (Or.inr (by norm_num))
  have hu : ∑ c, lev 10 7 1 3 3 false c < ∑ c, lev 10 7 1 3 3 true c := by norm_num [lev, Fin.sum_univ_five]
  have hF := ban_fails compt hu.le
  have hmin : ∀ i ∈ ({0, 1} : Finset (Fin 5)), lev 10 7 1 3 3 false 0 ≤ lev 10 7 1 3 3 false i := fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | norm_num [lev]
  have e : min (lev 10 7 1 3 3 false 0) (0 - 10) = 0 - 10 := by norm_num [lev]
  refine ⟨⟨not_superior L, not_superior_of_total hu⟩, e ▸ sustainable L (j := 0) (by decide) hmin, ?_, fun h => ?_⟩
  · rw [Set.pair_comm]; exact kept_of_freedom (free_passes compt) hF
  · rcases (ban_beside_iff_guarantee L hF (free_passes compt) (j := 0) (by decide) hmin e.symm).1 h with hs | ⟨i, hi, hc⟩
    · have := ((superiorP_iff L.suf).1 hs).1.mean
      norm_num [lev, short] at this
    · fin_cases i <;> first | exact absurd hi (by decide) | (norm_num [lev] at hc)

theorem ban_alone_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) (hc : ∀ s, compt s 0) :
    (¬ (con (lev 5 3 3 6 1)).Superior true false ∧ ¬ (con (lev 5 3 3 6 1)).Superior false true) ∧
      ¬ FreedomTest (con (lev 5 3 3 6 1)) compt false ∧
      OrderOfDecision (con (lev 5 3 3 6 1)) id {true, false} compt t = {true} := by
  have L := freeLaws (L := 5) (p := 3) (q := 3) (r := 6) (u := 1) (Or.inr (by norm_num))
  have hu : ∑ c, lev 5 3 3 6 1 true c < ∑ c, lev 5 3 3 6 1 false c := by norm_num [lev, Fin.sum_univ_five]
  suffices hF : ¬ FreedomTest (con (lev 5 3 3 6 1)) compt false from
    ⟨⟨not_superior_of_total hu, not_superior L⟩, hF, higher_alone L (free_passes compt) hF⟩
  intro hF
  obtain ⟨T, hT⟩ := (hF (0 : Fin 5) () not_free_false true (Set.mem_univ _) lift).exists
  rw [total, SmallTable.valueP_eq] at hT
  have e : ∀ s c, judged (con (lev 5 3 3 6 1)) compt false true (0 : Fin 5) s c = (![6 - 5, 3 - 5, 0 - 5, 0 - 5, 0 - 5] :
      Fin 5 → ℝ) c := fun s c => by
    unfold judged
    split_ifs with h
    · rw [h.1]; show max (lev 5 3 3 6 1 true 0) (lev 5 3 3 6 1 false 0) = _; norm_num [lev]
    · have h0 : c ≠ (0 : Fin 5) := fun e => h ⟨e, hc s⟩
      show lev 5 3 3 6 1 true c = _
      fin_cases c <;> simp [lev] at h0 ⊢
  simp only [e] at hT
  norm_num [lev, Fin.sum_univ_five] at hT

theorem against_ban_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop)
    (A : (Fin 3 → Fin 5 → ℝ) → Fin 3 → Fin 5 → ℝ) :
    true ∈ OrderOfDecision (con (lev 5 6 1 3 3)) A {true, false} compt t :=
  kept_against_ban free_true not_free_false lift (Set.mem_univ _) (Filter.Eventually.of_forall fun T => by
    rw [total, total]; norm_num [lev, Fin.sum_univ_five])

end Example

end Lex.AlwaysKept
