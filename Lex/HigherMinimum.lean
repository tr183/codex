import Lex.FiniteLots
import Lex.CrossingLottery
import Lex.Sustainable

namespace Lex.HigherMinimum

open Finset Contract FiniteLots

section Tables

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {s : ℝ → ℝ}

structure Higher (P : Finset ι) (w x y : ι → ℝ) : Prop where
  pos : ∀ i ∈ P, 0 < w i
  low : ∃ i ∈ P, ∀ j ∈ P, y i < x j

theorem of_losers_above (hw : ∀ i ∈ P, 0 < w i) (hne : ∀ i ∈ P, x i ≠ y i) (hg : ∃ i ∈ P, y i < x i)
    (h : ∀ i ∈ P, ∀ j ∈ P, y i < x i → x j < y j → x i ≤ x j) : Higher P w x y := by
  classical
  obtain ⟨g, hg, hg'⟩ := hg
  obtain ⟨i, hi, hmin⟩ := (P.filter fun i => y i < x i).exists_min_image y ⟨g, mem_filter.2 ⟨hg, hg'⟩⟩
  obtain ⟨hiP, hix⟩ := mem_filter.1 hi
  refine ⟨hw, i, hiP, fun j hj => ?_⟩
  rcases lt_or_gt_of_ne (hne j hj) with hlt | hlt
  · exact hix.trans_le (h i hiP j hj hix hlt)
  · exact (hmin j (mem_filter.2 ⟨hj, hlt⟩)).trans_lt hlt

variable (H : Higher P w x y)
include H

theorem Higher.not_weak : ¬ Weak P w y x := by
  obtain ⟨i, hi, hlow⟩ := H.low
  obtain ⟨j, hj, hmin⟩ := P.exists_min_image x ⟨i, hi⟩
  intro h
  refine absurd (weak_iff_caps.1 h (x j)) (not_le.2 (sum_lt_sum (fun c hc => ?_) ⟨i, hi, ?_⟩))
  · rw [min_eq_right (hmin c hc)]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (H.pos c hc).le
  · rw [min_eq_right (hmin i hi)]
    exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (hlow j hj)) (H.pos i hi)

theorem Higher.not_sup : ¬ Sup P w y x := fun h => H.not_weak h.1

theorem Higher.suffering_not_sup (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s) (hst : ∀ x y, x < y → 0 < s x → s y < s x) :
    ¬ Sup P w (fun i => -s (y i)) (fun i => -s (x i)) := by
  obtain ⟨i, hi, hlow⟩ := H.low
  obtain ⟨j, hj, hmin⟩ := P.exists_min_image x ⟨i, hi⟩
  intro h
  rcases eq_or_lt_of_le (hs0 (y i)) with h0 | h0
  · have hz : ∀ c ∈ P, s (x c) = 0 := fun c hc => le_antisymm (h0 ▸ hsa (hlow c hc).le) (hs0 _)
    obtain ⟨φ, hφ, hlt⟩ := h.2
    refine absurd hlt (not_lt.2 (sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hφ.1 ?_) (H.pos c hc).le))
    show -s (y c) ≤ -s (x c)
    rw [hz c hc]; exact neg_le_neg (hs0 _)
  · refine absurd (weak_iff_caps.1 h.1 (-s (x j))) (not_le.2 (sum_lt_sum (fun c hc => ?_) ⟨i, hi, ?_⟩))
    · rw [min_eq_right (neg_le_neg (hsa (hmin c hc)))]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (H.pos c hc).le
    · rw [min_eq_right (neg_le_neg (hsa (hmin i hi)))]
      exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (neg_lt_neg (hst _ _ (hlow j hj) h0))) (H.pos i hi)

theorem Higher.suffering_sup (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s) (hst : ∀ x y, x < y → 0 < s x → s y < s x)
    (hsafe : ∀ i ∈ P, x i < y i → s (x i) = 0) (hd : ∃ i ∈ P, (∀ j ∈ P, y i < x j) ∧ 0 < s (y i)) :
    Sup P w (fun i => -s (x i)) (fun i => -s (y i)) := by
  obtain ⟨i, hi, hlow, hpos⟩ := hd
  refine sup_of_le (fun c hc => (H.pos c hc).le) (fun c hc => neg_le_neg ?_) hi (H.pos i hi)
    (neg_lt_neg (hst _ _ (hlow i hi) hpos))
  rcases lt_or_ge (x c) (y c) with h | h
  · rw [hsafe c hc h]; exact hs0 _
  · exact hsa h

end Tables

section InContract

variable {W : World} {C : Contract W} {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {s : ℝ → ℝ} {a b : C.Law} {M t : ℝ}
  {compt : C.State → W.Being → Prop}

structure Laws (C : Contract W) (a b : C.Law) (P : Finset ι) (w x y : ι → ℝ) (s : ℝ → ℝ) (M : ℝ) : Prop
    extends Higher P w x y where
  gives : OnLots C (C.welfare a) (C.welfare b) P w x y
  suf : OnLots C (negS C a) (negS C b) P w (fun i => -s (x i)) (fun i => -s (y i))
  s0 : ∀ x, 0 ≤ s x
  anti : Antitone s
  strict : ∀ x y, x < y → 0 < s x → s y < s x
  freeA : ∀ p z, C.free a p z
  freeB : ∀ p z, C.free b p z
  rights : RightsTest C a ↔ RightsTest C b
  floorA : ∀ t, Floor C t a ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ x i
  floorB : ∀ t, Floor C t b ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ y i

variable (L : Laws C a b P w x y s M)
include L

theorem not_superior : ¬ C.Superior b a := fun h => L.not_sup ((superior_iff L.gives.symm).1 h)

theorem not_prefers : ¬ PrefersP C (C.welfare b) (C.welfare a) := fun h => L.not_weak ((prefersP_iff L.gives.symm).1 h)

theorem suffering_not_superior : ¬ SuperiorP C (negS C b) (negS C a) := fun h =>
  L.suffering_not_sup L.s0 L.anti L.strict ((superiorP_iff L.suf.symm).1 h)

theorem floor_up (h : Floor C t b) : Floor C t a := by
  obtain ⟨i, hi, hlow⟩ := L.low
  obtain ⟨h1, h2⟩ := (L.floorB t).1 h
  exact (L.floorA t).2 ⟨h1, fun j hj => (h2 i hi).trans (hlow j hj).le⟩

theorem kept : a ∈ OrderOfDecision C id {a, b} compt t ∧
    (b ∈ OrderOfDecision C id {a, b} compt t ↔
      ¬ SuperiorP C (negS C a) (negS C b) ∧ (Floor C t a → Floor C t b)) := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_not (suffering_not_superior L)
  have fa : FreedomTest C compt a := freedomTest_of_free C L.freeA
  have fb : FreedomTest C compt b := freedomTest_of_free C L.freeB
  have hall : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P b → P a := by
    intro P hP h
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact L.rights.2 h
    · exact floor_up L h
  refine ⟨⟨Or.inl rfl, ?_⟩, ?_, ?_⟩
  · rintro l (rfl | hl) ⟨h1, P, hP, h2, h3⟩
    · exact h3 h2
    · rw [Set.mem_singleton_iff.1 hl] at h2; exact h3 (hall P hP h2)
  · rintro ⟨-, hn⟩
    have hd := hn a (Or.inl rfl)
    refine ⟨fun hs => hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa,
      OrdinalSuffering.suff_fail_sup hs (not_prefers L)⟩, fun h => ?_⟩
    by_contra hc
    exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h, hc⟩
  · rintro ⟨h1, h2⟩
    have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
    have sb : SufferingTest C id {a, b} b := by rw [hS]; exact OrdinalSuffering.suff_pass_not h1
    refine ⟨Or.inr rfl, ?_⟩
    rintro l (rfl | hl) ⟨-, P, hP, h3, h4⟩
    · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact h4 sb
      · exact h4 fb
      · exact h4 (L.rights.1 h3)
      · exact h4 (h2 h3)
    · rw [Set.mem_singleton_iff.1 hl] at h3; exact h4 h3

theorem higher_kept : a ∈ OrderOfDecision C id {a, b} compt t := (kept L).1

theorem lower_kept_iff : b ∈ OrderOfDecision C id {a, b} compt t ↔
    ¬ SuperiorP C (negS C a) (negS C b) ∧ (Floor C t a → Floor C t b) := (kept L).2

theorem sustainable {j : ι} (hj : j ∈ P) (hmin : ∀ i ∈ P, x j ≤ x i) :
    Sustainable.SustainableOn C {a, b} (min (x j) M) := by
  have ha : Floor C (min (x j) M) a := (L.floorA _).2 ⟨min_le_right _ _, fun i hi => (min_le_left _ _).trans (hmin i hi)⟩
  refine ⟨⟨a, Or.inl rfl, ha⟩, ?_⟩
  have key : ∀ t', Floor C t' a → t' ≤ min (x j) M := fun t' h => by
    obtain ⟨h1, h2⟩ := (L.floorA t').1 h; exact le_min (h2 j hj) h1
  rintro l (rfl | hl) t' h
  · exact key t' h
  · rw [Set.mem_singleton_iff.1 hl] at h; exact key t' (floor_up L h)

theorem lower_kept_iff_sustainable {j : ι} (hj : j ∈ P) (hmin : ∀ i ∈ P, x j ≤ x i) (ht : t = min (x j) M) :
    b ∈ OrderOfDecision C id {a, b} compt t ↔ ¬ SuperiorP C (negS C a) (negS C b) ∧ ∀ i ∈ P, M ≤ y i := by
  rw [lower_kept_iff L]
  refine and_congr_right fun _ => ?_
  have ha : Floor C t a := by
    rw [ht]; exact (L.floorA _).2 ⟨min_le_right _ _, fun i hi => (min_le_left _ _).trans (hmin i hi)⟩
  obtain ⟨i, hi, hlow⟩ := L.low
  constructor
  · intro h
    obtain ⟨-, h2⟩ := (L.floorB t).1 (h ha)
    have hM : M ≤ x j := by
      by_contra hc
      have := h2 i hi
      rw [ht, min_eq_left (not_le.1 hc).le] at this
      exact absurd (hlow j hj) (not_lt.2 this)
    rw [ht, min_eq_right hM] at h2; exact h2
  · intro h _
    have : t ≤ M := ht.le.trans (min_le_right _ _)
    exact (L.floorB t).2 ⟨this, fun i hi => this.trans (h i hi)⟩

theorem alone_of_safe (hsafe : ∀ i ∈ P, x i < y i → s (x i) = 0) (hd : ∃ i ∈ P, (∀ j ∈ P, y i < x j) ∧ 0 < s (y i)) :
    OrderOfDecision C id {a, b} compt t = {a} := by
  have hs : SuperiorP C (negS C a) (negS C b) :=
    (superiorP_iff L.suf).2 (L.suffering_sup L.s0 L.anti L.strict hsafe hd)
  ext l
  constructor
  · intro h
    rcases h.1 with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff.1 hl] at h
      exact absurd hs ((lower_kept_iff L).1 h).1
  · intro h; rw [Set.mem_singleton_iff.1 h]; exact higher_kept L

end InContract

namespace Example

open Checks.TwoOffices (world)

noncomputable def short (x : ℝ) : ℝ := max (-x) 0

theorem short_nonneg (x : ℝ) : 0 ≤ short x := le_max_right _ _
theorem short_anti : Antitone short := fun _ _ h => max_le_max_right 0 (neg_le_neg h)
theorem short_strict (x y : ℝ) (h : x < y) (h0 : 0 < short x) : short y < short x := by
  unfold short at *
  rcases lt_max_iff.1 h0 with h1 | h1
  · rw [max_eq_left h1.le]; exact max_lt (neg_lt_neg h) h1
  · exact absurd h1 (lt_irrefl _)

variable {Law : Type} {free : Law → Fin 5 → Prop}

abbrev tab (X : Law → Fin 5 → ℝ) (l : Law) (_ : Fin 3) (b : Fin 5) : ℝ := X l b

theorem lots {w : Law → Fin 3 → Fin 5 → ℝ} {u v : Fin 3 → Fin 5 → ℝ} {x y : Fin 5 → ℝ} (P : Finset (Fin 5))
    (hu : ∀ s b, u s b = x b) (hv : ∀ s b, v s b = y b) (ho : ∀ b, b ∉ P → x b = y b) :
    OnLots (SmallTable.mk w free) u v P (fun _ => 3) x y := by
  have key : ∀ (z : Fin 3 → Fin 5 → ℝ) (m : Fin 5 → ℝ), (∀ s b, z s b = m b) → ∀ T φ,
      valueP (SmallTable.mk w free) T φ z = 1 * ∑ i ∈ P, 3 * φ (m i) + ∑ i ∈ Pᶜ, 3 * φ (m i) := by
    intro z m hz T φ
    rw [SmallTable.valueP_eq, one_mul, Finset.sum_add_sum_compl]
    simp only [hz, Fin.sum_univ_three]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun _ => 1, fun _ φ => ∑ i ∈ Pᶜ, 3 * φ (y i), Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ =>
    ⟨?_, key v y hv T φ⟩⟩⟩
  rw [key u x hu T φ]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ho i (Finset.mem_compl.1 hi)]

theorem laws {X : Law → Fin 5 → ℝ} {a b : Law} {P : Finset (Fin 5)} {M : ℝ} (hlow : ∃ i ∈ P, ∀ j ∈ P, X b i < X a j)
    (ho : ∀ c, c ∉ P → X a c = M ∧ X b c = M) (hout : ∃ c, c ∉ P) :
    Laws (SmallTable.mk (tab X)) a b P (fun _ => 3) (X a) (X b) short M := by
  have hf : ∀ l, (∀ c, c ∉ P → X l c = M) → ∀ t, Floor (SmallTable.mk (tab X)) t l ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ X l i := by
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
    fun _ _ => trivial, fun _ _ => trivial, iff_of_true (SmallTable.rights _) (SmallTable.rights _),
    hf a fun c hc => (ho c hc).1, hf b fun c hc => (ho c hc).2⟩
  · rw [(ho c hc).1, (ho c hc).2]
  · show -short (X a c) = -short (X b c); rw [(ho c hc).1, (ho c hc).2]

noncomputable def Xc : Bool → Fin 5 → ℝ
  | true => ![3 - 5, 7 / 2 - 5, 1 - 5, 1 - 5, 1 - 5]
  | false => ![2 - 5, 6 - 5, 1 - 5, 1 - 5, 1 - 5]

noncomputable abbrev cC : Contract world := SmallTable.mk (tab Xc)

theorem lc : Laws cC true false {0, 1} (fun _ => 3) (Xc true) (Xc false) short (1 - 5) := by
  refine laws ⟨0, by decide, fun j hj => ?_⟩ (fun c hc => ?_) ⟨2, by decide⟩
  · fin_cases j <;> first | exact absurd hj (by decide) | norm_num [Xc]
  · fin_cases c <;> simp [Xc] at hc ⊢

theorem credit_beside : (∀ l, cC.JustifiedWithin Set.univ l) ∧ Sustainable.SustainableOn cC {true, false} (1 - 5) ∧
    OrderOfDecision cC id {true, false} (fun _ _ => True) (1 - 5) = {true, false} := by
  have hS : ¬ SuperiorP cC (negS cC true) (negS cC false) := by
    intro h
    have := ((superiorP_iff lc.suf).1 h).1.mean
    norm_num [Xc, short] at this
  have hW : ¬ cC.Superior true false := by
    intro h
    have := ((superior_iff lc.gives).1 h).1.mean
    norm_num [Xc] at this
  have hs := sustainable lc (j := 0) (by decide) fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xc]
  have e : min (Xc true 0) (1 - 5) = 1 - 5 := by norm_num [Xc]
  rw [e] at hs
  refine ⟨fun l => ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ h => ?_⟩, hs, Set.Subset.antisymm (fun _ h => h.1) ?_⟩
  · cases l <;> cases l'
    · exact superior_irrefl _ h
    · exact hW h
    · exact not_superior lc h
    · exact superior_irrefl _ h
  · rintro l (rfl | hl)
    · exact higher_kept lc
    · rw [Set.mem_singleton_iff.1 hl]
      refine (lower_kept_iff_sustainable lc (j := 0) (by decide) (fun i hi => ?_) e.symm).2 ⟨hS, fun i hi => ?_⟩
      · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xc]
      · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xc]

noncomputable def Xu : Bool → Fin 5 → ℝ
  | true => ![3 - 5, 3 - 5, 3 - 5, 1 - 5, 1 - 5]
  | false => ![2 - 5, 18 / 5 - 5, 18 / 5 - 5, 1 - 5, 1 - 5]

noncomputable abbrev cU : Contract world := SmallTable.mk (tab Xu)

theorem lu : Laws cU true false {0, 1, 2} (fun _ => 3) (Xu true) (Xu false) short (1 - 5) := by
  refine laws ⟨0, by decide, fun j hj => ?_⟩ (fun c hc => ?_) ⟨3, by decide⟩
  · fin_cases j <;> first | exact absurd hj (by decide) | norm_num [Xu]
  · fin_cases c <;> simp [Xu] at hc ⊢

theorem claimed_beside : (∀ l, cU.JustifiedWithin Set.univ l) ∧ Sustainable.SustainableOn cU {true, false} (1 - 5) ∧
    OrderOfDecision cU id {true, false} (fun _ _ => True) (1 - 5) = {true, false} := by
  have hS : ¬ SuperiorP cU (negS cU true) (negS cU false) := by
    intro h
    have := ((superiorP_iff lu.suf).1 h).1.mean
    norm_num [Xu, short, Finset.sum_insert] at this
  have hW : ¬ cU.Superior true false := by
    intro h
    have := ((superior_iff lu.gives).1 h).1.mean
    norm_num [Xu, Finset.sum_insert] at this
  have hs := sustainable lu (j := 0) (by decide) fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xu]
  have e : min (Xu true 0) (1 - 5) = 1 - 5 := by norm_num [Xu]
  rw [e] at hs
  refine ⟨fun l => ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ h => ?_⟩, hs, Set.Subset.antisymm (fun _ h => h.1) ?_⟩
  · cases l <;> cases l'
    · exact superior_irrefl _ h
    · exact hW h
    · exact not_superior lu h
    · exact superior_irrefl _ h
  · rintro l (rfl | hl)
    · exact higher_kept lu
    · rw [Set.mem_singleton_iff.1 hl]
      refine (lower_kept_iff_sustainable lu (j := 0) (by decide) (fun i hi => ?_) e.symm).2 ⟨hS, fun i hi => ?_⟩
      · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xu]
      · fin_cases i <;> first | exact absurd hi (by decide) | norm_num [Xu]

noncomputable def Xd : Bool → Fin 5 → ℝ
  | true => ![4 - 7 / 2, 2 - 7 / 2, 4 - 7 / 2, 4 - 7 / 2, 4 - 7 / 2]
  | false => ![5 / 2 - 7 / 2, 3 - 7 / 2, 4 - 7 / 2, 4 - 7 / 2, 4 - 7 / 2]

noncomputable abbrev cD : Contract world := SmallTable.mk (tab Xd)

theorem premise_needed : (∀ l, cD.JustifiedWithin Set.univ l) ∧ Sustainable.SustainableOn cD {false, true} (-1) ∧
    OrderOfDecision cD id {false, true} (fun _ _ => True) (-1) = {false} := by
  have hg : OnLots cD (cD.welfare false) (cD.welfare true) {0, 1} (fun _ => 3) (Xd false) (Xd true) :=
    lots {0, 1} (fun _ _ => rfl) (fun _ _ => rfl) fun c hc => by fin_cases c <;> simp [Xd] at hc ⊢
  have hn : OnLots cD (negS cD false) (negS cD true) {0, 1} (fun _ => 3) (fun i => -short (Xd false i))
      (fun i => -short (Xd true i)) :=
    lots {0, 1} (fun _ _ => rfl) (fun _ _ => rfl) fun c hc => by fin_cases c <;> simp [Xd] at hc ⊢
  have h1 : ¬ PrefersP cD (cD.welfare false) (cD.welfare true) := by
    intro h
    have := ((prefersP_iff hg).1 h).mean
    norm_num [Xd] at this
  have h2 : ¬ PrefersP cD (cD.welfare true) (cD.welfare false) := by
    intro h
    have := weak_iff_caps.1 ((prefersP_iff hg.symm).1 h) (-1)
    norm_num [Xd, min_def] at this
  have hsup : SuperiorP cD (negS cD false) (negS cD true) := by
    refine (superiorP_iff hn).2 (sup_iff_caps.2 ⟨fun k => ?_, -1, ?_⟩)
    · have e1 : short (Xd false 0) = 1 := by norm_num [Xd, short]
      have e2 : short (Xd false 1) = 1 / 2 := by norm_num [Xd, short]
      have e3 : short (Xd true 0) = 0 := by norm_num [Xd, short]
      have e4 : short (Xd true 1) = 3 / 2 := by norm_num [Xd, short]
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), e1, e2, e3, e4]
      norm_num only [min_def]
      split_ifs <;> linarith
    · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [Xd, short]
  have ff : Floor cD (-1) false := fun s b => by
    show -1 ≤ Xd false b; fin_cases b <;> norm_num [Xd]
  refine ⟨fun l => ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ h => ?_⟩, ⟨⟨false, Or.inl rfl, ff⟩, ?_⟩,
    (OrdinalSuffering.plain_sup (fun _ _ => trivial) (iff_of_true (SmallTable.rights _) (SmallTable.rights _)) hsup
      h2).1 (Or.inl ff)⟩
  · cases l <;> cases l'
    · exact superior_irrefl _ h
    · exact h2 h.1
    · exact h1 h.1
    · exact superior_irrefl _ h
  · rintro l (rfl | hl) t' h
    · have : t' ≤ Xd false 0 := h (0 : Fin 3) (0 : Fin 5)
      norm_num [Xd] at this; exact this
    · rw [Set.mem_singleton_iff.1 hl] at h
      have : t' ≤ Xd true 1 := h (0 : Fin 3) (1 : Fin 5)
      norm_num [Xd] at this; linarith

end Example

end Lex.HigherMinimum
