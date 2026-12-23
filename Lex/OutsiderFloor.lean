import Lex.FiniteLots
import Lex.CrossingLottery
import Lex.MenuModels
import Lex.Sustainable
import Lex.SmallTable

namespace Lex.OutsiderFloor

open AlikeReading (RightsTestR)
open Contract Finset FiniteLots Sustainable

variable {W : World} {C : Contract W} {S : Set C.Law} {m : C.Law → ℝ} {M t : ℝ}

structure Lows (C : Contract W) (S : Set C.Law) (m : C.Law → ℝ) (M : ℝ) : Prop where
  changed : ∀ l ∈ S, ∃ s b, C.welfare l s b = m l
  alike : ∀ l ∈ S, ∃ s b, C.welfare l s b = M
  low : ∀ l ∈ S, ∀ s b, min (m l) M ≤ C.welfare l s b

section Floors

variable (H : Lows C S m M)
include H

theorem floor_iff {l : C.Law} (hl : l ∈ S) : Floor C t l ↔ t ≤ min (m l) M := by
  constructor
  · intro h
    obtain ⟨s, b, h1⟩ := H.changed l hl
    obtain ⟨s', b', h2⟩ := H.alike l hl
    exact le_min (h1 ▸ h s b) (h2 ▸ h s' b')
  · exact fun h s b => h.trans (H.low l hl s b)

theorem sustainable {l₀ : C.Law} (h₀ : l₀ ∈ S) (hmax : ∀ l ∈ S, m l ≤ m l₀) : SustainableOn C S (min (m l₀) M) :=
  ⟨⟨l₀, h₀, (floor_iff H h₀).2 le_rfl⟩, fun l hl _ h =>
    ((floor_iff H hl).1 h).trans (min_le_min_right M (hmax l hl))⟩

theorem meets_iff {l₀ l : C.Law} (hl : l ∈ S) : Floor C (min (m l₀) M) l ↔ min (m l₀) M ≤ m l := by
  rw [floor_iff H hl, le_min_iff]; exact and_iff_left (min_le_right _ _)

theorem idle_of_above {l l' : C.Law} (hl : l ∈ S) (hl' : l' ∈ S) (h : M ≤ m l) (h' : M ≤ m l') :
    Floor C t l ↔ Floor C t l' := by
  rw [floor_iff H hl, floor_iff H hl', min_eq_right h, min_eq_right h']

theorem separates {l l' : C.Law} (hl : l ∈ S) (hl' : l' ∈ S) (h : m l' < m l) (h' : m l' < M) :
    Floor C (min (m l) M) l ∧ ¬ Floor C (min (m l) M) l' :=
  ⟨(floor_iff H hl).2 le_rfl, fun hc => absurd ((meets_iff H hl').1 hc) (not_le.2 (lt_min h h'))⟩

theorem kept_iff {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop} {l₀ : C.Law}
    (h₀ : l₀ ∈ S) (hs : ∀ a ∈ S, ∀ b ∈ S, (SufferingTest C A S a ↔ SufferingTest C A S b))
    (hf : ∀ a ∈ S, ∀ b ∈ S, (FreedomTest C compt a ↔ FreedomTest C compt b))
    (hr : ∀ a ∈ S, ∀ b ∈ S, (RightsTestR C A a ↔ RightsTestR C A b)) {l : C.Law} (hl : l ∈ S) :
    l ∈ OrderOfDecision C A S compt (min (m l₀) M) ↔ min (m l₀) M ≤ m l := by
  rw [MenuModels.menu_floor_only hs hf hr, ← meets_iff H hl]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact absurd ((floor_iff H h₀).2 le_rfl) (h l₀ h₀)
  · exact fun h => ⟨hl, Or.inl h⟩

end Floors

section Unit

variable {p q G : ℝ} {k : ℕ} {s : ℝ → ℝ}

noncomputable def perLineage (G : ℝ) (k : ℕ) : Fin 2 → ℝ := ![G / 2, G / (2 * k)]

noncomputable def perBeing (G : ℝ) (k : ℕ) : Fin 2 → ℝ := ![G / (k + 1), G / (k + 1)]

theorem order_of_shares (hG : 0 < G) (hk : 2 ≤ k) : G / (2 * k) < G / (k + 1) ∧ G / (k + 1) < G / 2 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · exact div_lt_div_of_pos_left hG (by linarith) (by linarith)
  · exact div_lt_div_of_pos_left hG (by norm_num) (by linarith)

theorem lineage_spares_iff (hp : 0 < p) (hq : 0 < q) (hG : 0 < G) (hk : 2 ≤ k) (hs : Antitone s) :
    Sup univ ![p, q] (fun i => -s (perLineage G k i)) (fun i => -s (perBeing G k i)) ↔
      s (G / (2 * k)) ≤ s (G / (k + 1)) ∧ s (G / 2) < s (G / (k + 1)) := by
  obtain ⟨h1, h2⟩ := order_of_shares hG hk
  have hi : s (G / 2) ≤ s (G / (k + 1)) := hs h2.le
  constructor
  · intro h
    have hw := weak_iff_caps.1 h.1 (-s (G / (k + 1)))
    simp only [Fin.sum_univ_two, perLineage, perBeing, Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at hw
    rw [min_eq_right (neg_le_neg hi)] at hw
    have hc : s (G / (2 * k)) ≤ s (G / (k + 1)) := by
      by_contra hc
      have hc := not_le.1 hc
      rw [min_eq_left (neg_le_neg hc.le)] at hw
      nlinarith [mul_pos hq (sub_pos.2 hc)]
    refine ⟨hc, lt_of_le_of_ne hi fun he => ?_⟩
    have he' : s (G / (2 * k)) = s (G / (k + 1)) := le_antisymm hc (hs h1.le)
    refine not_sup_of_same (fun i _ _ => ?_) h
    fin_cases i
    · show -s (G / 2) = -s (G / (k + 1)); rw [he]
    · show -s (G / (2 * k)) = -s (G / (k + 1)); rw [he']
  · rintro ⟨h3, h4⟩
    refine sup_of_le (fun i _ => ?_) (fun i _ => ?_) (mem_univ 0) (by simpa using hp) ?_
    · fin_cases i <;> simp <;> linarith
    · fin_cases i
      · exact neg_le_neg h4.le
      · exact neg_le_neg h3
    · exact neg_lt_neg h4

variable {lB lL : C.Law} {compt : C.State → W.Being → Prop}

structure Units (C : Contract W) (lB lL : C.Law) (G : ℝ) (k : ℕ) (M : ℝ) : Prop where
  pos : 0 < G
  copies : 2 ≤ k
  floorB : ∀ t, Floor C t lB ↔ t ≤ min (G / (k + 1)) M
  floorL : ∀ t, Floor C t lL ↔ t ≤ min (G / (2 * k)) M
  freeB : ∀ x y, C.free lB x y
  freeL : ∀ x y, C.free lL x y
  rights : RightsTest C lB ↔ RightsTest C lL
  splitB : ¬ C.Prefers lB lL
  splitL : ¬ C.Prefers lL lB

theorem unit_above (H : Units C lB lL G k M) (hM : G / (2 * k) < M) (ht : t = min (G / (k + 1)) M) :
    (¬ SuperiorP C (negS C lL) (negS C lB) → OrderOfDecision C id {lB, lL} compt t = {lB}) ∧
      (SuperiorP C (negS C lL) (negS C lB) → OrderOfDecision C id {lB, lL} compt t = {lB, lL}) := by
  have h1 := (order_of_shares H.pos H.copies).1
  have fB : Floor C t lB := (H.floorB t).2 ht.le
  have fL : ¬ Floor C t lL := fun h => by
    have := ((H.floorL t).1 h).trans (min_le_left _ _)
    rw [ht] at this
    exact absurd this (not_le.2 (lt_min h1 hM))
  obtain ⟨a, b, c⟩ := CrossingLottery.plain_lottery (compt := compt) (t := t) H.freeB H.freeL H.rights
  refine ⟨fun hn => ?_, fun hs => (b hs H.splitB).2 fB fL⟩
  by_cases hs : SuperiorP C (negS C lB) (negS C lL)
  · exact (a hs H.splitL).1 (Or.inl fB)
  · exact (c hs hn).2.1 fB fL

theorem unit_below (H : Units C lB lL G k M) (hM : M ≤ G / (2 * k)) :
    (SuperiorP C (negS C lB) (negS C lL) → OrderOfDecision C id {lB, lL} compt t = {lB}) ∧
    (SuperiorP C (negS C lL) (negS C lB) → OrderOfDecision C id {lB, lL} compt t = {lL}) ∧
    (¬ SuperiorP C (negS C lB) (negS C lL) → ¬ SuperiorP C (negS C lL) (negS C lB) →
      OrderOfDecision C id {lB, lL} compt t = {lB, lL}) := by
  have h1 := (order_of_shares H.pos H.copies).1
  have hf : Floor C t lB ↔ Floor C t lL := by
    rw [H.floorB, H.floorL, min_eq_right hM, min_eq_right (hM.trans h1.le)]
  obtain ⟨a, b, c⟩ := CrossingLottery.plain_lottery (compt := compt) (t := t) H.freeB H.freeL H.rights
  refine ⟨fun hs => (a hs H.splitL).1 ?_, fun hs => (b hs H.splitB).1 ?_, fun h h' => (c h h').1 hf⟩
  · by_cases h : Floor C t lB
    · exact Or.inl h
    · exact Or.inr fun h' => h (hf.2 h')
  · by_cases h : Floor C t lL
    · exact Or.inl h
    · exact Or.inr fun h' => h (hf.1 h')

end Unit

namespace Example

open Checks.TwoOffices (world)

noncomputable def short (x : ℝ) : ℝ := min 1 (max (3 - x) 0)

theorem lineage_spares {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Sup univ ![p, q] (fun i => -short (perLineage 6 2 i)) (fun i => -short (perBeing 6 2 i)) := by
  refine (lineage_spares_iff hp hq (by norm_num) le_rfl fun x y h => ?_).2 ⟨?_, ?_⟩
  · exact min_le_min_left _ (max_le_max_right _ (by linarith))
  · norm_num [short]
  · norm_num [short]

noncomputable def wP (l : Fin 3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then ![2, 3 / 2, 1] l else if b = 1 then ![4, 5, 6] l else 0

noncomputable abbrev cP : Contract world := SmallTable.mk wP

theorem not_sup {l l' : Fin 3} (h : l ≠ l') : ¬ cP.Superior l l' := by
  have hval : ∀ φ : ℝ → ℝ, ∀ l : Fin 3, cP.value 0 φ l = 3 * φ (![2, 3 / 2, 1] l) + 3 * φ (![4, 5, 6] l) + 9 * φ 0 := by
    intro φ l
    rw [SmallTable.value_eq]
    simp [Fin.sum_univ_five, wP]; ring
  have hall : ∀ T φ (l : Fin 3), cP.value T φ l = cP.value 0 φ l := fun T φ l => by
    rw [SmallTable.value_eq, SmallTable.value_eq]
  intro hs
  have key : ∀ φ, Chooser φ → cP.value 0 φ l' ≤ cP.value 0 φ l := fun φ hφ => by
    obtain ⟨T, hT⟩ := (Contract.Prefers.apply hs.1 φ hφ).exists
    rwa [hall T φ l, hall T φ l'] at hT
  have h1 := key id chooser_id
  have h2 := key _ (chooser_min 2)
  rw [hval, hval] at h1 h2
  fin_cases l <;> fin_cases l' <;> try exact h rfl
  all_goals first | (norm_num at h1; done) | norm_num [min_def] at h2

theorem all_kept : (∀ l, cP.JustifiedWithin Set.univ l) ∧ SustainableLevel cP 0 ∧
    OrderOfDecision cP id Set.univ (fun _ _ => True) 0 = Set.univ := by
  have H : Lows cP Set.univ (fun l => (![2, 3 / 2, 1] : Fin 3 → ℝ) l) 0 := by
    refine ⟨fun l _ => ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩, fun l _ => ⟨(0 : Fin 3), (2 : Fin 5), ?_⟩, fun l _ s b => ?_⟩
    · show wP l 0 0 = _; simp [wP]
    · show wP l 0 2 = _; simp [wP]
    · refine (min_le_right _ _).trans ?_
      show 0 ≤ wP l s b
      unfold wP
      revert l; intro l; split_ifs <;> fin_cases l <;> norm_num
  have h2 : min ((![2, 3 / 2, 1] : Fin 3 → ℝ) 0) 0 = 0 := by norm_num
  have hpos : ∀ l s b, 0 ≤ wP l s b := fun l s b => by
    unfold wP; split_ifs <;> fin_cases l <;> norm_num
  have hS : ∀ a, SufferingTest cP id Set.univ a := fun a l' _ hsup => by
    rw [SmallTable.negS_zero (hpos a), SmallTable.negS_zero (hpos l')] at hsup
    exact absurd hsup (fun h => CrossingLottery.superiorP_asymm h h)
  refine ⟨fun l => ⟨Set.mem_univ _, Set.mem_univ _, fun l' _ _ hs => ?_⟩, ?_, Set.eq_univ_of_forall fun l => ?_⟩
  · by_cases h : l' = l
    · rw [h] at hs; exact superior_irrefl _ hs
    · exact not_sup h hs
  · have := sustainable H (l₀ := (0 : Fin 3)) (Set.mem_univ _) fun l _ => by
      revert l; intro l; fin_cases l <;> norm_num
    rwa [h2] at this
  · have := kept_iff (A := id) (compt := fun _ _ => True) H (l₀ := (0 : Fin 3)) (l := l) (Set.mem_univ _)
      (fun a _ b _ => iff_of_true (hS a) (hS b))
      (fun a _ b _ => iff_of_true (freedomTest_of_free cP fun _ _ => trivial) (freedomTest_of_free cP fun _ _ => trivial))
      (fun a _ b _ => iff_of_true (SmallTable.rights a) (SmallTable.rights b)) (Set.mem_univ _)
    rw [h2] at this
    refine this.2 ?_
    revert l; intro l _; fin_cases l <;> norm_num

end Example

end Lex.OutsiderFloor
