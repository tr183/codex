import Lex.CoreAPG
import Lex.Assemble

open Finset Filter

namespace Lex
namespace CoreAPGCases

open Classical Contract

abbrev world : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

noncomputable abbrev model {L : Type} (F : Set L) (wt : L → Fin 2 × Fin 2 → Fin 2 → ℝ) : Contract world :=
  Assemble.assemble L F
    { State := Fin 2 × Fin 2, states := Finset.univ
      bad := fun s b => b = s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, 0), rfl⟩, ⟨(b + 1, 0), by fin_cases b <;> decide⟩⟩
      standing_split := fun L => by simp [Finset.filter_eq']
      animal_lower := fun _ _ h _ => absurd h (show ¬ (Kind.human = Kind.animal) by decide) }
    (.table wt fun _ _ _ h => absurd trivial h)

def cap0 : Fin 2 → Prop := fun b => b = 0

variable {L : Type} {F : Set L} {wt : L → Fin 2 × Fin 2 → Fin 2 → ℝ}

theorem upto_univ (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le T)

theorem conduct_eq_iff (s s' : Fin 2 × Fin 2) :
    (model F wt).conduct s' = (model F wt).conduct s ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact (bad_iff_of_conduct h s'.1).1 rfl
  · intro h
    exact conduct_eq_of_bad fun a => by show a = s'.1 ↔ a = s.1; rw [h]

theorem classSum_eq (f : Fin 2 × Fin 2 → ℝ) (s : Fin 2 × Fin 2) :
    (model F wt).classSum f s = f (s.1, 0) + f (s.1, 1) := by
  have hc : (model F wt).conductClass s = {(s.1, 0), (s.1, 1)} := by
    ext x
    rw [mem_conductClass, conduct_eq_iff]
    obtain ⟨x1, x2⟩ := x
    fin_cases x2 <;> simp [Prod.ext_iff]
  unfold classSum
  rw [hc, Finset.sum_pair (by simp [Prod.ext_iff])]
  show 1 * f (s.1, 0) + 1 * f (s.1, 1) = _
  rw [one_mul, one_mul]

theorem classWeight_eq (s : Fin 2 × Fin 2) : (model F wt).classWeight s = 2 := by
  have := classSum_eq (F := F) (wt := wt) (fun _ => 1) s
  unfold classSum at this
  unfold classWeight
  simp only [mul_one] at this
  rw [this]; norm_num

theorem conductPart_eq' (w : Fin 2 × Fin 2 → Fin 2 → ℝ) (s : Fin 2 × Fin 2) (b : Fin 2) :
    (model F wt).conductPart w s b = (w (s.1, 0) b + w (s.1, 1) b) / 2 := by
  rw [conductPart_eq, classSum_eq, classWeight_eq]

theorem apg0 (w : Fin 2 × Fin 2 → Fin 2 → ℝ) (s : Fin 2 × Fin 2) :
    (model F wt).apgProfile cap0 w s 0 = (w (s.1, 0) 0 + w (s.1, 1) 0) / 2 := by
  have h : cap0 0 := rfl
  unfold apgProfile
  rw [if_pos h, conductPart_eq']

theorem apg1 (w : Fin 2 × Fin 2 → Fin 2 → ℝ) (s : Fin 2 × Fin 2) :
    (model F wt).apgProfile cap0 w s 1 = w s 1 := by
  have h : ¬ cap0 1 := by simp [cap0]
  unfold apgProfile
  rw [if_neg h]

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (w : Fin 2 × Fin 2 → Fin 2 → ℝ) :
    (model F wt).valueP T φ w = ∑ s : Fin 2 × Fin 2, ∑ b : Fin 2, φ (w s b) := by
  unfold valueP
  rw [upto_univ]
  show ∑ s : Fin 2 × Fin 2, ∑ b : Fin 2, 1 * 1 * φ (w s b) = _
  simp only [one_mul]

theorem valueP_eq4 (T : ℕ) (φ : ℝ → ℝ) (w : Fin 2 × Fin 2 → Fin 2 → ℝ) :
    (model F wt).valueP T φ w =
      φ (w (0, 0) 0) + φ (w (0, 0) 1) + (φ (w (0, 1) 0) + φ (w (0, 1) 1)) +
        ((φ (w (1, 0) 0) + φ (w (1, 0) 1)) + (φ (w (1, 1) 0) + φ (w (1, 1) 1))) := by
  rw [valueP_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

noncomputable def tab : Fin 3 → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s b =>
  if b = 1 then 1 else
    if l = 1 then 1 else
      if s.2 = 1 then (if l = 0 then 2 else 11 / 5) else 0

theorem tab_one (l : Fin 3) (s : Fin 2 × Fin 2) : tab l s 1 = 1 := by simp [tab]

theorem apg_bear_eq_insure (F : Set (Fin 3)) :
    (model F tab).apgProfile cap0 ((model F tab).welfare 0) = (model F tab).apgProfile cap0 ((model F tab).welfare 1) := by
  funext s b
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [apg0, apg0]
    show (tab 0 (s.1, 0) 0 + tab 0 (s.1, 1) 0) / 2 = (tab 1 (s.1, 0) 0 + tab 1 (s.1, 1) 0) / 2
    norm_num [tab]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [apg1, apg1]
    show tab 0 s 1 = tab 1 s 1
    rw [tab_one, tab_one]

theorem justifiedAPG_not_justified :
    ¬ (model {0, 1} tab).Justified 0 ∧ (model {0, 1} tab).JustifiedAPG cap0 0 := by
  refine ⟨fun hj => hj.2 1 (by simp) ⟨?_, fun x => min x 1, chooser_min 1, ?_⟩, ⟨by simp, fun l' hl' hs => ?_⟩⟩
  · refine Prefers.of_forall fun T φ hφ => ?_
    rw [value_eq_valueP, value_eq_valueP, valueP_eq4, valueP_eq4]
    have hc := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    norm_num at hc
    show φ (tab 0 (0, 0) 0) + φ (tab 0 (0, 0) 1) + (φ (tab 0 (0, 1) 0) + φ (tab 0 (0, 1) 1)) +
        (φ (tab 0 (1, 0) 0) + φ (tab 0 (1, 0) 1) + (φ (tab 0 (1, 1) 0) + φ (tab 0 (1, 1) 1))) ≤
      φ (tab 1 (0, 0) 0) + φ (tab 1 (0, 0) 1) + (φ (tab 1 (0, 1) 0) + φ (tab 1 (0, 1) 1)) +
        (φ (tab 1 (1, 0) 0) + φ (tab 1 (1, 0) 1) + (φ (tab 1 (1, 1) 0) + φ (tab 1 (1, 1) 1)))
    simp [tab]
    linarith
  · refine Filter.Eventually.of_forall fun T => ?_
    rw [value_eq_valueP, value_eq_valueP, valueP_eq4, valueP_eq4]
    show min (tab 0 (0, 0) 0) 1 + min (tab 0 (0, 0) 1) 1 + (min (tab 0 (0, 1) 0) 1 + min (tab 0 (0, 1) 1) 1) +
        (min (tab 0 (1, 0) 0) 1 + min (tab 0 (1, 0) 1) 1 + (min (tab 0 (1, 1) 0) 1 + min (tab 0 (1, 1) 1) 1)) <
      min (tab 1 (0, 0) 0) 1 + min (tab 1 (0, 0) 1) 1 + (min (tab 1 (0, 1) 0) 1 + min (tab 1 (0, 1) 1) 1) +
        (min (tab 1 (1, 0) 0) 1 + min (tab 1 (1, 0) 1) 1 + (min (tab 1 (1, 1) 0) 1 + min (tab 1 (1, 1) 1) 1))
    simp [tab]; norm_num
  · obtain ⟨-, φ, -, h2⟩ := hs
    obtain ⟨T, hT⟩ := h2.exists
    have e : (model {0, 1} tab).valueAPG cap0 T φ 0 = (model {0, 1} tab).valueAPG cap0 T φ 1 := by
      unfold valueAPG; rw [apg_bear_eq_insure]
    rcases hl' with rfl | rfl
    · exact lt_irrefl _ hT
    · rw [e] at hT; exact lt_irrefl _ hT

theorem justified_not_justifiedAPG :
    (model {1, 2} tab).Justified 1 ∧ ¬ (model {1, 2} tab).JustifiedAPG cap0 1 := by
  refine ⟨⟨by simp, fun l' hl' hs => ?_⟩, fun hj => hj.2 2 (by simp) ⟨?_, id, chooser_id, ?_⟩⟩
  · rcases hl' with rfl | rfl
    · exact superior_irrefl _ hs
    · obtain ⟨T, hT⟩ := hs.1.exists
      have h := hT (fun x => min x 1) (chooser_min 1)
      rw [value_eq_valueP, value_eq_valueP, valueP_eq4, valueP_eq4] at h
      change min (tab 1 (0, 0) 0) 1 + min (tab 1 (0, 0) 1) 1 + (min (tab 1 (0, 1) 0) 1 + min (tab 1 (0, 1) 1) 1) +
          (min (tab 1 (1, 0) 0) 1 + min (tab 1 (1, 0) 1) 1 + (min (tab 1 (1, 1) 0) 1 + min (tab 1 (1, 1) 1) 1)) ≤
        min (tab 2 (0, 0) 0) 1 + min (tab 2 (0, 0) 1) 1 + (min (tab 2 (0, 1) 0) 1 + min (tab 2 (0, 1) 1) 1) +
          (min (tab 2 (1, 0) 0) 1 + min (tab 2 (1, 0) 1) 1 + (min (tab 2 (1, 1) 0) 1 + min (tab 2 (1, 1) 1) 1)) at h
      simp [tab] at h; norm_num at h
  · refine Filter.Eventually.of_forall fun T φ hφ => ?_
    unfold valueAPG
    rw [valueP_eq4, valueP_eq4]
    simp only [apg0, apg1]
    have := hφ.1 (by norm_num : (1 : ℝ) ≤ 11 / 10)
    norm_num [tab]
    linarith
  · refine Filter.Eventually.of_forall fun T => ?_
    unfold valueAPG
    rw [valueP_eq4, valueP_eq4]
    simp only [apg0, apg1, id]
    norm_num [tab]

end CoreAPGCases
end Lex
