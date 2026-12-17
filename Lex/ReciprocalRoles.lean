import Lex.RegCivil
import Lex.Assemble

open Finset Filter

namespace Lex
namespace ReciprocalRoles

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

noncomputable abbrev model (wt : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ) : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Fin 2 × Fin 2, states := Finset.univ
      bad := fun s b => b = s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, 0), rfl⟩, ⟨(b + 1, 0), by fin_cases b <;> decide⟩⟩
      standing_split := fun L => by simp [Finset.filter_eq']
      animal_lower := fun _ _ h _ => absurd h (show ¬ (Kind.human = Kind.animal) by decide) }
    (.table wt fun _ _ _ h => absurd trivial h)

def capAll : Fin 2 → Prop := fun _ => True

variable {wt : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ}

theorem upto_univ (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le T)

theorem conduct_eq_iff (s s' : Fin 2 × Fin 2) :
    (model wt).conduct s' = (model wt).conduct s ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact (bad_iff_of_conduct h s'.1).1 rfl
  · intro h
    exact conduct_eq_of_bad fun a => by show a = s'.1 ↔ a = s.1; rw [h]

theorem classSum_eq (f : Fin 2 × Fin 2 → ℝ) (s : Fin 2 × Fin 2) :
    (model wt).classSum f s = f (s.1, 0) + f (s.1, 1) := by
  have hc : (model wt).conductClass s = {(s.1, 0), (s.1, 1)} := by
    ext x
    rw [mem_conductClass, conduct_eq_iff]
    obtain ⟨x1, x2⟩ := x
    fin_cases x2 <;> simp [Prod.ext_iff]
  unfold classSum
  rw [hc, Finset.sum_pair (by simp [Prod.ext_iff])]
  show 1 * f (s.1, 0) + 1 * f (s.1, 1) = _
  rw [one_mul, one_mul]

theorem classWeight_eq (s : Fin 2 × Fin 2) : (model wt).classWeight s = 2 := by
  have := classSum_eq (wt := wt) (fun _ => 1) s
  unfold classSum at this
  unfold classWeight
  simp only [mul_one] at this
  rw [this]; norm_num

theorem apg_eq (w : Fin 2 × Fin 2 → Fin 2 → ℝ) (s : Fin 2 × Fin 2) (b : Fin 2) :
    (model wt).apgProfile capAll w s b = (w (s.1, 0) b + w (s.1, 1) b) / 2 := by
  unfold apgProfile
  rw [if_pos (show capAll b from trivial), conductPart_eq, classSum_eq, classWeight_eq]

theorem valueP_eq4 (T : ℕ) (φ : ℝ → ℝ) (w : Fin 2 × Fin 2 → Fin 2 → ℝ) :
    (model wt).valueP T φ w =
      φ (w (0, 0) 0) + φ (w (0, 0) 1) + (φ (w (0, 1) 0) + φ (w (0, 1) 1)) +
        ((φ (w (1, 0) 0) + φ (w (1, 0) 1)) + (φ (w (1, 1) 0) + φ (w (1, 1) 1))) := by
  unfold valueP
  rw [upto_univ]
  show ∑ s : Fin 2 × Fin 2, ∑ b : Fin 2, 1 * 1 * φ (w s b) = _
  simp only [one_mul, Fintype.sum_prod_type, Fin.sum_univ_two]

noncomputable def natRoles (a c : ℝ) : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ :=
  fun l s b => if l then (if b = s.2 then a else -c) else 0

theorem fromNature_superiorAPG {a c : ℝ} (h : c < a) : (model (natRoles a c)).SuperiorAPG capAll true false := by
  refine RegCivil.reciprocal_superiorAPG (fun b _ s => ?_) (fun b hb => absurd trivial hb) ⟨(0, 0), 0, trivial, ?_⟩
  · rw [classSum_eq]
    show 0 ≤ natRoles a c true (s.1, 0) b - natRoles a c false (s.1, 0) b + (natRoles a c true (s.1, 1) b - natRoles a c false (s.1, 1) b)
    fin_cases b <;> simp [natRoles] <;> linarith
  · rw [classSum_eq]
    show 0 < natRoles a c true (0, 0) 0 - natRoles a c false (0, 0) 0 + (natRoles a c true (0, 1) 0 - natRoles a c false (0, 1) 0)
    simp [natRoles]; linarith

theorem fromNature_tie (a : ℝ) :
    (model (natRoles a a)).apgProfile capAll ((model (natRoles a a)).welfare true) =
      (model (natRoles a a)).apgProfile capAll ((model (natRoles a a)).welfare false) := by
  funext s b
  rw [apg_eq, apg_eq]
  show (natRoles a a true (s.1, 0) b + natRoles a a true (s.1, 1) b) / 2 = (natRoles a a false (s.1, 0) b + natRoles a a false (s.1, 1) b) / 2
  fin_cases b <;> simp [natRoles]

theorem fromNature_split_ex_post {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ¬ (model (natRoles a c)).Superior true false := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  have h := hT (fun x => min x 0) (chooser_min 0)
  rw [value_eq_valueP, value_eq_valueP, valueP_eq4, valueP_eq4] at h
  change min (natRoles a c false (0, 0) 0) 0 + min (natRoles a c false (0, 0) 1) 0 +
      (min (natRoles a c false (0, 1) 0) 0 + min (natRoles a c false (0, 1) 1) 0) +
      (min (natRoles a c false (1, 0) 0) 0 + min (natRoles a c false (1, 0) 1) 0 +
        (min (natRoles a c false (1, 1) 0) 0 + min (natRoles a c false (1, 1) 1) 0)) ≤
    min (natRoles a c true (0, 0) 0) 0 + min (natRoles a c true (0, 0) 1) 0 +
      (min (natRoles a c true (0, 1) 0) 0 + min (natRoles a c true (0, 1) 1) 0) +
      (min (natRoles a c true (1, 0) 0) 0 + min (natRoles a c true (1, 0) 1) 0 +
        (min (natRoles a c true (1, 1) 0) 0 + min (natRoles a c true (1, 1) 1) 0)) at h
  simp [natRoles, min_eq_right ha, min_eq_left (by linarith : -c ≤ 0)] at h
  linarith

noncomputable def fixedRoles (a c : ℝ) : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ :=
  fun l _ b => if l then (if b = 0 then a else -c) else 0

noncomputable def conductRoles (a c : ℝ) : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ :=
  fun l s b => if l then (if b = s.1 then a else -c) else 0

theorem cautious_against {wt : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hconst : ∀ l s b, wt l (s.1, 0) b = wt l s b ∧ wt l (s.1, 1) b = wt l s b)
    (hrule : ∀ s, (wt true s 0 = a ∧ wt true s 1 = -c) ∨ (wt true s 0 = -c ∧ wt true s 1 = a))
    (hbase : ∀ s b, wt false s b = 0) : ¬ (model wt).SuperiorAPG capAll true false := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  have h := hT (fun x => min x 0) (chooser_min 0)
  unfold valueAPG at h
  rw [valueP_eq4, valueP_eq4] at h
  have hw : ∀ (l : Bool) (i : Fin 2) (b : Fin 2),
      ((model wt).welfare l (i, 0) b + (model wt).welfare l (i, 1) b) / 2 = wt l (i, 0) b := by
    intro l i b
    have h1 : wt l (i, 1) b = wt l (i, 0) b := (hconst l (i, 0) b).2
    show (wt l (i, 0) b + wt l (i, 1) b) / 2 = wt l (i, 0) b
    rw [h1]; ring
  simp only [apg_eq, hw, hbase] at h
  have hs : ∀ s, min (wt true s 0) 0 + min (wt true s 1) 0 = -c := by
    intro s
    rcases hrule s with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, min_eq_right ha, min_eq_left (by linarith : -c ≤ 0)] <;>
      ring
  rw [hs (0, 0), hs (1, 0)] at h
  norm_num at h; linarith

theorem fixed_not_superiorAPG {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ¬ (model (fixedRoles a c)).SuperiorAPG capAll true false :=
  cautious_against ha hc (fun l s b => ⟨rfl, rfl⟩) (fun s => Or.inl ⟨by simp [fixedRoles], by simp [fixedRoles]⟩)
    (fun s b => by simp [fixedRoles])

theorem conduct_not_superiorAPG {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ¬ (model (conductRoles a c)).SuperiorAPG capAll true false := by
  refine cautious_against ha hc (fun l s b => ⟨rfl, rfl⟩) (fun s => ?_) (fun s b => by simp [conductRoles])
  obtain ⟨i, e⟩ := s
  fin_cases i
  · exact Or.inl ⟨by simp [conductRoles], by simp [conductRoles]⟩
  · exact Or.inr ⟨by simp [conductRoles], by simp [conductRoles]⟩

theorem util_prefers {wt : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ} {a c : ℝ} (h : c < a)
    (hrule : ∀ s, wt true s 0 + wt true s 1 = a - c) (hbase : ∀ s b, wt false s b = 0) (T : ℕ) :
    (model wt).valueAPG capAll T id false < (model wt).valueAPG capAll T id true := by
  rw [valueAPG_id, valueAPG_id, value_eq_valueP, value_eq_valueP, valueP_eq4, valueP_eq4]
  show id (wt false (0, 0) 0) + id (wt false (0, 0) 1) + (id (wt false (0, 1) 0) + id (wt false (0, 1) 1)) +
      (id (wt false (1, 0) 0) + id (wt false (1, 0) 1) + (id (wt false (1, 1) 0) + id (wt false (1, 1) 1))) <
    id (wt true (0, 0) 0) + id (wt true (0, 0) 1) + (id (wt true (0, 1) 0) + id (wt true (0, 1) 1)) +
      (id (wt true (1, 0) 0) + id (wt true (1, 0) 1) + (id (wt true (1, 1) 0) + id (wt true (1, 1) 1)))
  simp only [id, hbase]
  linarith [hrule (0, 0), hrule (0, 1), hrule (1, 0), hrule (1, 1)]

theorem surplus_test {a c : ℝ} (h : c < a) : (model (natRoles a c)).SuperiorAPG capAll true false :=
  fromNature_superiorAPG h

theorem expectation_damages {a c : ℝ} (h : c < a) : (model (natRoles a c)).SuperiorAPG capAll true false :=
  fromNature_superiorAPG h

theorem long_stop {a c : ℝ} (h : c < a) : (model (natRoles a c)).SuperiorAPG capAll true false :=
  fromNature_superiorAPG h

theorem hearing {ρ m h : ℝ} (hh : 2 * h < ρ * m) :
    (model (natRoles (ρ * m - h) h)).SuperiorAPG capAll true false :=
  fromNature_superiorAPG (by linarith)

end ReciprocalRoles
end Lex
