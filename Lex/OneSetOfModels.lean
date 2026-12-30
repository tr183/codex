import Lex.AdmittedPriors
import Lex.SmallTable

namespace Lex.OneSetOfModels

open Finset Filter Contract
open AdmittedPriors (JustifiedAcross)

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ}

theorem beats_trans {a b c : C.Law} (h1 : AdmittedPriors.Beats C A p a b)
    (h2 : AdmittedPriors.Beats C A p b c) : AdmittedPriors.Beats C A p a c := by
  obtain ⟨w1, θ, hθ, φ, hφ, s1⟩ := h1
  refine ⟨(w1.and h2.1).mono fun T hT θ hθ φ hφ => (hT.2 θ hθ φ hφ).trans (hT.1 θ hθ φ hφ), θ, hθ, φ, hφ, ?_⟩
  exact (s1.and h2.1).mono fun T hT => (hT.2 θ hθ φ hφ).trans_lt hT.1

theorem beats_irrefl (a : C.Law) : ¬ AdmittedPriors.Beats C A p a a := by
  rintro ⟨-, θ, -, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem exists_justifiedAcross (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) : ∃ l,
    JustifiedAcross C A p l := by
  let r : C.Law → C.Law → Prop := fun x y => AdmittedPriors.Beats C A p x y
  have : IsStrictOrder C.Law r := { irrefl := beats_irrefl, trans := fun _ _ _ h1 h2 => beats_trans h1 h2 }
  have hwf : C.feasible.WellFoundedOn r := hfin.wellFoundedOn
  obtain ⟨x₀, h₀⟩ := hne
  obtain ⟨⟨x, hx⟩, -, hmin⟩ := WellFounded.has_min hwf Set.univ ⟨⟨x₀, h₀⟩, trivial⟩
  exact ⟨x, hx, fun y hy hb => hmin ⟨y, hy⟩ trivial hb⟩

noncomputable def tab (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (![![3, 1, 2], ![2, 3, 1], ![1, 2, 3]] : Fin 3 → Fin 3 → ℝ) l s else 5

noncomputable def pick (m s : Fin 3) : ℝ := if s = m then 1 else 0

theorem value_model (m : Fin 3) (T : ℕ) (φ : ℝ → ℝ) (l : Fin 3) :
    AdmittedPriors.valueP (SmallTable.mk tab) (pick m) T φ l = φ (tab l m 0) + 4 * φ 5 := by
  show ∑ s : Fin 3, ∑ b ∈ Checks.TwoOffices.world.upto T, pick m s * 1 * φ (tab l s b) = _
  rw [Checks.TwoOffices.upto_eq T]
  have e : ∀ s : Fin 3, ∑ b : Fin 5, pick m s * 1 * φ (tab l s b) = if s = m then φ (tab l m 0) + 4 * φ 5 else 0 :=
      fun s => by
    unfold pick
    split_ifs with h
    · subst h
      rw [Fin.sum_univ_succ]
      have : ∀ i : Fin 4, tab l s i.succ = 5 := fun i => by unfold tab; rw [ite_eq_right (Fin.succ_ne_zero i)]
      simp only [this, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · simp
  exact (sum_congr rfl fun s _ => e s).trans (by rw [sum_ite_eq']; exact ite_eq_left (mem_univ m))

theorem beats_model {m a b : Fin 3} (h : tab b m 0 < tab a m 0) : AdmittedPriors.Beats (SmallTable.mk tab) {m} pick a b := by
  refine ⟨Eventually.of_forall fun T θ hθ φ hφ => ?_, m, mem_singleton_self m, id, chooser_id,
      Eventually.of_forall fun T => ?_⟩
  · rw [mem_singleton.1 hθ, value_model, value_model]
    exact add_le_add_left (hφ.1 h.le) _
  · rw [value_model, value_model]
    exact add_lt_add_left h _

theorem worse : ∀ a b : Fin 3, a ≠ b → ∃ m : Fin 3, tab a m 0 < tab b m 0 := by
  intro a b hne
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact ⟨1, by norm_num [tab]⟩
  · exact ⟨1, by norm_num [tab]⟩
  · exact ⟨0, by norm_num [tab]⟩
  · exact absurd rfl hne
  · exact ⟨2, by norm_num [tab]⟩
  · exact ⟨0, by norm_num [tab]⟩
  · exact ⟨0, by norm_num [tab]⟩
  · exact absurd rfl hne

theorem own_sets_cycle : (∀ l : Fin 3, ∃ l' : Fin 3, ∃ m : Fin 3,
    AdmittedPriors.Beats (SmallTable.mk tab) {m} pick l' l) ∧
    ∀ a b : Fin 3, ¬ AdmittedPriors.Beats (SmallTable.mk tab) univ pick a b := by
  constructor
  · intro l
    fin_cases l
    · exact ⟨2, 2, beats_model (by norm_num [tab])⟩
    · exact ⟨0, 0, beats_model (by norm_num [tab])⟩
    · exact ⟨1, 1, beats_model (by norm_num [tab])⟩
  · intro a b hb
    by_cases hne : a = b
    · subst hne; exact beats_irrefl (C := SmallTable.mk tab) (A := univ) (p := pick) a hb
    · obtain ⟨m, hm⟩ := worse a b hne
      obtain ⟨T, hT⟩ := hb.1.exists
      have h := hT m (mem_univ m) id chooser_id
      rw [value_model, value_model] at h
      simp only [id] at h
      linarith

example : ∃ l, JustifiedAcross (SmallTable.mk tab) (univ : Finset (Fin 3)) pick l :=
  exists_justifiedAcross (Set.toFinite (Set.univ : Set (Fin 3))) ⟨(0 : Fin 3), Set.mem_univ _⟩

end Lex.OneSetOfModels
