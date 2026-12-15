import Lex.BodilyIntegrity

namespace Lex.BIProxy

open BodilyIntegrity

inductive Basis
  | own | guardian | none
  deriving DecidableEq

structure ConsentFacts where

  capable : Bool
  basis : Basis

  bestInterest : Bool
  deriving DecidableEq

def valid (c : ConsentFacts) : Bool :=
  match c.basis with
  | .own => c.capable
  | _ => false

theorem valid_iff (c : ConsentFacts) : valid c = true ↔ c.basis = .own ∧ c.capable = true := by
  rcases c with ⟨cap, bas, bi⟩
  cases bas <;> cases cap <;> simp [valid]

structure Taking where
  alive : Bool
  facts : ConsentFacts
  material : Material
  use : Use
  ground : Ground

def toKind (t : Taking) : TakingKind := ⟨t.alive, valid t.facts, t.material, t.use, t.ground⟩

theorem guardian_never_counts (cap bi : Bool) (m : Material) (hm : inScope m = true) (g : Ground) :
    violates (toKind ⟨true, ⟨cap, .guardian, bi⟩, m, .transplant, g⟩) = true := by
  simp [toKind, valid, violates, hm]

theorem own_consent_respects (bi : Bool) (m : Material) (u : Use) (g : Ground) :
    violates (toKind ⟨true, ⟨true, .own, bi⟩, m, u, g⟩) = false := by
  simp [toKind, valid, violates]

def pediatricMarrow : Taking :=
  ⟨true, ⟨false, .guardian, true⟩, .stemCells, .transplant, .statute⟩

theorem pediatric_marrow_violates : violates (toKind pediatricMarrow) = true := by decide

variable {W : World} {C : Contract W} (τ : TakingMap C)

theorem respects_of_valid {l : C.Law} (h : ∀ b, ∀ k ∈ τ.takes l b, ∃ t : Taking, toKind t = k ∧ valid t.facts = true) :
    Respects τ l := by
  intro b k hk
  obtain ⟨t, rfl, hv⟩ := h b k hk
  simp [violates, toKind, hv]

theorem pediatric_marrow_barred {ban permit : C.Law} (hmenu : C.feasible = {ban, permit}) (hban : Respects τ ban)
    {donor : W.Being} (htakes : toKind pediatricMarrow ∈ τ.takes permit donor) :
    permit ∉ (limitBI τ).feasible ∧ ¬ (limitBI τ).Justified permit ∧ (limitBI τ).Justified ban := by
  have hnf : permit ∉ (limitBI τ).feasible := fun hl =>
    not_takes_of_violates τ hl donor pediatric_marrow_violates htakes
  have hfb : ban ∈ (limitBI τ).feasible := ⟨by rw [hmenu]; exact Or.inl rfl, hban⟩
  refine ⟨hnf, fun h => hnf h.1, hfb, fun l' hl' hs => ?_⟩
  have h1 : l' ∈ C.feasible := hl'.1
  rw [hmenu] at h1
  rcases h1 with h1 | h1
  · rw [h1] at hs
    exact Contract.superior_irrefl (C := C) _ hs
  · rw [Set.mem_singleton_iff.1 h1] at hl'
    exact hnf hl'

theorem pediatric_marrow_barred_even_if_pareto {ban permit : C.Law} (hmenu : C.feasible = {ban, permit})
    (hban : Respects τ ban) {donor : W.Being} (htakes : toKind pediatricMarrow ∈ τ.takes permit donor)
    (hpareto : C.ParetoBetter permit ban) :
    C.Superior permit ban ∧ ¬ C.Justified ban ∧ ¬ (limitBI τ).Justified permit ∧ (limitBI τ).Justified ban := by
  have hsup : C.Superior permit ban := Contract.superior_of_paretoBetter hpareto
  obtain ⟨_, h2, h3⟩ := pediatric_marrow_barred τ hmenu hban htakes
  exact ⟨hsup, fun hj => hj.2 permit (by rw [hmenu]; exact Or.inr rfl) hsup, h2, h3⟩

end Lex.BIProxy
