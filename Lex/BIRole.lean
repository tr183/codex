import Lex.BINeutral

namespace Lex
namespace BIRole

open BINeutral BodilyIntegrity

variable {W : World}

inductive Role
  | organ | organPart | stemCells | blood | plasma | other
  deriving DecidableEq

def listed : Role → Prop
  | .organ => True
  | .organPart => True
  | .stemCells => True
  | _ => False

def roleOf : Material → Role
  | .organ _ false => .organ
  | .organ _ true => .organPart
  | .stemCells => .stemCells
  | .blood => .blood
  | .plasma => .plasma
  | .sample => .other

theorem listed_roleOf (m : Material) : listed (roleOf m) ↔ inScope m = true := by
  cases m with
  | organ o p => cases p <;> simp [roleOf, listed, inScope]
  | stemCells => simp [roleOf, listed, inScope]
  | blood => simp [roleOf, listed, inScope]
  | plasma => simp [roleOf, listed, inScope]
  | sample => simp [roleOf, listed, inScope]

theorem agrees_listed (k : TakingKind) (ha : k.alive = true) (hu : k.use = .transplant) :
    violates k = true ↔ k.consent = false ∧ listed (roleOf k.material) := by
  rw [violates_iff, listed_roleOf]
  simp [ha, hu]

structure RParts (W : World) extends Parts W where
  role : Part → Role

def ViolatesR (P : RParts W) (pos alive : W.Being → Prop) (k : Taking P.toParts) : Prop :=
  Violates P.toParts pos alive k ∧ listed (P.role k.part)

variable {P : RParts W} {pos alive : W.Being → Prop}

theorem violatesR_imp {k : Taking P.toParts} (h : ViolatesR P pos alive k) : Violates P.toParts pos alive k := h.1

structure RRelabel (P : RParts W) (pos alive : W.Being → Prop) extends Relabel P.toParts pos alive where
  role_eq : ∀ p, P.role (π p) = P.role p

theorem violatesR_map (R : RRelabel P pos alive) (k : Taking P.toParts) :
    ViolatesR P pos alive (R.toRelabel.map k) ↔ ViolatesR P pos alive k := by
  unfold ViolatesR
  rw [violates_map]
  simp only [Relabel.map, R.role_eq]

theorem blood_not_violatesR (k : Taking P.toParts) (h : P.role k.part = .blood ∨ P.role k.part = .plasma) :
    ¬ ViolatesR P pos alive k := by
  rintro ⟨-, hl⟩
  rcases h with h | h <;> simp [h, listed] at hl

theorem invariance_does_not_decide (k : Taking P.toParts) (hpos : pos k.src) (ha : alive k.src)
    (hc : k.consent = false) (hl : P.livesIn k.src k.part) (hd : k.dst ≠ k.src)
    (hb : P.role k.part = .blood ∨ P.role k.part = .plasma) :
    (∀ R : RRelabel P pos alive, ∀ k',
        (Violates P.toParts pos alive (R.toRelabel.map k') ↔ Violates P.toParts pos alive k') ∧
        (ViolatesR P pos alive (R.toRelabel.map k') ↔ ViolatesR P pos alive k')) ∧
      Violates P.toParts pos alive k ∧ ¬ ViolatesR P pos alive k :=
  ⟨fun R k' => ⟨violates_map R.toRelabel k', violatesR_map R k'⟩, ⟨hpos, ha, hc, hl, hd⟩,
    blood_not_violatesR k hb⟩

theorem hardware_depends_on_role (Q : Parts W) (r₁ r₂ : Q.Part → Role) (k : Taking Q)
    (hv : Violates Q pos alive k) (h₁ : r₁ k.part = .organ) (h₂ : r₂ k.part = .other) :
    ViolatesR ⟨Q, r₁⟩ pos alive k ∧ ¬ ViolatesR ⟨Q, r₂⟩ pos alive k := by
  refine ⟨⟨hv, ?_⟩, fun ⟨_, hl⟩ => ?_⟩
  · show listed (r₁ k.part); rw [h₁]; trivial
  · change listed (r₂ k.part) at hl; rw [h₂] at hl; exact hl

end BIRole
end Lex
