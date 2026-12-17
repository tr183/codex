import Lex.BodilyIntegrity

namespace Lex
namespace BINeutral

variable {W : World}

structure Parts (W : World) where
  Part : Type
  livesIn : W.Being → Part → Prop

structure Taking (P : Parts W) where
  src : W.Being
  dst : W.Being
  part : P.Part
  consent : Bool

def Violates (P : Parts W) (pos alive : W.Being → Prop) (k : Taking P) : Prop :=
  pos k.src ∧ alive k.src ∧ k.consent = false ∧ P.livesIn k.src k.part ∧ k.dst ≠ k.src

structure TakingMap (C : Contract W) (P : Parts W) where
  takes : C.Law → Set (Taking P)
  takes_without : ∀ l m, takes (C.without l m) ⊆ takes l

variable {C : Contract W} {P : Parts W} (pos alive : W.Being → Prop) (τ : TakingMap C P)

def RespectsN (l : C.Law) : Prop := ∀ k ∈ τ.takes l, ¬ Violates P pos alive k

def limitN : Contract W :=
  { C with
    feasible := {l | l ∈ C.feasible ∧ RespectsN pos alive τ l}
    without_feasible := fun l m hl hm =>
      ⟨C.without_feasible l m hl.1 hm, fun k hk => hl.2 k (τ.takes_without l m hk)⟩ }

theorem limitN_superior : (limitN pos alive τ).Superior = C.Superior := rfl

structure Relabel (P : Parts W) (pos alive : W.Being → Prop) where
  σ : W.Being ≃ W.Being
  π : P.Part ≃ P.Part
  pos_iff : ∀ b, pos (σ b) ↔ pos b
  alive_iff : ∀ b, alive (σ b) ↔ alive b
  lives_iff : ∀ b p, P.livesIn (σ b) (π p) ↔ P.livesIn b p

def Relabel.map {pos alive : W.Being → Prop} (R : Relabel P pos alive) (k : Taking P) : Taking P :=
  ⟨R.σ k.src, R.σ k.dst, R.π k.part, k.consent⟩

theorem violates_map {pos alive : W.Being → Prop} (R : Relabel P pos alive) (k : Taking P) :
    Violates P pos alive (R.map k) ↔ Violates P pos alive k := by
  unfold Violates Relabel.map
  simp only [R.pos_iff, R.alive_iff, R.lives_iff, ne_eq, R.σ.apply_eq_iff_eq]

theorem respectsN_relabel (R : Relabel P pos alive) (Φ : C.Law → C.Law)
    (hΦ : ∀ l, τ.takes (Φ l) = R.map '' τ.takes l) (l : C.Law) :
    RespectsN pos alive τ (Φ l) ↔ RespectsN pos alive τ l := by
  unfold RespectsN
  rw [hΦ]
  constructor
  · intro h k hk hv
    exact h (R.map k) ⟨k, hk, rfl⟩ ((violates_map R k).2 hv)
  · rintro h _ ⟨k, hk, rfl⟩ hv
    exact h k hk ((violates_map R k).1 hv)

theorem justifiedN_iff (l : C.Law) : (limitN pos alive τ).Justified l ↔
    (l ∈ C.feasible ∧ RespectsN pos alive τ l) ∧
      ∀ l' : C.Law, (l' ∈ C.feasible ∧ RespectsN pos alive τ l') → ¬ C.Superior l' l := Iff.rfl

theorem justifiedN_relabel (R : Relabel P pos alive) (Φ : C.Law ≃ C.Law)
    (hΦ : ∀ l, τ.takes (Φ l) = R.map '' τ.takes l) (hfeas : ∀ l, Φ l ∈ C.feasible ↔ l ∈ C.feasible)
    (hsup : ∀ l l', C.Superior (Φ l) (Φ l') ↔ C.Superior l l') (l : C.Law) :
    (limitN pos alive τ).Justified (Φ l) ↔ (limitN pos alive τ).Justified l := by
  have hm : ∀ l, (Φ l ∈ C.feasible ∧ RespectsN pos alive τ (Φ l)) ↔ (l ∈ C.feasible ∧ RespectsN pos alive τ l) :=
    fun l => by rw [hfeas, respectsN_relabel pos alive τ R Φ hΦ]
  rw [justifiedN_iff, justifiedN_iff]
  constructor
  · rintro ⟨hl, hno⟩
    exact ⟨(hm l).1 hl, fun l' hl' hs => hno (Φ l') ((hm l').2 hl') ((hsup l' l).2 hs)⟩
  · rintro ⟨hl, hno⟩
    refine ⟨(hm l).2 hl, fun l' hl' hs => ?_⟩
    have h1 : Φ.symm l' ∈ C.feasible ∧ RespectsN pos alive τ (Φ.symm l') :=
      (hm (Φ.symm l')).1 (by rw [Φ.apply_symm_apply]; exact hl')
    exact hno (Φ.symm l') h1 ((hsup (Φ.symm l') l).1 (by rw [Φ.apply_symm_apply]; exact hs))

theorem listed_depends_on_substrate :
    let livesIn : Fin 2 → Fin 2 → Prop := fun b p => b = p
    let listed : Fin 2 → Prop := fun p => p = 0
    let swap : Fin 2 → Fin 2 := fun x => 1 - x
    (∀ b p, livesIn (swap b) (swap p) ↔ livesIn b p) ∧
      listed 0 ∧ ¬ listed (swap 0) ∧
      (∀ src dst p : Fin 2, (livesIn src p ∧ dst ≠ src) ↔ (livesIn (swap src) (swap p) ∧ swap dst ≠ swap src)) := by
  intro livesIn listed swap
  refine ⟨by decide, rfl, by decide, by decide⟩

open BodilyIntegrity in

theorem respects_list_of_respectsN (τL : BodilyIntegrity.TakingMap C) {l : C.Law}
    (hcorr : ∀ b, ∀ k ∈ τL.takes l b, violates k = true →
      ∃ kN ∈ τ.takes l, kN.src = b ∧ kN.consent = false ∧ P.livesIn b kN.part ∧ kN.dst ≠ b)
    (hpos : ∀ b, ∀ k ∈ τL.takes l b, violates k = true → pos b ∧ alive b)
    (h : RespectsN pos alive τ l) : Respects τL l := by
  intro b k hk
  by_contra hv
  have hv' : violates k = true := by simpa using hv
  obtain ⟨kN, hkN, hsrc, hc, hlive, hdst⟩ := hcorr b k hk hv'
  obtain ⟨hp, ha⟩ := hpos b k hk hv'
  exact h kN hkN ⟨hsrc ▸ hp, hsrc ▸ ha, hc, hsrc ▸ hlive, hsrc ▸ hdst⟩

end BINeutral
end Lex
