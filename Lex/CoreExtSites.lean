import Lex.Cyberspace
import Lex.International

open Finset

namespace Lex.CoreExtSites

structure Sited (W : World) where
  Site : Type
  site : W.Being → Site
  placeOf : Site → Place
  refines : ∀ b, placeOf (site b) = W.place b

def Sited.coarse (W : World) : Sited W := ⟨Place, W.place, id, fun _ => rfl⟩

variable {W : World} {C : Contract W}

structure TerritorialS (C : Contract W) (S : Sited W) (terr : C.Level → Set S.Site) : Prop where
  scope_eq : ∀ j b, b ∈ C.scope j ↔ S.site b ∈ terr j

theorem territorialS_coarse_iff {terr : C.Level → Set Place} :
    TerritorialS C (Sited.coarse W) terr ↔ International.Territorial C terr :=
  ⟨fun h => ⟨h.scope_eq⟩, fun h => ⟨h.scope_eq⟩⟩

theorem coarse_present_same {terr : C.Level → Set Place} (h : International.Territorial C terr) {b b' : W.Being}
    (hb : W.gen b = 0) (hb' : W.gen b' = 0) (j : C.Level) : b ∈ C.scope j ↔ b' ∈ C.scope j :=
  International.Territorial.same_place h (by rw [W.earth_now b hb, W.earth_now b' hb']) j

theorem same_site {S : Sited W} {terr : C.Level → Set S.Site} (h : TerritorialS C S terr) {b b' : W.Being}
    (hs : S.site b = S.site b') (j : C.Level) : b ∈ C.scope j ↔ b' ∈ C.scope j := by
  rw [h.scope_eq, h.scope_eq, hs]

def toGeography (S : Sited W) (Polity : Type) (terr : Polity → Set S.Site) : Cyberspace.Geography W where
  Site := S.Site
  Polity := Polity
  hw b := {S.site b}
  terr := terr
  placeOf := S.placeOf
  refines b x hx := by rw [Set.mem_singleton_iff.1 hx]; exact S.refines b

theorem enforceable_toGeography (S : Sited W) {Polity : Type} (terr : Polity → Set S.Site) (j : Polity)
    (b : W.Being) : (toGeography S Polity terr).Enforceable j b ↔ S.site b ∈ terr j := by
  constructor
  · rintro ⟨x, hx, hj⟩
    rw [Set.mem_singleton_iff.1 hx] at hj
    exact hj
  · intro h
    exact ⟨S.site b, Set.mem_singleton _, h⟩

namespace Model

open Worlds

noncomputable abbrev C0 : Contract (humans 2) :=
  Worlds.buildOneBad (n := 2) le_rfl Unit Unit (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => ())
    (fun l s b _ => -(0 : ℝ)) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp)
    (fun _ _ _ _ => le_rfl)

noncomputable abbrev C1 : Contract (humans 2) :=
  { C0 with
    Level := Bool
    Task := Unit
    smaller := fun _ _ => False
    scope := fun j => {b | decide (b = 1) = j}
    affected := fun _ => ∅
    able := fun _ _ => True
    assigned := fun _ _ => true
    smaller_scope := fun _ _ h => h.elim
    smaller_irrefl := fun _ h => h
    able_scope := fun _ _ _ => Set.empty_subset _ }

def S2 : Sited (humans 2) := ⟨Bool, fun b => decide (b = 1), fun _ => .earth, fun _ => rfl⟩

def terr2 (j : Bool) : Set Bool := {j}

theorem territorialS : TerritorialS C1 S2 terr2 :=
  ⟨fun j b => (Set.mem_singleton_iff (a := decide (b = 1)) (b := j)).symm⟩

theorem sites_tell_apart :
    TerritorialS C1 S2 terr2 ∧ (humans 2).place 0 = (humans 2).place 1 ∧
      ((0 : Fin 2) ∈ C1.scope false ∧ (1 : Fin 2) ∉ C1.scope false) ∧
      ¬ ∃ terr : C1.Level → Set Place, International.Territorial C1 terr := by
  have h0 : (0 : Fin 2) ∈ C1.scope false := by simp
  have h1 : (1 : Fin 2) ∉ C1.scope false := by simp
  refine ⟨territorialS, rfl, ⟨h0, h1⟩, ?_⟩
  rintro ⟨terr, ht⟩
  exact h1 ((International.Territorial.same_place ht (b := 0) (b' := 1) rfl false).1 h0)

end Model

end Lex.CoreExtSites
