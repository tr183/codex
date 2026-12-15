import Lex.CoreAPGCases
import Lex.Contracts

open Finset Filter

namespace Lex
namespace CoreAPGPorts

open Classical Contract Contracts

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem ConsentDefect.pairG {x y : W.Being} {lE lV : C.Law} (h : ConsentDefect C x y lE lV)
    (halike : cap x ↔ cap y) : C.PairNoBetterG cap lE lV x y (fun s => C.bad s x) (fun _ => False) where
  alike := halike
  my _ _ hs := bad_iff_of_conduct hs x
  mx _ _ _ := Iff.rfl
  victim_y s hs := ⟨(h.victim_low s hs).1, (h.victim_low s hs).2, h.no_gain s hs⟩
  victim_x _ _ hf := hf.elim
  else_le s hs _ := h.else_le s hs

theorem ConsentDefect.prefers_APG {x y : W.Being} {lE lV : C.Law} (h : ConsentDefect C x y lE lV) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (halike : cap x ↔ cap y) : C.PrefersAPG cap lV lE :=
  prefersAPG_of_pairG hxy hch (ConsentDefect.pairG h halike) h.rest

theorem ConsentDefect.superior_APG {x y : W.Being} {lE lV : C.Law} (h : ConsentDefect C x y lE lV) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (halike : cap x ↔ cap y) : C.SuperiorAPG cap lV lE := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hx
  exact superiorAPG_of_pairG hxy hch (ConsentDefect.pairG h halike) h.rest ⟨s, hloss s hs⟩

theorem ConsentDefect.not_justified_APG {x y : W.Being} {lE lV : C.Law} (h : ConsentDefect C x y lE lV)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hlV : lV ∈ C.feasible) (halike : cap x ↔ cap y) : ¬ C.JustifiedAPG cap lE :=
  fun hj => hj.2 lV hlV (ConsentDefect.superior_APG h hxy hch hx hloss halike)

theorem ExploitativeTerm.pairG {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hT : ExploitativeTerm C x y g h lA lT)
    (hg : 0 ≤ g) (hgh : g < h) (halike : cap x ↔ cap y) :
    C.PairNoBetterG cap lA lT x y (fun _ => True) (fun _ => False) where
  alike := halike
  my _ _ _ := Iff.rfl
  mx _ _ _ := Iff.rfl
  victim_y s _ := ⟨by rw [hT.reader]; exact hT.weaker s, by rw [hT.reader]; linarith,
    by rw [hT.reader, hT.drafter]; linarith⟩
  victim_x _ hn _ := (hn trivial).elim
  else_le _ hn _ := (hn trivial).elim

theorem ExploitativeTerm.superior_APG {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (halike : cap x ↔ cap y) : C.SuperiorAPG cap lT lA := by
  obtain ⟨s, -⟩ := exists_bad (C := C) hx
  exact superiorAPG_of_pairG hxy hch (ExploitativeTerm.pairG hT hg hgh halike) hT.rest
    ⟨s, by rw [hT.reader, hT.drafter]; linarith⟩

theorem ExploitativeTerm.not_justified_APG {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hlT : lT ∈ C.feasible) (halike : cap x ↔ cap y) : ¬ C.JustifiedAPG cap lA :=
  fun hj => hj.2 lT hlT (ExploitativeTerm.superior_APG hT hxy hch hg hgh hx halike)

open CoreAPGCases

noncomputable def tab2 : Fin 2 → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s b =>
  if b = 0 then (if s.2 = 1 then 10 else 0) + (if l = 0 then 1 else 0)
  else (if s.2 = 1 then 23 / 2 else 3 / 2) - (if l = 0 then 3 / 2 else 0)

theorem tab2_term : ExploitativeTerm (model (Set.univ : Set (Fin 2)) tab2) 0 1 1 (3 / 2) 0 1 where
  drafter s := by show tab2 0 s 0 = tab2 1 s 0 + 1; simp [tab2]
  reader s := by show tab2 0 s 1 = tab2 1 s 1 - 3 / 2; simp [tab2]
  weaker s := by
    show tab2 1 s 1 - 3 / 2 ≤ tab2 1 s 0
    obtain ⟨i, e⟩ := s
    fin_cases e <;> norm_num [tab2]
  rest s b h0 h1 := by fin_cases b <;> simp_all

theorem exploitative_mixed_capacity :
    (model (Set.univ : Set (Fin 2)) tab2).Superior 1 0 ∧ ¬ (model (Set.univ : Set (Fin 2)) tab2).Justified 0 ∧
      (model (Set.univ : Set (Fin 2)) tab2).JustifiedAPG cap0 0 := by
  have hsup : (model (Set.univ : Set (Fin 2)) tab2).Superior 1 0 :=
    ExploitativeTerm.superior tab2_term (by decide) rfl (by norm_num) (by norm_num) trivial
  refine ⟨hsup, fun hj => hj.2 1 (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩⟩
  have hnot : ¬ (model (Set.univ : Set (Fin 2)) tab2).PrefersAPG cap0 1 0 := fun hp => by
    obtain ⟨T, hT⟩ := hp.exists
    have h := hT (fun x => min x 6) (chooser_min 6)
    unfold valueAPG at h
    rw [valueP_eq4, valueP_eq4] at h
    simp only [apg0, apg1] at h
    norm_num [tab2] at h
  fin_cases l'
  · obtain ⟨-, φ, -, h2⟩ := hs
    obtain ⟨T, hT⟩ := h2.exists
    exact lt_irrefl _ hT
  · exact hnot hs.1

end CoreAPGPorts
end Lex
