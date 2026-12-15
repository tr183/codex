import Lex.MisuseConduct

open Finset Filter Topology

namespace Lex
namespace MisuseConduct
namespace Conc

open HybridRisk APBridge APBridgeII APCommonFactor APGRows
open Lex.Concentration Lex.Concentration.Models
open Contract (superior_irrefl)

def welM {L : Type} (g w : L → ℝ) (l : L) (s : Fin 2 × Fin 2) : ℝ := if s.1 = 1 then w l else g l

noncomputable abbrev contractM {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) :
    Contract world :=
  Assemble.assemble L F
    { State := Fin 2 × Fin 2, states := Finset.univ, prob := prob (1 / 2), prob_pos := prob_pos ⟨by norm_num, by norm_num⟩
      bad := fun s b => b = s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, 0), rfl⟩, ⟨(b + 1, 0), by fin_cases b <;> decide⟩⟩
      standing_split := fun L => by simp
      animal_lower := fun _ _ h _ => absurd h (show ¬ (Kind.human = Kind.animal) by decide) }
    (.table (fun l s _ => welM g w l s) fun _ _ _ h => absurd trivial h)
    (N := { checks := fun _ _ _ => False, needs := fun _ _ => ∅
            power := fun l _ _ h => if h = Sum.inr () then pw l else 0
            power_nonneg := fun l _ _ h => by
              split_ifs
              exacts [(hpw l).1, le_rfl]
            power_total := fun l _ _ H => by
              rw [Finset.sum_ite_eq']
              split_ifs
              exacts [(hpw l).2, zero_le_one] })

noncomputable abbrev exposureM {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) :
    Exposure (contractM F g w pw hpw) where
  exposed s _ := s.1 = 1
  p := 1 / 2
  uniform _ := by
    rw [Finset.sum_filter]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
    ring
  inhabited := ⟨(0, 0)⟩

theorem givesM {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (l : L) :
    (exposureM F g w pw hpw).Gives l (g l) (w l) := by
  intro s b
  by_cases h : s.1 = 1 <;> simp [h, welM]

theorem co_M {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (cap : world.Being → Prop)
    (l : (contractM F g w pw hpw).Law) : CO (contractM F g w pw hpw) cap l := by
  intro b _ s s' h
  have h1 : s.1 = s'.1 := (h s.1).1 rfl
  show welM g w l s = welM g w l s'
  simp [welM, h1]

noncomputable def capLawsM (grid : Finset ℝ) (hne : grid.Nonempty) (h01 : ∀ x ∈ grid, 0 ≤ x ∧ x ≤ 1)
    (gain harm : ℝ → ℝ) : CapLaws (exposureM (grid : Set ℝ) gain (fun x => gain x - harm x) pw pw_mem) where
  d := .economic
  grid := grid
  grid_nonempty := hne
  law x := x
  gain := gain
  harm := harm
  feasible _ hx := hx
  gives x _ := givesM _ _ _ _ _ x
  capped x hx _ h := by
    show (if h = Sum.inr () then pw x else 0) ≤ x
    split_ifs
    · rw [pw_eq (h01 x hx).1 (h01 x hx).2]
    · exact (h01 x hx).1
  binds x hx := ⟨(0, 0), Sum.inr (), by
    show (if (Sum.inr () : Fin 2 ⊕ Unit) = Sum.inr () then pw x else 0) = x
    rw [ite_eq_left rfl, pw_eq (h01 x hx).1 (h01 x hx).2]⟩

noncomputable abbrev KAm := capLawsM gridA gridA_ne gridA_01 gainA harmA

noncomputable abbrev CAm := contractM (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem

theorem scaleAm : ScaleAndHarm KAm :=
  ⟨fun _ _ _ _ h => h, fun x _ => by simp only [KAm, capLawsM, harmA]; positivity⟩

theorem consistent_misuse :
    ScaleAndHarm KAm ∧ KAm.utilCap = 1 / 2 ∧ ¬ CAm.Justified (1 : ℝ) ∧ CAm.Justified (1 / 2 : ℝ) ∧
      CAm.Justified (1 / 4 : ℝ) := by
  have hcap : KAm.utilCap = 1 / 2 := optA.1 (highCap_mem _ _ gridA_ne)
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have only : ∀ l ∈ CAm.feasible, ∃ x ∈ KAm.grid, l = KAm.law x := fun l hl => ⟨l, hl, rfl⟩
  refine ⟨scaleAm, hcap, fun hJ => ?_, ?_, ?_⟩
  · have h1 := KAm.justified_le_utilCap scaleAm (x := 1) (by simp [KAm, capLawsM, gridA]) hJ
    rw [hcap] at h1
    norm_num at h1
  · have h := KAm.lowCap_justified scaleAm hp hp1 only chooser_id strictMono_id
    have e : KAm.law (lowCap (capValue id (1 / 2 : ℝ) KAm.gain KAm.harm) KAm.grid KAm.grid_nonempty) =
        (1 / 2 : ℝ) := optA.1 (lowCap_mem _ _ gridA_ne)
    rw [e] at h
    exact h
  · have hanti : StrictAntiOn (fun x => KAm.gain x - KAm.harm x) (KAm.grid : Set ℝ) := by
      intro a ha b hb hab
      simp only [KAm, capLawsM, gridA, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      simp only [KAm, capLawsM, gainA, harmA]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | (norm_num at hab; done) | norm_num
    have h := KAm.maximinCap_justified (fun x _ => by simp only [KAm, capLawsM, harmA]; positivity) hanti hp only
    have e : KAm.law (KAm.grid.min' KAm.grid_nonempty) = (1 / 4 : ℝ) := by
      show gridA.min' gridA_ne = 1 / 4
      refine le_antisymm (Finset.min'_le _ _ (by simp [gridA])) (Finset.le_min' _ _ _ fun y hy => ?_)
      simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> norm_num
    rw [e] at h
    exact h

theorem consistent_misuse_G (cap : world.Being → Prop) :
    ¬ JustifiedF CAm cap (kG CAm) (1 : ℝ) ∧ JustifiedF CAm cap (kG CAm) (1 / 2 : ℝ) ∧
      JustifiedF CAm cap (kG CAm) (1 / 4 : ℝ) := by
  have h := consistent_misuse
  have hco : ∀ l, CO CAm cap l := co_M _ _ _ _ _ cap
  have e := justifiedG_iff_core cap hco
  exact ⟨fun hj => h.2.2.1 ((e _).1 hj), (e _).2 h.2.2.2.1, (e _).2 h.2.2.2.2⟩

noncomputable abbrev KBm := capLawsM gridB gridB_ne gridB_01 gainB harmB

noncomputable abbrev CBm := contractM (gridB : Set ℝ) gainB (fun x => gainB x - harmB x) pw pw_mem

theorem gain_mono_needed_misuse :
    (∀ x ∈ KBm.grid, 0 ≤ KBm.harm x) ∧ ¬ MonotoneOn KBm.gain (KBm.grid : Set ℝ) ∧ CBm.Justified (1 : ℝ) ∧
      KBm.utilCap < 1 := by
  have g1 : gainB 1 = 0 := by simp [gainB]
  have g2 : gainB (1 / 2) = 10 := by norm_num [gainB]
  have k1 : harmB 1 = 0 := by simp [harmB]
  have k2 : harmB (1 / 2) = 11 := by norm_num [harmB]
  refine ⟨fun x hx => ?_, fun hm => ?_, ⟨by simp [gridB], fun l hl hs => ?_⟩, ?_⟩
  · simp only [KBm, capLawsM, gridB, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · rw [k2]; norm_num
    · rw [k1]
  · have := hm (show (1 / 2 : ℝ) ∈ (KBm.grid : Set ℝ) by simp [KBm, capLawsM, gridB])
      (show (1 : ℝ) ∈ (KBm.grid : Set ℝ) by simp [KBm, capLawsM, gridB]) (by norm_num)
    simp only [KBm, capLawsM] at this
    rw [g1, g2] at this
    norm_num at this
  · have hl' : l = 1 / 2 ∨ l = 1 := by simpa [gridB] using hl
    rcases hl' with rfl | rfl
    · rw [Exposure.superior_iff _ (givesM _ _ _ _ _ (1 / 2 : ℝ)) (givesM _ _ _ _ _ (1 : ℝ))] at hs
      have h1 := hs.1 _ (chooser_min (gainB 1 - harmB 1))
      have h2 := lv_min_lt (g' := gainB (1 / 2)) (w' := gainB (1 / 2) - harmB (1 / 2)) (p := 1 / 2)
        (by norm_num) (by norm_num) (show gainB 1 - harmB 1 ≤ gainB 1 by rw [k1]; norm_num)
        (by rw [g1, g2, k1, k2]; norm_num)
      exact absurd h1 (not_le.2 h2)
    · exact superior_irrefl _ hs
  · have hcap : KBm.utilCap = 1 / 2 := optB.1 (highCap_mem _ _ gridB_ne)
    rw [hcap]
    norm_num

theorem gain_mono_needed_misuse_G (cap : world.Being → Prop) : JustifiedF CBm cap (kG CBm) (1 : ℝ) :=
  (justifiedG_iff_core cap (co_M _ _ _ _ _ cap) _).2 gain_mono_needed_misuse.2.2.1

end Conc
end MisuseConduct
end Lex
