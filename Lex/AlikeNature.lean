import Lex.AlikeReading
import Lex.NatureFreeOrder

open Finset

namespace Lex.AlikeNature

open Contract AlikeEligible AlikeReading MinCascade CoreOD NatureFreeOrder
open Lex.Checks.TwoOffices (world kindT)

def pain (l : Fin 5) (s : Fin 4) (b : Fin 5) : ℝ :=
  if l = 3 ∧ b = 0 ∧ (s = 0 ∨ s = 1) ∨ l = 4 ∧ b = 1 ∧ (s = 0 ∨ s = 2) then 4 else 0

theorem pain_nonneg (l : Fin 5) (s : Fin 4) (b : Fin 5) : 0 ≤ pain l s b := by unfold pain; split_ifs <;> norm_num

def fare (l : Fin 5) : ℝ := if l.val < 3 then 1 else 0

def H (l : Fin 5) (b : Fin 5) : Prop := (l = 1 → b ≠ 1) ∧ (l = 2 → b ≠ 0)

noncomputable abbrev cn : Contract world :=
  Assemble.assemble (Fin 5) Set.univ
    { State := Fin 4, states := Finset.univ, bad := par q4, prob := fun _ => 1, prob_pos := fun _ => one_pos
      some_bad := fun s => ⟨if q4 s then 0 else 1, by unfold par; split_ifs <;> decide⟩
      some_good := fun s => ⟨if q4 s then 1 else 0, trivial, by unfold par; split_ifs <;> decide⟩
      bad_possible := fun b _ => by
        have e₁ : par q4 0 b ↔ b.val % 2 = 0 := by simp [par, q4]
        have e₂ : par q4 2 b ↔ b.val % 2 = 1 := by simp [par, q4]
        rcases Nat.mod_two_eq_zero_or_one b.val with h | h
        · exact ⟨⟨0, e₁.2 h⟩, 2, fun k => by have := e₂.1 k; omega⟩
        · exact ⟨⟨2, e₂.2 h⟩, 0, fun k => by have := e₁.1 k; omega⟩
      animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l _ _ => fare l, suffering := pain
      share := fun l s b => fare l + pain l s b, good := fun _ x _ => x, env := fun _ _ _ _ => 1
      use := fun _ _ _ _ => 100
      regen := fun _ x => x + 100, suffering_nonneg := pain_nonneg
      share_nonneg := fun l s b => add_nonneg (by unfold fare; split_ifs <;> norm_num) (pain_nonneg l s b)
      welfare_eq := fun _ _ _ => by ring, good_mono_share := fun _ _ _ _ h => h
      regen_mono := fun _ _ _ h => by simpa using h
      budget := fun l s _ _ g _ => by
        have k : ∀ b ∈ g, fare l + pain l s b ≤ 5 := fun b _ => by
          unfold fare pain; split_ifs <;> norm_num
        have h := Finset.sum_le_card_nsmul g _ 5 k
        have c : (g.card : ℝ) ≤ 5 := by exact_mod_cast (Finset.card_le_univ g).trans_eq (Fintype.card_fin 5)
        rw [nsmul_eq_mul] at h
        linarith }
    (N := { holds := fun l b _ => H l b })

theorem welfare_free (l : Fin 5) : cn.NatureFree (fun _ => True) l := fun _ _ _ _ _ => rfl

theorem justified_iff (l : Fin 5) : cn.Justified l ↔ l.val < 3 := by
  have hv : ∀ (k : Fin 5) (T : ℕ) (φ : ℝ → ℝ), cn.value T φ k = 20 * φ (fare k) := fun k T φ => by
    have hu : (world).upto T = (Finset.univ : Finset (Fin 5)) :=
      Finset.ext fun b => iff_of_true (((world).mem_upto).2 (Nat.zero_le T)) (Finset.mem_univ _)
    have e : cn.value T φ k = ∑ _s : Fin 4, ∑ _b : Fin 5, φ (fare k) := by
      show ∑ s : Fin 4, ∑ b ∈ (world).upto T, (1 : ℝ) * 1 * φ (fare k) = _
      rw [hu]; simp only [one_mul]
    rw [e]; simp; ring
  constructor
  · intro h
    by_contra hn
    refine h.2 0 (Set.mem_univ _) ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [hv, hv]
      have := hφ.1 (show fare l ≤ fare 0 by simp [fare, hn])
      linarith
    · rw [hv, hv]; simp [fare, hn]
  · refine fun h => ⟨Set.mem_univ _, fun k _ hk => ?_⟩
    obtain ⟨-, φ, hφ, hlt⟩ := hk
    obtain ⟨T, hT⟩ := hlt.exists
    rw [hv, hv] at hT
    have := hφ.1 (show fare k ≤ fare l by unfold fare; rw [ite_eq_left h]; split_ifs <;> norm_num)
    linarith

theorem suffering_free (l : Fin 5) (h : cn.Justified l) : SufferingNatureFree cn (fun _ => True) l := by
  have h' := (justified_iff l).1 h
  have e : ∀ s b, pain l s b = 0 := fun s b => by
    unfold pain; rw [ite_eq_right]; rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp at h'
  exact fun b _ s s' _ => (e s b).trans (e s' b).symm

open Classical in

theorem alike : AlikeV cn (0 : Fin 5) (1 : Fin 5) :=
  alikeV_of_swapOf (C := cn) rfl
    { act := (Equiv.swap 1 2).trans (Equiv.swap 3 4)
      τ := Equiv.swap 1 2
      prob_τ := fun _ => rfl
      capable_σ := fun _ => Iff.rfl
      feasible_act := fun _ => Iff.rfl
      welfare_act := fun l _ _ => by
        show fare _ = fare l
        fin_cases l <;> simp [fare, Equiv.swap_apply_def]
      suffering_act := fun l s c => by
        show pain _ _ c = pain l s _
        fin_cases l <;> fin_cases s <;> fin_cases c <;> simp [pain, Equiv.swap_apply_def]
      holds_act := fun l c _ => by
        show H _ c ↔ H l _
        fin_cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
      power_act := fun _ _ _ _ => rfl }

theorem apg (l : Fin 5) (s : Fin 4) (b : Fin 5) : cn.apgProfile (fun _ => True) (negS cn l) s b =
    if l = 3 ∧ b = 0 ∧ q4 s = true then -4 else if l = 4 ∧ b = 1 then -2 else 0 := by
  unfold Contract.apgProfile
  rw [ite_eq_left trivial]
  refine (conductPart_mk4 (loss := fun _ _ _ => 0) (h0 := fun _ _ _ => le_rfl) (H := fun _ _ => True)
    (negS cn l) s b).trans ?_
  show (if q4 s then (-pain l 0 b + -pain l 1 b) / 2 else (-pain l 2 b + -pain l 3 b) / 2) = _
  fin_cases l <;> fin_cases s <;> fin_cases b <;> simp [pain, q4] <;> norm_num

theorem not_alikeR {b : Fin 5} (hb : b ≠ 1) :
    ¬ AlikeR cn (cn.apgProfile fun _ => True) (1 : Fin 5) b := by
  classical
  rintro ⟨-, -, ⟨m⟩⟩
  obtain ⟨l', -, h⟩ := m.fwd 4 (Set.mem_univ _)
  obtain ⟨s', hs⟩ := m.symm.exists_left (0 : Fin 4)
  have e : cn.apgProfile (fun _ => True) (negS cn l') s' b = cn.apgProfile (fun _ => True) (negS cn 4) (0 : Fin 4) _ :=
    congrArg (·.2.2) (h.obs _ s' hs b)
  rw [apg, apg, @Equiv.swap_apply_right _ (fun _ _ => Classical.propDecidable _)] at e
  revert e
  split_ifs <;> simp_all

theorem law1 : RightsTestAll cn (cn.apgProfile fun _ => True) (1 : Fin 5) ∧ ¬ RightsTestAll cn id (1 : Fin 5) ∧
    ¬ RightsTestR cn (cn.apgProfile fun _ => True) (1 : Fin 5) ∧ ¬ RightsTest cn (1 : Fin 5) := by
  have hp : ¬ RightsTest cn (1 : Fin 5) := not_rightsTest_of_alike cn (r := ()) (AlikeR.alikeAt alike (Set.mem_univ _))
    trivial trivial (show H 1 0 by simp [H]) (show ¬ H 1 1 by simp [H])
  refine ⟨fun r b b' _ _ hal => ?_, fun k => (show ¬ H 1 1 by simp [H]) ((k () 0 1 trivial trivial alike).1
    (show H 1 0 by simp [H])), fun k => hp ((rightsTestR_apg_iff_of_natureFree (fun l _ => welfare_free l) suffering_free
      ((justified_iff 1).2 (by decide))).1 k), hp⟩
  by_cases h : b = 1
  · subst h
    by_cases h' : b' = 1
    · subst h'; exact Iff.rfl
    · exact absurd hal (not_alikeR h')
  · by_cases h' : b' = 1
    · subst h'; exact absurd ((alikeR_equivalence _ _).symm hal) (not_alikeR h)
    · exact iff_of_true (show H 1 b from ⟨fun _ => h, fun e => absurd e (by decide)⟩)
        (show H 1 b' from ⟨fun _ => h', fun e => absurd e (by decide)⟩)

theorem order_differs (compt : cn.State → (world).Being → Prop) (t : ℝ) :
    (∀ l ∈ cn.feasible, cn.NatureFree (fun _ => True) l) ∧
      (∀ l, cn.Justified l → SufferingNatureFree cn (fun _ => True) l) ∧
      (1 : Fin 5) ∈ OrderAll cn (cn.apgProfile fun _ => True) (JG cn fun _ => True) compt t ∧
      (1 : Fin 5) ∉ OrderAll cn id (StepOrder.J cn) compt t := by
  have e : JG cn (fun _ => True) = StepOrder.J cn := JG_eq_of_natureFree fun l _ => welfare_free l
  have j1 : cn.Justified (1 : Fin 5) := (justified_iff 1).2 (by decide)
  have j0 : cn.Justified (0 : Fin 5) := (justified_iff 0).2 (by decide)
  have n0 : ∀ l : Fin 5, l.val < 3 → negS cn l = fun _ _ => 0 := fun l h => by
    funext s b
    show -pain l s b = 0
    unfold pain; rw [ite_eq_right, neg_zero]; rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp at h
  have hS : ∀ (A) (l : Fin 5), cn.Justified l → SufferingTest cn A (StepOrder.J cn) l := fun A l hl =>
    OrderOnSplits.sufferingTest_of_negS_eq cn A fun l' (hl' : cn.Justified l') =>
      (n0 l' ((justified_iff l').1 hl')).trans (n0 l ((justified_iff l).1 hl)).symm
  have hF : ∀ l : Fin 5, FreedomTest cn compt l := fun l => freedomTest_of_free cn fun _ _ => trivial
  have hQ : ∀ l : Fin 5, cn.Justified l → (Floor cn t l ↔ t ≤ 1) := fun l hl => by
    have h := (justified_iff l).1 hl
    constructor
    · intro k; have := k (0 : Fin 4) (0 : Fin 5); change t ≤ fare l at this; rwa [fare, ite_eq_left h] at this
    · intro k s b; show t ≤ fare l; rwa [fare, ite_eq_left h]
  refine ⟨fun l _ => welfare_free l, suffering_free, ?_, ?_⟩
  · rw [e]
    refine ⟨j1, fun b hb hd => ?_⟩
    obtain ⟨-, P, hP, hPb, hP1⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hP1 (hS _ _ j1)
    · exact hP1 (hF _)
    · exact hP1 law1.1
    · exact hP1 ((hQ _ j1).2 ((hQ b hb).1 hPb))
  · intro h
    have r0 : RightsTestAll cn id (0 : Fin 5) := fun _ b b' _ _ _ =>
      iff_of_true (show H 0 b by simp [H]) (show H 0 b' by simp [H])
    refine h.2 0 j0 ⟨fun P hP _ => ?_, RightsTestAll cn id, by simp, r0, law1.2.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hS _ _ j0
    · exact hF _
    · exact r0
    · rename_i k; exact (hQ _ j0).2 ((hQ _ j1).1 k)

end Lex.AlikeNature

#print axioms Lex.AlikeNature.order_differs
