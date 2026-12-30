import Lex.BareBirths
import Lex.BareHoldingKept

namespace Lex.BareBirthsLimit

open Finset Contract Filter
open Lex.Checks.TwoOffices (world)
open SmallTable (mk)
open BareBirths (Births livesSaved birthsLost savedSet)

theorem order_of_only {W : World} {C : Contract W} {L : C.Law} (h : ∀ l, C.Justified l ↔ l = L) (compt : C.State → W.Being → Prop)
    (t : ℝ) : OrderOfDecision C id {l | C.Justified l} compt t = {L} := by
  ext l
  refine ⟨fun hl => (h l).1 hl.1, fun hl => ?_⟩
  rw [Set.mem_singleton_iff] at hl
  subst hl
  refine ⟨(h l).2 rfl, fun k hk hd => ?_⟩
  obtain ⟨-, Q, -, h1, h2⟩ := hd
  rw [(h k).1 hk] at h1
  exact h2 h1

namespace Third

inductive Law | ban | permit | bonus
  deriving DecidableEq

open Law

noncomputable def w (l : Law) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | ban => BareBirths.Table.w 80 (fun _ => 80) 1 false s b
  | permit => BareBirths.Table.w 80 (fun _ => 80) 1 true s b
  | bonus => (![78, 0, 30, 80, 80] : Fin 5 → ℝ) b

def fr (l : Law) (b : Fin 5) : Prop := l = permit ∨ b ≠ 2

noncomputable abbrev cB : Contract world := mk w fr

theorem births : Births (C := cB) ban permit (2 : Fin 5) (4 : Fin 5) ({0, 3} : Finset (Fin 5)) ({3} : Finset (Fin 5))
    (fun _ => 50) (fun _ => 80) (fun _ (b : Fin 5) => if b = 3 then 80 else 1) 0 := by
  have H := BareBirths.Table.births (ℓ := 80) (c := 1) (e := fun _ => 80) fun _ => Or.inr rfl
  exact ⟨⟨H.case.two, H.case.xO, H.case.iO, H.case.her, H.case.inside, H.case.others, H.case.rest⟩, H.sub, H.unborn, H.ended⟩

theorem permit_beats_ban : cB.Superior permit ban := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    have m1 : φ 30 ≤ φ 80 := hφ.1 (by norm_num)
    have m2 : φ 79 ≤ φ 80 := hφ.1 (by norm_num)
    norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five]
    linarith
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five]

theorem bonus_beats_permit : cB.Superior bonus permit := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    have := (General.Thresholds.pair_iff (a := 0) (b := 80) (a' := 30) (b' := 78)).2 ⟨by norm_num, by norm_num⟩ φ hφ
    norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five]
    linarith
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five]

theorem only_bonus (l : cB.Law) : cB.Justified l ↔ l = bonus := by
  change Law at l
  constructor
  · intro h
    cases l
    · exact absurd permit_beats_ban (h.2 permit (Set.mem_univ _))
    · exact absurd bonus_beats_permit (h.2 bonus (Set.mem_univ _))
    · rfl
  · rintro rfl
    refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
    obtain ⟨T, hT⟩ := hs.1.exists
    have := hT id chooser_id
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    change Law at k
    cases k
    · norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five] at this
    · norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five] at this
    · exact superior_irrefl _ hs

end Third

theorem not_derivable_with_births : ∃ C : Contract world, ∃ ban permit bonus : C.Law,
    Births ban permit (2 : Fin 5) (4 : Fin 5) ({0, 3} : Finset (Fin 5)) ({3} : Finset (Fin 5)) (fun _ => 50) (fun _ => 80)
      (fun _ (b : Fin 5) => if b = 3 then 80 else 1) 0 ∧ C.Superior permit ban ∧
    ¬ C.free bonus (2 : Fin 5) () ∧ (∀ s, C.welfare bonus s (2 : Fin 5) + 50 = C.welfare permit s (2 : Fin 5)) ∧
    ∀ compt t, OrderOfDecision C id {l | C.Justified l} compt t = {bonus} := by
  refine ⟨Third.cB, Third.Law.ban, Third.Law.permit, Third.Law.bonus, Third.births, Third.permit_beats_ban, ?_, fun s => ?_,
    fun compt t => order_of_only Third.only_bonus compt t⟩
  · rintro (h | h)
    · cases h
    · exact h rfl
  · show (30 : ℝ) + 50 = 80; norm_num

theorem Third.count : birthsLost Third.cB ({3} : Finset (Fin 5)) (fun _ (b : Fin 5) => if b = 3 then (80 : ℝ) else 1) =
    livesSaved Third.cB (4 : Fin 5) fun _ => 80 := by
  have e1 : livesSaved Third.cB (4 : Fin 5) (fun _ => 80) = 3 := by
    show ∑ _s ∈ (univ : Finset (Fin 3)) with (0 : ℝ) < 80, (1 : ℝ) * 1 = 3
    rw [Finset.filter_true_of_mem fun _ _ => by norm_num]; norm_num
  rw [e1]
  show ∑ j ∈ (univ : Finset (Fin 3)) ×ˢ ({3} : Finset (Fin 5)) with (0 : ℝ) < (if j.2 = 3 then (80 : ℝ) else 1), (1 : ℝ) * 1 = 3
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_singleton, Fin.sum_univ_three]
  norm_num

namespace Suffers

noncomputable def w (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l = true ∧ b = 4 then -1 else BareBirths.Table.w 80 (fun _ => 80) 1 l s b

noncomputable abbrev cU : Contract world := mk w BarePregnancy.Fear.fr

theorem kept (compt : cU.State → world.Being → Prop) (t : ℝ) :
    (false : cU.Law) ∈ OrderOfDecision cU id {l | cU.Justified l} compt t := by
  have hneg : ∀ l : Bool, negS cU l = fun s b => min (w l s b) 0 := fun l => by
    funext s b
    show -max (-(w l s b)) 0 = min (w l s b) 0
    rw [← min_neg_neg, neg_neg, neg_zero]
  have hv : ∀ (T : ℕ) (φ : ℝ → ℝ) (u : Fin 3 → Fin 5 → ℝ), valueP cU T φ u = ∑ s : Fin 3, ∑ b : Fin 5, φ (u s b) :=
    fun T φ u => by
      unfold Contract.valueP
      rw [Checks.TwoOffices.upto_eq T]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
        show (1 : ℝ) * 1 * φ _ = _
        rw [one_mul, one_mul]
  refine BareHoldingKept.kept_everywhere (c := 0) (Set.mem_univ _) (fun k _ hk => Eventually.of_forall fun T => ?_) (fun k _ hk => ?_)
    compt t
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    change Bool at k
    cases k
    · exact absurd rfl hk
    · norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five, min_def]
  · rw [hneg, hneg]
    change Bool at k
    cases k
    · exact absurd rfl hk
    · refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
      · rw [hv, hv]
        have m : φ (-1) ≤ φ 0 := hφ.1 (by norm_num)
        norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five]
        linarith
      · rw [hv, hv]
        norm_num [w, BareBirths.Table.w, Fin.sum_univ_three, Fin.sum_univ_five]

end Suffers

section General

variable {W : World} {C : Contract W}

namespace GeneralBan

open BarePregnancy (Fear.w)

def fr (l : Bool) (b : Fin 5) : Prop := l = true ∨ (b ≠ 2 ∧ b ≠ 3)

noncomputable abbrev cB : Contract world := mk Fear.w fr

theorem ban_passes (compt : cB.State → world.Being → Prop) : FreedomTest cB compt false := by
  intro b x hx k _ he
  exfalso
  change Bool at k
  cases k
  · exact hx he.frees
  · have h2 : ¬ cB.free false (2 : Fin 5) () := by rintro (h | h); exacts [Bool.noConfusion h, h.1 rfl]
    have h3 : ¬ cB.free false (3 : Fin 5) () := by rintro (h | h); exacts [Bool.noConfusion h, h.2 rfl]
    exact GroupLift.not_exactLift_of_two (C := cB) (l := false) (l' := true) (b := (2 : Fin 5)) (c := (3 : Fin 5)) (x := ())
      (y := ()) (by simp) h2 h3 (Or.inl rfl) (Or.inl rfl) b x he

theorem justified_ban : cB.Justified false := by
  refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
  change Bool at k
  cases k
  · exact superior_irrefl _ hs
  · obtain ⟨T, hT⟩ := hs.1.exists
    have := hT _ (chooser_min 11)
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    norm_num [Fear.w, Fin.sum_univ_three, Fin.sum_univ_five, min_def] at this

theorem kept (compt : cB.State → world.Being → Prop) (t : ℝ) :
    (false : cB.Law) ∈ OrderOfDecision cB id {l | cB.Justified l} compt t := by
  refine ⟨justified_ban, fun k _ hd => ?_⟩
  obtain ⟨-, Q, hQ, h1, h2⟩ := hd
  have h0 : ∀ l : Bool, negS cB l = fun _ _ => 0 := fun l => SmallTable.negS_zero fun s b => by
    cases l <;> fin_cases s <;> fin_cases b <;> norm_num [Fear.w]
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · refine h2 fun m _ hs => ?_
    rw [show id (negS cB m) = fun _ _ => 0 from h0 m, show id (negS cB false) = fun _ _ => 0 from h0 false] at hs
    exact absurd hs (CoreOD.superiorP_irrefl _)
  · exact h2 (ban_passes compt)
  · exact h2 (SmallTable.rights _)
  · have ht : t ≤ 0 := by
      have h4 := h1 (0 : Fin 3) (4 : Fin 5)
      have h5 := h1 (0 : Fin 3) (3 : Fin 5)
      change t ≤ Fear.w k 0 4 at h4
      change t ≤ Fear.w k 0 3 at h5
      change Bool at k
      cases k
      · norm_num [Fear.w] at h5; exact h5
      · norm_num [Fear.w] at h4; exact h4
    refine h2 fun s b => ht.trans ?_
    show (0 : ℝ) ≤ Fear.w false s b
    change Fin 3 at s; change Fin 5 at b
    fin_cases s <;> fin_cases b <;> norm_num [Fear.w]

end GeneralBan

theorem general_ban_not_kept {ι : Type*} {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law} {ban free : C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ} (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free ban (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C ban (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hsum : ∃ᶠ T in atTop, GroupLift.change C T ban free ≤ ∑ i ∈ I, GroupLift.change C T ban (L i) ∧
      0 ≤ GroupLift.change C T ban free)
    (hj : C.Justified free) (hF : FreedomTest C compt free) (hR : RightsTestR C id free)
    (hS : SufferingTest C id {l | C.Justified l} free) (hfl : Floor C t ban → Floor C t free) :
    ban ∉ OrderOfDecision C id {l | C.Justified l} compt t := by
  have hno : ¬ FreedomTest C compt ban := GroupLift.fails_of_sum hI hx hl hf hsum
  rintro ⟨-, hd⟩
  refine hd free hj ⟨?_, FreedomTest C compt, by simp [odTests], hF, hno⟩
  intro Q hQ
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  exacts [fun _ => hS, fun _ => hF, fun _ => hR, hfl]

end General

#print axioms Third.births
#print axioms Third.only_bonus
#print axioms not_derivable_with_births
#print axioms Third.count
#print axioms Suffers.kept
#print axioms GeneralBan.kept
#print axioms general_ban_not_kept

end Lex.BareBirthsLimit
