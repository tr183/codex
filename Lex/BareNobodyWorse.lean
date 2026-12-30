import Lex.ReadingsDerived
import Lex.Simplicity
import Lex.ResidueRules
import Lex.DrawStatewise
import Lex.SmallTable

namespace Lex.BareNobodyWorse

open Contract Finset Filter

variable {W : World} {C : Contract W}

theorem disapproval_iff {l l' : C.Law} {b : W.Being} :
    (∃ D : Disapproval C, D.Only l l' b) ↔ ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c := by
  refine ⟨fun ⟨D, h⟩ => D.welfare_le_of_only h, fun h => ⟨⟨C.welfare, fun _ _ _ => 0, fun _ _ _ => le_rfl,
    fun _ _ _ => (add_zero _).symm⟩, fun s c hc => ?_⟩⟩
  show C.welfare l s c - C.welfare l' s c ≤ 0 - 0
  linarith [h s c hc]

theorem simpler_iff {l l' : C.Law} :
    (∃ K : Simplicity.Complexity C, Simplicity.SimplerSame K l' l) ↔ C.ParetoBetter l' l := by
  classical
  refine ⟨fun ⟨_, h⟩ => h.paretoBetter, fun h => ?_⟩
  refine ⟨⟨fun k s b => max (C.welfare k s b) (max (C.welfare l s b) (C.welfare l' s b)),
    fun k s b => max (C.welfare k s b) (max (C.welfare l s b) (C.welfare l' s b)) - C.welfare k s b,
    fun k s b => sub_nonneg.2 (le_max_left _ _), fun k s b => by ring⟩, fun s b => ?_, fun s b => ?_, ?_⟩
  · show max _ _ = max _ _
    rw [max_eq_right (h.1 s b), max_eq_right (h.1 s b), max_eq_right le_rfl]
  · show max _ _ - _ ≤ max _ _ - _
    rw [max_eq_right (h.1 s b), max_eq_right (h.1 s b), max_eq_right le_rfl]
    linarith [h.1 s b]
  · obtain ⟨s, b, hb⟩ := h.2
    refine ⟨s, b, ?_⟩
    show max _ _ - _ < max _ _ - _
    rw [max_eq_right (h.1 s b), max_eq_right (h.1 s b), max_eq_right le_rfl]
    linarith

theorem excess_iff {l l' : C.Law} :
    (∃ (L : Ledger C) (x : C.State → W.Being → ℝ), Excess L l l' x) ↔
      C.act l = C.act l' ∧ ∀ s b, C.welfare l' s b ≤ C.welfare l s b := by
  constructor
  · rintro ⟨L, x, h⟩
    refine ⟨h.same_conduct, fun s b => ?_⟩
    rw [L.welfare_eq, L.welfare_eq, ← h.same_conduct, h.burden_eq, ← h.same_receipt]
    linarith [h.extra_nonneg s b]
  · rintro ⟨ha, h⟩
    exact ⟨⟨fun _ _ _ => 0, fun k s b => -C.welfare k s b, fun _ _ _ => 0, fun k s b => by ring⟩,
      fun s b => C.welfare l s b - C.welfare l' s b, ha, fun _ _ => rfl, fun s b => by
        show -C.welfare l' s b = -C.welfare l s b + (C.welfare l s b - C.welfare l' s b)
        ring, fun s b => sub_nonneg.2 (h s b)⟩

theorem appeal_iff {lA lF : C.Law} :
    Nonempty (ResidueRules.AppealOption C lA lF) ↔ ∀ s b, C.welfare lF s b ≤ C.welfare lA s b :=
  ⟨fun ⟨h⟩ s b => by rw [h.welfare_eq]; linarith [h.gain_nonneg s b], fun h =>
    ⟨⟨fun s b => C.welfare lA s b - C.welfare lF s b, fun s b => sub_nonneg.2 (h s b), fun s b => by ring⟩⟩⟩

theorem choice_iff {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} :
    (∃ p g : ℝ, Contract.Choice C l s b a a' p g ∧ g < 0) ↔ C.payoffIf l s b a < C.payoffIf l s b a' :=
  ⟨fun ⟨p, g, h, hg⟩ => by rw [h.pay_a, h.pay_a']; linarith, fun h =>
    ⟨C.payoffIf l s b a', C.payoffIf l s b a - C.payoffIf l s b a', ⟨by ring, rfl⟩, by linarith⟩⟩

theorem better {l l' : C.Law} (h : C.ParetoBetter l' l) (hf : l' ∈ C.feasible) :
    (C.Superior l' l ∧ ¬ C.Justified l) ∧
      ∀ cap : W.Being → Prop, C.SuperiorAPG cap l' l ∧ ¬ C.JustifiedAPG cap l :=
  ⟨⟨superior_of_paretoBetter h, not_justified_of_superior hf (superior_of_paretoBetter h)⟩, fun cap =>
    ⟨ReadingsDerived.superiorAPG_of_paretoBetter cap h,
      fun hj => hj.2 l' hf (ReadingsDerived.superiorAPG_of_paretoBetter cap h)⟩⟩

theorem delete {l : C.Law} {m : C.Measure} (hl : l ∈ C.feasible) (hm : C.inForce l m)
    (h : C.ParetoBetter (C.without l m) l) :
    C.without l m ∈ C.feasible ∧ (C.Superior (C.without l m) l ∧ ¬ C.Justified l) ∧
      ∀ cap : W.Being → Prop, C.SuperiorAPG cap (C.without l m) l ∧ ¬ C.JustifiedAPG cap l :=
  ⟨C.without_feasible l m hl hm, better h (C.without_feasible l m hl hm)⟩

theorem copies_weight {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h ≠ .animal) :
    (copies b : ℝ) * C.chance b = (copies h : ℝ) * C.chance h := by
  rw [Contract.copies_mul_chance, Contract.copies_mul_chance]
  exact C.persons_equal b h hb hh

theorem deletion_cost {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h ≠ .animal) {lK lD : C.Law}
    (hout : ∀ s c, c ≠ b → C.welfare lK s c = C.welfare lD s c) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lD =
      (copies h : ℝ) * C.chance h / copies b *
        ∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b)) := by
  classical
  have hc : (copies h : ℝ) * C.chance h / copies b = C.chance b := by
    have hp : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
    rw [← copies_weight (C := C) hb hh]
    field_simp
  refine eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  rw [hc, Finset.mul_sum]
  unfold Contract.value
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem b (W.mem_upto.2 hT)
    (fun c _ hcb => by rw [hout s c hcb]; ring)]
  ring

def Fixes {α : Type*} (C : Contract W) (prov : C.Law → α) (x y : C.Law) : Prop :=
  ∀ ms : List C.Measure, (∀ m, C.inForce (ms.foldl C.without x) m ↔ C.inForce (ms.foldl C.without y) m) ∧
    prov (ms.foldl C.without x) = prov (ms.foldl C.without y)

theorem fixes_sameProv {α : Type*} (prov : C.Law → α) : JointWitnessVI.SameProv C (Fixes C prov) where
  refl _ _ := ⟨fun _ => Iff.rfl, rfl⟩
  inForce _ _ m h := ((h []).1 m).1
  without _ _ m h ms := h (m :: ms)

theorem fixes_largest {α : Type*} (prov : C.Law → α) {P : C.Law → C.Law → Prop} (hP : JointWitnessVI.SameProv C P)
    (hs : ∀ x y, P x y → P y x) (hf : DrawStatewise.FixesProv prov P) {x y : C.Law} (h : P x y) : Fixes C prov x y := by
  intro ms
  induction ms generalizing x y with
  | nil => exact ⟨fun m => ⟨hP.inForce _ _ m h, hP.inForce _ _ m (hs _ _ h)⟩, hf _ _ h⟩
  | cons m ms ih => exact ih (hP.without _ _ m h)

theorem draw_iff {α : Type*} (prov : C.Law → α) {x y : C.Law} :
    (∃ f : (JointWitnessVI.coin C (Fixes C prov) (fixes_sameProv prov)).Law, f.1 0 = x ∧ f.1 1 = y) ↔
      Fixes C prov x y := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    exact f.2
  · exact fun h => ⟨⟨![x, y], h⟩, rfl, rfl⟩

theorem no_draw {α : Type*} (prov : C.Law → α) {x y : C.Law} (h : prov x ≠ prov y) :
    ¬ ∃ f : (JointWitnessVI.coin C (Fixes C prov) (fixes_sameProv prov)).Law, f.1 0 = x ∧ f.1 1 = y :=
  fun hf => h ((draw_iff prov).1 hf []).2

section Examples

open SmallTable

def w (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l then 5 else 4) else 7

theorem w_better : (mk w).ParetoBetter true false :=
  ⟨fun s b => by show w false s b ≤ w true s b; by_cases h : b = 0 <;> norm_num [w, h],
    0, (0 : Fin 5), by show w false 0 0 < w true 0 0; norm_num [w]⟩

example : (((mk w).Superior true false ∧ ¬ (mk w).Justified false) ∧
      ∀ cap, (mk w).SuperiorAPG cap true false ∧ ¬ (mk w).JustifiedAPG cap false) ∧
    (∃ K : Simplicity.Complexity (mk w), Simplicity.SimplerSame K true false) ∧
    ∃ D : Disapproval (mk w), D.Only false true (0 : Fin 5) :=
  ⟨better w_better trivial, simpler_iff.2 w_better, disapproval_iff.2 fun s c _ => w_better.1 s c⟩

example : ¬ ∃ f : (JointWitnessVI.coin (mk w) (Fixes (mk w) (fun l : Bool => l)) (fixes_sameProv _)).Law,
    f.1 0 = true ∧ f.1 1 = false := no_draw (C := mk w) (fun l : Bool => l) (by decide)

end Examples

end Lex.BareNobodyWorse

#print axioms Lex.BareNobodyWorse.disapproval_iff
#print axioms Lex.BareNobodyWorse.simpler_iff
#print axioms Lex.BareNobodyWorse.excess_iff
#print axioms Lex.BareNobodyWorse.appeal_iff
#print axioms Lex.BareNobodyWorse.choice_iff
#print axioms Lex.BareNobodyWorse.better
#print axioms Lex.BareNobodyWorse.delete
#print axioms Lex.BareNobodyWorse.copies_weight
#print axioms Lex.BareNobodyWorse.deletion_cost
#print axioms Lex.BareNobodyWorse.fixes_largest
#print axioms Lex.BareNobodyWorse.draw_iff
#print axioms Lex.BareNobodyWorse.no_draw
