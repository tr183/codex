import Lex.CaseLot

namespace Lex.PublicCoinLaw

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Classical

variable {W : World}

structure SameProv (C : Contract W) (P : C.Law → C.Law → Prop) : Prop where
  refl : ∀ x, P x x
  inForce : ∀ x y m, P x y → C.inForce x m → C.inForce y m
  without : ∀ x y m, P x y → P (C.without x m) (C.without y m)

theorem sum_coin {C : Contract W} (g : C.State × Fin 2 → ℝ) :
    ∑ st ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)), g st = ∑ s ∈ C.states, (g (s, 0) + g (s, 1)) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun s _ => Fin.sum_univ_two _

noncomputable def coinExt (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P) : Contract W where
  Law := {f : Fin 2 → C.Law // P (f 0) (f 1)}
  feasible := {f | ∀ n, f.1 n ∈ C.feasible}
  State := C.State × Fin 2
  states := C.states ×ˢ Finset.univ
  mem_states st := Finset.mem_product.2 ⟨C.mem_states _, Finset.mem_univ _⟩
  prob st := C.prob st.1 / 2
  prob_pos st := by have := C.prob_pos st.1; positivity
  bad st := C.bad st.1
  bad_actor st := C.bad_actor st.1
  some_bad st := C.some_bad st.1
  some_good st := C.some_good st.1
  bad_possible b hb := by
    obtain ⟨⟨s, h1⟩, ⟨s', h2⟩⟩ := C.bad_possible b hb
    exact ⟨⟨(s, 0), h1⟩, ⟨(s', 0), h2⟩⟩
  chance := C.chance
  chance_pos := C.chance_pos
  standing := C.standing
  standing_split := C.standing_split
  copies_equal := C.copies_equal
  persons_equal := C.persons_equal
  animal_lower := C.animal_lower
  welfare f st b := C.welfare (f.1 st.2) st.1 b
  suffering f st b := C.suffering (f.1 st.2) st.1 b
  share f st b := C.share (f.1 st.2) st.1 b
  good := C.good
  env f st := C.env (f.1 st.2) st.1
  use f st := C.use (f.1 st.2) st.1
  regen := C.regen
  suffering_nonneg f st b := C.suffering_nonneg _ _ _
  suffering_sentient f st b h := C.suffering_sentient _ _ _ h
  consents f st b := C.consents (f.1 st.2) st.1 b
  consents_party f st b h := C.consents_party _ _ _ h
  welfare_eq f st b := C.welfare_eq _ _ _
  good_mono_share := C.good_mono_share
  good_mono_env := C.good_mono_env
  use_nonneg f st := C.use_nonneg _ _
  env_nonneg f st := C.env_nonneg _ _
  env_step f st := C.env_step _ _
  regen_mono := C.regen_mono
  share_nonneg f st := C.share_nonneg _ _
  budget f st := C.budget _ _
  Action := C.Action
  act f st := C.act (f.1 st.2) st.1
  payoffIf f st := C.payoffIf (f.1 st.2) st.1
  malice f st := C.malice (f.1 st.2) st.1
  malice_nonneg f st := C.malice_nonneg _ _
  malice_good f st b h := C.malice_good _ _ _ h
  payoff_act f st := C.payoff_act _ _
  selfish st := C.selfish st.1
  self_interest f st b ha hs := C.self_interest _ _ _ ha hs
  mostly_selfish b hb := by
    have h := C.mostly_selfish b hb
    rw [Finset.sum_filter] at h ⊢
    rw [sum_coin, sum_coin]
    calc ∑ s ∈ C.states, (C.prob (s, (0 : Fin 2)).1 / 2 + C.prob (s, (1 : Fin 2)).1 / 2)
        = ∑ s ∈ C.states, C.prob s := Finset.sum_congr rfl fun s _ => by dsimp only; ring
      _ < 2 * ∑ s ∈ C.states, (if C.selfish s b then C.prob s else 0) := h
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun s _ => by dsimp only; split_ifs <;> ring
  holds f := C.holds (f.1 0)
  free f := C.free (f.1 0)
  Measure := C.Measure
  inForce f := C.inForce (f.1 0)
  without f m := ⟨fun n => C.without (f.1 n) m, hP.without _ _ _ f.2⟩
  without_feasible f m hf hm := fun n => C.without_feasible _ _ (hf n) (by
      fin_cases n
      · exact hm
      · exact hP.inForce _ _ _ f.2 hm)
  Office := C.Office
  Act := C.Act
  coercive := C.coercive
  checks f := C.checks (f.1 0)
  needs f := C.needs (f.1 0)
  power f st := C.power (f.1 st.2) st.1
  power_nonneg f st := C.power_nonneg _ _
  power_total f st := C.power_total _ _
  Level := C.Level
  Task := C.Task
  smaller := C.smaller
  scope := C.scope
  affected := C.affected
  able := C.able
  assigned f := C.assigned (f.1 0)
  smaller_scope := C.smaller_scope
  smaller_irrefl := C.smaller_irrefl
  able_scope := C.able_scope

def FixesProv {C : Contract W} {α : Type*} (prov : C.Law → α) (P : C.Law → C.Law → Prop) : Prop :=
  ∀ x y, P x y → prov x = prov y

structure ProvAgree (C : Contract W) (x y : C.Law) : Prop where
  holds : C.holds x = C.holds y
  free : C.free x = C.free y
  inForce : C.inForce x = C.inForce y
  checks : C.checks x = C.checks y
  needs : C.needs x = C.needs y
  assigned : C.assigned x = C.assigned y

def strip (C : Contract W) : C.Law → List C.Measure → C.Law
  | x, [] => x
  | x, m :: ms => strip C (C.without x m) ms

def ProvEq (C : Contract W) (x y : C.Law) : Prop :=
  ∀ ms : List C.Measure, ProvAgree C (strip C x ms) (strip C y ms)

theorem provEq_sameProv (C : Contract W) : SameProv C (ProvEq C) where
  refl x ms := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  inForce x y m h hx := by
    have e := (h []).inForce
    simp only [strip] at e
    rw [← e]; exact hx
  without x y m h ms := h (m :: ms)

theorem provEq_fixes (C : Contract W) :
    FixesProv C.holds (ProvEq C) ∧ FixesProv C.free (ProvEq C) ∧ FixesProv C.inForce (ProvEq C) ∧
      FixesProv C.checks (ProvEq C) ∧ FixesProv C.needs (ProvEq C) ∧ FixesProv C.assigned (ProvEq C) :=
  ⟨fun x y h => (h []).holds, fun x y h => (h []).free, fun x y h => (h []).inForce,
    fun x y h => (h []).checks, fun x y h => (h []).needs, fun x y h => (h []).assigned⟩

theorem publicCoin_law (C : Contract W) {x y : C.Law} (h : ProvEq C x y) :
    ∃ f : (coinExt C (ProvEq C) (provEq_sameProv C)).Law,
      f.1 0 = x ∧ f.1 1 = y ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).holds f = C.holds x ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).holds f = C.holds y ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).free f = C.free x ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).free f = C.free y ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).inForce f = C.inForce x ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).inForce f = C.inForce y ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).checks f = C.checks y ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).needs f = C.needs y ∧
      (coinExt C (ProvEq C) (provEq_sameProv C)).assigned f = C.assigned y ∧
      ∀ s n b, (coinExt C (ProvEq C) (provEq_sameProv C)).welfare f (s, n) b = C.welfare (f.1 n) s b := by
  refine ⟨⟨![x, y], h⟩, rfl, rfl, rfl, (h []).holds, rfl, (h []).free, rfl,
    (h []).inForce, (h []).checks, (h []).needs, (h []).assigned, fun s n b => rfl⟩

theorem draw_iff_provEq (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P)
    (hfix : FixesProv C.holds P ∧ FixesProv C.free P ∧ FixesProv C.inForce P ∧ FixesProv C.checks P ∧
      FixesProv C.needs P ∧ FixesProv C.assigned P) {x y : C.Law} :
    ((∃ f : (coinExt C P hP).Law, f.1 0 = x ∧ f.1 1 = y) → ProvEq C x y) ∧
      (ProvEq C x y → ∃ f : (coinExt C (ProvEq C) (provEq_sameProv C)).Law, f.1 0 = x ∧ f.1 1 = y) := by
  refine ⟨?_, fun h => ⟨⟨![x, y], h⟩, rfl, rfl⟩⟩
  rintro ⟨f, h0, h1⟩
  have hxy : P x y := by have := f.2; rw [h0, h1] at this; exact this
  have key : ∀ ms : List C.Measure, ∀ a b, P a b → P (strip C a ms) (strip C b ms) := by
    intro ms
    induction ms with
    | nil => intro a b hab; exact hab
    | cons m ms ih => intro a b hab; exact ih _ _ (hP.without a b m hab)
  intro ms
  have hp := key ms x y hxy
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hfix
  exact ⟨h1' _ _ hp, h2' _ _ hp, h3' _ _ hp, h4' _ _ hp, h5' _ _ hp, h6' _ _ hp⟩

theorem floor_publicCoin (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P)
    (f : (coinExt C P hP).Law) (t : ℝ) :
    Contract.Floor (coinExt C P hP) t f ↔ Contract.Floor C t (f.1 0) ∧ Contract.Floor C t (f.1 1) := by
  constructor
  · intro h
    exact ⟨fun s b => h (s, 0) b, fun s b => h (s, 1) b⟩
  · rintro ⟨h0, h1⟩ ⟨s, n⟩ b
    show t ≤ C.welfare (f.1 n) s b
    fin_cases n
    · exact h0 s b
    · exact h1 s b

theorem rights_publicCoin (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P)
    (f : (coinExt C P hP).Law)
    (hal : ∀ n b b', AlikeReading.AlikeAt (coinExt C P hP) id f b b' → AlikeReading.AlikeAt C id (f.1 n) b b')
    (h : Contract.RightsTest C (f.1 0) ∨ (FixesProv C.holds P ∧ Contract.RightsTest C (f.1 1))) :
    Contract.RightsTest (coinExt C P hP) f := by
  intro r b b' hb hb' ha
  rcases h with h | ⟨hfix, h⟩
  · exact h r b b' hb hb' (hal 0 b b' ha)
  · have e : C.holds (f.1 0) = C.holds (f.1 1) := hfix _ _ f.2
    show C.holds (f.1 0) b r ↔ C.holds (f.1 0) b' r
    rw [e]
    exact h r b b' hb hb' (hal 1 b b' ha)

end Lex.PublicCoinLaw
