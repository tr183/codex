import Lex.PublicCoinLaw

namespace Lex.PublicCoinLaw

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Classical

variable {W : World}

noncomputable def coinW (t : ℝ) (n : Fin 2) : ℝ := if n = 0 then t else 1 - t

theorem coinW_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (n : Fin 2) : 0 < coinW t n := by
  unfold coinW; split_ifs <;> linarith

noncomputable def coinExtT (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1) : Contract W where
  Law := {f : Fin 2 → C.Law // P (f 0) (f 1)}
  feasible := {f | ∀ n, f.1 n ∈ C.feasible}
  State := C.State × Fin 2
  states := C.states ×ˢ Finset.univ
  mem_states st := Finset.mem_product.2 ⟨C.mem_states _, Finset.mem_univ _⟩
  prob st := C.prob st.1 * coinW t st.2
  prob_pos st := mul_pos (C.prob_pos st.1) (coinW_pos ht0 ht1 st.2)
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
    calc ∑ s ∈ C.states, (C.prob (s, (0 : Fin 2)).1 * coinW t (s, (0 : Fin 2)).2 +
          C.prob (s, (1 : Fin 2)).1 * coinW t (s, (1 : Fin 2)).2)
        = ∑ s ∈ C.states, C.prob s := Finset.sum_congr rfl fun s _ => by simp [coinW]; ring
      _ < 2 * ∑ s ∈ C.states, (if C.selfish s b then C.prob s else 0) := h
      _ = _ := by
        congr 1; exact Finset.sum_congr rfl fun s _ => by
          dsimp only; split_ifs <;> simp [coinW] <;> ring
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

theorem publicCoinT_law (C : Contract W) {x y : C.Law} (h : ProvEq C x y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ f : (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).Law,
      f.1 0 = x ∧ f.1 1 = y ∧
      (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).holds f = C.holds y ∧
      (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).free f = C.free y ∧
      (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).inForce f = C.inForce y ∧
      (∀ st, (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).prob st = C.prob st.1 * coinW t st.2) ∧
      ∀ s n b, (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).welfare f (s, n) b = C.welfare (f.1 n) s b :=
  ⟨⟨![x, y], h⟩, rfl, rfl, (h []).holds, (h []).free, (h []).inForce, fun st => rfl, fun s n b => rfl⟩

theorem drawT_iff_provEq (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P)
    (hfix : FixesProv C.holds P ∧ FixesProv C.free P ∧ FixesProv C.inForce P ∧ FixesProv C.checks P ∧
      FixesProv C.needs P ∧ FixesProv C.assigned P) {x y : C.Law} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((∃ f : (coinExtT C P hP t ht0 ht1).Law, f.1 0 = x ∧ f.1 1 = y) → ProvEq C x y) ∧
      (ProvEq C x y → ∃ f : (coinExtT C (ProvEq C) (provEq_sameProv C) t ht0 ht1).Law, f.1 0 = x ∧ f.1 1 = y) := by
  refine ⟨fun ⟨f, h0, h1⟩ => ?_, fun h => ⟨⟨![x, y], h⟩, rfl, rfl⟩⟩
  exact (draw_iff_provEq C P hP hfix).1 ⟨⟨f.1, f.2⟩, h0, h1⟩

theorem floorT_publicCoin (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (f : (coinExtT C P hP t ht0 ht1).Law) (r : ℝ) :
    Contract.Floor (coinExtT C P hP t ht0 ht1) r f ↔ Contract.Floor C r (f.1 0) ∧ Contract.Floor C r (f.1 1) := by
  constructor
  · intro h
    exact ⟨fun s b => h (s, 0) b, fun s b => h (s, 1) b⟩
  · rintro ⟨h0, h1⟩ ⟨s, n⟩ b
    show r ≤ C.welfare (f.1 n) s b
    fin_cases n
    · exact h0 s b
    · exact h1 s b

end Lex.PublicCoinLaw
