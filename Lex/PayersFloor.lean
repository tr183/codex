import Lex.PairModels
import Lex.GoodsAndPain

namespace Lex.PayersFloor

open Finset Contract FiniteLots

variable {W : World} {C : Contract W} {without within : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}

noncomputable def mean (C : Contract W) (l : C.Law) (b : W.Being) : ℝ := (∑ s ∈ C.states, C.prob s * C.welfare l s b) / ∑ s ∈ C.states, C.prob s

theorem floor_le_mean [Nonempty C.State] (h : Floor C t without) (b : W.Being) : t ≤ mean C without b := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hp : 0 < ∑ s ∈ C.states, C.prob s := sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  unfold mean
  rw [le_div_iff₀ hp, mul_sum]
  exact sum_le_sum fun s _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h s b) (C.prob_pos s).le

theorem floor_up [Nonempty C.State] (h : ∀ s b, C.welfare without s b ≤ C.welfare within s b ∨ ∃ b', mean C without b' ≤ C.welfare within s b)
    (hf : Floor C t without) : Floor C t within := fun s b => by
  rcases h s b with h1 | ⟨b', h1⟩
  · exact (hf s b).trans h1
  · exact (floor_le_mean hf b').trans h1

theorem kept [Nonempty C.State] (h : ∀ s b, C.welfare without s b ≤ C.welfare within s b ∨ ∃ b', mean C without b' ≤ C.welfare within s b)
    (f₁ : ∀ b x, C.free within b x) (f₂ : ∀ b x, C.free without b x) (hR : RightsTest C within ↔ RightsTest C without) (hs : negS C within = negS C without) :
    within ∈ OrderOfDecision C id {within, without} compt t := by
  obtain ⟨h1, h2⟩ := PairModels.plain_eq (compt := compt) (t := t) f₁ f₂ hR hs
  by_cases hw : Floor C t without
  · rw [h1 (iff_of_true (floor_up h hw) hw)]; exact Or.inl rfl
  · by_cases hi : Floor C t within
    · rw [h2 hi hw]; rfl
    · rw [h1 (iff_of_false hi hw)]; exact Or.inl rfl

namespace Example

noncomputable def tab : GoodsAndPain.Table Bool 0 where
  pr := fun _ => 1 / 2
  pr_pos := fun _ => by norm_num
  g := fun l s b => if b = 0 then (if l then 10 else if s = 0 then 10 else 8) else if b = 1 then (if s = 0 then 22 else 4) - (if l then 3 else 0) else 20
  g_nonneg := fun l s b => by split_ifs <;> norm_num
  p := fun _ _ _ => 0
  p_nonneg := fun _ _ _ => le_rfl

noncomputable abbrev cP : Contract Checks.TwoOffices.world := GoodsAndPain.mk tab

theorem means : mean cP false (0 : Fin 5) = 9 ∧ mean cP false (1 : Fin 5) = 13 ∧ mean cP true (0 : Fin 5) = 10 ∧ mean cP true (1 : Fin 5) = 10 := by
  have e : ∀ l b, mean cP l b = (∑ s : Fin 2, (1 / 2 : ℝ) * (tab.g l s b - 0)) / ∑ _s : Fin 2, (1 / 2 : ℝ) := fun _ _ => rfl
  rw [e, e, e, e]
  simp only [Fin.sum_univ_two, tab]
  norm_num

theorem on_average_is_not_enough : mean cP false (0 : Fin 5) < mean cP true (1 : Fin 5) ∧ Floor cP 4 false ∧ ¬ Floor cP 4 true ∧ Floor cP 1 true := by
  refine ⟨by rw [means.1, means.2.2.2]; norm_num, ?_, fun h => ?_, ?_⟩
  · rw [GoodsAndPain.floor_iff]; intro s b; simp only [tab]; split_ifs <;> norm_num at *
  · have := (GoodsAndPain.floor_iff tab true 4).1 h 1 1; norm_num [tab] at this
  · rw [GoodsAndPain.floor_iff]; intro s b; simp only [tab]; split_ifs <;> norm_num at *

theorem both_left_on_average : ¬ Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![9, 13] ![10, 10] ∧ ¬ Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![10, 10] ![9, 13] := by
  constructor
  · intro h; have := h _ (chooser_min 10); norm_num [Fin.sum_univ_two] at this
  · intro h; have := h id chooser_id; norm_num [Fin.sum_univ_two] at this

theorem without_alone {compt : Fin 2 → Fin 5 → Prop} : OrderOfDecision cP id {false, true} compt 4 = {false} :=
  (PairModels.plain_eq (C := cP) (a := false) (b := true) (fun _ _ => trivial) (fun _ _ => trivial) (iff_of_true (GoodsAndPain.rights tab _) (GoodsAndPain.rights tab _)) rfl).2
    on_average_is_not_enough.2.1 on_average_is_not_enough.2.2.1

end Example

end Lex.PayersFloor
