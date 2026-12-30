import Lex.SmallTable

open Finset Filter

namespace Lex.BareFamilies

open Contract

variable {W : World} {C : Contract W}

def SuperiorF (C : Contract W) (F : Set (ℝ → ℝ)) (l l' : C.Law) : Prop :=
  (∀ᶠ T in atTop, ∀ φ ∈ F, C.value T φ l' ≤ C.value T φ l) ∧ ∃ φ ∈ F, ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l

theorem superiorF_choosers (l l' : C.Law) : SuperiorF C {φ | Chooser φ} l l' ↔ C.Superior l l' := Iff.rfl

theorem rejected_for_family {l l' : C.Law} (h : C.Superior l l') {F : Set (ℝ → ℝ)} (hF : ∀ φ ∈ F, Chooser φ)
    (hs : ∃ φ ∈ F, ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) : SuperiorF C F l l' :=
  ⟨h.1.mono fun _ hT φ hφ => hT φ (hF φ hφ), hs⟩

theorem rejected_for_one {l l' : C.Law} (h : C.Superior l l') {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l := h.1.mono fun _ hT => hT φ hφ

theorem rejected_for_sum {l l' : C.Law} (h : C.Superior l l') (hs : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) :
    SuperiorF C {id} l l' :=
  rejected_for_family h (fun φ hφ => by rw [Set.mem_singleton_iff.1 hφ]; exact chooser_id) ⟨id, rfl, hs⟩

theorem left_for_family {l l' : C.Law} {φ₀ : ℝ → ℝ} (h : ∃ᶠ T in atTop, C.value T φ₀ l' < C.value T φ₀ l) {F : Set (ℝ → ℝ)}
    (hF : φ₀ ∈ F) : ¬ SuperiorF C F l' l := fun hs => by
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hs.1).exists
  exact absurd h1 (not_lt.2 (h2 φ₀ hF))

theorem both_left {l l' : C.Law} {φ ψ : ℝ → ℝ} (h : ∃ᶠ T in atTop, C.value T φ l' < C.value T φ l)
    (h' : ∃ᶠ T in atTop, C.value T ψ l < C.value T ψ l') {F : Set (ℝ → ℝ)} (hφ : φ ∈ F) (hψ : ψ ∈ F) :
    ¬ SuperiorF C F l' l ∧ ¬ SuperiorF C F l l' := ⟨left_for_family h hφ, left_for_family h' hψ⟩

theorem left_on_menu {l : C.Law} {F : Set (ℝ → ℝ)} (h : ∀ l' ∈ C.feasible, l' ≠ l → ∃ φ ∈ F, ∃ᶠ T in atTop, C.value T φ l' < C.value T φ l) :
    ∀ l' ∈ C.feasible, ¬ SuperiorF C F l' l := fun l' hl' hs => by
  by_cases e : l' = l
  · subst e
    obtain ⟨φ, -, h2⟩ := hs.2
    exact lt_irrefl _ h2.exists.choose_spec
  · obtain ⟨φ, hφ, h1⟩ := h l' hl' e
    exact left_for_family h1 hφ hs

theorem left_iff {l l' : C.Law} {N : ℕ} (hN : ∀ T, N ≤ T → ∀ φ, C.value T φ l - C.value T φ l' = C.value N φ l - C.value N φ l') :
    ¬ C.Superior l' l ↔ (∃ φ, Chooser φ ∧ C.value N φ l' < C.value N φ l) ∨ ∀ φ, Chooser φ → C.value N φ l = C.value N φ l' := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨h1, φ, hφ, h2⟩ := hn
    refine h ⟨(eventually_ge_atTop N).mono fun T hT ψ hψ => ?_, φ, hφ, (eventually_ge_atTop N).mono fun T hT => ?_⟩
    · linarith [hN T hT ψ, h1 ψ hψ]
    · have := lt_of_le_of_ne (h1 φ hφ) h2
      linarith [hN T hT φ]
  · rintro (⟨φ, hφ, h⟩ | h) hs
    · obtain ⟨T, h1, hT⟩ := (hs.1.and (eventually_ge_atTop N)).exists
      linarith [h1 φ hφ, hN T hT φ]
    · obtain ⟨φ, hφ, h2⟩ := hs.2
      obtain ⟨T, h1, hT⟩ := (h2.and (eventually_ge_atTop N)).exists
      linarith [h φ hφ, hN T hT φ]

theorem suffering_of_same {S : Set C.Law} {l : C.Law} (h : ∀ l' ∈ S, ∀ s b, C.suffering l s b ≤ C.suffering l' s b) :
    SufferingTest C id S l := fun l' hl' hs => by
  obtain ⟨φ, hφ, h2⟩ := hs.2
  obtain ⟨T, hT⟩ := h2.exists
  refine absurd hT (not_lt.2 ?_)
  unfold Contract.valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
  refine mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.weight_pos s b).le
  show -C.suffering l' s b ≤ -C.suffering l s b
  linarith [h l' hl' s b]

theorem od_of_same_suffering {S : Set C.Law} (h : ∀ l ∈ S, ∀ l' ∈ S, ∀ s b, C.suffering l s b = C.suffering l' s b)
    (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C id S compt t = MinCascade.undom [FreedomTest C compt, AlikeReading.RightsTestR C id, Floor C t] S := by
  have hp : ∀ l ∈ S, SufferingTest C id S l := fun l hl => suffering_of_same fun l' hl' s b => (h l hl l' hl' s b).le
  have key : ∀ a ∈ S, ∀ b ∈ S, MinCascade.Dom (odTests C id S compt t) a b ↔
      MinCascade.Dom [FreedomTest C compt, AlikeReading.RightsTestR C id, Floor C t] a b := fun a ha b hb => by
    unfold MinCascade.Dom odTests
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    have ha' := hp a ha
    have hb' := hp b hb
    tauto
  ext a
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun b hb hd => hn b hb ((key a ha b hb).2 hd)⟩
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun b hb hd => hn b hb ((key a ha b hb).1 hd)⟩

open SmallTable

noncomputable def tab (l : Fin 3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = 0 then 1 else 0) else if b = 1 then ![1, 2, 3] l else 1

theorem tab_value (T : ℕ) (φ : ℝ → ℝ) (l : Fin 3) :
    (mk tab).value T φ l = 3 * (φ (tab l 0 0) + φ (tab l 0 1) + 3 * φ 1) := by
  rw [SmallTable.value_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, tab]
  simp
  ring

theorem v0 (T : ℕ) (φ : ℝ → ℝ) : (mk tab).value T φ (0 : Fin 3) = 3 * (φ 1 + φ 1 + 3 * φ 1) := by
  rw [tab_value]; simp [tab]

theorem v1 (T : ℕ) (φ : ℝ → ℝ) : (mk tab).value T φ (1 : Fin 3) = 3 * (φ 0 + φ 2 + 3 * φ 1) := by
  rw [tab_value]; simp [tab]

theorem v2 (T : ℕ) (φ : ℝ → ℝ) : (mk tab).value T φ (2 : Fin 3) = 3 * (φ 0 + φ 3 + 3 * φ 1) := by
  rw [tab_value]; simp [tab]

theorem mid {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 0 + φ 2 ≤ φ 1 + φ 1 := by
  have := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  norm_num at this
  linarith

theorem cap_strict (T : ℕ) : (mk tab).value T (fun x => min x 1) (1 : Fin 3) < (mk tab).value T (fun x => min x 1) (0 : Fin 3) := by
  rw [v0, v1]; norm_num

theorem sure_superior : (mk tab).Superior (0 : Fin 3) (1 : Fin 3) := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, fun x => min x 1, chooser_min 1, Eventually.of_forall cap_strict⟩
  rw [v0, v1]
  linarith [mid hφ]

theorem cap_alone_rejects : SuperiorF (mk tab) {fun x => min x 1} (0 : Fin 3) (1 : Fin 3) :=
  rejected_for_family sure_superior (fun φ hφ => by rw [Set.mem_singleton_iff.1 hφ]; exact chooser_min 1)
    ⟨fun x => min x 1, Set.mem_singleton _, Eventually.of_forall cap_strict⟩

theorem seeker_strict (T : ℕ) :
    (mk tab).value T (fun x : ℝ => x * |x|) (0 : Fin 3) < (mk tab).value T (fun x : ℝ => x * |x|) (1 : Fin 3) := by
  rw [v0, v1]; norm_num

theorem seeker_objects {F : Set (ℝ → ℝ)} (hF : (fun x : ℝ => x * |x|) ∈ F) : ¬ SuperiorF (mk tab) F (0 : Fin 3) (1 : Fin 3) :=
  left_for_family (Eventually.of_forall seeker_strict).frequently hF

theorem sum_strict (T : ℕ) : (mk tab).value T id (0 : Fin 3) < (mk tab).value T id (2 : Fin 3) := by
  rw [v0, v2]; norm_num

theorem cap_objects (T : ℕ) : (mk tab).value T (fun x => min x 1) (2 : Fin 3) < (mk tab).value T (fun x => min x 1) (0 : Fin 3) := by
  rw [v0, v2]; norm_num

theorem both_left_example {F : Set (ℝ → ℝ)} (h : id ∈ F) (h' : (fun x : ℝ => min x 1) ∈ F) :
    ¬ SuperiorF (mk tab) F (0 : Fin 3) (2 : Fin 3) ∧ ¬ SuperiorF (mk tab) F (2 : Fin 3) (0 : Fin 3) :=
  ⟨left_for_family (Eventually.of_forall sum_strict).frequently h, left_for_family (Eventually.of_forall cap_objects).frequently h'⟩

theorem narrow_rejects : SuperiorF (mk tab) {id} (2 : Fin 3) (0 : Fin 3) :=
  ⟨Eventually.of_forall fun T φ hφ => by rw [Set.mem_singleton_iff.1 hφ]; exact (sum_strict T).le,
    id, Set.mem_singleton _, Eventually.of_forall sum_strict⟩

theorem nobody_suffers (l : Fin 3) (s : Fin 3) (b : Fin 5) : (mk tab).suffering l s b = 0 := by
  show max (-(tab l s b)) 0 = 0
  refine max_eq_right (neg_nonpos.2 ?_)
  unfold tab
  fin_cases l <;> split_ifs <;> norm_num

theorem nobody_differs : ∀ l ∈ (Set.univ : Set (mk tab).Law), ∀ l' ∈ (Set.univ : Set (mk tab).Law), ∀ s b,
    (mk tab).suffering l s b = (mk tab).suffering l' s b := fun l _ l' _ s b =>
  (nobody_suffers l s b).trans (nobody_suffers l' s b).symm

example (compt : Fin 3 → Fin 5 → Prop) (t : ℝ) : OrderOfDecision (mk tab) id Set.univ compt t =
    MinCascade.undom [FreedomTest (mk tab) compt, AlikeReading.RightsTestR (mk tab) id, Floor (mk tab) t] Set.univ :=
  od_of_same_suffering (C := mk tab) (S := Set.univ) nobody_differs compt t

end Lex.BareFamilies
