import Lex.FiniteLots
import Lex.CrossingLottery
import Lex.SmallTable

namespace Lex.ApprovalBan

open Contract FiniteLots Finset Filter

variable {W : World} {C : Contract W} {ban app : C.Law} {Mem G : Finset W.Being} {m : ℝ}

noncomputable def net (C : Contract W) (ban app : C.Law) (G : Finset W.Being) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (C.welfare app s b - C.welfare ban s b)

theorem not_prefers_ban (ho : ∀ s b, b ∉ G → C.welfare app s b = C.welfare ban s b) (hn : 0 < net C ban app G) :
    ¬ C.Prefers ban app := by
  classical
  intro h
  obtain ⟨T, h1, h2⟩ := ((h.apply id chooser_id).and
    ((Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c))).exists
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (h2 c hc)
  have e : net C ban app G = C.value T id app - C.value T id ban := by
    show _ = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare app s b)) -
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare ban s b)
    unfold net
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset hsub fun b _ hb => ?_).trans (Finset.sum_congr rfl fun b _ => ?_)
    · rw [ho s b hb, sub_self, mul_zero]
    · simp only [id]; ring
  have h1' : C.value T id app ≤ C.value T id ban := h1
  linarith

theorem not_prefers_approval (hm : ∀ s, ∀ b ∈ Mem, C.welfare ban s b = m)
    (hlow : ∀ s b, b ∉ Mem → C.welfare ban s b < m → C.welfare app s b = C.welfare ban s b)
    (hbad : ∃ s, ∃ b ∈ Mem, C.welfare app s b < m) : ¬ C.Prefers app ban := by
  classical
  obtain ⟨s, b, hb, h⟩ := hbad
  refine not_prefers_of_cap m (fun s b => ?_) ⟨s, b, ?_⟩
  · by_cases hb : b ∈ Mem
    · rw [hm s b hb, min_self]; exact min_le_right _ _
    · rcases lt_or_ge (C.welfare ban s b) m with h | h
      · rw [hlow s b hb h]
      · rw [min_eq_right h]; exact min_le_right _ _
  · rw [hm s b hb, min_self, min_eq_left h.le]; exact h

section Pair

variable (hf : ban ∈ C.feasible) (hf' : app ∈ C.feasible)
include hf hf'

theorem approval_justified (ho : ∀ s b, b ∉ G → C.welfare app s b = C.welfare ban s b) (hn : 0 < net C ban app G) :
    C.JustifiedWithin {app, ban} app := (within_pair hf' hf).2 fun h => not_prefers_ban ho hn h.1

theorem ban_justified (hm : ∀ s, ∀ b ∈ Mem, C.welfare ban s b = m)
    (hlow : ∀ s b, b ∉ Mem → C.welfare ban s b < m → C.welfare app s b = C.welfare ban s b)
    (hbad : ∃ s, ∃ b ∈ Mem, C.welfare app s b < m) : C.JustifiedWithin {ban, app} ban :=
  (within_pair hf hf').2 fun h => not_prefers_approval hm hlow hbad h.1

omit hf hf' in

theorem approval_superior (h : ∀ s b, C.welfare ban s b ≤ C.welfare app s b)
    (h' : ∃ s b, C.welfare ban s b < C.welfare app s b) : C.Superior app ban := superior_of_paretoBetter ⟨h, h'⟩

end Pair

variable {compt : C.State → W.Being → Prop} {t : ℝ}

theorem verdict (hfa : ∀ x y, C.free ban x y) (hfb : ∀ x y, C.free app x y) (hR : RightsTest C ban ↔ RightsTest C app)
    (h1 : ¬ C.Prefers ban app) (h2 : ¬ C.Prefers app ban) :
    (SuperiorP C (negS C ban) (negS C app) →
      ((Floor C t ban ∨ ¬ Floor C t app) → OrderOfDecision C id {ban, app} compt t = {ban}) ∧
        (Floor C t app → ¬ Floor C t ban → OrderOfDecision C id {ban, app} compt t = {ban, app})) ∧
    (SuperiorP C (negS C app) (negS C ban) →
      ((Floor C t app ∨ ¬ Floor C t ban) → OrderOfDecision C id {ban, app} compt t = {app}) ∧
        (Floor C t ban → ¬ Floor C t app → OrderOfDecision C id {ban, app} compt t = {ban, app})) ∧
    (¬ SuperiorP C (negS C ban) (negS C app) → ¬ SuperiorP C (negS C app) (negS C ban) →
      ((Floor C t ban ↔ Floor C t app) → OrderOfDecision C id {ban, app} compt t = {ban, app}) ∧
        (Floor C t ban → ¬ Floor C t app → OrderOfDecision C id {ban, app} compt t = {ban}) ∧
        (Floor C t app → ¬ Floor C t ban → OrderOfDecision C id {ban, app} compt t = {app})) :=
  let ⟨p, q, r⟩ := CrossingLottery.plain_lottery (compt := compt) (t := t) hfa hfb hR
  ⟨fun h => p h h2, fun h => q h h1, r⟩

theorem floor_separates (hm : ∀ s, ∀ b ∈ Mem, C.welfare ban s b = m) (hoth : ∀ s b, b ∉ Mem → m ≤ C.welfare ban s b)
    (hbad : ∃ s, ∃ b ∈ Mem, C.welfare app s b < m) : Floor C m ban ∧ ¬ Floor C m app := by
  classical
  refine ⟨fun s b => ?_, fun h => ?_⟩
  · by_cases hb : b ∈ Mem
    · exact (hm s b hb).ge
    · exact hoth s b hb
  · obtain ⟨s, b, _, hlt⟩ := hbad; exact absurd (h s b) (not_le.2 hlt)

theorem floor_idle {s₀ : C.State} {b₀ : W.Being} {v : ℝ} (h1 : C.welfare ban s₀ b₀ = v) (h2 : C.welfare app s₀ b₀ = v)
    (l1 : Floor C v ban) (l2 : Floor C v app) : Floor C t ban ↔ Floor C t app :=
  ⟨fun h s b => (h1 ▸ h s₀ b₀ : t ≤ v).trans (l2 s b), fun h s b => (h2 ▸ h s₀ b₀ : t ≤ v).trans (l1 s b)⟩

namespace Example

open Checks.TwoOffices (world)

noncomputable def wB (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then (if s = 0 then 2 else if s = 1 then 5 else 3) else 3) else 4

noncomputable abbrev cB : Contract world := SmallTable.mk wB

theorem both : cB.JustifiedWithin {true, false} true ∧ cB.JustifiedWithin {false, true} false ∧
    OrderOfDecision cB id {false, true} (fun _ _ => True) 3 = {false} := by
  have ho : ∀ s b, b ∉ (Finset.univ : Finset (Fin 5)) → cB.welfare true s b = cB.welfare false s b :=
    fun _ b h => absurd (Finset.mem_univ b) h
  have hn : 0 < net cB false true (Finset.univ : Finset (Fin 5)) := by
    show 0 < ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (wB true s b - wB false s b)
    simp [Fin.sum_univ_five, Fin.sum_univ_three, wB]; norm_num
  have hm : ∀ s, ∀ b ∈ ({0} : Finset (Fin 5)), cB.welfare false s b = 3 := fun s b hb => by
    rw [Finset.mem_singleton.1 hb]; show wB false s 0 = 3; simp [wB]
  have hoth : ∀ s b, b ∉ ({0} : Finset (Fin 5)) → 3 ≤ cB.welfare false s b := fun s b hb => by
    have : b ≠ 0 := fun e => hb (Finset.mem_singleton.2 e)
    show 3 ≤ wB false s b; simp [wB, this]; norm_num
  have hbad : ∃ s, ∃ b ∈ ({0} : Finset (Fin 5)), cB.welfare true s b < 3 :=
    ⟨(0 : Fin 3), (0 : Fin 5), Finset.mem_singleton_self _, by show wB true 0 0 < 3; simp [wB]; norm_num⟩
  have hlow : ∀ s b, b ∉ ({0} : Finset (Fin 5)) → cB.welfare false s b < 3 →
      cB.welfare true s b = cB.welfare false s b := fun s b hb h => absurd (hoth s b hb) (not_le.2 h)
  have hpos : ∀ l s b, 0 ≤ wB l s b := fun l s b => by unfold wB; split_ifs <;> norm_num
  have hS : negS cB false = negS cB true := by rw [SmallTable.negS_zero (hpos false), SmallTable.negS_zero (hpos true)]
  obtain ⟨n1, n2⟩ := CrossingLottery.neither_of_eq hS
  obtain ⟨f1, f2⟩ := floor_separates hm hoth hbad
  exact ⟨approval_justified (Set.mem_univ _) (Set.mem_univ _) ho hn,
    ban_justified (Set.mem_univ _) (Set.mem_univ _) hm hlow hbad,
    ((verdict (fun _ _ => trivial) (fun _ _ => trivial) (iff_of_true (SmallTable.rights _) (SmallTable.rights _))
      (not_prefers_ban ho hn) (not_prefers_approval hm hlow hbad)).2.2 n1 n2).2.1 f1 f2⟩

noncomputable def wM (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l ∧ s = 0 then 3 else 1)
  else if b = 1 ∨ b = 2 then (if l ∧ s = 0 then 2 else if l ∧ s = 1 then 4 else 3) else 6

noncomputable abbrev cM : Contract world := SmallTable.mk wM

theorem manager_below : cM.Superior true false := by
  have key : ∀ T φ, Chooser φ → cM.value T φ false ≤ cM.value T φ true := fun T φ hφ => by
    rw [SmallTable.value_eq, SmallTable.value_eq]
    simp [Fin.sum_univ_five, Fin.sum_univ_three, wM]
    have h1 := hφ.2.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (3 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 : φ 3 ≤ φ 4 := hφ.1 (by norm_num)
    norm_num at h1
    linarith
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => key T φ hφ, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  show cM.value T id false < cM.value T id true
  rw [SmallTable.value_eq, SmallTable.value_eq]
  simp [Fin.sum_univ_five, Fin.sum_univ_three, wM]
  norm_num

end Example

end Lex.ApprovalBan
