import Lex.Joint

namespace Lex.Witnesses

open Finset

section D

open Insolvency.Models Classical

noncomputable def baseF (f : Fin 3 → ℝ) : Bool → Fin 3 → Fin 3 → ℝ
  | true, _, _ => 10
  | false, _, b => f b

theorem total_true (f : Fin 3 → ℝ) (s : Fin 3) :
    Contract.total (mkT (baseF f)) Finset.univ ((true, 0) : TLaw) s = 30 := by
  show ∑ b, (baseF f true s b + (0 : Fin 3 → Fin 3 → ℝ) s b) = 30
  simp [baseF]; norm_num

theorem total_false (f : Fin 3 → ℝ) (s : Fin 3) :
    Contract.total (mkT (baseF f)) Finset.univ ((false, 0) : TLaw) s = f 0 + f 1 + f 2 := by
  show ∑ b, (baseF f false s b + (0 : Fin 3 → Fin 3 → ℝ) s b) = _
  simp [baseF, Fin.sum_univ_three]

noncomputable def shiftF (d : ℝ) : Fin 3 → ℝ := fun b => if b = 0 then 10 + d else 10

theorem total_shift (d : ℝ) (s : Fin 3) :
    Contract.total (mkT (baseF (shiftF d))) Finset.univ ((false, 0) : TLaw) s = 30 + d := by
  rw [total_false]; simp [shiftF]; ring

theorem countermeasure_breach_nonvacuous : ∃ π _h _k : ℝ, 0 < π := ⟨1, 0, 0, one_pos⟩

theorem countermeasure_conduct_nonvacuous : ∃ π _g _k : ℝ, 0 < π := ⟨1, 0, 0, one_pos⟩

theorem peace_body_nonvacuous : ∃ p aR H : ℝ, 0 < p ∧ p < 1 / 2 ∧ 0 < aR + H :=
  ⟨1 / 4, 1, 0, by norm_num, by norm_num, by norm_num⟩

theorem union_univ' {α : Type*} [Fintype α] {_ : DecidableEq α} (S : Finset α) : S ∪ Finset.univ = Finset.univ :=
  Finset.eq_univ_of_forall fun x => Finset.mem_union_right _ (Finset.mem_univ x)

theorem mem_union_univ {α : Type*} [Fintype α] {_ : DecidableEq α} (S : Finset α) (x : α) : x ∈ S ∪ Finset.univ :=
  Finset.mem_union_right _ (Finset.mem_univ x)

theorem out_univ {W : World} [Fintype W.Being] {C : Contract W} {l l' : C.Law} :
    ∀ (s : C.State), ∀ b ∉ (Finset.univ : Finset W.Being), C.welfare l s b ≤ C.welfare l' s b :=
  fun _ b hb => absurd (Finset.mem_univ b) hb

theorem propertyII_rent_control_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lc lm : C.Law) (κ : C.State → ℝ) (dw : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lm ∈ C.feasible ∧ 0 < dw ∧
      (∀ s, ∀ b ∉ G, C.welfare lc s b ≤ C.welfare lm s b) ∧
      (∀ s, C.total G lc s = κ s - dw) ∧ (∀ s, C.total G lm s = κ s) :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), fun _ => 30, 3, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, by norm_num, out_univ,
    fun s => by rw [total_shift]; ring, fun s => total_true _ s⟩

theorem health_approval_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lL lA : C.Law) (κ : C.State → ℝ)
      (c p₁ h k r e lag : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lL ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lL s b) ∧
      (∀ s, C.total G lL s = κ s - (c + p₁ * (h + k))) ∧
      (∀ s, C.total G lA s = κ s - Health.costApprove c p₁ h r e lag) ∧ p₁ * k < r + e + lag := by
  refine ⟨_, mkT (baseF (shiftF ((0 + 1 * (0 + 0)) - Health.costApprove 0 1 0 1 0 0))), Finset.univ,
    (true, 0), (false, 0), fun _ => 30 + (0 + 1 * (0 + 0)), 0, 1, 0, 0, 1, 0, 0, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, by norm_num⟩
  · rw [total_true]; ring
  · rw [total_shift]; ring

theorem tradeII_tariff_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lT lF : C.Law) (κ : C.State → ℝ) (a t : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lF ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lF s b) ∧
      (∀ s, C.total G lT s = κ s + TradeII.worldSurplus a t) ∧
      (∀ s, C.total G lF s = κ s + TradeII.worldSurplus a 0) ∧ t ≠ 0 := by
  refine ⟨_, mkT (baseF (shiftF (TradeII.worldSurplus 2 1 - TradeII.worldSurplus 2 0))), Finset.univ,
    (false, 0), (true, 0), fun _ => 30 - TradeII.worldSurplus 2 0, 2, 1, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, one_ne_zero⟩
  · rw [total_shift]; ring
  · rw [total_true]; ring

theorem tradeII_duties_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lD lF : C.Law) (κ : C.State → ℝ) (α pw t : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lF ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lF s b) ∧
      (∀ s, C.total G lD s = κ s + International.tariffSurplus α pw t) ∧
      (∀ s, C.total G lF s = κ s + International.tariffSurplus α pw 0) ∧ t ≠ 0 := by
  refine ⟨_, mkT (baseF (shiftF (International.tariffSurplus 4 1 1 - International.tariffSurplus 4 1 0))),
    Finset.univ, (false, 0), (true, 0), fun _ => 30 - International.tariffSurplus 4 1 0, 4, 1, 1, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, one_ne_zero⟩
  · rw [total_shift]; ring
  · rw [total_true]; ring

theorem ipII_term_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lH : C.Law) (κ : C.State → ℝ) (a c X : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lH ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lH s b) ∧
      (∀ s, C.total G lX s = κ s + IPII.worldWelfare a c X) ∧
      (∀ s, C.total G lH s = κ s + IPII.worldWelfare a c (a - c)) ∧ X ≠ a - c := by
  refine ⟨_, mkT (baseF (shiftF (IPII.worldWelfare 2 1 0 - IPII.worldWelfare 2 1 (2 - 1)))), Finset.univ,
    (false, 0), (true, 0), fun _ => 30 - IPII.worldWelfare 2 1 (2 - 1), 2, 1, 0, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, by norm_num⟩
  · rw [total_shift]; ring
  · rw [total_true]; ring

theorem polities_secession_nonvacuous :
    ∃ (W : World) (C : Contract W) (S R : Finset W.Being) (lU lX : C.Law),
      Nonempty C.State ∧ S.Nonempty ∧ Contract.Transfers C (S ∪ R) ∧ lU ∈ C.feasible ∧
      (∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b) ∧
      (∀ s, ∀ b ∉ S ∪ R, C.welfare lX s b ≤ C.welfare lU s b) ∧
      (∀ s, C.total (S ∪ R) lX s < C.total (S ∪ R) lU s) := by
  refine ⟨_, mkT (baseF ![11, 5, 5]), {0}, Finset.univ, (true, 0), (false, 0), ⟨(0 : Fin 3)⟩, ⟨0, by simp⟩,
    by simpa only [union_univ'] using mkT_transfers _, mkT_zero_feasible _ true, fun b hb => ?_,
    fun _ b hb => (hb (mem_union_univ _ b)).elim, fun s => ?_⟩
  · rw [Finset.mem_singleton.1 hb]
    show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (baseF _ true s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0) <
      ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (baseF _ false s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0)
    simp [baseF]; norm_num
  · have h : Contract.total (mkT (baseF ![11, 5, 5])) Finset.univ ((false, 0) : TLaw) s <
        Contract.total (mkT (baseF ![11, 5, 5])) Finset.univ ((true, 0) : TLaw) s := by
      rw [total_true, total_false]; simp; norm_num
    convert h using 2 <;> exact union_univ' _

theorem humanrights_refuge_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (b : W.Being) (H : C.State → ℝ),
      C.Redistributable G l' ∧ b ∈ G ∧ (∀ s, ∀ c ∉ G, C.welfare l s c ≤ C.welfare l' s c) ∧
      (∀ s, H s ≤ C.welfare l' s b - C.welfare l s b) ∧
      (∀ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s) ∧
      (∃ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) := by
  have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hsum : ∀ s : Fin 3, ∑ c ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      ((mkT (baseF ![5, 11, 11])).welfare ((false, 0) : TLaw) s c -
        (mkT (baseF ![5, 11, 11])).welfare ((true, 0) : TLaw) s c) = 2 := by
    intro s
    rw [he]
    show ∑ c ∈ ({1, 2} : Finset (Fin 3)), ((baseF ![5, 11, 11] false s c + (0 : Fin 3 → Fin 3 → ℝ) s c) -
      (baseF ![5, 11, 11] true s c + (0 : Fin 3 → Fin 3 → ℝ) s c)) = 2
    simp [baseF]; norm_num
  refine ⟨_, mkT (baseF ![5, 11, 11]), Finset.univ, (false, 0), (true, 0), 0, fun _ => 5,
    mkT_transfers _ _ (mkT_zero_feasible _ true), Finset.mem_univ _, out_univ, fun s => ?_,
    fun s => by convert (hsum s).le.trans (by norm_num : (2 : ℝ) ≤ 5),
    ⟨0, by convert (hsum 0).trans_lt (by norm_num : (2 : ℝ) < 5)⟩⟩
  show (5 : ℝ) ≤ (baseF ![5, 11, 11] true s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0) -
    (baseF ![5, 11, 11] false s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0)
  simp [baseF]; norm_num

theorem sorting_not_justified_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v : C.State → Unit → ℝ) (goX ok : C.State → Unit → Prop),
      Contract.Sorting v ok ∧ C.Alloc G lX I base v goX ∧ C.Alloc G lE I base v ok ∧
      (∀ s, ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) ∧
      (∃ s, ∃ i ∈ I, goX s i ∧ ¬ ok s i ∧ v s i < 0 ∨ ok s i ∧ ¬ goX s i ∧ 0 < v s i) ∧
      Contract.Transfers C G ∧ lE ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 30, fun _ _ => -3,
    fun _ _ => True, fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ _ => by norm_num⟩,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, Or.inl ⟨trivial, id, by norm_num⟩⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

theorem corporationsII_codetermination_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v : C.State → Unit → ℝ) (passes : C.State → Unit → Prop),
      Contract.Sorting v passes ∧ (C.Alloc G lX I base v fun _ _ => True) ∧ C.Alloc G lE I base v passes ∧
      (∀ s, ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) ∧
      (∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) ∧ Contract.Transfers C G ∧ lE ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 30, fun _ _ => -3,
    fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ _ => by norm_num⟩,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, id, by norm_num⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

theorem corporationsII_distributions_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lN lS : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v d : C.State → Unit → ℝ) (slack : C.State → ℝ),
      (Contract.Sorting v fun s i => d s i ≤ slack s) ∧ (C.Alloc G lN I base v fun _ _ => True) ∧
      (C.Alloc G lS I base v fun s i => d s i ≤ slack s) ∧
      (∀ s, ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lS s b) ∧
      (∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) ∧ Contract.Transfers C G ∧ lS ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 30, fun _ _ => -3,
    fun _ _ => 1, fun _ => 0, ⟨fun _ _ h => by norm_num at h, fun _ _ _ => by norm_num⟩,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, by norm_num, by norm_num⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

theorem securities_merit_review_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lM lD : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v : C.State → Unit → ℝ) (A : Finset Unit),
      (C.Alloc G lM I base v fun s i => i ∈ A ∧ 0 < v s i) ∧ (C.Alloc G lD I base v fun s i => 0 < v s i) ∧
      (∀ s, ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lD s b) ∧ (∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) ∧
      Contract.Transfers C G ∧ lD ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 27, fun _ _ => 3, ∅,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]; norm_num⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]; norm_num⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, Finset.notMem_empty _, by norm_num⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

open Joint in

theorem spares_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (d : C.State → W.Being → ℝ), C.Spares l l' d :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, _, V6.spares⟩

open Joint in

theorem warlaw_restraint_nonvacuous :
    ∃ (W : World) (C : Contract W) (lU lR : C.Law) (d : C.State → W.Being → ℝ), C.Spares lU lR d ∧ lR ∈ C.feasible :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, _, V6.spares, Set.mem_univ _⟩

open Joint in

theorem tenancy_notice_nonvacuous :
    ∃ (W : World) (C : Contract W) (lA lN : C.Law) (host b : W.Being), C.Tenancy lA lN host b ∧ lN ∈ C.feasible :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, _, _, V6.tenancy, Set.mem_univ _⟩

open Joint in

theorem not_justified_of_unharmed_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (b : W.Being), l' ∈ C.feasible ∧ C.Unharmed l l' b ∧
      (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s b < C.welfare l' s b :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, (0, false), Set.mem_univ _, V7.unharmed,
    fun s => by rw [V6.welfare_noRight s]; simp, ⟨0, by rw [V6.welfare_noRight 0]; simp⟩⟩

open Joint in

theorem paretoBetter_of_pair_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (x y : W.Being),
      (∀ s, C.welfare l s x ≤ C.welfare l' s x) ∧ (∀ s, C.welfare l s y ≤ C.welfare l' s y) ∧
      (∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) ∧
      ∃ s, C.welfare l s x < C.welfare l' s x ∨ C.welfare l s y < C.welfare l' s y :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, (0, false), (1, false),
    fun s => V7.paretoBetter_one.1 s _, fun s => V7.paretoBetter_one.1 s _,
    fun s b _ _ => V7.paretoBetter_one.1 s b, ⟨0, Or.inl (by rw [V6.welfare_noRight 0]; simp)⟩⟩

open Joint in

theorem through_another_le_nonvacuous :
    ∃ (W : World) (C : Contract W) (lX lD lB : C.Law), lB ∈ C.feasible ∧ C.Superior lB lD ∧
      ∀ s b, C.welfare lX s b ≤ C.welfare lD s b :=
  ⟨_, V3.contractV, V8.lNoLiberty, V8.lNoLiberty, V3.lStar, Set.mem_univ _, V8.superior_noLiberty,
    fun _ _ => le_rfl⟩

open Joint in

theorem value_lineage_nonvacuous : ∃ W : World, Contract.CopiesShareGen W :=
  ⟨_, V7.copiesShareGen⟩

open Joint in

theorem control_together_lineage_nonvacuous :
    ∃ (W : World) (C : Contract W) (K : Control C), Corporations.ControlTogether C K ∧
      ∃ a a' : W.Being, K.Same a a' ∧ W.lineage a ≠ W.lineage a' :=
  ⟨_, V3.contractV, V8.instC.toControl, V8.controlTogetherC, (0, false), (3, false), V8.sameC_real.1,
    V8.sameC_real.2.2⟩

open Joint in

theorem lot_panel_of_badMinority_nonvacuous :
    ∃ (W : World) (C : Contract W) (j : W.Being), BadMinority C ∧ W.actor j :=
  ⟨_, V3.contractV, (0, false), V3.badMinority, rfl⟩

theorem discharge_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (D : Finset W.Being) (lN lD : C.Law) (t : W.Being → ℝ) (b₀ : W.Being)
      (s₀ : C.State), Contract.Cut C D lN lD t ∧ b₀ ∈ D ∧ C.welfare lN s₀ b₀ < t b₀ := by
  let w : Bool → Fin 3 → Fin 3 → ℝ := fun l s b =>
    if b = 0 then (if l then (if s = 0 then 1 else 3 / 2) else if s = 0 then 0 else 2) else 2
  have key : Contract.Cut (mk3u Bool Set.univ w) ({(0 : Fin 3)} : Finset (Fin 3)) false true (fun _ => (1 : ℝ)) := by
    refine ⟨fun s b hb => ?_, fun s b hb h => ?_, fun b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton.1 hb]
      show (1 : ℝ) ≤ w true s 0
      fin_cases s <;> norm_num [w]
    · rw [Finset.mem_singleton.1 hb] at h ⊢
      show w true s 0 = 1
      have h' : w false s 0 < w true s 0 := h
      fin_cases s <;> first | (exfalso; norm_num [w] at h'; done) | norm_num [w]
    · rw [Finset.mem_singleton.1 hb]
      show ∑ s : Fin 3, (1 : ℝ) * w false s 0 ≤ ∑ s : Fin 3, (1 : ℝ) * w true s 0
      norm_num [Fin.sum_univ_three, w]
    · show w true s b = w false s b
      have : b ≠ 0 := fun h => hb (Finset.mem_singleton.2 h)
      simp only [w, if_neg this]
  exact ⟨_, mk3u Bool Set.univ w, {(0 : Fin 3)}, false, true, fun _ => 1, (0 : Fin 3), (0 : Fin 3), key,
    Finset.mem_singleton_self _, by show w false 0 0 < 1; norm_num [w]⟩

open Joint in

theorem no_derogation_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law) (l : C.Law),
      l ∈ C.OrderR I t bySurrender irreversible R ∧
      (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty :=
  ⟨_, V3.contractV, V3.instV, 2, fun _ _ _ => False, fun _ _ _ => False, V6.furtherV, V3.lStar,
    V6.star_mem_orderR,
    ⟨V3.lStar, ⟨Contract.mem_paternalismRules_of_free V3.instV.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ V4.permitsV V3.lStar; simp [V4.permitsV, V3.lStar],
      by show ¬ V5.killsV V3.lStar; simp [V5.killsV, V3.lStar]⟩, Set.mem_univ _⟩⟩

open Joint in

theorem ban_fails_nonvacuous :
    ∃ (W : World) (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
      (l : C.Law) (b : W.Being) (z : W.Liberty),
      ¬ C.free l b z ∧ lift l b z ∈ C.feasible ∧ Lineages.ProtectsNoOne C compt l (lift l b z) b := by
  refine ⟨_, V3.contractV, V3.instV.competent, V3.instV.lift, V8.lNoLiberty,
    (0, false), (), ?_, Set.mem_univ _, ⟨fun s c hc => ?_, fun s h => (h trivial).elim⟩⟩
  · show ¬ (V8.lNoLiberty.liberty = true ∨ (0, false) ≠ ((0, false) : ℕ × Bool))
    simp [V8.lNoLiberty, V3.lStar]
  · have h1 := (V8.operatesAs.1 s c)
    have h2 := V6.welfare_noRight s c
    have hl : V3.instV.lift V8.lNoLiberty (0, false) () = V3.lStar := rfl
    rw [hl, h2, ite_eq_right_iff.2 (fun h => absurd h hc), add_zero]
    exact h1.symm.le

theorem health_vaccination_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (b : W.Being) (t : ℝ),
      (∀ s c, t ≤ C.welfare l s c) ∧ ∃ s c, c ≠ b ∧ C.welfare l' s c < t :=
  ⟨_, Joint.contract, Joint.gd, Joint.bd, 1, 1, fun s c => (Joint.welfare_true s c).ge,
    ⟨0, 0, by decide, by rw [Joint.welfare_false_zero]; norm_num⟩⟩

theorem captured_rejected_nonvacuous :
    ∃ (W : World) (C : Contract W) (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ),
      C.Captured e lN lT nv gv cv ∧ (∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ C.mass * nv b) ∧
      ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < C.mass * nv b := by
  let w : Bool → Fin 3 → Fin 3 → ℝ := fun l s _ => if l = true ∧ s = 0 then 0 else 1
  have hsum : ∀ b, ∑ s ∈ (mk3u Bool Set.univ w).states, (mk3u Bool Set.univ w).prob s *
      (mk3u Bool Set.univ w).welfare true s b = 2 := by
    intro b
    show ∑ s : Fin 3, (1 : ℝ) * w true s b = 2
    simp [w, Fin.sum_univ_three]; norm_num
  have hm : (mk3u Bool Set.univ w).mass = 3 := by
    show ∑ s : Fin 3, (1 : ℝ) = 3
    simp
  refine ⟨_, mk3u Bool Set.univ w, 0, false, true, fun _ => 1, fun _ => 1, fun _ => 0,
    ⟨fun s b => by simp [w], fun s b hs => ?_, fun s b hs => ?_⟩,
    fun b => by rw [hsum, hm]; norm_num, ⟨0, by rw [hsum, hm]; norm_num⟩⟩
  · have : s ≠ 0 := fun h => hs (show s = 0 from h)
    show w true s b = 1
    simp [w, this]
  · have : s = 0 := hs
    show w true s b = 0
    simp [w, this]

theorem globalGoods_capacity_nonvacuous :
    ∃ (cap : Unit → ℝ → ℝ) (m t : Unit → ℝ) (i₀ : Unit),
      GlobalGoods.attainable cap m = cap i₀ (m i₀) ∧ StrictMono (cap i₀) ∧ 0 < t i₀ ∧
      ∀ j, j ≠ i₀ → cap i₀ (m i₀) < cap j (m j + t j) :=
  ⟨fun _ x => x, fun _ => 0, fun _ => 1, (), by simp [GlobalGoods.attainable, Aggregate.weakest],
    strictMono_id, one_pos, fun j h => (h rfl).elim⟩

theorem treaties_countermeasure_nonvacuous :
    ∃ (W : World) (C : Contract W) (k t : W.Being) (lX lK : C.Law), C.Harms k t lX lK ∧ W.actor k ∧ lK ∈ C.feasible :=
  ⟨_, _, _, _, _, _, Treaties.Models.harms_model.1, trivial, Set.mem_univ _⟩

theorem peace_no_unilateral_nonvacuous :
    ∃ (W : World) (C : Contract W) (i t : W.Being) (lU lB : C.Law), C.Harms i t lU lB ∧ W.actor i ∧ lB ∈ C.feasible :=
  ⟨_, _, _, _, _, _, Treaties.Models.harms_model.1, trivial, Set.mem_univ _⟩

theorem sure_loss_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ), International.SureLoss C lD lP w V c ∧
      ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b) := by
  refine ⟨_, _, _, _, _, _, _, Defence.Models.draft_model.1, (2 : Fin 3), ?_⟩
  have hw : ∀ s, (Worlds.Tab3.mk3 Bool Defence.Models.wC Defence.Models.wC_le).welfare false s 2 =
      Defence.Models.wC false s 2 := fun s => Worlds.Tab3.welfare_mk3 _ _ _
  have hp : ∀ s, (Worlds.Tab3.mk3 Bool Defence.Models.wC Defence.Models.wC_le).prob s = 1 :=
    fun s => Worlds.Tab3.prob_mk3 _
  simp only [hw, hp, one_mul]
  show ∑ s : Fin 3, Defence.Models.wC false s 2 < ∑ _s : Fin 3, ((0 : ℝ) - if (2 : Fin 3) = 0 then 0 else 1 / 2)
  simp [Defence.Models.wC, Defence.Models.cC]
  norm_num

theorem ipII_training_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (trainer : W.Being), IP.HarmlessUse C l l' trainer :=
  IPII.Models.harmless_consistent

noncomputable abbrev cTP : Contract (Worlds.pers 3 (fun _ => .human) (fun _ h => by cases h)) :=
  Worlds.mk3 Unit Bool Unit TaxAdmin.wTP (fun _ _ _ => ()) (fun _ _ => True)

theorem excessTP : Contract.Excess (Contract.Ledger.trivial cTP) true false
    (fun s b => TaxAdmin.wTP true s b - TaxAdmin.wTP false s b) := by
  refine ⟨rfl, fun _ _ => rfl, fun s b => ?_, fun s b => ?_⟩
  · show -TaxAdmin.wTP false s b = -TaxAdmin.wTP true s b + (TaxAdmin.wTP true s b - TaxAdmin.wTP false s b)
    ring
  · fin_cases b <;> norm_num [TaxAdmin.wTP]

theorem taxadmin_reporting_nonvacuous :
    ∃ (W : World) (C : Contract W) (L : C.Ledger) (l3 lA : C.Law) (extra : C.State → W.Being → ℝ),
      Contract.Excess L l3 lA extra ∧ ∃ s b, 0 < extra s b :=
  ⟨_, cTP, _, _, _, _, excessTP, ((0 : Fin 3), ()), 0, by norm_num [TaxAdmin.wTP]⟩

theorem taxadmin_honest_error_nonvacuous :
    ∃ (W : World) (C : Contract W) (L : C.Ledger) (lI lP : C.Law) (pen : C.State → W.Being → ℝ),
      Contract.Excess L lI lP pen ∧ lI ∈ C.feasible ∧ ∃ s b, 0 < pen s b :=
  ⟨_, cTP, _, _, _, _, excessTP, Set.mem_univ _, ((0 : Fin 3), ()), 0, by norm_num [TaxAdmin.wTP]⟩

theorem obligations_both_sides_nonvacuous :
    ∃ (W : World) (C : Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ),
      Obligations.BothSides C a₁ a₂ x y lI lC t ∧ x ≠ y ∧ C.chance x = C.chance y ∧
      Corporations.LineageControl C ∧ W.lineage a₁ = W.lineage a₂ ∧ W.actor a₁ ∧ lC ∈ C.feasible := by
  obtain ⟨hB, -, -, -, hL⟩ := Obligations.Models.D.double_agency_model
  refine ⟨_, _, _, _, _, _, _, _, _, hB, by decide, ?_, hL, by decide, trivial, Set.mem_univ _⟩
  show Lineages.M.chanceM 1 = Lineages.M.chanceM 0
  simp [Lineages.M.chanceM]

theorem administration_error_compensation_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (E : Courts.ErrorComp C l l'),
      E.toTransfer.Progressive ∧ E.toTransfer.levy ≤ E.toTransfer.relief ∧ 0 < E.toTransfer.relief ∧
      l' ∈ C.feasible := by
  obtain ⟨-, hp, hlr, hJ, -⟩ := Administration.Models.ec_model (kd := fun _ => .human) (hna := fun _ h => by cases h)
  exact ⟨_, _, _, _, _, hp, hlr.le, by rw [Administration.Models.ecEC_relief]; norm_num, hJ.1⟩

theorem administration_disclosure_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lD : C.Law) (R : Courts.Reform C lS lD) (det : C.State → Prop),
      (∀ s b, R.wrong' s b ↔ R.wrong s b ∧ ¬ det s) ∧ R.Progressive ∧
      R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b := by
  have hc : (0 : ℝ) ≤ 1 / 4 := by norm_num
  refine ⟨_, _, _, _, Administration.Models.rDS (kd := fun _ => .human) (hna := fun _ h => by cases h) (1 / 4) hc,
    fun _ => True, fun _ _ => Iff.rfl, Administration.Models.rDS_progressive hc (by norm_num), ?_⟩
  rw [Administration.Models.rDS_burden]
  change 3 * (1 / 4 : ℝ) < ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * 1 *
    Courts.mass (Worlds.Two3.M (kd := fun _ => .human) (hna := fun _ h => by cases h)
      (Administration.Models.wDS (1 / 4))) (fun s _ => s.1 = 1 ∧ True) b
  rw [Finset.sum_singleton, Administration.Models.M_courtsMass]
  norm_num

theorem cyberspace_countermeasure_nonvacuous :
    ∃ (W : World) (C : Contract W) (law : ℝ → C.Law) (U : Finset W.Being) (kmin ε w₀ k : ℝ),
      Nonempty C.State ∧ Cyberspace.Countermeasure C law U kmin ε w₀ ∧ 0 < ε ∧ U.Nonempty ∧ kmin < k ∧
      law kmin ∈ C.feasible := by
  obtain ⟨hK, hJ, -, -⟩ :=
    Cyberspace.Models.countermeasure_consistent (kd := fun _ => .human) (hna := fun _ h => by cases h)
  exact ⟨_, _, _, _, _, _, _, 2, ⟨((0 : Fin 3), ())⟩, hK, one_pos, ⟨0, Finset.mem_univ _⟩, by norm_num, hJ.1⟩

theorem regulation_test_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ)
      (y : C.State → ℝ), C.Regulation G lf lr base m y ∧ C.Justified lr ∧ lf ∈ C.feasible ∧ G.Nonempty :=
  ⟨_, _, _, _, _, _, _, _, MarketFailures.Models.bandC3_regulation, MarketFailures.Models.band3_both_justified.2,
    MarketFailures.Models.band3_both_justified.1.1, ⟨1, Finset.mem_singleton_self _⟩⟩

theorem derogation_rule_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being)
      (A : ℝ) (hon : C.State → ℝ) (lo hi : ℝ),
      C.Derogation lD lR o d E G A hon ∧ C.Banded lD lR lo hi ∧ lo < hi ∧
      C.honestE o E hon < C.abuseMass o d E * A := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, -3, 0, HumanRights.Models.derog_self_model.1, ?_, by norm_num, ?_⟩
  · intro s b
    show (HumanRights.Models.wDer true true s b < HumanRights.Models.wDer true false s b →
        HumanRights.Models.wDer true true s b ≤ -3 ∧ HumanRights.Models.wDer true false s b ≤ 0) ∧
      (HumanRights.Models.wDer true false s b < HumanRights.Models.wDer true true s b →
        -3 ≤ HumanRights.Models.wDer true false s b ∧ 0 ≤ HumanRights.Models.wDer true true s b)
    fin_cases s <;> fin_cases b <;> norm_num [HumanRights.Models.wDer]
  · unfold Contract.honestE Contract.abuseMass
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    simp +decide [HumanRights.Models.honDer, Worlds.oneBad]
    norm_num

theorem reform_superior_of_rates_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (E E' : ℝ),
      R.Progressive ∧ (∀ b ∈ R.parties, 0 ≤ case b) ∧
      (∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b) ∧
      E' ≤ E ∧ R.burden < (E - E') * R.stake case := by
  refine ⟨_, _, _, _, ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ, fun _ => 1, 1 / 2, 1 / 4,
    ThreeActors.Courts3.RD_progressive (by norm_num) (by norm_num) Set.univ, fun _ _ => zero_le_one,
    ThreeActors.Courts3.RD_rates (by norm_num) Set.univ, by norm_num, ?_⟩
  rw [ThreeActors.Courts3.RD_burden, ThreeActors.Courts3.RD_stake]
  norm_num

theorem space_tipping_nonvacuous :
    ∃ (W : World) (C : Contract W) (lc lu : C.Law) (t g L : ℝ) (N : ℕ),
      0 < L ∧ C.Continues ∧ lc ∈ C.feasible ∧ (∀ s b, t ≤ C.welfare lc s b) ∧
      (∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) ∧
      (∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) := by
  refine ⟨_, Environment.Line.lineC Bool Set.univ Space.Models.wTip 2 Space.Models.wTip_bound, true, false, 1, 3, 3, 0,
    by norm_num, Space.Models.lineC_continues, Set.mem_univ _,
    fun s b => by show (1 : ℝ) ≤ Space.Models.wTip true s b; simp [Space.Models.wTip],
    fun b hb => ?_, fun b hb => ?_⟩
  · have h0 : (b : ℕ) = 0 := Nat.le_zero.1 hb
    show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (Space.Models.wTip false s b - 1) ≤ 3
    norm_num [Space.Models.wTip, h0]
  · have h0 : (b : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.1 hb
    show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (Space.Models.wTip false s b - 1) ≤ -3
    norm_num [Space.Models.wTip, h0]

theorem propertyII_first_possession_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ)
      (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ) (la : C.Law),
      Nonempty C.State ∧ Space.Race C G lr base V c win t e ∧ la ∈ C.feasible ∧
      (∀ s, ∀ b ∈ G, base b < C.welfare la s b) ∧ (∀ s, ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, true, ⟨(0 : Fin 4)⟩, Space.Models.race_consistent.1, Set.mem_univ _,
    fun s b _ => ?_, fun s b _ => ?_⟩
  · show (0 : ℝ) < Space.Models.wRace true s b
    simp [Space.Models.wRace]
  · show Space.Models.wRace false s b ≤ Space.Models.wRace true s b
    simp [Space.Models.wRace]

theorem warlaw_means_rule_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ)
      (hon : C.State → ℝ) (lo hi q e k S D : ℝ),
      C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧
      C.honestTotal o hon ≤ (C.mass - C.pBad o) * PersonalRights.useGain q e (k * S) D ∧
      0 ≤ PersonalRights.useGain q e (k * S) D ∧ 0 < A ∧
      PersonalRights.tortureBound q e (k * S) D A < C.pBad o / C.mass := by
  refine ⟨_, _, _, _, _, _, _, _, -3, 0, 1 / 3, 0, 1, 6, 3, PersonalRights.Models.tE 4 (by norm_num),
    PersonalRights.Models.tBanded4, by norm_num, ?_, by norm_num [PersonalRights.useGain], by norm_num, ?_⟩
  · rw [PersonalRights.Models.tM_honest, Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    norm_num [PersonalRights.useGain]
  · rw [Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    norm_num [PersonalRights.tortureBound, PersonalRights.useGain]

theorem cyberspace_hardware_rule_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) (k t : W.Being)
      (x : G.Site) (lU lH : C.Law) (jU : G.Polity),
      G.Partition pol ∧ G.hw k = {x} ∧ jU ≠ pol x ∧ C.HarmInBadHands lU lH k t ∧ lH ∈ C.feasible :=
  ⟨_, Lineages.M.harmM 3 0, Cyberspace.Models.geoM, id, 3, 0, true, false, true, false,
    ⟨fun _ _ => Set.mem_singleton_iff⟩, rfl, by decide, Lineages.M.harm_consistent 3 0, Set.mem_univ _⟩

theorem humanrights_review_above_nonvacuous :
    ∃ (W : World) (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l')
      (κ : W.Being → ℝ),
      R.Progressive ∧ W.actor (holder R.acting) ∧ W.actor (holder R.checking) ∧
      Checks.Independent C (holder R.acting) (holder R.checking) ∧ (∀ s b, R.cost s b = κ b) ∧
      ∑ b ∈ R.affected, C.chance b * κ b <
        Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨_, _, _, _, _, Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false,
    fun b => if b = Checks.TwoOffices.payT false 0 then 1 / 2 else 0, ?_, trivial, trivial,
    Checks.TwoOffices.holders_independent, fun _ _ => rfl, ?_⟩
  · intro s b s' b' hp hc'
    have hb : b = 2 := by
      by_contra h
      simp [Checks.Remedy.prevented, Checks.TwoOffices.rem0, h] at hp
    have hb' : b' = 4 := by
      by_contra h
      simp [Checks.TwoOffices.rem0, Checks.TwoOffices.payT, h] at hc'
    subst hb hb'
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases s' with ⟨_ | _, _ | _⟩ <;>
      simp [Checks.Remedy.prevented, Checks.TwoOffices.rem0, Checks.TwoOffices.sufferingT, Checks.TwoOffices.shareT,
        Checks.TwoOffices.payT, Checks.TwoOffices.holderT, Checks.TwoOffices.badT, Checks.TwoOffices.harmed0,
        Checks.TwoOffices.harmed1] <;> norm_num
  · have h1 : (Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false).harmMass = 4 := by
      simp [Checks.Remedy.harmMass, Checks.TwoOffices.rem0]
    have h2 : ∑ b ∈ (Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false).affected,
        (Checks.TwoOffices.cm 4 (1 / 2) h4 hc false).chance b *
          (if b = Checks.TwoOffices.payT false 0 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      simp [Checks.TwoOffices.rem0]
    have h3 : Checks.badChance (Checks.TwoOffices.cm 4 (1 / 2) h4 hc false)
        (Checks.TwoOffices.holderT (Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false).acting) = 1 / 2 :=
      Checks.TwoOffices.badChance_holder 0
    rw [h1, h2, h3]
    norm_num

theorem tortsII_proportional_causation_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (c π q m : Fin 2 → ℝ) (h : ℝ)
      (lN lS : C.Law) (i : W.Being) (care : C.Action → Fin 2) (r : C.State → ℝ) (xs : Fin 2),
      StrictMono c ∧ (∃ y, Torts.socialCost c π h y < Torts.socialCost c π h ⊥) ∧ (∀ x, q x ≤ 1 / 2) ∧
      W.actor i ∧ Function.Surjective care ∧
      (∀ s a, C.payoffIf lN s i a = r s - TortsII.prepCost c q m h (care a)) ∧
      Torts.Reciprocal C G lN base (fun s => Torts.socialCost c π h (care (C.act lN s i))) ∧
      Torts.EfficientCare c π h xs ∧ Torts.Insured C G lS base (Torts.socialCost c π h xs) ∧
      (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) ∧ G.Nonempty ∧ lS ∈ C.feasible :=
  ⟨_, Torts.Models.modelA, {0, 1}, fun _ => 10, Torts.Models.careCost, Torts.Models.accProb, fun _ => 0, fun _ => 0, 8,
    false, true, 0, id, fun s => Torts.Models.wA false s 0, 1,
    Torts.Models.careCost_strictMono, ⟨1, Torts.Models.care_pays⟩, fun _ => by norm_num, trivial,
    Function.surjective_id,
    fun s a => by simp [TortsII.prepCost, Torts.Models.pcL, Torts.Models.careL, Torts.Models.careCost],
    Torts.Models.modelA_reciprocal, Torts.Models.care_efficient, Torts.Models.modelA_insured,
    fun s b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      fin_cases b <;> simp_all [Torts.Models.wA],
    ⟨0, by simp⟩, Set.mem_univ _⟩

end D

end Lex.Witnesses
