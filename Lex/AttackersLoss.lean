import Lex.CoreOD
import Lex.FiniteLots

namespace Lex.AttackersLoss

open Contract Finset FiniteLots

variable {W : World} {C : Contract W}

abbrev Count (C : Contract W) := C.Law → C.State → W.Being → ℝ

def Stands (c : Count C) (M : Set C.Law) (l : C.Law) : Prop := l ∈ M ∧ ∀ l' ∈ M, ¬ SuperiorP C (c l') (c l)

theorem irrefl (c : Count C) (l : C.Law) : ¬ SuperiorP C (c l) (c l) := CoreOD.superiorP_irrefl _

theorem trans (c : Count C) {l₁ l₂ l₃ : C.Law} (h : SuperiorP C (c l₁) (c l₂)) (h' : SuperiorP C (c l₂) (c l₃)) : SuperiorP C (c l₁) (c l₃) :=
  CoreOD.superiorP_trans h h'

theorem exists_stands (c : Count C) {M : Set C.Law} (hM : M.Finite) {l₀ : C.Law} (h₀ : l₀ ∈ M) :
    ∃ l, Stands c M l ∧ (l = l₀ ∨ SuperiorP C (c l) (c l₀)) := by
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above (fun l l' => SuperiorP C (c l) (c l')) (irrefl c) (fun _ _ _ => trans c) hM h₀
  exact ⟨m, ⟨hm, hmax⟩, hm0⟩

theorem stands_welfare {l : C.Law} : Stands C.welfare C.feasible l ↔ C.Justified l := Iff.rfl

structure NeededForce (C : Contract W) where
  attacks : C.Law → C.State → W.Being → Prop
  loss : C.Law → C.State → W.Being → ℝ
  pain : C.Law → C.State → W.Being → ℝ
  pain_nonneg : ∀ l s b, 0 ≤ pain l s b
  pain_le : ∀ l s b, pain l s b ≤ loss l s b
  loss_only : ∀ l s b, ¬ attacks l s b → loss l s b = 0

variable (N : NeededForce C) {l l' : C.Law} {s : C.State} {b : W.Being}

theorem NeededForce.loss_nonneg (l : C.Law) (s : C.State) (b : W.Being) : 0 ≤ N.loss l s b := (N.pain_nonneg l s b).trans (N.pain_le l s b)

def NeededForce.full : Count C := fun l s b => C.welfare l s b - N.loss l s b

def NeededForce.fullSuffering : Count C := fun l s b => C.suffering l s b + N.pain l s b

theorem full_eq_welfare (h : ¬ N.attacks l s b) : N.full l s b = C.welfare l s b := by
  unfold NeededForce.full; rw [N.loss_only l s b h, sub_zero]

theorem full_le_welfare : N.full l s b ≤ C.welfare l s b := sub_le_self _ (N.loss_nonneg l s b)

theorem suffering_le : C.suffering l s b ≤ N.fullSuffering l s b := le_add_of_nonneg_right (N.pain_nonneg l s b)

theorem welfare_eq_stop {stop rest : ℝ} (h : N.full l s b = stop - N.loss l s b - rest) : C.welfare l s b = stop - rest := by
  unfold NeededForce.full at h; linarith

theorem welfare_eq_stop_iff {stop rest : ℝ} (h : N.full l s b = stop - N.loss l s b - rest) : C.welfare l s b = stop ↔ rest = 0 := by
  rw [welfare_eq_stop N h, sub_eq_self]

theorem floor_iff {t : ℝ} : Floor C t l ↔ ∀ s b, (¬ N.attacks l s b → t ≤ N.full l s b) ∧ (N.attacks l s b → t ≤ N.full l s b + N.loss l s b) := by
  refine forall₂_congr fun s b => ⟨fun h => ⟨fun ha => by rw [full_eq_welfare N ha]; exact h, fun _ => by unfold NeededForce.full; rwa [sub_add_cancel]⟩, fun h => ?_⟩
  by_cases ha : N.attacks l s b
  · have := h.2 ha; unfold NeededForce.full at this; rwa [sub_add_cancel] at this
  · have := h.1 ha; rwa [full_eq_welfare N ha] at this

def noForce (C : Contract W) : NeededForce C := ⟨fun _ _ _ => False, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => rfl⟩

theorem superior_iff_full (h : ∀ s b, N.loss l s b = 0) (h' : ∀ s b, N.loss l' s b = 0) : C.Superior l l' ↔ SuperiorP C (N.full l) (N.full l') := by
  have e : ∀ l, (∀ s b, N.loss l s b = 0) → N.full l = C.welfare l := fun l h => by
    funext s b; unfold NeededForce.full; rw [h, sub_zero]
  rw [e l h, e l' h']; exact Iff.rfl

theorem justified_iff_full (h : ∀ l ∈ C.feasible, ∀ s b, N.loss l s b = 0) : C.Justified l ↔ Stands N.full C.feasible l :=
  and_congr_right fun hl => forall₂_congr fun l' hl' => not_congr (superior_iff_full N (h l' hl') (h l hl))

theorem loss_le_malice (ha : W.actor b) (hs : C.selfish s b) {a : C.Action} (h : C.welfare l s b ≤ C.payoffIf l s b a - N.loss l s b) : N.loss l s b ≤ C.malice l s b := by
  have h1 := C.self_interest l s b ha hs a
  rw [C.payoff_act] at h1
  linarith

theorem not_selfish (ha : W.actor b) (hm : C.malice l s b = 0) (hl : 0 < N.loss l s b) {a : C.Action} (h : C.welfare l s b ≤ C.payoffIf l s b a - N.loss l s b) : ¬ C.selfish s b :=
  fun hs => absurd (loss_le_malice N ha hs h) (by rw [hm]; exact not_le.2 hl)

noncomputable def recount (C : Contract W) (x : Count C) (h0 : ∀ l s b, 0 ≤ x l s b) (h : ∀ l s b, x l s b ≤ C.suffering l s b) : Contract W :=
  { C with
    welfare := fun l s b => C.welfare l s b + x l s b
    suffering := fun l s b => C.suffering l s b - x l s b
    suffering_nonneg := fun l s b => sub_nonneg.2 (h l s b)
    suffering_sentient := fun l s b hb => by
      have h1 := C.suffering_sentient l s b hb
      have h2 := h l s b
      have h3 := h0 l s b
      linarith
    welfare_eq := fun l s b => by
      show C.welfare l s b + x l s b = _
      rw [C.welfare_eq]; ring
    payoffIf := fun l s b a => C.payoffIf l s b a + x l s b
    payoff_act := fun l s b => by
      show C.payoffIf l s b (C.act l s b) + x l s b = C.welfare l s b + x l s b + C.malice l s b
      rw [C.payoff_act]; ring
    self_interest := fun l s b ha hs a => add_le_add_left (C.self_interest l s b ha hs a) _ }

theorem recount_full (C : Contract W) (x : Count C) (h0 : ∀ l s b, 0 ≤ x l s b) (h : ∀ l s b, x l s b ≤ C.suffering l s b) (at_ : C.Law → C.State → W.Being → Prop) (ha : ∀ l s b, ¬ at_ l s b → x l s b = 0) :
    ∃ N : NeededForce (recount C x h0 h), N.attacks = at_ ∧ N.loss = x ∧ N.full = C.welfare ∧ N.fullSuffering = C.suffering :=
  ⟨⟨at_, x, x, h0, fun _ _ _ => le_rfl, ha⟩, rfl, rfl, funext fun l => funext fun s => funext fun b => by
    show C.welfare l s b + x l s b - x l s b = _
    ring, funext fun l => funext fun s => funext fun b => by
    show C.suffering l s b - x l s b + x l s b = _
    ring⟩

noncomputable def uncount (N : NeededForce C) (h : ∀ l s b, ¬ W.sentient b → N.loss l s b = 0) : Contract W :=
  { C with
    welfare := N.full
    suffering := fun l s b => C.suffering l s b + N.loss l s b
    suffering_nonneg := fun l s b => add_nonneg (C.suffering_nonneg l s b) (N.loss_nonneg l s b)
    suffering_sentient := fun l s b hb => by
      show C.suffering l s b + N.loss l s b = 0
      rw [C.suffering_sentient l s b hb, h l s b hb, add_zero]
    welfare_eq := fun l s b => by
      show C.welfare l s b - N.loss l s b = _
      rw [C.welfare_eq]; ring
    payoffIf := fun l s b a => C.payoffIf l s b a - N.loss l s b
    payoff_act := fun l s b => by
      show C.payoffIf l s b (C.act l s b) - N.loss l s b = C.welfare l s b - N.loss l s b + C.malice l s b
      rw [C.payoff_act]; ring
    self_interest := fun l s b ha hs a => sub_le_sub_right (C.self_interest l s b ha hs a) _ }

theorem uncount_justified (h : ∀ l s b, ¬ W.sentient b → N.loss l s b = 0) (l : C.Law) : (uncount N h).Justified l ↔ Stands N.full C.feasible l := Iff.rfl

noncomputable def carry (C : Contract W) [Fintype W.Being] (c σ : Count C) (h0 : ∀ l s b, 0 ≤ σ l s b) (h1 : ∀ l s b, ¬ W.sentient b → σ l s b = 0) {K : ℝ} (hK : ∀ l s b, 0 ≤ c l s b + σ l s b + K) : Contract W :=
  { C with
    welfare := c
    suffering := σ
    suffering_nonneg := h0
    suffering_sentient := h1
    share := fun l s b => c l s b + σ l s b + K
    share_nonneg := hK
    good := fun _ x _ => x - K
    env := fun l s _ _ => ∑ b, (c l s b + σ l s b + K)
    use := fun l s _ _ => ∑ b, (c l s b + σ l s b + K)
    regen := fun _ x => 2 * x
    welfare_eq := fun l s b => by
      show c l s b = c l s b + σ l s b + K - K - σ l s b
      ring
    good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
    good_mono_env := fun _ _ => monotone_const
    use_nonneg := fun l s _ _ => sum_nonneg fun b _ => hK l s b
    env_nonneg := fun l s _ _ => sum_nonneg fun b _ => hK l s b
    env_step := fun l s _ _ => by ring
    regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
    budget := fun l s _ _ g _ => sum_le_sum_of_subset_of_nonneg (subset_univ g) fun b _ _ => hK l s b
    payoffIf := fun l s b a => C.payoffIf l s b a - C.welfare l s b + c l s b
    payoff_act := fun l s b => by
      show C.payoffIf l s b (C.act l s b) - C.welfare l s b + c l s b = c l s b + C.malice l s b
      rw [C.payoff_act]; ring
    self_interest := fun l s b ha hs a => add_le_add_left (sub_le_sub_right (C.self_interest l s b ha hs a) _) _ }

theorem carry_spec (C : Contract W) [Fintype W.Being] (c σ : Count C) (h0 : ∀ l s b, 0 ≤ σ l s b) (h1 : ∀ l s b, ¬ W.sentient b → σ l s b = 0) {K : ℝ} (hK : ∀ l s b, 0 ≤ c l s b + σ l s b + K) :
    (carry C c σ h0 h1 hK).welfare = c ∧ (carry C c σ h0 h1 hK).suffering = σ ∧ (carry C c σ h0 h1 hK).prob = C.prob ∧ (carry C c σ h0 h1 hK).bad = C.bad ∧
      (carry C c σ h0 h1 hK).malice = C.malice ∧ (carry C c σ h0 h1 hK).free = C.free ∧ (carry C c σ h0 h1 hK).feasible = C.feasible := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section Pairs

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ}

theorem sup_iff_not_weak : Sup P w x y ↔ Weak P w x y ∧ ¬ Weak P w y x := by
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, h⟩ h' => absurd (h' φ hφ) (not_le.2 h), fun h => ?_⟩
  by_contra hc
  exact h fun φ hφ => not_lt.1 fun hl => hc ⟨φ, hφ, hl⟩

variable {a b c d : ℝ}

theorem pair_weak : Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![a, b] ![c, d] ↔ min c d ≤ min a b ∧ c + d ≤ a + b := by
  rw [weak_iff_caps]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  constructor
  · intro h
    have h1 := h (min c d); have h2 := h (max (max a b) (max c d))
    rw [min_eq_right (min_le_left c d), min_eq_right (min_le_right c d)] at h1
    rw [min_eq_left ((le_max_left c d).trans (le_max_right _ _)), min_eq_left ((le_max_right c d).trans (le_max_right _ _)),
      min_eq_left ((le_max_left a b).trans (le_max_left _ _)), min_eq_left ((le_max_right a b).trans (le_max_left _ _))] at h2
    exact ⟨le_min (by linarith [min_le_left a (min c d), min_le_right b (min c d)]) (by linarith [min_le_right a (min c d), min_le_left b (min c d)]), h2⟩
  · rintro ⟨h1, h2⟩ k
    simp only [min_def] at *
    split_ifs at * <;> linarith

theorem pair_sup : Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![a, b] ![c, d] ↔
    (min c d ≤ min a b ∧ c + d ≤ a + b) ∧ ¬ (min a b ≤ min c d ∧ a + b ≤ c + d) := by rw [sup_iff_not_weak, pair_weak, pair_weak]

end Pairs

noncomputable def rival (x y : Fin 2 → ℝ) (attack : Bool) : Fin 2 → ℝ := ![if attack then max (x 0) (y 0) else x 0, x 1]

def three : Fin 3 → Fin 2 → ℝ := ![![5, 3], ![1, 6], ![-3, 5]]

def attackIn : Fin 3 → Bool := ![false, false, true]

theorem rival_ring (i : Fin 3) : Sup univ (fun _ => 1) (rival (three i) (three (i + 1)) (attackIn i)) (rival (three (i + 1)) (three i) (attackIn (i + 1))) := by
  unfold rival
  rw [pair_sup]
  fin_cases i <;> norm_num [three, attackIn]

end Lex.AttackersLoss
