import Lex.Bridges

open Finset Filter

namespace Lex.RankedRules

open Contract

section Verdict

variable {W : World} {C : Contract W}

structure Verdict (C : Contract W) (lB lP : C.Law) : Prop where
  superior : C.Superior lB lP
  not_justified : lB ∈ C.feasible → ¬ C.Justified lP
  within_pair : lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB
  justified : lB ∈ C.feasible → Bridges.Covers C {lB, lP} → C.Justified lB

theorem justifiedWithin_pair {lB lP : C.Law} (hB : lB ∈ C.feasible) (h : ¬ C.Superior lP lB) :
    C.JustifiedWithin {lB, lP} lB := by
  refine ⟨hB, Set.mem_insert _ _, fun m _ hm hsup => ?_⟩
  rcases Set.mem_insert_iff.1 hm with rfl | hm'
  · exact Contract.superior_irrefl _ hsup
  · rw [Set.mem_singleton_iff] at hm'
    subst hm'
    exact h hsup

theorem verdict_of_superior {lB lP : C.Law} (h : C.Superior lB lP) : Verdict C lB lP where
  superior := h
  not_justified hB hj := hj.2 lB hB h
  within_pair hB := justifiedWithin_pair hB (Contract.superior_asymm h)
  justified hB hF := Bridges.justified_of_family hF (justifiedWithin_pair hB (Contract.superior_asymm h))

theorem verdict_of_pareto {lB lP : C.Law} (hle : ∀ s b, C.welfare lP s b ≤ C.welfare lB s b)
    (hlt : ∃ s b, C.welfare lP s b < C.welfare lB s b) : Verdict C lB lP :=
  verdict_of_superior (superior_of_paretoBetter ⟨hle, hlt⟩)

theorem rule_idle {S : Set C.Law}
    (h : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ Verdict C l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S :=
  justifiedWithin_iff_of_dominated fun l hl hS => by
    obtain ⟨l', hl', hS', hV⟩ := h l hl hS
    exact ⟨l', hl', hS', hV.superior⟩

end Verdict

section Torture

variable {W : World} {C : Contract W}

structure Torture (C : Contract W) (lT lB : C.Law) where
  info : C.Law → C.State → ℝ
  base : C.State → W.Being → ℝ
  avert : C.State → W.Being → ℝ → ℝ
  avert_mono : ∀ s b, Monotone (avert s b)
  pain : C.State → W.Being → ℝ
  pain_nonneg : ∀ s b, 0 ≤ pain s b
  pain_some : ∃ s b, 0 < pain s b
  welfare_T : ∀ s b, C.welfare lT s b = base s b + avert s b (info lT s) - pain s b
  welfare_B : ∀ s b, C.welfare lB s b = base s b + avert s b (info lB s)

def Torture.Unreliable {lT lB : C.Law} (M : Torture C lT lB) : Prop := ∀ s, M.info lT s ≤ M.info lB s

theorem Torture.ban_verdict {lT lB : C.Law} (M : Torture C lT lB) (hU : M.Unreliable) : Verdict C lB lT := by
  refine verdict_of_pareto (fun s b => ?_) ?_
  · rw [M.welfare_T, M.welfare_B]
    linarith [M.avert_mono s b (hU s), M.pain_nonneg s b]
  · obtain ⟨s, b, h⟩ := M.pain_some
    refine ⟨s, b, ?_⟩
    rw [M.welfare_T, M.welfare_B]
    linarith [M.avert_mono s b (hU s)]

theorem torture_ban_of_deep {lT lB : C.Law} {lo hi : ℝ} (hB : Banded C lT lB lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, netGain C lT lB T < 0) : Verdict C lB lT :=
  verdict_of_superior (superior_of_banded hB hlh hnet)

theorem torture_rule_idle {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ ∃ M : Torture C l l', M.Unreliable)
    {l : C.Law} : C.JustifiedWithin (TortureRule C permits) l ↔ C.Justified l ∧ ¬ permits l :=
  rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, M, hU⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, M.ban_verdict hU⟩

end Torture

section Killing

variable {W : World} {C : Contract W}

open Classical in

noncomputable def toll (C : Contract W) (dead : C.Law → C.State → W.Being → Prop) (l : C.Law) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (if dead l s b then 1 else 0)

structure DeathToll (C : Contract W) (lB lP : C.Law) where
  dead : C.Law → C.State → W.Being → Prop
  lo : ℝ
  m : ℝ
  lo_le : lo ≤ m
  deadP : ∀ s b, dead lP s b → C.welfare lP s b ≤ lo
  deadB : ∀ s b, dead lB s b → lo ≤ C.welfare lB s b
  aliveP : ∀ s b, ¬ dead lP s b → C.welfare lP s b ≤ m
  aliveB : ∀ s b, ¬ dead lB s b → m ≤ C.welfare lB s b
  toll : ∀ᶠ T in atTop, RankedRules.toll C dead lB T ≤ RankedRules.toll C dead lP T
  strict : (lo < m ∧ ∀ᶠ T in atTop, RankedRules.toll C dead lB T < RankedRules.toll C dead lP T) ∨
    ∃ s b, ¬ dead lP s b ∧ C.welfare lP s b < m

namespace DeathToll

variable {lB lP : C.Law}

open Classical in

theorem level_eq (M : DeathToll C lB lP) (φ : ℝ → ℝ) (l : C.Law) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ M.m - (φ M.m - φ M.lo) * (if M.dead l s b then 1 else 0))
      = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ M.m) -
        (φ M.m - φ M.lo) * RankedRules.toll C M.dead l T := by
  unfold RankedRules.toll
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

open Classical in

theorem le_valueB (M : DeathToll C lB lP) {φ : ℝ → ℝ} (hφ : Monotone φ) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ M.m - (φ M.m - φ M.lo) * (if M.dead lB s b then 1 else 0))
      ≤ C.value T φ lB := by
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s b).le
  by_cases h : M.dead lB s b
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.deadB s b h)]
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.aliveB s b h)]

open Classical in

theorem valueP_le (M : DeathToll C lB lP) {φ : ℝ → ℝ} (hφ : Monotone φ) (T : ℕ) :
    C.value T φ lP ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ M.m - (φ M.m - φ M.lo) * (if M.dead lP s b then 1 else 0)) := by
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s b).le
  by_cases h : M.dead lP s b
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.deadP s b h)]
  · simp only [h, ↓reduceIte]
    linarith [hφ (M.aliveP s b h)]

theorem value_le (M : DeathToll C lB lP) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∀ᶠ T in atTop, C.value T φ lP ≤ C.value T φ lB := by
  refine M.toll.mono fun T hT => ?_
  have h1 := M.valueP_le hφ T
  have h2 := M.le_valueB hφ T
  rw [M.level_eq] at h1 h2
  have hc : 0 ≤ φ M.m - φ M.lo := sub_nonneg.2 (hφ M.lo_le)
  nlinarith [mul_le_mul_of_nonneg_left hT hc]

theorem ban_verdict (M : DeathToll C lB lP) : Verdict C lB lP := by
  refine verdict_of_superior ⟨M.toll.mono fun T hT φ hφ => ?_, id, chooser_id, ?_⟩
  · have h1 := M.valueP_le hφ.1 T
    have h2 := M.le_valueB hφ.1 T
    rw [M.level_eq] at h1 h2
    have hc : 0 ≤ φ M.m - φ M.lo := sub_nonneg.2 (hφ.1 M.lo_le)
    nlinarith [mul_le_mul_of_nonneg_left hT hc]
  rcases M.strict with ⟨hlm, hlt⟩ | ⟨s₀, b₀, hd, hlt⟩
  · refine hlt.mono fun T hT => ?_
    have h1 := M.valueP_le (φ := id) monotone_id T
    have h2 := M.le_valueB (φ := id) monotone_id T
    rw [M.level_eq] at h1 h2
    have hc : 0 < id M.m - id M.lo := by simp only [id]; linarith
    nlinarith [mul_lt_mul_of_pos_left hT hc]
  · classical
    refine (M.toll.and (eventually_ge_atTop (W.gen b₀))).mono fun T ⟨hT, hgen⟩ => ?_
    have hb₀ : b₀ ∈ W.upto T := W.mem_upto.2 hgen
    have h1 : C.value T id lP <
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
          (id M.m - (id M.m - id M.lo) * (if M.dead lP s b then 1 else 0)) := by
      unfold Contract.value
      refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
        (weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
      · by_cases h : M.dead lP s b
        · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.deadP s b h]
        · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.aliveP s b h]
      · refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s₀ b).le)
          ⟨b₀, hb₀, mul_lt_mul_of_pos_left ?_ (weight_pos s₀ b₀)⟩
        · by_cases h : M.dead lP s₀ b
          · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.deadP s₀ b h]
          · simp only [h, ↓reduceIte]; simp only [id]; linarith [M.aliveP s₀ b h]
        · simp only [hd, ↓reduceIte]; simp only [id]; linarith
    have h2 := M.le_valueB (φ := id) monotone_id T
    rw [M.level_eq] at h1 h2
    have hc : 0 ≤ id M.m - id M.lo := by simp only [id]; linarith [M.lo_le]
    nlinarith [mul_le_mul_of_nonneg_left hT hc]

end DeathToll

theorem sacrifice_rule_idle {kills : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, kills l → ∃ l' ∈ C.feasible, ¬ kills l' ∧ Nonempty (DeathToll C l' l))
    {l : C.Law} : C.JustifiedWithin (SacrificeRule C kills) l ↔ C.Justified l ∧ ¬ kills l :=
  rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, ⟨M⟩⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, M.ban_verdict⟩

theorem prohibition_never_beaten {lB lP : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lB s b)
    (hdeep : ∃ s b, C.welfare lP s b < t) :
    ¬ C.Superior lP lB ∧ (lB ∈ C.feasible → C.JustifiedWithin {lB, lP} lB) :=
  ⟨not_superior_of_floor hfl hdeep, fun hB => justifiedWithin_pair hB (not_superior_of_floor hfl hdeep)⟩

theorem toll_stationary {k e a v : ℝ} :
    k ≤ (1 - e) * 1 + e * (1 + k) + a + v ↔ (1 - e) * k - 1 ≤ a + v := by
  constructor <;> intro h <;> linarith

theorem numbers_defeat_fixed_costs {e a v : ℝ} (he : e < 1) :
    ∃ k : ℝ, ¬ (k ≤ (1 - e) * 1 + e * (1 + k) + a + v) := by
  refine ⟨(a + v + 2) / (1 - e), fun h => ?_⟩
  rw [toll_stationary] at h
  have h1 : (1 - e) * ((a + v + 2) / (1 - e)) = a + v + 2 := mul_div_cancel₀ _ (by linarith)
  linarith

end Killing

section Paternalism

variable {W : World} {C : Contract W}

structure SelfKnowledge (C : Contract W) (lC lL : C.Law) (b : W.Being) where
  Opt : Type
  menu : C.Law → Set Opt
  pick : C.Law → C.State → Opt
  val : C.State → Opt → ℝ
  pick_mem : ∀ s, pick lC s ∈ menu lC
  sub : menu lC ⊆ menu lL
  best : ∀ s, ∀ o ∈ menu lL, val s o ≤ val s (pick lL s)
  ownC : ∀ s, C.welfare lC s b = val s (pick lC s)
  ownL : ∀ s, C.welfare lL s b = val s (pick lL s)
  others : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lL s c
  worth : ∃ s, ∃ o ∈ menu lL, val s (pick lC s) < val s o

theorem SelfKnowledge.lift_verdict {lC lL : C.Law} {b : W.Being} (M : SelfKnowledge C lC lL b) :
    Verdict C lL lC := by
  have hb : ∀ s, C.welfare lC s b ≤ C.welfare lL s b := fun s => by
    rw [M.ownC, M.ownL]
    exact M.best s _ (M.sub (M.pick_mem s))
  refine verdict_of_pareto (fun s c => ?_) ?_
  · by_cases hc : c = b
    · subst hc; exact hb s
    · exact M.others s c hc
  · obtain ⟨s, o, ho, hlt⟩ := M.worth
    refine ⟨s, b, ?_⟩
    rw [M.ownC, M.ownL]
    exact lt_of_lt_of_le hlt (M.best s o ho)

structure Exit (C : Contract W) (lE lN : C.Law) (b cp : W.Being) where
  stay : C.State → ℝ
  exit : C.State → ℝ
  dmg : C.State → ℝ
  welfare_E_b : ∀ s, C.welfare lE s b = stay s
  welfare_N_b : ∀ s, C.welfare lN s b = max (stay s) (exit s - dmg s)
  whole : ∀ s, C.welfare lE s cp ≤ C.welfare lN s cp
  third : ∀ s c, c ≠ b → c ≠ cp → C.welfare lE s c ≤ C.welfare lN s c
  leaves : ∃ s, stay s < exit s - dmg s

theorem Exit.lift_verdict {lE lN : C.Law} {b cp : W.Being} (M : Exit C lE lN b cp) : Verdict C lN lE := by
  refine verdict_of_pareto (fun s c => ?_) ?_
  · by_cases hc : c = b
    · subst hc; rw [M.welfare_E_b, M.welfare_N_b]; exact le_max_left _ _
    · by_cases hp : c = cp
      · subst hp; exact M.whole s
      · exact M.third s c hc hp
  · obtain ⟨s, h⟩ := M.leaves
    refine ⟨s, b, ?_⟩
    rw [M.welfare_E_b, M.welfare_N_b]
    exact lt_of_lt_of_le h (le_max_right _ _)

end Paternalism

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def tuInfo (l : Bool) (_ : Fin 3 × Unit) : ℝ := if l then 1 / 2 else 1

noncomputable def tuBase (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 0 else -2

noncomputable def tuAvert (_ : Fin 3 × Unit) (b : Fin 3) (i : ℝ) : ℝ := if b = 2 then 0 else i

noncomputable def tuPain (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 3 else 0

noncomputable def wTU (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  tuBase s b + tuAvert s b (tuInfo l s) - (if l then tuPain s b else 0)

theorem unreliable_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : Torture C lT lB),
      lT ≠ lB ∧ M.Unreliable ∧ BadMinority C ∧ C.Superior lB lT ∧ ¬ C.Justified lT ∧ C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wTU (fun _ _ _ => ()) (fun _ _ => True)
  let M : Torture C true false :=
    { info := tuInfo
      base := tuBase
      avert := tuAvert
      avert_mono := fun s b x y h => by simp only [tuAvert]; split_ifs <;> linarith
      pain := tuPain
      pain_nonneg := fun s b => by simp only [tuPain]; split_ifs <;> norm_num
      pain_some := ⟨((0 : Fin 3), ()), 2, by norm_num [tuPain]⟩
      welfare_T := fun s b => by show wTU true s b = _; simp [wTU]
      welfare_B := fun s b => by show wTU false s b = _; simp [wTU] }
  have hU : M.Unreliable := fun s => by show tuInfo true s ≤ tuInfo false s; norm_num [tuInfo]
  have hV := M.ban_verdict hU
  exact ⟨C, true, false, M, fun h => Bool.noConfusion h, hU, mk3_badMinority _ _ _, hV.superior,
    hV.not_justified (Set.mem_univ _), (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hV.superior)⟩

noncomputable def rbInfo (l : Bool) (s : Fin 3 × Bool) : ℝ := if l && s.2 then 1 else 0

noncomputable def rbBase (_ : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 0 then -2 else 0

noncomputable def rbAvert (_ : Fin 3 × Bool) (b : Fin 3) (i : ℝ) : ℝ := if b = 0 then 2 * i else 0

noncomputable def rbPain (_ : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 2 then 3 else 0

noncomputable def wRB (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  rbBase s b + rbAvert s b (rbInfo l s) - (if l then rbPain s b else 0)

theorem robust_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : Torture C lT lB),
      ¬ M.Unreliable ∧ Banded C lT lB (-2) 0 ∧ BadMinority C ∧ C.Superior lB lT ∧ ¬ C.Justified lT ∧
        C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wRB (fun _ _ _ => ()) (fun _ _ => True)
  let M : Torture C true false :=
    { info := rbInfo
      base := rbBase
      avert := rbAvert
      avert_mono := fun s b x y h => by simp only [rbAvert]; split_ifs <;> linarith
      pain := rbPain
      pain_nonneg := fun s b => by simp only [rbPain]; split_ifs <;> norm_num
      pain_some := ⟨((0 : Fin 3), true), 2, by norm_num [rbPain]⟩
      welfare_T := fun s b => by show wRB true s b = _; simp [wRB]
      welfare_B := fun s b => by show wRB false s b = _; simp [wRB] }
  have hU : ¬ M.Unreliable := fun h => by
    have := h ((0 : Fin 3), true)
    change rbInfo true ((0 : Fin 3), true) ≤ rbInfo false ((0 : Fin 3), true) at this
    norm_num [rbInfo] at this
  have hB : Banded C true false (-2) 0 := by
    intro s b
    show (wRB true s b < wRB false s b → wRB true s b ≤ -2 ∧ wRB false s b ≤ 0) ∧
      (wRB false s b < wRB true s b → -2 ≤ wRB false s b ∧ 0 ≤ wRB true s b)
    rcases s with ⟨j, z⟩
    fin_cases b <;> cases z <;> norm_num [wRB, rbBase, rbAvert, rbInfo, rbPain]
  have hnet : ∀ᶠ T in atTop, netGain C true false T < 0 := Eventually.of_forall fun T => by
    rw [← value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wRB, rbBase, rbAvert, rbInfo, rbPain]
  have hV := torture_ban_of_deep hB (by norm_num) hnet
  exact ⟨C, true, false, M, hU, hB, mk3_badMinority _ _ _, hV.superior, hV.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hV.superior)⟩

noncomputable def bmInfo (l : Bool) (_ : Fin 3 × Unit) : ℝ := if l then 1 else 0

noncomputable def bmBase (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 0 else -4

noncomputable def bmAvert (_ : Fin 3 × Unit) (b : Fin 3) (i : ℝ) : ℝ := if b = 2 then 0 else 4 * i

noncomputable def bmPain (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 2 then 3 else 0

noncomputable def wBM (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  bmBase s b + bmAvert s b (bmInfo l s) - (if l then bmPain s b else 0)

theorem bomb_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : Torture C lT lB),
      ¬ M.Unreliable ∧ BadMinority C ∧ C.Superior lT lB ∧ ¬ C.Justified lB ∧ C.Justified lT := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBM (fun _ _ _ => ()) (fun _ _ => True)
  let M : Torture C true false :=
    { info := bmInfo
      base := bmBase
      avert := bmAvert
      avert_mono := fun s b x y h => by simp only [bmAvert]; split_ifs <;> linarith
      pain := bmPain
      pain_nonneg := fun s b => by simp only [bmPain]; split_ifs <;> norm_num
      pain_some := ⟨((0 : Fin 3), ()), 2, by norm_num [bmPain]⟩
      welfare_T := fun s b => by show wBM true s b = _; simp [wBM]
      welfare_B := fun s b => by show wBM false s b = _; simp [wBM] }
  have hU : ¬ M.Unreliable := fun h => by
    have := h ((0 : Fin 3), ())
    change bmInfo true ((0 : Fin 3), ()) ≤ bmInfo false ((0 : Fin 3), ()) at this
    norm_num [bmInfo] at this
  have hsup : C.Superior true false := by
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      refine Finset.sum_le_sum fun s _ => ?_
      norm_num [wBM, bmBase, bmAvert, bmInfo, bmPain]
      linarith [hφ.1 (show (-4 : ℝ) ≤ 0 by norm_num), hφ.1 (show (-4 : ℝ) ≤ -3 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wBM, bmBase, bmAvert, bmInfo, bmPain]
  exact ⟨C, true, false, M, hU, mk3_badMinority _ _ _, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup)⟩

noncomputable def wK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if l then (if s.2 then (if b = 2 then -4 else -1) else (if b = 0 then -3 else -1))
  else (if s.2 then (if b = 2 then 0 else -3) else 0)

def deadK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : Prop := wK l s b ≤ -3

open Classical in

theorem tollK (T : ℕ) (l : Bool) :
    toll (mk3 (kd := kd) (hna := hna) Bool Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)) deadK l T =
      ∑ s : Fin 3 × Bool, ∑ b : Fin 3, (if wK l s b ≤ -3 then (1 : ℝ) else 0) := by
  unfold toll
  rw [Worlds.upto_pers]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  show (1 : ℝ) * 1 * _ = _
  rw [one_mul, one_mul]
  rfl

theorem toll_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lP : C.Law) (_ : DeathToll C lB lP),
      lB ≠ lP ∧ BadMinority C ∧ C.Superior lB lP ∧ ¬ C.Justified lP ∧ C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)
  have htoll : ∀ T, toll C deadK false T ≤ toll C deadK true T := fun T => by
    rw [tollK, tollK]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wK]
  let M : DeathToll C false true :=
    { dead := deadK
      lo := -3
      m := 0
      lo_le := by norm_num
      deadP := fun s b h => le_trans (show wK true s b ≤ -3 from h) le_rfl
      deadB := fun s b h => by
        show (-3 : ℝ) ≤ wK false s b
        rcases s with ⟨j, z⟩
        fin_cases b <;> cases z <;> norm_num [wK]
      aliveP := fun s b h => by
        change ¬ wK true s b ≤ -3 at h
        show wK true s b ≤ 0
        revert h
        rcases s with ⟨j, z⟩
        fin_cases b <;> cases z <;> norm_num [wK]
      aliveB := fun s b h => by
        change ¬ wK false s b ≤ -3 at h
        show (0 : ℝ) ≤ wK false s b
        revert h
        rcases s with ⟨j, z⟩
        fin_cases b <;> cases z <;> norm_num [wK]
      toll := Eventually.of_forall htoll
      strict := Or.inr ⟨((0 : Fin 3), true), 0, by
        show ¬ wK true ((0 : Fin 3), true) 0 ≤ -3 ∧ wK true ((0 : Fin 3), true) 0 < 0
        norm_num [wK]⟩ }
  have hV := M.ban_verdict
  exact ⟨C, false, true, M, fun h => Bool.noConfusion h, mk3_badMinority _ _ _, hV.superior,
    hV.not_justified (Set.mem_univ _), (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hV.superior)⟩

noncomputable def wML (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -4 else 0) else (if b = 2 then 0 else -3)

theorem meansLoss_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lP : C.Law),
      BadMinority C ∧ (∀ s b, (-3 : ℝ) ≤ C.welfare lB s b) ∧ (∃ s b, C.welfare lP s b < -3) ∧
        ¬ C.Superior lP lB ∧ C.Justified lB ∧ C.Justified lP := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wML (fun _ _ _ => ()) (fun _ _ => True)
  have hfl : ∀ s b, (-3 : ℝ) ≤ C.welfare false s b := fun s b => by
    show (-3 : ℝ) ≤ wML false s b
    fin_cases b <;> norm_num [wML]
  have hdeep : ∃ s b, C.welfare true s b < -3 := ⟨((0 : Fin 3), ()), 2, by show wML true ((0 : Fin 3), ()) 2 < -3; norm_num [wML]⟩
  have h1 := (prohibition_never_beaten hfl hdeep).1
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wML]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hfl, hdeep, h1, (mk3_justified_iff _ _ _ false).2 h1,
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Eventually.of_forall hU))⟩

theorem sacrifice_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Superior lK lP ∧ ¬ C.Justified lP ∧ C.Justified lK :=
  Defences.Models.lives_model

noncomputable def gVal (s : Fin 3 × Bool) (o : Bool) : ℝ := if o then (if s.2 then 2 else -1) else 0

noncomputable def wSK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 0 then gVal s (l && s.2) else 1

def frP (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ 0

theorem reversal_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lL : C.Law) (_ : SelfKnowledge C lC lL 0),
      lC ≠ lL ∧ BadMinority C ∧ ¬ C.free lC 0 () ∧ C.Superior lL lC ∧ ¬ C.Justified lC ∧ C.Justified lL := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wSK (fun _ _ _ => ()) frP
  let M : SelfKnowledge C false true 0 :=
    { Opt := Bool
      menu := fun l => if l then Set.univ else {false}
      pick := fun l s => l && s.2
      val := gVal
      pick_mem := fun s => by simp
      sub := fun o _ => by simp
      best := fun s o _ => by
        rcases s with ⟨j, z⟩
        cases o <;> cases z <;> norm_num [gVal]
      ownC := fun s => by show wSK false s 0 = _; simp [wSK]
      ownL := fun s => by show wSK true s 0 = _; simp [wSK]
      others := fun s c hc => by show wSK false s c ≤ wSK true s c; simp [wSK, hc]
      worth := ⟨((0 : Fin 3), true), true, by simp, by norm_num [gVal]⟩ }
  have hV := M.lift_verdict
  exact ⟨C, false, true, M, fun h => Bool.noConfusion h, mk3_badMinority _ _ _, by show ¬ frP false 0; simp [frP],
    hV.superior, hV.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hV.superior)⟩

noncomputable def wRK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 0 then gVal s l else 1

theorem risk_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lL : C.Law),
      BadMinority C ∧ ¬ C.free lC 0 () ∧ (∀ T, C.value T id lC < C.value T id lL) ∧
        (∀ T, C.value T (fun x => min x 0) lL < C.value T (fun x => min x 0) lC) ∧ C.Justified lC ∧
          C.Justified lL := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wRK (fun _ _ _ => ()) frP
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wRK, gVal]
  have hM : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wRK, gVal]
  exact ⟨C, false, true, mk3_badMinority _ _ _, by show ¬ frP false 0; simp [frP], hU, hM,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Eventually.of_forall hM)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Eventually.of_forall hU))⟩

noncomputable def wIF (l : Fin 3) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then (if l = 0 then 0 else if l = 1 then gVal s true else gVal s s.2) else 1

def ifMenu (l : Fin 3) : Set Bool := if l = 0 then {false} else Set.univ

def ifPick (l : Fin 3) (s : Fin 3 × Bool) : Bool := if l = 0 then false else s.2

theorem inform_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lU lI : C.Law) (_ : SelfKnowledge C lC lI 0),
      BadMinority C ∧ ¬ C.Superior lU lC ∧ ¬ C.Justified lC ∧ ¬ C.Justified lU ∧ C.Justified lI := by
  let C := mk3 (kd := kd) (hna := hna) Bool (Fin 3) Unit wIF (fun _ _ _ => ()) (fun l b => l ≠ 0 ∨ b ≠ 0)
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  let M : SelfKnowledge C 0 2 0 :=
    { Opt := Bool
      menu := ifMenu
      pick := ifPick
      val := gVal
      pick_mem := fun s => by show ifPick 0 s ∈ ifMenu 0; simp [ifPick, ifMenu]
      sub := fun o _ => by show o ∈ ifMenu 2; simp [ifMenu, h20]
      best := fun s o _ => by
        show gVal s o ≤ gVal s (ifPick 2 s)
        rcases s with ⟨j, z⟩
        cases o <;> cases z <;> norm_num [gVal, ifPick, h20]
      ownC := fun s => by show wIF 0 s 0 = gVal s (ifPick 0 s); simp [wIF, gVal, ifPick]
      ownL := fun s => by show wIF 2 s 0 = gVal s (ifPick 2 s); simp [wIF, ifPick, h20]
      others := fun s c hc => by show wIF 0 s c ≤ wIF 2 s c; simp [wIF, hc]
      worth := ⟨((0 : Fin 3), true), true, by show true ∈ ifMenu 2; simp [ifMenu, h20],
        by show gVal _ (ifPick 0 _) < gVal _ true; norm_num [gVal, ifPick]⟩ }
  have hle : ∀ l s b, C.welfare l s b ≤ C.welfare 2 s b := fun l s b => by
    show wIF l s b ≤ wIF 2 s b
    rcases s with ⟨j, z⟩
    fin_cases l <;> fin_cases b <;> cases z <;> norm_num [wIF, gVal]
  have hM : ∀ T, C.value T (fun x => min x 0) 1 < C.value T (fun x => min x 0) 0 := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wIF, gVal]
  refine ⟨C, 0, 1, 2, M, mk3_badMinority _ _ _, not_superior_of_lt (chooser_min 0) (Eventually.of_forall hM),
    M.lift_verdict.not_justified (Set.mem_univ _), ?_, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le (hle l')⟩⟩
  refine not_justified_of_better (l' := 2) (Set.mem_univ _) (hle 1) ⟨((0 : Fin 3), false), 0, ?_⟩
  show wIF 1 ((0 : Fin 3), false) 0 < wIF 2 ((0 : Fin 3), false) 0
  norm_num [wIF, gVal]

noncomputable def exStay (s : Fin 3 × Bool) : ℝ := if s.2 then -2 else 1

noncomputable def exExit (s : Fin 3 × Bool) : ℝ := if s.2 then 2 else 0

noncomputable def wEX (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then max (exStay s) (exExit s - 1) else exStay s) else if b = 1 then 2 else 0

theorem exit_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lE lN : C.Law) (_ : Exit C lE lN 0 1),
      lE ≠ lN ∧ BadMinority C ∧ C.Superior lN lE ∧ ¬ C.Justified lE ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wEX (fun _ _ _ => ()) (fun _ _ => True)
  let M : Exit C false true 0 1 :=
    { stay := exStay
      exit := exExit
      dmg := fun _ => 1
      welfare_E_b := fun s => by show wEX false s 0 = _; simp [wEX]
      welfare_N_b := fun s => by show wEX true s 0 = _; simp [wEX]
      whole := fun s => by show wEX false s 1 ≤ wEX true s 1; simp [wEX]
      third := fun s c h0 h1 => by show wEX false s c ≤ wEX true s c; simp [wEX, h0, h1]
      leaves := ⟨((0 : Fin 3), true), by norm_num [exStay, exExit]⟩ }
  have hV := M.lift_verdict
  exact ⟨C, false, true, M, fun h => Bool.noConfusion h, mk3_badMinority _ _ _, hV.superior,
    hV.not_justified (Set.mem_univ _), (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hV.superior)⟩

noncomputable def wJP (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if s.2 && l then (if b = 0 then 1 else if b = 1 then -2 else 0)
  else (if b = 0 then (if s.2 then -2 else 1) else if b = 1 then 2 else 0)

theorem judgmentProof_boundary :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lE lN : C.Law),
      BadMinority C ∧ C.Superior lE lN ∧ ¬ C.Justified lN ∧ C.Justified lE := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wJP (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior false true := by
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      refine Finset.sum_le_sum fun s _ => ?_
      rcases s with ⟨j, z⟩
      cases z
      · norm_num [wJP]
      · norm_num [wJP]
        linarith [hφ.1 (show (1 : ℝ) ≤ 2 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
      norm_num [wJP]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup, fun hj => hj.2 false (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

end Models

end Lex.RankedRules
