import Lex.APGRowsIIModels
import Lex.APGRowsIIHyp
import Lex.CoreAPGGap
import Lex.ReadingsDerived
import Lex.AttainedFloor
import Lex.InfoGuarantee
import Lex.RuleResidues
import Lex.ConstGaps
import Lex.PersonalRights
import Lex.Environment

namespace Lex.WithinAveraged

open Finset Filter Contract APGRowsII CoreAPGBridge

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem withinG_iff {S : Set C.Law} {l : C.Law} : JustifiedWithinG C cap S l ↔
    l ∈ C.feasible ∧ l ∈ S ∧ ∀ l' ∈ C.feasible, l' ∈ S → ¬ C.SuperiorAPG cap l' l := by
  unfold JustifiedWithinG
  simp only [superiorAPG_iff_superiorFL]

theorem not_superiorAPG_of_floor_apg {l l' : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.apgProfile cap (C.welfare l) s b)
    (hlow : ∃ s b, C.apgProfile cap (C.welfare l') s b < t) : ¬ C.SuperiorAPG cap l' l := fun h => by
  obtain ⟨s, b, hb⟩ := hlow
  exact absurd (AttainedFloor.ge_of_prefersP h.1 hfl s b) (not_le.2 hb)

theorem justifiedAPG_of_floor_apg {l : C.Law} {t : ℝ}
    (h : JustifiedWithinG C cap {l | ∀ s b, t ≤ C.apgProfile cap (C.welfare l) s b} l) : C.JustifiedAPG cap l := by
  obtain ⟨hf, hS, hmax⟩ := withinG_iff.1 h
  refine ⟨hf, fun l' hl' hsup => ?_⟩
  by_cases hfl : ∀ s b, t ≤ C.apgProfile cap (C.welfare l') s b
  · exact hmax l' hl' hfl hsup
  · push Not at hfl
    exact not_superiorAPG_of_floor_apg hS hfl hsup

theorem justifiedAPG_of_floor_iff {l : C.Law} {t : ℝ} (h : JustifiedWithinG C cap {l | ∀ s b, t ≤ C.welfare l s b} l) :
    C.JustifiedAPG cap l ↔ ∀ l' ∈ C.feasible, (∀ s b, t ≤ C.apgProfile cap (C.welfare l') s b) →
      (∃ s b, C.welfare l' s b < t) → ¬ C.SuperiorAPG cap l' l := by
  obtain ⟨hf, hS, hmax⟩ := withinG_iff.1 h
  refine ⟨fun hj l' hl' _ _ => hj.2 l' hl', fun hc => ⟨hf, fun l' hl' hsup => ?_⟩⟩
  by_cases hfl : ∀ s b, t ≤ C.welfare l' s b
  · exact hmax l' hl' hfl hsup
  · push Not at hfl
    by_cases hav : ∀ s b, t ≤ C.apgProfile cap (C.welfare l') s b
    · exact hc l' hl' hav hfl hsup
    · push Not at hav
      exact not_superiorAPG_of_floor_apg (fun s b => AttainedFloor.apgProfile_ge hS s b) hav hsup

theorem justifiedAPG_of_floor_natureFree {l : C.Law} {t : ℝ} (hN : ∀ l' ∈ C.feasible, C.NatureFree cap l')
    (h : JustifiedWithinG C cap {l | ∀ s b, t ≤ C.welfare l s b} l) : C.JustifiedAPG cap l :=
  (justifiedAPG_of_floor_iff h).2 fun l' hl' hav ⟨s, b, hb⟩ => by
    have := hav s b
    rw [apgProfile_of_natureFree (hN l' hl')] at this
    exact absurd this (not_le.2 hb)

section Fails

open InfoGuarantee Worlds.Space4

theorem justified_of_floor_averaged_fails :
    JustifiedWithinG CD (fun _ => True) {l | ∀ s b, 1 ≤ CD.welfare l s b} false ∧
      ¬ CD.JustifiedAPG (fun _ => True) false ∧ CD.SuperiorAPG (fun _ => True) true false := by
  obtain ⟨hsup, hfl⟩ := witness_superior
  have hF : ∀ s b, 1 ≤ CD.welfare false s b := (floor_iff one_pos4 1 false).2 (by
    rintro ⟨i, k⟩ b
    fin_cases i <;> fin_cases b <;> norm_num [wD, r2])
  refine ⟨withinG_iff.2 ⟨Set.mem_univ _, hF, fun l' _ hl' hs => ?_⟩, fun hj => hj.2 true (Set.mem_univ _) hsup, hsup⟩
  cases l'
  · exact CoreOD.superiorP_irrefl _ hs
  · exact hfl 1 one_pos hl'

end Fails

section Env

open Environment World

variable {e0 t a c ρ : ℝ}

noncomputable def excess (C : Contract W) (l : C.Law) (t : ℝ) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t)

theorem sum_apg (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * C.apgProfile cap w s b = ∑ s ∈ C.states, C.prob s * w s b := by
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true, conductPart_eq]
    exact tower (fun x => w x b)
  · simp only [hb, ite_false]

theorem excess_nonneg {l : C.Law} (hfl : ∀ s b, t ≤ C.apgProfile cap (C.welfare l) s b) (b : W.Being) :
    0 ≤ excess C l t b := by
  unfold excess
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← sum_apg (cap := cap), ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun s _ => by nlinarith [hfl s b, C.prob_pos s]

theorem apg_eq_of_floor (hE : OneEarthGen C) (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (hfl : ∀ s b, t ≤ C.apgProfile cap (C.welfare l) s b) (s : C.State) (b : W.Being) :
    C.apgProfile cap (C.welfare l) s b = t := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  set μ := a * (ρ - 1) + c with hμd
  set A : ℕ → ℝ := fun n => ∑ s ∈ C.states, C.prob s * (C.env l s .earth n - e0) with hA
  have hov := excess_nonneg (C := C) hfl

  have hstep : ∀ n, ∑ b ∈ atGen W .earth n, C.chance b * excess C l t b ≤
      genWeight C n * (μ * A n + a * (A n - A (n + 1))) := by
    intro n
    have h1 : ∑ s ∈ C.states, C.prob s * ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
        ∑ s ∈ C.states, C.prob s * (genWeight C n * (μ * (C.env l s .earth n - e0) +
          a * ((C.env l s .earth n - e0) - (C.env l s .earth (n + 1) - e0)))) :=
      Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (step_bound_genM hE hM.tangents l s n) (C.prob_pos s).le
    have e1 : ∑ s ∈ C.states, C.prob s * ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) =
        ∑ b ∈ atGen W .earth n, C.chance b * excess C l t b := by
      unfold excess
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ s ∈ C.states, C.prob s * (genWeight C n * (μ * (C.env l s .earth n - e0) +
          a * ((C.env l s .earth n - e0) - (C.env l s .earth (n + 1) - e0)))) =
        genWeight C n * (μ * A n + a * (A n - A (n + 1))) := by
      simp only [hA, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rwa [e1, e2] at h1
  have hgen : ∀ n, 0 ≤ μ * A n + a * (A n - A (n + 1)) := fun n => by
    have h0 : 0 ≤ ∑ b ∈ atGen W .earth n, C.chance b * excess C l t b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (hov b)
    exact le_of_mul_le_mul_left (by simpa using h0.trans (hstep n)) (genWeight_pos hE n)
  have h0 : A 0 = 0 := by simp [hA, hpres]

  have hle : ∀ n, A n ≤ 0 := by
    intro n
    induction n with
    | zero => exact h0.le
    | succ n ih =>
      have := hgen n
      have h2 : a * A (n + 1) ≤ 0 := by nlinarith
      exact nonpos_of_mul_nonpos_right (by linarith) ha

  have hge : ∀ n, 0 ≤ A n := by
    intro n
    by_contra hlt
    push Not at hlt
    have claim : ∀ m : ℕ, a * A (n + m) ≤ a * A n + m * μ * A n := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hgen (n + m)
        have h2 : a * A (n + m) ≤ a * A n := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hμ.le]
        have h3 : A (n + m) ≤ A n := le_of_mul_le_mul_left h2 ha
        rw [show n + (m + 1) = n + m + 1 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h3 hμ.le]
    have hlow : ∀ m, -((∑ s ∈ C.states, C.prob s) * e0) ≤ A m := by
      intro m
      simp only [hA, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun s _ => by nlinarith [C.env_nonneg l s .earth m, C.prob_pos s]
    obtain ⟨m, hm⟩ := exists_nat_gt ((a * ((∑ s ∈ C.states, C.prob s) * e0) + a * A n) / (-(μ * A n)))
    have hneg : 0 < -(μ * A n) := by nlinarith
    rw [div_lt_iff₀ hneg] at hm
    have := claim m
    have := mul_le_mul_of_nonneg_left (hlow (n + m)) ha.le
    nlinarith
  have hzero : ∀ n, A n = 0 := fun n => le_antisymm (hle n) (hge n)

  have hb0 : excess C l t b = 0 := by
    have h1 := hstep (W.gen b)
    rw [hzero, hzero] at h1
    have h2 : C.chance b * excess C l t b ≤ ∑ b' ∈ atGen W .earth (W.gen b), C.chance b' * excess C l t b' :=
      Finset.single_le_sum (f := fun b' => C.chance b' * excess C l t b')
        (fun b' _ => mul_nonneg (C.chance_pos b').le (hov b')) ((mem_atGen_gen hE).2 rfl)
    have h3 : C.chance b * excess C l t b ≤ 0 := h2.trans (h1.trans (by simp))
    exact le_antisymm (nonpos_of_mul_nonpos_right h3 (C.chance_pos b)) (hov b)

  have h4 : ∑ s ∈ C.states, C.prob s * (C.apgProfile cap (C.welfare l) s b - t) = 0 := by
    rw [← hb0]
    unfold excess
    simp only [mul_sub, Finset.sum_sub_distrib, sum_apg]
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hfl s b))).1 h4 s (C.mem_states s)
  have := (mul_eq_zero.1 h5).resolve_left (C.prob_pos s).ne'
  linarith

theorem justifiedAPG_of_sustainable (hE : OneEarthGen C) (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hf : l ∈ C.feasible)
    (hfl : ∀ s b, t ≤ C.apgProfile cap (C.welfare l) s b) : C.JustifiedAPG cap l := by
  refine ⟨hf, fun l' _ hsup => ?_⟩
  by_cases hfl' : ∀ s b, t ≤ C.apgProfile cap (C.welfare l') s b
  · have e : C.apgProfile cap (C.welfare l') = C.apgProfile cap (C.welfare l) := by
      funext s b
      rw [apg_eq_of_floor hE hpres hM ha hfl', apg_eq_of_floor hE hpres hM ha hfl]
    unfold SuperiorAPG PrefersAPG valueAPG at hsup
    rw [e] at hsup
    obtain ⟨-, φ, -, h⟩ := hsup
    exact absurd h.exists.choose_spec (lt_irrefl _)
  · push Not at hfl'
    exact not_superiorAPG_of_floor_apg hfl hfl' hsup

theorem floor_rule_protects_genM_apg (hE : OneEarthGen C) (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : JustifiedWithinG C cap {l | ∀ s b, t ≤ C.welfare l s b} l) : C.JustifiedAPG cap l ∧ C.ProtectsEnv l :=
  ⟨justifiedAPG_of_sustainable hE hpres hM ha h.1 fun s b => AttainedFloor.apgProfile_ge h.2.1 s b,
    protectsEnv_of_floor_genM hE hpres hM ha h.2.1⟩

theorem floor_rule_protects_gen_apg (hE : OneEarthGen C) (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : JustifiedWithinG C cap {l | ∀ s b, t ≤ C.welfare l s b} l) : C.JustifiedAPG cap l ∧ C.ProtectsEnv l :=
  floor_rule_protects_genM_apg hE hpres hM.toGen ha h

theorem floor_rule_protects_apg (hE : OneEarth C) (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : JustifiedWithinG C cap {l | ∀ s b, t ≤ C.welfare l s b} l) : C.JustifiedAPG cap l ∧ C.ProtectsEnv l :=
  floor_rule_protects_genM_apg hE.toGen hpres hM.toGen ha h

end Env

section Bans

variable {lP lB : C.Law}

theorem withinG_pair {a b : C.Law} (ha : a ∈ C.feasible) (h : ¬ C.SuperiorAPG cap b a) :
    JustifiedWithinG C cap {a, b} a := by
  refine withinG_iff.2 ⟨ha, Set.mem_insert _ _, fun l' _ hl' hs => ?_⟩
  rcases hl' with rfl | rfl
  · exact CoreOD.superiorP_irrefl _ hs
  · exact h hs

theorem ban_never_beaten_apg {lo : ℝ}
    (hg : ∀ s b, C.apgProfile cap (C.welfare lB) s b < C.apgProfile cap (C.welfare lP) s b →
      lo ≤ C.apgProfile cap (C.welfare lB) s b)
    (hd : ∃ s b, C.apgProfile cap (C.welfare lP) s b < lo ∧
      C.apgProfile cap (C.welfare lP) s b < C.apgProfile cap (C.welfare lB) s b) :
    ¬ C.SuperiorAPG cap lP lB ∧ (lB ∈ C.feasible → JustifiedWithinG C cap {lB, lP} lB) := by
  have h : ¬ C.SuperiorAPG cap lP lB := by
    rintro ⟨hp, -⟩
    obtain ⟨s₀, b₀, h0, h1⟩ := hd
    have hev := General.eventually_valueP_lt (φ := fun x => min x lo) (w := C.apgProfile cap (C.welfare lP))
      (w' := C.apgProfile cap (C.welfare lB)) (fun s b => by
        rcases le_or_gt (C.apgProfile cap (C.welfare lP) s b) (C.apgProfile cap (C.welfare lB) s b) with hle | hgt
        · exact min_le_min_right lo hle
        · rw [min_eq_right (hg s b hgt)]
          exact min_le_right _ _) (s₀ := s₀) (b₀ := b₀) (by
        rw [min_eq_left h0.le]
        exact lt_min h1 h0)
    obtain ⟨T, h2, h3⟩ := (hev.and hp).exists
    exact absurd (h3 _ (chooser_min lo)) (not_le.2 h2)
  exact ⟨h, fun hF => withinG_pair hF h⟩

theorem prohibition_never_beaten_apg {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lB s b)
    (hdeep : ∃ s b, C.apgProfile cap (C.welfare lP) s b < t) :
    ¬ C.SuperiorAPG cap lP lB ∧ (lB ∈ C.feasible → JustifiedWithinG C cap {lB, lP} lB) := by
  have h : ¬ C.SuperiorAPG cap lP lB :=
    not_superiorAPG_of_floor_apg (fun s b => AttainedFloor.apgProfile_ge hfl s b) hdeep
  exact ⟨h, fun hF => withinG_pair hF h⟩

theorem apg_of_alike {w : C.State → W.Being → ℝ} {s : C.State} {b : W.Being}
    (h : cap b → ∀ s', C.conduct s' = C.conduct s → w s' b = w s b) : C.apgProfile cap w s b = w s b := by
  unfold apgProfile
  split_ifs with hb
  · rw [conductPart_eq, div_eq_iff (C.classWeight_pos s).ne']
    unfold classSum classWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' hs' => ?_
    have hc : C.conduct s' = C.conduct s := by
      simp only [conductClass, Finset.mem_filter] at hs'
      exact hs'.2
    show C.prob s' * w s' b = w s b * C.prob s'
    rw [h hb s' hc]; ring
  · rfl

theorem prohibition_never_beaten_of_alike {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lB s b) {s : C.State} {b : W.Being}
    (hdeep : C.welfare lP s b < t)
    (h : cap b → ∀ s', C.conduct s' = C.conduct s → C.welfare lP s' b = C.welfare lP s b) :
    ¬ C.SuperiorAPG cap lP lB ∧ (lB ∈ C.feasible → JustifiedWithinG C cap {lB, lP} lB) :=
  prohibition_never_beaten_apg hfl ⟨s, b, by rwa [apg_of_alike h]⟩

theorem deep_split_apg (hnet : ∀ᶠ T in atTop, 0 < netGain C lP lB T) :
    ¬ C.SuperiorAPG cap lB lP ∧ (lP ∈ C.feasible → JustifiedWithinG C cap {lB, lP} lP) ∧
      ∀ {lo : ℝ}, (∀ s b, C.apgProfile cap (C.welfare lB) s b < C.apgProfile cap (C.welfare lP) s b →
          lo ≤ C.apgProfile cap (C.welfare lB) s b) →
        (∃ s b, C.apgProfile cap (C.welfare lP) s b < lo ∧
          C.apgProfile cap (C.welfare lP) s b < C.apgProfile cap (C.welfare lB) s b) →
        ¬ C.SuperiorAPG cap lP lB ∧ (lB ∈ C.feasible → JustifiedWithinG C cap {lB, lP} lB) := by
  have h : ¬ C.SuperiorAPG cap lB lP := fun hs => by
    obtain ⟨T, h1, h2⟩ := (hs.1.and hnet).exists
    have h3 := h1 id chooser_id
    rw [valueAPG_id, valueAPG_id] at h3
    have e : netGain C lP lB T = C.value T id lP - C.value T id lB := by
      unfold netGain Contract.value
      simp only [id, mul_sub, Finset.sum_sub_distrib]
    linarith
  refine ⟨h, fun hF => ?_, fun hg hd => ban_never_beaten_apg hg hd⟩
  rw [Set.pair_comm]
  exact withinG_pair hF h

end Bans

section BansFail

open InfoGuarantee Worlds.Space4 RuleResidues

noncomputable def wB (l : Bool) (ω : Fin 2) (b : B4) : ℝ :=
  if b = 0 then (if l then (if ω = 0 then 10 else 0) else 3) else 5

theorem one_pos2 : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ => one_pos

noncomputable abbrev CB : Contract sw := natC (Fin 2) (fun _ => 1) one_pos2 Bool Set.univ wB

theorem deep_ban_averaged_fails :
    Banded CB true false 3 10 ∧ DeepestLoss CB true false 3 ∧ (∀ s b, 3 ≤ CB.welfare false s b) ∧
      ¬ CB.Superior true false ∧ CB.SuperiorAPG (fun _ => True) true false ∧
      ¬ JustifiedWithinG CB (fun _ => True) {false, true} false := by
  have hw : ∀ (l : Bool) (s : Fin 4 × Fin 2) (b : B4), CB.welfare l s b = wB l s.2 b := fun _ _ _ => rfl
  have hB : Banded CB true false 3 10 := by
    rintro ⟨i, k⟩ b
    rw [hw, hw]
    fin_cases k <;> fin_cases b <;> norm_num [wB]
  have hd : DeepestLoss CB true false 3 := ⟨(0, 1), 0, by rw [hw]; norm_num [wB], by rw [hw, hw]; norm_num [wB]⟩
  have hf : ∀ s b, 3 ≤ CB.welfare false s b := by
    rintro ⟨i, k⟩ b
    rw [hw]
    fin_cases b <;> norm_num [wB]
  have hs : CB.SuperiorAPG (fun _ => True) true false := by
    refine (superiorAPG_iff_sup2 one_pos2 (c := 5) (fun k ω => by simp [wB]) false true).2 ?_
    unfold dm vm mean
    simp only [wB, Fin.sum_univ_two]
    refine sup2_iff.2 ?_
    norm_num
  exact ⟨hB, hd, hf, (deep_ban_never_beaten hB hd).1, hs, fun h =>
    (withinG_iff.1 h).2.2 true (Set.mem_univ _) (by simp) hs⟩

end BansFail

theorem exists_justifiedAPG (cap : W.Being → Prop) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l, C.JustifiedAPG cap l := by
  obtain ⟨l₀, h₀⟩ := hne
  obtain ⟨m, hm, -, hmax⟩ := exists_maximal_above (fun l l' : C.Law => C.SuperiorAPG cap l l')
    (fun l h => CoreOD.superiorP_irrefl _ h) (fun _ _ _ h₁ h₂ => CoreOD.superiorP_trans h₁ h₂) hfin h₀
  exact ⟨m, hm, hmax⟩

theorem protection_justified_over_menu_apg (cap : W.Being → Prop) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ConstGaps.ProtectsEverywhere C unprot lift cost concern) :
    (∃ l, C.JustifiedAPG cap l ∧ ¬ unprot l) ∧ ∀ l, C.JustifiedAPG cap l → ¬ unprot l := by
  have hall : ∀ l, C.JustifiedAPG cap l → ¬ unprot l := fun l hl hu => by
    obtain ⟨hlift, hAW, hle, s, b, hb⟩ := h l hl.1 hu
    refine hl.2 _ hlift (ReadingsDerived.superiorAPG_of_paretoBetter cap ⟨fun s b => ?_, s, b, ?_⟩)
    · rw [hAW.welfare_eq]; linarith [hle s b]
    · rw [hAW.welfare_eq]; linarith
  obtain ⟨l, hl⟩ := exists_justifiedAPG cap hfin hne
  exact ⟨⟨l, hl, hall l hl⟩, hall⟩

theorem veil_escapes_sen_apg (C : Contract W) (cap : W.Being → Prop) :
    (∀ l, ¬ C.SuperiorAPG cap l l) ∧
      (∀ l₁ l₂ l₃ : C.Law, C.SuperiorAPG cap l₁ l₂ → C.SuperiorAPG cap l₂ l₃ → C.SuperiorAPG cap l₁ l₃) ∧
      (∀ l l' : C.Law, C.ParetoBetter l l' → C.SuperiorAPG cap l l') ∧
      (C.feasible.Finite → C.feasible.Nonempty → ∃ l, C.JustifiedAPG cap l) :=
  ⟨fun _ h => CoreOD.superiorP_irrefl _ h, fun _ _ _ h₁ h₂ => CoreOD.superiorP_trans h₁ h₂,
    fun _ _ h => ReadingsDerived.superiorAPG_of_paretoBetter cap h, exists_justifiedAPG cap⟩

section Models

open APGRows

theorem justifiedAPG_iff_of_sure (hs : ∀ (l : C.Law) b s s', C.welfare l s b = C.welfare l s' b) (l : C.Law) :
    C.JustifiedAPG cap l ↔ C.Justified l :=
  justifiedAPG_iff_justifiedF.trans
    (justifiedG_iff_of_co cap Iff.rfl (co_of_sure fun b _ => hs l b) fun l' _ => co_of_sure fun b _ => hs l' b)

namespace IP

open Lex.IP Lex.IP.Models ThreeActorsII.IP

theorem sure {Θ : Type} {F : Set (Θ × Box)} {cr : B4} {ret : Θ → ℝ} {cost : ℝ} {fr : Θ → B4 → Prop}
    {hh : ∀ b, world.actor b → 2 * Contract.pBad (polC Θ F cr ret cost fr) b =
      ∑ s ∈ (polC Θ F cr ret cost fr).states, (polC Θ F cr ret cost fr).prob s}
    {p₀ : world.Being} {hp : world.kind p₀ = .human} {s₀ : (polC Θ F cr ret cost fr).State}
    (l : (ThreeActorsII.g3 (polC Θ F cr ret cost fr) hh p₀ hp s₀).Law) (b s s') :
    (ThreeActorsII.g3 (polC Θ F cr ret cost fr) hh p₀ hp s₀).welfare l s b =
      (ThreeActorsII.g3 (polC Θ F cr ret cost fr) hh p₀ hp s₀).welfare l s' b := by
  rcases b with b | n
  · rfl
  · rfl

theorem m1_G3_apg (cap : (ThreeActorsII.ext world).Being → Prop) : BadMinority C1G ∧
    C1G.JustifiedAPG cap (eqL hg1 (1 / 2)) ∧ (∀ l : C1G.Law, C1G.JustifiedAPG cap l → l.1 = 1 / 2) ∧
    ¬ C1G.JustifiedAPG cap (ipL hg1 0) ∧ ¬ C1G.JustifiedAPG cap (ipL hg1 1) := by
  simpa only [justifiedAPG_iff_of_sure sure] using m1_G3

theorem m2_G3_apg (cap : (ThreeActorsII.ext world).Being → Prop) : BadMinority C2G ∧
    C2G.JustifiedAPG cap (eqL hg3 (1 / 4)) ∧ ∀ l : C2G.Law, C2G.JustifiedAPG cap l → l.1 = 1 / 4 := by
  simpa only [justifiedAPG_iff_of_sure sure] using m2_G3

theorem m3_G3_apg (cap : (ThreeActorsII.ext world).Being → Prop) {wh wa : Work} (hh : Small wh) (ha : Small wa)
    (uh : wh.UniqueOpt) (ua : wa.UniqueOpt) : BadMinority (C3G wh wa) ∧
    (C3G wh wa).JustifiedAPG cap (eqL (g4_bounded hh ha) fun i => (wk2 wh wa i).least) ∧
    ∀ l : (C3G wh wa).Law, (C3G wh wa).JustifiedAPG cap l → l.1 0 = wh.least ∧ l.1 1 = wa.least := by
  simpa only [justifiedAPG_iff_of_sure sure] using m3_G3 hh ha uh ua

theorem m4_G3_apg (cap : (ThreeActorsII.ext world).Being → Prop) : BadMinority (C4G wNeed 1) ∧
    (∀ l : (C4G wNeed (1 / 4)).Law, (C4G wNeed (1 / 4)).JustifiedAPG cap l → l.1 = false) ∧
    ∀ l : (C4G wNeed 1).Law, (C4G wNeed 1).JustifiedAPG cap l → l.1 = true := by
  simpa only [justifiedAPG_iff_of_sure sure] using m4_G3

end IP

def FreestJustifiedAPG (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  C.JustifiedAPG cap l ∧
    ∀ l', C.JustifiedAPG cap l' → (∀ c y, C.free l c y → C.free l' c y) → ∀ c y, C.free l' c y → C.free l c y

theorem freestAPG_of_free {l : C.Law} (h : C.JustifiedAPG cap l) (hall : ∀ b w, C.free l b w) :
    FreestJustifiedAPG C cap l :=
  ⟨h, fun _ _ _ b w _ => hall b w⟩

theorem withinG_of_apg {S : Set C.Law} {l : C.Law} (h : C.JustifiedAPG cap l) (hS : l ∈ S) :
    JustifiedWithinG C cap S l :=
  withinG_iff.2 ⟨h.1, hS, fun l' hl' _ => h.2 l' hl'⟩

namespace Contracts

open Lex.Contracts Lex.Contracts.Small ThreeActorsII.Contracts ThreeActorsII Lex.Freedom.Small

variable {F : Set SLaw}

theorem sur_low (cap : (ext world3).Being → Prop) (l : SLaw) (hl : l ≠ .void) :
    ∃ s b, (surG F).apgProfile cap ((surG F).welfare l) s b < 0 := by
  refine ⟨((1, 0), 0), Sum.inl 0, ?_⟩
  rw [apg_of_alike (C := surG F) (fun _ s' hs' => ?_)]
  · show sW l (1, 0) 0 < 0
    cases l
    · norm_num [sW, sCost]
    · norm_num [sW, sCost, sellerWelfare]
    · exact absurd rfl hl
  · have h1 := congrFun hs' (Sum.inl 1)
    have h2 : (surG F).bad s' (Sum.inl 1) ↔ (surG F).bad ((1, 0), 0) (Sum.inl 1) :=
      decide_eq_decide.1 h1
    have h3 : (surG F).bad ((1, 0), 0) (Sum.inl 1) := ⟨(by decide : (0 : Fin 3) ≠ 2), Or.inr ⟨rfl, rfl⟩⟩
    have h4 : bad3 s'.1 1 := (h2.2 h3).2
    have h5 : s'.1.1 = 1 := by
      rcases h4 with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact h
    show sW l s'.1 0 = sW l (1, 0) 0
    cases l <;> simp [sW, sCost, h5]

theorem sur_void (cap : (ext world3).Being → Prop) (s b) : 0 ≤ (surG F).apgProfile cap ((surG F).welfare .void) s b :=
  AttainedFloor.apgProfile_ge (C := surG F) (l := SLaw.void) (t := 0) (by
    rintro s (b | n)
    · exact le_rfl
    · exact le_rfl) s b

theorem sur_not_void (cap : (ext world3).Being → Prop) (l : SLaw) : ¬ (surG F).SuperiorAPG cap l .void := by
  by_cases hl : l = .void
  · subst hl; exact fun h => CoreOD.superiorP_irrefl _ h
  · exact not_superiorAPG_of_floor_apg (sur_void cap) (sur_low cap l hl)

theorem surrender_world_G3_apg (cap : (ext world3).Being → Prop) : BadMinority (surG Set.univ) ∧
    ¬ (surG Set.univ).JustifiedAPG cap .compel ∧ FreestJustifiedAPG (surG Set.univ) cap .exit ∧
    FreestJustifiedAPG (surG Set.univ) cap .void ∧
    JustifiedWithinG (surG Set.univ) cap
      {l | Contract.NoSurrenderEnforced (surG Set.univ) (liftRel sBy) (liftRel sIrr) l} .exit ∧
    JustifiedWithinG (surG Set.univ) cap
      {l | Contract.NoSurrenderEnforced (surG Set.univ) (liftRel sBy) (liftRel sIrr) l} .void ∧
    ¬ Contract.NoSurrenderEnforced (surG Set.univ) (liftRel sBy) (liftRel sIrr) .compel := by
  obtain ⟨h0, -, h2, h3, h4, h5, h6⟩ := surrender_world_G3
  have hP := sur_premise Set.univ
  have hbad : ∀ s, (surM Set.univ).bad s 1 → 4 < sCost s := fun s hs => by
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · simp [sCost, h]; norm_num
  have hPar : (surG Set.univ).ParetoBetter .exit .compel := (g3_paretoBetter_iff _ _ _ _ _ _ _).2
    (hP.paretoBetter (by decide) ⟨((1 : Fin 2), (0 : Fin 2)), hbad _ (Or.inr ⟨rfl, rfl⟩)⟩)
  have hEC := ReadingsDerived.superiorAPG_of_paretoBetter cap hPar
  have hV : (surG Set.univ).JustifiedAPG cap .void := ⟨Set.mem_univ _, fun l' _ => sur_not_void cap l'⟩
  have hE : (surG Set.univ).JustifiedAPG cap .exit := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact fun h => CoreOD.superiorP_irrefl _ (CoreOD.superiorP_trans h hEC)
    · exact fun h => CoreOD.superiorP_irrefl _ h
    · rintro ⟨hp, -⟩
      obtain ⟨T, hT⟩ := hp.exists
      have h := hT id chooser_id
      rw [valueAPG_id, valueAPG_id, g3_value, g3_value] at h
      have hlt : (surM Set.univ).value T id .void < (surM Set.univ).value T id .exit := by
        rw [value_mk, value_mk]
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost, buyerPay, sellerWelfare]
      linarith
  exact ⟨h0, fun h => h.2 .exit (Set.mem_univ _) hEC,
    freestAPG_of_free hE (by rintro (b | n) w <;> trivial), freestAPG_of_free hV (by rintro (b | n) w <;> trivial),
    withinG_of_apg hE h4.2.1, withinG_of_apg hV h5.2.1, h6⟩

theorem irreversible_world_G3_apg (cap : (ext world3).Being → Prop) : BadMinority (surG {.compel, .void}) ∧
    (surG {.compel, .void}).JustifiedAPG cap .compel ∧ (surG {.compel, .void}).JustifiedAPG cap .void ∧
    FreestJustifiedAPG (surG {.compel, .void}) cap .void ∧ ¬ FreestJustifiedAPG (surG {.compel, .void}) cap .compel ∧
    JustifiedWithinG (surG {.compel, .void}) cap
      {l | Contract.NoSurrenderEnforced (surG {.compel, .void}) (liftRel sBy) (liftRel sIrr) l} .void ∧
    ¬ Contract.NoSurrenderEnforced (surG {.compel, .void}) (liftRel sBy) (liftRel sIrr) .compel := by
  obtain ⟨h0, -, -, -, -, h5, h6⟩ := irreversible_world_G3
  have hV : (surG {.compel, .void}).JustifiedAPG cap .void :=
    ⟨show SLaw.void ∈ ({.compel, .void} : Set SLaw) by simp, fun l' _ => sur_not_void cap l'⟩
  have hC : (surG {.compel, .void}).JustifiedAPG cap .compel := by
    refine ⟨show SLaw.compel ∈ ({.compel, .void} : Set SLaw) by simp, fun l' hl' => ?_⟩
    rcases (show l' ∈ ({.compel, .void} : Set SLaw) from hl') with rfl | rfl
    · exact fun h => CoreOD.superiorP_irrefl _ h
    · rintro ⟨hp, -⟩
      obtain ⟨T, hT⟩ := hp.exists
      have h := hT id chooser_id
      rw [valueAPG_id, valueAPG_id, g3_value, g3_value] at h
      have hlt : (surM {.compel, .void}).value T id .void < (surM {.compel, .void}).value T id .compel := by
        rw [value_mk, value_mk]
        norm_num [V3, Fintype.sum_prod_type, Fin.sum_univ_two, sW, sCost]
      linarith
  refine ⟨h0, hC, hV, freestAPG_of_free hV (by rintro (b | n) w <;> trivial), fun h => ?_,
    withinG_of_apg hV h5.2.1, h6⟩
  have := h.2 .void hV (by rintro (b | n) w _ <;> trivial) (Sum.inl 0) () trivial
  exact this rfl

end Contracts

namespace Employment

open Lex.Employment Lex.Employment.Models

theorem cS_results_apg (cap : Worlds.Kinds.worldK.Being → Prop) : ¬ cS.JustifiedAPG cap .compel ∧ cS.JustifiedAPG cap .buyout ∧
    JustifiedWithinG cS cap {l | Contract.NoSurrenderEnforced cS byS byS l} .buyout ∧
    ¬ Contract.NoSurrenderEnforced cS byS byS .compel ∧ BadMinority cS := by
  have hs : Sep cS := fun s s' h => ((h s).1 rfl : s' = s).symm
  have key : ∀ l, cS.JustifiedAPG cap l ↔ cS.Justified l := fun l =>
    justifiedAPG_iff_justifiedF.trans (justifiedG_iff_of_sep cap hs Iff.rfl)
  obtain ⟨h1, h2, h3, h4, h5⟩ := cS_results
  exact ⟨fun h => h1 ((key _).1 h), (key _).2 h2, (justifiedWithinG_iff_of_sep hs).2 h3, h4, h5⟩

end Employment

end Models

end Lex.WithinAveraged
