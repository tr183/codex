import Lex.Lineages
import Lex.Torts
import Lex.Suffering
import Lex.Freedom
import Lex.MarketFailures
import Lex.Environment
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Animals

open Contract (Relieves reweigh protectsExAnte_reweigh relieves_reweigh mass_pos floor_habitat floor_habitat_level
  Dependent floor_protects_habitat HarmInBadHands)

section StepZero

variable {W : World} {C : Contract W}

theorem Relieves.of_spare {l l' : C.Law} {a : W.Being} (hf : l' ∈ C.feasible)
    (hgoods : ∀ s, Suffering.goods C l' s a = Suffering.goods C l s a)
    (hle : ∀ s, C.suffering l' s a ≤ C.suffering l s a) (hlt : ∃ s, C.suffering l' s a < C.suffering l s a)
    (hothers : ∀ s b, b ≠ a → C.suffering l' s b = 0) : Relieves C l' l a := by
  obtain ⟨s₀, hs₀⟩ := hlt
  have hexp : Contract.expSuffering C l' a < Contract.expSuffering C l a :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩
  refine ⟨hf, ⟨s₀, hs₀⟩, ?_, fun b => ?_⟩
  · unfold Contract.expWelfare
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · rw [Suffering.welfare_eq_goods, Suffering.welfare_eq_goods, hgoods s]
      linarith [hle s]
    · rw [Suffering.welfare_eq_goods, Suffering.welfare_eq_goods, hgoods s₀]
      linarith
  · by_cases hb : b = a
    · rw [hb]; exact hexp
    · have h0 : Contract.expSuffering C l' b = 0 := by
        unfold Contract.expSuffering
        exact Finset.sum_eq_zero fun s _ => by rw [hothers s b hb, mul_zero]
      rw [h0]
      exact lt_of_le_of_lt (Finset.sum_nonneg fun s _ =>
        mul_nonneg (C.prob_pos s).le (C.suffering_nonneg l' s a)) hexp

end StepZero

section Life

variable {W : World} {C : Contract W}

theorem harm_without_gain_rejected {l l' : C.Law} {a : W.Being} (hl' : l' ∈ C.feasible)
    (hothers : ∀ s b, b ≠ a → C.welfare l s b ≤ C.welfare l' s b)
    (ha : ∀ s, C.welfare l s a ≤ C.welfare l' s a) (hlt : ∃ s, C.welfare l s a < C.welfare l' s a) :
    ¬ C.Justified l :=
  Contract.not_justified_of_unharmed hl' hothers ha hlt

theorem killing_for_malice_rejected {lK lS : C.Law} {k a : W.Being} (h : HarmInBadHands C lK lS k a)
    (hS : lS ∈ C.feasible) : ¬ C.Justified lK :=
  h.not_justified hS

theorem killing_net {lK lS : C.Law} {a : W.Being} {G : Finset W.Being} (haG : a ∉ G) {g D : ℝ}
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b) :
    ∀ᶠ T in atTop, Contract.netGain C lK lS T =
      Contract.mass C * (g * ∑ b ∈ G, C.chance b - D * C.chance a) := by
  classical
  refine (Contract.eventually_value_sub (C := C) (l := lK) (l' := lS) (insert a G)
    (fun s b hb => ?_) id).mono fun T hT => ?_
  · rw [Finset.mem_insert, not_or] at hb
    exact hrest s b hb.2 hb.1
  · rw [← Contract.value_id_sub, hT, Contract.delta]
    unfold Contract.mass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_insert haG, hloss s]
    have e : ∀ b ∈ G, C.prob s * C.chance b * (id (C.welfare lK s b) - id (C.welfare lS s b)) =
        C.prob s * g * C.chance b := by
      intro b hb
      rw [hgain s b hb]
      simp only [id]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    simp only [id]
    ring

theorem killing_weighed_at_standing [Nonempty C.State] {lK lS : C.Law} {a : W.Being} {G : Finset W.Being}
    (haG : a ∉ G) {g D m : ℝ} (hg : 0 ≤ g) (hD : 0 < D)
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b)
    (hmg : ∀ s b, b ∈ G → m ≤ C.welfare lS s b) (hma : ∀ s, C.welfare lS s a ≤ m) :
    C.Superior lS lK ↔ g * ∑ b ∈ G, C.chance b ≤ D * C.chance a :=
  General.group_one_superior_iff_of_levels haG hg hD hgain hloss hrest hmg hma

end Life

section Habitat

variable {W : World} {C : Contract W}

theorem cascade_protects_habitat {I : Institutions C} {t e₀ : ℝ}
    (hfl : ∃ l ∈ Contract.cascadeRights C I, Contract.Floor C t l) {l : C.Law} (hl : l ∈ Contract.Cascade C I t)
    {p : Place} {h : ℝ → ℝ} {P : W.Being → Prop} (hD : Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t)
    (s : C.State) (n : ℕ) : e₀ ≤ C.env l s p n :=
  floor_protects_habitat (Contract.cascade_floor hfl hl) hD hlow s n

open Environment in

theorem habitat_consistent :
    Dependent animalC true .earth id (fun b => animalWorld.kind b = .animal) ∧
      Contract.Floor animalC 2 true ∧ ∀ s n, (2 : ℝ) ≤ animalC.env true s .earth n := by
  have hD : Dependent animalC true .earth id (fun b => animalWorld.kind b = .animal) := by
    intro n
    refine ⟨(n, true), rfl, rfl, rfl, fun s => ?_⟩
    show shareA true (n, true) + animalC.env true s .earth n ≤ animalC.env true s .earth n
    simp [shareA]
  exact ⟨hD, animal_floor, fun s n => floor_protects_habitat animal_floor hD (fun e he => he) s n⟩

end Habitat

section Damages

variable {W : World} {C : Contract W}

theorem damages_to_keeper_fail_step0 {lK lC : C.Law} {a : W.Being} (ha : W.kind a = .animal)
    (hf : lC ∈ C.feasible) (hgoods : ∀ s, Suffering.goods C lC s a = Suffering.goods C lK s a)
    (hle : ∀ s, C.suffering lC s a ≤ C.suffering lK s a) (hlt : ∃ s, C.suffering lC s a < C.suffering lK s a)
    (hothers : ∀ s b, b ≠ a → C.suffering lC s b = 0) : ¬ Contract.ProtectsExAnte C lK :=
  (Relieves.of_spare hf hgoods hle hlt hothers).not_protectsExAnte ha

theorem care_mono_damages {X : Type*} {c π : X → ℝ} {D D' : ℝ} {x x' : X} (hDD : D < D')
    (hx : ∀ y, c x + π x * D ≤ c y + π y * D) (hx' : ∀ y, c x' + π x' * D' ≤ c y + π y * D') :
    π x' ≤ π x := by
  have h1 := hx x'
  have h2 := hx' x
  by_contra hc
  push Not at hc
  nlinarith

end Damages

section Keepers

variable {W : World} {C : Contract W}

theorem keeper_negligence_excess {u : ℝ → ℝ} {S : Set ℝ} {a b sN sE : ℝ} (hab : a < b) (hsN : sN ∈ S)
    (hsE : sE ∈ S) (hN : ∀ s ∈ S, u s - s * a ≤ u sN - sN * a) (hE : ∀ s ∈ S, u s - s * b ≤ u sE - sE * b) :
    sE ≤ sN :=
  Torts.activity_excess hab hsN hsE hN hE

theorem keeper_negligence_strict {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE) (hsN : 0 ≤ sN)
    (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b) :
    sE < sN ∧ u sN - sN * b < u sE - sE * b :=
  Torts.activity_strict hab hsE hsN huE huN hN hE

theorem keeper_strict_efficient {X : Type*} {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {S : Set ℝ} {s : ℝ} {x : X} :
    (∀ s' ∈ S, ∀ x', u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h)) ↔
      ∀ s' ∈ S, ∀ x', u s' - s' * Torts.socialCost c π h x' ≤ u s - s * Torts.socialCost c π h x :=
  Torts.strict_activity_iff

theorem animal_sanction_rejected {lS l : C.Law} {a : W.Being} (hl : l ∈ C.feasible)
    (hothers : ∀ s b, b ≠ a → C.welfare lS s b = C.welfare l s b)
    (hle : ∀ s, C.welfare lS s a ≤ C.welfare l s a) (hlt : ∃ s, C.welfare lS s a < C.welfare l s a) :
    ¬ C.Justified lS :=
  harm_without_gain_rejected hl (fun s b hb => (hothers s b hb).le) hle hlt

theorem keeper_guardian (I : Institutions C) {l : C.Law} (h : C.Justified l) {a : W.Being} {x : W.Liberty}
    (ha : ∀ s, ¬ I.competent s a) (hf : I.lift l a x ∈ C.feasible) :
    ¬ Contract.SuperiorP C (Contract.judged C I.competent l (I.lift l a x) a) (C.welfare l) :=
  Freedom.guardianship h ha hf

end Keepers

section Cruelty

variable {W : World} {C : Contract W}

theorem cruelty_permit_rejected {lP lB : C.Law} {k a : W.Being} (h : HarmInBadHands C lP lB k a)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  h.not_justified hB

theorem cruelty_fails_step0 {lP lB : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C lB lP a) :
    ¬ Contract.ProtectsExAnte C lP :=
  h.not_protectsExAnte ha

theorem cruelty_fails_veiled {lP lB : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C lB lP a)
    (hdom : ∀ s b, C.suffering lB s b ≤ C.suffering lP s b) : ¬ Contract.VeiledProtects C lP :=
  h.not_veiledProtects ha hdom

theorem damages_to_keeper_fails_veiled {lK lC : C.Law} {a : W.Being} (ha : W.kind a = .animal) (hf : lC ∈ C.feasible)
    (hle : ∀ s, C.suffering lC s a ≤ C.suffering lK s a) (hlt : ∃ s, C.suffering lC s a < C.suffering lK s a)
    (hothers : ∀ s b, b ≠ a → C.suffering lC s b = 0) : ¬ Contract.VeiledProtects C lK := by
  obtain ⟨s₀, hs₀⟩ := hlt
  refine Contract.not_veiledProtects_of_lt hf (fun s b => ?_) hs₀
    fun hc => W.animal_not_party a ha (C.consents_party lK s₀ a hc)
  by_cases hb : b = a
  · rw [hb]; exact hle s
  · rw [hothers s b hb]; exact C.suffering_nonneg lK s b

theorem cruelty_sanction {m p D h : ℝ} (hm : 0 < m) :
    (0 ≤ p * D - m ↔ m ≤ p * D) ∧ (p = 0 → p * D - m < 0) ∧
      (0 < p → ∀ S, (m ≤ p * S ↔ m / p ≤ S)) ∧ (0 < p → p * h < m → h < m / p) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun hp => by rw [hp]; linarith, fun hp S => ?_,
    fun hp hph => ?_⟩
  · rw [div_le_iff₀ hp]; constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hp]; linarith

theorem ban_not_superior_of_disapproval (D : Disapproval C) {lB lP : C.Law} {k : W.Being}
    (hOnly : D.Only lB lP k) (hk : ∀ s, C.welfare lB s k ≤ C.welfare lP s k) : ¬ C.Superior lB lP := by
  refine Contract.not_superior_of_le fun s b => ?_
  by_cases hb : b = k
  · rw [hb]; exact hk s
  · exact D.welfare_le_of_only hOnly s b hb

end Cruelty

section Option

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

theorem option_ge (hπ : ∀ s ∈ S, 0 ≤ π s) (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d : ℝ) :
    max (∑ s ∈ S, π s * X s) d ≤ ∑ s ∈ S, π s * max (X s) d := by
  have h := Lex.qov_nonneg hπ hm d X
  rw [max_comm] at h
  calc max (∑ s ∈ S, π s * X s) d ≤ ∑ s ∈ S, π s * max d (X s) := h
    _ = ∑ s ∈ S, π s * max (X s) d := by simp_rw [max_comm d]

theorem option_reverses_naive :
    (∑ s : Bool, (1 / 2 : ℝ) * (if s then 3 else 0)) < 2 ∧
      (2 : ℝ) < ∑ s : Bool, (1 / 2 : ℝ) * max (if s then 3 else 0) 2 ∧
      ∑ s : Bool, (1 / 2 : ℝ) * max ((if s then (3 : ℝ) else 0) - 2) 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

end Option

section Ark

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def arkValue (V x : ι → ℝ) : ℝ := ∑ i, V i * x i

def arkCost (K x : ι → ℝ) : ℝ := ∑ i, K i * x i

def ArkFeasible (K : ι → ℝ) (B : ℝ) (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ arkCost K x ≤ B

theorem weitzman_exchange {V K : ι → ℝ} {B : ℝ} (hK : ∀ i, 0 < K i) {x : ι → ℝ} (hx : ArkFeasible K B x)
    {i j : ι} (hr : V j / K j < V i / K i) (hi : x i < 1) (hj : 0 < x j) :
    ∃ x', ArkFeasible K B x' ∧ arkValue V x < arkValue V x' := by
  have hij : i ≠ j := fun h => by rw [h] at hr; exact lt_irrefl _ hr
  set ε := min ((1 - x i) * K i) (x j * K j) with hε
  have hε0 : 0 < ε := lt_min (mul_pos (by linarith) (hK i)) (mul_pos hj (hK j))
  have hεi : ε / K i ≤ 1 - x i := by
    rw [div_le_iff₀ (hK i)]; exact min_le_left _ _
  have hεj : ε / K j ≤ x j := by
    rw [div_le_iff₀ (hK j)]; exact min_le_right _ _
  have hai : 0 ≤ ε / K i := (div_pos hε0 (hK i)).le
  have haj : 0 ≤ ε / K j := (div_pos hε0 (hK j)).le
  let x' : ι → ℝ := fun k => x k + (if k = i then ε / K i else 0) - (if k = j then ε / K j else 0)
  have hsum : ∀ F : ι → ℝ, ∑ k, F k * x' k = ∑ k, F k * x k + F i * (ε / K i) - F j * (ε / K j) := by
    intro F
    simp only [x', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨x', ⟨fun k => ?_, ?_⟩, ?_⟩
  · have hb := hx.1 k
    by_cases hki : k = i
    · rw [hki]
      have e : x' i = x i + ε / K i := by simp [x', hij]
      have hb' := hx.1 i
      rw [e]
      constructor <;> linarith
    · by_cases hkj : k = j
      · rw [hkj]
        have e : x' j = x j - ε / K j := by simp [x', Ne.symm hij]
        have hb' := hx.1 j
        rw [e]
        constructor <;> linarith
      · have e : x' k = x k := by simp [x', hki, hkj]
        rw [e]
        exact hb
  · unfold arkCost
    rw [hsum K]
    have e1 : K i * (ε / K i) = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε (hK i).ne'
    have e2 : K j * (ε / K j) = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε (hK j).ne'
    rw [e1, e2]
    linarith [hx.2, show arkCost K x = ∑ k, K k * x k from rfl]
  · unfold arkValue
    rw [hsum V]
    have e : V i * (ε / K i) - V j * (ε / K j) = ε * (V i / K i - V j / K j) := by ring
    have : 0 < ε * (V i / K i - V j / K j) := mul_pos hε0 (by linarith)
    linarith

theorem weitzman_ranking {V K : ι → ℝ} {B : ℝ} (hK : ∀ i, 0 < K i) {x : ι → ℝ} (hx : ArkFeasible K B x)
    (hopt : ∀ x', ArkFeasible K B x' → arkValue V x' ≤ arkValue V x) {i j : ι} (hr : V j / K j < V i / K i) :
    x i = 1 ∨ x j = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x', hx', hlt⟩ := weitzman_exchange hK hx hr (lt_of_le_of_ne (hx.1 i).2 hc.1)
    (lt_of_le_of_ne (hx.1 j).1 (Ne.symm hc.2))
  exact absurd (hopt x' hx') (not_le.2 hlt)

end Ark

section Charge

theorem standing_charge {π : ℝ → ℝ} {qs cP cA L : ℝ} (hcP : 0 < cP) (hc : ConcaveOn ℝ Set.univ π)
    (hπ : DifferentiableAt ℝ π qs) (hs : ∀ q, cP * π q - cA * L * q ≤ cP * π qs - cA * L * qs) :
    ∀ q, π q - cA / cP * L * q ≤ π qs - cA / cP * L * qs := by
  have hH : DifferentiableAt ℝ (fun q : ℝ => cA / cP * L * q) qs :=
    (differentiableAt_id).const_mul _
  have hs' : ∀ q, π q - (fun q : ℝ => cA / cP * L * q) q ≤ π qs - (fun q : ℝ => cA / cP * L * q) qs := by
    intro q
    have h1 := hs q
    have e1 : cP * π q - cA * L * q = cP * (π q - cA / cP * L * q) := by field_simp
    have e2 : cP * π qs - cA * L * qs = cP * (π qs - cA / cP * L * qs) := by field_simp
    rw [e1, e2] at h1
    exact le_of_mul_le_mul_left h1 hcP
  have key := MarketFailures.pigou_charge hc hπ hH hs'
  have hd : deriv (fun q : ℝ => cA / cP * L * q) qs = cA / cP * L := by
    rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  intro q
  have := key q
  rw [hd] at this
  exact this

end Charge

section Migratory

variable {W : World} {C : Contract W}

theorem not_able_of_unreached {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t)
    (hj : b ∉ C.scope j) : ¬ C.able j t :=
  fun h => hj (C.able_scope j t h hb)

theorem migratory_neither {j₁ j₂ : C.Level} {t : C.Task} {b₁ b₂ : W.Being} (h1 : b₁ ∈ C.affected t)
    (h2 : b₂ ∈ C.affected t) (h1' : b₁ ∉ C.scope j₂) (h2' : b₂ ∉ C.scope j₁) : ¬ C.able j₁ t ∧ ¬ C.able j₂ t :=
  ⟨not_able_of_unreached h2 h2', not_able_of_unreached h1 h1'⟩

theorem subsidiary_reaches_range {l : C.Law} (hS : C.Subsidiary l) (t : C.Task) :
    C.affected t ⊆ C.scope (C.assigned l t) :=
  C.able_scope _ _ (hS t).1

theorem subsidiaryCapable_reaches_range {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    {l : C.Law} (hS : Contract.SubsidiaryCapable C move can l) (t : C.Task) :
    C.affected t ⊆ C.scope (C.assigned l t) :=
  (hS t).1.1

theorem range_state_underprotects {ω B c : ℝ} (hlow : ω * B < c) (hhigh : c ≤ B) :
    ω * B - c < 0 ∧ 0 ≤ B - c :=
  ⟨by linarith, by linarith⟩

end Migratory

namespace M

open Worlds.Animal3

def g1 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 0 then 1 else 0

def sf1 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 else 0

theorem g1_nonneg (l : Bool) (b : B) : 0 ≤ g1 l b := by unfold g1; split_ifs <;> norm_num

theorem g1_le (l : Bool) (b : B) : g1 l b ≤ 1 := by unfold g1; split_ifs <;> norm_num

theorem sf1_nonneg (l : Bool) (b : B) : 0 ≤ sf1 l b := by unfold sf1; split_ifs <;> norm_num

noncomputable abbrev m1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g1 g1_nonneg g1_le sf1 sf1_nonneg

theorem thing_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (m1 α hα0 hα1).Justified false ∧ (m1 α hα0 hα1).Justified true ∧
      (∀ T, (m1 α hα0 hα1).value T id true < (m1 α hα0 hα1).value T id false) ∧
      Relieves (m1 α hα0 hα1) true false 3 ∧
      ¬ Contract.VeiledProtects (m1 α hα0 hα1) false ∧ Contract.VeiledProtects (m1 α hα0 hα1) true ∧
      ∀ (I : Institutions (m1 α hα0 hα1)) t, Contract.Cascade (m1 α hα0 hα1) I t = {true} := by
  have hjF : (m1 α hα0 hα1).Justified false := sl_justified fun l' hl' => by
    have : l' = true := by cases l' <;> simp_all
    subst this
    exact ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, g1, sf1]; linarith⟩
  have hjT : (m1 α hα0 hα1).Justified true := sl_justified fun l' hl' => by
    have : l' = false := by cases l' <;> simp_all
    subst this
    exact ⟨fun x => min x 0, chooser_min 0, by norm_num [Worlds.Animal3.val, g1, sf1, min_def]; linarith⟩
  have hR : Relieves (m1 α hα0 hα1) true false 3 := by
    refine ⟨Set.mem_univ _, ⟨0, by show sf1 true 3 < sf1 false 3; norm_num [sf1]⟩, ?_, fun b => ?_⟩
    · rw [sl_expWelfare, sl_expWelfare]; norm_num [g1, sf1]
    · rw [sl_expSuffering, sl_expSuffering]; norm_num [sf1]
  have hpT : Contract.VeiledProtects (m1 α hα0 hα1) true :=
    Contract.veiledProtects_of_zero fun s b => by show sf1 true b = 0; simp [sf1]
  have hnF : ¬ Contract.VeiledProtects (m1 α hα0 hα1) false :=
    fun h => by
      obtain ⟨s, hs⟩ := hR.spares
      exact Contract.not_veiledProtects_of_lt hR.feasible
        (fun s b => by show sf1 true b ≤ sf1 false b; fin_cases b <;> norm_num [sf1]) hs (fun h => h) h
  refine ⟨hjF, hjT, fun T => ?_, hR, hnF, hpT, fun I t => sl_cascade_eq hjT hpT (fun l hl => ?_) I t⟩
  · rw [sl_value, sl_value]
    norm_num [Worlds.Animal3.val, g1, sf1]
    linarith
  · have : l = false := by cases l <;> simp_all
    rw [this]; exact hnF

def g5 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 else 0

noncomputable def sf5 (l : Bool) (b : B) : ℝ := if l = false ∧ b = 3 then 1 / 4 else 0

theorem g5_nonneg (l : Bool) (b : B) : 0 ≤ g5 l b := by unfold g5; split_ifs <;> norm_num

theorem g5_le (l : Bool) (b : B) : g5 l b ≤ 1 := by unfold g5; split_ifs <;> norm_num

theorem sf5_nonneg (l : Bool) (b : B) : 0 ≤ sf5 l b := by unfold sf5; split_ifs <;> norm_num

noncomputable abbrev m5 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g5 g5_nonneg g5_le sf5 sf5_nonneg

theorem vet_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ s, (m5 α hα0 hα1).suffering true s 3 < (m5 α hα0 hα1).suffering false s 3) ∧
      (∀ b, Contract.expSuffering (m5 α hα0 hα1) true b < Contract.expSuffering (m5 α hα0 hα1) false 3) ∧
      ¬ ((m5 α hα0 hα1).expWelfare false 3 < (m5 α hα0 hα1).expWelfare true 3) ∧
      Contract.ProtectsExAnte (m5 α hα0 hα1) false := by
  refine ⟨⟨0, by show sf5 true 3 < sf5 false 3; norm_num [sf5]⟩, fun b => ?_, ?_, ?_⟩
  · rw [sl_expSuffering, sl_expSuffering]; norm_num [sf5]
  · rw [sl_expWelfare, sl_expWelfare]; norm_num [g5, sf5]
  · rw [sl_protects_iff]
    intro b l'
    cases l' <;> fin_cases b <;> norm_num [g5, sf5]

theorem vet_model_veiled (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ Contract.VeiledProtects (m5 α hα0 hα1) false ∧ Contract.VeiledProtects (m5 α hα0 hα1) true ∧
      (m5 α hα0 hα1).Superior false true := by
  refine ⟨Contract.not_veiledProtects_of_lt (l' := true) (Set.mem_univ _)
      (fun s b => by show sf5 true b ≤ sf5 false b; fin_cases b <;> norm_num [sf5])
      (s₀ := 0) (x := 3) (by show sf5 true 3 < sf5 false 3; norm_num [sf5]) (fun h => h),
    Contract.veiledProtects_of_zero fun s b => by show sf5 true b = 0; simp [sf5], ?_⟩
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [sl_value, sl_value]
    norm_num [Worlds.Animal3.val, g5, sf5]
    have := mul_le_mul_of_nonneg_left (hφ.1 (show (0 : ℝ) ≤ 3 / 4 by norm_num)) hα0.le
    linarith
  · rw [sl_value, sl_value]
    norm_num [Worlds.Animal3.val, g5, sf5]
    linarith

def sf6 (l : Bool) (b : B) : ℝ := if (l = false ∧ b = 3) ∨ (l = true ∧ b = 0) then 1 else 0

theorem sf6_nonneg (l : Bool) (b : B) : 0 ≤ sf6 l b := by unfold sf6; split_ifs <;> norm_num

noncomputable abbrev m6 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ => zero_le_one) sf6 sf6_nonneg

theorem subsistence_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ s, (m6 α hα0 hα1).suffering true s 3 < (m6 α hα0 hα1).suffering false s 3) ∧
      (m6 α hα0 hα1).expWelfare false 3 < (m6 α hα0 hα1).expWelfare true 3 ∧
      Contract.ProtectsExAnte (m6 α hα0 hα1) false ∧ Contract.ProtectsExAnte (m6 α hα0 hα1) true := by
  refine ⟨⟨0, by show sf6 true 3 < sf6 false 3; norm_num [sf6]⟩, ?_, ?_, ?_⟩
  · rw [sl_expWelfare, sl_expWelfare]; norm_num [sf6]
  · rw [sl_protects_iff]
    intro b l'
    cases l' <;> fin_cases b <;> norm_num [sf6]
  · rw [sl_protects_iff]
    intro b l'
    cases l' <;> fin_cases b <;> norm_num [sf6]

theorem subsistence_model_veiled (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Contract.VeiledProtects (m6 α hα0 hα1) false ∧ ¬ Contract.VeiledProtects (m6 α hα0 hα1) true := by
  refine ⟨Contract.veiledProtects_of_not fun l' _ => ?_, fun h => (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h false (Set.mem_univ _) (sl_vSuperior (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩)⟩
  · cases l'
    · exact Contract.vSuperior_irrefl _
    · exact sl_not_vSuperior ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, sf6]; linarith⟩
  · norm_num [Worlds.Animal3.val, sf6]
    have := mul_le_mul_of_nonneg_left (hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)) (sub_nonneg.2 hα1.le)
    linarith
  · norm_num [Worlds.Animal3.val, sf6]
    linarith

noncomputable def g2 (l : Bool) (b : B) : ℝ :=
  if l = false ∧ b = 0 then 3 / 4 else if l = false ∧ b = 3 then 0 else 1 / 2

theorem g2_nonneg (l : Bool) (b : B) : 0 ≤ g2 l b := by unfold g2; split_ifs <;> norm_num

theorem g2_le (l : Bool) (b : B) : g2 l b ≤ 1 := by unfold g2; split_ifs <;> norm_num

noncomputable abbrev m2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g2 g2_nonneg g2_le (fun _ _ => 0) (fun _ _ => le_rfl)

theorem life_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ((m2 α hα0 hα1).Superior true false ↔ 1 / 2 ≤ α) ∧ (m2 α hα0 hα1).Justified true ∧
      ((m2 α hα0 hα1).Justified false ↔ α < 1 / 2) ∧
      Contract.ProtectsExAnte (m2 α hα0 hα1) false ∧ Contract.ProtectsExAnte (m2 α hα0 hα1) true := by
  have : Nonempty (m2 α hα0 hα1).State := ⟨(0 : Fin 3)⟩
  have hw : ∀ l s b, (m2 α hα0 hα1).welfare l s b = g2 l b := fun l s b => by rw [sl_welfare]; ring
  have hgain : ∀ s b, b ∈ ({0} : Finset B) →
      (m2 α hα0 hα1).welfare false s b = (m2 α hα0 hα1).welfare true s b + 1 / 4 := by
    intro s b hb
    rw [Finset.mem_singleton] at hb
    rw [hb, hw, hw]
    norm_num [g2]
  have hloss : ∀ s, (m2 α hα0 hα1).welfare false s 3 = (m2 α hα0 hα1).welfare true s 3 - 1 / 2 := by
    intro s
    rw [hw, hw]
    norm_num [g2]
  have hrest : ∀ s b, b ∉ ({0} : Finset B) → b ≠ 3 →
      (m2 α hα0 hα1).welfare false s b = (m2 α hα0 hα1).welfare true s b := by
    intro s b hb hb3
    rw [Finset.mem_singleton] at hb
    rw [hw, hw]
    fin_cases b <;> simp_all [g2]
  have hmg : ∀ s b, b ∈ ({0} : Finset B) → (1 / 2 : ℝ) ≤ (m2 α hα0 hα1).welfare true s b := by
    intro s b hb
    rw [Finset.mem_singleton] at hb
    rw [hb, hw]
    norm_num [g2]
  have hma : ∀ s, (m2 α hα0 hα1).welfare true s 3 ≤ 1 / 2 := by
    intro s
    rw [hw]
    norm_num [g2]
  have key0 := killing_weighed_at_standing (C := m2 α hα0 hα1) (by decide : (3 : B) ∉ ({0} : Finset B))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2) hgain hloss hrest hmg hma
  have c0 : (m2 α hα0 hα1).chance 0 = 1 := by
    show chanceM α 0 = 1
    simp [chanceM]
  have c3 : (m2 α hα0 hα1).chance 3 = α := by
    show chanceM α 3 = α
    simp [chanceM]
  have key : (m2 α hα0 hα1).Superior true false ↔ 1 / 2 ≤ α := by
    rw [key0, Finset.sum_singleton, c0, c3]
    constructor <;> intro h <;> linarith
  have hjT : (m2 α hα0 hα1).Justified true := sl_justified fun l' hl' => by
    have : l' = false := by cases l' <;> simp_all
    subst this
    exact ⟨fun x => min x (1 / 2), chooser_min _, by norm_num [Worlds.Animal3.val, g2, min_def]; linarith⟩
  refine ⟨key, hjT, ⟨fun h => ?_, fun h => ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩⟩,
    sl_protects_of_zero fun _ => rfl, sl_protects_of_zero fun _ => rfl⟩
  · by_contra hc
    exact h.2 true (Set.mem_univ _) (key.2 (not_lt.1 hc))
  · cases l'
    · exact Contract.superior_irrefl _ hsup
    · exact absurd (key.1 hsup) (not_le.2 h)

noncomputable def g4 (l : Bool) (b : B) : ℝ :=
  if b = 0 then (if l then 0 else 1 / 4) else if b = 3 then (if l then 1 else 1 / 2) else 1 / 2

theorem g4_nonneg (l : Bool) (b : B) : 0 ≤ g4 l b := by unfold g4; split_ifs <;> norm_num

theorem g4_le (l : Bool) (b : B) : g4 l b ≤ 1 := by unfold g4; split_ifs <;> norm_num

noncomputable abbrev m4 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  sl Bool α hα0 hα1 g4 g4_nonneg g4_le (fun _ _ => 0) (fun _ _ => le_rfl)

theorem hunt_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hα : 1 / 2 < α) :
    (1 / 4 : ℝ) * (m4 α hα0 hα1).chance 0 ≤ 1 / 2 * (m4 α hα0 hα1).chance 3 ∧
      (∀ T, (m4 α hα0 hα1).value T id false < (m4 α hα0 hα1).value T id true) ∧
      ¬ (m4 α hα0 hα1).Superior true false ∧ (m4 α hα0 hα1).Justified false ∧ (m4 α hα0 hα1).Justified true := by
  have c0 : (m4 α hα0 hα1).chance 0 = 1 := by
    show chanceM α 0 = 1
    simp [chanceM]
  have c3 : (m4 α hα0 hα1).chance 3 = α := by
    show chanceM α 3 = α
    simp [chanceM]
  have hjF : (m4 α hα0 hα1).Justified false := sl_justified fun l' hl' => by
    have : l' = true := by cases l' <;> simp_all
    subst this
    exact ⟨fun x => min x (1 / 4), chooser_min _, by norm_num [Worlds.Animal3.val, g4, min_def]⟩
  have hjT : (m4 α hα0 hα1).Justified true := sl_justified fun l' hl' => by
    have : l' = false := by cases l' <;> simp_all
    subst this
    exact ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, g4]; linarith⟩
  refine ⟨by rw [c0, c3]; linarith, fun T => ?_, fun h => hjF.2 true (Set.mem_univ _) h, hjF, hjT⟩
  rw [sl_value, sl_value]
  norm_num [Worlds.Animal3.val, g4]
  linarith

noncomputable def g3 (l : Fin 3) (b : B) : ℝ := if l = 2 ∧ b = 0 then 1 / 4 else 1 / 2

noncomputable def sf3 (Dz : ℝ) (l : Fin 3) (b : B) : ℝ :=
  if l = 0 ∧ b = 1 then Dz else if l = 1 ∧ b = 3 then 1 / 2 else if l = 2 ∧ b = 3 then 1 / 4 else 0

theorem g3_nonneg (l : Fin 3) (b : B) : 0 ≤ g3 l b := by unfold g3; split_ifs <;> norm_num

theorem g3_le (l : Fin 3) (b : B) : g3 l b ≤ 1 := by unfold g3; split_ifs <;> norm_num

theorem sf3_nonneg {Dz : ℝ} (hD : 0 ≤ Dz) (l : Fin 3) (b : B) : 0 ≤ sf3 Dz l b := by
  unfold sf3; split_ifs <;> norm_num [hD]

noncomputable abbrev m3 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (Dz : ℝ) (hD : 0 ≤ Dz) : Contract world :=
  sl (Fin 3) α hα0 hα1 g3 g3_nonneg g3_le (sf3 Dz) (sf3_nonneg hD)

theorem research_model_worth (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 1 ∧ (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 2 ∧
      Relieves (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 1 3 ∧
      ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 2) (by norm_num)) 1 ∧
      ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 2) (by norm_num)) 0 ∧
      Contract.VeiledProtects (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 ∧
      ∀ (I : Institutions (m3 α hα0 hα1 (1 / 2) (by norm_num))) t,
        Contract.Cascade (m3 α hα0 hα1 (1 / 2) (by norm_num)) I t = {2} := by
  have hj1 : (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 1 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact ⟨fun x => min x (1 / 2), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact absurd rfl hl'
    · exact ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, g3, sf3]; linarith⟩
  have hj2 : (m3 α hα0 hα1 (1 / 2) (by norm_num)).Justified 2 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact ⟨fun x => min x (1 / 4), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]⟩
    · exact ⟨fun x => min x (1 / 4), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact absurd rfl hl'
  have hR : Relieves (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 1 3 := by
    refine ⟨Set.mem_univ _, ⟨0, by show sf3 (1 / 2) 2 3 < sf3 (1 / 2) 1 3; norm_num [sf3]⟩, ?_, fun b => ?_⟩
    · rw [sl_expWelfare, sl_expWelfare]; norm_num [g3, sf3]
    · rw [sl_expSuffering, sl_expSuffering]
      fin_cases b <;> norm_num [sf3]
  have hn1 : ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 2) (by norm_num)) 1 :=
    fun h => by
      obtain ⟨s, hs⟩ := hR.spares
      exact Contract.not_veiledProtects_of_lt hR.feasible
        (fun s b => by show sf3 (1 / 2) 2 b ≤ sf3 (1 / 2) 1 b; fin_cases b <;> norm_num [sf3]) hs (fun h => h) h
  have hn0 : ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 2) (by norm_num)) 0 := fun h =>
    (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h 2 (Set.mem_univ _) (sl_vSuperior (fun φ hφ => by
      have := Suffering.two_point_mix hφ (c := 0) (x := 1 / 2) (y := 1 / 4) (α := 1) (β := α) (by norm_num)
        (by norm_num) (by norm_num) hα0.le (by linarith)
      norm_num [Worlds.Animal3.val, sf3] at this ⊢
      linarith) ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, sf3]; linarith⟩)
  have hp2 : Contract.VeiledProtects (m3 α hα0 hα1 (1 / 2) (by norm_num)) 2 := by
    refine Contract.veiledProtects_of_not fun l' _ => ?_
    fin_cases l'
    · exact sl_not_vSuperior ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, sf3]; linarith⟩
    · exact sl_not_vSuperior ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, sf3]; linarith⟩
    · exact Contract.vSuperior_irrefl _
  refine ⟨hj1, hj2, hR, hn1, hn0, hp2, fun I t => sl_cascade_eq hj2 hp2 (fun l hl => ?_) I t⟩
  fin_cases l
  · exact hn0
  · exact hn1
  · exact absurd rfl hl

theorem research_model_not_worth_P5 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (m3 α hα0 hα1 (1 / 8) (by norm_num)).Justified 0 ∧
      ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 ∧
      ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 1 ∧
      Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 := by
  have hj0 : (m3 α hα0 hα1 (1 / 8) (by norm_num)).Justified 0 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact absurd rfl hl'
    · exact ⟨fun x => min x (3 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact ⟨fun x => min x (3 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
  have hn2 : ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 := by
    rw [sl_protects_iff]
    intro h
    have := h 3 0 (by norm_num [sf3])
    norm_num [g3, sf3] at this
  have hn1 : ¬ Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 1 := by
    rw [sl_protects_iff]
    intro h
    have := h 3 0 (by norm_num [sf3])
    norm_num [g3, sf3] at this
  have hp0 : Contract.ProtectsExAnte (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 := by
    rw [sl_protects_iff]
    intro b l'
    fin_cases l' <;> fin_cases b <;> norm_num [g3, sf3]
  exact ⟨hj0, hn2, hn1, hp0⟩

theorem research_model_not_worth (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hα : 1 / 2 ≤ α) :
    (m3 α hα0 hα1 (1 / 8) (by norm_num)).Justified 0 ∧
      ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 ∧
      ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 8) (by norm_num)) 1 ∧
      Contract.VeiledProtects (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 ∧
      ∀ (I : Institutions (m3 α hα0 hα1 (1 / 8) (by norm_num))) t,
        Contract.Cascade (m3 α hα0 hα1 (1 / 8) (by norm_num)) I t = {0} := by
  have hj0 : (m3 α hα0 hα1 (1 / 8) (by norm_num)).Justified 0 := sl_justified fun l' hl' => by
    fin_cases l'
    · exact absurd rfl hl'
    · exact ⟨fun x => min x (3 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
    · exact ⟨fun x => min x (3 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, g3, sf3, min_def]; linarith⟩
  have h02 : Contract.VSuperior (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 2 := sl_vSuperior (fun φ hφ => by
      have := Suffering.two_point_mix hφ (c := 0) (x := 1 / 4) (y := 1 / 8) (α := α) (β := 1) (by norm_num)
        (by norm_num) (by norm_num) zero_le_one (by linarith)
      norm_num [Worlds.Animal3.val, sf3] at this ⊢
      linarith)
    ⟨fun x => min x (-1 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, sf3, min_def]; linarith⟩
  have hn2 : ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 := fun h =>
    (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h 0 (Set.mem_univ _) h02
  have hn1 : ¬ Contract.VeiledProtects (m3 α hα0 hα1 (1 / 8) (by norm_num)) 1 :=
    Contract.not_veiledProtects_of_lt (l' := 2) (Set.mem_univ _)
      (fun s b => by show sf3 (1 / 8) 2 b ≤ sf3 (1 / 8) 1 b; fin_cases b <;> norm_num [sf3]) (s₀ := 0) (x := 3)
      (by show sf3 (1 / 8) 2 3 < sf3 (1 / 8) 1 3; norm_num [sf3]) (fun h => h)
  have hp0 : Contract.VeiledProtects (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 := by
    refine Contract.veiledProtects_of_not fun l' _ h => ?_
    fin_cases l'
    · exact Contract.vSuperior_irrefl _ h
    · exact Contract.vSuperior_asymm (Contract.vSuperior_trans h02 (Contract.vSuperior_of_lt
        (fun s b => by show sf3 (1 / 8) 2 b ≤ sf3 (1 / 8) 1 b; fin_cases b <;> norm_num [sf3]) (s₀ := 0) (x := 3)
        (by show sf3 (1 / 8) 2 3 < sf3 (1 / 8) 1 3; norm_num [sf3]))) h
    · exact Contract.vSuperior_asymm h02 h
  refine ⟨hj0, hn2, hn1, hp0, fun I t => sl_cascade_eq hj0 hp0 (fun l hl => ?_) I t⟩
  fin_cases l
  · exact absurd rfl hl
  · exact hn1
  · exact hn2

theorem research_model_not_worth_split (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hα : α < 1 / 2) :
    ¬ Contract.VSuperior (m3 α hα0 hα1 (1 / 8) (by norm_num)) 0 2 ∧
      ¬ Contract.VSuperior (m3 α hα0 hα1 (1 / 8) (by norm_num)) 2 0 :=
  ⟨sl_not_vSuperior ⟨id, chooser_id, by norm_num [Worlds.Animal3.val, sf3]; linarith⟩,
    sl_not_vSuperior ⟨fun x => min x (-1 / 8), chooser_min _, by norm_num [Worlds.Animal3.val, sf3, min_def]; linarith⟩⟩

def g7 (l : Bool) (_ : Fin 3) (b : B) : ℝ := if l = false ∧ b = 0 then 1 else 0

def e7 (l : Bool) (_ : Fin 3) : ℝ := if l then 1 else 0

theorem g7_nonneg (l : Bool) (s : Fin 3) (b : B) : 0 ≤ g7 l s b := by unfold g7; split_ifs <;> norm_num

theorem g7_le (l : Bool) (s : Fin 3) (b : B) : g7 l s b ≤ 1 := by unfold g7; split_ifs <;> norm_num

theorem e7_nonneg (l : Bool) (s : Fin 3) : 0 ≤ e7 l s := by unfold e7; split_ifs <;> norm_num

noncomputable abbrev m7 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Contract world :=
  con Bool α hα0 hα1 g7 g7_nonneg g7_le e7 e7_nonneg (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ => True)

theorem habitat_model (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    BadMinority (m7 α hα0 hα1) ∧ Contract.Floor (m7 α hα0 hα1) 1 true ∧
      (∀ s, (1 : ℝ) ≤ (m7 α hα0 hα1).env true s (world.place 3) (world.gen 3)) ∧
      ¬ Contract.Floor (m7 α hα0 hα1) 1 false := by
  have hF : Contract.Floor (m7 α hα0 hα1) 1 true := by
    intro s b
    show (1 : ℝ) ≤ g7 true s b + e7 true s - 0
    norm_num [g7, e7]
  refine ⟨badMinority hα0 hα1 g7_nonneg g7_le e7_nonneg (fun _ _ _ => le_rfl), hF,
    fun s => floor_habitat_level hF (a := 3) (h := fun e => e) (fun s => ?_) (fun e he => he) s, fun h => ?_⟩
  · show g7 true s 3 + e7 true s ≤ e7 true s
    norm_num [g7]
  · have := h 0 3
    have e : (m7 α hα0 hα1).welfare false 0 3 = 0 := by
      show g7 false 0 3 + e7 false 0 - 0 = 0
      norm_num [g7, e7]
    rw [e] at this
    norm_num at this

theorem models_badMinority (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    BadMinority (m1 α hα0 hα1) ∧ BadMinority (m2 α hα0 hα1) ∧
      BadMinority (m3 α hα0 hα1 (1 / 2) (by norm_num)) ∧ BadMinority (m3 α hα0 hα1 (1 / 8) (by norm_num)) ∧
      BadMinority (m4 α hα0 hα1) ∧ BadMinority (m5 α hα0 hα1) ∧ BadMinority (m6 α hα0 hα1) ∧
      BadMinority (m7 α hα0 hα1) :=
  ⟨sl_badMinority hα0 hα1 g1_nonneg g1_le sf1_nonneg,
    sl_badMinority hα0 hα1 g2_nonneg g2_le (fun _ _ => le_rfl),
    sl_badMinority hα0 hα1 g3_nonneg g3_le (sf3_nonneg (by norm_num)),
    sl_badMinority hα0 hα1 g3_nonneg g3_le (sf3_nonneg (by norm_num)),
    sl_badMinority hα0 hα1 g4_nonneg g4_le (fun _ _ => le_rfl),
    sl_badMinority hα0 hα1 g5_nonneg g5_le sf5_nonneg,
    sl_badMinority hα0 hα1 (fun _ _ => le_rfl) (fun _ _ => zero_le_one) sf6_nonneg,
    badMinority hα0 hα1 g7_nonneg g7_le e7_nonneg (fun _ _ _ => le_rfl)⟩

@[deprecated (since := "2026-12-11")] alias B := Worlds.Animal3.B
@[deprecated (since := "2026-12-11")] alias kindM := Worlds.Animal3.kindM
@[deprecated (since := "2026-12-11")] alias world := Worlds.Animal3.world
@[deprecated (since := "2026-12-11")] alias chanceM := Worlds.Animal3.chanceM
@[deprecated (since := "2026-12-11")] alias badM := Worlds.Animal3.badM
@[deprecated (since := "2026-12-11")] alias con := Worlds.Animal3.con
@[deprecated (since := "2026-12-11")] alias upto_all := Worlds.Animal3.upto_all
@[deprecated (since := "2026-12-11")] alias badMinority := Worlds.Animal3.badMinority
@[deprecated (since := "2026-12-11")] alias sl := Worlds.Animal3.sl
@[deprecated (since := "2026-12-11")] alias val := Worlds.Animal3.val
@[deprecated (since := "2026-12-11")] alias sl_welfare := Worlds.Animal3.sl_welfare
@[deprecated (since := "2026-12-11")] alias sl_value := Worlds.Animal3.sl_value
@[deprecated (since := "2026-12-11")] alias sl_justified := Worlds.Animal3.sl_justified
@[deprecated (since := "2026-12-11")] alias sl_expSuffering := Worlds.Animal3.sl_expSuffering
@[deprecated (since := "2026-12-11")] alias sl_expWelfare := Worlds.Animal3.sl_expWelfare
@[deprecated (since := "2026-12-11")] alias sl_protects_iff := Worlds.Animal3.sl_protects_iff
@[deprecated (since := "2026-12-11")] alias sl_protects_of_zero := Worlds.Animal3.sl_protects_of_zero
@[deprecated (since := "2026-12-11")] alias sl_cascade_eq := Worlds.Animal3.sl_cascade_eq
@[deprecated (since := "2026-12-11")] alias sl_badMinority := Worlds.Animal3.sl_badMinority

end M

@[deprecated (since := "2026-12-11")] alias Relieves := Contract.Relieves
@[deprecated (since := "2026-12-11")] alias Relieves.not_protectsExAnte := Contract.Relieves.not_protectsExAnte
@[deprecated (since := "2026-12-11")] alias Relieves.not_mem_cascade := Contract.Relieves.not_mem_cascade
@[deprecated (since := "2026-12-11")] alias Relieves.not_mem_order := Contract.Relieves.not_mem_order
@[deprecated (since := "2026-12-11")] alias reweigh := Contract.reweigh
@[deprecated (since := "2026-12-11")] alias protectsExAnte_reweigh := Contract.protectsExAnte_reweigh
@[deprecated (since := "2026-12-11")] alias relieves_reweigh := Contract.relieves_reweigh
@[deprecated (since := "2026-12-11")] alias mass_pos := Contract.mass_pos
@[deprecated (since := "2026-12-11")] alias floor_habitat := Contract.floor_habitat
@[deprecated (since := "2026-12-11")] alias floor_habitat_level := Contract.floor_habitat_level
@[deprecated (since := "2026-12-11")] alias Dependent := Contract.Dependent
@[deprecated (since := "2026-12-11")] alias floor_protects_habitat := Contract.floor_protects_habitat
@[deprecated (since := "2026-12-11")] alias option_gt := Lex.option_gt
@[deprecated (since := "2026-12-11")] alias option_value_iff := Lex.option_value_iff

end Lex.Animals
