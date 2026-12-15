import Lex.Axioms
import Lex.Worlds

open Finset

namespace Lex.Accountability

open Classical

open Contract (gain_loss superior_irrefl not_superior_of_lt superior_asymm delta value_sub_eq_delta
  eventually_value_sub prefers_of_delta superior_of_delta not_superior_of_delta delta_swap)

open Worlds (humans upto_humans fin2_ne_succ fin2_succ_ne build)

section Tools

variable {W : World} {C : Contract W}

theorem delta_insert {o : W.Being} {G : Finset W.Being} (ho : o ∉ G) (φ : ℝ → ℝ) (l l' : C.Law) :
    delta C (insert o G) φ l l' = ∑ s ∈ C.states, C.prob s *
      (C.chance o * (φ (C.welfare l s o) - φ (C.welfare l' s o)) +
        ∑ b ∈ G, C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b))) := by
  unfold delta
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_insert ho, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun b _ => by ring

theorem states_nonempty {o : W.Being} (ho : W.actor o) : C.states.Nonempty := by
  obtain ⟨⟨s, -⟩, -⟩ := C.bad_possible o ho
  exact ⟨s, C.mem_states s⟩

end Tools

section Voting

noncomputable def resp (m X V ρ : ℝ) : ℝ := if m * (X - ρ) ≤ V then ρ else X

theorem resp_best {m X V ρ t : ℝ} (hm : 0 < m) (htX : t ≤ X) :
    m * t + (if t ≤ ρ then V else 0) ≤ m * resp m X V ρ + (if resp m X V ρ ≤ ρ then V else 0) := by
  have k := mul_le_mul_of_nonneg_left htX hm.le
  unfold resp
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith

noncomputable def loss (p μ X V ρ : ℝ) : ℝ := (1 - p) * resp 1 X V ρ + p * resp (1 + μ) X V ρ

theorem loss_lenient {p μ X V : ℝ} (hμ : 0 ≤ μ) (hV : 0 ≤ V) :
    loss p μ X V (X - V / (1 + μ)) = X - V / (1 + μ) := by
  have h1 : 0 < 1 + μ := by linarith
  have hg : 1 * (X - (X - V / (1 + μ))) ≤ V := by
    rw [one_mul, sub_sub_cancel]
    exact div_le_self hV (by linarith)
  have hb : (1 + μ) * (X - (X - V / (1 + μ))) ≤ V := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ h1.ne']
  unfold loss resp
  rw [ite_eq_left hg, ite_eq_left hb]
  ring

theorem loss_strict {p μ X V : ℝ} (hμ : 0 < μ) (hV : 0 < V) :
    loss p μ X V (X - V) = X - (1 - p) * V := by
  have hg : 1 * (X - (X - V)) ≤ V := by rw [one_mul, sub_sub_cancel]
  have hb : ¬ (1 + μ) * (X - (X - V)) ≤ V := by
    rw [sub_sub_cancel]
    nlinarith
  unfold loss resp
  rw [ite_eq_left hg, ite_eq_right hb]
  ring

theorem loss_ge {p μ X V ρ : ℝ} (hp1 : p ≤ 1) (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hρX : ρ ≤ X) :
    min (X - (1 - p) * V) (X - V / (1 + μ)) ≤ loss p μ X V ρ := by
  have h1 : 0 < 1 + μ := by linarith
  unfold loss resp
  split_ifs with hg hb hb
  ·
    apply min_le_of_right_le
    have : X - ρ ≤ V / (1 + μ) := by
      rw [le_div_iff₀ h1]
      linarith
    linarith
  ·
    apply min_le_of_left_le
    nlinarith
  ·
    exfalso
    nlinarith
  ·
    apply min_le_of_left_le
    nlinarith

theorem lenient_iff {p μ X V : ℝ} (hμ : 0 ≤ μ) (hV : 0 < V) :
    X - V / (1 + μ) ≤ X - (1 - p) * V ↔ μ ≤ p * (1 + μ) := by
  have h1 : 0 < 1 + μ := by linarith
  rw [sub_le_sub_iff_left, le_div_iff₀ h1]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem elections_beat_life_loss {p μ X V : ℝ} (hμ : 0 ≤ μ) (hV : 0 < V) :
    min (X - (1 - p) * V) (X - V / (1 + μ)) ≤ X - V / (1 + μ) ∧ X - V / (1 + μ) < X := by
  have : 0 < V / (1 + μ) := div_pos hV (by linarith)
  exact ⟨min_le_right _ _, by linarith⟩

theorem ferejohn {p X V : ℝ} (hV : 0 ≤ V) : loss p 0 X V (X - V) = X - V := by
  have := loss_lenient (p := p) (X := X) le_rfl hV
  simpa using this

theorem no_bad_strict {μ X V ρ : ℝ} (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hρX : ρ ≤ X) : X - V ≤ loss 0 μ X V ρ := by
  have h := loss_ge (p := 0) zero_le_one hμ hV hρX
  have : V / (1 + μ) ≤ V := div_le_self hV (by linarith)
  rw [min_eq_left (by linarith)] at h
  linarith

end Voting

section Retention

variable {W : World} {C : Contract W}

theorem grab_of_best {m X t c : ℝ} (hm : 0 < m) (htX : t ≤ X) (h : c + m * X ≤ c + m * t) : t = X := by
  have : X ≤ t := le_of_mul_le_mul_left (by linarith) hm
  linarith

theorem comply_of_best {m M X ρ V t : ℝ} (hm : 0 < m) (hmM : m ≤ M) (htX : t ≤ X) (hV : M * (X - ρ) < V)
    (h : m * ρ + V ≤ m * t + (if t ≤ ρ then V else 0)) : t = ρ := by
  split_ifs at h with htρ
  · have : ρ ≤ t := le_of_mul_le_mul_left (by linarith) hm
    linarith
  · exfalso
    have hρX : ρ < X := lt_of_lt_of_le (not_le.1 htρ) htX
    have h1 : m * t ≤ m * X := mul_le_mul_of_nonneg_left htX hm.le
    have h2 : m * (X - ρ) ≤ M * (X - ρ) := mul_le_mul_of_nonneg_right hmM (by linarith)
    nlinarith

theorem defect_of_best {m X ρ V t : ℝ} (hm : 0 < m) (htX : t ≤ X) (hV : V < m * (X - ρ))
    (h : m * X ≤ m * t + (if t ≤ ρ then V else 0)) : t = X := by
  split_ifs at h with htρ
  · exfalso
    have : m * t ≤ m * ρ := mul_le_mul_of_nonneg_left htρ hm.le
    nlinarith
  · exact grab_of_best hm htX (c := 0) (by linarith)

open Classical in

structure Retention (C : Contract W) where

  holder : W.Being
  holder_actor : W.actor holder

  holder_selfish : ∀ s, C.selfish s holder

  gov : Finset W.Being
  holder_not_gov : holder ∉ gov

  elect : C.Law

  life : C.Law
  elect_feasible : elect ∈ C.feasible
  life_feasible : life ∈ C.feasible

  take : C.Law → C.Action → ℝ

  X : ℝ

  ρ : ℝ

  V : ℝ

  μ : ℝ

  h : ℝ

  w₀ : ℝ

  g₀ : ℝ
  μ_nonneg : 0 ≤ μ
  h_nonneg : 0 ≤ h
  V_nonneg : 0 ≤ V
  take_le : ∀ l a, take l a ≤ X
  can_comply : ∃ a, take elect a = ρ
  can_grab : ∀ l, ∃ a, take l a = X
  payoff_elect : ∀ s a, C.payoffIf elect s holder a =
    w₀ + (1 + if C.bad s holder then μ else 0) * take elect a + (if take elect a ≤ ρ then V else 0)
  payoff_life : ∀ s a, C.payoffIf life s holder a =
    w₀ + (1 + if C.bad s holder then μ else 0) * take life a + V
  malice_elect : ∀ s, C.malice elect s holder =
    (if C.bad s holder then μ else 0) * take elect (C.act elect s holder)
  malice_life : ∀ s, C.malice life s holder =
    (if C.bad s holder then μ else 0) * take life (C.act life s holder)
  welfare_gov_elect : ∀ s, ∀ b ∈ gov, C.welfare elect s b = g₀ - h * take elect (C.act elect s holder)
  welfare_gov_life : ∀ s, ∀ b ∈ gov, C.welfare life s b = g₀ - h * take life (C.act life s holder)
  welfare_rest : ∀ s b, b ≠ holder → b ∉ gov → C.welfare elect s b = C.welfare life s b

namespace Retention

variable (R : Retention C)

open Classical in

noncomputable def wt (s : C.State) : ℝ := 1 + if C.bad s R.holder then R.μ else 0

theorem wt_pos (s : C.State) : 0 < R.wt s := by
  unfold wt; split_ifs <;> linarith [R.μ_nonneg]

theorem wt_le (s : C.State) : R.wt s ≤ 1 + R.μ := by
  unfold wt; split_ifs <;> linarith [R.μ_nonneg]

theorem one_le_wt (s : C.State) : 1 ≤ R.wt s := by
  unfold wt; split_ifs <;> linarith [R.μ_nonneg]

theorem welfare_holder_elect_eq (s : C.State) : C.welfare R.elect s R.holder =
    R.w₀ + R.take R.elect (C.act R.elect s R.holder) +
      (if R.take R.elect (C.act R.elect s R.holder) ≤ R.ρ then R.V else 0) := by
  have h1 := C.payoff_act R.elect s R.holder
  rw [R.payoff_elect, R.malice_elect] at h1
  linear_combination -h1

theorem welfare_holder_life_eq (s : C.State) : C.welfare R.life s R.holder =
    R.w₀ + R.take R.life (C.act R.life s R.holder) + R.V := by
  have h1 := C.payoff_act R.life s R.holder
  rw [R.payoff_life, R.malice_life] at h1
  linear_combination -h1

theorem take_life (s : C.State) : R.take R.life (C.act R.life s R.holder) = R.X := by
  obtain ⟨a, ha⟩ := R.can_grab R.life
  have hI := C.self_interest R.life s R.holder R.holder_actor (R.holder_selfish s) a
  rw [R.payoff_life, R.payoff_life, ha] at hI
  exact grab_of_best (R.wt_pos s) (R.take_le _ _) (c := R.w₀) (by unfold wt; linarith)

theorem take_elect (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (s : C.State) :
    R.take R.elect (C.act R.elect s R.holder) = R.ρ := by
  obtain ⟨a, ha⟩ := R.can_comply
  have hI := C.self_interest R.elect s R.holder R.holder_actor (R.holder_selfish s) a
  rw [R.payoff_elect, R.payoff_elect, ha] at hI
  simp only [le_refl, ↓reduceIte] at hI
  exact comply_of_best (R.wt_pos s) (R.wt_le s) (R.take_le _ _) hV (by unfold wt; linarith)

theorem take_elect_grab (hV : R.V < R.X - R.ρ) (s : C.State) :
    R.take R.elect (C.act R.elect s R.holder) = R.X := by
  obtain ⟨a, ha⟩ := R.can_grab R.elect
  have hI := C.self_interest R.elect s R.holder R.holder_actor (R.holder_selfish s) a
  rw [R.payoff_elect, R.payoff_elect, ha] at hI
  have hρX : R.ρ < R.X := by linarith [R.V_nonneg]
  rw [ite_eq_right (not_le.2 hρX)] at hI
  have hV' : R.V < R.wt s * (R.X - R.ρ) := by nlinarith [R.one_le_wt s]
  exact defect_of_best (R.wt_pos s) (R.take_le _ _) hV' (by unfold wt; linarith)

theorem welfare_holder_elect (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (s : C.State) :
    C.welfare R.elect s R.holder = R.w₀ + R.ρ + R.V := by
  rw [R.welfare_holder_elect_eq, R.take_elect hV]
  simp

theorem welfare_holder_life (s : C.State) : C.welfare R.life s R.holder = R.w₀ + R.X + R.V := by
  rw [R.welfare_holder_life_eq, R.take_life]

theorem welfare_gov_elect' (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (s : C.State) {b : W.Being} (hb : b ∈ R.gov) :
    C.welfare R.elect s b = R.g₀ - R.h * R.ρ := by
  rw [R.welfare_gov_elect s b hb, R.take_elect hV]

theorem welfare_gov_life' (s : C.State) {b : W.Being} (hb : b ∈ R.gov) :
    C.welfare R.life s b = R.g₀ - R.h * R.X := by
  rw [R.welfare_gov_life s b hb, R.take_life]

noncomputable def χG : ℝ := ∑ b ∈ R.gov, C.chance b

theorem χG_nonneg : 0 ≤ R.χG := Finset.sum_nonneg fun b _ => (C.chance_pos b).le

noncomputable def gainK (φ : ℝ → ℝ) : ℝ :=
  C.chance R.holder * (φ (R.w₀ + R.ρ + R.V) - φ (R.w₀ + R.X + R.V)) +
    R.χG * (φ (R.g₀ - R.h * R.ρ) - φ (R.g₀ - R.h * R.X))

theorem same_outside (s : C.State) (b : W.Being) (hb : b ∉ insert R.holder R.gov) :
    C.welfare R.elect s b = C.welfare R.life s b :=
  R.welfare_rest s b (fun h => hb (h ▸ Finset.mem_insert_self _ _)) (fun h => hb (Finset.mem_insert_of_mem h))

theorem delta_eq (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (φ : ℝ → ℝ) :
    delta C (insert R.holder R.gov) φ R.elect R.life = (∑ s ∈ C.states, C.prob s) * R.gainK φ := by
  rw [delta_insert R.holder_not_gov, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.welfare_holder_elect hV, R.welfare_holder_life]
  have hg : ∑ b ∈ R.gov, C.chance b * (φ (C.welfare R.elect s b) - φ (C.welfare R.life s b)) =
      ∑ b ∈ R.gov, C.chance b * (φ (R.g₀ - R.h * R.ρ) - φ (R.g₀ - R.h * R.X)) :=
    Finset.sum_congr rfl fun b hb => by rw [R.welfare_gov_elect' hV s hb, R.welfare_gov_life' s hb]
  rw [hg]
  unfold gainK χG
  rw [Finset.sum_mul]

theorem gainK_id : R.gainK id = (R.X - R.ρ) * (R.h * R.χG - C.chance R.holder) := by
  unfold gainK
  simp only [id]
  ring

theorem gainK_nonneg (hρX : R.ρ < R.X) (hwaste : C.chance R.holder ≤ R.h * R.χG)
    (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ R.gainK φ := by
  have hd : 0 < R.X - R.ρ := by linarith
  have hh := R.h_nonneg
  have hgain := gain_loss hφ (x := R.g₀ - R.h * R.X) (g := R.h * (R.X - R.ρ)) (y := R.w₀ + R.X + R.V)
    (d := R.X - R.ρ) (mul_nonneg hh hd.le) hd.le (by nlinarith) (by nlinarith)
  have e1 : R.w₀ + R.X + R.V - (R.X - R.ρ) = R.w₀ + R.ρ + R.V := by ring
  have e2 : R.g₀ - R.h * R.X + R.h * (R.X - R.ρ) = R.g₀ - R.h * R.ρ := by ring
  rw [e1, e2] at hgain
  have hΔo : 0 ≤ φ (R.w₀ + R.X + R.V) - φ (R.w₀ + R.ρ + R.V) := sub_nonneg.2 (hφ.1 (by linarith))
  have h1 : R.h * (φ (R.w₀ + R.X + R.V) - φ (R.w₀ + R.ρ + R.V)) ≤
      φ (R.g₀ - R.h * R.ρ) - φ (R.g₀ - R.h * R.X) := by
    refine le_of_mul_le_mul_right ?_ hd
    linarith
  have hχ := R.χG_nonneg
  unfold gainK
  nlinarith [mul_le_mul_of_nonneg_left h1 hχ, mul_nonneg (sub_nonneg.2 hwaste) hΔo]

theorem elect_superior (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (hρX : R.ρ < R.X)
    (hwaste : C.chance R.holder < R.h * R.χG) (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) :
    C.Superior R.elect R.life := by
  have hP : 0 < ∑ s ∈ C.states, C.prob s :=
    Finset.sum_pos (fun s _ => C.prob_pos s) (states_nonempty R.holder_actor)
  refine superior_of_delta _ R.same_outside (fun φ hφ => ?_) ?_
  · rw [R.delta_eq hV]
    exact mul_nonneg hP.le (R.gainK_nonneg hρX hwaste.le hprog hφ)
  · rw [R.delta_eq hV, R.gainK_id]
    exact mul_pos hP (mul_pos (by linarith) (by linarith))

theorem life_not_justified (hV : (1 + R.μ) * (R.X - R.ρ) < R.V) (hρX : R.ρ < R.X)
    (hwaste : C.chance R.holder < R.h * R.χG) (hprog : R.g₀ - R.h * R.ρ ≤ R.w₀ + R.ρ + R.V) :
    ¬ C.Justified R.life :=
  fun hj => hj.2 _ R.elect_feasible (R.elect_superior hV hρX hwaste hprog)

theorem life_superior_of_weak (hV : R.V < R.X - R.ρ) (hV0 : 0 < R.V) : C.Superior R.life R.elect := by
  have hρX : R.ρ < R.X := by linarith
  apply Contract.superior_of_paretoBetter
  have hhold : ∀ s, C.welfare R.elect s R.holder = R.w₀ + R.X := fun s => by
    rw [R.welfare_holder_elect_eq, R.take_elect_grab hV, ite_eq_right (not_le.2 hρX)]
    ring
  obtain ⟨s₀, -⟩ := states_nonempty (C := C) R.holder_actor
  refine Contract.paretoBetter_of_one (b := R.holder) (fun s b hbo => ?_) (fun s => ?_) ⟨s₀, ?_⟩
  · by_cases hbg : b ∈ R.gov
    · rw [R.welfare_gov_elect s b hbg, R.welfare_gov_life' s hbg, R.take_elect_grab hV]
    · rw [R.welfare_rest s b hbo hbg]
  all_goals rw [hhold, R.welfare_holder_life]; linarith

end Retention

end Retention

section TermLimits

noncomputable def excess (p : ℝ) (m n : ℕ) : ℝ :=
  if n ≤ m + 1 then 1 / (n : ℝ) else p + (1 - p * ((m : ℝ) + 1)) / n

noncomputable def termTake (p ρ X : ℝ) (m n : ℕ) : ℝ :=
  ((1 - p) * (((n : ℝ) - 1) * ρ + X) +
    p * (if n ≤ m + 1 then ((n : ℝ) - 1) * ρ + X else (m : ℝ) * ρ + ((n : ℝ) - m) * X)) / n

theorem termTake_eq {p ρ X : ℝ} {m n : ℕ} (hn : 1 ≤ n) :
    termTake p ρ X m n = ρ + (X - ρ) * excess p m n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold termTake excess
  split_ifs <;> field_simp <;> ring

theorem excess_top (p : ℝ) (m : ℕ) : excess p m (m + 1) = 1 / ((m : ℝ) + 1) := by
  unfold excess
  rw [ite_eq_left le_rfl]
  push_cast
  ring

theorem excess_ge {p : ℝ} {m n : ℕ} (h : m + 1 ≤ n) : excess p m n = p + (1 - p * ((m : ℝ) + 1)) / n := by
  unfold excess
  split_ifs with h'
  · have e : n = m + 1 := le_antisymm h' h
    subst e
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rfl

theorem excess_sub_top {p : ℝ} {m n : ℕ} (h : m + 1 ≤ n) :
    excess p m n - excess p m (m + 1) =
      (p * ((m : ℝ) + 1) - 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((n : ℝ) * ((m : ℝ) + 1)) := by
  rw [excess_ge h, excess_top]
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hn : ((m : ℝ) + 1) ≤ n := by exact_mod_cast h
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) + 1 ≠ 0 := hM.ne'
  field_simp
  ring

theorem limit_best {p : ℝ} {m n : ℕ} (hq : 1 ≤ p * ((m : ℝ) + 1)) (hn : 1 ≤ n) :
    excess p m (m + 1) ≤ excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  rcases le_or_gt n (m + 1) with h | h
  · rw [excess_top]
    unfold excess
    rw [ite_eq_left h]
    exact one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
  · have k := excess_sub_top (p := p) h.le
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have : 0 ≤ (p * ((m : ℝ) + 1) - 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((n : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM.le)
    linarith

theorem limit_strict {p : ℝ} {m n : ℕ} (hq : 1 < p * ((m : ℝ) + 1)) (hn : 1 ≤ n) (hne : n ≠ m + 1) :
    excess p m (m + 1) < excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · rw [excess_top]
    unfold excess
    rw [ite_eq_left h.le]
    exact one_div_lt_one_div_of_lt (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
  · have k := excess_sub_top (p := p) h.le
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have : 0 < (p * ((m : ℝ) + 1) - 1) * ((n : ℝ) - ((m : ℝ) + 1)) / ((n : ℝ) * ((m : ℝ) + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hM)
    linarith

theorem no_limit_best {p : ℝ} {m n N : ℕ} (hq : p * ((m : ℝ) + 1) ≤ 1) (hN : m + 1 ≤ N) (hn : 1 ≤ n)
    (hnN : n ≤ N) : excess p m N ≤ excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hN' : ((m : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have kN := excess_sub_top (p := p) hN
  have hNtop : 0 ≤ (1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM.le)
  rcases le_or_gt n (m + 1) with h | h
  · have k3 : excess p m (m + 1) ≤ excess p m n := by
      rw [excess_top]
      unfold excess
      rw [ite_eq_left h]
      exact one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
    have e : (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) =
        - ((1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1))) := by ring
    linarith
  · rw [excess_ge hN, excess_ge h.le]
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have : (1 - p * ((m : ℝ) + 1)) / N ≤ (1 - p * ((m : ℝ) + 1)) / n :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hnN'
    linarith

theorem no_limit_strict {p : ℝ} {m n N : ℕ} (hq : p * ((m : ℝ) + 1) < 1) (hN : m + 1 ≤ N) (hn : 1 ≤ n)
    (hnN : n < N) : excess p m N < excess p m n := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hN' : ((m : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have kN := excess_sub_top (p := p) hN
  have e : (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) =
      - ((1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1))) := by ring
  rcases lt_trichotomy n (m + 1) with h | h | h
  · have hNtop : 0 ≤ (1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM.le)
    have k3 : excess p m (m + 1) < excess p m n := by
      rw [excess_top]
      unfold excess
      rw [ite_eq_left h.le]
      exact one_div_lt_one_div_of_lt (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h)
    linarith
  · subst h
    have hNM : ((m : ℝ) + 1) < N := by exact_mod_cast hnN
    have hNtop : 0 < (1 - p * ((m : ℝ) + 1)) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hM)
    linarith
  · rw [excess_ge hN, excess_ge h.le]
    have hn' : ((m : ℝ) + 1) < n := by exact_mod_cast h
    have hnN' : (n : ℝ) < N := by exact_mod_cast hnN
    have : (1 - p * ((m : ℝ) + 1)) / N < (1 - p * ((m : ℝ) + 1)) / n :=
      div_lt_div_of_pos_left (by linarith) (by linarith) hnN'
    linarith

theorem limit_iff {p : ℝ} {m N : ℕ} (hN : m + 1 < N) :
    excess p m (m + 1) < excess p m N ↔ 1 < p * ((m : ℝ) + 1) := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hN' : ((m : ℝ) + 1) < N := by exact_mod_cast hN
  have k := excess_sub_top (p := p) hN.le
  have hD : (0 : ℝ) < (N : ℝ) * ((m : ℝ) + 1) := mul_pos (by linarith) hM
  constructor
  · intro h
    by_contra hq
    have hq : p * ((m : ℝ) + 1) ≤ 1 := not_lt.1 hq
    have : (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hD.le
    linarith
  · intro hq
    have : 0 < (p * ((m : ℝ) + 1) - 1) * ((N : ℝ) - ((m : ℝ) + 1)) / ((N : ℝ) * ((m : ℝ) + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) hD
    linarith

noncomputable def excessNoI (p : ℝ) (m n : ℕ) : ℝ := if n ≤ m then 0 else p * ((n : ℝ) - m) / n

theorem noI_limit_free (p : ℝ) {m n : ℕ} (hn : n ≤ m) : excessNoI p m n = 0 := by
  unfold excessNoI
  rw [ite_eq_left hn]

theorem noI_long_costly {p : ℝ} {m n : ℕ} (hp : 0 < p) (hn : m < n) : 0 < excessNoI p m n := by
  unfold excessNoI
  rw [ite_eq_right (by omega)]
  have h1 : (m : ℝ) < n := by exact_mod_cast hn
  exact div_pos (mul_pos hp (by linarith)) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

theorem no_bad_no_limit {m n N : ℕ} (hN : m + 1 ≤ N) (hn : 1 ≤ n) (hnN : n < N) :
    excess 0 m N < excess 0 m n :=
  no_limit_strict (by simp) hN hn hnN

end TermLimits

theorem check_gain (p H : ℝ) : p * H - p * p * H = p * (1 - p) * H := by ring

theorem check_worth_iff (p H c : ℝ) : p * p * H + c < p * H ↔ c < p * (1 - p) * H := by
  rw [← check_gain]
  constructor <;> intro h <;> linarith

section Removal

variable {W : World} {C : Contract W}

structure Removal (C : Contract W) (E : Type) [DecidableEq E] where
  holder : W.Being
  holder_actor : W.actor holder
  gov : Finset W.Being
  holder_not_gov : holder ∉ gov

  ev : C.State → E

  law : Finset E → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible

  w : ℝ

  g : ℝ

  L : ℝ

  H : ℝ
  L_pos : 0 < L
  H_nonneg : 0 ≤ H
  welfare_holder : ∀ r s, C.welfare (law r) s holder = w - if ev s ∈ r then L else 0
  welfare_gov : ∀ r s, ∀ b ∈ gov, C.welfare (law r) s b = g - if C.bad s holder ∧ ev s ∉ r then H else 0
  welfare_rest : ∀ r r' s b, b ≠ holder → b ∉ gov → C.welfare (law r) s b = C.welfare (law r') s b

namespace Removal

variable {E : Type} [DecidableEq E] (R : Removal C E)

noncomputable def χG : ℝ := ∑ b ∈ R.gov, C.chance b

theorem χG_nonneg : 0 ≤ R.χG := Finset.sum_nonneg fun b _ => (C.chance_pos b).le

noncomputable def contrib (φ : ℝ → ℝ) (e : E) (s : C.State) : ℝ :=
  if R.ev s = e then C.chance R.holder * (φ (R.w - R.L) - φ R.w) +
    (if C.bad s R.holder then R.χG * (φ R.g - φ (R.g - R.H)) else 0) else 0

noncomputable def net (e : E) : ℝ := ∑ s ∈ C.states, C.prob s * R.contrib id e s

noncomputable def pB (e : E) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => C.bad s R.holder ∧ R.ev s = e), C.prob s

noncomputable def pG (e : E) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => ¬ C.bad s R.holder ∧ R.ev s = e), C.prob s

theorem net_eq (e : E) :
    R.net e = R.pB e * (R.χG * R.H - C.chance R.holder * R.L) - R.pG e * (C.chance R.holder * R.L) := by
  unfold net pB pG contrib
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : R.ev s = e
  · by_cases hb : C.bad s R.holder
    · rw [ite_eq_left hs, ite_eq_left hb, ite_eq_left ⟨hb, hs⟩, ite_eq_right (fun h => h.1 hb)]
      simp only [id]
      ring
    · rw [ite_eq_left hs, ite_eq_right hb, ite_eq_right (fun h => hb h.1), ite_eq_left ⟨hb, hs⟩]
      simp only [id]
      ring
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.2), ite_eq_right (fun h => hs h.2)]
    ring

theorem net_pos_iff (e : E) (hp : 0 < R.pB e + R.pG e) (hH : 0 < R.χG * R.H) :
    0 < R.net e ↔ C.chance R.holder * R.L / (R.χG * R.H) < R.pB e / (R.pB e + R.pG e) := by
  rw [R.net_eq, div_lt_div_iff₀ hH hp]
  constructor <;> intro h <;> linarith

theorem delta_add {e : E} {r : Finset E} (he : e ∉ r) (φ : ℝ → ℝ) :
    delta C (insert R.holder R.gov) φ (R.law (insert e r)) (R.law r) =
      ∑ s ∈ C.states, C.prob s * R.contrib φ e s := by
  rw [delta_insert R.holder_not_gov]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hg : ∑ b ∈ R.gov, C.chance b * (φ (C.welfare (R.law (insert e r)) s b) - φ (C.welfare (R.law r) s b)) =
      R.χG * (φ (R.g - if C.bad s R.holder ∧ R.ev s ∉ insert e r then R.H else 0) -
        φ (R.g - if C.bad s R.holder ∧ R.ev s ∉ r then R.H else 0)) := by
    unfold χG
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb => by rw [R.welfare_gov _ s b hb, R.welfare_gov _ s b hb]
  rw [hg, R.welfare_holder, R.welfare_holder]
  unfold contrib
  by_cases hs : R.ev s = e
  · by_cases hb : C.bad s R.holder
    · simp [hs, he, hb]
    · simp [hs, he, hb]
  · have h1 : R.ev s ∈ insert e r ↔ R.ev s ∈ r := by simp [Finset.mem_insert, hs]
    simp [hs, h1]

theorem contrib_ge (hprog : R.g ≤ R.w - R.L) {φ : ℝ → ℝ} (hφ : Chooser φ) (e : E) (s : C.State) :
    (φ R.w - φ (R.w - R.L)) / R.L * R.contrib id e s ≤ R.contrib φ e s := by
  have hL := R.L_pos
  have hL0 : R.L ≠ 0 := hL.ne'
  have hH := R.H_nonneg
  have hχ := R.χG_nonneg
  have hgl := gain_loss hφ (x := R.g - R.H) (g := R.H) (y := R.w) (d := R.L) hH hL.le (by linarith)
    (by linarith)
  rw [sub_add_cancel] at hgl
  unfold contrib
  split_ifs with hs hb
  · have k : (φ R.w - φ (R.w - R.L)) / R.L * R.H ≤ φ R.g - φ (R.g - R.H) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      linarith
    have e1 : (φ R.w - φ (R.w - R.L)) / R.L *
        (C.chance R.holder * (id (R.w - R.L) - id R.w) + R.χG * (id R.g - id (R.g - R.H))) =
        C.chance R.holder * (φ (R.w - R.L) - φ R.w) + R.χG * ((φ R.w - φ (R.w - R.L)) / R.L * R.H) := by
      simp only [id]
      field_simp
      ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left k hχ]
  · have e1 : (φ R.w - φ (R.w - R.L)) / R.L * (C.chance R.holder * (id (R.w - R.L) - id R.w) + 0) =
        C.chance R.holder * (φ (R.w - R.L) - φ R.w) := by
      simp only [id]
      field_simp
      ring
    rw [e1]
    linarith
  · simp

theorem delta_add_ge (hprog : R.g ≤ R.w - R.L) {φ : ℝ → ℝ} (hφ : Chooser φ) {e : E} {r : Finset E}
    (he : e ∉ r) :
    (φ R.w - φ (R.w - R.L)) / R.L * delta C (insert R.holder R.gov) id (R.law (insert e r)) (R.law r) ≤
      delta C (insert R.holder R.gov) φ (R.law (insert e r)) (R.law r) := by
  rw [R.delta_add he, R.delta_add he, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (R.contrib_ge hprog hφ e s) (C.prob_pos s).le

theorem same_outside (r r' : Finset E) (s : C.State) (b : W.Being) (hb : b ∉ insert R.holder R.gov) :
    C.welfare (R.law r) s b = C.welfare (R.law r') s b :=
  R.welfare_rest r r' s b (fun h => hb (h ▸ Finset.mem_insert_self _ _)) (fun h => hb (Finset.mem_insert_of_mem h))

theorem add_superior (hprog : R.g ≤ R.w - R.L) {e : E} {r : Finset E} (he : e ∉ r) (hnet : 0 < R.net e) :
    C.Superior (R.law (insert e r)) (R.law r) := by
  refine superior_of_delta _ (R.same_outside _ _) (fun φ hφ => ?_) ?_
  · have h1 := R.delta_add_ge hprog hφ he
    have hΔ : 0 ≤ (φ R.w - φ (R.w - R.L)) / R.L :=
      div_nonneg (sub_nonneg.2 (hφ.1 (by linarith [R.L_pos]))) R.L_pos.le
    have h2 : 0 ≤ (φ R.w - φ (R.w - R.L)) / R.L *
        delta C (insert R.holder R.gov) id (R.law (insert e r)) (R.law r) := by
      rw [R.delta_add he]
      exact mul_nonneg hΔ hnet.le
    linarith
  · rw [R.delta_add he]
    exact hnet

theorem justified_removes (hprog : R.g ≤ R.w - R.L) {r : Finset E} (hj : C.Justified (R.law r)) {e : E}
    (hnet : 0 < R.net e) : e ∈ r := by
  by_contra he
  exact hj.2 _ (R.law_feasible _) (R.add_superior hprog he hnet)

theorem keep_not_justified (hprog : R.g ≤ R.w - R.L) {e : E} (hnet : 0 < R.net e) :
    ¬ C.Justified (R.law ∅) :=
  fun hj => Finset.notMem_empty e (R.justified_removes hprog hj hnet)

theorem harmless_le (hH : R.H = 0) (r : Finset E) (s : C.State) (b : W.Being) :
    C.welfare (R.law r) s b ≤ C.welfare (R.law ∅) s b := by
  by_cases hbo : b = R.holder
  · subst hbo
    rw [R.welfare_holder, R.welfare_holder, ite_eq_right (Finset.notMem_empty _)]
    split_ifs <;> linarith [R.L_pos]
  by_cases hbg : b ∈ R.gov
  · rw [R.welfare_gov _ s b hbg, R.welfare_gov _ s b hbg, hH]
    simp
  · rw [R.welfare_rest r ∅ s b hbo hbg]

end Removal

end Removal

section Emergency

noncomputable def emA (p B a : ℝ) : ℝ := (1 - p) * B - p * a

noncomputable def emK (p β α : ℝ) : ℝ := (1 - p) * β + p * α

noncomputable def emValue (A K D : ℝ) : ℝ := A * D - K * D ^ 2 / 2

theorem emValue_eq {A K : ℝ} (hK : K ≠ 0) (D : ℝ) :
    emValue A K D = emValue A K (A / K) - K / 2 * (D - A / K) ^ 2 := by
  unfold emValue
  field_simp
  ring

theorem sunset_optimal {A K : ℝ} (hK : 0 < K) (D : ℝ) : emValue A K D ≤ emValue A K (A / K) := by
  rw [emValue_eq hK.ne' D]
  nlinarith [sq_nonneg (D - A / K)]

theorem sunset_strict {A K D : ℝ} (hK : 0 < K) (hD : D ≠ A / K) : emValue A K D < emValue A K (A / K) := by
  rw [emValue_eq hK.ne' D]
  have : 0 < (D - A / K) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hD)))
  nlinarith

theorem too_long_harmful {A K D : ℝ} (hK : 0 < K) (hD0 : 0 < D) (hD : 2 * A / K < D) : emValue A K D < 0 := by
  have h2 : 2 * A < D * K := (div_lt_iff₀ hK).1 hD
  unfold emValue
  nlinarith

theorem emK_pos {p β α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 < β) (hα : 0 < α) : 0 < emK p β α := by
  unfold emK
  rcases lt_or_ge p 1 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) hβ, mul_nonneg hp0 hα.le]
  · have : p = 1 := le_antisymm hp1 h
    subst this
    linarith

theorem sunset_pos_iff {p B a K : ℝ} (hK : 0 < K) : 0 < emA p B a / K ↔ p * a < (1 - p) * B := by
  rw [lt_div_iff₀ hK, zero_mul]
  unfold emA
  constructor <;> intro h <;> linarith

theorem sunset_antitone {p p' B a β α : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hβ : 0 < β) (hα : 0 < α) (hp : 0 ≤ p)
    (hpp' : p ≤ p') (hp' : p' ≤ 1) : emA p' B a / emK p' β α ≤ emA p B a / emK p β α := by
  rw [div_le_div_iff₀ (emK_pos (hp.trans hpp') hp' hβ hα) (emK_pos hp (hpp'.trans hp') hβ hα)]
  have key : emA p B a * emK p' β α - emA p' B a * emK p β α = (p' - p) * (B * α + a * β) := by
    unfold emA emK
    ring
  have : 0 ≤ (p' - p) * (B * α + a * β) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hB hα.le) (mul_nonneg ha hβ.le))
  linarith

theorem no_bad_sunset (B a β α : ℝ) : emA 0 B a / emK 0 β α = B / β := by
  simp [emA, emK]

noncomputable def renewLoss (p H c : ℝ) (j : ℕ) : ℝ := p ^ (j + 1) * H + j * c

theorem renew_step (p H c : ℝ) (j : ℕ) :
    renewLoss p H c (j + 1) < renewLoss p H c j ↔ c < p ^ (j + 1) * (1 - p) * H := by
  unfold renewLoss
  rw [pow_succ p (j + 1)]
  push_cast
  constructor <;> intro h <;> linarith

theorem renew_marginal_anti {p H : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H) (j : ℕ) :
    p ^ (j + 2) * (1 - p) * H ≤ p ^ (j + 1) * (1 - p) * H := by
  have := pow_le_pow_of_le_one hp0 hp1 (show j + 1 ≤ j + 2 by omega)
  have h1 : 0 ≤ (1 - p) * H := mul_nonneg (by linarith) hH
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right this h1

theorem renew_by_other_iff (p H c : ℝ) : renewLoss p H c 1 < renewLoss p H c 0 ↔ c < p * (1 - p) * H := by
  rw [renew_step]
  simp

end Emergency

section Models

structure RP where
  w₀ : ℝ
  g₀ : ℝ
  X : ℝ
  ρ : ℝ
  V : ℝ
  μ : ℝ
  h : ℝ
  ρ_nonneg : 0 ≤ ρ
  ρ_lt : ρ < X
  V_nonneg : 0 ≤ V
  μ_nonneg : 0 ≤ μ
  h_nonneg : 0 ≤ h
  top : w₀ + X + V ≤ 0
  g₀_nonpos : g₀ ≤ 0

namespace RP

variable (P : RP)

noncomputable def tk (a : Bool) : ℝ := if a then P.ρ else P.X

noncomputable def wt (s : Fin 2) : ℝ := 1 + if s = 0 then P.μ else 0

noncomputable def act (l : Bool) (s : Fin 2) : Bool :=
  if l = true ∧ P.wt s * (P.X - P.ρ) ≤ P.V then true else false

noncomputable def keep (l a : Bool) : ℝ := if l = true then (if P.tk a ≤ P.ρ then P.V else 0) else P.V

noncomputable def wel (l : Bool) (s b : Fin 2) : ℝ :=
  if b = 0 then P.w₀ + P.tk (P.act l s) + P.keep l (P.act l s) else P.g₀ - P.h * P.tk (P.act l s)

noncomputable def pay (l : Bool) (s b : Fin 2) (a : Bool) : ℝ :=
  if b = 0 then P.w₀ + P.wt s * P.tk a + P.keep l a else P.wel l s b

noncomputable def mal (l : Bool) (s b : Fin 2) : ℝ :=
  if b = 0 then (if s = 0 then P.μ else 0) * P.tk (P.act l s) else 0

theorem tk_true : P.tk true = P.ρ := by simp [tk]

theorem tk_false : P.tk false = P.X := by simp [tk]

theorem tk_le (a : Bool) : P.tk a ≤ P.X := by
  cases a
  · rw [tk_false]
  · rw [tk_true]; exact P.ρ_lt.le

theorem tk_nonneg (a : Bool) : 0 ≤ P.tk a := by
  cases a
  · rw [tk_false]; linarith [P.ρ_lt, P.ρ_nonneg]
  · rw [tk_true]; exact P.ρ_nonneg

theorem wt_pos (s : Fin 2) : 0 < P.wt s := by
  unfold wt; split_ifs <;> linarith [P.μ_nonneg]

theorem keep_true (l : Bool) : P.keep l true = P.V := by
  cases l <;> simp [keep, tk]

theorem keep_false_elect : P.keep true false = 0 := by
  simp [keep, tk, not_le.2 P.ρ_lt]

theorem keep_false_life : P.keep false false = P.V := by simp [keep]

theorem keep_le (l a : Bool) : P.keep l a ≤ P.V := by
  unfold keep; split_ifs <;> linarith [P.V_nonneg]

theorem act_life (s : Fin 2) : P.act false s = false := by simp [act]

theorem act_elect_pos {s : Fin 2} (hc : P.wt s * (P.X - P.ρ) ≤ P.V) : P.act true s = true := by
  simp [act, hc]

theorem act_elect_neg {s : Fin 2} (hc : ¬ P.wt s * (P.X - P.ρ) ≤ P.V) : P.act true s = false := by
  simp [act, hc]

theorem wel_nonpos (l : Bool) (s b : Fin 2) : P.wel l s b ≤ 0 := by
  unfold wel
  split_ifs
  · linarith [P.tk_le (P.act l s), P.keep_le l (P.act l s), P.top]
  · nlinarith [mul_nonneg P.h_nonneg (P.tk_nonneg (P.act l s)), P.g₀_nonpos]

theorem mal_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ P.mal l s b := by
  unfold mal
  split_ifs
  · exact mul_nonneg P.μ_nonneg (P.tk_nonneg _)
  · simp
  · exact le_rfl

theorem mal_good (l : Bool) (s b : Fin 2) (h : ¬ s = b) : P.mal l s b = 0 := by
  unfold mal
  split_ifs with hb hs
  · exact absurd (hs.trans hb.symm) h
  · simp
  · rfl

theorem pay_act (l : Bool) (s b : Fin 2) : P.pay l s b (P.act l s) = -(-P.wel l s b) + P.mal l s b := by
  unfold pay wel mal wt
  split_ifs <;> ring

theorem best_of_wt {w : ℝ} (hw : 0 < w) (l a : Bool) :
    P.w₀ + w * P.tk a + P.keep l a ≤
      P.w₀ + w * P.tk (if l = true ∧ w * (P.X - P.ρ) ≤ P.V then true else false) +
        P.keep l (if l = true ∧ w * (P.X - P.ρ) ≤ P.V then true else false) := by
  have hρ := P.ρ_lt
  have hV := P.V_nonneg
  cases l
  · rw [ite_eq_right fun h => Bool.false_ne_true h.1]
    cases a
    · exact le_rfl
    · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_life]
      nlinarith [mul_le_mul_of_nonneg_left hρ.le hw.le]
  · by_cases hc : w * (P.X - P.ρ) ≤ P.V
    · rw [ite_eq_left ⟨rfl, hc⟩]
      cases a
      · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_elect]
        nlinarith
      · exact le_rfl
    · rw [ite_eq_right fun h => hc h.2]
      cases a
      · exact le_rfl
      · rw [P.tk_true, P.tk_false, P.keep_true, P.keep_false_elect]
        nlinarith

theorem best (l : Bool) (s b : Fin 2) (a : Bool) : P.pay l s b a ≤ P.pay l s b (P.act l s) := by
  unfold pay
  split_ifs
  · exact P.best_of_wt (P.wt_pos s) l a
  · exact le_rfl

noncomputable abbrev contract : Contract (humans 2) :=
  build Bool (Fin 2) Bool (fun _ => 1) (fun _ => one_pos) (fun s b => s = b) (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, fin2_ne_succ s⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp)
    (fun l s b => -P.wel l s b) (fun l s b => neg_nonneg.2 (P.wel_nonpos l s b))
    (fun l s _ => P.act l s) P.pay P.mal P.mal_nonneg P.mal_good P.pay_act (fun l s b a => P.best l s b a)

noncomputable def ret : Retention P.contract where
  holder := 0
  holder_actor := trivial
  holder_selfish _ := trivial
  gov := {1}
  holder_not_gov := by decide
  elect := true
  life := false
  elect_feasible := Set.mem_univ _
  life_feasible := Set.mem_univ _
  take _ a := P.tk a
  X := P.X
  ρ := P.ρ
  V := P.V
  μ := P.μ
  h := P.h
  w₀ := P.w₀
  g₀ := P.g₀
  μ_nonneg := P.μ_nonneg
  h_nonneg := P.h_nonneg
  V_nonneg := P.V_nonneg
  take_le _ a := P.tk_le a
  can_comply := ⟨true, P.tk_true⟩
  can_grab _ := ⟨false, P.tk_false⟩
  payoff_elect s a := by
    show P.pay true s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
  payoff_life s a := by
    show P.pay false s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [pay, wt, keep, hs]
  malice_elect s := by
    show P.mal true s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [mal, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [mal, hs]
  malice_life s := by
    show P.mal false s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract.bad s 0 from hs)]
      simp [mal, hs]
    · rw [ite_eq_right (show ¬ P.contract.bad s 0 from hs)]
      simp [mal, hs]
  welfare_gov_elect s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel true s 1) = _
    simp [wel]
  welfare_gov_life s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel false s 1) = _
    simp [wel]
  welfare_rest s b h0 h1 := by
    exfalso
    fin_cases b
    · exact h0 rfl
    · exact h1 (Finset.mem_singleton_self _)

theorem ret_χG : P.ret.χG = 1 := by simp [Retention.χG, ret]

theorem ret_states : ∑ s ∈ P.contract.states, P.contract.prob s = 2 := by simp

end RP

noncomputable def A1 : RP where
  w₀ := -4
  g₀ := -1
  X := 1
  ρ := 0
  V := 3
  μ := 1
  h := 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := zero_le_one
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := by norm_num

theorem A1_consistent : A1.contract.Superior true false ∧ A1.contract.Justified true ∧
    ¬ A1.contract.Justified false := by
  have hV : (1 + A1.ret.μ) * (A1.ret.X - A1.ret.ρ) < A1.ret.V := by simp [RP.ret, A1]; norm_num
  have hρX : A1.ret.ρ < A1.ret.X := by simp [RP.ret, A1]
  have hw : A1.contract.chance A1.ret.holder < A1.ret.h * A1.ret.χG := by
    rw [A1.ret_χG]; simp [RP.ret, A1]
  have hp : A1.ret.g₀ - A1.ret.h * A1.ret.ρ ≤ A1.ret.w₀ + A1.ret.ρ + A1.ret.V := by simp [RP.ret, A1]; norm_num
  have hs : A1.contract.Superior true false := A1.ret.elect_superior hV hρX hw hp
  refine ⟨hs, ⟨Set.mem_univ _, fun l _ => ?_⟩, A1.ret.life_not_justified hV hρX hw hp⟩
  cases l
  · exact superior_asymm hs
  · exact superior_irrefl _

noncomputable def A2 : RP where
  w₀ := -10
  g₀ := 0
  X := 1
  ρ := 0
  V := 2
  μ := 1 / 2
  h := 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := by norm_num
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := le_rfl

theorem A2_life_justified : (1 + A2.ret.μ) * (A2.ret.X - A2.ret.ρ) < A2.ret.V ∧
    A2.contract.chance A2.ret.holder < A2.ret.h * A2.ret.χG ∧
    ¬ (A2.ret.g₀ - A2.ret.h * A2.ret.ρ ≤ A2.ret.w₀ + A2.ret.ρ + A2.ret.V) ∧
    A2.contract.Justified false := by
  have hV : (1 + A2.ret.μ) * (A2.ret.X - A2.ret.ρ) < A2.ret.V := by simp [RP.ret, A2]; norm_num
  refine ⟨hV, by rw [A2.ret_χG]; simp [RP.ret, A2], by simp [RP.ret, A2]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A2.ret.life) (l' := A2.ret.elect) _
      (fun s b hb => (A2.ret.same_outside s b hb).symm) (chooser_min (-15 / 2)) ?_
    rw [delta_swap, A2.ret.delta_eq hV, A2.ret_states]
    simp only [Retention.gainK, A2.ret_χG]
    simp [RP.ret, A2]
    norm_num [min_def]

noncomputable def A3 : RP where
  w₀ := -4
  g₀ := -2
  X := 1
  ρ := 0
  V := 3
  μ := 1
  h := 1 / 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := zero_le_one
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := by norm_num

theorem A3_life_justified : (1 + A3.ret.μ) * (A3.ret.X - A3.ret.ρ) < A3.ret.V ∧
    (A3.ret.g₀ - A3.ret.h * A3.ret.ρ ≤ A3.ret.w₀ + A3.ret.ρ + A3.ret.V) ∧
    ¬ (A3.contract.chance A3.ret.holder < A3.ret.h * A3.ret.χG) ∧
    A3.contract.Justified false := by
  have hV : (1 + A3.ret.μ) * (A3.ret.X - A3.ret.ρ) < A3.ret.V := by simp [RP.ret, A3]; norm_num
  refine ⟨hV, by simp [RP.ret, A3]; norm_num, by rw [A3.ret_χG]; simp [RP.ret, A3]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A3.ret.life) (l' := A3.ret.elect) _
      (fun s b hb => (A3.ret.same_outside s b hb).symm) chooser_id ?_
    rw [delta_swap, A3.ret.delta_eq hV, A3.ret.gainK_id, A3.ret_states, A3.ret_χG]
    simp [RP.ret, A3]
    norm_num

noncomputable def A4 : RP where
  w₀ := -2
  g₀ := -3
  X := 1
  ρ := 0
  V := 1 / 2
  μ := 1
  h := 2
  ρ_nonneg := le_rfl
  ρ_lt := one_pos
  V_nonneg := by norm_num
  μ_nonneg := zero_le_one
  h_nonneg := by norm_num
  top := by norm_num
  g₀_nonpos := by norm_num

theorem A4_elect_not_justified : A4.contract.chance A4.ret.holder < A4.ret.h * A4.ret.χG ∧
    (A4.ret.g₀ - A4.ret.h * A4.ret.ρ ≤ A4.ret.w₀ + A4.ret.ρ + A4.ret.V) ∧
    A4.contract.Superior false true ∧ ¬ A4.contract.Justified true := by
  have hV : A4.ret.V < A4.ret.X - A4.ret.ρ := by simp [RP.ret, A4]; norm_num
  have hV0 : 0 < A4.ret.V := by simp [RP.ret, A4]
  have hs : A4.contract.Superior false true := A4.ret.life_superior_of_weak hV hV0
  exact ⟨by rw [A4.ret_χG]; simp [RP.ret, A4], by simp [RP.ret, A4]; norm_num, hs,
    fun hj => hj.2 false (Set.mem_univ _) hs⟩

structure QP (E : Type) [Fintype E] where
  q : Fin 2 → E → ℝ
  q_pos : ∀ k e, 0 < q k e
  q_sym : ∑ e, q 0 e = ∑ e, q 1 e
  w : ℝ
  g : ℝ
  L : ℝ
  H : ℝ
  L_pos : 0 < L
  H_nonneg : 0 ≤ H
  w_nonpos : w ≤ 0
  g_nonpos : g ≤ 0

namespace QP

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E] (Q : QP E)

noncomputable def wel (r : Finset E) (s : Fin 2 × E) (b : Fin 2) : ℝ :=
  if b = 0 then Q.w - (if s.2 ∈ r then Q.L else 0) else Q.g - (if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0)

omit [Nonempty E] in
theorem wel_nonpos (r : Finset E) (s : Fin 2 × E) (b : Fin 2) : Q.wel r s b ≤ 0 := by
  unfold wel
  have := Q.L_pos
  have := Q.H_nonneg
  have := Q.w_nonpos
  have := Q.g_nonpos
  split_ifs <;> linarith

noncomputable abbrev contract : Contract (humans 2) :=
  build (Finset E) (Fin 2 × E) Unit (fun s => Q.q s.1 s.2) (fun s => Q.q_pos s.1 s.2) (fun s b => s.1 = b)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fin2_ne_succ s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary E), rfl⟩, (b + 1, Classical.arbitrary E), fin2_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp [Q.q_sym])
    (fun r s b => -Q.wel r s b) (fun r s b => neg_nonneg.2 (Q.wel_nonpos r s b))
    (fun _ _ _ => ()) (fun r s b _ => Q.wel r s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => rfl) (fun r s b => by simp) (fun _ _ _ _ => le_rfl)

noncomputable def rem : Removal Q.contract E where
  holder := 0
  holder_actor := trivial
  gov := {1}
  holder_not_gov := by decide
  ev s := s.2
  law r := r
  law_feasible _ := Set.mem_univ _
  w := Q.w
  g := Q.g
  L := Q.L
  H := Q.H
  L_pos := Q.L_pos
  H_nonneg := Q.H_nonneg
  welfare_holder r s := by
    show -(-Q.wel r s 0) = _
    simp [wel]
  welfare_gov r s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    have e : Q.contract.welfare r s 1 = Q.g - if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0 := by
      show -(-Q.wel r s 1) = _
      simp [wel]
    rw [e]
    split_ifs <;> rfl
  welfare_rest r r' s b h0 h1 := by
    exfalso
    fin_cases b
    · exact h0 rfl
    · exact h1 (Finset.mem_singleton_self _)

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (r : Finset E) :
    Q.contract.value T φ r = ∑ s : Fin 2 × E, ∑ b : Fin 2, Q.q s.1 s.2 * φ (Q.wel r s b) := by
  simp [Contract.value, upto_humans]

end QP

noncomputable def q1 (k : Fin 2) (e : Bool) : ℝ := if k = 0 then (if e then 9 else 1) else (if e then 1 else 9)

noncomputable def R1 : QP Bool where
  q := q1
  q_pos k e := by unfold q1; split_ifs <;> norm_num
  q_sym := by simp [q1]; norm_num
  w := 0
  g := -1
  L := 1
  H := 3
  L_pos := one_pos
  H_nonneg := by norm_num
  w_nonpos := le_rfl
  g_nonpos := by norm_num

theorem R1_wel_sum (r : Finset Bool) :
    ∑ s : Fin 2 × Bool, ∑ b : Fin 2, R1.q s.1 s.2 * R1.wel r s b =
      -20 - (if true ∈ r then 10 else 27) - (if false ∈ r then 10 else 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, QP.wel, R1, q1]
  by_cases ht : true ∈ r <;> by_cases hf : false ∈ r <;> simp [ht, hf] <;> norm_num

theorem R1_pB : R1.rem.pB true = 9 := by
  unfold Removal.pB
  rw [Finset.sum_filter]
  simp [QP.rem, R1, q1, Fintype.sum_prod_type]

theorem R1_pG : R1.rem.pG true = 1 := by
  unfold Removal.pG
  rw [Finset.sum_filter]
  simp [QP.rem, R1, q1, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem R1_χG : R1.rem.χG = 1 := by simp [Removal.χG, QP.rem]

theorem R1_consistent : R1.rem.net true = 17 ∧ R1.rem.g ≤ R1.rem.w - R1.rem.L ∧
    ¬ R1.contract.Justified (∅ : Finset Bool) ∧
    (∀ r : Finset Bool, R1.contract.Justified r → true ∈ r) ∧ R1.contract.Justified ({true} : Finset Bool) := by
  have h17 : R1.rem.net true = 17 := by
    rw [Removal.net_eq, R1_pB, R1_pG, R1_χG]
    simp [QP.rem, R1]
    norm_num
  have hnet : 0 < R1.rem.net true := by rw [h17]; norm_num
  have hprog : R1.rem.g ≤ R1.rem.w - R1.rem.L := by simp [QP.rem, R1]
  refine ⟨h17, hprog, R1.rem.keep_not_justified hprog hnet,
    fun r hj => R1.rem.justified_removes hprog hj hnet, Set.mem_univ _, fun r _ => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact superior_irrefl _
  · apply not_superior_of_lt chooser_id
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq, id, R1_wel_sum]
    by_cases ht : true ∈ r <;> by_cases hf : false ∈ r
    · simp [ht, hf]; norm_num
    · exact absurd (by ext x; cases x <;> simp [ht, hf]) hr
    · simp [ht, hf]; norm_num
    · simp [ht, hf]; norm_num

noncomputable def R2 : QP Unit where
  q _ _ := 1
  q_pos _ _ := one_pos
  q_sym := rfl
  w := 0
  g := -1
  L := 1
  H := 0
  L_pos := one_pos
  H_nonneg := le_rfl
  w_nonpos := le_rfl
  g_nonpos := by norm_num

theorem R2_keep_justified : R2.rem.g ≤ R2.rem.w - R2.rem.L ∧ R2.contract.Justified (∅ : Finset Unit) := by
  refine ⟨by simp [QP.rem, R2], Set.mem_univ _, fun r _ => ?_⟩
  exact Contract.not_superior_of_le fun s b => R2.rem.harmless_le rfl r s b

noncomputable def R3 : QP Unit where
  q _ _ := 1
  q_pos _ _ := one_pos
  q_sym := rfl
  w := -5
  g := 0
  L := 1
  H := 3
  L_pos := one_pos
  H_nonneg := by norm_num
  w_nonpos := by norm_num
  g_nonpos := le_rfl

theorem R3_keep_justified : R3.rem.net () = 1 ∧ ¬ (R3.rem.g ≤ R3.rem.w - R3.rem.L) ∧
    R3.contract.Justified (∅ : Finset Unit) := by
  have hB : R3.rem.pB () = 1 := by
    unfold Removal.pB
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem, R3]
  have hG : R3.rem.pG () = 1 := by
    unfold Removal.pG
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem, R3]
  have hχ : R3.rem.χG = 1 := by simp [Removal.χG, QP.rem]
  have hnet : R3.rem.net () = 1 := by
    rw [Removal.net_eq, hB, hG, hχ]
    simp [QP.rem, R3]
    norm_num
  refine ⟨hnet, by norm_num [QP.rem, R3], Set.mem_univ _, fun r _ => ?_⟩
  rcases Finset.eq_empty_or_nonempty r with h | ⟨u, hu⟩
  · subst h
    exact superior_irrefl _
  · have hr : r = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst hr
    apply not_superior_of_lt (chooser_min (-5))
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, QP.wel, R3]
    norm_num [min_def]

namespace RP

variable (P : RP)

noncomputable def wt3 (s : Fin 3) : ℝ := 1 + if s = 0 then P.μ else 0

noncomputable def act3 (l : Bool) (s : Fin 3) : Bool :=
  if l = true ∧ P.wt3 s * (P.X - P.ρ) ≤ P.V then true else false

noncomputable def wel3 (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then P.w₀ + P.tk (P.act3 l s) + P.keep l (P.act3 l s)
  else if b = 1 then P.g₀ - P.h * P.tk (P.act3 l s) else 0

noncomputable def pay3 (l : Bool) (s b : Fin 3) (a : Bool) : ℝ :=
  if b = 0 then P.w₀ + P.wt3 s * P.tk a + P.keep l a else P.wel3 l s b

noncomputable def mal3 (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then (if s = 0 then P.μ else 0) * P.tk (P.act3 l s) else 0

theorem wt3_pos (s : Fin 3) : 0 < P.wt3 s := by
  unfold wt3; split_ifs <;> linarith [P.μ_nonneg]

theorem act3_life (s : Fin 3) : P.act3 false s = false := by simp [act3]

theorem act3_elect_pos {s : Fin 3} (hc : P.wt3 s * (P.X - P.ρ) ≤ P.V) : P.act3 true s = true := by
  simp [act3, hc]

theorem act3_elect_neg {s : Fin 3} (hc : ¬ P.wt3 s * (P.X - P.ρ) ≤ P.V) : P.act3 true s = false := by
  simp [act3, hc]

theorem wel3_nonpos (l : Bool) (s b : Fin 3) : P.wel3 l s b ≤ 0 := by
  unfold wel3
  split_ifs
  · linarith [P.tk_le (P.act3 l s), P.keep_le l (P.act3 l s), P.top]
  · nlinarith [mul_nonneg P.h_nonneg (P.tk_nonneg (P.act3 l s)), P.g₀_nonpos]
  · exact le_rfl

theorem mal3_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ P.mal3 l s b := by
  unfold mal3
  split_ifs
  · exact mul_nonneg P.μ_nonneg (P.tk_nonneg _)
  · simp
  · exact le_rfl

theorem mal3_good (l : Bool) (s b : Fin 3) (h : ¬ Worlds.oneBad 3 s b) : P.mal3 l s b = 0 := by
  unfold mal3
  split_ifs with hb hs
  · exact absurd (hb.trans hs.symm) h
  · simp
  · rfl

theorem pay3_act (l : Bool) (s b : Fin 3) : P.pay3 l s b (P.act3 l s) = -(-P.wel3 l s b) + P.mal3 l s b := by
  unfold pay3 wel3 mal3 wt3
  split_ifs <;> ring

theorem best3 (l : Bool) (s b : Fin 3) (a : Bool) : P.pay3 l s b a ≤ P.pay3 l s b (P.act3 l s) := by
  unfold pay3
  split_ifs
  · exact P.best_of_wt (P.wt3_pos s) l a
  · exact le_rfl

noncomputable abbrev contract3 : Contract (humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Bool Bool (fun l s b => -P.wel3 l s b)
    (fun l s b => neg_nonneg.2 (P.wel3_nonpos l s b)) (fun l s _ => P.act3 l s) P.pay3 P.mal3 P.mal3_nonneg
    P.mal3_good P.pay3_act (fun l s b a => P.best3 l s b a)

theorem badMinority3 : BadMinority P.contract3 :=
  BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

noncomputable def ret3 : Retention P.contract3 where
  holder := 0
  holder_actor := trivial
  holder_selfish _ := trivial
  gov := {1}
  holder_not_gov := by decide
  elect := true
  life := false
  elect_feasible := Set.mem_univ _
  life_feasible := Set.mem_univ _
  take _ a := P.tk a
  X := P.X
  ρ := P.ρ
  V := P.V
  μ := P.μ
  h := P.h
  w₀ := P.w₀
  g₀ := P.g₀
  μ_nonneg := P.μ_nonneg
  h_nonneg := P.h_nonneg
  V_nonneg := P.V_nonneg
  take_le _ a := P.tk_le a
  can_comply := ⟨true, P.tk_true⟩
  can_grab _ := ⟨false, P.tk_false⟩
  payoff_elect s a := by
    show P.pay3 true s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [pay3, wt3, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [pay3, wt3, keep, hs]
  payoff_life s a := by
    show P.pay3 false s 0 a = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [pay3, wt3, keep, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [pay3, wt3, keep, hs]
  malice_elect s := by
    show P.mal3 true s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [mal3, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [mal3, hs]
  malice_life s := by
    show P.mal3 false s 0 = _
    by_cases hs : s = 0
    · rw [ite_eq_left (show P.contract3.bad s 0 from hs.symm)]
      simp [mal3, hs]
    · rw [ite_eq_right (show ¬ P.contract3.bad s 0 from fun h => hs h.symm)]
      simp [mal3, hs]
  welfare_gov_elect s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel3 true s 1) = _
    simp [wel3]
  welfare_gov_life s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show -(-P.wel3 false s 1) = _
    simp [wel3]
  welfare_rest s b h0 h1 := by
    fin_cases b
    · exact absurd rfl h0
    · exact absurd (Finset.mem_singleton_self _) h1
    · show -(-P.wel3 true s 2) = -(-P.wel3 false s 2)
      simp [wel3]

theorem ret3_χG : P.ret3.χG = 1 := by simp [Retention.χG, ret3]

theorem ret3_states : ∑ s ∈ P.contract3.states, P.contract3.prob s = 3 := by simp

end RP

theorem A1_consistent3 : BadMinority A1.contract3 ∧ A1.contract3.Superior true false ∧
    A1.contract3.Justified true ∧ ¬ A1.contract3.Justified false := by
  have hV : (1 + A1.ret3.μ) * (A1.ret3.X - A1.ret3.ρ) < A1.ret3.V := by simp [RP.ret3, A1]; norm_num
  have hρX : A1.ret3.ρ < A1.ret3.X := by simp [RP.ret3, A1]
  have hw : A1.contract3.chance A1.ret3.holder < A1.ret3.h * A1.ret3.χG := by
    rw [A1.ret3_χG]; simp [RP.ret3, A1]
  have hp : A1.ret3.g₀ - A1.ret3.h * A1.ret3.ρ ≤ A1.ret3.w₀ + A1.ret3.ρ + A1.ret3.V := by
    simp [RP.ret3, A1]; norm_num
  have hs : A1.contract3.Superior true false := A1.ret3.elect_superior hV hρX hw hp
  refine ⟨A1.badMinority3, hs, ⟨Set.mem_univ _, fun l _ => ?_⟩, A1.ret3.life_not_justified hV hρX hw hp⟩
  cases l
  · exact superior_asymm hs
  · exact superior_irrefl _

theorem A2_life_justified3 : BadMinority A2.contract3 ∧
    (1 + A2.ret3.μ) * (A2.ret3.X - A2.ret3.ρ) < A2.ret3.V ∧
    A2.contract3.chance A2.ret3.holder < A2.ret3.h * A2.ret3.χG ∧
    ¬ (A2.ret3.g₀ - A2.ret3.h * A2.ret3.ρ ≤ A2.ret3.w₀ + A2.ret3.ρ + A2.ret3.V) ∧
    A2.contract3.Justified false := by
  have hV : (1 + A2.ret3.μ) * (A2.ret3.X - A2.ret3.ρ) < A2.ret3.V := by simp [RP.ret3, A2]; norm_num
  refine ⟨A2.badMinority3, hV, by rw [A2.ret3_χG]; simp [RP.ret3, A2], by simp [RP.ret3, A2]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A2.ret3.life) (l' := A2.ret3.elect) _
      (fun s b hb => (A2.ret3.same_outside s b hb).symm) (chooser_min (-15 / 2)) ?_
    rw [delta_swap, A2.ret3.delta_eq hV, A2.ret3_states]
    simp only [Retention.gainK, A2.ret3_χG]
    simp [RP.ret3, A2]
    norm_num [min_def]

theorem A3_life_justified3 : BadMinority A3.contract3 ∧
    (1 + A3.ret3.μ) * (A3.ret3.X - A3.ret3.ρ) < A3.ret3.V ∧
    (A3.ret3.g₀ - A3.ret3.h * A3.ret3.ρ ≤ A3.ret3.w₀ + A3.ret3.ρ + A3.ret3.V) ∧
    ¬ (A3.contract3.chance A3.ret3.holder < A3.ret3.h * A3.ret3.χG) ∧
    A3.contract3.Justified false := by
  have hV : (1 + A3.ret3.μ) * (A3.ret3.X - A3.ret3.ρ) < A3.ret3.V := by simp [RP.ret3, A3]; norm_num
  refine ⟨A3.badMinority3, hV, by simp [RP.ret3, A3]; norm_num, by rw [A3.ret3_χG]; simp [RP.ret3, A3]; norm_num,
    Set.mem_univ _, fun l _ => ?_⟩
  cases l
  · exact superior_irrefl _
  · refine not_superior_of_delta (l := A3.ret3.life) (l' := A3.ret3.elect) _
      (fun s b hb => (A3.ret3.same_outside s b hb).symm) chooser_id ?_
    rw [delta_swap, A3.ret3.delta_eq hV, A3.ret3.gainK_id, A3.ret3_states, A3.ret3_χG]
    simp [RP.ret3, A3]
    norm_num

theorem A4_elect_not_justified3 : BadMinority A4.contract3 ∧
    A4.contract3.chance A4.ret3.holder < A4.ret3.h * A4.ret3.χG ∧
    (A4.ret3.g₀ - A4.ret3.h * A4.ret3.ρ ≤ A4.ret3.w₀ + A4.ret3.ρ + A4.ret3.V) ∧
    A4.contract3.Superior false true ∧ ¬ A4.contract3.Justified true := by
  have hV : A4.ret3.V < A4.ret3.X - A4.ret3.ρ := by simp [RP.ret3, A4]; norm_num
  have hV0 : 0 < A4.ret3.V := by simp [RP.ret3, A4]
  have hs : A4.contract3.Superior false true := A4.ret3.life_superior_of_weak hV hV0
  exact ⟨A4.badMinority3, by rw [A4.ret3_χG]; simp [RP.ret3, A4], by simp [RP.ret3, A4]; norm_num, hs,
    fun hj => hj.2 false (Set.mem_univ _) hs⟩

namespace QP

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E] (Q : QP E)

noncomputable def q3 (k : Fin 3) (e : E) : ℝ := if k = 0 then Q.q 0 e else Q.q 1 e

omit [Nonempty E] [DecidableEq E] in
theorem q3_pos (k : Fin 3) (e : E) : 0 < Q.q3 k e := by
  unfold q3; split_ifs <;> exact Q.q_pos _ e

noncomputable def wel3 (r : Finset E) (s : Fin 3 × E) (b : Fin 3) : ℝ :=
  if b = 0 then Q.w - (if s.2 ∈ r then Q.L else 0)
  else if b = 1 then Q.g - (if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0) else 0

omit [Nonempty E] in
theorem wel3_nonpos (r : Finset E) (s : Fin 3 × E) (b : Fin 3) : Q.wel3 r s b ≤ 0 := by
  unfold wel3
  have := Q.L_pos
  have := Q.H_nonneg
  have := Q.w_nonpos
  have := Q.g_nonpos
  split_ifs <;> linarith

noncomputable abbrev contract3 : Contract (humans 3) :=
  build (Finset E) (Fin 3 × E) Unit (fun s => Q.q3 s.1 s.2) (fun s => Q.q3_pos s.1 s.2) (fun s b => s.1 = b)
    (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, fun h => Worlds.fin3_succ_ne s.1 h.symm⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary E), rfl⟩, (b + 1, Classical.arbitrary E), Worlds.fin3_succ_ne b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
      fin_cases b <;> fin_cases b' <;> simp [q3, Q.q_sym])
    (fun r s b => -Q.wel3 r s b) (fun r s b => neg_nonneg.2 (Q.wel3_nonpos r s b))
    (fun _ _ _ => ()) (fun r s b _ => Q.wel3 r s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => rfl) (fun r s b => by simp) (fun _ _ _ _ => le_rfl)

theorem badMinority3 : BadMinority Q.contract3 :=
  BadMinority.of_unique Worlds.build_equalBadChance (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h.symm⟩

noncomputable def rem3 : Removal Q.contract3 E where
  holder := 0
  holder_actor := trivial
  gov := {1}
  holder_not_gov := by decide
  ev s := s.2
  law r := r
  law_feasible _ := Set.mem_univ _
  w := Q.w
  g := Q.g
  L := Q.L
  H := Q.H
  L_pos := Q.L_pos
  H_nonneg := Q.H_nonneg
  welfare_holder r s := by
    show -(-Q.wel3 r s 0) = _
    simp [wel3]
  welfare_gov r s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    have e : Q.contract3.welfare r s 1 = Q.g - if s.1 = 0 ∧ s.2 ∉ r then Q.H else 0 := by
      show -(-Q.wel3 r s 1) = _
      simp [wel3]
    rw [e]
    split_ifs <;> rfl
  welfare_rest r r' s b h0 h1 := by
    fin_cases b
    · exact absurd rfl h0
    · exact absurd (Finset.mem_singleton_self _) h1
    · show -(-Q.wel3 r s 2) = -(-Q.wel3 r' s 2)
      simp [wel3]

theorem value_eq3 (T : ℕ) (φ : ℝ → ℝ) (r : Finset E) :
    Q.contract3.value T φ r = ∑ s : Fin 3 × E, ∑ b : Fin 3, Q.q3 s.1 s.2 * φ (Q.wel3 r s b) := by
  simp [Contract.value, upto_humans]

end QP

theorem R1_wel_sum3 (r : Finset Bool) :
    ∑ s : Fin 3 × Bool, ∑ b : Fin 3, R1.q3 s.1 s.2 * R1.wel3 r s b =
      -30 - (if true ∈ r then 11 else 27) - (if false ∈ r then 19 else 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, QP.wel3, QP.q3, R1, q1]
  by_cases ht : true ∈ r <;> by_cases hf : false ∈ r <;> simp [ht, hf] <;> norm_num

theorem R1_pB3 : R1.rem3.pB true = 9 := by
  unfold Removal.pB
  rw [Finset.sum_filter]
  simp [QP.rem3, QP.q3, R1, q1, Fintype.sum_prod_type]

theorem R1_pG3 : R1.rem3.pG true = 2 := by
  unfold Removal.pG
  rw [Finset.sum_filter]
  simp [QP.rem3, QP.q3, R1, q1, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num

theorem R1_χG3 : R1.rem3.χG = 1 := by simp [Removal.χG, QP.rem3]

theorem R1_consistent3 : BadMinority R1.contract3 ∧ R1.rem3.net true = 16 ∧ R1.rem3.g ≤ R1.rem3.w - R1.rem3.L ∧
    ¬ R1.contract3.Justified (∅ : Finset Bool) ∧
    (∀ r : Finset Bool, R1.contract3.Justified r → true ∈ r) ∧ R1.contract3.Justified ({true} : Finset Bool) := by
  have h16 : R1.rem3.net true = 16 := by
    rw [Removal.net_eq, R1_pB3, R1_pG3, R1_χG3]
    simp [QP.rem3, R1]
    norm_num
  have hnet : 0 < R1.rem3.net true := by rw [h16]; norm_num
  have hprog : R1.rem3.g ≤ R1.rem3.w - R1.rem3.L := by simp [QP.rem3, R1]
  refine ⟨R1.badMinority3, h16, hprog, R1.rem3.keep_not_justified hprog hnet,
    fun r hj => R1.rem3.justified_removes hprog hj hnet, Set.mem_univ _, fun r _ => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact superior_irrefl _
  · apply not_superior_of_lt chooser_id
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq3, id, R1_wel_sum3]
    by_cases ht : true ∈ r <;> by_cases hf : false ∈ r
    · simp [ht, hf]; norm_num
    · exact absurd (by ext x; cases x <;> simp [ht, hf]) hr
    · simp [ht, hf]; norm_num
    · simp [ht, hf]; norm_num

theorem R2_keep_justified3 : BadMinority R2.contract3 ∧ R2.rem3.g ≤ R2.rem3.w - R2.rem3.L ∧
    R2.contract3.Justified (∅ : Finset Unit) := by
  refine ⟨R2.badMinority3, by simp [QP.rem3, R2], Set.mem_univ _, fun r _ => ?_⟩
  exact Contract.not_superior_of_le fun s b => R2.rem3.harmless_le rfl r s b

noncomputable def R3h : QP Unit where
  q _ _ := 1
  q_pos _ _ := one_pos
  q_sym := rfl
  w := -5
  g := 0
  L := 1
  H := 4
  L_pos := one_pos
  H_nonneg := by norm_num
  w_nonpos := by norm_num
  g_nonpos := le_rfl

theorem R3_keep_justified3 : BadMinority R3h.contract3 ∧ R3h.rem3.net () = 1 ∧
    ¬ (R3h.rem3.g ≤ R3h.rem3.w - R3h.rem3.L) ∧ R3h.contract3.Justified (∅ : Finset Unit) := by
  have hB : R3h.rem3.pB () = 1 := by
    unfold Removal.pB
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem3, QP.q3, R3h]
  have hG : R3h.rem3.pG () = 2 := by
    unfold Removal.pG
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.univ_unit, Finset.sum_singleton]
    simp [QP.rem3, QP.q3, R3h]
    norm_num
  have hχ : R3h.rem3.χG = 1 := by simp [Removal.χG, QP.rem3]
  have hnet : R3h.rem3.net () = 1 := by
    rw [Removal.net_eq, hB, hG, hχ]
    simp [QP.rem3, R3h]
    norm_num
  refine ⟨R3h.badMinority3, hnet, by norm_num [QP.rem3, R3h], Set.mem_univ _, fun r _ => ?_⟩
  rcases Finset.eq_empty_or_nonempty r with h | ⟨u, hu⟩
  · subst h
    exact superior_irrefl _
  · have hr : r = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst hr
    apply not_superior_of_lt (chooser_min (-5))
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [QP.value_eq3]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, QP.wel3, QP.q3, R3h]
    norm_num [min_def]

end Models

end Lex.Accountability
