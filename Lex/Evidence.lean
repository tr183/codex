import Lex.Criminal
import Lex.Speech
import Lex.Courts

open Finset

namespace Lex.Evidence

open Contract (superior_irrefl superior_asymm)
open DueProcess (Verdicts)

variable {W : World} {C : Contract W}

open Classical in

structure CivilTrial (C : Contract W) (E : Type) [DecidableEq E] where

  ev : C.State → E

  valid : C.State → Prop
  claimant : W.Being
  defendant : W.Being
  claimant_ne_defendant : claimant ≠ defendant

  law : Finset E → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  wC : ℝ
  lossC : ℝ
  wD : ℝ
  lossD : ℝ
  lossC_pos : 0 < lossC
  lossD_pos : 0 < lossD
  welfare_claimant : ∀ r s, C.welfare (law r) s claimant = wC - if valid s ∧ ev s ∉ r then lossC else 0
  welfare_defendant : ∀ r s, C.welfare (law r) s defendant = wD - if ¬ valid s ∧ ev s ∈ r then lossD else 0
  welfare_other : ∀ r s b, b ≠ claimant → b ≠ defendant → C.welfare (law r) s b = C.welfare (law ∅) s b

namespace CivilTrial

variable {E : Type} [DecidableEq E] (T : CivilTrial C E)

open Classical in

noncomputable def pV (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ T.valid s then C.prob s else 0

open Classical in

noncomputable def pN (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ ¬ T.valid s then C.prob s else 0

theorem pV_nonneg (e : E) : 0 ≤ T.pV e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem pN_nonneg (e : E) : 0 ≤ T.pN e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

noncomputable def cost₁ (φ : ℝ → ℝ) : ℝ := C.chance T.defendant * (φ T.wD - φ (T.wD - T.lossD))

noncomputable def cost₂ (φ : ℝ → ℝ) : ℝ := C.chance T.claimant * (φ T.wC - φ (T.wC - T.lossC))

noncomputable def net (φ : ℝ → ℝ) (e : E) : ℝ := T.cost₂ φ * T.pV e - T.cost₁ φ * T.pN e

noncomputable def gain (φ : ℝ → ℝ) (r : Finset E) : ℝ := ∑ e ∈ r, T.net φ e

noncomputable def thr [Fintype E] (φ : ℝ → ℝ) : Finset E := univ.filter fun e => 0 < T.net φ e

noncomputable def post (e : E) : ℝ := T.pV e / (T.pV e + T.pN e)

noncomputable def tOf (φ : ℝ → ℝ) : ℝ := T.cost₁ φ / (T.cost₁ φ + T.cost₂ φ)

theorem value_eq (φ : ℝ → ℝ) {n : ℕ} (hC : W.gen T.claimant ≤ n) (hD : W.gen T.defendant ≤ n)
    (r : Finset E) : C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r := by
  refine DueProcess.verdict_value_eq T.ev T.valid T.law T.claimant_ne_defendant T.welfare_other φ (T.cost₁ φ)
    (T.cost₂ φ) (fun r s => ?_) hC hD r
  simp only [T.welfare_claimant, T.welfare_defendant]
  by_cases he : T.ev s ∈ r <;> by_cases hv : T.valid s <;> simp [he, hv, cost₁, cost₂] <;> ring

theorem value_eq_max (φ : ℝ → ℝ) (n : ℕ) (hn : max (W.gen T.claimant) (W.gen T.defendant) ≤ n) (r : Finset E) :
    C.value n φ (T.law r) = C.value n φ (T.law ∅) + ∑ e ∈ r, T.net φ e :=
  T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r

theorem eventually_value_eq (φ : ℝ → ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ r, C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r :=
  Filter.eventually_atTop.2 ⟨_, T.value_eq_max φ⟩

theorem eventually_le_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      T.gain φ r' ≤ T.gain φ r :=
  DueProcess.gain_eventually_le_iff T.value_eq_max φ r r'

theorem eventually_lt_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') < C.value n φ (T.law r)) ↔ T.gain φ r' < T.gain φ r :=
  DueProcess.gain_eventually_lt_iff T.value_eq_max φ r r'

theorem superior_iff (r r' : Finset E) :
    C.Superior (T.law r) (T.law r') ↔
      (∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r) ∧ ∃ φ, Chooser φ ∧ T.gain φ r' < T.gain φ r :=
  DueProcess.gain_superior_iff T.value_eq_max r r'

theorem best [Fintype E] (φ : ℝ → ℝ) (r : Finset E) : T.gain φ r ≤ T.gain φ (T.thr φ) :=
  DueProcess.sum_le_sum_pos _ r

theorem strictly_worse [Fintype E] (φ : ℝ → ℝ) (r : Finset E)
    (h : (∃ e ∈ r, T.net φ e < 0) ∨ ∃ e, e ∉ r ∧ 0 < T.net φ e) : T.gain φ r < T.gain φ (T.thr φ) :=
  DueProcess.sum_lt_sum_pos _ r h

theorem threshold_justified [Fintype E] (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hties : ∀ e, T.net φ e ≠ 0) : C.Justified (T.law (T.thr φ)) :=
  DueProcess.gain_threshold_justified T.value_eq_max hall hφ (T.law_feasible _) hties

theorem lossD_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wD - φ (T.wD - T.lossD) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.lossD_pos]))

theorem lossC_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wC - φ (T.wC - T.lossC) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.lossC_pos]))

theorem cost₁_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ T.cost₁ φ :=
  mul_nonneg (C.chance_pos _).le (T.lossD_nonneg hφ)

theorem cost₂_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ T.cost₂ φ :=
  mul_nonneg (C.chance_pos _).le (T.lossC_nonneg hφ)

theorem cost₁_id : T.cost₁ id = C.chance T.defendant * T.lossD := by
  simp only [cost₁, id]
  ring

theorem cost₂_id : T.cost₂ id = C.chance T.claimant * T.lossC := by
  simp only [cost₂, id]
  ring

theorem cost₁_id_pos : 0 < T.cost₁ id := by
  rw [cost₁_id]
  exact mul_pos (C.chance_pos _) T.lossD_pos

theorem cost₂_id_pos : 0 < T.cost₂ id := by
  rw [cost₂_id]
  exact mul_pos (C.chance_pos _) T.lossC_pos

structure Symmetric (T : CivilTrial C E) : Prop where
  chance_eq : C.chance T.claimant = C.chance T.defendant
  w_eq : T.wC = T.wD
  loss_eq : T.lossC = T.lossD

theorem Symmetric.cost_eq {T : CivilTrial C E} (h : T.Symmetric) (φ : ℝ → ℝ) : T.cost₂ φ = T.cost₁ φ := by
  simp only [cost₁, cost₂, h.chance_eq, h.w_eq, h.loss_eq]

theorem Symmetric.net_eq {T : CivilTrial C E} (h : T.Symmetric) (φ : ℝ → ℝ) (e : E) :
    T.net φ e = T.cost₁ φ * (T.pV e - T.pN e) := by
  rw [net, h.cost_eq]
  ring

noncomputable def prep [Fintype E] : Finset E := univ.filter fun e => T.pN e < T.pV e

theorem mem_prep [Fintype E] {e : E} : e ∈ T.prep ↔ T.pN e < T.pV e := by
  simp [prep]

theorem mem_prep_iff_post [Fintype E] {e : E} (hp : 0 < T.pV e + T.pN e) : e ∈ T.prep ↔ 1 / 2 < T.post e := by
  rw [mem_prep, post, lt_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem Symmetric.tOf_eq {T : CivilTrial C E} (h : T.Symmetric) {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) :
    T.tOf φ = 1 / 2 := by
  rw [tOf, h.cost_eq φ, div_eq_iff (by linarith)]
  ring

theorem prep_best [Fintype E] (hS : T.Symmetric) {φ : ℝ → ℝ} (hφ : Chooser φ) (r : Finset E) :
    T.gain φ r ≤ T.gain φ T.prep := by
  refine (DueProcess.optimal_iff (T.net φ) T.prep).2 ⟨fun e he => ?_, fun e he => ?_⟩ r
  · rw [hS.net_eq] at he
    rw [mem_prep]
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (T.cost₁_nonneg hφ) (by linarith [not_lt.1 h] :
      T.pV e - T.pN e ≤ 0)
    linarith
  · rw [hS.net_eq] at he
    rw [mem_prep]
    intro h
    have := mul_nonneg (T.cost₁_nonneg hφ) (by linarith : 0 ≤ T.pV e - T.pN e)
    linarith

theorem prep_eq_thr_id [Fintype E] (hS : T.Symmetric) : T.prep = T.thr id := by
  ext e
  simp only [prep, thr, mem_filter, mem_univ, true_and, hS.net_eq]
  constructor
  · intro h
    exact mul_pos T.cost₁_id_pos (by linarith)
  · intro h
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos T.cost₁_id_pos.le (by linarith [not_lt.1 h'] :
      T.pV e - T.pN e ≤ 0)
    linarith

theorem prep_superior [Fintype E] (hS : T.Symmetric) {r : Finset E} {e : E} (he : T.pV e ≠ T.pN e)
    (hd : ¬ (e ∈ r ↔ e ∈ T.prep)) : C.Superior (T.law T.prep) (T.law r) := by
  refine (T.superior_iff _ _).2 ⟨fun φ hφ => T.prep_best hS hφ r, id, chooser_id, ?_⟩
  rw [T.prep_eq_thr_id hS]
  apply T.strictly_worse
  by_cases her : e ∈ r
  · left
    refine ⟨e, her, ?_⟩
    have hn : e ∉ T.prep := fun h => hd ⟨fun _ => h, fun _ => her⟩
    rw [mem_prep] at hn
    have hlt : T.pV e < T.pN e := lt_of_le_of_ne (not_lt.1 hn) he
    rw [hS.net_eq]
    exact mul_neg_of_pos_of_neg T.cost₁_id_pos (by linarith)
  · right
    refine ⟨e, her, ?_⟩
    have hm : e ∈ T.prep := by
      by_contra h
      exact hd ⟨fun h' => absurd h' her, fun h' => absurd h' h⟩
    rw [mem_prep] at hm
    rw [hS.net_eq]
    exact mul_pos T.cost₁_id_pos (by linarith)

theorem justified_iff_prep [Fintype E] (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) (hS : T.Symmetric)
    (r : Finset E) : C.Justified (T.law r) ↔ ∀ e, T.pV e ≠ T.pN e → (e ∈ r ↔ e ∈ T.prep) := by
  constructor
  · intro hj e he
    by_contra hd
    exact hj.2 _ (T.law_feasible _) (T.prep_superior hS he hd)
  · intro hagree
    refine ⟨T.law_feasible r, fun l hl hsup => ?_⟩
    obtain ⟨r', rfl⟩ := hall l hl
    obtain ⟨-, φ, hφ, hlt⟩ := (T.superior_iff _ _).1 hsup
    have hopt : T.gain φ r' ≤ T.gain φ r := by
      refine (DueProcess.optimal_iff (T.net φ) r).2 ⟨fun e he => ?_, fun e he => ?_⟩ r'
      · rw [hS.net_eq] at he
        have hpos : T.pN e < T.pV e := by
          by_contra h
          have := mul_nonpos_of_nonneg_of_nonpos (T.cost₁_nonneg hφ) (by linarith [not_lt.1 h] :
            T.pV e - T.pN e ≤ 0)
          linarith
        exact (hagree e hpos.ne').2 (T.mem_prep.2 hpos)
      · rw [hS.net_eq] at he
        have hneg : T.pV e < T.pN e := by
          by_contra h
          have := mul_nonneg (T.cost₁_nonneg hφ) (by linarith [not_lt.1 h] : 0 ≤ T.pV e - T.pN e)
          linarith
        intro her
        have := T.mem_prep.1 ((hagree e hneg.ne).1 her)
        linarith
    linarith

theorem tOf_id_eq : T.tOf id = C.chance T.defendant * T.lossD /
    (C.chance T.defendant * T.lossD + C.chance T.claimant * T.lossC) := by
  rw [tOf, cost₁_id, cost₂_id]

theorem tOf_id_ratio (hχ : C.chance T.claimant = C.chance T.defendant) {k : ℝ} (hk : T.lossD = k * T.lossC) :
    T.tOf id = k / (k + 1) := by
  have hL := T.lossC_pos
  have hk0 : 0 < k := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hL.le
    linarith [T.lossD_pos]
  have hc := C.chance_pos T.defendant
  rw [tOf_id_eq, hk, hχ, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem clear_and_convincing (hχ : C.chance T.claimant = C.chance T.defendant) (hk : T.lossD = 3 * T.lossC) :
    T.tOf id = 3 / 4 := by
  rw [T.tOf_id_ratio hχ hk]
  norm_num

structure DefSevere (T : CivilTrial C E) : Prop where
  start : T.wD ≤ T.wC
  finish : T.wD - T.lossD ≤ T.wC - T.lossC

structure ClaimSevere (T : CivilTrial C E) : Prop where
  start : T.wC ≤ T.wD
  finish : T.wC - T.lossC ≤ T.wD - T.lossD

theorem net_compare (φ : ℝ → ℝ) (e : E) :
    T.lossD * T.net φ e - (φ T.wD - φ (T.wD - T.lossD)) * T.net id e =
      C.chance T.claimant * T.pV e *
        (T.lossD * (φ T.wC - φ (T.wC - T.lossC)) - T.lossC * (φ T.wD - φ (T.wD - T.lossD))) := by
  simp only [net, cost₁, cost₂, id]
  ring

theorem defSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.DefSevere) (e : E) :
    T.lossD * T.net φ e ≤ (φ T.wD - φ (T.wD - T.lossD)) * T.net id e := by
  have hch := DueProcess.chord_le hφ T.lossD_pos T.lossC_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.claimant * T.pV e := mul_nonneg (C.chance_pos _).le (T.pV_nonneg e)
  have := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith : T.lossD * (φ T.wC - φ (T.wC - T.lossC)) -
    T.lossC * (φ T.wD - φ (T.wD - T.lossD)) ≤ 0)
  linarith [T.net_compare φ e]

theorem claimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.ClaimSevere) (e : E) :
    (φ T.wD - φ (T.wD - T.lossD)) * T.net id e ≤ T.lossD * T.net φ e := by
  have hch := DueProcess.chord_le hφ T.lossC_pos T.lossD_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.claimant * T.pV e := mul_nonneg (C.chance_pos _).le (T.pV_nonneg e)
  have := mul_nonneg h0 (by linarith : 0 ≤ T.lossD * (φ T.wC - φ (T.wC - T.lossC)) -
    T.lossC * (φ T.wD - φ (T.wD - T.lossD)))
  linarith [T.net_compare φ e]

theorem defSevere_raises (hS : T.DefSevere) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    T.tOf id ≤ T.tOf φ := by
  have hch := DueProcess.chord_le hφ T.lossD_pos T.lossC_pos hS.finish hS.start
  have hA : 0 ≤ T.cost₁ φ := T.cost₁_nonneg hφ
  have hcd := C.chance_pos T.defendant
  have hcc := C.chance_pos T.claimant
  have hlc := T.lossC_pos
  have hld := T.lossD_pos
  have hden : 0 < C.chance T.defendant * T.lossD + C.chance T.claimant * T.lossC := by positivity
  rw [tOf, tOf, cost₁_id, cost₂_id, div_le_div_iff₀ hden (by linarith)]
  simp only [cost₁, cost₂] at h₂ hA ⊢
  have hχ : 0 ≤ C.chance T.defendant * C.chance T.claimant :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hch hχ]

theorem floor (hS : T.DefSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) :
    0 ≤ T.net id e :=
  DueProcess.gain_floor T.value_eq_max hj he (T.law_feasible _) fun hneg φ hφ => by
    have h1 := T.defSevere_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossD_nonneg hφ) hneg.le
    nlinarith [T.lossD_pos]

theorem floor_post (hS : T.DefSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r)
    (hp : 0 < T.pV e + T.pN e) : T.tOf id ≤ T.post e := by
  by_contra hlt
  exact absurd (T.floor hS hj he)
    (not_le.2 ((DueProcess.post_iff_neg T.cost₁_id_pos T.cost₂_id_pos hp).2 (not_le.1 hlt)))

theorem ceiling (hS : T.ClaimSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (hpos : 0 < T.net id e) : e ∈ r :=
  DueProcess.gain_ceiling T.value_eq_max hj (T.law_feasible _) (fun hpos φ hφ => by
    have h1 := T.claimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossD_nonneg hφ) hpos.le
    nlinarith [T.lossD_pos]) hpos

noncomputable def tK (c₁ c₂ δ χ PV PN : ℝ) : ℝ := (c₁ + χ / PN) / (c₁ + χ / PN + (c₂ + δ / PV))

theorem tK_zero (c₁ c₂ PV PN : ℝ) : tK c₁ c₂ 0 0 PV PN = c₁ / (c₁ + c₂) := by
  simp [tK]

theorem tK_lt_half_iff {c δ χ PV PN : ℝ} (h1 : 0 < c + χ / PN) (h2 : 0 < c + δ / PV) :
    tK c c δ χ PV PN < 1 / 2 ↔ χ / PN < δ / PV := by
  unfold tK
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem tK_eq_half_iff {c δ χ PV PN : ℝ} (h1 : 0 < c + χ / PN) (h2 : 0 < c + δ / PV) :
    tK c c δ χ PV PN = 1 / 2 ↔ χ / PN = δ / PV := by
  unfold tK
  rw [div_eq_iff (by linarith)]
  constructor <;> intro h <;> linarith

theorem kaplow_lr {δ χ x y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    0 < δ * x - χ * y ↔ χ / δ < x / y := by
  rw [div_lt_div_iff₀ hδ hy]
  constructor <;> intro h <;> linarith

theorem lr_prior_free {ρ x X : ℝ} (hρ : 0 < ρ) : ρ * x / (ρ * X) = x / X :=
  mul_div_mul_left x X hρ.ne'

variable [Fintype E]

noncomputable def PV : ℝ := ∑ e, T.pV e

noncomputable def PN : ℝ := ∑ e, T.pN e

noncomputable def netK (φ : ℝ → ℝ) (δ χ : ℝ) (e : E) : ℝ :=
  T.net φ e + δ * (T.pV e / T.PV) - χ * (T.pN e / T.PN)

theorem netK_eq (φ : ℝ → ℝ) (δ χ : ℝ) (e : E) :
    T.netK φ δ χ e = (T.cost₂ φ + δ / T.PV) * T.pV e - (T.cost₁ φ + χ / T.PN) * T.pN e := by
  simp only [netK, net]
  ring

theorem thrK_best (φ : ℝ → ℝ) (δ χ : ℝ) (r : Finset E) :
    ∑ e ∈ r, T.netK φ δ χ e ≤ ∑ e ∈ univ.filter (fun e => 0 < T.netK φ δ χ e), T.netK φ δ χ e :=
  DueProcess.sum_le_sum_pos _ r

theorem netK_pos_iff {φ : ℝ → ℝ} {δ χ : ℝ} (h₁ : 0 < T.cost₁ φ + χ / T.PN) (h₂ : 0 < T.cost₂ φ + δ / T.PV)
    {e : E} (hp : 0 < T.pV e + T.pN e) :
    0 < T.netK φ δ χ e ↔ tK (T.cost₁ φ) (T.cost₂ φ) δ χ T.PV T.PN < T.post e := by
  rw [netK_eq]
  exact DueProcess.post_iff h₁ h₂ hp

end CivilTrial

open Classical in

structure Burden (C : Contract W) where
  claim : C.State → Prop
  claimant : W.Being
  defendant : W.Being
  ne : claimant ≠ defendant
  onClaimant : C.Law
  onDefendant : C.Law
  feasC : onClaimant ∈ C.feasible
  feasD : onDefendant ∈ C.feasible
  w : ℝ
  k : ℝ
  k_pos : 0 < k
  chance_eq : C.chance claimant = C.chance defendant
  welC_cl : ∀ s, C.welfare onClaimant s claimant = w - if claim s then k else 0
  welC_df : ∀ s, C.welfare onClaimant s defendant = w
  welD_cl : ∀ s, C.welfare onDefendant s claimant = w
  welD_df : ∀ s, C.welfare onDefendant s defendant = w - if claim s then 0 else k
  other : ∀ s b, b ≠ claimant → b ≠ defendant → C.welfare onClaimant s b = C.welfare onDefendant s b

namespace Burden

open Classical

variable (B : Burden C)

open Classical in

noncomputable def PV : ℝ := ∑ s ∈ C.states, if B.claim s then C.prob s else 0

open Classical in

noncomputable def PN : ℝ := ∑ s ∈ C.states, if B.claim s then 0 else C.prob s

theorem outside {s : C.State} {b : W.Being} (hb : b ∉ ({B.claimant, B.defendant} : Finset W.Being)) :
    C.welfare B.onClaimant s b = C.welfare B.onDefendant s b := by
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact B.other s b hb.1 hb.2

theorem delta_eq (φ : ℝ → ℝ) : C.delta {B.claimant, B.defendant} φ B.onClaimant B.onDefendant =
    C.chance B.claimant * (φ B.w - φ (B.w - B.k)) * (B.PN - B.PV) := by
  classical
  unfold Contract.delta PN PV
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair B.ne, B.welC_cl, B.welC_df, B.welD_cl, B.welD_df, ← B.chance_eq]
  by_cases h : B.claim s <;> simp [h] <;> ring

theorem superior (hlt : B.PV < B.PN) : C.Superior B.onClaimant B.onDefendant :=
  Contract.superior_of_delta _ (fun _ _ hb => B.outside hb)
    (fun φ hφ => by
      rw [delta_eq]
      exact mul_nonneg (mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (hφ.1 (by linarith [B.k_pos]))))
        (by linarith))
    (by
      rw [delta_eq]
      have : (id B.w - id (B.w - B.k)) = B.k := by simp
      rw [this]
      exact mul_pos (mul_pos (C.chance_pos _) B.k_pos) (by linarith))

theorem superior_onDefendant (hlt : B.PN < B.PV) : C.Superior B.onDefendant B.onClaimant :=
  Contract.superior_of_delta _ (fun _ _ hb => (B.outside hb).symm)
    (fun φ hφ => by
      rw [Contract.delta_swap, delta_eq]
      have := mul_nonneg (mul_nonneg (C.chance_pos B.claimant).le
        (sub_nonneg.2 (hφ.1 (by linarith [B.k_pos] : B.w - B.k ≤ B.w)))) (by linarith : 0 ≤ B.PV - B.PN)
      linarith)
    (by
      rw [Contract.delta_swap, delta_eq]
      have : (id B.w - id (B.w - B.k)) = B.k := by simp
      rw [this]
      have := mul_pos (mul_pos (C.chance_pos B.claimant) B.k_pos) (by linarith : 0 < B.PV - B.PN)
      linarith)

theorem justified (hfeas : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) (hlt : B.PV < B.PN) :
    C.Justified B.onClaimant ∧ ¬ C.Justified B.onDefendant := by
  refine ⟨⟨B.feasC, fun l hl hs => ?_⟩, fun hj => hj.2 _ B.feasC (B.superior hlt)⟩
  rcases hfeas l hl with rfl | rfl
  · exact superior_irrefl _ hs
  · exact superior_asymm (B.superior hlt) hs

open Classical in

theorem PV_eq_pBad (hc : ∀ s, B.claim s ↔ C.bad s B.defendant) : B.PV = Contract.pBad C B.defendant := by
  unfold PV Contract.pBad
  rw [sum_filter]
  exact sum_congr rfl fun s _ => by simp only [hc s]

open Classical in

theorem PV_add_PN : B.PV + B.PN = ∑ s ∈ C.states, C.prob s := by
  unfold PV PN
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem on_accusation (hB : BadMinority C) (hc : ∀ s, B.claim s ↔ C.bad s B.defendant)
    (hact : W.actor B.defendant) : C.Superior B.onClaimant B.onDefendant := by
  apply B.superior
  have h1 := hB.lt_half B.defendant hact
  have h2 := B.PV_add_PN
  rw [B.PV_eq_pBad hc] at h2 ⊢
  linarith

end Burden

section Presumption

variable {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E']

open Classical in

theorem presumption_kind_blind (hE : C.EqualBadChance) (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') {φ : ℝ → ℝ}
    (h₁ : T.cost₁ φ = T'.cost₁ φ) (h₂ : T.cost₂ φ = T'.cost₂ φ) :
    T.cost₂ φ * ∑ e, T.pG e - T.cost₁ φ * ∑ e, T.pI e =
      T'.cost₂ φ * ∑ e, T'.pG e - T'.cost₁ φ * ∑ e, T'.pI e := by
  have hG := T.prior_eq hE T'
  have hb := hE _ _ T.accused_actor T'.accused_actor
  have hI : ∑ e, T.pI e = ∑ e, T'.pI e := by
    rw [DueProcess.Trial.sum_pI, DueProcess.Trial.sum_pI]
    have e1 := sum_filter_add_sum_filter_not C.states (fun s => C.bad s T.accused) C.prob
    have e2 := sum_filter_add_sum_filter_not C.states (fun s => C.bad s T'.accused) C.prob
    linarith
  rw [hG, hI, h₁, h₂]

end Presumption

section Relevance

variable {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

def Relevant (e : E) : Prop := T.pG e * Criminal.PI T ≠ T.pI e * Criminal.PG T

theorem post_eq_prior_iff {e : E} (hp : 0 < T.pG e + T.pI e) (hP : 0 < Criminal.PG T + Criminal.PI T) :
    T.post e = Criminal.PG T / (Criminal.PG T + Criminal.PI T) ↔ ¬ Relevant T e := by
  unfold Relevant
  rw [DueProcess.Trial.post, div_eq_div_iff hp.ne' hP.ne', not_not]
  constructor <;> intro h <;> linear_combination h

theorem irrelevant_net (φ : ℝ → ℝ) {e : E} (h : ¬ Relevant T e) :
    (Criminal.PG T + Criminal.PI T) * T.net φ e =
      (T.pG e + T.pI e) * (T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T) := by
  unfold Relevant at h
  rw [not_not] at h
  simp only [DueProcess.Trial.net]
  linear_combination (T.cost₂ φ + T.cost₁ φ) * h

theorem irrelevant_sign (φ : ℝ → ℝ) {e : E} (h : ¬ Relevant T e) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) :
    0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T := by
  have key := irrelevant_net T φ h
  constructor
  · intro hn
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 h')
    have := mul_pos hP hn
    linarith
  · intro hn
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.1 h')
    have := mul_pos hp hn
    linarith

variable {E' : Type} [DecidableEq E']

def coarse (g : E → E') (r' : Finset E') : Finset E := univ.filter fun e => g e ∈ r'

theorem exclusion_weak (φ : ℝ → ℝ) (g : E → E') (r' : Finset E') :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (coarse g r')) ≤ C.value n φ (T.law (T.thr φ)) :=
  T.best φ _

theorem exclusion_strict (φ : ℝ → ℝ) {g : E → E'} {e₁ e₂ : E} (hg : g e₁ = g e₂) (h₁ : 0 < T.net φ e₁)
    (h₂ : T.net φ e₂ < 0) (r' : Finset E') :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (coarse g r')) < C.value n φ (T.law (T.thr φ)) := by
  apply T.strictly_worse
  by_cases h : g e₂ ∈ r'
  · exact Or.inl ⟨e₂, mem_filter.2 ⟨mem_univ _, h⟩, h₂⟩
  · refine Or.inr ⟨e₁, fun hm => h ?_, h₁⟩
    rw [← hg]
    exact (mem_filter.1 hm).2

theorem coarse_acquits_of_severe (hS : T.Severe) {g : E → E'} {r' : Finset E'}
    (hj : C.Justified (T.law (coarse g r'))) {e₁ e₂ : E} (hg : g e₁ = g e₂) (h₂ : T.net id e₂ < 0) :
    e₁ ∉ coarse g r' := by
  intro h1
  have h2 : e₂ ∈ coarse g r' := mem_filter.2 ⟨mem_univ _, hg ▸ (mem_filter.1 h1).2⟩
  have := T.floor hS hj h2
  linarith

theorem exclusion_helps_only_nonBayes (φ : ℝ → ℝ) {rF : Finset E} {g : E → E'} {r' : Finset E'}
    (h : ∀ᶠ n in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (coarse g r'))) :
    (∃ e, 0 < T.net φ e ∧ e ∉ rF) ∨ ∃ e, T.net φ e < 0 ∧ e ∈ rF := by
  by_contra hc
  have hopt := (T.best_iff φ rF).2
    ⟨fun e he => by_contra fun h' => hc (Or.inl ⟨e, he, h'⟩), fun e he h' => hc (Or.inr ⟨e, he, h'⟩)⟩
  obtain ⟨n, h1, h2⟩ := ((hopt (coarse g r')).and h).exists
  linarith

omit [Fintype E] in

theorem prejudice_exclusion_helps (φ : ℝ → ℝ) {rF D : Finset E} (hD : D ⊆ rF) (hne : D.Nonempty)
    (hneg : ∀ e ∈ D, T.net φ e < 0) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (rF \ D)) := by
  rw [T.eventually_lt_iff]
  have hs := sum_sdiff hD (f := T.net φ)
  have hD0 : ∑ e ∈ D, T.net φ e < ∑ e ∈ D, (0 : ℝ) := sum_lt_sum_of_nonempty hne hneg
  rw [sum_const_zero] at hD0
  unfold DueProcess.Trial.gain
  linarith

theorem exclusion_is_garbling {Θ X Y A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    [DecidableEq Y] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (g : X → Y) :
    Speech.value π u (Speech.garble P (Speech.det g)) ≤ Speech.value π u P :=
  Speech.blackwell (Speech.stochastic_det g)

theorem hearsay_uncalibrated {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}
    (T₁ : DueProcess.Trial C₁ E) (T₂ : DueProcess.Trial C₂ E) (φ : ℝ → ℝ) {e : E}
    (h₁ : 0 < T₁.net φ e) (h₂ : T₂.net φ e < 0) (r : Finset E) :
    T₁.gain φ r < T₁.gain φ (T₁.thr φ) ∨ T₂.gain φ r < T₂.gain φ (T₂.thr φ) := by
  by_cases he : e ∈ r
  · exact Or.inr (DueProcess.sum_lt_sum_pos _ r (Or.inl ⟨e, he, h₂⟩))
  · exact Or.inl (DueProcess.sum_lt_sum_pos _ r (Or.inr ⟨e, he, h₁⟩))

theorem hearsay_robust {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}
    (T₁ : DueProcess.Trial C₁ E) (T₂ : DueProcess.Trial C₂ E) (φ : ℝ → ℝ) (h : T₁.thr φ = T₂.thr φ)
    (r : Finset E) : T₁.gain φ r ≤ T₁.gain φ (T₁.thr φ) ∧ T₂.gain φ r ≤ T₂.gain φ (T₁.thr φ) :=
  ⟨DueProcess.sum_le_sum_pos _ r, h ▸ DueProcess.sum_le_sum_pos _ r⟩

end Relevance

section SeidmannStein

variable {E : Type} [Fintype E] (pG pI : E → ℝ)

noncomputable def postS (a i : ℝ) (e : E) : ℝ := a * pG e / (a * pG e + i * pI e)

omit [Fintype E] in

theorem postS_mono {a a' i : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hi : 0 < i) {e : E} (hG : 0 ≤ pG e)
    (hI : 0 < pI e) : postS pG pI a i e ≤ postS pG pI a' i e := by
  have ha' : 0 ≤ a' := ha.trans haa
  have h1 : 0 < a * pG e + i * pI e := by positivity
  have h2 : 0 < a' * pG e + i * pI e := by positivity
  unfold postS
  rw [div_le_div_iff₀ h1 h2]
  have e1 : a' * pG e * (a * pG e + i * pI e) - a * pG e * (a' * pG e + i * pI e) =
      (a' - a) * pG e * (i * pI e) := by ring
  have : 0 ≤ (a' - a) * pG e * (i * pI e) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 haa) hG) (mul_nonneg hi.le hI.le)
  linarith

noncomputable def convSet (a i t : ℝ) : Finset E := univ.filter fun e => t < postS pG pI a i e

theorem convSet_mono {a a' i t : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hi : 0 < i) (hG : ∀ e, 0 ≤ pG e)
    (hI : ∀ e, 0 < pI e) : convSet pG pI a i t ⊆ convSet pG pI a' i t := fun e he =>
  mem_filter.2 ⟨mem_univ e, (mem_filter.1 he).2.trans_le (postS_mono pG pI ha haa hi (hG e) (hI e))⟩

theorem seidmann_stein {g₀ g₁ i x t qN qR c₀ : ℝ} (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hi : 0 < i)
    (hx : x < 1) (hqN : qN < 1) (hR : c₀ < x + (1 - x) * qR) (hG : ∀ e, 0 ≤ pG e) (hI : ∀ e, 0 < pI e) :
    x + (1 - x) * qN < 1 ∧ c₀ < x + (1 - x) * qR ∧
      ∑ e ∈ convSet pG pI g₀ i t, pI e ≤ ∑ e ∈ convSet pG pI (g₀ + (1 - x) * g₁) i t, pI e := by
  refine ⟨by nlinarith, hR, ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (convSet_mono pG pI hg₀ (by nlinarith) hi hG hI) fun e _ _ => (hI e).le

theorem seidmann_stein_strict {g₀ g₁ i x t : ℝ} (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hi : 0 < i) (hx : x < 1)
    (hG : ∀ e, 0 ≤ pG e) (hI : ∀ e, 0 < pI e) {e : E} (hN : e ∈ convSet pG pI (g₀ + (1 - x) * g₁) i t)
    (hR : e ∉ convSet pG pI g₀ i t) :
    ∑ e ∈ convSet pG pI g₀ i t, pI e < ∑ e ∈ convSet pG pI (g₀ + (1 - x) * g₁) i t, pI e :=
  sum_lt_sum_of_subset (convSet_mono pG pI hg₀ (by nlinarith) hi hG hI) hN hR (hI e)
    fun j _ _ => (hI j).le

end SeidmannStein

section Officer

def searchPay (v c m f κ : ℝ) : ℝ := v * c + m - f - κ

theorem exclusion_deters_zealous {v c κ : ℝ} (hκ : 0 < κ) (hv : κ < v * c) :
    searchPay v 0 0 0 κ < 0 ∧ 0 < searchPay v c 0 0 κ := by
  unfold searchPay
  constructor <;> linarith

theorem exclusion_fails_malicious {v m κ : ℝ} (hm : κ < m) : 0 < searchPay v 0 m 0 κ := by
  unfold searchPay
  linarith

theorem liability_deters {v c m f κ : ℝ} (hf : v * c + m - κ < f) : searchPay v c m f κ < 0 := by
  unfold searchPay
  linarith

theorem office_liability_fails (v c m κ : ℝ) : searchPay v c m 0 κ = v * c + m - κ := by
  unfold searchPay
  ring

theorem officer_no_search {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {search stay : C.Action} (hlt : C.payoffIf l s o search < C.payoffIf l s o stay) : C.act l s o ≠ search :=
  Contract.act_ne_of_lt ho hs hlt

end Officer

section Coerced

variable {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

theorem coerced_worthless (φ : ℝ → ℝ) {e : E} (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T)
    (hp : 0 < T.pG e + T.pI e) (hP : 0 < Criminal.PG T + Criminal.PI T) :
    0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T :=
  irrelevant_sign T φ (not_not.2 hcoerce) hp hP

end Coerced

section PriorConduct

variable {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

noncomputable def lrRule (κ : ℝ) : Finset E :=
  univ.filter fun e => κ * (T.pI e / Criminal.PI T) < T.pG e / Criminal.PG T

theorem lrRule_anti {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) : lrRule T κ₀ ⊆ lrRule T κ₁ := by
  intro e he
  have hPI : 0 ≤ Criminal.PI T := sum_nonneg fun e _ => T.pI_nonneg e
  have hq : 0 ≤ T.pI e / Criminal.PI T := div_nonneg (T.pI_nonneg e) hPI
  exact mem_filter.2 ⟨mem_univ e, lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hq) (mem_filter.1 he).2⟩

theorem margin_le_incriminating (r : Finset E) : Criminal.margin T r ≤ Criminal.margin T (lrRule T 1) := by
  refine (DueProcess.optimal_iff (fun e => T.pG e / Criminal.PG T - T.pI e / Criminal.PI T) (lrRule T 1)).2
    ⟨fun e he => mem_filter.2 ⟨mem_univ e, by linarith⟩, fun e he hm => ?_⟩ r
  have := (mem_filter.1 hm).2
  linarith

theorem record_raises_both {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) :
    ∑ e ∈ lrRule T κ₀, T.pG e ≤ ∑ e ∈ lrRule T κ₁, T.pG e ∧
      ∑ e ∈ lrRule T κ₀, T.pI e ≤ ∑ e ∈ lrRule T κ₁, T.pI e :=
  ⟨sum_le_sum_of_subset_of_nonneg (lrRule_anti T h) fun e _ _ => T.pG_nonneg e,
    sum_le_sum_of_subset_of_nonneg (lrRule_anti T h) fun e _ _ => T.pI_nonneg e⟩

theorem record_margin_change {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) :
    Criminal.margin T (lrRule T κ₁) = Criminal.margin T (lrRule T κ₀) +
      ∑ e ∈ lrRule T κ₁ \ lrRule T κ₀, (T.pG e / Criminal.PG T - T.pI e / Criminal.PI T) := by
  unfold Criminal.margin
  rw [add_comm, sum_sdiff (lrRule_anti T h)]

theorem record_lowers_margin {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) (h1 : κ₀ ≤ 1) :
    Criminal.margin T (lrRule T κ₁) ≤ Criminal.margin T (lrRule T κ₀) := by
  rw [record_margin_change T h]
  have hPI : 0 ≤ Criminal.PI T := sum_nonneg fun e _ => T.pI_nonneg e
  have : ∑ e ∈ lrRule T κ₁ \ lrRule T κ₀, (T.pG e / Criminal.PG T - T.pI e / Criminal.PI T) ≤ 0 := by
    refine sum_nonpos fun e he => ?_
    have hn : ¬ κ₀ * (T.pI e / Criminal.PI T) < T.pG e / Criminal.PG T := fun h' =>
      (mem_sdiff.1 he).2 (mem_filter.2 ⟨mem_univ e, h'⟩)
    have hq : 0 ≤ T.pI e / Criminal.PI T := div_nonneg (T.pI_nonneg e) hPI
    have : κ₀ * (T.pI e / Criminal.PI T) ≤ T.pI e / Criminal.PI T := by nlinarith
    linarith [not_lt.1 hn]
  linarith

theorem exclude_record_iff (φ : ℝ → ℝ) (δ : ℝ) (r₀ r₁ : Finset E) :
    T.gain φ r₁ + δ * Criminal.margin T r₁ < T.gain φ r₀ + δ * Criminal.margin T r₀ ↔
      T.gain φ r₁ - T.gain φ r₀ < δ * (Criminal.margin T r₀ - Criminal.margin T r₁) := by
  constructor <;> intro h <;> linarith

theorem sentencing_margin (r : Finset E) {S S' : ℝ} (hS : S ≤ S') (hm : 0 ≤ Criminal.margin T r) :
    S * Criminal.margin T r ≤ S' * Criminal.margin T r :=
  mul_le_mul_of_nonneg_right hS hm

end PriorConduct

section Experts

noncomputable def reportPost (PG PI α β : ℝ) : ℝ := PG * (1 - β) / (PG * (1 - β) + PI * α)

theorem report_relevant_iff {PG PI α β : ℝ} (hG : 0 < PG) (hI : 0 < PI) :
    PG * (1 - β) * PI ≠ PI * α * PG ↔ 1 - β ≠ α := by
  constructor
  · intro h h'
    exact h (by rw [h']; ring)
  · intro h h'
    exact h (by
      have : (1 - β) * (PG * PI) = α * (PG * PI) := by linarith
      exact mul_right_cancel₀ (mul_pos hG hI).ne' this)

theorem report_incriminating_iff {PG PI α β : ℝ} (hG : 0 < PG) (hI : 0 < PI) :
    PI * α * PG < PG * (1 - β) * PI ↔ α < 1 - β := by
  have hp := mul_pos hG hI
  constructor
  · intro h
    by_contra h'
    have := mul_le_mul_of_nonneg_left (not_lt.1 h') hp.le
    linarith
  · intro h
    have := mul_lt_mul_of_pos_left h hp
    linarith

theorem uncalibrated_any_posterior {PG PI π : ℝ} (hG : 0 < PG) (hI : 0 < PI) (h0 : 0 < π) (h1 : π < 1) :
    ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ reportPost PG PI α β = π := by
  set ρ := π * PI / ((1 - π) * PG) with hρ
  have h1π : 0 < 1 - π := by linarith
  have hρpos : 0 < ρ := by positivity
  have key : ∀ c d : ℝ, 0 < c → 0 < d → c = ρ * d → PG * c / (PG * c + PI * d) = π := by
    intro c d hc hd hcd
    have hden : 0 < PG * c + PI * d := by positivity
    rw [div_eq_iff hden.ne', hcd, hρ]
    field_simp
    ring
  rcases le_or_gt ρ 1 with hle | hlt
  · refine ⟨1 / 2, 1 - ρ / 2, by norm_num, by norm_num, by linarith, by linarith, ?_⟩
    unfold reportPost
    exact key (1 - (1 - ρ / 2)) (1 / 2) (by linarith) (by norm_num) (by ring)
  · refine ⟨1 / (2 * ρ), 1 / 2, by positivity, ?_, by norm_num, by norm_num, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · unfold reportPost
      exact key (1 - 1 / 2) (1 / (2 * ρ)) (by norm_num) (by positivity) (by field_simp; ring)

theorem report_kind_blind (rate : W.Being → ℝ × ℝ) (PG PI : ℝ) {x y : W.Being} (h : rate x = rate y) :
    reportPost PG PI (rate x).1 (rate x).2 = reportPost PG PI (rate y).1 (rate y).2 := by
  rw [h]

end Experts

section Witness

theorem witness_duty_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) :
    C.Prefers l' l ↔ R.burden ≤ R.gain :=
  R.prefers_iff hp hl

theorem witness_compensated {l l' : C.Law} (R : Courts.Transfer C l l') (hp : R.Progressive)
    (h : R.levy ≤ R.relief) (hr : 0 < R.relief) : C.Superior l' l :=
  R.superior hp h hr

end Witness

namespace Models

open Worlds

noncomputable def civσ (LC LD : ℝ) (r : Finset Bool) (s : Fin 3 × (Bool × Bool)) (k : Fin 3) : ℝ :=
  if k = 0 then (if s.2.1 = true ∧ s.2.2 ∉ r then LC else 0)
  else if k = 1 then (if s.2.1 = false ∧ s.2.2 ∈ r then LD else 0) else 0

theorem civσ_nonneg {LC LD : ℝ} (hC : 0 ≤ LC) (hD : 0 ≤ LD) (r : Finset Bool) (s : Fin 3 × (Bool × Bool))
    (k : Fin 3) : 0 ≤ civσ LC LD r s k := by
  unfold civσ
  split_ifs <;> linarith

noncomputable def civq (a b : ℝ) (x : Bool × Bool) : ℝ := if x.1 = x.2 then a else b

theorem civq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Bool × Bool) : 0 < civq a b x := by
  unfold civq
  split_ifs <;> assumption

noncomputable def civT (a b LC LD : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < LC) (hD : 0 < LD) :
    CivilTrial (Humans3.mk3 (Finset Bool) (Bool × Bool) (civq a b) (civq_pos ha hb) (civσ LC LD)
      (civσ_nonneg hC.le hD.le)) Bool where
  ev s := s.2.2
  valid s := s.2.1 = true
  claimant := 0
  defendant := 1
  claimant_ne_defendant := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wC := 0
  lossC := LC
  wD := 0
  lossD := LD
  lossC_pos := hC
  lossD_pos := hD
  welfare_claimant r s := by
    obtain ⟨k, v, e⟩ := s
    show -civσ LC LD r (k, v, e) 0 = _
    cases v <;> by_cases h : e ∈ r <;> simp [civσ, h]
  welfare_defendant r s := by
    obtain ⟨k, v, e⟩ := s
    show -civσ LC LD r (k, v, e) 1 = _
    cases v <;> by_cases h : e ∈ r <;> simp [civσ, h]
  welfare_other r s b h0 h1 := by
    show -civσ LC LD r s b = -civσ LC LD ∅ s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [civσ]

section Civ

variable {a b LC LD : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < LC) (hD : 0 < LD)

theorem civT_pV_true : (civT a b LC LD ha hb hC hD).pV true = 3 * a := by
  simp [CivilTrial.pV, civT, civq, Fintype.sum_prod_type]

theorem civT_pV_false : (civT a b LC LD ha hb hC hD).pV false = 3 * b := by
  simp [CivilTrial.pV, civT, civq, Fintype.sum_prod_type]

theorem civT_pN_true : (civT a b LC LD ha hb hC hD).pN true = 3 * b := by
  simp [CivilTrial.pN, civT, civq, Fintype.sum_prod_type]

theorem civT_pN_false : (civT a b LC LD ha hb hC hD).pN false = 3 * a := by
  simp [CivilTrial.pN, civT, civq, Fintype.sum_prod_type]

theorem civT_cost₁ (φ : ℝ → ℝ) : (civT a b LC LD ha hb hC hD).cost₁ φ = φ 0 - φ (0 - LD) := by
  simp [CivilTrial.cost₁, civT]

theorem civT_cost₂ (φ : ℝ → ℝ) : (civT a b LC LD ha hb hC hD).cost₂ φ = φ 0 - φ (0 - LC) := by
  simp [CivilTrial.cost₂, civT]

theorem civT_net (φ : ℝ → ℝ) (e : Bool) : (civT a b LC LD ha hb hC hD).net φ e =
    (φ 0 - φ (0 - LC)) * (if e then 3 * a else 3 * b) - (φ 0 - φ (0 - LD)) * (if e then 3 * b else 3 * a) := by
  cases e <;> simp only [CivilTrial.net, civT_cost₁, civT_cost₂, civT_pV_true, civT_pV_false, civT_pN_true,
    civT_pN_false] <;> simp

theorem civT_post_true : (civT a b LC LD ha hb hC hD).post true = a / (a + b) := by
  rw [CivilTrial.post, civT_pV_true, civT_pN_true, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem civT_post_false : (civT a b LC LD ha hb hC hD).post false = b / (a + b) := by
  rw [CivilTrial.post, civT_pV_false, civT_pN_false, div_eq_div_iff (by positivity) (by positivity)]
  ring

end Civ

theorem symmetric_consistent :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool), BadMinority C ∧ T.Symmetric ∧
      T.post true = 2 / 3 ∧ T.post false = 1 / 3 ∧ ∀ r, C.Justified (T.law r) ↔ r = {true} := by
  refine ⟨_, civT 2 1 1 1 two_pos one_pos one_pos one_pos, Humans3.mk3_badMinority, ⟨rfl, rfl, rfl⟩, ?_, ?_, fun r => ?_⟩
  · rw [civT_post_true]; norm_num
  · rw [civT_post_false]; norm_num
  · rw [CivilTrial.justified_iff_prep _ (fun l _ => ⟨l, rfl⟩) ⟨rfl, rfl, rfl⟩]
    have hprep : (civT 2 1 1 1 two_pos one_pos one_pos one_pos).prep = {true} := by
      ext e
      cases e <;> simp [CivilTrial.mem_prep, civT_pV_true, civT_pV_false, civT_pN_true, civT_pN_false]
    rw [hprep]
    constructor
    · intro h
      have h1 := h true (by rw [civT_pV_true, civT_pN_true]; norm_num)
      have h0 := h false (by rw [civT_pV_false, civT_pN_false]; norm_num)
      ext e
      cases e
      · simpa using h0
      · simpa using h1
    · rintro rfl e _
      exact Iff.rfl

theorem symmetric_needed :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool) (r : Finset Bool), BadMinority C ∧ ¬ T.Symmetric ∧
      T.DefSevere ∧ C.Justified (T.law r) ∧ ∃ e, 1 / 2 < T.post e ∧ e ∉ r := by
  set T := civT 2 1 1 3 two_pos one_pos one_pos (by norm_num : (0 : ℝ) < 3)
  have hthr : T.thr id = ∅ := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
    rw [civT_net]
    cases e <;> norm_num
  refine ⟨_, T, ∅, Humans3.mk3_badMinority, fun h => by have := h.loss_eq; norm_num [T, civT] at this,
    ⟨by simp [T, civT], by norm_num [T, civT]⟩, ?_, true, ?_, notMem_empty _⟩
  · rw [← hthr]
    exact T.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      rw [civT_net]; cases e <;> norm_num
  · rw [civT_post_true]; norm_num

theorem clear_convincing_consistent :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool), BadMinority C ∧ T.DefSevere ∧ T.tOf id = 3 / 4 ∧
      T.post true = 9 / 10 ∧ C.Justified (T.law {true}) ∧ ∀ r, C.Justified (T.law r) → r ⊆ {true} := by
  set T := civT 9 1 1 3 (by norm_num : (0 : ℝ) < 9) one_pos one_pos (by norm_num : (0 : ℝ) < 3)
  have hS : T.DefSevere := ⟨by simp [T, civT], by norm_num [T, civT]⟩
  have hthr : T.thr id = {true} := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, mem_singleton]
    rw [civT_net]
    cases e <;> norm_num
  refine ⟨_, T, Humans3.mk3_badMinority, hS, ?_, ?_, ?_, fun r hj e he => ?_⟩
  · exact T.clear_and_convincing rfl (by simp [T, civT])
  · rw [civT_post_true]; norm_num
  · rw [← hthr]
    exact T.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      rw [civT_net]; cases e <;> norm_num
  · have := T.floor hS hj he
    rw [civT_net] at this
    cases e
    · norm_num at this
    · exact mem_singleton_self _

theorem defSevere_needed :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool) (r : Finset Bool), BadMinority C ∧ ¬ T.DefSevere ∧
      C.Justified (T.law r) ∧ T.tOf id = 1 / 4 ∧ ∃ e ∈ r, T.post e < T.tOf id := by
  set T := civT 9 1 3 1 (by norm_num : (0 : ℝ) < 9) one_pos (by norm_num : (0 : ℝ) < 3) one_pos
  have ht : T.tOf id = 1 / 4 := by
    rw [CivilTrial.tOf, civT_cost₁, civT_cost₂]; norm_num
  have hthr : T.thr (fun x => min x (-1)) = univ := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, iff_true]
    rw [civT_net]
    cases e <;> norm_num [min_def]
  refine ⟨_, T, univ, Humans3.mk3_badMinority, fun h => by have := h.finish; norm_num [T, civT] at this, ?_, ht,
    false, mem_univ _, ?_⟩
  · rw [← hthr]
    exact T.threshold_justified (fun l _ => ⟨l, rfl⟩) (chooser_min (-1)) fun e => by
      rw [civT_net]; cases e <;> norm_num [min_def]
  · rw [civT_post_false, ht]; norm_num

noncomputable def burσ {X : Type} (K : ℝ) (cl : Fin 3 × X → Bool) (l : Bool) (s : Fin 3 × X) (k : Fin 3) : ℝ :=
  if k = 0 then (if l = true ∧ cl s = true then K else 0)
  else if k = 1 then (if l = false ∧ cl s = false then K else 0) else 0

theorem burσ_nonneg {X : Type} {K : ℝ} (hK : 0 ≤ K) (cl : Fin 3 × X → Bool) (l : Bool) (s : Fin 3 × X)
    (k : Fin 3) : 0 ≤ burσ K cl l s k := by
  unfold burσ
  split_ifs <;> linarith

noncomputable def burB {X : Type} [Fintype X] [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x) (K : ℝ) (hK : 0 < K)
    (cl : Fin 3 × X → Bool) : Burden (Humans3.mk3 Bool X q hq (burσ K cl) (burσ_nonneg hK.le cl)) where
  claim s := cl s = true
  claimant := 0
  defendant := 1
  ne := by decide
  onClaimant := true
  onDefendant := false
  feasC := Set.mem_univ _
  feasD := Set.mem_univ _
  w := 0
  k := K
  k_pos := hK
  chance_eq := rfl
  welC_cl s := by
    show -burσ K cl true s 0 = _
    cases h : cl s <;> simp [burσ, h]
  welC_df s := by
    show -burσ K cl true s 1 = _
    simp [burσ]
  welD_cl s := by
    show -burσ K cl false s 0 = _
    simp [burσ]
  welD_df s := by
    show -burσ K cl false s 1 = _
    cases h : cl s <;> simp [burσ, h]
  other s b h0 h1 := by
    show -burσ K cl true s b = -burσ K cl false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [burσ]

noncomputable def burq (a b : ℝ) (x : Bool) : ℝ := if x then a else b

theorem burq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Bool) : 0 < burq a b x := by
  unfold burq
  split_ifs <;> assumption

section Bur

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

theorem burB_PV : (burB (burq a b) (burq_pos ha hb) 1 one_pos (fun s => s.2)).PV = 3 * a := by
  simp [Burden.PV, burB, burq, Fintype.sum_prod_type]

theorem burB_PN : (burB (burq a b) (burq_pos ha hb) 1 one_pos (fun s => s.2)).PN = 3 * b := by
  simp [Burden.PN, burB, burq, Fintype.sum_prod_type]

end Bur

theorem burden_consistent :
    ∃ (C : Contract (humans 3)) (B : Burden C), BadMinority C ∧ B.PV < B.PN ∧
      (∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) ∧
      C.Justified B.onClaimant ∧ ¬ C.Justified B.onDefendant := by
  set B := burB (burq 1 2) (burq_pos one_pos two_pos) 1 one_pos (fun s => s.2)
  have hlt : B.PV < B.PN := by
    rw [burB_PV one_pos two_pos, burB_PN one_pos two_pos]; norm_num
  have hfeas : ∀ l ∈ (Humans3.mk3 Bool Bool (burq 1 2) (burq_pos one_pos two_pos) (burσ 1 fun s => s.2)
      (burσ_nonneg one_pos.le fun s => s.2)).feasible, l = B.onClaimant ∨ l = B.onDefendant := by
    intro l _
    cases l
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨_, B, Humans3.mk3_badMinority, hlt, hfeas, B.justified hfeas hlt⟩

theorem burden_needed :
    ∃ (C : Contract (humans 3)) (B : Burden C), BadMinority C ∧ ¬ B.PV < B.PN ∧ ¬ C.Justified B.onClaimant := by
  set B := burB (burq 2 1) (burq_pos two_pos one_pos) 1 one_pos (fun s => s.2)
  have hlt : B.PN < B.PV := by
    rw [burB_PV two_pos one_pos, burB_PN two_pos one_pos]; norm_num
  exact ⟨_, B, Humans3.mk3_badMinority, fun h => absurd (h.trans hlt) (lt_irrefl _),
    fun hj => hj.2 _ B.feasD (B.superior_onDefendant hlt)⟩

theorem accusation_consistent :
    ∃ (C : Contract (humans 3)) (B : Burden C), BadMinority C ∧ (∀ s, B.claim s ↔ C.bad s B.defendant) ∧
      C.Superior B.onClaimant B.onDefendant := by
  set B := burB (fun _ : Bool => (1 : ℝ)) (fun _ => one_pos) 1 one_pos (fun s => decide (s.1 = 1))
  have hc : ∀ s, B.claim s ↔ (Humans3.mk3 Bool Bool (fun _ => 1) (fun _ => one_pos) (burσ 1 fun s => decide (s.1 = 1))
      (burσ_nonneg one_pos.le fun s => decide (s.1 = 1))).bad s B.defendant := by
    intro s
    show decide (s.1 = 1) = true ↔ (1 : Fin 3) = s.1
    simp [eq_comm]
  exact ⟨_, B, Humans3.mk3_badMinority, hc, B.on_accusation Humans3.mk3_badMinority hc trivial⟩

noncomputable def vσ (wA pen wV harm : ℝ) (cv offf : Bool → Fin 3 × Bool → Bool) (l : Bool) (s : Fin 3 × Bool)
    (k : Fin 3) : ℝ :=
  if k = 0 then -wA + (if cv l s = true then pen else 0)
  else if k = 1 then -wV + (if offf l s = true ∧ cv l s = false then harm else 0) else 0

theorem vσ_nonneg {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 ≤ pen) (hV : wV ≤ 0) (hh : 0 ≤ harm)
    (cv offf : Bool → Fin 3 × Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (k : Fin 3) :
    0 ≤ vσ wA pen wV harm cv offf l s k := by
  unfold vσ
  split_ifs <;> linarith

noncomputable def vV {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 < pen) (hV : wV ≤ 0) (hh : 0 < harm)
    (cv offf : Bool → Fin 3 × Bool → Bool) :
    Verdicts (Humans3.mk3 Bool Bool (fun _ => 1) (fun _ => one_pos) (vσ wA pen wV harm cv offf)
      (vσ_nonneg hA hp.le hV hh.le cv offf)) false true where
  accused := 0
  victim := 1
  ne := by decide
  off s := offf false s = true
  off' s := offf true s = true
  conv s := cv false s = true
  conv' s := cv true s = true
  wA := wA
  pen := pen
  wV := wV
  harm := harm
  pen_pos := hp
  harm_pos := hh
  acc s := by
    show -vσ wA pen wV harm cv offf false s 0 = _
    cases h : cv false s <;> simp [vσ, h, neg_add_eq_sub]
  acc' s := by
    show -vσ wA pen wV harm cv offf true s 0 = _
    cases h : cv true s <;> simp [vσ, h, neg_add_eq_sub]
  vic s := by
    show -vσ wA pen wV harm cv offf false s 1 = _
    cases h : cv false s <;> cases h' : offf false s <;> simp [vσ, h, h', neg_add_eq_sub]
  vic' s := by
    show -vσ wA pen wV harm cv offf true s 1 = _
    cases h : cv true s <;> cases h' : offf true s <;> simp [vσ, h, h', neg_add_eq_sub]
  other s b h0 h1 := by
    show -vσ wA pen wV harm cv offf true s b = -vσ wA pen wV harm cv offf false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [vσ]

def badA (_ : Bool) (s : Fin 3 × Bool) : Bool := decide (s.1 = 0)

def silenceCv (l : Bool) (s : Fin 3 × Bool) : Bool :=
  if l then decide (s.1 = 0) && s.2 else decide (s.1 = 0) || s.2

section VModels

variable {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 < pen) (hV : wV ≤ 0) (hh : 0 < harm)

theorem silence_offBad : (vV hA hp hV hh silenceCv badA).OffBad := by
  constructor <;> intro s <;> show decide (s.1 = 0) = true ↔ (0 : Fin 3) = s.1 <;> simp [eq_comm]

theorem silence_dG : (vV hA hp hV hh silenceCv badA).dG = 1 := by
  simp only [DueProcess.Verdicts.dG, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [silenceCv]

theorem silence_dI : (vV hA hp hV hh silenceCv badA).dI = 2 := by
  simp only [DueProcess.Verdicts.dI, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [silenceCv]

end VModels

theorem silence_consistent :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧ V.Severe ∧
      V.dI = 2 ∧ V.dG = 1 ∧ C.Superior l' l := by
  have hA : (-2 : ℝ) ≤ 0 := by norm_num
  have hV : (0 : ℝ) ≤ 0 := le_rfl
  set V := vV hA one_pos hV two_pos silenceCv badA
  have hS : V.Severe := ⟨by norm_num [V, vV], by norm_num [V, vV]⟩
  refine ⟨_, false, true, V, Humans3.mk3_badMinority, silence_offBad hA one_pos hV two_pos, hS,
    silence_dI hA one_pos hV two_pos, silence_dG hA one_pos hV two_pos, ?_⟩
  apply V.silence_superior (silence_offBad hA one_pos hV two_pos) hS
    (by rw [silence_dG]; norm_num)
  rw [silence_dG, silence_dI]
  simp [V, vV]

theorem silence_weighing_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧ V.Severe ∧
      0 < V.dI ∧ 0 < V.dG ∧ (∀ l'' ∈ C.feasible, l'' = l ∨ l'' = l') ∧ C.Justified l := by
  have hA : (-5 : ℝ) ≤ 0 := by norm_num
  have hV : (0 : ℝ) ≤ 0 := le_rfl
  have h4 : (0 : ℝ) < 4 := by norm_num
  set V := vV hA one_pos hV h4 silenceCv badA
  have hS : V.Severe := ⟨by norm_num [V, vV], by norm_num [V, vV]⟩
  have hns := V.silence_not_superior (silence_offBad hA one_pos hV h4) (by
    rw [silence_dG, silence_dI]
    simp [V, vV]
    norm_num)
  refine ⟨_, false, true, V, Humans3.mk3_badMinority, silence_offBad hA one_pos hV h4, hS,
    by rw [silence_dI]; norm_num, by rw [silence_dG]; norm_num,
    fun l _ => by cases l; exacts [Or.inl rfl, Or.inr rfl], Set.mem_univ _, fun l _ hl => ?_⟩
  cases l
  · exact superior_irrefl _ hl
  · exact hns hl

theorem severe_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧ ¬ V.Severe ∧
      V.dHarm ≤ 0 ∧ 0 < V.U ∧ ¬ C.Superior l' l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  set V := vV hA one_pos hA two_pos silenceCv badA
  have hO := silence_offBad hA one_pos hA two_pos
  have hH : V.dHarm = -1 := by rw [V.dHarm_eq hO, silence_dG]
  have hC : V.dConv = 3 := by rw [V.dConv_eq, silence_dG, silence_dI]; norm_num
  refine ⟨_, false, true, V, Humans3.mk3_badMinority, hO, fun h => by have := h.finish; norm_num [V, vV] at this,
    by rw [hH]; norm_num, ?_, fun hs => V.not_superior_of_D (chooser_min (-1)) ?_ hs⟩
  · rw [DueProcess.Verdicts.U, hC, hH]
    simp [V, vV]
    norm_num
  · rw [DueProcess.Verdicts.D, hC, hH]
    simp [V, vV, DueProcess.Verdicts.lossA, DueProcess.Verdicts.lossV]

def exclCv (l : Bool) (s : Fin 3 × Bool) : Bool := if l then decide (s.1 = 0) else decide (s.1 = 0) && s.2

def privOff (l : Bool) (s : Fin 3 × Bool) : Bool := if l then decide (s.1 = 0) else decide (s.1 = 0) || s.2

def privCv (l : Bool) (s : Fin 3 × Bool) : Bool := if l then decide (s.1 = 0) && s.2 else decide (s.1 = 0)

section VModels2

variable {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 < pen) (hV : wV ≤ 0) (hh : 0 < harm)

theorem excl_offBad : (vV hA hp hV hh exclCv badA).OffBad := by
  constructor <;> intro s <;> show decide (s.1 = 0) = true ↔ (0 : Fin 3) = s.1 <;> simp [eq_comm]

theorem excl_dI : (vV hA hp hV hh exclCv badA).dI = 0 := by
  simp only [DueProcess.Verdicts.dI, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [exclCv]

theorem excl_dG : (vV hA hp hV hh exclCv badA).dG = -1 := by
  simp only [DueProcess.Verdicts.dG, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [exclCv]

theorem priv_dConv (offf : Bool → Fin 3 × Bool → Bool) : (vV hA hp hV hh privCv offf).dConv = 1 := by
  simp only [DueProcess.Verdicts.dConv, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [privCv]

theorem priv_dHarm : (vV hA hp hV hh privCv privOff).dHarm = 1 := by
  simp only [DueProcess.Verdicts.dHarm, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [privCv, privOff]

theorem privBad_dHarm : (vV hA hp hV hh privCv badA).dHarm = -1 := by
  simp only [DueProcess.Verdicts.dHarm, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [privCv, badA]

end VModels2

theorem exclusion_model :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧
      V.VictimSevere ∧ V.dI = 0 ∧ V.dG = -1 ∧ C.Superior l' l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  have hS : (vV hA one_pos hA two_pos exclCv badA).VictimSevere := ⟨by norm_num [vV], by norm_num [vV]⟩
  refine ⟨_, false, true, vV hA one_pos hA two_pos exclCv badA, Humans3.mk3_badMinority,
    excl_offBad hA one_pos hA two_pos, hS, excl_dI hA one_pos hA two_pos, excl_dG hA one_pos hA two_pos, ?_⟩
  exact DueProcess.Verdicts.liability_beats_exclusion _ (excl_offBad hA one_pos hA two_pos) hS
    (excl_dI hA one_pos hA two_pos) (by rw [excl_dG]; norm_num) (by simp [vV])

theorem victimSevere_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧
      ¬ V.VictimSevere ∧ V.dI = 0 ∧ V.dG = -1 ∧ 0 < V.U ∧ ¬ C.Superior l' l := by
  have hA : (-5 : ℝ) ≤ 0 := by norm_num
  have hV : (0 : ℝ) ≤ 0 := le_rfl
  have hO := excl_offBad hA one_pos hV two_pos
  have hI := excl_dI hA one_pos hV two_pos
  have hG := excl_dG hA one_pos hV two_pos
  have hC : (vV hA one_pos hV two_pos exclCv badA).dConv = -1 := by
    rw [DueProcess.Verdicts.dConv_eq, hI, hG]; norm_num
  have hH : (vV hA one_pos hV two_pos exclCv badA).dHarm = 1 := by
    rw [DueProcess.Verdicts.dHarm_eq _ hO, hG]; norm_num
  have hU : 0 < (vV hA one_pos hV two_pos exclCv badA).U := by
    rw [DueProcess.Verdicts.U, hC, hH]; norm_num [vV]
  have hns := (vV hA one_pos hV two_pos exclCv badA).not_superior_of_D (chooser_min (-5)) (by
    rw [DueProcess.Verdicts.D, hC, hH]; norm_num [vV, DueProcess.Verdicts.lossA, DueProcess.Verdicts.lossV, min_def])
  exact ⟨_, _, _, _, Humans3.mk3_badMinority, hO, fun h => by have := h.start; norm_num [vV] at this, hI, hG, hU, hns⟩

theorem privilege_consistent :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.dConv = 1 ∧
      V.dHarm = 1 ∧ 0 < V.U ∧ C.Superior l' l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  have hC := priv_dConv hA one_pos hA one_pos privOff
  have hH := priv_dHarm hA one_pos hA one_pos
  have hU : 0 < (vV hA one_pos hA one_pos privCv privOff).U := by
    rw [DueProcess.Verdicts.U, hC, hH]
    norm_num [vV]
  have h1 : 0 ≤ (vV hA one_pos hA one_pos privCv privOff).dConv := by rw [hC]; norm_num
  have h2 : 0 ≤ (vV hA one_pos hA one_pos privCv privOff).dHarm := by rw [hH]; norm_num
  exact ⟨_, _, _, _, Humans3.mk3_badMinority, hC, hH, hU, DueProcess.Verdicts.privilege_superior _ h1 h2 hU⟩

theorem privilege_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.dConv = 1 ∧
      V.dHarm = -1 ∧ (∀ l'' ∈ C.feasible, l'' = l ∨ l'' = l') ∧ C.Justified l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  have hC := priv_dConv hA one_pos hA two_pos badA
  have hH := privBad_dHarm hA one_pos hA two_pos
  have hns := (vV hA one_pos hA two_pos privCv badA).not_superior_of_U (by
    rw [DueProcess.Verdicts.U, hC, hH]
    simp [vV])
  refine ⟨_, false, true, _, Humans3.mk3_badMinority, hC, hH,
    fun l _ => by cases l; exacts [Or.inl rfl, Or.inr rfl], Set.mem_univ _, fun l _ hl => ?_⟩
  cases l
  · exact superior_irrefl _ hl
  · exact hns hl

noncomputable def ssG : Fin 3 → ℝ := ![3, 2, 1]

noncomputable def ssI : Fin 3 → ℝ := ![1, 2, 3]

theorem seidmann_stein_consistent :
    convSet ssG ssI 1 1 (11 / 20) = {0} ∧ convSet ssG ssI (1 + (1 - 1 / 2) * 2) 1 (11 / 20) = {0, 1} ∧
      (1 / 2 : ℝ) + (1 - 1 / 2) * (5 / 6) < 1 ∧ (1 / 2 : ℝ) < 1 / 2 + (1 - 1 / 2) * (1 / 2) ∧
      ∑ e ∈ convSet ssG ssI 1 1 (11 / 20), ssI e <
        ∑ e ∈ convSet ssG ssI (1 + (1 - 1 / 2) * 2) 1 (11 / 20), ssI e := by
  have h1 : convSet ssG ssI 1 1 (11 / 20) = {0} := by
    ext e
    fin_cases e <;> norm_num [convSet, postS, ssG, ssI]
  have h2 : convSet ssG ssI (1 + (1 - 1 / 2) * 2) 1 (11 / 20) = {0, 1} := by
    ext e
    fin_cases e <;> norm_num [convSet, postS, ssG, ssI]
  refine ⟨h1, h2, by norm_num, by norm_num, ?_⟩
  rw [h1, h2]
  norm_num [ssI]

@[deprecated (since := "2026-12-11")] alias fin3_succ_ne := Worlds.fin3_succ_ne
@[deprecated (since := "2026-12-11")] alias mk3 := Worlds.Humans3.mk3
@[deprecated (since := "2026-12-11")] alias mk3_badMinority := Worlds.Humans3.mk3_badMinority

end Models

@[deprecated (since := "2026-12-11")] alias sum_pI := DueProcess.Trial.sum_pI
@[deprecated (since := "2026-12-11")] alias Verdicts := DueProcess.Verdicts
@[deprecated (since := "2026-12-11")] alias Verdicts.dConv := DueProcess.Verdicts.dConv
@[deprecated (since := "2026-12-11")] alias Verdicts.dHarm := DueProcess.Verdicts.dHarm
@[deprecated (since := "2026-12-11")] alias Verdicts.lossA := DueProcess.Verdicts.lossA
@[deprecated (since := "2026-12-11")] alias Verdicts.lossV := DueProcess.Verdicts.lossV
@[deprecated (since := "2026-12-11")] alias Verdicts.D := DueProcess.Verdicts.D
@[deprecated (since := "2026-12-11")] alias Verdicts.U := DueProcess.Verdicts.U
@[deprecated (since := "2026-12-11")] alias Verdicts.D_id := DueProcess.Verdicts.D_id
@[deprecated (since := "2026-12-11")] alias Verdicts.outside := DueProcess.Verdicts.outside
@[deprecated (since := "2026-12-11")] alias Verdicts.delta_eq := DueProcess.Verdicts.delta_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.lossA_nonneg := DueProcess.Verdicts.lossA_nonneg
@[deprecated (since := "2026-12-11")] alias Verdicts.lossV_nonneg := DueProcess.Verdicts.lossV_nonneg
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_D := DueProcess.Verdicts.superior_of_D
@[deprecated (since := "2026-12-11")] alias Verdicts.prefers_of_D := DueProcess.Verdicts.prefers_of_D
@[deprecated (since := "2026-12-11")] alias Verdicts.not_superior_of_D := DueProcess.Verdicts.not_superior_of_D
@[deprecated (since := "2026-12-11")] alias Verdicts.not_superior_of_U := DueProcess.Verdicts.not_superior_of_U
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_both := DueProcess.Verdicts.superior_of_both
@[deprecated (since := "2026-12-11")] alias Verdicts.Severe := DueProcess.Verdicts.Severe
@[deprecated (since := "2026-12-11")] alias Verdicts.VictimSevere := DueProcess.Verdicts.VictimSevere
@[deprecated (since := "2026-12-11")] alias Verdicts.bound_identity := DueProcess.Verdicts.bound_identity
@[deprecated (since := "2026-12-11")] alias Verdicts.bound_severe := DueProcess.Verdicts.bound_severe
@[deprecated (since := "2026-12-11")] alias Verdicts.bound_victimSevere := DueProcess.Verdicts.bound_victimSevere
@[deprecated (since := "2026-12-11")] alias Verdicts.D_nonneg_of_bound := DueProcess.Verdicts.D_nonneg_of_bound
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_severe := DueProcess.Verdicts.superior_of_severe
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_victimSevere := DueProcess.Verdicts.superior_of_victimSevere
@[deprecated (since := "2026-12-11")] alias Verdicts.prefers_iff_of_severe := DueProcess.Verdicts.prefers_iff_of_severe
@[deprecated (since := "2026-12-11")] alias Verdicts.dG := DueProcess.Verdicts.dG
@[deprecated (since := "2026-12-11")] alias Verdicts.dI := DueProcess.Verdicts.dI
@[deprecated (since := "2026-12-11")] alias Verdicts.OffBad := DueProcess.Verdicts.OffBad
@[deprecated (since := "2026-12-11")] alias Verdicts.dConv_eq := DueProcess.Verdicts.dConv_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.dHarm_eq := DueProcess.Verdicts.dHarm_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.U_eq := DueProcess.Verdicts.U_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.silence_superior := DueProcess.Verdicts.silence_superior
@[deprecated (since := "2026-12-11")] alias Verdicts.silence_not_superior := DueProcess.Verdicts.silence_not_superior
@[deprecated (since := "2026-12-11")] alias Verdicts.liability_beats_exclusion := DueProcess.Verdicts.liability_beats_exclusion
@[deprecated (since := "2026-12-11")] alias Verdicts.privilege_superior := DueProcess.Verdicts.privilege_superior

end Lex.Evidence
