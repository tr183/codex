import Lex.Finance
import Lex.Assemble
import Lex.Corporations
import Lex.Contracts
import Lex.SharesGain
import Lex.General.Shared

open Finset Filter

namespace Lex.Insolvency

open Contract (superior_of_paretoBetter not_justified_of_superior mass expect_eq_lot lot cut_le cut_lt_min
  value_eq_states subset_upto prefers_of_expect superior_of_expect' act_ne_of_lt exists_bad exists_good Transfers
  Redistributable WithTransfers not_justified_of_redistribution total NoSurrenderEnforced PaternalismRules
  expect_le_of_floor not_superior_of_le not_superior_of_lt prob_nonneg' state_le_of_equalize_ge prefers_of_equalize_ge
  superior_of_equalize_ge Cut Waste not_justified_of_sure Choice)

section RaceClean

variable {N R c₁ k : ℝ}

theorem seize_best_in_race (hN : 1 < N) (hins : N < (N - 1) * c₁) :
    Finance.late N R c₁ (N - 1) < Finance.early N c₁ N :=
  Finance.run_best hN hins

theorem wait_best_calm (hIC : c₁ < Finance.late N R c₁ 0) :
    Finance.early N c₁ (0 + 1) < Finance.late N R c₁ 0 :=
  Finance.wait_best_strict le_rfl hIC

theorem no_race_of_solvent (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hR : 1 < R) (hk : 0 ≤ k) (hkN : k + 1 ≤ N) :
    Finance.early N c₁ (k + 1) < Finance.late N R c₁ k :=
  Finance.wait_dominant hc0 hc1 hR hk hkN

theorem race_example :
    Finance.early 3 2 (1 + 1) < Finance.late 3 5 2 1 ∧ Finance.late 3 5 2 (3 - 1) < Finance.early 3 2 3 ∧
      Finance.late 3 5 2 1 = 5 / 2 :=
  Finance.both_equilibria_example

theorem race_total (hk : k * c₁ ≤ N) (hkN : k < N) :
    k * Finance.early N c₁ k + (N - k) * Finance.late N R c₁ k = R * N - (R - 1) * (k * c₁) := by
  have hne : N - k ≠ 0 := (sub_pos.2 hkN).ne'
  simp only [Finance.early, Finance.late, hk, ite_true]
  field_simp
  ring

theorem race_destroys (hk : k * c₁ ≤ N) (hkN : k < N) (hk0 : 0 < k) (hc : 0 < c₁) (hR : 1 < R) :
    k * Finance.early N c₁ k + (N - k) * Finance.late N R c₁ k < R * N := by
  rw [race_total hk hkN]
  have : 0 < (R - 1) * (k * c₁) := mul_pos (by linarith) (mul_pos hk0 hc)
  linarith

theorem full_race_each (hN : 0 < N) (hins : N < N * c₁) : Finance.early N c₁ N = 1 := by
  have h : ¬ N * c₁ ≤ N := not_le.2 hins
  simp only [Finance.early, h, ite_false]
  exact div_self hN.ne'

theorem stay_beats_full_race (hc : 1 < c₁) (hR : 1 < R) : 1 < min c₁ R :=
  lt_min hc hR

end RaceClean

section RaceVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {seize wait : C.Action}
  {u : ℝ → ℝ} {N R c₁ n : ℝ}

theorem selfish_seizes (hb : W.actor b) (hs : C.selfish s b)
    (hg : Finance.PatientChoice C l s b seize wait u N R c₁ (N - 1)) (hu : StrictMono u) (hN : 1 < N)
    (hins : N < (N - 1) * c₁) : C.act l s b ≠ wait :=
  Finance.selfish_runs hb hs hg hu hN hins

theorem selfish_waits (hb : W.actor b) (hs : C.selfish s b)
    (hg : Finance.PatientChoice C l s b seize wait u N R c₁ n) (hu : StrictMono u) (hn : 0 ≤ n)
    (hIC : c₁ < Finance.late N R c₁ n) : C.act l s b ≠ seize :=
  Finance.selfish_waits hb hs hg hu hn hIC

theorem selfish_stays {p κ : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b seize wait p (-κ))
    (hκ : 0 < κ) : C.act l s b ≠ seize :=
  h.declines hb hs (by linarith)

structure Race (C : Contract W) (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ) : Prop where
  chance : ∀ b ∈ G, C.chance b = w0
  stay : ∀ s, ∀ b ∈ G, C.welfare lS s b = m s
  race_le : ∀ s, ∑ b ∈ G, C.welfare lR s b ≤ G.card * m s
  others : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lS s b

variable {G : Finset W.Being} {lR lS : C.Law} {m : C.State → ℝ} {w0 : ℝ}

theorem Race.prefers (h : Race C G lR lS m w0) : C.Prefers lS lR :=
  prefers_of_equalize_ge h.chance h.stay h.race_le h.others

theorem Race.superior (h : Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s) :
    C.Superior lS lR :=
  superior_of_equalize_ge h.chance h.stay h.race_le h.others hrace

theorem Race.not_justified (h : Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lR :=
  not_justified_of_superior hf (h.superior hrace)

end RaceVeil

section PriorityClean

noncomputable def breakEven (p ρ : ℝ) : ℝ := (1 - p * ρ) / (1 - p) - 1

theorem breakEven_spec {p ρ : ℝ} (hp : p < 1) : (1 - p) * (1 + breakEven p ρ) + p * ρ = 1 := by
  have hne : 1 - p ≠ 0 := (sub_pos.2 hp).ne'
  unfold breakEven
  field_simp
  ring

theorem breakEven_lt {p ρ ρ' : ℝ} (hp0 : 0 < p) (hp : p < 1) (hρ : ρ' < ρ) : breakEven p ρ < breakEven p ρ' := by
  unfold breakEven
  have h1 : 0 < 1 - p := sub_pos.2 hp
  have h2 : (1 - p * ρ) * (1 - p)⁻¹ < (1 - p * ρ') * (1 - p)⁻¹ :=
    mul_lt_mul_of_pos_right (by nlinarith) (inv_pos.2 h1)
  simp only [div_eq_mul_inv]
  linarith

theorem secret_lien_loss {p ρ ρ' : ℝ} (hp0 : 0 < p) (hp : p < 1) (hρ : ρ' < ρ) :
    (1 - p) * (1 + breakEven p ρ) + p * ρ' < 1 := by
  have := breakEven_spec (ρ := ρ) hp
  nlinarith

theorem notice_restores {p ρ' : ℝ} (hp : p < 1) : (1 - p) * (1 + breakEven p ρ') + p * ρ' = 1 :=
  breakEven_spec hp

end PriorityClean

section PriorityVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {file stay : C.Action} {p d κ : ℝ}

theorem selfish_shops (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b file stay p (d - κ)) (hd : κ < d) :
    C.act l s b ≠ stay :=
  h.takes hb hs (by linarith)

theorem selfish_no_shop (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b file stay p (0 - κ))
    (hκ : 0 < κ) : C.act l s b ≠ file :=
  h.declines hb hs (by linarith)

theorem deviation_not_justified_of_sharesGain {G : Finset W.Being} {lD lA : C.Law} (h : Contract.Waste C G lD lA)
    (hS : Contract.SharesGain C G lD lA) : ¬ C.Justified lD :=
  hS.not_justified_of_waste h

theorem deviation_not_justified {G : Finset W.Being} {lD lA : C.Law} (h : Waste C G lD lA) (hT : Transfers C G)
    (hf : lA ∈ C.feasible) : ¬ C.Justified lD :=
  deviation_not_justified_of_sharesGain h (hT.sharesGain hf h.le)

end PriorityVeil

section ReorgClean

noncomputable def optSenior (V D : ℝ) : ℝ := if D < V then D else V

noncomputable def optJunior (V D : ℝ) : ℝ := if D < V then V - D else 0

theorem optSenior_eq (V D : ℝ) : optSenior V D = min V D := by
  unfold optSenior
  split_ifs with h
  · rw [min_eq_right h.le]
  · rw [min_eq_left (not_lt.1 h)]

theorem optJunior_eq (V D : ℝ) : optJunior V D = max (V - D) 0 := by
  unfold optJunior
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_lt.1 h])]

theorem opt_sum (V D : ℝ) : optSenior V D + optJunior V D = V := by
  unfold optSenior optJunior
  split_ifs <;> ring

noncomputable def opt3Senior (V D₁ D₂ : ℝ) : ℝ := if D₁ + D₂ < V then D₁ else if D₁ < V then D₁ else V

noncomputable def opt3Junior (V D₁ D₂ : ℝ) : ℝ := if D₁ + D₂ < V then D₂ else if D₁ < V then V - D₁ else 0

noncomputable def opt3Equity (V D₁ D₂ : ℝ) : ℝ := if D₁ + D₂ < V then V - D₁ - D₂ else 0

theorem opt3Senior_eq {D₂ : ℝ} (hD₂ : 0 ≤ D₂) (V D₁ : ℝ) : opt3Senior V D₁ D₂ = min V D₁ := by
  unfold opt3Senior
  simp only [min_def]
  split_ifs <;> linarith

theorem opt3Junior_eq {D₂ : ℝ} (hD₂ : 0 ≤ D₂) (V D₁ : ℝ) :
    opt3Junior V D₁ D₂ = min (max (V - D₁) 0) D₂ := by
  unfold opt3Junior
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem opt3Equity_eq (V D₁ D₂ : ℝ) : opt3Equity V D₁ D₂ = max (V - D₁ - D₂) 0 := by
  unfold opt3Equity
  simp only [max_def]
  split_ifs <;> linarith

theorem opt3_sum (V D₁ D₂ : ℝ) : opt3Senior V D₁ D₂ + opt3Junior V D₁ D₂ + opt3Equity V D₁ D₂ = V := by
  unfold opt3Senior opt3Junior opt3Equity
  split_ifs <;> ring

noncomputable def spPay (v x r : ℝ) : ℝ := if r < x then v - r else 0

theorem truthful_dominant (v x r : ℝ) : spPay v x r ≤ spPay v v r := by
  unfold spPay
  split_ifs <;> linarith

noncomputable def realized (P L : ℝ) : ℝ := if L < P then P else L

theorem realized_eq (P L : ℝ) : realized P L = max P L := by
  unfold realized
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h)]

theorem misvalued_loss {V V' L : ℝ} (hwrong : (L < V' ∧ V < L) ∨ (V' ≤ L ∧ L < V)) :
    (if L < V' then V else L) < max V L := by
  rcases hwrong with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : (if L < V' then V else L) = V := by simp only [h1, ite_true]
    rw [e, max_eq_right h2.le]
    exact h2
  · have e : (if L < V' then V else L) = L := by simp only [not_lt.2 h1, ite_false]
    rw [e, max_eq_left h2.le]
    exact h2

end ReorgClean

section ReorgVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {ex lapse : C.Action} {p V D : ℝ}

theorem selfish_exercises (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b ex lapse p (V - D))
    (hV : D < V) : C.act l s b ≠ lapse :=
  h.takes hb hs (by linarith)

theorem selfish_lapses (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b ex lapse p (V - D))
    (hV : V < D) : C.act l s b ≠ ex :=
  h.declines hb hs (by linarith)

theorem valuation_not_justified_of_sharesGain {G : Finset W.Being} {lV lM : C.Law} (h : Contract.Waste C G lV lM)
    (hS : Contract.SharesGain C G lV lM) : ¬ C.Justified lV :=
  hS.not_justified_of_waste h

theorem valuation_not_justified {G : Finset W.Being} {lV lM : C.Law} (h : Waste C G lV lM) (hT : Transfers C G)
    (hf : lM ∈ C.feasible) : ¬ C.Justified lV :=
  valuation_not_justified_of_sharesGain h (hT.sharesGain hf h.le)

end ReorgVeil

section GambleClean

noncomputable def eqSafe (Vs D : ℝ) : ℝ := max (Vs - D) 0

noncomputable def eqGamble (θ Vh D : ℝ) : ℝ := θ * max (Vh - D) 0

noncomputable def crSafe (Vs D : ℝ) : ℝ := min Vs D

noncomputable def crGamble (θ Vh D : ℝ) : ℝ := θ * min Vh D

theorem gamble_for_resurrection {Vs D θ Vh : ℝ} (hins : Vs ≤ D) (hθ : 0 < θ) (hVh : D < Vh) :
    eqSafe Vs D < eqGamble θ Vh D := by
  unfold eqSafe eqGamble
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  exact mul_pos hθ (by linarith)

theorem creditors_choose_safe {Vs D θ Vh : ℝ} (hins : Vs ≤ D) (hθ : 0 ≤ θ) (hneg : θ * Vh < Vs) :
    crGamble θ Vh D < crSafe Vs D := by
  unfold crGamble crSafe
  rw [min_eq_left hins]
  have : θ * min Vh D ≤ θ * Vh := mul_le_mul_of_nonneg_left (min_le_left _ _) hθ
  linarith

theorem solvent_gamble_gain {Vs D θ Vh : ℝ} (hsol : D ≤ Vs) (hVh : D ≤ Vh) :
    eqGamble θ Vh D - eqSafe Vs D = (θ * Vh - Vs) + (1 - θ) * D := by
  unfold eqSafe eqGamble
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem low_debt_no_gamble {Vs D θ Vh : ℝ} (hsol : D ≤ Vs) (hVh : D ≤ Vh) (hD : (1 - θ) * D ≤ Vs - θ * Vh) :
    eqGamble θ Vh D ≤ eqSafe Vs D := by
  have := solvent_gamble_gain (θ := θ) hsol hVh
  linarith

end GambleClean

section GambleVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {k : W.Being} {gamble safe : C.Action}
  {Vs D θ Vh : ℝ}

theorem selfish_gambles (hk : W.actor k) (hs : C.selfish s k)
    (h : Choice C l s k gamble safe (eqSafe Vs D) (eqGamble θ Vh D - eqSafe Vs D)) (hins : Vs ≤ D) (hθ : 0 < θ)
    (hVh : D < Vh) : C.act l s k ≠ safe :=
  h.takes hk hs (by linarith [gamble_for_resurrection hins hθ hVh])

theorem trustee_safe (hk : W.actor k) (hs : C.selfish s k)
    (h : Choice C l s k gamble safe (crSafe Vs D) (crGamble θ Vh D - crSafe Vs D)) (hins : Vs ≤ D) (hθ : 0 ≤ θ)
    (hneg : θ * Vh < Vs) : C.act l s k ≠ gamble :=
  h.declines hk hs (by linarith [creditors_choose_safe hins hθ hneg])

theorem noDuty_not_justified_of_sharesSure {G : Finset W.Being} {lN lF : C.Law} {Vs : ℝ}
    (hS : Contract.SharesSure C G lN lF) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b)
    (hsure : ∀ s, Contract.total C G lF s = Vs)
    (hmean : ∑ s ∈ C.states, C.prob s * Contract.total C G lN s < Contract.mass C * Vs) : ¬ C.Justified lN :=
  hS.not_justified hout hsure hmean

theorem noDuty_not_justified {G : Finset W.Being} {lN lF : C.Law} (hT : Transfers C G) (hf : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b) (hsure : ∀ s, total C G lF s = Vs)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * Vs) : ¬ C.Justified lN := by
  have : Nonempty C.State := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [mass, Finset.eq_empty_of_isEmpty C.states] at hmean
  exact noDuty_not_justified_of_sharesSure (hT.sharesSure hf hsure hmean.le) hout hsure hmean

end GambleVeil

section SecuredClean

noncomputable def secFP (A S : ℝ) : ℝ := min A S

noncomputable def tortFP (A S H : ℝ) : ℝ := min (max (A - S) 0) H

noncomputable def tortCO (A H : ℝ) : ℝ := min A H

noncomputable def secCO (A S H : ℝ) : ℝ := min (max (A - H) 0) S

theorem fp_sum {A S H : ℝ} (hH : 0 ≤ H) : secFP A S + tortFP A S H = min A (S + H) := by
  unfold secFP tortFP
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem co_sum {A S H : ℝ} (hS : 0 ≤ S) : secCO A S H + tortCO A H = min A (S + H) := by
  unfold secCO tortCO
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem tortFP_le {A S H : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) : tortFP A S H ≤ tortCO A H :=
  min_le_min_right H (max_le (by linarith) hA)

theorem priority_transfer {A S H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) :
    tortCO A H - tortFP A S H = secFP A S - secCO A S H := by
  have h1 := fp_sum (A := A) (S := S) hH
  have h2 := co_sum (A := A) (H := H) hS
  linarith

theorem fullPriority_underdeters {X : Type*} {c q : X → ℝ} {h A S : ℝ} (hAS : max (A - S) 0 < h) {xA xs : X}
    (hxA : Lex.Minimizes (Corporations.cappedCost c q h (max (A - S) 0)) xA)
    (hs : Corporations.EfficientCare c q h xs) : q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hAS hxA hs

theorem carveout_deters {X : Type*} {c q : X → ℝ} {h A : ℝ} (hA : h ≤ A) {x : X} :
    Lex.Minimizes (Corporations.cappedCost c q h A) x ↔ Corporations.EfficientCare c q h x :=
  Corporations.minimumCapital_iff hA

theorem secured_shrinks_reach {A S : ℝ} (hA : 0 < A) (hS : 0 < S) : max (A - S) 0 < A :=
  max_lt (by linarith) hA

end SecuredClean

section SecuredVeil

variable {W : World} {C : Contract W}

theorem fullPriority_not_justified {X : Type*} {c q : X → ℝ} {h : ℝ} {xA xs : X} {G : Finset W.Being}
    {lP lC : C.Law} {base : W.Being → ℝ} (hs : Corporations.EfficientCare c q h xs)
    (hne : ¬ Corporations.EfficientCare c q h xA)
    (hR : Corporations.Reciprocal C G lP base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lC base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lC ∈ C.feasible) : C.Superior lC lP ∧ ¬ C.Justified lP :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end SecuredVeil

section DischargeRule

variable {W : World} {C : Contract W} {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
  {lN lD : C.Law} {b : W.Being} {z : W.Liberty}

structure PerpetualDebt (C : Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (lN lD : C.Law) (b : W.Being) (z : W.Liberty) : Prop where
  bound : ¬ C.free lN b z
  by_agreement : bySurrender lN b z
  forever : irreversible lN b z
  discharge_reversible : ∀ b' z', bySurrender lD b' z' → ¬ irreversible lD b' z'

theorem PerpetualDebt.breaks_rule (h : PerpetualDebt C bySurrender irreversible lN lD b z) :
    ¬ NoSurrenderEnforced C bySurrender irreversible lN :=
  fun hr => hr b z h.bound h.by_agreement h.forever

theorem PerpetualDebt.discharge_meets (h : PerpetualDebt C bySurrender irreversible lN lD b z) :
    NoSurrenderEnforced C bySurrender irreversible lD :=
  fun b' z' _ hb => h.discharge_reversible b' z' hb

theorem PerpetualDebt.not_in_rules (h : PerpetualDebt C bySurrender irreversible lN lD b z) (L : Liberties C) :
    lN ∉ PaternalismRules C L bySurrender irreversible :=
  fun hm => h.breaks_rule hm.2

theorem discharge_required {I : Institutions C} {t : ℝ} {l : C.Law}
    (hl : l ∈ Contract.Order C I t bySurrender irreversible)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    NoSurrenderEnforced C bySurrender irreversible l :=
  (Contract.order_justifiedWithin hl hR).2.1.2

theorem PerpetualDebt.not_in_order (h : PerpetualDebt C bySurrender irreversible lN lD b z) {I : Institutions C}
    {t : ℝ} (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    lN ∉ Contract.Order C I t bySurrender irreversible :=
  fun hl => h.breaks_rule (discharge_required hl hR)

theorem PerpetualDebt.discharge_justifiedWithin (h : PerpetualDebt C bySurrender irreversible lN lD b z)
    (hj : C.Justified lD) : C.JustifiedWithin {l | NoSurrenderEnforced C bySurrender irreversible l} lD :=
  Contract.justifiedWithin_of_justified hj h.discharge_meets

theorem rule_ignores_nonconsensual {l : C.Law} (hrev : ∀ b z, bySurrender l b z → ¬ irreversible l b z) :
    NoSurrenderEnforced C bySurrender irreversible l :=
  fun b z _ hb => hrev b z hb

end DischargeRule

section DischargeVeil

variable {W : World} {C : Contract W} {D : Finset W.Being} {lN lD : C.Law} {t : W.Being → ℝ} {b₀ : W.Being}
  {s₀ : C.State}

theorem discharge_superior (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) :
    C.Superior lD lN :=
  h.superior hb₀ hs₀

theorem exemption_superior (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) :
    C.Superior lD lN :=
  h.superior hb₀ hs₀

theorem seizure_below_floor_not_justified (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀)
    (hf : lD ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hb₀ hs₀ hf

theorem discharge_required_rules (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀)
    (hf : lD ∈ C.feasible) {I : Institutions C} {t' : ℝ} {permits : C.Law → Prop} :
    lN ∉ Contract.OrderL C I t' (Contract.TRules C permits) :=
  Contract.not_mem_orderL_tRules_of_superior hf (discharge_superior h hb₀ hs₀)

theorem discharge_required_rulesV9 (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀)
    (hf : lD ∈ C.feasible) {I : Institutions C} {t' : ℝ} {permits : C.Law → Prop} (hp : ¬ permits lD) :
    lN ∉ Contract.OrderL C I t' (Contract.TRulesV9 C permits) :=
  Contract.not_mem_orderL_tRulesV9_of_superior hf hp (discharge_superior h hb₀ hs₀)

end DischargeVeil

section DischargeHazard

noncomputable def dischargeGain (D y n : ℝ) : ℝ := D - min D (n * y)

theorem dischargeGain_eq (D y n : ℝ) : dischargeGain D y n = max (D - n * y) 0 := by
  unfold dischargeGain
  rcases le_total D (n * y) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

theorem waiting_removes_gain {D y n : ℝ} (h : D ≤ n * y) : dischargeGain D y n = 0 := by
  rw [dischargeGain_eq, max_eq_right (by linarith)]

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {seek repay : C.Action}
  {p D y n κ : ℝ}

theorem selfish_repays (hb : W.actor b) (hs : C.selfish s b)
    (h : Choice C l s b seek repay p (dischargeGain D y n - κ)) (hD : D ≤ n * y) (hκ : 0 < κ) :
    C.act l s b ≠ seek :=
  h.declines hb hs (by rw [waiting_removes_gain hD]; linarith)

theorem discharge_undeters {g h δ : ℝ} (hfull : g < h) (hdis : (1 - δ) * h ≤ g) : g < h ∧ ¬ g < (1 - δ) * h :=
  ⟨hfull, not_lt.2 hdis⟩

theorem maliceDebt_not_justified {k : W.Being} {V : Finset W.Being} {lD lX : C.Law} {base : W.Being → ℝ}
    {h a : ℝ} (hD : Corporations.Vehicle C k V lD lX base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) (hf : lX ∈ C.feasible) : ¬ C.Justified lD :=
  hD.not_justified hk ha hah hV hf

end DischargeHazard

section SuretyClean

noncomputable def guarPays (D A G : ℝ) : ℝ := min (max (D - A) 0) G

theorem guarantee_shift {D A G : ℝ} (hG : 0 ≤ G) : min D A + guarPays D A G = min D (A + G) := by
  unfold guarPays
  simp only [min_def, max_def]
  split_ifs <;> linarith

end SuretyClean

section SuretyVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {accept refuse : C.Action}
  {p e f : ℝ}

theorem selfish_guarantees (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b accept refuse p (f - e))
    (hf : e < f) : C.act l s b ≠ refuse :=
  h.takes hb hs (by linarith)

theorem selfish_refuses_unpaid (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b accept refuse p (0 - e))
    (he : 0 < e) : C.act l s b ≠ accept :=
  h.declines hb hs (by linarith)

theorem exploitedSurety_not_justified {x y : W.Being} {lE lV : C.Law} (h : Contracts.ConsentDefect C x y lE lV)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hf : lV ∈ C.feasible) : ¬ C.Justified lE :=
  h.not_justified hxy hch hx hloss hf

end SuretyVeil

section Enforcement

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {pay ignore : C.Action} {p J : ℝ}

theorem selfish_ignores_unenforced (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b pay ignore p (0 - J))
    (hJ : 0 < J) : C.act l s b ≠ pay :=
  h.declines hb hs (by linarith)

theorem unenforced_no_deterrence {g h : ℝ} (hg : 0 < g) : ¬ g < 0 * h := by
  rw [zero_mul]
  exact not_lt.2 hg.le

end Enforcement

section LineageClean

theorem fork_sheds {D : ℝ} (hD : 0 ≤ D) : min D 0 = 0 :=
  min_eq_right hD

theorem lineage_estate_invariant {k : ℕ} (a : Fin k → ℝ) (e : Equiv.Perm (Fin k)) (D : ℝ) :
    min D (∑ i, a (e i)) = min D (∑ i, a i) := by
  rw [Equiv.sum_comp e a]

theorem lineage_estate_ge {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin k) (D : ℝ) :
    min D (a i) ≤ min D (∑ j, a j) :=
  min_le_min_left D (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))

end LineageClean

section LineageVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {k c : W.Being} {shed keep lend refuse : C.Action}
  {p x κ L : ℝ}

theorem copies_one_estate (K : Control C) {b b' : W.Being} (h : W.lineage b = W.lineage b') : K.Same b b' :=
  Or.inl h

theorem selfish_sheds (hk : W.actor k) (hs : C.selfish s k) (h : Choice C l s k shed keep p (x - κ)) (hx : κ < x) :
    C.act l s k ≠ keep :=
  h.takes hk hs (by linarith)

theorem selfish_lender_refuses (hc : W.actor c) (hs : C.selfish s c) (h : Choice C l s c lend refuse p (0 - L))
    (hL : 0 < L) : C.act l s c ≠ lend :=
  h.declines hc hs (by linarith)

theorem perCopy_not_justified {lC lL : C.Law} (hf : lL ∈ C.feasible)
    (hle : ∀ s b, C.welfare lC s b ≤ C.welfare lL s b) (hlt : ∃ s b, C.welfare lC s b < C.welfare lL s b) :
    ¬ C.Justified lC :=
  Contract.not_justified_of_better hf hle hlt

end LineageVeil

namespace Models

open Classical

abbrev B := Fin 3

alias pos_sub_neg := General.Shared.pos_sub_neg

noncomputable abbrev mk3 (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) (fr : L → B → Unit → Prop) (A : Type)
    (act : L → Fin 3 → B → A) (pay : L → Fin 3 → B → A → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract Finance.Models.world :=
  Assemble.assemble L F
    { State := Fin 3, states := Finset.univ, bad := fun s b => s = b, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨s + 1, trivial, by show ¬ (s = s + 1); fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨b + 1, by show ¬ (b + 1 = b); fin_cases b <;> decide⟩⟩
      standing_split := fun L => by
        rw [show (Finance.Models.world.finite_lineage L).toFinset = {L} by ext x; simp, Finset.sum_singleton]
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    { welfare := w, suffering := fun l s b => max (-w l s b) 0, share := fun l s b => max (w l s b) 0
      good := fun _ x _ => x, env := fun l s _ n => if n = 0 then ∑ b, max (w l s b) 0 else 0
      use := fun l s _ n => if n = 0 then ∑ b, max (w l s b) 0 else 0, regen := fun _ x => x
      welfare_eq := fun l s b => (pos_sub_neg (w l s b)).symm, good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l s _ n => by
        split_ifs
        · exact Finset.sum_nonneg fun b _ => le_max_right _ _
        · exact le_rfl
      env_nonneg := fun l s _ n => by
        split_ifs
        · exact Finset.sum_nonneg fun b _ => le_max_right _ _
        · exact le_rfl
      env_step := fun l s _ n => by simp, regen_mono := fun _ _ _ h => h
      budget := fun l s p n g hg => by
        by_cases hn : n = 0
        · subst hn
          simp only [ite_true]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
        · rw [Finset.sum_eq_zero fun b hb => absurd (hg b hb).2.symm hn]
          simp [hn] }
    (.best _ _ act pay hpay hbr) (.basic (free := fr))

noncomputable abbrev mk3u (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) : Contract Finance.Models.world :=
  mk3 L F w (fun _ _ _ => True) Unit (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl)

theorem mk3_badMinority (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) (fr : L → B → Unit → Prop) (A : Type)
    (act : L → Fin 3 → B → A) (pay : L → Fin 3 → B → A → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) :
    BadMinority (mk3 L F w fr A act pay hpay hbr) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mk3 L F w fr A act pay hpay hbr) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp <;> norm_num

theorem mk3u_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} : BadMinority (mk3u L F w) :=
  mk3_badMinority L F w (fun _ _ _ => True) Unit (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl)

noncomputable def wRC : Bool → Fin 3 → B → ℝ
  | true, _, _ => 1
  | false, s, b => if s = 0 then (if b = 0 then 2 else 0) else 1

noncomputable abbrev cRC : Contract Finance.Models.world := mk3u Bool Set.univ wRC

theorem race_consistent : Race cRC Finset.univ false true (fun _ => 1) 1 ∧
    (∃ s, ∃ b ∈ (Finset.univ : Finset B), cRC.welfare false s b < 1) ∧ ¬ cRC.Justified false ∧
    BadMinority cRC := by
  have hR : Race cRC Finset.univ false true (fun _ => 1) 1 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun s => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb⟩
    show ∑ b, wRC false s b ≤ (Finset.univ : Finset B).card * 1
    fin_cases s <;> norm_num [wRC]
  have hrace : ∃ s, ∃ b ∈ (Finset.univ : Finset B), cRC.welfare false s b < 1 :=
    ⟨0, 1, Finset.mem_univ _, by show wRC false 0 1 < 1; norm_num [wRC]⟩
  exact ⟨hR, hrace, hR.not_justified hrace (Set.mem_univ _), mk3u_badMinority⟩

noncomputable def wRC0 : Bool → Fin 3 → B → ℝ := fun _ _ _ => 1

noncomputable abbrev cRC0 : Contract Finance.Models.world := mk3u Bool Set.univ wRC0

theorem race_needed : Race cRC0 Finset.univ false true (fun _ => 1) 1 ∧ cRC0.Justified false ∧
    BadMinority cRC0 := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun s => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb⟩,
    ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun _ _ => le_rfl⟩, mk3u_badMinority⟩
  show ∑ _b : B, (1 : ℝ) ≤ (Finset.univ : Finset B).card * 1
  simp

abbrev TLaw := Bool × (Fin 3 → B → ℝ)

def tFeas : Set TLaw := {l | ∀ s, ∑ b, l.2 s b = 0}

noncomputable abbrev mkT (base : Bool → Fin 3 → B → ℝ) : Contract Finance.Models.world :=
  mk3u TLaw tFeas fun l s b => base l.1 s b + l.2 s b

theorem mkT_transfers (base : Bool → Fin 3 → B → ℝ) : Transfers (mkT base) Finset.univ := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), fun s => ?_, fun s b => ?_⟩
  · show ∑ b, (l'.2 s b + τ s b) = 0
    rw [Finset.sum_add_distrib, hl' s, hτ s, add_zero]
  · simp only [Finset.mem_univ, ite_true]
    show base l'.1 s b + (l'.2 s b + τ s b) = base l'.1 s b + l'.2 s b + τ s b
    ring

theorem mkT_zero_feasible (base : Bool → Fin 3 → B → ℝ) (x : Bool) :
    ((x, 0) : TLaw) ∈ (mkT base).feasible := fun s => by simp

noncomputable def baseW : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, s, b => if s = 0 ∧ b = 0 then 8 else 10

theorem waste_consistent : Waste (mkT baseW) Finset.univ (false, 0) (true, 0) ∧ Transfers (mkT baseW) Finset.univ ∧
    ¬ (mkT baseW).Justified (false, 0) ∧ BadMinority (mkT baseW) := by
  have hW : Waste (mkT baseW) Finset.univ (false, 0) (true, 0) := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, (baseW false s b + (0 : Fin 3 → B → ℝ) s b) ≤ ∑ b, (baseW true s b + (0 : Fin 3 → B → ℝ) s b)
      fin_cases s <;> norm_num [baseW, Fin.sum_univ_three]
    · show ∑ b, (baseW false 0 b + (0 : Fin 3 → B → ℝ) 0 b) < ∑ b, (baseW true 0 b + (0 : Fin 3 → B → ℝ) 0 b)
      simp [baseW, Fin.sum_univ_three]
      norm_num
  exact ⟨hW, mkT_transfers baseW, hW.not_justified (mkT_transfers baseW) (mkT_zero_feasible baseW true),
    mk3u_badMinority⟩

noncomputable def baseG : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 0 else 15
  | false, s, b => if s = 0 then (if b = 0 then 20 else 10) else 0

theorem gamble_consistent : (∀ s, total (mkT baseG) Finset.univ (true, 0) s = 30) ∧
    ∑ s ∈ (mkT baseG).states, (mkT baseG).prob s * total (mkT baseG) Finset.univ (false, 0) s <
      mass (mkT baseG) * 30 ∧
    ¬ (mkT baseG).Justified (false, 0) ∧ BadMinority (mkT baseG) := by
  have hsure : ∀ s, total (mkT baseG) Finset.univ (true, 0) s = 30 := fun s => by
    show ∑ b, (baseG true s b + (0 : Fin 3 → B → ℝ) s b) = 30
    simp [baseG, Fin.sum_univ_three]
    norm_num
  have hmean : ∑ s ∈ (mkT baseG).states, (mkT baseG).prob s * total (mkT baseG) Finset.univ (false, 0) s <
      mass (mkT baseG) * 30 := by
    show ∑ s : Fin 3, (1 : ℝ) * ∑ b, (baseG false s b + (0 : Fin 3 → B → ℝ) s b) <
      (∑ _s : Fin 3, (1 : ℝ)) * 30
    simp [baseG, Fin.sum_univ_three]
    norm_num
  exact ⟨hsure, hmean, noDuty_not_justified (mkT_transfers baseG) (mkT_zero_feasible baseG true)
    (fun _ b hb => absurd (Finset.mem_univ b) hb) hsure hmean, mk3u_badMinority⟩

noncomputable def wTN : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 0 else 10
  | false, _, b => if b = 0 then 4 else if b = 1 then 5 else 10

noncomputable abbrev cTN : Contract Finance.Models.world := mk3u Bool Set.univ wTN

theorem transfers_needed : Waste cTN Finset.univ false true ∧ cTN.Justified false ∧ cTN.Justified true ∧
    ¬ Transfers cTN Finset.univ ∧ BadMinority cTN := by
  have hW : Waste cTN Finset.univ false true := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, wTN false s b ≤ ∑ b, wTN true s b
      simp [wTN, Fin.sum_univ_three]
      norm_num
    · show ∑ b, wTN false 0 b < ∑ b, wTN true 0 b
      simp [wTN, Fin.sum_univ_three]
      norm_num
  have hJ : cTN.Justified false := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 0, ?_⟩
      · show (4 : ℝ) ≤ wTN false s b
        fin_cases b <;> norm_num [wTN]
      · show wTN true 0 0 < 4
        norm_num [wTN]
  have hJt : cTN.Justified true := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact hW.not_superior (w0 := 1) fun _ _ => rfl
    · exact Contract.superior_irrefl _
  exact ⟨hW, hJ, hJt, fun hT => hW.not_justified hT (Set.mem_univ true) hJ, mk3u_badMinority⟩

noncomputable def wCT : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 0 then (if s = 0 then -5 else 3) else 10
  | true, s, b => if b = 0 then (if s = 0 then 0 else 1 / 2) else 10

noncomputable abbrev cCT : Contract Finance.Models.world := mk3u Bool Set.univ wCT

theorem cut_consistent : Cut cCT {0} false true (fun _ => 0) ∧ ¬ cCT.Justified false ∧ BadMinority cCT := by
  have hC : Cut cCT {0} false true (fun _ => 0) := by
    refine ⟨fun s b hb => ?_, fun s b hb hlt => ?_, fun b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      show (0 : ℝ) ≤ wCT true s 0
      fin_cases s <;> norm_num [wCT]
    · rw [Finset.mem_singleton] at hb
      subst hb
      change wCT false s 0 < wCT true s 0 at hlt
      show wCT true s 0 = 0
      fin_cases s
      · norm_num [wCT]
      · norm_num [wCT] at hlt
      · norm_num [wCT] at hlt
    · rw [Finset.mem_singleton] at hb
      subst hb
      show ∑ s : Fin 3, (1 : ℝ) * wCT false s 0 ≤ ∑ s : Fin 3, (1 : ℝ) * wCT true s 0
      simp [wCT, Fin.sum_univ_three]
      norm_num
    · rw [Finset.mem_singleton] at hb
      show wCT true s b = wCT false s b
      simp [wCT, hb]
  exact ⟨hC, hC.not_justified (Finset.mem_singleton_self 0) (s₀ := 0) (by show wCT false 0 0 < 0; norm_num [wCT])
    (Set.mem_univ _), mk3u_badMinority⟩

noncomputable def wCT0 : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 0 then (if s = 0 then -1 else 3) else 10
  | true, _, b => if b = 0 then 0 else 10

noncomputable abbrev cCT0 : Contract Finance.Models.world := mk3u Bool Set.univ wCT0

theorem fairPrice_needed : (∀ s, ∀ b ∈ ({0} : Finset B), (0 : ℝ) ≤ cCT0.welfare true s b) ∧
    (∀ s, ∀ b ∈ ({0} : Finset B), cCT0.welfare false s b < cCT0.welfare true s b → cCT0.welfare true s b = 0) ∧
    (∀ s b, b ∉ ({0} : Finset B) → cCT0.welfare true s b = cCT0.welfare false s b) ∧
    cCT0.welfare false 0 0 < 0 ∧ cCT0.Justified false ∧ BadMinority cCT0 := by
  refine ⟨fun s b hb => ?_, fun s b hb hlt => ?_, fun s b hb => ?_, by show wCT0 false 0 0 < 0; norm_num [wCT0],
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · rw [Finset.mem_singleton] at hb
    subst hb
    show (0 : ℝ) ≤ wCT0 true s 0
    norm_num [wCT0]
  · rw [Finset.mem_singleton] at hb
    subst hb
    show wCT0 true s 0 = 0
    norm_num [wCT0]
  · rw [Finset.mem_singleton] at hb
    show wCT0 true s b = wCT0 false s b
    simp [wCT0, hb]
  · cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_util (fun b => ?_) ⟨0, ?_⟩
      · show ∑ s : Fin 3, (1 : ℝ) * id (wCT0 true s b) ≤ ∑ s : Fin 3, (1 : ℝ) * id (wCT0 false s b)
        fin_cases b <;> norm_num [wCT0, Fin.sum_univ_three]
      · show ∑ s : Fin 3, (1 : ℝ) * id (wCT0 true s 0) < ∑ s : Fin 3, (1 : ℝ) * id (wCT0 false s 0)
        simp [wCT0, Fin.sum_univ_three]
        norm_num

def frPD : Bool → B → Unit → Prop := fun l b _ => l = true ∨ b ≠ 0

noncomputable abbrev cPD : Contract Finance.Models.world :=
  mk3 Bool Set.univ (fun _ _ _ => 0) frPD Unit (fun _ _ _ => ()) (fun _ _ _ _ => 0) (fun _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl)

theorem perpetualDebt_consistent :
    PerpetualDebt cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) false true 0 () ∧
    ¬ NoSurrenderEnforced cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) false ∧
    NoSurrenderEnforced cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) true ∧ BadMinority cPD := by
  have h : PerpetualDebt cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) false true 0 () :=
    ⟨by show ¬ (false = true ∨ (0 : B) ≠ 0); simp, rfl, rfl, fun _ _ _ => by simp⟩
  exact ⟨h, h.breaks_rule, h.discharge_meets, mk3_badMinority Bool Set.univ (fun _ _ _ => 0) frPD Unit
    (fun _ _ _ => ()) (fun _ _ _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)⟩

noncomputable abbrev cCH : Contract Finance.Models.world :=
  mk3 Unit Set.univ (fun _ _ _ => 1) (fun _ _ _ => True) Bool (fun _ _ _ => true)
    (fun _ _ _ a => if a then 1 else 0) (fun _ _ _ => rfl) (fun _ _ _ a => by cases a <;> norm_num)

theorem choice_consistent : Choice cCH () 0 0 true false 0 1 ∧ cCH.act () 0 0 ≠ false ∧ BadMinority cCH :=
  ⟨⟨by show (if true = true then (1 : ℝ) else 0) = 0 + 1; norm_num, rfl⟩, by decide,
    mk3_badMinority Unit Set.univ (fun _ _ _ => 1) (fun _ _ _ => True) Bool (fun _ _ _ => true)
      (fun _ _ _ a => if a then 1 else 0) (fun _ _ _ => rfl) (fun _ _ _ a => by cases a <;> norm_num)⟩

end Models

section Moved

@[deprecated (since := "2026-12-11")] alias prob_nonneg' := Contract.prob_nonneg'
@[deprecated (since := "2026-12-11")] alias state_le_of_equalize_ge := Contract.state_le_of_equalize_ge
@[deprecated (since := "2026-12-11")] alias prefers_of_equalize_ge := Contract.prefers_of_equalize_ge
@[deprecated (since := "2026-12-11")] alias superior_of_equalize_ge := Contract.superior_of_equalize_ge
@[deprecated (since := "2026-12-11")] alias Cut := Contract.Cut
@[deprecated (since := "2026-12-11")] alias Cut.expect_le := Contract.Cut.expect_le
@[deprecated (since := "2026-12-11")] alias Cut.prefers := Contract.Cut.prefers
@[deprecated (since := "2026-12-11")] alias Cut.superior := Contract.Cut.superior
@[deprecated (since := "2026-12-11")] alias Cut.superior_util := Contract.Cut.superior_util
@[deprecated (since := "2026-12-11")] alias Cut.not_justified := Contract.Cut.not_justified
@[deprecated (since := "2026-12-11")] alias Waste := Contract.Waste
@[deprecated (since := "2026-12-11")] alias Waste.not_justified := Contract.Waste.not_justified
@[deprecated (since := "2026-12-11")] alias Waste.util_lt := Contract.Waste.util_lt
@[deprecated (since := "2026-12-11")] alias Waste.not_superior := Contract.Waste.not_superior
@[deprecated (since := "2026-12-11")] alias not_justified_of_sure := Contract.not_justified_of_sure
@[deprecated (since := "2026-12-11")] alias Choice := Contract.Choice
@[deprecated (since := "2026-12-11")] alias Choice.takes := Contract.Choice.takes
@[deprecated (since := "2026-12-11")] alias Choice.declines := Contract.Choice.declines

end Moved

end Lex.Insolvency
