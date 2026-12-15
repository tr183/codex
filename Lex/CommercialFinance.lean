import Lex.Insolvency
import Lex.SharesGain

open Finset Filter

namespace Lex.CommercialFinance

open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le Transfers total Waste Cut Choice
  Saving Costlier)
open Insolvency (Race breakEven breakEven_spec breakEven_lt)

section Avoider

noncomputable def bearerCost (c q : ℝ) : ℝ := min c q

theorem bearerCost_le {c c' q : ℝ} (h : c ≤ c') : bearerCost c q ≤ bearerCost c' q :=
  min_le_min_right q h

theorem loss_to_cheaper_avoider {c c' q : ℝ} (h : c < c') (hq : c < q) : bearerCost c q < bearerCost c' q := by
  unfold bearerCost
  rw [min_eq_left hq.le]
  exact lt_min h hq

end Avoider

section Notice

theorem secret_lien_transfer {p ρ ρ' : ℝ} (hp : p < 1) :
    1 - ((1 - p) * (1 + breakEven p ρ) + p * ρ') = p * (ρ - ρ') := by
  have h := breakEven_spec (ρ := ρ) hp
  linear_combination (-1 : ℝ) * h

theorem register_cheaper_iff {n F f σ : ℝ} : F + n * f < n * σ ↔ F < n * (σ - f) := by
  rw [mul_sub]
  constructor <;> intro h <;> linarith

theorem register_pays_eventually {F f σ : ℝ} (hf : f < σ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F + n * f < n * σ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (F / (σ - f))
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 0 < σ - f := sub_pos.2 hf
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : F < n * (σ - f) := (div_lt_iff₀ hpos).1 (lt_of_lt_of_le hN h1)
  exact register_cheaper_iff.2 h2

theorem notice_le_transaction {N M h fn ft q r : ℝ} (hN : 0 ≤ N) (hMh : 0 ≤ M * h) (hf : fn ≤ ft) (hq : q ≤ r) :
    N * fn + M * h * q ≤ N * ft + M * h * r := by
  have h1 := mul_le_mul_of_nonneg_left hf hN
  have h2 := mul_le_mul_of_nonneg_left hq hMh
  linarith

theorem one_filing_covers {k : ℕ} (hk : 1 ≤ k) {fn ft : ℝ} (hf : fn ≤ ft) (hft : 0 ≤ ft) : fn ≤ k * ft := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

variable {W : World} {C : Contract W} {l l' lS lN : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {κ : C.State → ℝ} {G : Finset W.Being}

theorem selfish_double_pledges (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem secretLien_not_justified (h : Saving C lS lN d κ) (hf : lN ∈ C.feasible) : ¬ C.Justified lS :=
  h.not_justified hf

theorem hiddenLien_not_justified_of_sharesGain {G : Finset W.Being} {lS lN : C.Law} {κ : C.State → ℝ}
    (h : Contract.Costlier C G lS lN κ) (hS : Contract.SharesGain C G lS lN) : ¬ C.Justified lS :=
  h.not_justified_of_sharesGain hS

theorem hiddenLien_not_justified (h : Costlier C G lS lN κ) (hT : Transfers C G) (hf : lN ∈ C.feasible) :
    ¬ C.Justified lS :=
  hiddenLien_not_justified_of_sharesGain h (hT.sharesGain hf h.waste.le)

end Notice

section Priority

noncomputable def firstNoPM (A V D : ℝ) : ℝ := min (A + V) D

noncomputable def newNoPM (A V D I : ℝ) : ℝ := min (max (A + V - D) 0) I

noncomputable def newPM (V I : ℝ) : ℝ := min V I

noncomputable def firstPM (A V D I : ℝ) : ℝ := min (A + max (V - I) 0) D

theorem newPM_whole {V I : ℝ} (h : I ≤ V) : newPM V I = I :=
  min_eq_right h

theorem overhang_blocks {A V D I : ℝ} (h : A + V - D < I) (hI : 0 < I) : newNoPM A V D I < I :=
  lt_of_le_of_lt (min_le_left _ _) (max_lt h hI)

theorem firstPM_ge {A V D I : ℝ} (h : I ≤ V) : min A D ≤ firstPM A V D I := by
  unfold firstPM
  exact min_le_min_right D (by linarith [le_max_left (V - I) 0])

theorem firstPM_gt {A V D I : ℝ} (h : I < V) (hA : A < D) : min A D < firstPM A V D I := by
  unfold firstPM
  rw [min_eq_left hA.le]
  exact lt_min (by linarith [le_max_left (V - I) 0]) hA

theorem debtorPM_ge (A V D I : ℝ) : max (A - D) 0 ≤ max (A + max (V - I) 0 - D) 0 :=
  max_le_max (by linarith [le_max_right (V - I) 0]) le_rfl

theorem pmsi_numbers : newNoPM 2 4 5 3 < 3 ∧ newPM 4 3 = 3 ∧ min (2 : ℝ) 5 = 2 ∧ firstPM 2 4 5 3 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [newNoPM, newPM, firstPM]

theorem one_monitor_saves {k : ℕ} (hk : 1 ≤ k) {m : ℝ} (hm : 0 ≤ m) : m ≤ k * m := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem noProceeds_raises_rate {p ρ ρ' : ℝ} (hp0 : 0 < p) (hp : p < 1) (hρ : ρ' < ρ) :
    breakEven p ρ < breakEven p ρ' :=
  breakEven_lt hp0 hp hρ

variable {W : World} {C : Contract W} {l lN lP : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {κ : C.State → ℝ}

theorem selfish_no_race {e : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (0 - e))
    (he : 0 < e) : C.act l s b ≠ a :=
  h.declines hb hs (by linarith)

theorem selfish_refuses_overhang {A V D I : ℝ} (hb : W.actor b) (hs : C.selfish s b)
    (h : Choice C l s b a a' p (newNoPM A V D I - I)) (hov : A + V - D < I) (hI : 0 < I) : C.act l s b ≠ a :=
  h.declines hb hs (by linarith [overhang_blocks hov hI])

theorem selfish_converts (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem noPM_not_justified (h : Saving C lN lP d κ) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hf

end Priority

section Enforcement

noncomputable def selfHelpCost (w cs H : ℝ) : ℝ := cs + w * H

noncomputable def objectionCost (w cs cj : ℝ) : ℝ := (1 - w) * cs + w * cj

theorem objection_le_judicial {w cs cj : ℝ} (hw1 : w ≤ 1) (hc : cs ≤ cj) :
    objectionCost w cs cj ≤ cj := by
  unfold objectionCost
  nlinarith

theorem objection_lt_judicial {w cs cj : ℝ} (hw1 : w < 1) (hc : cs < cj) : objectionCost w cs cj < cj := by
  unfold objectionCost
  nlinarith

theorem objection_le_selfHelp {w cs cj H : ℝ} (hw0 : 0 ≤ w) (hH : cj - cs ≤ H) :
    objectionCost w cs cj ≤ selfHelpCost w cs H := by
  unfold objectionCost selfHelpCost
  nlinarith [mul_nonneg hw0 (sub_nonneg.2 hH)]

theorem creditor_indifferent {D Pl Ph : ℝ} (hD : D ≤ Pl) (h : Pl ≤ Ph) : min Pl D = min Ph D := by
  rw [min_eq_right hD, min_eq_right (hD.trans h)]

theorem undersale_loss {D Pl Ph : ℝ} (hD : D ≤ Pl) (h : Pl ≤ Ph) :
    max (Ph - D) 0 - max (Pl - D) 0 = Ph - Pl := by
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem marketValue_sells_well {D Pl Ph eh el : ℝ} (h : eh - el < Ph - Pl) : Pl - (Ph - D) - el < D - eh := by
  linarith

theorem strictForeclosure_gain {V D : ℝ} (h : D < V) : min V D < V := by
  rw [min_eq_right h.le]
  exact h

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}

theorem selfish_objects (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem selfish_no_frivolous {δ k : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (δ - k))
    (hk : δ < k) : C.act l s b ≠ a :=
  h.declines hb hs (by linarith)

theorem selfish_undersells (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

variable {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ} {b₀ : W.Being} {s₀ : C.State}

theorem hardware_floor_superior (h : Cut C D lN lF t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) :
    C.Superior lF lN :=
  h.superior hb₀ hs₀

end Enforcement

section Mortgage

theorem nonrecourse_defaults {V D : ℝ} (h : V < D) : V - D < 0 := by
  linarith

theorem recourse_repays {V D lam : ℝ} (hl : 0 < lam) (hV : 0 < V) : (1 - lam) * V - D < V - D := by
  nlinarith

noncomputable def chainCost (s : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * s

theorem chainCost_eq (s : ℝ) (n : ℕ) : 2 * chainCost s n = s * n * (n + 1) := by
  induction n with
  | zero => simp [chainCost]
  | succ k ih =>
    have h : chainCost s (k + 1) = chainCost s k + ((k : ℝ) + 1) * s := by
      simp only [chainCost, Finset.sum_range_succ]
    rw [h, mul_add, ih]
    push_cast
    ring

theorem register_eventually_cheaper {R s0 s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → R + n * s0 < chainCost s n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (R + |s0| + 1) / s)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hK : 2 * (R + |s0| + 1) < N * s := (div_lt_iff₀ hs).1 hN
  have hK' : 2 * (R + |s0| + 1) < s * n := by nlinarith
  have hpos : (0 : ℝ) < n + 1 := by linarith
  have h3 : 2 * (R + |s0| + 1) * (n + 1) < s * n * (n + 1) := mul_lt_mul_of_pos_right hK' hpos
  have h2 := chainCost_eq s n
  have habs : (n : ℝ) * s0 ≤ n * |s0| := mul_le_mul_of_nonneg_left (le_abs_self s0) (by linarith)
  have habs0 : 0 ≤ |s0| := abs_nonneg s0
  nlinarith

end Mortgage

section Receivables

variable {W : World} {C : Contract W} {lK lV : C.Law} {d : W.Being} {κ : C.State → ℝ}

theorem antiAssign_not_justified (h : Saving C lK lV d κ) (hf : lV ∈ C.feasible) : ¬ C.Justified lK :=
  h.not_justified hf

end Receivables

section Payments

theorem fraud_gain_neg {d g S : ℝ} (h : g < d * (g + S)) : (1 - d) * g - d * S < 0 := by
  have e : (1 - d) * g - d * S = g - d * (g + S) := by ring
  rw [e]
  linarith

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}

theorem selfish_presents (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem selfish_no_forgery {d g' S : ℝ} (hb : W.actor b) (hs : C.selfish s b)
    (h : Choice C l s b a a' p ((1 - d) * g' - d * S)) (hd : g' < d * (g' + S)) : C.act l s b ≠ a :=
  h.declines hb hs (fraud_gain_neg hd)

end Payments

section Interface

theorem grab_gain {c π : ℝ} (hc : 0 < c) (hπ : π < 1) : 0 < c - π * c := by
  nlinarith

theorem newValue_neutral (A c : ℝ) : A - c + c = A := by
  ring

noncomputable def assumeValue (v k : ℝ) : ℝ := max (v - k) 0

theorem assume_iff {v k : ℝ} : 0 < assumeValue v k ↔ k < v := by
  unfold assumeValue
  constructor
  · intro h
    by_contra hc
    rw [max_eq_right (by linarith)] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_max_of_lt_left (by linarith)

theorem setoff_priority {c d π : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hπ : π < 1) : π * c < min c d := by
  rw [min_eq_left hcd]
  nlinarith

theorem unprotected_stay_loss {A S δ : ℝ} (hδ : 0 < δ) (hAS : A ≤ S) : min (A - δ) S < min A S := by
  rw [min_eq_left (by linarith), min_eq_left hAS]
  linarith

theorem protected_stay_keeps (A S δ : ℝ) : min (A - δ + δ) S = min A S := by
  rw [sub_add_cancel]

variable {W : World} {C : Contract W} {l lR lS lA lD : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {G : Finset W.Being} {m : C.State → ℝ} {w0 : ℝ} {κ : C.State → ℝ}

theorem selfish_grabs {c π : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (c - π * c))
    (hc : 0 < c) (hπ : π < 1) : C.act l s b ≠ a' :=
  h.takes hb hs (grab_gain hc hπ)

theorem selfish_no_grab {κ' : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p (0 - κ'))
    (hκ : 0 < κ') : C.act l s b ≠ a :=
  h.declines hb hs (by linarith)

theorem preference_not_justified (h : Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lR :=
  h.not_justified hrace hf

theorem strongArm_not_justified (h : Saving C lS lA d κ) (hf : lA ∈ C.feasible) : ¬ C.Justified lS :=
  h.not_justified hf

theorem selfish_joins_uptier (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b a a' p g) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem uptier_not_justified_of_sharesGain {G : Finset W.Being} {lD lA : C.Law} {κ : C.State → ℝ}
    (h : Contract.Costlier C G lD lA κ) (hS : Contract.SharesGain C G lD lA) : ¬ C.Justified lD :=
  h.not_justified_of_sharesGain hS

theorem uptier_not_justified (h : Costlier C G lD lA κ) (hT : Transfers C G) (hf : lA ∈ C.feasible) :
    ¬ C.Justified lD :=
  uptier_not_justified_of_sharesGain h (hT.sharesGain hf h.waste.le)

end Interface

namespace Models

open Insolvency.Models

noncomputable def wN : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 4 else 10
  | true, _, b => if b = 0 then 5 else 10

noncomputable abbrev cN : Contract Finance.Models.world := mk3u Bool Set.univ wN

theorem notice_consistent : Saving cN false true 0 (fun _ => 1) ∧ ¬ cN.Justified false ∧ cN.Justified true ∧
    BadMinority cN := by
  have hS : Saving cN false true 0 (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s b hb => ?_, fun _ => zero_le_one, ⟨0, one_pos⟩⟩
    · show wN false s 0 + 1 ≤ wN true s 0
      norm_num [wN]
    · show wN false s b ≤ wN true s b
      simp [wN, hb]
  refine ⟨hS, secretLien_not_justified hS (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  refine not_superior_of_le fun s b => ?_
  cases l'
  · exact hS.paretoBetter.1 s b
  · exact le_rfl

noncomputable def wN0 : Bool → Fin 3 → B → ℝ := fun _ _ b => if b = 0 then 5 else 10

noncomputable abbrev cN0 : Contract Finance.Models.world := mk3u Bool Set.univ wN0

theorem saving_needed : (∀ s, cN0.welfare false s 0 + 0 ≤ cN0.welfare true s 0) ∧
    (∀ s b, b ≠ 0 → cN0.welfare false s b ≤ cN0.welfare true s b) ∧ cN0.Justified false ∧ BadMinority cN0 := by
  refine ⟨fun s => ?_, fun s b _ => le_rfl, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => le_rfl⟩,
    mk3u_badMinority⟩
  show wN0 false s 0 + 0 ≤ wN0 true s 0
  norm_num [wN0]

noncomputable def wPM : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 0 then (if b = 1 then 2 else 0) else (if b = 0 then 1 else if b = 1 then 5 else 0)
  | true, s, b => if s = 0 then (if b = 1 then 3 else 0) else (if b = 0 then 1 else if b = 1 then 5 else 0)

noncomputable abbrev cPM : Contract Finance.Models.world := mk3u Bool Set.univ wPM

theorem pmsi_consistent : Saving cPM false true 1 (fun s => wPM true s 1 - wPM false s 1) ∧
    ¬ cPM.Justified false ∧ BadMinority cPM := by
  have hS : Saving cPM false true 1 (fun s => wPM true s 1 - wPM false s 1) := by
    refine ⟨fun s => ?_, fun s b _ => ?_, fun s => ?_, ⟨0, by norm_num [wPM]⟩⟩
    · show wPM false s 1 + (wPM true s 1 - wPM false s 1) ≤ wPM true s 1
      linarith
    · show wPM false s b ≤ wPM true s b
      fin_cases s <;> fin_cases b <;> norm_num [wPM]
    · show (0 : ℝ) ≤ wPM true s 1 - wPM false s 1
      fin_cases s <;> norm_num [wPM]
  exact ⟨hS, noPM_not_justified hS (Set.mem_univ _), mk3u_badMinority⟩

theorem costlier_consistent :
    Costlier (mkT baseW) Finset.univ (false, 0) (true, 0) (fun s => baseW true s 0 - baseW false s 0) ∧
    ¬ (mkT baseW).Justified (false, 0) ∧ BadMinority (mkT baseW) := by
  have hC : Costlier (mkT baseW) Finset.univ (false, 0) (true, 0) (fun s => baseW true s 0 - baseW false s 0) := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, fun s => ?_, ⟨0, by norm_num [baseW]⟩⟩
    · show ∑ b, (baseW false s b + (0 : Fin 3 → B → ℝ) s b) + (baseW true s 0 - baseW false s 0) ≤
        ∑ b, (baseW true s b + (0 : Fin 3 → B → ℝ) s b)
      fin_cases s <;> norm_num [baseW, Fin.sum_univ_three]
    · show (0 : ℝ) ≤ baseW true s 0 - baseW false s 0
      fin_cases s <;> norm_num [baseW]
  exact ⟨hC, hC.not_justified (mkT_transfers baseW) (mkT_zero_feasible baseW true), mk3u_badMinority⟩

theorem costlier_transfers_needed : Costlier cTN Finset.univ false true (fun _ => 1) ∧ cTN.Justified false ∧
    cTN.Justified true ∧ ¬ Transfers cTN Finset.univ ∧ BadMinority cTN := by
  obtain ⟨-, hJ, hJt, hT, hB⟩ := transfers_needed
  refine ⟨⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, fun _ => zero_le_one, ⟨0, one_pos⟩⟩,
    hJ, hJt, hT, hB⟩
  show ∑ b, wTN false s b + 1 ≤ ∑ b, wTN true s b
  simp [wTN, Fin.sum_univ_three]
  norm_num

end Models

@[deprecated (since := "2026-12-11")] alias Saving := Contract.Saving
@[deprecated (since := "2026-12-11")] alias Saving.paretoBetter := Contract.Saving.paretoBetter
@[deprecated (since := "2026-12-11")] alias Saving.superior := Contract.Saving.superior
@[deprecated (since := "2026-12-11")] alias Saving.not_justified := Contract.Saving.not_justified
@[deprecated (since := "2026-12-11")] alias Costlier := Contract.Costlier
@[deprecated (since := "2026-12-11")] alias Costlier.waste := Contract.Costlier.waste
@[deprecated (since := "2026-12-11")] alias Costlier.not_justified := Contract.Costlier.not_justified
@[deprecated (since := "2026-12-11")] alias Costlier.not_superior := Contract.Costlier.not_superior

end Lex.CommercialFinance
