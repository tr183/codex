/-
Lex.JointAllIIMore: further premise structures joined in the society with transfers.

`Lex.JointAllII` builds one society (`C₃`) meeting the core, the humans-only premises, bounded transfers for every
finite group of the individuals of generation 2 on (save 9), and every structure `JointAll` joined. This module places
in the same society the structures below, each with bite: a feasible law the structure's theorem rules out.

* **Risk against a sure share** (the exit provision: without it, the individual of generation 4 loses 2 in state 0):
  the core's pool (`Contract.Pool`) and stop-loss cut (`Contract.Cut`); Corporations' reciprocal exposure and insured
  liability (`Corporations.Reciprocal`, `Corporations.Insured`).
* **Power in bad hands** (the guardian provision: the unchecked guardian of generation 8, bad in state 2, harms its
  two wards by 2): premise H (`Contract.HarmInBadHands`); Speech's exposure (`Speech.Exposure`), interested censor
  (`Speech.InterestedCensor`) and direct harm only (`Speech.DirectHarmOnly`); the core's banded move
  (`Contract.Banded`), exception (`Contract.Exception`) and derogation (`Contract.Derogation`).
* **Bounded transfers at work** (the overusing law, with and without animal protection, for the individuals of
  generations 3 and 4): the joint cost of a pair (`Contract.JointCost`) and a surplus (`Contract.Surplus`), each ruled
  out through bounded transfers; a shift of welfare (`Contract.Shift`) realised by a transfer law, which is then a
  regressive transfer and is ruled out; and, for every finite group of the beings transfers reach, shared gains
  (`Contract.SharesGains`) and shareable gains (`Contract.Shareable`).
-/
import Lex.JointAllIIBound
import Lex.Speech
import Lex.Corporations

open Finset Filter

namespace Lex.JointAllII

open JointSociety

/-! ## Facts about the society -/

theorem linS_4 : linS ((4, 0) : ℕ × Fin 3) = (4, false) := by simp [linS]
theorem linS_3 : linS ((3, 0) : ℕ × Fin 3) = (3, false) := by simp [linS]

theorem linS_eq_4 {b : ℕ × Fin 3} : linS b = (4, false) ↔ b = (4, 0) := by
  rcases b with ⟨n, i⟩
  simp [linS, Prod.ext_iff]

/-- The two wards of the guardian of generation 8: the copies of the merged being of generation 8. -/
def G8 : Finset (ℕ × Fin 3) := {(8, 1), (8, 2)}

theorem mem_G8 {b : ℕ × Fin 3} : b ∈ G8 ↔ linS b = (8, true) := by
  rcases b with ⟨n, i⟩
  fin_cases i <;> simp [G8, linS, Prod.ext_iff]

theorem welS_star_4 (s : Fin 3) : welS lStar s (4, false) = 3 := by
  show envS lStar.check lStar.animal lStar.sustain 4 - sufS lStar s (4, false) = 3
  rw [sufS_star]
  simp [envS, useS, lStar]

theorem welS_star_8 (s : Fin 3) : welS lStar s (8, true) = 3 := by
  show envS lStar.check lStar.animal lStar.sustain 8 - sufS lStar s (8, true) = 3
  rw [sufS_star]
  simp [envS, useS, lStar]

theorem star4 (s : Fin 3) : C₃.welfare (.inl lStar) s (4, 0) = 3 := by
  show welS lStar s (linS (4, 0)) = 3
  rw [linS_4, welS_star_4]

theorem noExit_eq (s : Fin 3) (b : ℕ × Fin 3) :
    C₃.welfare (.inl lNoExit) s b = C₃.welfare (.inl lStar) s b - if s = 0 ∧ b = (4, 0) then 2 else 0 := by
  show welS lNoExit s (linS b) = welS lStar s (linS b) - _
  rw [welS_noExit]
  by_cases h : b = (4, 0)
  · subst h
    simp [linS]
  · have h' : linS b ≠ (4, false) := fun e => h (linS_eq_4.1 e)
    simp [h, h']

theorem noGuard_eq (s : Fin 3) (b : ℕ × Fin 3) :
    C₃.welfare (.inl lNoGuard) s b = C₃.welfare (.inl lStar) s b - if s = 2 ∧ b ∈ G8 then 2 else 0 := by
  show welS lNoGuard s (linS b) = welS lStar s (linS b) - _
  rw [welS_noGuard]
  simp only [mem_G8]

theorem noGuard_le (s : Fin 3) (b : ℕ × Fin 3) : C₃.welfare (.inl lNoGuard) s b ≤ C₃.welfare (.inl lStar) s b := by
  rw [noGuard_eq]
  split_ifs <;> linarith

theorem star_G8 {b : ℕ × Fin 3} (hb : b ∈ G8) (s : Fin 3) : C₃.welfare (.inl lStar) s b = 3 := by
  show welS lStar s (linS b) = 3
  rw [mem_G8.1 hb, welS_star_8]

theorem bad8 {s : Fin 3} : C₃.bad s (8, 0) ↔ s = 2 := by
  constructor
  · rintro ⟨-, h⟩
    exact Fin.ext (by simpa [linS] using h.symm)
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem chance_copy {b : ℕ × Fin 3} (hb : b ∈ G8) : C₃.chance b = 1 / 4 := by
  show chS b = 1 / 4
  simp only [G8, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> simp [chS]

theorem net8 (s : Fin 3) :
    ∑ b ∈ G8, C₃.chance b * (C₃.welfare (.inl lNoGuard) s b - C₃.welfare (.inl lStar) s b) =
      if s = 2 then -1 else 0 := by
  have e : ∀ b ∈ G8, C₃.chance b * (C₃.welfare (.inl lNoGuard) s b - C₃.welfare (.inl lStar) s b) =
      if s = 2 then -(1 / 2) else 0 := fun b hb => by
    rw [noGuard_eq, chance_copy hb]
    by_cases hs : s = 2
    · simp [hs, hb]; norm_num
    · simp [hs]
  rw [Finset.sum_congr rfl e, Finset.sum_const]
  have hc : G8.card = 2 := by decide
  rw [hc]
  split_ifs <;> norm_num

theorem welS_deplete0_3 (s : Fin 3) : welS lDeplete0 s (3, false) = -1 := by
  simp [welS, sufS, restS, harmS, penS, envS, useS, lDeplete0, lDeplete, lStar]; norm_num

theorem welS_deplete0_le (s : Fin 3) (k : ℕ × Bool) : welS lDeplete0 s k ≤ welS lDeplete s k := by
  have hs : sufS lDeplete0 s k = sufS lDeplete s k + 2 := by
    simp [sufS, restS, harmS, penS, lDeplete0, lDeplete, lStar]
  have he : envS lDeplete0.check lDeplete0.animal lDeplete0.sustain k.1 ≤
      envS lDeplete.check lDeplete.animal lDeplete.sustain k.1 + 1 := by
    rcases k with ⟨_ | _ | _ | n, c⟩ <;> simp [envS, useS, lDeplete0, lDeplete, lStar] <;> norm_num
  unfold welS
  rw [hs]
  linarith

theorem deplete0_le (s : Fin 3) (b : ℕ × Fin 3) :
    C₃.welfare (.inl lDeplete0) s b ≤ C₃.welfare (.inl lDeplete) s b :=
  welS_deplete0_le s (linS b)

theorem feas_deplete : (.inl lDeplete : LawT) ∈ C₃.feasible := by simp [FeasT, lDeplete, lStar]
theorem feas_deplete0 : (.inl lDeplete0 : LawT) ∈ C₃.feasible := by simp [FeasT, lDeplete0, lDeplete, lStar]
theorem feas_noExit : (.inl lNoExit : LawT) ∈ C₃.feasible := by simp [FeasT, lNoExit, lStar]
theorem feas_noGuard : (.inl lNoGuard : LawT) ∈ C₃.feasible := by simp [FeasT, lNoGuard, lStar]

/-! ## Risk against a sure share: the exit provision -/

/-- The individual of generation 4. -/
def G4 : Finset (ℕ × Fin 3) := {(4, 0)}

theorem noExit_out {b : ℕ × Fin 3} (hb : b ∉ G4) (s : Fin 3) :
    C₃.welfare (.inl lNoExit) s b = C₃.welfare (.inl lStar) s b := by
  rw [noExit_eq]
  have : b ≠ (4, 0) := fun h => hb (by simp [G4, h])
  simp [this]

theorem sum3 (f : Fin 3 → ℝ) : ∑ s ∈ C₃.states, f s = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem prob3 (s : Fin 3) : C₃.prob s = 1 := rfl

theorem chance_ind (n : ℕ) : C₃.chance (n, 0) = 1 / 2 := by
  show chS (n, 0) = 1 / 2
  simp [chS]

theorem mean_noExit : ∑ s ∈ C₃.states, C₃.prob s * C₃.welfare (.inl lNoExit) s (4, 0) = 7 := by
  rw [sum3, noExit_eq, noExit_eq, noExit_eq, star4, star4, star4]
  norm_num

/-- **The core's pool, with bite**: the individual of generation 4 gets a sure 3 under the justified law and a
lottery with a lower mean without the exit provision; the latter is not justified. -/
theorem poolT : Contract.Pool C₃ G4 (.inl lNoExit) (.inl lStar) 3 where
  sure s b hb := by
    rw [G4, Finset.mem_singleton] at hb
    subst hb
    exact star4 s
  mean := by
    rw [G4, Finset.sum_singleton, sum3, noExit_eq, noExit_eq, noExit_eq, star4, star4, star4,
      chance_ind]
    norm_num
  others s b hb := noExit_out hb s

theorem poolT_bites : ¬ C₃.Justified (.inl lNoExit) :=
  poolT.not_justified (s₀ := 0) (Finset.mem_singleton_self _) (by rw [noExit_eq, star4]; norm_num)
    star_feasibleT

/-- **The core's stop-loss cut, with bite.** -/
theorem cutT : Contract.Cut C₃ G4 (.inl lNoExit) (.inl lStar) fun _ => 3 where
  floor s b hb := by
    rw [G4, Finset.mem_singleton] at hb
    subst hb
    rw [star4]
  only_at_floor s b hb _ := by
    rw [G4, Finset.mem_singleton] at hb
    subst hb
    rw [star4]
  mean b hb := by
    rw [G4, Finset.mem_singleton] at hb
    subst hb
    rw [mean_noExit, sum3, star4, star4, star4]
    norm_num
  others s b hb := (noExit_out hb s).symm

theorem cutT_bites : ¬ C₃.Justified (.inl lNoExit) :=
  cutT.not_justified (s₀ := 0) (Finset.mem_singleton_self _) (by rw [noExit_eq, star4]; norm_num) star_feasibleT

/-- **Corporations' reciprocal exposure**: without the exit provision the individual of generation 4 can expect 3 less
a cost of 2/3 per state. -/
theorem reciprocalT : Corporations.Reciprocal C₃ G4 (.inl lNoExit) (fun _ => 3) (2 / 3) where
  mean b hb := by
    rw [G4, Finset.mem_singleton] at hb
    subst hb
    rw [mean_noExit, sum3]
    norm_num

/-- **Corporations' insured liability**: under the justified law it gets a sure 3, at no cost. -/
theorem insuredT : Corporations.Insured C₃ G4 (.inl lStar) (fun _ => 3) 0 where
  sure s b hb := by
    rw [G4, Finset.mem_singleton] at hb
    subst hb
    rw [star4]
    norm_num

theorem insuredT_bites : C₃.Superior (.inl lStar) (.inl lNoExit) ∧ ¬ C₃.Justified (.inl lNoExit) := by
  have h := Corporations.insured_superior reciprocalT insuredT (by norm_num) (fun s b hb => (noExit_out hb s).symm)
    (Finset.mem_singleton_self _) ⟨0, Finset.mem_univ _⟩
  exact ⟨h, fun hj => hj.2 _ star_feasibleT h⟩

/-! ## Power in bad hands: the guardian provision -/

theorem gcT : Contract.GuardianCheck C₃ (8, 0) (8, 1) (.inl lNoGuard) (.inl lStar) := { guardianCheckS with }

/-- **Premise H, with bite.** -/
theorem harmInBadHandsT : Contract.HarmInBadHands C₃ (.inl lNoGuard) (.inl lStar) (8, 0) (8, 1) :=
  ⟨rfl, gcT.ward_le, gcT.ward_lt, gcT.others⟩

theorem harmInBadHandsT_bites : ¬ C₃.Justified (.inl lNoGuard) :=
  fun hj => hj.2 _ star_feasibleT harmInBadHandsT.superior

/-- **Speech's exposure, with bite**: the ward can expect strictly less. -/
theorem exposureT : Speech.Exposure C₃ (.inl lNoGuard) (.inl lStar) (8, 0) (8, 1) :=
  ⟨rfl, gcT.ward_le, gcT.ward_lt⟩

theorem exposureT_bites : C₃.expWelfare (.inl lNoGuard) (8, 1) < C₃.expWelfare (.inl lStar) (8, 1) :=
  Speech.exposure_costs exposureT

/-- **Speech's interested censor and direct harm only, with bite.** -/
theorem censorT : Speech.InterestedCensor C₃ (.inl lNoGuard) (.inl lStar) (8, 0) (8, 1) :=
  ⟨rfl, gcT.ward_le, gcT.ward_lt⟩

theorem directT : Speech.DirectHarmOnly C₃ (.inl lNoGuard) (.inl lStar) (8, 1) ∅ := fun φ hφ c _ _ => by
  unfold Contract.expect
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (noGuard_le s c)) (C₃.prob_pos s).le

theorem censorT_bites : ¬ C₃.Justified (.inl lNoGuard) :=
  Speech.not_justified_censorship star_feasibleT censorT directT

/-- **The core's banded move**: the unchecked guardian takes its wards from 3 to 1, and gives no one anything. -/
theorem bandedT : Contract.Banded C₃ (.inl lNoGuard) (.inl lStar) 1 3 := by
  intro s b
  rw [noGuard_eq]
  split_ifs with h
  · obtain ⟨-, hb⟩ := h
    rw [star_G8 hb]
    constructor <;> intro <;> constructor <;> linarith
  · rw [sub_zero]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

/-- **The core's exception, with bite**: the guardian's unchecked power, with no honest use and an abuse of 1
(chance-weighted) when the guardian is bad. -/
theorem exceptionT : Contract.Exception C₃ (.inl lNoGuard) (.inl lStar) (8, 0) G8 1 fun _ => 0 where
  official := rfl
  outside s b hb := by
    rw [noGuard_eq]
    simp [hb]
  bad_net s hs := by
    rw [net8, if_pos (bad8.1 hs)]
  good_net s hs := by
    rw [net8, if_neg (fun h => hs (bad8.2 h))]

theorem pBad8 : 0 < Contract.pBad C₃ (8, 0) :=
  Finset.sum_pos (fun s _ => one_pos) ⟨2, by simp [linS]⟩

theorem exceptionT_bites : ¬ C₃.Justified (.inl lNoGuard) := by
  refine exceptionT.not_justified star_feasibleT bandedT (by norm_num) ?_
  have : Contract.honestTotal C₃ (8, 0) (fun _ => 0) = 0 := by simp [Contract.honestTotal]
  rw [this]
  linarith [pBad8]

/-- **The core's derogation, with bite**: the guardian declares its own emergency (none is ever real). -/
theorem derogationT :
    Contract.Derogation C₃ (.inl lNoGuard) (.inl lStar) (8, 0) (8, 0) (fun _ => False) G8 1 fun _ => 0 where
  official := rfl
  outside s b hb := by
    rw [noGuard_eq]
    simp [hb]
  bad_net s hs := by
    rw [net8, if_pos (bad8.1 hs), if_pos (Or.inr hs)]
  good_net s hs := by
    rw [net8, if_neg (fun h => hs (bad8.2 h)), if_neg not_false]

theorem derogationT_bites : ¬ C₃.Justified (.inl lNoGuard) := by
  have h0 : Contract.honestE C₃ (8, 0) (fun _ => False) (fun _ => 0) = 0 := by simp [Contract.honestE]
  have h1 : 0 < Contract.abuseMass C₃ (8, 0) (8, 0) (fun _ => False) :=
    Finset.sum_pos (fun s _ => one_pos) ⟨2, by simp [linS]⟩
  have hsup := derogationT.rule_superior bandedT (by norm_num) (by rw [h0]; linarith)
  exact fun hj => hj.2 _ star_feasibleT hsup

/-! ## Bounded transfers at work: generations 3 and 4 under overuse -/

theorem dep0_3 (s : Fin 3) : C₃.welfare (.inl lDeplete0) s (3, 0) = -1 := by
  show welS lDeplete0 s (linS (3, 0)) = -1
  rw [linS_3, welS_deplete0_3]

theorem dep0_4 (s : Fin 3) : C₃.welfare (.inl lDeplete0) s (4, 0) = -1 := by
  show welS lDeplete0 s (linS (4, 0)) = -1
  rw [linS_4, welS_deplete0_4]

theorem dep_3 (s : Fin 3) : C₃.welfare (.inl lDeplete) s (3, 0) = 1 := by
  show welS lDeplete s (linS (3, 0)) = 1
  rw [linS_3, welS_deplete_3]

theorem dep_4 (s : Fin 3) : C₃.welfare (.inl lDeplete) s (4, 0) = 1 := by
  show welS lDeplete s (linS (4, 0)) = 1
  rw [linS_4, welS_deplete_4]

/-- **The joint cost of a pair**: under overuse without animal protection the pair of generations 3 and 4 bears a joint
cost of 4 against 0 with animal protection; every other being is no worse off with it. -/
theorem jointCostT : Contract.JointCost C₃ (3, 0) (4, 0) (.inl lDeplete0) (.inl lDeplete) (fun _ => 2) (fun _ => 4)
    (fun _ => 0) where
  pair s := by rw [dep0_3, dep0_4]; norm_num
  pair' s := by rw [dep_3, dep_4]; norm_num
  rest s b _ _ := deplete0_le s b

/-- ... ruled out through bounded transfers for the pair. -/
theorem jointCostT_bites : ¬ C₃.Justified (.inl lDeplete0) :=
  jointCostT.not_justified_bt (by decide) (boundedTransfers_D G34_D) feas_deplete (fun _ => by norm_num)
    ⟨0, by norm_num⟩

/-- **A surplus**: the pair's total is -2 under the one law and 2 under the other. -/
theorem surplusT0 : Contract.Surplus C₃ G34 (fun _ => 0) (.inl lDeplete0) (-2) := fun s => by
  rw [Contract.total, G34, Finset.sum_pair (by decide), dep0_3, dep0_4]
  norm_num

theorem surplusT1 : Contract.Surplus C₃ G34 (fun _ => 0) (.inl lDeplete) 2 := fun s => by
  rw [Contract.total, G34, Finset.sum_pair (by decide), dep_3, dep_4]
  norm_num

theorem surplusT_bites : ¬ C₃.Justified (.inl lDeplete0) :=
  haveI : Nonempty C₃.State := ⟨(0 : Fin 3)⟩
  (boundedTransfers_D G34_D).not_justified_of_surplus feas_deplete surplusT0 surplusT1
    (fun s b _ => deplete0_le s b) (by norm_num)

/-- **A shift of welfare realised by a transfer law, with bite**: from the overusing law, the transfer law moves 1/2
from the individual of generation 4 to that of generation 3 (a shift with `g = c = 1/2`). It is then a regressive
transfer at 1, and is not justified. -/
theorem shiftT : ∃ lsp ∈ C₃.feasible,
    Contract.Shift C₃ {(3, 0)} {(4, 0)} (.inl lDeplete) lsp (1 / 2) (1 / 2) ∧
    Contract.RegressiveTransfer C₃ G34 lsp (.inl lDeplete) 1 ∧ ¬ C₃.Justified lsp := by
  obtain ⟨lsp, hsp, hw⟩ := transfer_realisedT
  have h3 : ((3, 0) : ℕ × Fin 3) ∈ G34 := by simp [G34]
  have h4 : ((4, 0) : ℕ × Fin 3) ∈ G34 := by simp [G34]
  have hout : ∀ s b, b ∉ G34 → C₃.welfare lsp s b = C₃.welfare (.inl lDeplete) s b := fun s b hb => by
    rw [hw, if_neg hb, add_zero]
  have w3 : ∀ s, C₃.welfare lsp s (3, 0) = C₃.welfare (.inl lDeplete) s (3, 0) + 1 / 2 := fun s => by
    rw [hw, if_pos h3]; simp [τ34]
  have w4 : ∀ s, C₃.welfare lsp s (4, 0) = C₃.welfare (.inl lDeplete) s (4, 0) - 1 / 2 := fun s => by
    rw [hw, if_pos h4]; simp [τ34]; ring
  have hS : Contract.Shift C₃ {(3, 0)} {(4, 0)} (.inl lDeplete) lsp (1 / 2) (1 / 2) :=
    { disjoint := Finset.disjoint_singleton.2 (by decide)
      g_nonneg := by norm_num
      c_nonneg := by norm_num
      present := fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; exact w3 s
      later := fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; exact w4 s
      rest := fun s b hP hF => hout s b (by
        simp only [G34, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hP (Finset.mem_singleton_self _)
        · exact hF (Finset.mem_singleton_self _)) }
  have hR : Contract.RegressiveTransfer C₃ G34 lsp (.inl lDeplete) 1 :=
    { regressive := hS.regressive (fun s b hb => by
          rw [Finset.mem_singleton] at hb; subst hb; rw [dep_3])
        (fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; rw [dep_4])
      outside := hout
      zeroSum := fun s => by
        rw [G34, Finset.sum_pair (by decide), w3, w4, chance_ind, chance_ind]
        linarith
      loses := ⟨0, (4, 0), by rw [w4]; linarith⟩ }
  exact ⟨lsp, hsp, hS, hR, hR.not_justified feas_deplete⟩

/-- **Shared and shareable gains for every finite group of the beings transfers reach** (consequences of bounded
transfers). -/
theorem sharesGainsT {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) :
    Contract.SharesGains C₃ G ∧ Contract.Shareable C₃ G :=
  haveI : Nonempty C₃.State := ⟨(0 : Fin 3)⟩
  ⟨(boundedTransfers_D hG).sharesGains, (boundedTransfers_D hG).shareable⟩

/-! ## The headline -/

/-- **One society for everything `JointII` joins, and the further premise structures, each with bite.** -/
theorem jointAllII_more :
    ∃ (W : World) (C : Contract W), JointII W C ∧
      -- risk against a sure share
      (∃ (G : Finset W.Being) (lR lP : C.Law) (v : ℝ), Contract.Pool C G lR lP v ∧ ¬ C.Justified lR) ∧
      (∃ (G : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ), Contract.Cut C G lN lF t ∧ ¬ C.Justified lN) ∧
      (∃ (G : Finset W.Being) (l l' : C.Law) (base : W.Being → ℝ) (K K' : ℝ),
        Corporations.Reciprocal C G l base K ∧ Corporations.Insured C G l' base K' ∧ K' < K ∧ ¬ C.Justified l) ∧
      -- power in bad hands
      (∃ (l l' : C.Law) (k t : W.Being), Contract.HarmInBadHands C l l' k t ∧ Speech.Exposure C l l' k t ∧
        Speech.InterestedCensor C l l' k t ∧ Speech.DirectHarmOnly C l l' t ∅ ∧
        C.expWelfare l t < C.expWelfare l' t ∧ ¬ C.Justified l) ∧
      (∃ (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi : ℝ),
        Contract.Banded C lS lR lo hi ∧ lo < hi ∧ Contract.Exception C lS lR o G A hon ∧ 0 < A ∧
        Contract.Derogation C lS lR o o (fun _ => False) G A hon ∧ ¬ C.Justified lS) ∧
      -- bounded transfers at work
      (∃ (x y : W.Being) (l l' : C.Law) (κ c c' : C.State → ℝ), Contract.JointCost C x y l l' κ c c' ∧
        (∃ s, c' s < c s) ∧ (∃ G : Finset W.Being, x ∈ G ∧ y ∈ G ∧ G.card = 2 ∧ Contract.BoundedTransfers C G) ∧
        ¬ C.Justified l) ∧
      (∃ (G : Finset W.Being) (k0 : C.State → ℝ) (l l' : C.Law) (x y : ℝ), Contract.Surplus C G k0 l x ∧
        Contract.Surplus C G k0 l' y ∧ x < y ∧ ¬ C.Justified l) ∧
      (∃ (P F : Finset W.Being) (l0 lD : C.Law) (g c : ℝ) (G : Finset W.Being) (m : ℝ), lD ∈ C.feasible ∧
        Contract.Shift C P F l0 lD g c ∧ 0 < g ∧ Contract.RegressiveTransfer C G lD l0 m ∧ ¬ C.Justified lD) ∧
      (∃ D : Set W.Being, D.Infinite ∧ ∀ G : Finset W.Being, (↑G : Set W.Being) ⊆ D →
        Contract.SharesGains C G ∧ Contract.Shareable C G) := by
  obtain ⟨lsp, hsp, hS, hR, hnj⟩ := shiftT
  refine ⟨socWorld, C₃, jointII_C₃,
    ⟨G4, _, _, _, poolT, poolT_bites⟩,
    ⟨G4, _, _, _, cutT, cutT_bites⟩,
    ⟨G4, _, _, _, _, _, reciprocalT, insuredT, by norm_num, insuredT_bites.2⟩,
    ⟨_, _, _, _, harmInBadHandsT, exposureT, censorT, directT, exposureT_bites, harmInBadHandsT_bites⟩,
    ⟨_, _, _, _, _, _, _, _, bandedT, by norm_num, exceptionT, one_pos, derogationT, exceptionT_bites⟩,
    ⟨_, _, _, _, _, _, _, jointCostT, ⟨0, by norm_num⟩,
      ⟨G34, by simp [G34], by simp [G34], by decide, boundedTransfers_D G34_D⟩, jointCostT_bites⟩,
    ⟨G34, _, _, _, _, _, surplusT0, surplusT1, by norm_num, surplusT_bites⟩,
    ⟨_, _, _, _, _, _, G34, 1, hsp, hS, by norm_num, hR, hnj⟩,
    ⟨{b | DB b}, DB_infinite, fun G hG => sharesGainsT fun b hb => hG hb⟩⟩

end Lex.JointAllII
