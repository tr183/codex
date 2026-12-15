import Lex.PremiseUT
import Lex.KillingRegime
import Lex.ResidueRules
import Lex.ResidueRules2
import Lex.ResidueOrder
import Lex.ResidueMarkets
import Lex.ResidueCivil
import Lex.PaternalismInfo
import Lex.PremisesDerived
import Lex.CostlyTransfers
import Lex.JointAllII

open Finset

namespace Lex.JointWitness

open Worlds Worlds.Tab3 Contract

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

inductive JL

  | tP | tB

  | ocP | ocB

  | sI | sR

  | dE | dN

  | hE | hN

  | awT | awC

  | gP | gB

  | pS | pB

  | cN | cR

  | grM | grN

  | shF | shE

  | uF | uE
  deriving DecidableEq

def role (s b : Fin 3) : Fin 3 := s + b

noncomputable def uGR (m : Bool) (r : Fin 3) : ℝ :=
  if m then (if r = 0 then -2 else 0) else (if r = 1 then -3 else 0)

noncomputable def wJ : JL → Fin 3 → Fin 3 → ℝ
  | .tP, _, b => if b = 0 then -4 else -1
  | .tB, _, _ => -1
  | .ocP, s, b => if s = 2 ∧ b = 0 then -3 else -1
  | .ocB, _, _ => -1
  | .sI, s, b => if s = 0 ∧ b = 1 then -3 else -1
  | .sR, s, b => if s = 0 ∧ b = 1 then -3 / 2 else -1
  | .dE, s, b => if b = 0 then (if s = 0 then -4 else 0) else 0
  | .dN, _, b => if b = 0 then -1 else 0
  | .hE, s, b => ResidueRules2.Models.wH true s b
  | .hN, s, b => ResidueRules2.Models.wH false s b
  | .awT, _, b => if b = 0 then -4 else 0
  | .awC, _, b => if b = 0 then -2 else -1 / 2
  | .gP, s, b => if s = 0 ∧ b = 0 then -5 else -1
  | .gB, _, _ => -1
  | .pS, s, b => if s = 1 ∧ b = 1 then -5 else -1
  | .pB, _, _ => -1
  | .cN, s, b => if s = 2 ∧ b = 2 then -5 else -1
  | .cR, _, _ => -1
  | .grM, s, b => uGR true (role s b)
  | .grN, s, b => uGR false (role s b)
  | .shF, _, _ => -1
  | .shE, _, _ => -2
  | .uF, _, b => if b = 0 then -1 else if b = 1 then -3 else 0
  | .uE, _, b => if b = 2 then 0 else -2

theorem uGR_nonpos (m : Bool) (r : Fin 3) : uGR m r ≤ 0 := by
  unfold uGR; split_ifs <;> norm_num

theorem wJ_nonpos (l : JL) (s b : Fin 3) : wJ l s b ≤ 0 := by
  cases l <;> simp only [wJ]
  all_goals first
    | exact ResidueRules2.Models.wH_nonpos _ _ _
    | exact uGR_nonpos _ _
    | (split_ifs <;> norm_num)
    | norm_num

noncomputable abbrev CJ : Contract (Worlds.humans 3) := mk3 JL wJ wJ_nonpos

theorem wel (l : JL) (s b : Fin 3) : CJ.welfare l s b = wJ l s b := welfare_mk3 l s b

theorem suf (l : JL) (s b : Fin 3) : CJ.suffering l s b = -wJ l s b := rfl

theorem states_J : CJ.states = Finset.univ := rfl

theorem feasible_J (l : JL) : l ∈ CJ.feasible := Set.mem_univ l

theorem hp_J : ∀ b : (Worlds.humans 3).Being, (Worlds.humans 3).kind b = .human := fun _ => rfl

theorem g3_J : BadMinority CJ := badMinority_mk3

noncomputable def tortureJ : RankedRules.Torture CJ JL.tP JL.tB where
  info _ _ := 0
  base s b := wJ .tB s b
  avert _ _ _ := 0
  avert_mono _ _ := monotone_const
  pain s b := wJ .tB s b - wJ .tP s b
  pain_nonneg s b := by simp only [wJ]; split_ifs <;> norm_num
  pain_some := ⟨0, 0, by simp [wJ]⟩
  welfare_T s b := by rw [wel]; ring
  welfare_B s b := by rw [wel]; ring

noncomputable def pairT : RulesAbove.PairModel := ⟨_, CJ, JL.tP, JL.tB⟩

theorem ut_J : PremiseUT.UT {pairT} := fun M hM => by
  rw [Set.mem_singleton_iff] at hM
  subst hM
  exact Or.inl ⟨tortureJ, fun _ => le_rfl⟩

noncomputable def officeJ : ResidueRules.OfficeConsent CJ JL.ocP JL.ocB where
  u _ _ := 0
  a s b := wJ .ocB s b - wJ .ocP s b
  u_nonpos _ _ := le_rfl
  a_nonneg s b := by simp only [wJ]; split_ifs <;> norm_num
  welfare_eq s b := by rw [wel, wel]; ring

theorem officeJ_abused : ∃ s b, 0 < officeJ.a s b := ⟨2, 0, by simp [officeJ, wJ]⟩

noncomputable def ledgerJ : Ledger CJ where
  out _ _ _ := 0
  burden l s b := -CJ.welfare l s b
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by ring

noncomputable def sanctionJ : Sanctions.ErrorSanction ledgerJ JL.sR JL.sI where
  wrong s b := s = 0 ∧ b = 1
  D _ := 3
  served _ _ := 3
  κ := 1 / 2
  same_conduct := rfl
  same_receipt _ _ := rfl
  irr_wrong s b h := by
    obtain ⟨rfl, rfl⟩ := h
    simp [ledgerJ, wel, wJ]
  rev_wrong s b h := by
    obtain ⟨rfl, rfl⟩ := h
    simp [ledgerJ, wel, wJ]; norm_num
  rest s b h := by
    simp only [ledgerJ, wel, wJ]
    rw [if_neg h, if_neg h]
  served_nonneg _ _ := by norm_num
  served_le _ _ := le_rfl
  κ_nonneg := by norm_num
  κ_le := by norm_num

theorem db_floor (s b : Fin 3) :
    (∑ t ∈ CJ.states, CJ.prob t * CJ.welfare JL.dE t b) / mass CJ ≤ CJ.welfare JL.dN s b := by
  rw [mass_mk3, states_J]
  simp only [wel, prob_mk3, one_mul, Fin.sum_univ_three, wJ]
  fin_cases b <;> fin_cases s <;> simp <;> norm_num

theorem db_strict : CJ.expect id JL.dE 0 < CJ.expect id JL.dN 0 := by
  simp only [Contract.expect, states_J, wel, prob_mk3, one_mul, id, Fin.sum_univ_three, wJ]
  norm_num

theorem hu_J : (∀ s : Fin 3, s ≠ 0 → CJ.welfare JL.hE s 0 = CJ.welfare JL.hN s 0) ∧
    CJ.welfare JL.hE 0 0 < CJ.welfare JL.hN 0 0 ∧ ∀ s b, b ≠ 0 → CJ.welfare JL.hE s b = CJ.welfare JL.hN s b := by
  refine ⟨fun s hs => ?_, ?_, fun s b hb => ?_⟩
  · simp [wel, wJ, ResidueRules2.Models.wH, hs]
  · simp [wel, wJ, ResidueRules2.Models.wH]; norm_num
  · simp [wel, wJ, ResidueRules2.Models.wH, hb]

theorem hu_superior : CJ.Superior JL.hN JL.hE :=
  superior_of_paretoBetter ⟨fun s b => by
      simp only [wel, wJ, ResidueRules2.Models.wH]; split_ifs <;> norm_num,
    0, 0, hu_J.2.1⟩

def awCost (_ : Fin 3) (b : Fin 3) : ℝ := if b = 0 then 2 else 0

noncomputable def awConcern (_ : Fin 3) (b : Fin 3) : ℝ := if b = 0 then 0 else 1 / 2

theorem awl_J : VeilAnimals.AWL CJ JL.awT JL.awC awCost awConcern where
  aw := ⟨fun s b => by
    simp only [wel, wJ, awCost, awConcern]; split_ifs <;> norm_num⟩
  aggregate := Filter.Eventually.of_forall fun T => by
    rw [upto_humans, states_J]
    simp only [prob_mk3, chance_mk3, one_mul, Fin.sum_univ_three, awCost, awConcern]
    norm_num
  bottom s b s' b' h1 h2 := by
    simp only [awCost, awConcern] at h1 h2
    simp only [wel, wJ]
    split_ifs at h1 h2 ⊢ <;> linarith
  loser := ⟨0, by rw [states_J]; exact mem_univ _, 0, by simp [awCost, awConcern]⟩

theorem awm_J : ResidueRules.AWM CJ (· = JL.awT) := fun l _ hl => by
  subst hl
  exact ⟨JL.awC, feasible_J _, by decide, awCost, awConcern, awl_J⟩

theorem gt_J : ResidueMarkets.AddsSuffering CJ JL.gP JL.gB Finset.univ :=
  ⟨fun _ _ h => absurd (mem_univ _) h, fun s b => by
      simp only [suf, wJ]; split_ifs <;> norm_num,
    0, 0, by simp [suf, wJ]⟩

theorem ps_J : ResidueMarkets.AddsSuffering CJ JL.pS JL.pB Finset.univ :=
  ⟨fun _ _ h => absurd (mem_univ _) h, fun s b => by
      simp only [suf, wJ]; split_ifs <;> norm_num,
    1, 1, by simp [suf, wJ]⟩

theorem cr_J : ResidueMarkets.AddsSuffering CJ JL.cN JL.cR Finset.univ :=
  ⟨fun _ _ h => absurd (mem_univ _) h, fun s b => by
      simp only [suf, wJ]; split_ifs <;> norm_num,
    2, 2, by simp [suf, wJ]⟩

theorem gr_J : ∀ b ∈ (Finset.univ : Finset (Fin 3)), ∀ r : Fin 3,
    ∑ s ∈ CJ.states.filter (fun s => role s b = r), CJ.prob s = 1 := by
  intro b _ r
  rw [states_J]
  simp only [prob_mk3, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun s : Fin 3 => role s b = r)) = {r - b} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, role]
    rw [eq_sub_iff_add_eq]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  rw [this]; simp

theorem gr_role (m : Bool) (s b : Fin 3) :
    CJ.welfare (if m then JL.grM else JL.grN) s b = uGR m (role s b) := by
  cases m <;> simp [wel, wJ]

theorem gr_bite (b : Fin 3) : CJ.expect id JL.grN b < CJ.expect id JL.grM b := by
  simp only [Contract.expect, states_J, wel, prob_mk3, one_mul, id, Fin.sum_univ_three, wJ, uGR, role]
  fin_cases b <;> simp <;> norm_num

def INOn {W : World} (C : Contract W) (S : Set C.Law) (base κ : W.Being → ℝ) (SC : C.Law → ℝ) : Prop :=
  (∀ b, 0 < κ b) ∧ ∀ l ∈ S, ∀ s b, C.welfare l s b = base b - κ b * SC l

def scJ : JL → ℝ
  | .shF => 1
  | .shE => 2
  | _ => 0

theorem in_J : INOn CJ {JL.shF, JL.shE} (fun _ => 0) (fun _ => 1) scJ := by
  refine ⟨fun _ => one_pos, fun l hl s b => ?_⟩
  rcases hl with rfl | rfl <;> simp [wel, wJ, scJ]

theorem in_superior : CJ.Superior JL.shF JL.shE :=
  superior_of_paretoBetter ⟨fun s b => by simp [wel, wJ], 0, 0, by simp [wel, wJ]⟩

section Clash

variable {W : World} {C : Contract W} {base κ : W.Being → ℝ} {SC : C.Law → ℝ}

theorem diversified_comonotone (h : ResidueCivil.Diversified C base κ SC) {l l' : C.Law} {s s' : C.State}
    {b b' : W.Being} (hlt : C.welfare l s b < C.welfare l' s b) : C.welfare l s' b' ≤ C.welfare l' s' b' := by
  rw [h.2 l s b, h.2 l' s b] at hlt
  rw [h.2 l s' b', h.2 l' s' b']
  have hk := h.1 b
  have hk' := h.1 b'
  have hSC : SC l' < SC l := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hk.le
    linarith
  have := mul_le_mul_of_nonneg_left hSC.le hk'.le
  linarith

theorem diversified_state_free (h : ResidueCivil.Diversified C base κ SC) (l : C.Law) (s s' : C.State)
    (b : W.Being) : C.welfare l s b = C.welfare l s' b := by
  rw [h.2 l s b, h.2 l s' b]

theorem clash_IN_crossing (h : ResidueCivil.Diversified C base κ SC) {l l' : C.Law} {s s' : C.State}
    {b b' : W.Being} (h1 : C.welfare l s b < C.welfare l' s b) (h2 : C.welfare l' s' b' < C.welfare l s' b') :
    False :=
  absurd (diversified_comonotone h h1) (not_le.2 h2)

end Clash

theorem clash_IN_GR {base κ : Fin 3 → ℝ} {SC : JL → ℝ} (h : ResidueCivil.Diversified CJ base κ SC) : False :=
  clash_IN_crossing h (l := JL.grM) (l' := JL.grN) (s := 0) (s' := 0) (b := 0) (b' := 1)
    (by simp [wel, wJ, uGR, role]) (by simp [wel, wJ, uGR, role])

theorem clash_IN_RP {base κ : Fin 3 → ℝ} {SC : JL → ℝ} (h : ResidueCivil.Diversified CJ base κ SC) : False := by
  have := diversified_state_free h JL.ocP 2 0 0
  simp [wel, wJ] at this

theorem clash_IN_uninsured {base κ : Fin 3 → ℝ} {SC : JL → ℝ} (h : ResidueCivil.Diversified CJ base κ SC) :
    False :=
  clash_IN_crossing h (l := JL.uE) (l' := JL.uF) (s := 0) (s' := 0) (b := 0) (b' := 1)
    (by norm_num [wel, wJ]) (by norm_num [wel, wJ])

theorem not_IN_global : ¬ ∃ (base κ : Fin 3 → ℝ) (SC : JL → ℝ), ResidueCivil.Diversified CJ base κ SC :=
  fun ⟨_, _, _, h⟩ => clash_IN_GR h

def NoFreeTransfers {W : World} (C : Contract W) (G : Finset W.Being) : Prop :=
  ∃ l' ∈ C.feasible, ∃ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) ∧
    (∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l' s b + τ s b)) ∧
      ¬ ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

theorem clash_free_transfers {W : World} {C : Contract W} {G : Finset W.Being} (hB : BoundedTransfers C G)
    (hN : NoFreeTransfers C G) : False := by
  obtain ⟨l', hl', τ, hbal, hreach, hno⟩ := hN
  exact hno (hB l' hl' τ hbal hreach)

def R2 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 2 * p.1 + p.2 ≤ 3 ∧ p.1 + 2 * p.2 ≤ 3}

abbrev LK := Fin 3 → R2

noncomputable def wK (l : LK) (s b : Fin 3) : ℝ :=
  if b = 0 then (l s).1.1 - 3 else if b = 1 then (l s).1.2 - 3 else -1

theorem wK_nonpos (l : LK) (s b : Fin 3) : wK l s b ≤ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := (l s).2
  unfold wK; split_ifs <;> linarith

noncomputable abbrev KL : Contract (Worlds.humans 3) := mk3 LK wK wK_nonpos

def GK : Finset (Fin 3) := {0, 1}

theorem welK (l : LK) (s b : Fin 3) : KL.welfare l s b = wK l s b := welfare_mk3 l s b

theorem costly_two {a b : ℝ} (h : max (-a) 0 + max (-b) 0 = 2 * (max a 0 + max b 0)) :
    2 * a + b ≤ 0 ∧ a + 2 * b ≤ 0 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · constructor <;> linarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -a), max_eq_right (by linarith : -b ≤ 0), max_eq_right ha,
      max_eq_left hb] at h
    constructor <;> linarith
  · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -b), max_eq_left ha,
      max_eq_right hb] at h
    constructor <;> linarith
  · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_right (by linarith : -b ≤ 0), max_eq_left ha,
      max_eq_left hb] at h
    constructor <;> linarith

theorem sum_GK (f : Fin 3 → ℝ) : ∑ b ∈ GK, f b = f 0 + f 1 := by
  rw [GK, Finset.sum_pair (by decide)]

theorem costly_K : CostlyTransfers KL GK 2 := by
  intro l' _ τ hpaid hreach
  have hc : ∀ s, 2 * τ s 0 + τ s 1 ≤ 0 ∧ τ s 0 + 2 * τ s 1 ≤ 0 := fun s => by
    have := hpaid s
    simp only [paid, received, sum_GK] at this
    exact costly_two this
  have hlo : ∀ s, 0 ≤ (l' s).1.1 + τ s 0 ∧ 0 ≤ (l' s).1.2 + τ s 1 := fun s => by
    obtain ⟨⟨k0, -, hk0⟩, -⟩ := hreach s 0 (by simp [GK])
    obtain ⟨⟨k1, -, hk1⟩, -⟩ := hreach s 1 (by simp [GK])
    rw [welK, welK] at hk0 hk1
    simp [wK] at hk0 hk1
    exact ⟨by linarith [(k0 s).2.1], by linarith [(k1 s).2.2.1]⟩
  let l'' : LK := fun s => ⟨((l' s).1.1 + τ s 0, (l' s).1.2 + τ s 1), (hlo s).1, (hlo s).2,
    by have := (l' s).2.2.2.1; linarith [(hc s).1], by have := (l' s).2.2.2.2; linarith [(hc s).2]⟩
  refine ⟨l'', Set.mem_univ _, fun s b => ?_⟩
  rw [welK, welK]
  fin_cases b <;> simp [wK, l'', GK] <;> ring

def ptK (x y : ℝ) (h : (x, y) ∈ R2) : LK := fun _ => ⟨(x, y), h⟩

theorem noFree_K : NoFreeTransfers KL GK := by
  have hc : ((1 : ℝ), (1 : ℝ)) ∈ R2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ R2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hx : ((3 / 2 : ℝ), (0 : ℝ)) ∈ R2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  refine ⟨ptK 1 1 hc, Set.mem_univ _, fun _ b => if b = 0 then 1 / 4 else if b = 1 then -(1 / 4) else 0,
    fun s => by rw [sum_GK]; simp, fun s b hb => ?_, ?_⟩
  · have hb' : b = 0 ∨ b = 1 := by simpa [GK] using hb
    rcases hb' with rfl | rfl
    · refine ⟨⟨ptK 0 0 hz, Set.mem_univ _, ?_⟩, ⟨ptK (3 / 2) 0 hx, Set.mem_univ _, ?_⟩⟩ <;>
        simp [welK, wK, ptK] <;> norm_num
    · refine ⟨⟨ptK 0 0 hz, Set.mem_univ _, ?_⟩, ⟨ptK 1 1 hc, Set.mem_univ _, ?_⟩⟩ <;>
        simp [welK, wK, ptK] <;> norm_num
  · rintro ⟨l'', -, hw⟩
    have h0 := hw 0 0
    have h1 := hw 0 1
    simp [welK, wK, ptK, GK] at h0 h1
    have hm := (l'' 0).2.2.2.1
    linarith

theorem costly_world : BadMinority KL ∧ CostlyTransfers KL GK 2 ∧ NoFreeTransfers KL GK ∧
    ¬ BoundedTransfers KL GK :=
  ⟨badMinority_mk3, costly_K, noFree_K, fun hB => clash_free_transfers hB noFree_K⟩

noncomputable def slKR : KillingRegime.KR where
  U := 0
  S := 1
  X := 1
  A := 1
  R := 0
  D := 10
  d := 1
  L := 1
  g := 0
  X_pos := by norm_num
  d_nonneg := by norm_num
  L_pos := by norm_num
  Ld_lt := by norm_num
  g_nonneg := le_rfl

theorem sl_model : slKR.S ≤ slKR.X ∧ 0 < slKR.d ∧ slKR.BanRegion :=
  ⟨le_rfl, by norm_num [slKR], KillingRegime.KR.ban_of_no_net_saving slKR (by norm_num [slKR]) le_rfl⟩

noncomputable def qPI (s x : Bool) : ℝ := if s = x then 1 / 2 else 0

def uPI (a s : Bool) : ℝ := if a = s then 1 else 0

theorem optimal_PI : PaternalismInfo.Optimal qPI uPI id :=
  PaternalismInfo.optimal_of_pointwise fun x a => by
    simp only [PaternalismInfo.score, qPI, uPI, Fintype.sum_bool, id]
    cases x <;> cases a <;> norm_num

theorem pi_model : PaternalismInfo.Garbling (PaternalismInfo.idK (X := Bool)) ∧
    ∀ d : Bool → Bool, PaternalismInfo.valO qPI PaternalismInfo.idK uPI d ≤ PaternalismInfo.val qPI uPI id :=
  ⟨PaternalismInfo.garbling_idK, fun d => PaternalismInfo.official_le PaternalismInfo.garbling_idK optimal_PI d⟩

theorem joint_consistent :

    (∃ (W : World) (C : Contract W), JointAllII.JointII W C) ∧

    (∀ b : (Worlds.humans 3).Being, (Worlds.humans 3).kind b = .human) ∧ BadMinority CJ ∧

    PremiseUT.UT {pairT} ∧ CJ.Superior JL.tB JL.tP ∧

    (∃ O : ResidueRules.OfficeConsent CJ JL.ocP JL.ocB, ∃ s b, 0 < O.a s b) ∧ CJ.Superior JL.ocB JL.ocP ∧

    Nonempty (Sanctions.ErrorSanction ledgerJ JL.sR JL.sI) ∧ CJ.Superior JL.sR JL.sI ∧

    (∀ s b, (∑ t ∈ CJ.states, CJ.prob t * CJ.welfare JL.dE t b) / mass CJ ≤ CJ.welfare JL.dN s b) ∧
      CJ.Superior JL.dN JL.dE ∧

    CJ.Superior JL.hN JL.hE ∧

    ResidueRules.AWM CJ (· = JL.awT) ∧ RankedRules.Verdict CJ JL.awC JL.awT ∧

    ResidueMarkets.AddsSuffering CJ JL.gP JL.gB univ ∧ ResidueMarkets.AddsSuffering CJ JL.pS JL.pB univ ∧
      ResidueMarkets.AddsSuffering CJ JL.cN JL.cR univ ∧ ¬ Step1Veiled.VeiledProtects CJ JL.gP ∧ ¬ Step1Veiled.VeiledProtects CJ JL.pS ∧
      ¬ Step1Veiled.VeiledProtects CJ JL.cN ∧

    (∀ b ∈ (univ : Finset (Fin 3)), ∀ r : Fin 3,
      ∑ s ∈ CJ.states.filter (fun s => role s b = r), CJ.prob s = 1) ∧
      (∀ b, CJ.expect id JL.grN b < CJ.expect id JL.grM b) ∧

    INOn CJ {JL.shF, JL.shE} (fun _ => 0) (fun _ => 1) scJ ∧ CJ.Superior JL.shF JL.shE ∧
      (¬ ∃ (base κ : Fin 3 → ℝ) (SC : JL → ℝ), ResidueCivil.Diversified CJ base κ SC) ∧

    (BadMinority KL ∧ CostlyTransfers KL GK 2 ∧ NoFreeTransfers KL GK ∧ ¬ BoundedTransfers KL GK) ∧

    (slKR.S ≤ slKR.X ∧ 0 < slKR.d ∧ slKR.BanRegion) ∧
    (PaternalismInfo.Garbling (PaternalismInfo.idK (X := Bool)) ∧
      ∀ d : Bool → Bool, PaternalismInfo.valO qPI PaternalismInfo.idK uPI d ≤ PaternalismInfo.val qPI uPI id) :=
  ⟨JointAllII.jointAllII_consistent, hp_J, g3_J, ut_J, PremiseUT.Unreliable.superior (ut_J pairT rfl),
    ⟨officeJ, officeJ_abused⟩, officeJ.superior officeJ_abused, ⟨sanctionJ⟩,
    (ResidueRules.torture_sanction_rejected sanctionJ (feasible_J _)
      ⟨0, 1, ⟨rfl, rfl⟩, Or.inl ⟨by norm_num [sanctionJ], by norm_num [sanctionJ]⟩⟩).1,
    db_floor, ResidueRules.pricedDischarge_superior db_floor db_strict, hu_superior, awm_J,
    ResidueRules.carveout_beats_total awl_J, gt_J, ps_J, cr_J,
    ResidueMarkets.adds_not_protects gt_J (feasible_J _), ResidueMarkets.adds_not_protects ps_J (feasible_J _),
    ResidueMarkets.adds_not_protects cr_J (feasible_J _), gr_J, gr_bite, in_J, in_superior, not_IN_global,
    costly_world, sl_model, pi_model⟩

end Lex.JointWitness
