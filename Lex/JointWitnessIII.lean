import Lex.JointWitnessII
import Lex.CareInsured
import Lex.APBridge
import Lex.PremiseFactsII
import Lex.CompelledDonation
import Lex.FoundationsThree
import Lex.LiabilityPayer
import Lex.LambdaDerived
import Lex.CoreExtSilence

open Finset Filter

namespace Lex.JointWitnessIII

open JointSociety JointWitnessII
open JointAllII (InD envMax LawT baseT DB pAdd linS_ind welT)
open JointWitness (JL wJ)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {lam : ℝ}

def gb (i : Fin 3) : ℕ × Fin 3 := (12 + i.val, 0)

def GB : Finset (ℕ × Fin 3) := univ.image gb

def ixB (b : ℕ × Fin 3) : Fin 3 := ⟨b.1 % 3, Nat.mod_lt _ (by norm_num)⟩

theorem ixB_gb (i : Fin 3) : ixB (gb i) = i := by
  fin_cases i <;> rfl

theorem gb_inj {i j : Fin 3} (h : gb i = gb j) : i = j := by
  rw [← ixB_gb i, ← ixB_gb j, h]

theorem gb_mem (i : Fin 3) : gb i ∈ GB := mem_image_of_mem gb (mem_univ i)

theorem cases_GB (b : ℕ × Fin 3) : (∃ i, b = gb i) ∨ b ∉ GB := by
  by_cases h : b ∈ GB
  · obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact Or.inl ⟨i, hi.symm⟩
  · exact Or.inr h

theorem gb_DB (i : Fin 3) : DB (gb i) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [gb] <;> omega

theorem GB_DB : ∀ b ∈ GB, DB b := fun b hb => by
  rcases cases_GB b with ⟨i, rfl⟩ | h
  · exact gb_DB i
  · exact absurd hb h

theorem sum_GB (f : ℕ × Fin 3 → ℝ) : ∑ b ∈ GB, f b = f (gb 0) + f (gb 1) + f (gb 2) := by
  rw [GB, sum_image fun i _ j _ h => gb_inj h, Fin.sum_univ_three]

noncomputable def liftB (v : Fin 3 → Fin 3 → ℝ) (s : Fin 3) (b : ℕ × Fin 3) : ℝ :=
  if b ∈ GB then v s (ixB b) else 0

@[simp] theorem liftB_gb (v : Fin 3 → Fin 3 → ℝ) (s i : Fin 3) : liftB v s (gb i) = v s i := by
  simp [liftB, gb_mem, ixB_gb]

theorem liftB_out {b : ℕ × Fin 3} (h : b ∉ GB) (v : Fin 3 → Fin 3 → ℝ) (s : Fin 3) : liftB v s b = 0 := by
  simp [liftB, h]

noncomputable def w0 (b : ℕ × Fin 3) : ℝ := welS lStar 0 (linS b)

theorem welS_star_state (s : Fin 3) (k : ℕ × Bool) : welS lStar s k = welS lStar 0 k := by
  unfold welS; rw [sufS_star, sufS_star]

theorem wel_star (s : Fin 3) (b : ℕ × Fin 3) : (CL lam).welfare (.inl lStar) s b = w0 b :=
  welS_star_state s (linS b)

theorem welS_star_ge3 (n : ℕ) (s : Fin 3) : welS lStar s (n + 1 + 1 + 1, false) = 3 := by
  unfold welS; rw [sufS_star]; simp [envS, useS, lStar]

theorem w0_gb (i : Fin 3) : w0 (gb i) = 3 := by
  have h := welS_star_ge3 (9 + i.val) 0
  rw [show 9 + i.val + 1 + 1 + 1 = 12 + i.val by omega] at h
  show welS lStar 0 (linS (12 + i.val, 0)) = 3
  rw [linS_ind]; exact h

def lLow : LawS := {lStar with sustain := false, animal := 0}

theorem welS_low_ge3 (n : ℕ) (s : Fin 3) : welS lLow s (n + 1 + 1 + 1, false) = -1 := by
  simp [welS, sufS, harmS, restS, penS, envS, useS, lLow, lStar]; norm_num

noncomputable def blk (v : Fin 3 → Fin 3 → ℝ) : LawT := .inr (lStar, pAdd (.inl lStar) GB (fun s b => v s (ixB b)))

theorem wel_blk {v : Fin 3 → Fin 3 → ℝ} (hv : ∀ s i, v s i ≤ 0) (s : Fin 3) (b : ℕ × Fin 3) :
    (CL lam).welfare (blk v) s b = w0 b + liftB v s b := by
  by_cases hD : DB b
  · obtain ⟨n, i⟩ := b
    obtain ⟨hi, h2, h9⟩ := hD
    simp only at hi h2 h9
    subst hi
    have hk : InD (n, false) := ⟨rfl, h2, h9⟩
    have hp : pAdd (.inl lStar) GB (fun s b => v s (ixB b)) s n = w0 (n, 0) + liftB v s (n, 0) := by
      show welS lStar s (n, false) + (if (n, (0 : Fin 3)) ∈ GB then v s (ixB (n, 0)) else 0) =
        welS lStar 0 (linS (n, 0)) + (if (n, (0 : Fin 3)) ∈ GB then v s (ixB (n, 0)) else 0)
      rw [linS_ind, welS_star_state s]
    have hl : liftB v s (n, 0) ≤ 0 := by
      unfold liftB; split_ifs
      · exact hv _ _
      · exact le_rfl
    have he : w0 (n, 0) ≤ envMax n := by
      unfold w0; rw [linS_ind]; exact JointAllII.welS_le_envMax lStar 0 (n, false)
    show welT (blk v) s (linS (n, 0)) = _
    rw [linS_ind]
    show (if InD (n, false) then min (pAdd (.inl lStar) GB (fun s b => v s (ixB b)) s n) (envMax n)
      else welS lStar s (n, false)) = _
    rw [if_pos hk, hp]
    exact min_eq_left (by linarith)
  · rw [welfare_out hD, liftB_out (fun h => hD (GB_DB _ h)), add_zero]
    exact welS_star_state s (linS b)

theorem feas_blk (hlam : 1 ≤ lam) {v : Fin 3 → Fin 3 → ℝ} (hv : ∀ s i, v s i ≤ 0) (hv4 : ∀ s i, -4 ≤ v s i) :
    blk v ∈ (CL lam).feasible := by
  have hx : FeasL lam (.inl lStar) := (by decide : lStar.animal ≠ 2)
  have hlow : FeasL lam (.inl lLow) := (by decide : lLow.animal ≠ 2)
  refine feasL_pAdd hlam GB_DB hx (fun s => Finset.sum_nonpos fun b _ => ?_) (fun s b hb => ?_)
  · unfold phiL; rw [max_eq_right (hv s _)]; linarith [hv s (ixB b)]
  · rcases cases_GB b with ⟨i, rfl⟩ | h
    · have e1 : (CL lam).welfare (.inl lStar) s (gb i) = 3 := by rw [wel_star, w0_gb]
      have e2 : (CL lam).welfare (.inl lLow) s (gb i) = -1 := by
        have h := welS_low_ge3 (9 + i.val) s
        rw [show 9 + i.val + 1 + 1 + 1 = 12 + i.val by omega] at h
        show welS lLow s (linS (12 + i.val, 0)) = -1
        rw [linS_ind]; exact h
      rw [e1, ixB_gb]
      exact ⟨⟨.inl lLow, hlow, by rw [e2]; linarith [hv4 s i]⟩, ⟨.inl lStar, hx, by rw [e1]; linarith [hv s i]⟩⟩
    · exact absurd hb h

theorem states_L : (CL lam).states = univ := rfl
theorem prob_L (s : Fin 3) : (CL lam).prob s = 1 := rfl
theorem chance_L (b : ℕ × Fin 3) : (CL lam).chance b = chS b := rfl
theorem mass_L : Contract.mass (CL lam) = 3 := by
  show ∑ _s : Fin 3, (1 : ℝ) = 3
  norm_num
theorem mass_L_pos : 0 < Contract.mass (CL lam) := by rw [mass_L]; norm_num
theorem chance_gb (i : Fin 3) : (CL lam).chance (gb i) = 1 / 2 := by
  rw [chance_L]; simp [chS, gb]

theorem wJ_ge (l : JL) (s b : Fin 3) : -5 ≤ wJ l s b := by
  cases l <;> simp only [wJ]
  all_goals first
    | (unfold ResidueRules2.Models.wH; split_ifs <;> norm_num)
    | (unfold JointWitness.uGR; split_ifs <;> norm_num)
    | (split_ifs <;> norm_num)
    | norm_num

noncomputable def vJ (j : JL) (s i : Fin 3) : ℝ := wJ j s i / 2

theorem vJ_nonpos (j : JL) (s i : Fin 3) : vJ j s i ≤ 0 := by
  unfold vJ; linarith [JointWitness.wJ_nonpos j s i]

theorem vJ_ge (j : JL) (s i : Fin 3) : -4 ≤ vJ j s i := by
  unfold vJ; linarith [wJ_ge j s i]

noncomputable def bJ (j : JL) : LawT := blk (vJ j)

theorem welB (j : JL) (s : Fin 3) (b : ℕ × Fin 3) :
    (CL lam).welfare (bJ j) s b = w0 b + liftB (vJ j) s b :=
  wel_blk (vJ_nonpos j) s b

theorem welB_gb (j : JL) (s i : Fin 3) : (CL lam).welfare (bJ j) s (gb i) = 3 + wJ j s i / 2 := by
  rw [welB, liftB_gb, w0_gb]; rfl

theorem welT_gb (j : JL) (s i : Fin 3) : welT (bJ j) s (linS (gb i)) = 3 + wJ j s i / 2 :=
  welB_gb (lam := 0) j s i

theorem welT_blk_gb {v : Fin 3 → Fin 3 → ℝ} (hv : ∀ s i, v s i ≤ 0) (s i : Fin 3) :
    welT (blk v) s (linS (gb i)) = 3 + v s i := by
  have := wel_blk (lam := 0) hv s (gb i)
  rw [liftB_gb, w0_gb] at this
  exact this

theorem chS_gb (i : Fin 3) : chS (gb i) = 1 / 2 := by simp [chS, gb]

theorem feasJ (hlam : 1 ≤ lam) (j : JL) : bJ j ∈ (CL lam).feasible :=
  feas_blk hlam (vJ_nonpos j) (vJ_ge j)

theorem welB_out {b : ℕ × Fin 3} (hb : b ∉ GB) (j : JL) (s : Fin 3) : (CL lam).welfare (bJ j) s b = w0 b := by
  rw [welB, liftB_out hb, add_zero]

theorem welT_out {b : ℕ × Fin 3} (hb : b ∉ GB) (j : JL) (s : Fin 3) : welT (bJ j) s (linS b) = w0 b :=
  welB_out (lam := 0) hb j s

theorem bJ_ne {j j' : JL} {s i : Fin 3} (h : wJ j s i ≠ wJ j' s i) : bJ j ≠ bJ j' := fun he => by
  have := congrArg (fun x => (CL 1).welfare x s (gb i)) he
  simp only at this
  rw [welT_gb, welT_gb] at this
  exact h (by linarith)

theorem pareto_lift {j j' : JL} (h1 : ∀ s i, wJ j' s i ≤ wJ j s i) {s0 i0 : Fin 3} (h2 : wJ j' s0 i0 < wJ j s0 i0) :
    (CL lam).ParetoBetter (bJ j) (bJ j') := by
  refine ⟨fun s b => ?_, s0, gb i0, ?_⟩
  · rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [welB_gb, welB_gb]; linarith [h1 s i]
    · rw [welB_out hb, welB_out hb]
  · rw [welB_gb, welB_gb]; linarith

noncomputable def tortureL (lam : ℝ) : RankedRules.Torture (CL lam) (bJ .tP) (bJ .tB) where
  info _ _ := 0
  base s b := w0 b + liftB (vJ .tB) s b
  avert _ _ _ := 0
  avert_mono _ _ := monotone_const
  pain s b := liftB (vJ .tB) s b - liftB (vJ .tP) s b
  pain_nonneg s b := by
    rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [liftB_gb, liftB_gb]; simp only [vJ, wJ]; split_ifs <;> norm_num
    · rw [liftB_out hb, liftB_out hb]; norm_num
  pain_some := ⟨0, gb 0, by rw [liftB_gb, liftB_gb]; norm_num [vJ, wJ]⟩
  welfare_T s b := by rw [welB]; ring
  welfare_B s b := by rw [welB]; ring

noncomputable def pairL (lam : ℝ) : RulesAbove.PairModel := ⟨_, CL lam, bJ .tP, bJ .tB⟩

theorem ut_L : PremiseUT.UT {pairL lam} := fun M hM => by
  rw [Set.mem_singleton_iff] at hM
  subst hM
  exact Or.inl ⟨tortureL lam, fun _ => le_rfl⟩

noncomputable def officeL (lam : ℝ) : ResidueRules.OfficeConsent (CL lam) (bJ .ocP) (bJ .ocB) where
  u _ _ := 0
  a s b := liftB (vJ .ocB) s b - liftB (vJ .ocP) s b
  u_nonpos _ _ := le_rfl
  a_nonneg s b := by
    rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [liftB_gb, liftB_gb]; simp only [vJ, wJ]; split_ifs <;> norm_num
    · rw [liftB_out hb, liftB_out hb]; norm_num
  welfare_eq s b := by rw [welB, welB]; ring

theorem officeL_abused : ∃ s b, 0 < (officeL lam).a s b :=
  ⟨2, gb 0, by show 0 < liftB _ 2 (gb 0) - liftB _ 2 (gb 0); rw [liftB_gb, liftB_gb]; norm_num [vJ, wJ]⟩

noncomputable def ledgerL (lam : ℝ) : Contract.Ledger (CL lam) where
  out _ _ b := w0 b
  burden l s b := w0 b - (CL lam).welfare l s b
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by ring

noncomputable def sanctionL (lam : ℝ) : Sanctions.ErrorSanction (ledgerL lam) (bJ .sR) (bJ .sI) where
  wrong s b := s = 0 ∧ b = gb 1
  D _ := 3 / 2
  served _ _ := 3 / 2
  κ := 1 / 2
  same_conduct := rfl
  same_receipt _ _ := rfl
  irr_wrong s b h := by
    obtain ⟨rfl, rfl⟩ := h
    show w0 (gb 1) - (CL lam).welfare (bJ .sI) 0 (gb 1) = 3 / 2
    rw [welB_gb, w0_gb]; norm_num [wJ]
  rev_wrong s b h := by
    obtain ⟨rfl, rfl⟩ := h
    show w0 (gb 1) - (CL lam).welfare (bJ .sR) 0 (gb 1) = (1 - 1 / 2) * (3 / 2)
    rw [welB_gb, w0_gb]; norm_num [wJ]
  rest s b h := by
    show w0 b - (CL lam).welfare (bJ .sR) s b = w0 b - (CL lam).welfare (bJ .sI) s b
    rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [welB_gb, welB_gb]
      have : ¬ (s = 0 ∧ i = 1) := fun h' => h ⟨h'.1, by rw [h'.2]⟩
      simp only [wJ, if_neg this]
    · rw [welB_out hb, welB_out hb]
  served_nonneg _ _ := by norm_num
  served_le _ _ := le_rfl
  κ_nonneg := by norm_num
  κ_le := by norm_num

theorem db_floorL (s : Fin 3) (b : ℕ × Fin 3) :
    (∑ t ∈ (CL lam).states, (CL lam).prob t * (CL lam).welfare (bJ .dE) t b) / Contract.mass (CL lam) ≤
      (CL lam).welfare (bJ .dN) s b := by
  rw [mass_L, states_L]
  simp only [prob_L, one_mul, Fin.sum_univ_three]
  rcases cases_GB b with ⟨i, rfl⟩ | hb
  · simp only [welT_gb]
    fin_cases i <;> fin_cases s <;> norm_num [wJ]
  · simp only [welT_out hb]; linarith

theorem db_strictL : (CL lam).expect id (bJ .dE) (gb 0) < (CL lam).expect id (bJ .dN) (gb 0) := by
  simp only [Contract.expect, states_L, prob_L, one_mul, id, Fin.sum_univ_three, welT_gb]
  norm_num [wJ]

theorem hu_superiorL : (CL lam).Superior (bJ .hN) (bJ .hE) :=
  Contract.superior_of_paretoBetter (pareto_lift (s0 := 0) (i0 := 0)
    (fun s i => by simp only [wJ, ResidueRules2.Models.wH]; split_ifs <;> norm_num)
    (by norm_num [wJ, ResidueRules2.Models.wH]))

noncomputable def awCostL (s : Fin 3) (b : ℕ × Fin 3) : ℝ := liftB (fun _ i => JointWitness.awCost 0 i / 2) s b
noncomputable def awConcernL (s : Fin 3) (b : ℕ × Fin 3) : ℝ :=
  liftB (fun _ i => JointWitness.awConcern 0 i / 2) s b

theorem awl_L : VeilAnimals.AWL (CL lam) (bJ .awT) (bJ .awC) awCostL awConcernL where
  aw := ⟨fun s b => by
    unfold awCostL awConcernL
    rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [welB_gb, welB_gb, liftB_gb, liftB_gb]
      fin_cases i <;> norm_num [wJ, JointWitness.awCost, JointWitness.awConcern]
    · rw [welB_out hb, welB_out hb, liftB_out hb, liftB_out hb]; ring⟩
  aggregate := Filter.eventually_atTop.2 ⟨14, fun T hT => by
    have hsub : GB ⊆ socWorld.upto T := fun b hb => by
      rcases cases_GB b with ⟨i, rfl⟩ | h
      · rw [World.mem_upto]; show 12 + i.val ≤ T; have := i.isLt; omega
      · exact absurd hb h
    refine Finset.sum_nonpos fun s _ => ?_
    have hz : ∀ b ∈ socWorld.upto T, b ∉ GB →
        (CL lam).prob s * (CL lam).chance b * (awConcernL s b - awCostL s b) = 0 := fun b _ hb => by
      unfold awCostL awConcernL; rw [liftB_out hb, liftB_out hb]; ring
    rw [← Finset.sum_subset hsub hz, sum_GB]
    simp only [awCostL, awConcernL, liftB_gb, prob_L, chance_gb, chS_gb]
    norm_num [JointWitness.awCost, JointWitness.awConcern]⟩
  bottom s b s' b' _ h2 := by
    unfold awCostL awConcernL at h2
    rcases cases_GB b' with ⟨i', rfl⟩ | hb'
    · rw [liftB_gb, liftB_gb] at h2
      have hi' : i' = 0 := by
        by_contra hne
        simp only [JointWitness.awCost, JointWitness.awConcern, if_neg hne] at h2
        norm_num at h2
      subst hi'
      rw [welB_gb]
      rcases cases_GB b with ⟨i, rfl⟩ | hb
      · rw [welB_gb]; simp only [wJ]; split_ifs <;> norm_num
      · rw [welB_out hb]
        have := floor_starT (lam := lam) s b
        rw [wel_star] at this
        norm_num [wJ]; linarith
    · rw [liftB_out hb', liftB_out hb'] at h2; exact absurd h2 (lt_irrefl 0)
  loser := ⟨0, by rw [states_L]; exact mem_univ _, gb 0, by
    unfold awCostL awConcernL; rw [liftB_gb, liftB_gb]; norm_num [JointWitness.awCost, JointWitness.awConcern]⟩

theorem awm_L (hlam : 1 ≤ lam) : ResidueRules.AWM (CL lam) (· = bJ .awT) := fun l _ hl => by
  subst hl
  exact ⟨bJ .awC, feasJ hlam _, bJ_ne (s := 0) (i := 0) (by norm_num [wJ]), awCostL, awConcernL, awl_L⟩

theorem sufB (j : JL) (s : Fin 3) (b : ℕ × Fin 3) :
    (CL lam).suffering (bJ j) s b = envMax (linS b).1 - (w0 b + liftB (vJ j) s b) := by
  rw [← welB (lam := lam) j s b]; rfl

theorem adds_lift {jX jY : JL} (h1 : ∀ s i, wJ jX s i ≤ wJ jY s i) {s0 i0 : Fin 3}
    (h2 : wJ jX s0 i0 < wJ jY s0 i0) : ResidueMarkets.AddsSuffering (CL lam) (bJ jX) (bJ jY) GB := by
  refine ⟨fun s b hb => by rw [sufB, sufB, liftB_out hb, liftB_out hb], fun s b => ?_, s0, gb i0, ?_⟩
  · rw [sufB, sufB]
    rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [liftB_gb, liftB_gb]; unfold vJ; linarith [h1 s i]
    · rw [liftB_out hb, liftB_out hb]
  · rw [sufB, sufB, liftB_gb, liftB_gb]; unfold vJ; linarith

theorem gt_L : ResidueMarkets.AddsSuffering (CL lam) (bJ .gP) (bJ .gB) GB :=
  adds_lift (s0 := 0) (i0 := 0) (fun s i => by simp only [wJ]; split_ifs <;> norm_num) (by norm_num [wJ])

theorem ps_L : ResidueMarkets.AddsSuffering (CL lam) (bJ .pS) (bJ .pB) GB :=
  adds_lift (s0 := 1) (i0 := 1) (fun s i => by simp only [wJ]; split_ifs <;> norm_num) (by norm_num [wJ])

theorem cr_L : ResidueMarkets.AddsSuffering (CL lam) (bJ .cN) (bJ .cR) GB :=
  adds_lift (s0 := 2) (i0 := 2) (fun s i => by simp only [wJ]; split_ifs <;> norm_num) (by norm_num [wJ])

theorem gr_L : ∀ b ∈ GB, ∀ r : Fin 3,
    ∑ s ∈ (CL lam).states.filter (fun s => JointWitness.role s (ixB b) = r), (CL lam).prob s = 1 := by
  intro b _ r
  rw [states_L, Finset.sum_filter, Fin.sum_univ_three]
  simp only [prob_L, JointWitness.role]
  generalize ixB b = i
  fin_cases i <;> fin_cases r <;> simp

theorem gr_biteL (i : Fin 3) :
    (CL lam).expect id (bJ .grN) (gb i) < (CL lam).expect id (bJ .grM) (gb i) := by
  simp only [Contract.expect, states_L, prob_L, one_mul, id, Fin.sum_univ_three, welT_gb, wJ, JointWitness.uGR,
    JointWitness.role]
  fin_cases i <;> simp <;> norm_num

noncomputable def scL (x : LawT) : ℝ := by
  classical exact if x = bJ .shF then 1 else 2

theorem bJ_shE_ne : bJ .shE ≠ bJ .shF := bJ_ne (s := 0) (i := 0) (by norm_num [wJ])

theorem in_L : CareInsured.INClass (CL lam) {bJ .shF, bJ .shE} (GB : Set (ℕ × Fin 3)) w0 (fun _ => 1 / 2) scL := by
  refine ⟨fun _ _ => by norm_num, fun l hl s b hb => ?_⟩
  rcases cases_GB b with ⟨i, rfl⟩ | h
  · rcases hl with rfl | rfl
    · rw [welB_gb, w0_gb]; simp [scL]; norm_num [wJ]
    · rw [welB_gb, w0_gb]; simp [scL, bJ_shE_ne]; norm_num [wJ]
  · exact absurd (Finset.mem_coe.1 hb) h

theorem in_superiorL : (CL lam).Superior (bJ .shF) (bJ .shE) :=
  Contract.superior_of_paretoBetter (pareto_lift (s0 := 0) (i0 := 0) (fun s i => by norm_num [wJ])
    (by norm_num [wJ]))

theorem not_IN_global_L :
    ¬ ∃ (base κ : ℕ × Fin 3 → ℝ) (SC : LawT → ℝ), ResidueCivil.Diversified (CL lam) base κ SC := by
  rintro ⟨_, _, _, h⟩
  have := JointWitness.diversified_state_free h (bJ .ocP) 2 0 (gb 0)
  rw [welB_gb, welB_gb] at this
  norm_num [wJ] at this

noncomputable def vR (s i : Fin 3) : ℝ := if s = i then -((i.val : ℝ) + 1) / 2 else 0

noncomputable def vI (_s _i : Fin 3) : ℝ := -1 / 3

theorem vR_nonpos (s i : Fin 3) : vR s i ≤ 0 := by
  unfold vR; split_ifs
  · have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    linarith
  · exact le_rfl

theorem vR_ge (s i : Fin 3) : -4 ≤ vR s i := by
  unfold vR; split_ifs
  · have : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    linarith
  · norm_num

theorem vI_nonpos (s i : Fin 3) : vI s i ≤ 0 := by unfold vI; norm_num

noncomputable def tR (b : ℕ × Fin 3) : ℝ := if b ∈ GB then (1 - ((ixB b).val : ℝ)) / 6 else 0

theorem likeStart_L : PremiseFacts.LikeStart (CL lam) GB (blk vR) 3 (1 / 3) tR where
  mean b hb := by
    rcases cases_GB b with ⟨i, rfl⟩ | h
    · rw [mass_L, states_L]
      simp only [prob_L, one_mul, Fin.sum_univ_three, welT_blk_gb vR_nonpos, tR, gb_mem, if_true, ixB_gb]
      fin_cases i <;> norm_num [vR]
    · exact absurd hb h
  cancel := by
    rw [sum_GB]
    simp only [chance_gb, chS_gb, tR, gb_mem, if_true, ixB_gb]
    norm_num

theorem likeStart_prefersL : (CL lam).Prefers (blk vI) (blk vR) :=
  PremiseFacts.likeStart_prefers likeStart_L le_rfl mass_L_pos
    (fun s b hb => by
      rcases cases_GB b with ⟨i, rfl⟩ | h
      · rw [wel_blk vI_nonpos, liftB_gb, w0_gb]; norm_num [vI]
      · exact absurd hb h)
    (fun s b hb => by rw [wel_blk vI_nonpos, wel_blk vR_nonpos, liftB_out hb, liftB_out hb])

def exposedX (s : Fin 3) (b : ℕ × Fin 3) : Prop := b ∉ GB ∨ s = ixB b

noncomputable def vX (_s _i : Fin 3) : ℝ := -1 / 4

noncomputable def vN (s i : Fin 3) : ℝ := if s = i then -2 else 0

theorem vX_nonpos (s i : Fin 3) : vX s i ≤ 0 := by unfold vX; norm_num
theorem vN_nonpos (s i : Fin 3) : vN s i ≤ 0 := by unfold vN; split_ifs <;> norm_num

open Classical in
theorem expChance_X (b : ℕ × Fin 3) :
    PremiseFacts.expChance (C := CL lam) exposedX b ∈ Set.Icc (1 / 8 : ℝ) 1 := by
  unfold PremiseFacts.expChance
  rw [mass_L, states_L]
  rcases cases_GB b with ⟨i, rfl⟩ | hb
  · have : (univ.filter fun s : Fin 3 => exposedX s (gb i)) = {i} := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_singleton, exposedX, ixB_gb, gb_mem, not_true_eq_false,
        false_or]
    rw [this, sum_singleton, prob_L]
    constructor <;> norm_num
  · have : (univ.filter fun s : Fin 3 => exposedX s b) = univ := by
      ext s; simp only [mem_filter, mem_univ, true_and, exposedX, hb, not_false_eq_true, true_or]
    rw [this]
    simp only [prob_L, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> norm_num

theorem band_cmp {φ : ℝ → ℝ} (hφ : Chooser φ) {p : ℝ} (hp0 : 1 / 8 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * φ 3 + p * φ 1 ≤ (1 - p) * φ (11 / 4) + p * φ (11 / 4) := by
  have hj := Contract.jensen2 hφ (p := 1 - p) (a := 3) (b := 1) (by linarith) (by linarith)
  have hm := hφ.1 (show (1 - p) * 3 + (1 - (1 - p)) * 1 ≤ 11 / 4 by nlinarith)
  have e2 : (1 - (1 - p)) = p := by ring
  rw [e2] at hj hm
  calc (1 - p) * φ 3 + p * φ 1 ≤ φ ((1 - p) * 3 + p * 1) := hj
    _ ≤ φ (11 / 4) := hm
    _ = (1 - p) * φ (11 / 4) + p * φ (11 / 4) := by ring

open Classical in

theorem band_L : (CL lam).Prefers (blk vX) (blk vN) := by
  refine PremiseFacts.prefers_of_band (exposed := exposedX)
    (g := fun b => w0 b + if b ∈ GB then -1 / 4 else 0) (w := fun b => w0 b + if b ∈ GB then -1 / 4 else 0)
    (g' := fun b => w0 b + if b ∈ GB then 0 else 0) (w' := fun b => w0 b + if b ∈ GB then -2 else 0)
    (fun s b => ?_) (fun s b => ?_) mass_L_pos expChance_X (fun p hp b φ hφ => ?_)
  · rw [wel_blk vX_nonpos, ite_self]; unfold liftB vX; rfl
  · rw [wel_blk vN_nonpos]
    rcases cases_GB b with ⟨i, rfl⟩ | hb
    · rw [liftB_gb]
      simp only [exposedX, gb_mem, not_true_eq_false, false_or, ixB_gb, if_true, vN]
      split_ifs <;> ring
    · rw [liftB_out hb]
      simp only [exposedX, hb, not_false_eq_true, true_or, if_true, if_false]
  · unfold Concentration.lv
    by_cases hb : b ∈ GB
    · rcases cases_GB b with ⟨i, rfl⟩ | h
      · simp only [gb_mem, if_true, w0_gb]
        obtain ⟨hp0, hp1⟩ := hp
        rw [show (3 : ℝ) + 0 = 3 by norm_num, show (3 : ℝ) + -2 = 1 by norm_num,
          show (3 : ℝ) + -1 / 4 = 11 / 4 by norm_num]
        exact band_cmp hφ hp0 hp1
      · exact absurd hb h
    · simp only [hb, if_false]
      exact le_rfl

theorem cl_L (n : ℕ) :
    (Contract.pBad (CL lam) (n, 1) / Contract.mass (CL lam)) ^ 2 ≤
      (∑ s ∈ (CL lam).states with (CL lam).bad s (n, 1) ∧ (CL lam).bad s (n, 2), (CL lam).prob s) /
        Contract.mass (CL lam) := by
  have h1 : Contract.pBad (CL lam) (n, 1) = 0 := by
    unfold Contract.pBad
    rw [Finset.sum_filter]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hb
    · exact absurd ((badT_iff s (n, 1)).1 hb).1 (by simp)
    · rfl
  have h2 : (∑ s ∈ (CL lam).states with (CL lam).bad s (n, 1) ∧ (CL lam).bad s (n, 2), (CL lam).prob s) = 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hb
    · exact absurd ((badT_iff s (n, 1)).1 hb.1).1 (by simp)
    · rfl
  rw [h1, h2]; norm_num

theorem genW_L (n : ℕ) : Catastrophe.genW (CL lam) n = 1 := by
  unfold Catastrophe.genW
  have : (socWorld.upto n).filter (fun b => socWorld.gen b = n) = {(n, 0), (n, 1), (n, 2)} := by
    ext ⟨m, i⟩
    have h : (m, i) ∈ (socWorld.upto n).filter (fun b => socWorld.gen b = n) ↔ m = n := by
      rw [Finset.mem_filter, World.mem_upto]
      exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩
    rw [h]
    fin_cases i <;> simp
  rw [this]
  simp [chance_L, chS]
  norm_num

theorem bounded_L {ρ : ℝ} (h : 1 ≤ ρ) : PremiseFactsII.BoundedShrink (CL lam) ρ :=
  ⟨by rw [genW_L]; norm_num, h, fun k n _ => by rw [genW_L, genW_L]; linarith⟩

theorem badChance_ind (n : ℕ) : Contract.pBad (CL lam) (n, 0) / Contract.mass (CL lam) = 1 / 3 := by
  rw [mass_L]
  unfold Contract.pBad
  rw [Finset.sum_filter, states_L, Finset.sum_eq_single (⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)]
  · rw [if_pos ((badT_iff _ _).2 ⟨rfl, rfl⟩), prob_L]
  · intro t _ ht
    rw [if_neg]
    intro hb
    exact ht (Fin.ext ((badT_iff _ _).1 hb).2.symm)
  · intro h; exact absurd (mem_univ _) h

theorem independence_L :
    ¬ (instT lam).toControl.Same ((instT lam).holder 0) ((instT lam).holder 1) ∧
      ¬ (instT lam).toControl.Same ((instT lam).holder 1) ((instT lam).holder 0) ∧
      (∀ o : Fin 2, Contract.pBad (CL lam) ((instT lam).holder o) / Contract.mass (CL lam) = 1 / 3) ∧
      ∀ c : ℝ, 1 / 2 < c → c < 1 →
        Contract.pBad (CL lam) ((instT lam).holder 0) / Contract.mass (CL lam) < 3 * c ^ 2 - 2 * c ^ 3 :=
  ⟨not_sameT_01, not_sameT_10, fun o => by rw [holderT_def]; exact badChance_ind _, fun c h0 h1 => by
    rw [holderT_def, badChance_ind]
    exact PremiseFactsII.independent_check_safer (by norm_num) h0 h1⟩

section AP

open HybridRisk

noncomputable abbrev nrm {W : World} (C : Contract W) (hm : 0 < Contract.mass C) : Contract W :=
  { C with
    prob := fun s => C.prob s / Contract.mass C
    prob_pos := fun s => div_pos (C.prob_pos s) hm
    mostly_selfish := fun b hb => by
      beta_reduce
      rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hm).2 (C.mostly_selfish b hb) }

variable {W : World} {C : Contract W}

theorem nrm_sum (hm : 0 < Contract.mass C) : ∑ s ∈ (nrm C hm).states, (nrm C hm).prob s = 1 := by
  show ∑ s ∈ C.states, C.prob s / Contract.mass C = 1
  rw [← Finset.sum_div]; exact div_self hm.ne'

theorem value_nrm (hm : 0 < Contract.mass C) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    (nrm C hm).value T φ l = C.value T φ l / Contract.mass C := by
  show ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s / Contract.mass C * C.chance b * φ (C.welfare l s b) = _
  unfold Contract.value
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem prefers_nrm_iff (hm : 0 < Contract.mass C) {l l' : C.Law} : (nrm C hm).Prefers l l' ↔ C.Prefers l l' := by
  constructor <;> intro h <;> refine h.mono fun T hT φ hφ => ?_
  · have := hT φ hφ
    rw [value_nrm, value_nrm] at this
    exact (div_le_div_iff_of_pos_right hm).1 this
  · rw [value_nrm, value_nrm]; exact (div_le_div_iff_of_pos_right hm).2 (hT φ hφ)

theorem superior_nrm_iff (hm : 0 < Contract.mass C) {l l' : C.Law} :
    (nrm C hm).Superior l l' ↔ C.Superior l l' := by
  constructor
  · rintro ⟨hp, φ, hφ, hlt⟩
    refine ⟨(prefers_nrm_iff hm).1 hp, φ, hφ, hlt.mono fun T hT => ?_⟩
    rw [value_nrm, value_nrm] at hT
    exact (div_lt_div_iff_of_pos_right hm).1 hT
  · rintro ⟨hp, φ, hφ, hlt⟩
    refine ⟨(prefers_nrm_iff hm).2 hp, φ, hφ, hlt.mono fun T hT => ?_⟩
    rw [value_nrm, value_nrm]
    exact (div_lt_div_iff_of_pos_right hm).2 hT

theorem justified_nrm_iff (hm : 0 < Contract.mass C) {l : C.Law} : (nrm C hm).Justified l ↔ C.Justified l := by
  exact ⟨fun h => ⟨h.1, fun l' hl' hs => h.2 l' hl' ((superior_nrm_iff hm).2 hs)⟩,
    fun h => ⟨h.1, fun l' hl' hs => h.2 l' hl' ((superior_nrm_iff hm).1 hs)⟩⟩

variable {cap : W.Being → Prop}

theorem pos_min_le_ex (w : C.State → W.Being → ℝ) (b : W.Being) (t : ℝ) :
    pos C cap (fun x => min x t) w b ≤ ex C w b := by
  unfold pos; split_ifs
  · exact min_le_left _ _
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (C.prob_pos s).le

theorem pos_min_le (hP : ∑ s ∈ C.states, C.prob s = 1) (w : C.State → W.Being → ℝ) (b : W.Being) (t : ℝ) :
    pos C cap (fun x => min x t) w b ≤ t := by
  unfold pos; split_ifs
  · exact min_le_right _ _
  · calc ∑ s ∈ C.states, C.prob s * min (w s b) t ≤ ∑ s ∈ C.states, C.prob s * t :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (C.prob_pos s).le
      _ = t := by rw [← Finset.sum_mul, hP, one_mul]

theorem pos_min_eq (hP : ∑ s ∈ C.states, C.prob s = 1) {w : C.State → W.Being → ℝ} {b : W.Being} {t : ℝ}
    (h : ∀ s, t ≤ w s b) : pos C cap (fun x => min x t) w b = t := by
  unfold pos; split_ifs
  · apply min_eq_right
    unfold ex
    calc t = ∑ s ∈ C.states, C.prob s * t := by rw [← Finset.sum_mul, hP, one_mul]
      _ ≤ ∑ s ∈ C.states, C.prob s * w s b :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le
  · calc ∑ s ∈ C.states, C.prob s * min (w s b) t = ∑ s ∈ C.states, C.prob s * t :=
          Finset.sum_congr rfl fun s _ => by rw [min_eq_right (h s)]
      _ = t := by rw [← Finset.sum_mul, hP, one_mul]

theorem not_superiorH_floor (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ} {t : ℝ}
    (hfl : ∀ s b, t ≤ w s b) {b0 : W.Being} (h0 : ex C w' b0 < t) : ¬ SuperiorH C cap w' w := by
  rintro ⟨hpref, -⟩
  obtain ⟨T, hT, hge⟩ := (hpref.and (eventually_ge_atTop (W.gen b0))).exists
  have h1 := hT _ (chooser_min t)
  have h2 : valueH C cap T (fun x => min x t) w' < valueH C cap T (fun x => min x t) w := by
    unfold valueH
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le)
      ⟨b0, W.mem_upto.2 hge, mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)⟩
    · rw [pos_min_eq hP (fun s => hfl s b)]; exact pos_min_le hP _ _ _
    · rw [pos_min_eq hP (fun s => hfl s b0)]; exact (pos_min_le_ex _ _ _).trans_lt h0
  linarith

theorem not_superiorH_of_le {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w' s b ≤ w s b) :
    ¬ SuperiorH C cap w' w := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := ((APBridge.prefersH_of_le (C := C) (cap := cap) h).and hlt).exists
  exact absurd (h1 φ hφ) (not_le.2 h2)

end AP

open HybridRisk in

noncomputable abbrev nL (lam : ℝ) : Contract socWorld := nrm (CL lam) mass_L_pos

theorem nL_prob (s : Fin 3) : (nL lam).prob s = 1 / 3 := by
  show (CL lam).prob s / Contract.mass (CL lam) = 1 / 3
  rw [prob_L, mass_L]

theorem envMax_one : envMax 1 = 3 := by
  show envS false 0 true (0 + 1) = 3
  simp [envS, useS]

open HybridRisk in

theorem justifiedH_star (cap : socWorld.Being → Prop) : APBridge.JustifiedH (nL lam) cap (.inl lStar) := by
  refine ⟨star_feasibleT, fun (y : LawT) hy hs => ?_⟩
  have hP := nrm_sum (C := CL lam) mass_L_pos
  have hfl : ∀ s b, (2 : ℝ) ≤ (nL lam).welfare (.inl lStar) s b := fun s b => floor_starT (lam := lam) s b
  have hy' : FeasL lam y := hy
  have hex : ∀ b0 : ℕ × Fin 3, welT y 0 (linS b0) + welT y 1 (linS b0) + welT y 2 (linS b0) < 6 →
      ex (nL lam) ((nL lam).welfare y) b0 < 2 := fun b0 h => by
    show ∑ s ∈ (univ : Finset (Fin 3)), (CL lam).prob s / Contract.mass (CL lam) * welT y s (linS b0) < 2
    rw [Fin.sum_univ_three, mass_L]
    simp only [prob_L]
    linarith
  by_cases hc : (baseT y).check = true
  · by_cases ha : (baseT y).animal = 0
    · refine not_superiorH_floor hP hfl (b0 := (0, 0)) (hex _ ?_) hs
      have hb : ∀ s, welT y s (linS (0, 0)) < 2 := fun s => by
        have e := welfare_out (lam := lam) (x := y) (b := (0, 0)) (by simp [DB]) s
        have h2 : welS (baseT y) s (linS (0, 0)) < 2 := by simpa [linS] using below_of_noProtection ha s
        exact lt_of_eq_of_lt e h2
      linarith [hb 0, hb 1, hb 2]
    · refine not_superiorH_of_le (fun s b => ?_) hs
      show (CL lam).welfare y s b ≤ (CL lam).welfare (.inl lStar) s b
      by_cases hb : DB b
      · exact le_star_D hy' s hb
      · rw [welfare_out hb]; exact le_star hc ha s (linS b)
  · refine not_superiorH_floor hP hfl (b0 := (1, 0)) (hex _ ?_) hs
    have hc' : (baseT y).check = false := Bool.eq_false_iff.2 hc
    have hw : ∀ s, welT y s (linS (1, 0)) = welS (baseT y) s (1, false) := fun s =>
      welfare_out (lam := lam) (x := y) (b := (1, 0)) (by simp [DB]) s
    have h0 : welS (baseT y) 0 (1, false) ≤ -5 := by
      have : 8 ≤ sufS (baseT y) 0 (1, false) := by
        have := restS_nonneg (baseT y) 0 (1, false)
        have hh : harmS (baseT y).check 0 (1, false) = 8 := by simp [harmS, hc']
        unfold sufS; rw [hh]; linarith
      have he := JointAllII.envS_le_envMax (baseT y).check (baseT y).animal (baseT y).sustain 1
      rw [envMax_one] at he
      unfold welS; linarith
    have h12 : ∀ s, welS (baseT y) s (1, false) ≤ 3 := fun s => by
      have := JointAllII.welS_le_envMax (baseT y) s (1, false)
      rwa [show ((1, false) : ℕ × Bool).1 = 1 from rfl, envMax_one] at this
    rw [hw, hw, hw]
    linarith [h12 1, h12 2]

theorem ap_residue (cap : socWorld.Being → Prop) :
    APBridge.SuperiorHL (nL lam) cap (bJ .tB) (bJ .tP) ∧ APBridge.SuperiorHL (nL lam) cap (bJ .ocB) (bJ .ocP) ∧
      APBridge.SuperiorHL (nL lam) cap (bJ .sR) (bJ .sI) ∧ APBridge.SuperiorHL (nL lam) cap (bJ .hN) (bJ .hE) ∧
      APBridge.SuperiorHL (nL lam) cap (bJ .gB) (bJ .gP) ∧ APBridge.SuperiorHL (nL lam) cap (bJ .pB) (bJ .pS) ∧
      APBridge.SuperiorHL (nL lam) cap (bJ .cR) (bJ .cN) ∧ APBridge.SuperiorHL (nL lam) cap (bJ .shF) (bJ .shE) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine APBridge.superiorHL_of_paretoBetter ?_
  · exact pareto_lift (lam := lam) (s0 := 0) (i0 := 0) (fun s i => by simp only [wJ]; split_ifs <;> norm_num)
      (by norm_num [wJ])
  · exact pareto_lift (lam := lam) (s0 := 2) (i0 := 0) (fun s i => by simp only [wJ]; split_ifs <;> norm_num)
      (by norm_num [wJ])
  · exact pareto_lift (lam := lam) (s0 := 0) (i0 := 1) (fun s i => by simp only [wJ]; split_ifs <;> norm_num)
      (by norm_num [wJ])
  · exact pareto_lift (lam := lam) (s0 := 0) (i0 := 0)
      (fun s i => by simp only [wJ, ResidueRules2.Models.wH]; split_ifs <;> norm_num)
      (by norm_num [wJ, ResidueRules2.Models.wH])
  · exact pareto_lift (lam := lam) (s0 := 0) (i0 := 0) (fun s i => by simp only [wJ]; split_ifs <;> norm_num)
      (by norm_num [wJ])
  · exact pareto_lift (lam := lam) (s0 := 1) (i0 := 1) (fun s i => by simp only [wJ]; split_ifs <;> norm_num)
      (by norm_num [wJ])
  · exact pareto_lift (lam := lam) (s0 := 2) (i0 := 2) (fun s i => by simp only [wJ]; split_ifs <;> norm_num)
      (by norm_num [wJ])
  · exact pareto_lift (lam := lam) (s0 := 0) (i0 := 0) (fun s i => by norm_num [wJ]) (by norm_num [wJ])

theorem numeric_premises (hlam1 : 1 ≤ lam) (hlam4 : lam ≤ 4) :
    (∃ P : LambdaDerived.Impl.Polity, P.lam = lam ∧
      ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible P o) ∧
    (∃ ρ m : ℝ, 0 ≤ ρ ∧ 0 ≤ m ∧ ρ * m < 1 - ρ ∧ CoreExtSilence.expressRate ρ m < CoreExtSilence.silenceRate ρ) ∧
    (∃ R : CompelledDonation.Regime, R.q * (R.g - (1 + R.b) * R.c) ≤ R.v * R.g + R.h + R.d + R.a) ∧
    (∃ R : FoundationsThree.Alter Unit, WelfareExclusions.AllPrefer R.s R.w WelfareExclusions.zero R.prior ∧
      WelfareExclusions.AllPrefer R.s R.w WelfareExclusions.zero R.after) ∧
    (∀ x y : ℝ, 0 ≤ y → y ≤ x → 0 < x → id x * y ≤ id y * x) ∧
    (JointWitness.slKR.S ≤ JointWitness.slKR.X ∧ 0 < JointWitness.slKR.d ∧ JointWitness.slKR.BanRegion) ∧
    (PaternalismInfo.Garbling (PaternalismInfo.idK (X := Bool)) ∧
      ∀ d : Bool → Bool, PaternalismInfo.valO JointWitness.qPI PaternalismInfo.idK JointWitness.uPI d ≤
        PaternalismInfo.val JointWitness.qPI JointWitness.uPI id) := by
  refine ⟨?_, ⟨1 / 4, 1, by norm_num, by norm_num, by norm_num, by
      rw [CoreExtSilence.express_lower_iff]; norm_num⟩, ?_, ?_, fun x y _ _ _ => by simp [mul_comm],
    JointWitness.sl_model, JointWitness.pi_model⟩
  · let P : LambdaDerived.Impl.Polity :=
      { Y := 4, base := 0, N := 1, a := 1, r := 1, q := 0, lam := lam, hN := by norm_num, ha := by norm_num,
        hr0 := by norm_num, hr1 := le_rfl, hq0 := le_rfl, hq1 := by norm_num, hlam := hlam1 }
    refine ⟨P, rfl, (LambdaDerived.Impl.exists_iff P).2 ?_⟩
    show 0 + lam * 1 * (1 * 1 * (1 + 0 + 0 ^ 2)) ≤ 4
    norm_num; exact hlam4
  · exact ⟨⟨1, 1, 1, 0, 0, 0, 1, 0⟩, by norm_num⟩
  · let R : FoundationsThree.Alter Unit :=
      { s := univ, w := fun _ => 1, hw := fun _ _ => by norm_num, g := fun _ => 1, c := fun _ => 2, h := fun _ => 0,
        a := fun _ => 0, hg := fun _ => by norm_num, hc := fun _ => by norm_num, hh := fun _ => le_rfl }
    have hW : 0 < ∑ i ∈ R.s, R.w i := by simp [R]
    refine ⟨R, (R.prior_allPrefer_iff hW).2 ?_, (R.after_allPrefer_iff hW).2 ?_⟩ <;>
      simp [R, FoundationsThree.Alter.prior, FoundationsThree.Alter.after]

theorem whole_consistent (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) :

    JointL socWorld (CL lam) lam ∧

    (PremiseUT.UT {pairL lam} ∧ (CL lam).Superior (bJ .tB) (bJ .tP)) ∧
    ((∃ s b, 0 < (officeL lam).a s b) ∧ (CL lam).Superior (bJ .ocB) (bJ .ocP)) ∧
    (Nonempty (Sanctions.ErrorSanction (ledgerL lam) (bJ .sR) (bJ .sI)) ∧ (CL lam).Superior (bJ .sR) (bJ .sI) ∧
      ¬ (CL lam).Justified (bJ .sI)) ∧
    ((∀ s b, (∑ t ∈ (CL lam).states, (CL lam).prob t * (CL lam).welfare (bJ .dE) t b) / Contract.mass (CL lam) ≤
      (CL lam).welfare (bJ .dN) s b) ∧ (CL lam).Superior (bJ .dN) (bJ .dE)) ∧
    (CL lam).Superior (bJ .hN) (bJ .hE) ∧

    (ResidueRules.AWM (CL lam) (· = bJ .awT) ∧ RankedRules.Verdict (CL lam) (bJ .awC) (bJ .awT)) ∧

    (ResidueMarkets.AddsSuffering (CL lam) (bJ .gP) (bJ .gB) GB ∧ ¬ Step1Veiled.VeiledProtects (CL lam) (bJ .gP) ∧
      ResidueMarkets.AddsSuffering (CL lam) (bJ .pS) (bJ .pB) GB ∧ ¬ Step1Veiled.VeiledProtects (CL lam) (bJ .pS) ∧
      ResidueMarkets.AddsSuffering (CL lam) (bJ .cN) (bJ .cR) GB ∧ ¬ Step1Veiled.VeiledProtects (CL lam) (bJ .cN)) ∧

    ((∀ b ∈ GB, ∀ r : Fin 3,
      ∑ s ∈ (CL lam).states.filter (fun s => JointWitness.role s (ixB b) = r), (CL lam).prob s = 1) ∧
      ∀ i, (CL lam).expect id (bJ .grN) (gb i) < (CL lam).expect id (bJ .grM) (gb i)) ∧

    (CareInsured.INClass (CL lam) {bJ .shF, bJ .shE} (GB : Set (ℕ × Fin 3)) w0 (fun _ => 1 / 2) scL ∧
      (CL lam).Superior (bJ .shF) (bJ .shE) ∧
      ¬ ∃ (base κ : ℕ × Fin 3 → ℝ) (SC : LawT → ℝ), ResidueCivil.Diversified (CL lam) base κ SC) ∧

    (PremiseFacts.LikeStart (CL lam) GB (blk vR) 3 (1 / 3) tR ∧ (CL lam).Prefers (blk vI) (blk vR)) ∧
    (CL lam).Prefers (blk vX) (blk vN) ∧
    (∀ n : ℕ, (Contract.pBad (CL lam) (n, 1) / Contract.mass (CL lam)) ^ 2 ≤
      (∑ s ∈ (CL lam).states with (CL lam).bad s (n, 1) ∧ (CL lam).bad s (n, 2), (CL lam).prob s) /
        Contract.mass (CL lam)) ∧
    (∀ ρ : ℝ, 1 ≤ ρ → PremiseFactsII.BoundedShrink (CL lam) ρ) ∧
    (¬ (instT lam).toControl.Same ((instT lam).holder 0) ((instT lam).holder 1) ∧
      (∀ o : Fin 2, Contract.pBad (CL lam) ((instT lam).holder o) / Contract.mass (CL lam) = 1 / 3)) ∧

    (∀ l : LawT, (nL lam).Justified l ↔ (CL lam).Justified l) ∧
    (∀ cap : socWorld.Being → Prop, APBridge.JustifiedH (nL lam) cap (.inl lStar) ∧
      APBridge.SuperiorHL (nL lam) cap (bJ .tB) (bJ .tP) ∧ APBridge.SuperiorHL (nL lam) cap (bJ .shF) (bJ .shE)) ∧

    (∃ P : LambdaDerived.Impl.Polity, P.lam = lam ∧
      ∃ o, LambdaDerived.Impl.Meets4 o ∧ LambdaDerived.Impl.Feasible P o) := by
  have hlam : 1 < lam := by linarith
  have h1 : 1 ≤ lam := hlam.le
  have hsI := (ResidueRules.torture_sanction_rejected (sanctionL lam) (feasJ h1 _)
    ⟨0, gb 1, ⟨rfl, rfl⟩, Or.inl ⟨by norm_num [sanctionL], by norm_num [sanctionL]⟩⟩)
  refine ⟨jointL_CL hlam, ⟨ut_L, PremiseUT.Unreliable.superior (ut_L (pairL lam) rfl)⟩,
    ⟨officeL_abused, (officeL lam).superior officeL_abused⟩, ⟨⟨sanctionL lam⟩, hsI.1, hsI.2⟩,
    ⟨db_floorL, ResidueRules.pricedDischarge_superior db_floorL db_strictL⟩, hu_superiorL,
    ⟨awm_L h1, ResidueRules.carveout_beats_total awl_L⟩,
    ⟨gt_L, ResidueMarkets.adds_not_protects gt_L (feasJ h1 _), ps_L, ResidueMarkets.adds_not_protects ps_L (feasJ h1 _),
      cr_L, ResidueMarkets.adds_not_protects cr_L (feasJ h1 _)⟩,
    ⟨gr_L, gr_biteL⟩, ⟨in_L, in_superiorL, not_IN_global_L⟩, ⟨likeStart_L, likeStart_prefersL⟩, band_L, cl_L,
    fun _ h => bounded_L h, ⟨independence_L.1, independence_L.2.2.1⟩, fun _ => justified_nrm_iff mass_L_pos,
    fun cap => ⟨justifiedH_star cap, (ap_residue cap).1, (ap_residue cap).2.2.2.2.2.2.2⟩,
    (numeric_premises h1 hlam4).1⟩

namespace Mixed

open CareErrors

variable {X : Type*}

theorem both_care_iff {εK hK kK εS hS kS πS θ : ℝ} {qK qS : X → Bool → ℝ} {xK xS : X}
    (hPK : 0 < (1 - εK) * (qK xK false * hK)) (hPS : 0 < (1 - εS) * (qS xS false * hS)) (hπ : 0 < πS) :
    (VictimOK (bd kK) (bA εK hK qK) θ xK true ∧ VictimOK (bd kS) (bA εS hS qS) (πS * (1 - θ)) xS true) ↔
      (kK / ((1 - εK) * (qK xK false * hK)) ≤ θ ∧ kS / ((1 - εS) * (qS xS false * hS)) / πS ≤ 1 - θ) := by
  rw [bin_least_share hPK, CareInsured.insured_least_share hPS hπ]

theorem care_interval_iff {a b : ℝ} : (∃ θ : ℝ, a ≤ θ ∧ b ≤ 1 - θ) ↔ a + b ≤ 1 :=
  ⟨fun ⟨θ, h1, h2⟩ => by linarith, fun h => ⟨a, le_rfl, by linarith⟩⟩

abbrev Share : Type := ↥(Set.Icc (0 : ℝ) 1)

noncomputable def wM (D cS cK : ℝ) (θ : Share) (s b : Fin 3) : ℝ :=
  if b = 0 then -cS - (1 - θ.1) * D / 3 else if b = 1 then -cK - (if s = 0 then θ.1 * D else 0) else 0

theorem wM_nonpos {D cS cK : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ cS) (hK : 0 ≤ cK) (θ : Share) (s b : Fin 3) :
    wM D cS cK θ s b ≤ 0 := by
  obtain ⟨t, ht0, ht1⟩ := θ
  unfold wM
  split_ifs
  · have : 0 ≤ (1 - t) * D := mul_nonneg (by linarith) hD
    linarith
  · have : 0 ≤ t * D := mul_nonneg ht0 hD
    linarith
  · linarith
  · exact le_rfl

noncomputable abbrev MC (D cS cK : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ cS) (hK : 0 ≤ cK) : Contract (Worlds.humans 3) :=
  Worlds.Tab3.mk3 Share (wM D cS cK) (wM_nonpos hD hS hK)

theorem value_MC {D cS cK : ℝ} {hD : 0 ≤ D} {hS : 0 ≤ cS} {hK : 0 ≤ cK} (T : ℕ) (φ : ℝ → ℝ) (θ : Share) :
    (MC D cS cK hD hS hK).value T φ θ =
      3 * φ (-cS - (1 - θ.1) * D / 3) + (φ (-cK - θ.1 * D) + 2 * φ (-cK)) + 3 * φ 0 := by
  rw [Contract.value_eq, Worlds.upto_humans]
  simp only [Contract.expect, Fin.sum_univ_three, Worlds.Tab3.chance_mk3, Worlds.Tab3.welfare_mk3,
    Worlds.Tab3.prob_mk3, one_mul, wM]
  show _ = _
  simp
  ring

theorem prefers_smaller {D cS cK : ℝ} {hD : 0 ≤ D} {hS : 0 ≤ cS} {hK : 0 ≤ cK} {θ θ' : Share}
    (hθ : θ'.1 ≤ θ.1) (hlev : -cK - θ'.1 * D ≤ -cS - (1 - θ'.1) * D / 3) :
    (MC D cS cK hD hS hK).Prefers θ' θ := by
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [value_MC, value_MC]
  rcases (mul_le_mul_of_nonneg_right hθ hD).eq_or_lt with he | hlt
  · rw [show (1 - θ.1) * D = (1 - θ'.1) * D by rw [sub_mul, sub_mul, he], he]
  · set Δ := θ.1 * D - θ'.1 * D with hΔ
    have hd : 0 < Δ := by linarith
    have key := HybridRisk.slope_compare hφ (t := -cS - (1 - θ'.1) * D / 3) (y := -cK - θ'.1 * D) hlev
      (d := Δ / 3) (g := Δ) (by linarith) hd
    have e1 : -cS - (1 - θ'.1) * D / 3 + Δ / 3 = -cS - (1 - θ.1) * D / 3 := by rw [hΔ]; ring
    have e2 : -cK - θ'.1 * D - Δ = -cK - θ.1 * D := by rw [hΔ]; ring
    rw [e1, e2] at key
    nlinarith

theorem superior_smaller {D cS cK : ℝ} {hD : 0 ≤ D} {hS : 0 ≤ cS} {hK : 0 ≤ cK} {θ θ' : Share}
    (hθ : θ'.1 < θ.1) (hDpos : 0 < D) (hlev : -cK - θ'.1 * D ≤ -cS - (1 - θ'.1) * D / 3) :
    (MC D cS cK hD hS hK).Superior θ' θ := by
  refine ⟨prefers_smaller hθ.le hlev, fun x => min x (-cS - (1 - θ'.1) * D / 3), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  rw [value_MC, value_MC]
  have hm : θ'.1 * D < θ.1 * D := mul_lt_mul_of_pos_right hθ hDpos
  have a1 : min (-cS - (1 - θ.1) * D / 3) (-cS - (1 - θ'.1) * D / 3) = -cS - (1 - θ'.1) * D / 3 :=
    min_eq_right (by nlinarith)
  have a2 : min (-cS - (1 - θ'.1) * D / 3) (-cS - (1 - θ'.1) * D / 3) = -cS - (1 - θ'.1) * D / 3 := min_self _
  have a3 : min (-cK - θ'.1 * D) (-cS - (1 - θ'.1) * D / 3) = -cK - θ'.1 * D := min_eq_left hlev
  have a4 : min (-cK - θ.1 * D) (-cS - (1 - θ'.1) * D / 3) = -cK - θ.1 * D := min_eq_left (by linarith)
  rw [a1, a2, a3, a4]
  linarith

theorem share_rule {εK hK kK εS hS kS πS D cS cK : ℝ} {qK qS : X → Bool → ℝ} {xK xS : X}
    (hPK : 0 < (1 - εK) * (qK xK false * hK)) (hPS : 0 < (1 - εS) * (qS xS false * hS)) (hπ : 0 < πS)
    {hD : 0 ≤ D} {hSc : 0 ≤ cS} {hKc : 0 ≤ cK} (θK : Share)
    (hθK : θK.1 = kK / ((1 - εK) * (qK xK false * hK)))
    (hfit : kK / ((1 - εK) * (qK xK false * hK)) + kS / ((1 - εS) * (qS xS false * hS)) / πS ≤ 1)
    (hlev : -cK - θK.1 * D ≤ -cS - (1 - θK.1) * D / 3) :
    (VictimOK (bd kK) (bA εK hK qK) θK.1 xK true ∧ VictimOK (bd kS) (bA εS hS qS) (πS * (1 - θK.1)) xS true) ∧
    ∀ θ : Share, (VictimOK (bd kK) (bA εK hK qK) θ.1 xK true ∧
        VictimOK (bd kS) (bA εS hS qS) (πS * (1 - θ.1)) xS true) →
      (MC D cS cK hD hSc hKc).Prefers θK θ ∧ (θK.1 < θ.1 → 0 < D → (MC D cS cK hD hSc hKc).Superior θK θ) := by
  refine ⟨(both_care_iff hPK hPS hπ).2 ⟨hθK.ge, by linarith⟩, fun θ hθ => ?_⟩
  have hle : θK.1 ≤ θ.1 := hθK ▸ ((both_care_iff hPK hPS hπ).1 hθ).1
  exact ⟨prefers_smaller hle hlev, fun hlt hDp => superior_smaller hlt hDp hlev⟩

theorem instance_fits :
    (1 : ℝ) / ((1 - 0) * ((fun (_ : Unit) (r : Bool) => if r then (0 : ℝ) else 1) () false * 4)) +
      1 / ((1 - 0) * ((fun (_ : Unit) (r : Bool) => if r then (0 : ℝ) else 1) () false * 4)) / (1 / 2) ≤ 1 ∧
    -(1 : ℝ) - 1 / 4 * 4 ≤ -1 - (1 - 1 / 4) * 4 / 3 := by
  norm_num

end Mixed

end Lex.JointWitnessIII
