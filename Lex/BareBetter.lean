import Lex.BareTwoLaws
import Lex.BareAnyTwo
import Lex.PaternalismInfo
import Lex.CorporationsII
import Lex.Treaties
import Lex.Obligations
import Lex.International
import Lex.PublicDebt
import Lex.Administration
import Lex.ContractsII
import Lex.Succession
import Lex.TradeII
import Lex.CriminalGaps
import Lex.Remedies
import Lex.TaxAdmin
import Lex.TortsII
import Lex.Freedom
import Lex.DueProcess
import Lex.IPII
import Lex.Cyberspace

namespace Lex.BareBetter

open Finset Filter Contract

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem informed_iff {lL lC : C.Law} : Administration.Informed C lL lC ↔ C.ParetoBetter lC lL :=
  ⟨fun h => ⟨h.no_worse, h.some_gain⟩, fun h => ⟨h.1, h.2⟩⟩

theorem burdens_iff : Remedies.Burdens C l l' ↔ C.ParetoBetter l l' :=
  ⟨fun h => ⟨h.no_better, h.some_worse⟩, fun h => ⟨h.1, h.2⟩⟩

theorem onlyInsures_iff {lD lS : C.Law} : TortsII.OnlyInsures C lD lS ↔ C.ParetoBetter lD lS :=
  ⟨fun h => ⟨h.no_better, h.loading⟩, fun h => ⟨h.1, h.2⟩⟩

theorem capRations_iff {b : W.Being} {lC lF : C.Law} : ContractsII.CapRations C b lC lF ↔
    (∀ s c, C.welfare lC s c ≤ C.welfare lF s c) ∧ ∃ s, C.welfare lC s b < C.welfare lF s b :=
  ⟨fun h => ⟨h.le, h.gain⟩, fun h => ⟨h.1, h.2⟩⟩

theorem war_iff {lW lP : C.Law} : (∃ d, International.War C lW lP d) ↔ C.ParetoBetter lP lW := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨s, b, hd⟩ := h.somewhere
    exact ⟨fun s b => by rw [h.destroys]; linarith [h.nonneg s b], s, b, by rw [h.destroys]; linarith⟩
  · rintro ⟨h1, s, b, h2⟩
    exact ⟨fun s b => C.welfare lP s b - C.welfare lW s b, fun s b => by ring, fun s b => sub_nonneg.2 (h1 s b),
      s, b, sub_pos.2 h2⟩

theorem rewardedRescue_iff {r v : W.Being} {lN lR : C.Law} : Obligations.RewardedRescue C r v lN lR ↔
    (∀ s b, C.welfare lN s b ≤ C.welfare lR s b) ∧ ∃ s, C.welfare lN s v < C.welfare lR s v := by
  classical
  constructor
  · intro h
    refine ⟨fun s b => ?_, h.saves⟩
    by_cases h1 : b = r
    · rw [h1]; exact h.rescuer s
    · by_cases h2 : b = v
      · rw [h2]; exact h.victim s
      · exact h.rest s b h1 h2
  · rintro ⟨h1, h2⟩
    exact ⟨fun s => h1 s r, fun s => h1 s v, fun s b _ _ => h1 s b, h2⟩

theorem saving_iff {d : W.Being} : (∃ κ, Saving C l l' d κ) ↔
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s d < C.welfare l' s d := by
  classical
  constructor
  · rintro ⟨κ, h⟩
    obtain ⟨s, hs⟩ := h.pos
    refine ⟨fun s b => ?_, s, by linarith [h.gain s]⟩
    by_cases hb : b = d
    · rw [hb]; linarith [h.gain s, h.nonneg s]
    · exact h.others s b hb
  · rintro ⟨h1, s, h2⟩
    exact ⟨fun s => C.welfare l' s d - C.welfare l s d, fun s => by linarith, fun s b _ => h1 s b,
      fun s => sub_nonneg.2 (h1 s d), s, sub_pos.2 h2⟩

theorem harmless_iff {D : Disapproval C} {P : Finset W.Being} : Harmless C D P l l' ↔
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s b, b ∈ P ∧ C.welfare l s b < C.welfare l' s b := by
  constructor
  · intro h; exact ⟨h.le, h.gain⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s b _ => h1 s b, h2, fun s c _ => ?_⟩
    have := h1 s c
    rw [D.welfare_eq, D.welfare_eq] at this
    linarith

theorem harmInBadHands_better {k t : W.Being} (h : HarmInBadHands C l l' k t) : C.ParetoBetter l' l := by
  classical
  obtain ⟨s, hs⟩ := (C.bad_possible k h.actor).1
  refine ⟨fun s b => ?_, s, t, h.victim_lt s hs⟩
  by_cases hb : b = t
  · rw [hb]; exact h.victim_le s
  · exact h.others_le s b hb

theorem shieldHarm_better {k t : W.Being} {lS lV : C.Law} (hk : W.actor k) (h : Succession.ShieldHarm C k t lS lV) :
    C.ParetoBetter lV lS := by
  classical
  obtain ⟨s, hs⟩ := (C.bad_possible k hk).1
  refine ⟨fun s b => ?_, s, t, h.victim_lt s hs⟩
  by_cases hb : b = t
  · rw [hb]; exact h.victim_le s
  · exact h.others s b hb

theorem abuse_better {x y : W.Being} {cx cy : ℝ} {lN lP : C.Law} (hx : W.actor x) (h : Abuse C x y cx cy lN lP)
    (h1 : 0 ≤ cx) (h2 : 0 ≤ cy) (h3 : 0 < cx + cy) : C.ParetoBetter lP lN := by
  classical
  obtain ⟨s, hs⟩ := (C.bad_possible x hx).1
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hs : C.bad s x
    · by_cases hb : b = x
      · rw [hb, h.abuser s hs]; linarith
      · by_cases hb' : b = y
        · rw [hb', h.victim s hs]; linarith
        · exact h.others s b hs hb hb'
    · exact h.good s b hs
  · rcases h1.eq_or_lt with h0 | h0
    · exact ⟨s, y, by rw [h.victim s hs]; linarith⟩
    · exact ⟨s, x, by rw [h.abuser s hs]; linarith⟩

theorem wrongedOnly_better {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err]
    (h : WrongedOnly C y L err l l') (hL : 0 < L) (he : ∃ s, err s) : C.ParetoBetter l' l := by
  classical
  obtain ⟨s, hs⟩ := he
  refine ⟨fun s b => ?_, s, y, by rw [h.wronged s, ite_eq_left hs]; linarith⟩
  by_cases hb : b = y
  · rw [hb, h.wronged s]; split_ifs <;> linarith
  · exact h.rest s b hb

theorem breach_better {P : Finset W.Being} {lS lB : C.Law} {c v : C.State → ℝ} (h : Treaties.Breach C P lS lB c v)
    (hP : P.Nonempty) (hs : ∃ s, v s < c s) : C.ParetoBetter lB lS := by
  classical
  obtain ⟨b₀, hb₀⟩ := hP
  obtain ⟨s, hs⟩ := hs
  refine ⟨fun s b => ?_, s, b₀, ?_⟩
  · by_cases hb : b ∈ P
    · rw [h.polity s b hb]; linarith [le_max_right (c s - v s) 0]
    · exact h.others s b hb
  · rw [h.polity s b₀ hb₀, max_eq_left (by linarith)]; linarith

theorem exitCap_better {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ}
    (h : ExitCap C lN lE R e base loss) (hs : ∃ s, ∃ r ∈ R, e < loss s r) : C.ParetoBetter lE lN := by
  classical
  obtain ⟨s, r, hr, hlt⟩ := hs
  refine ⟨fun s b => ?_, s, r, by rw [h.stay s r hr, h.leave s r hr, min_eq_right hlt.le]; linarith⟩
  by_cases hb : b ∈ R
  · rw [h.stay s b hb, h.leave s b hb]; linarith [min_le_left (loss s b) e]
  · rw [h.out s b hb]

theorem invest_better [Nonempty C.State] {F : Finset W.Being} {l0 lI : C.Law} {ρ c : ℝ}
    (h : PublicDebt.Invest C F l0 lI ρ c) (hF : F.Nonempty) (hρ : c < ρ) : C.ParetoBetter lI l0 := by
  classical
  obtain ⟨b₀, hb₀⟩ := hF
  refine ⟨fun s b => ?_, Classical.arbitrary _, b₀, by rw [h.later _ b₀ hb₀]; linarith⟩
  by_cases hb : b ∈ F
  · rw [h.later s b hb]; linarith
  · rw [h.rest s b hb]

theorem escape_better {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ} (h : Treaties.Escape C lR lE high n)
    (hs : ∃ s b, high s ∧ n b < C.welfare lE s b) : C.ParetoBetter lE lR := by
  obtain ⟨s, b, h1, h2⟩ := hs
  refine ⟨fun s b => ?_, s, b, by rw [h.collapse s h1 b]; exact h2⟩
  by_cases hs : high s
  · rw [h.collapse s hs b]; exact h.survives s hs b
  · exact h.normal s hs b

theorem doubleCompliance_better [Nonempty C.State] {lX lR : C.Law} {use : W.Being → ℝ} {c₂ : ℝ}
    (h : TradeII.DoubleCompliance C lX lR use c₂) (hc : 0 < c₂) (hu : ∃ b, 0 < use b) : C.ParetoBetter lR lX := by
  obtain ⟨b₀, hb₀⟩ := hu
  exact ⟨fun s b => by rw [h.double]; linarith [mul_nonneg (h.use_nonneg b) hc.le],
    Classical.arbitrary _, b₀, by rw [h.double]; linarith [mul_pos hb₀ hc]⟩

theorem yieldCase_better (Y : CriminalGaps.YieldCase C) (hy : Y.y1 < Y.y2) : C.ParetoBetter Y.l2 Y.l1 := by
  classical
  obtain ⟨s, hs⟩ := Y.some_active
  refine ⟨fun s b => ?_, s, Y.recipient, by rw [Y.wel1, Y.wel2, ite_eq_left hs, ite_eq_left hs]; linarith⟩
  by_cases hb : b = Y.recipient
  · rw [hb, Y.wel1, Y.wel2]; split_ifs <;> linarith
  · exact (Y.others s b hb).le

theorem menu_better {lA lB lM : C.Law} (h : CorporationsII.Menu C lA lB lM)
    (hs : ∃ s b, C.welfare lA s b < C.welfare lM s b) : C.ParetoBetter lM lA := ⟨h.geA, hs⟩

theorem tenancy_iff {lA lN : C.Law} {host b : W.Being} : Tenancy C lA lN host b ↔ host ≠ b ∧
    (∀ s c, C.welfare lA s c ≤ C.welfare lN s c) ∧ ∃ s, C.welfare lA s b < C.welfare lN s b := by
  constructor
  · intro h
    exact ⟨h.ne, h.paretoBetter.1, h.hosted_lt⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun s => h1 s b, h2, fun s => h1 s host, fun s c _ _ => h1 s c⟩

theorem unharmed_iff {b : W.Being} : (Unharmed C l l' b ∧ (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧
    ∃ s, C.welfare l s b < C.welfare l' s b) ↔
      (∀ s c, C.welfare l s c ≤ C.welfare l' s c) ∧ ∃ s, C.welfare l s b < C.welfare l' s b := by
  classical
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s c => ?_, h3⟩
    by_cases hc : c = b
    · rw [hc]; exact h2 s
    · exact h1 s c hc
  · rintro ⟨h1, h2⟩
    exact ⟨fun s c _ => h1 s c, fun s => h1 s b, h2⟩

theorem stacking_better [Nonempty C.State] {lS lP : C.Law} {n : ℝ} {base : C.State → W.Being → ℝ}
    {hold use : W.Being → ℝ} (H : IPII.Stacking C lS lP n base hold use) (hn : 2 ≤ n) (hu : ∃ b, 0 < use b) :
    C.ParetoBetter lP lS := by
  obtain ⟨b₀, hb₀⟩ := hu
  have hh := (IPII.pool_holder_gain (n := n) (by linarith)).1
  have hU := IPII.pool_user_gain (n := n) (by linarith)
  refine ⟨fun s b => ?_, Classical.arbitrary _, b₀, ?_⟩
  · rw [H.stack, H.pool]
    have := mul_le_mul_of_nonneg_left hh (H.hold_nonneg b)
    have := mul_le_mul_of_nonneg_left hU.1 (H.use_nonneg b)
    linarith
  · rw [H.stack, H.pool]
    have := mul_le_mul_of_nonneg_left hh (H.hold_nonneg b₀)
    have := mul_lt_mul_of_pos_left (hU.2 (by linarith)) hb₀
    linarith

theorem disclosure_better [Nonempty C.State] {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Cyberspace.Disclosure C law U u H ρ a P) (hH : 0 < H) (hρ : 0 < ρ) (hρa : ρ < a) (hU : U.Nonempty) {d : ℕ}
    (hd : d ≠ P) : C.ParetoBetter (law P) (law d) := by
  obtain ⟨b, hb⟩ := hU
  refine ⟨h.le hH.le hρ.le hρa.le d, Classical.arbitrary _, b, ?_⟩
  rw [h.user d _ b hb, h.user P _ b hb]
  have := mul_lt_mul_of_pos_left
    (Cyberspace.cvd_strict (P := (P : ℝ)) (d := (d : ℝ)) hρ hρa (by exact_mod_cast hd)) hH
  linarith

theorem localization_better [Nonempty C.State] {lL lA : C.Law} {S F : Finset W.Being} {vS vF kL hL kA hA : ℝ}
    (h : Cyberspace.Localization C lL lA S F vS vF kL hL kA hA) (hh : hA ≤ hL) (hk : kA < kL) (hF : F.Nonempty) :
    C.ParetoBetter lA lL := by
  classical
  obtain ⟨b₀, hb₀⟩ := hF
  refine ⟨fun s b => ?_, Classical.arbitrary _, b₀, by rw [h.firm_home _ b₀ hb₀, h.firm_abroad _ b₀ hb₀]; linarith⟩
  by_cases hbF : b ∈ F
  · rw [h.firm_home s b hbF, h.firm_abroad s b hbF]; linarith
  · by_cases hS : b ∈ S
    · rw [h.subj_home s b hS, h.subj_abroad s b hS]; linarith
    · rw [h.out s b hS hbF]

theorem beyond_announced_better {Sa : DueProcess.Sanctions C} (hA : DueProcess.Announced Sa) (hC : DueProcess.CostOnly Sa)
    (h : Sa.Retroactive l) : C.ParetoBetter (Sa.prosp l) l := by
  obtain ⟨out, ho⟩ := hC.outcome
  have hact : ∀ s, C.act (Sa.prosp l) s = C.act l s := fun s => congrFun (hA.conduct _ _ (Sa.ann_prosp l)) s
  obtain ⟨s, b, hb⟩ := h
  refine ⟨fun s b => ?_, s, b, ?_⟩
  · rw [ho, ho, hact, Sa.sanction_prosp]
    linarith [min_le_left (Sa.sanction l s b) (Sa.prescribed l s b)]
  · rw [ho, ho, hact, Sa.sanction_prosp, min_eq_right hb.le]
    linarith

theorem discretion_not_justified {lD lR : C.Law} {k t : W.Being} (h : TaxAdmin.Discretion C lD lR k t)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lD := by
  classical
  obtain ⟨s, hs⟩ := (C.bad_possible k h.auditor_actor).1
  obtain ⟨h1, h2⟩ := BareTwoLaws.gains_of_better h.target_never_worse ⟨s, h.bad_auditor_harms s hs⟩
  refine BareTwoLaws.not_justified_of_gains hf (fun b => ?_) ⟨t, h1⟩
  by_cases hb : b = t
  · rw [hb]; exact h2
  · exact BareTwoLaws.not_gains.2 fun φ hφ => h.others φ hφ b hb

theorem choice_not_beaten {lC lL : C.Law} {b : W.Being} (hb : C.expWelfare lC b < C.expWelfare lL b)
    (hrest : ∀ c, c ≠ b → C.expWelfare lC c ≤ C.expWelfare lL c) : ¬ C.Superior lC lL := by
  classical
  refine fun h => not_superior_of_lt chooser_id ?_ h
  filter_upwards [eventually_ge_atTop (W.gen b)] with T hT
  rw [Contract.value_eq, Contract.value_eq]
  have e : ∀ (m : C.Law) c, C.expect id m c = C.expWelfare m c := fun _ _ => rfl
  simp only [e]
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos c).le)
    ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (C.chance_pos b)⟩
  by_cases hc : c = b
  · rw [hc]; exact hb.le
  · exact hrest c hc

theorem delegation_not_beaten {lC lL : C.Law} {b : W.Being} (D : PaternalismInfo.Delegation C lC lL b)
    (hs : Contract.expect C id lC b < Contract.expect C id lL b) : ¬ C.Superior lC lL :=
  choice_not_beaten hs fun c hc => le_of_eq (Finset.sum_congr rfl fun s _ => by rw [D.others s c hc])

theorem curtailment_not_justified {lC lL : C.Law} {b : W.Being} (hf : lL ∈ C.feasible)
    (hb : ¬ BareTwoLaws.Gains C lL lC b) (hs : C.expWelfare lC b < C.expWelfare lL b)
    (hrest : ∀ c, c ≠ b → ¬ BareTwoLaws.Gains C lL lC c) : ¬ C.Justified lC := by
  classical
  refine BareTwoLaws.not_justified_of_gains hf (fun c => ?_) ⟨b, id, chooser_id, hs⟩
  by_cases hc : c = b
  · rw [hc]; exact hb
  · exact hrest c hc

theorem not_gains_of_delegation {lC lL : C.Law} {b : W.Being} (D : PaternalismInfo.Delegation C lC lL b)
    (hg : D.Garbled) (hall : ∀ φ, Chooser φ → D.OwnOptimal φ) : ¬ BareTwoLaws.Gains C lL lC b :=
  BareTwoLaws.not_gains.2 fun φ hφ => D.expect_le hg (hall φ hφ)

namespace Models

open Freedom.Small

noncomputable def loseW : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then -1 else if b = 1 then 15 else 0
  | false, _, b => if b = 1 then 5 else 0

theorem nobody_needed : ¬ (mk Bool Set.univ loseW (freeR 0)).Superior true false ∧
    ¬ (mk Bool Set.univ loseW (freeR 0)).Superior false true := by
  constructor
  · refine not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩
    unfold V3
    simp only [loseW]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine not_superior_mk ⟨id, chooser_id, ?_⟩
    unfold V3
    simp only [loseW, id]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

noncomputable def examW : Bool → S4 → B3 → ℝ
  | true, s, b => if b = 0 then (if s.2 = 0 then 10 else -4) else 0
  | false, s, b => if b = 0 then (if s.2 = 0 then 2 else -8) else 0

theorem knows_more_not_beaten : ¬ (mk Bool Set.univ examW (freeR 0)).Superior false true := by
  refine choice_not_beaten (b := (0 : Fin 3)) ?_ fun c hc => ?_
  · rw [expWelfare_mk, expWelfare_mk]
    simp only [examW]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
  · rw [expWelfare_mk, expWelfare_mk]
    refine Finset.sum_le_sum fun s _ => ?_
    have h : ∀ m, examW m s c = 0 := fun m => by cases m <;> exact ite_eq_right hc
    rw [h, h]

example : ¬ (mk Bool Set.univ examW (freeR 0)).Justified false := by
  refine curtailment_not_justified (b := (0 : Fin 3)) (Set.mem_univ true) ?_ ?_ fun c hc => ?_
  · refine (BareTwoLaws.gains_of_better (fun s => ?_) ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩).2
    · show examW false s 0 ≤ examW true s 0
      simp only [examW, ite_true]
      split_ifs <;> norm_num
    · show examW false (0, 0) 0 < examW true (0, 0) 0
      norm_num [examW]
  · rw [expWelfare_mk, expWelfare_mk]
    simp only [examW]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
  · refine BareTwoLaws.not_gains.2 fun φ _ => Finset.sum_le_sum fun s _ => le_of_eq ?_
    show (1 : ℝ) * φ (examW false s c) = 1 * φ (examW true s c)
    have h : ∀ m, examW m s c = 0 := fun m => by cases m <;> exact ite_eq_right hc
    rw [h, h]

end Models

end Lex.BareBetter
