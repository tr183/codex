/-
Lex.MarketGaps: open items of the chapter on market failures, closed or corrected. Imports only verified modules.

Every chooser means every increasing concave `φ` (`Chooser`); a result for fewer says so.

**1. The freedom step where the curtailed being is also protected (Articles M3(3), M24(2)).** Under the regulation
premise (`Contract.Regulation`), let the regulation curtail a liberty of a being `b` that is itself among the beings
it protects, let lifting the curtailment give the market law's welfare, and let `b` be able to judge its own good. With
`D` the regulation's expected gain per protected being and `L` the expected excess of the market over the regulation
where the market does better (the most the freedom can be worth to `b`), the regulation passes the cascade's strict
freedom step (`Contract.WeighedFreedomStrict`) **if and only if** `b`'s chance times `L + D` is below `D` times the
chance of all the protected beings (`Regulation.weighedFreedomStrict_iff_protected`). In particular it fails where
`b` is the only protected being (`Regulation.fails_weighing_of_sole`). The condition is the one `Lex.CoreInstances`
proves sufficient; here it is shown necessary as well.

**2. One model meets every premise of the freedom step together, earlier steps of the cascade included.** In a
three-person model with three equally likely states, one bad actor in each (G3), a market law (`0` for everyone) and a
regulation (`2` for the two protected persons where the regulated party is good, `-1` where it is bad and captures the
regulation): both laws are justified, both protect ex ante (so both survive step 1 of the cascade, `cascadeSuffering`),
and the freedom step keeps both, whether the curtailed being is the regulated party (`Models.regulation_freedom_step`,
for `RegulationMenu.Regulation.weighedFreedomStrict`) or a protected bank under supervision
(`Models.supervision_freedom_step`, premise SV, for `CoreInstances.Supervision.weighedFreedomStrict`).

**3. Where the lift gives the holder at least as much, the freedom step is the utilitarian's comparison of the law
with its lift** (`judged_eq_of_holder_gains`, `weighedFreedomStrict_iff_of_holder_gains`), and the author's rule
against hard paternalism holds wherever the utilitarian strictly prefers the law to its lift
(`exAnteFreedomStrict_of_utilitarian`). Applications:
- **Home instruction (Article M117(3)).** A ban on home instruction passes the freedom step if and only if the
  utilitarian strictly prefers the ban to examined home instruction: the children's expected protection strictly
  exceeds the families' loss (`ban_weighing_iff`). In the school model where the examination misses some neglect
  (Lex.Education's model S2), the veil admits both, both survive step 1, and the freedom step keeps examined
  instruction and drops the ban (`Models.home_instruction_kept`).
- **A minimum wage in the monopsony band (Article M65).** Where lifting the floor for an employer restores the
  monopsony and the employer gains from it, the floor meets the author's rule against hard paternalism whenever it
  raises the market's total surplus, as a floor strictly inside the band does (`minimumWage_meets_rule`).
- **Mergers without transfers (Article M8(6)).** Blocking a merger curtails the owners' liberty to merge. Where the
  owners gain from merging and nobody outside the market is affected, blocking passes the freedom step if and only if
  the merger lowers the market's total surplus (`block_weighing_iff_surplus`): the total-surplus standard, a tie going
  to the merger. The cap remains the backstop (`Antitrust.cap_backstop`).
-/
import Lex.RegulationMenu
import Lex.CoreInstances
import Lex.Education
import Lex.Employment

open Finset Filter

namespace Lex.MarketGaps

open Contract

variable {W : World} {C : Contract W}

/-! ## 1. The freedom step where the curtailed being is also protected -/

section Protected

open Classical

variable {G : Finset W.Being} {lf lr l' : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

/-- The regulation's expected gain per protected being: `Σ prob · y - P m`. -/
noncomputable def gainD (C : Contract W) (m : ℝ) (y : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * y s - (∑ s ∈ C.states, C.prob s) * m

/-- The most the freedom can be worth to a protected holder: the expected excess of the market over the regulation,
counted where the market does better, `Σ prob · max (m - y) 0`. -/
noncomputable def lossL (C : Contract W) (m : ℝ) (y : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * max (m - y s) 0

/-- **The weighing, computed.** Under the regulation premise, if the curtailed being `b` is protected (`b ∈ G`) and
can judge its own good in every state, and the lift gives the market law's welfare, then over every long enough
horizon what the lift, as judged, gains over the regulation for the utilitarian is exactly
`chance b · (L + D) - D · (chance of G)`. -/
theorem Regulation.weighing_eq (hR : C.Regulation G lf lr base m y) {b : W.Being} (hb : b ∈ G)
    (hcompt : ∀ s, compt s b) (hl : ∀ s c, C.welfare l' s c = C.welfare lf s c) :
    ∀ᶠ T in atTop, C.valueP T id (C.judged compt lr l' b) - C.value T id lr =
      C.chance b * (lossL C m y + gainD C m y) - gainD C m y * ∑ c ∈ G, C.chance c := by
  filter_upwards [(Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hTG
  rw [CoreInstances.judged_diff]
  set δ : W.Being → ℝ := fun c =>
    ∑ s ∈ C.states, C.prob s * (C.judged compt lr l' b s c - C.welfare lr s c) with hδ
  have hδb : δ b = lossL C m y := by
    simp only [hδ, lossL]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold Contract.judged
    rw [ite_eq_left ⟨rfl, hcompt s⟩, hl, hR.market s b hb, hR.regulated s b hb, ← max_sub_sub_right, sub_self]
    congr 2
    ring
  have hδG : ∀ c ∈ G, c ≠ b → δ c = -gainD C m y := by
    intro c hc hcb
    have e1 : δ c = ∑ s ∈ C.states, C.prob s * (m - y s) := by
      simp only [hδ, CoreInstances.judged_ne hcb, hl]
      exact Finset.sum_congr rfl fun s _ => by rw [hR.market s c hc, hR.regulated s c hc]; ring
    have e2 : ∑ s ∈ C.states, C.prob s * (m - y s) =
        (∑ s ∈ C.states, C.prob s) * m - ∑ s ∈ C.states, C.prob s * y s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1, e2, gainD]
    ring
  have hδout : ∀ c, c ∉ G → δ c = 0 := by
    intro c hc
    have hcb : c ≠ b := fun e => hc (e ▸ hb)
    simp only [hδ, CoreInstances.judged_ne hcb, hl]
    exact Finset.sum_eq_zero fun s _ => by rw [hR.outside s c hc]; ring
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hTG c hc)
  have h1 : ∑ c ∈ W.upto T, C.chance c * δ c = ∑ c ∈ G, C.chance c * δ c :=
    (Finset.sum_subset hsub fun c _ hc => by rw [hδout c hc, mul_zero]).symm
  have h2 : ∑ c ∈ G, C.chance c * δ c = C.chance b * δ b + ∑ c ∈ G.erase b, C.chance c * δ c :=
    (Finset.add_sum_erase _ _ hb).symm
  have h3 : ∑ c ∈ G.erase b, C.chance c * δ c = ∑ c ∈ G.erase b, C.chance c * (-gainD C m y) :=
    Finset.sum_congr rfl fun c hc => by
      rw [hδG c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)]
  have h4 : ∑ c ∈ G, C.chance c = C.chance b + ∑ c ∈ G.erase b, C.chance c :=
    (Finset.add_sum_erase _ _ hb).symm
  show ∑ c ∈ W.upto T, C.chance c * δ c = _
  rw [h1, h2, h3, hδb, h4, ← Finset.sum_mul]
  ring

/-- **M3(3), M24(2): the freedom step where the curtailed being is protected, exactly (every contract).** Under the
regulation premise, suppose that lifting any curtailment the regulation makes (where the lift is feasible) gives the
market law's welfare, and that each being whose liberty it curtails is one it protects and can judge its own good.
Then the regulation passes the strict ex ante weighing if and only if, for each such curtailment, the holder's chance
times `L + D` is below `D` times the chance of all the protected beings (`D = gainD`, `L = lossL`). No assumption on
the sign of `D` is needed: where `D ≤ 0` both sides fail. -/
theorem Regulation.weighedFreedomStrict_iff_protected (hR : C.Regulation G lf lr base m y)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    (hin : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible → b ∈ G ∧ ∀ s, compt s b) :
    WeighedFreedomStrict C compt lift lr ↔ ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      C.chance b * (lossL C m y + gainD C m y) < gainD C m y * ∑ c ∈ G, C.chance c := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hf => ?_
  obtain ⟨hb, hc⟩ := hin b x hx hf
  have he := Regulation.weighing_eq (compt := compt) hR hb hc (hlift b x hx hf)
  constructor
  · intro h
    obtain ⟨T, hT, hE⟩ := (h.and he).exists
    linarith
  · intro h
    filter_upwards [he] with T hT
    linarith

/-- **A regulation that protects only the being it curtails fails the freedom step.** Under the hypotheses of
`Regulation.weighedFreedomStrict_iff_protected`, with the curtailed being `b` the only protected being, the
regulation does not pass the strict weighing, whatever its expected gain: the freedom's worth to `b` is never below
its own protection. -/
theorem Regulation.fails_weighing_of_sole {b : W.Being} {x : W.Liberty}
    (hR : C.Regulation {b} lf lr base m y)
    (hlift : ∀ b x, ¬ C.free lr b x → lift lr b x ∈ C.feasible →
      ∀ s c, C.welfare (lift lr b x) s c = C.welfare lf s c)
    (hcompt : ∀ s, compt s b) (hx : ¬ C.free lr b x) (hf : lift lr b x ∈ C.feasible) :
    ¬ WeighedFreedomStrict C compt lift lr := by
  intro h
  have he := Regulation.weighing_eq (compt := compt) hR (Finset.mem_singleton_self b) hcompt (hlift b x hx hf)
  obtain ⟨T, hT, hE⟩ := ((h b x hx hf).and he).exists
  have hL : 0 ≤ lossL C m y :=
    Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (le_max_right _ _)
  rw [Finset.sum_singleton] at hE
  have : 0 ≤ C.chance b * lossL C m y := mul_nonneg (C.chance_pos b).le hL
  nlinarith

end Protected

/-! ## 2. One model meeting every premise of the freedom step, earlier steps of the cascade included -/

namespace Models

open Classical Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- What the regulation gives a protected person: `-1` in the states where person `0` (the regulated party, or the
supervisor) is bad and captures it, `2` elsewhere. -/
noncomputable def yB (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then -1 else 2

/-- Welfare in the band models: the market law (`true`) gives everyone `0`; the regulation (`false`) gives each
protected person (in `P`) the outcome `yB`, everyone else `0`. -/
noncomputable def wB (P : Finset (Fin 3)) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then 0 else if b ∈ P then yB s else 0

/-- Liberties in the band models: the market law curtails nothing; the regulation curtails the liberty of person
`k`. -/
def frB (k : Fin 3) (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ k

/-- **The band models**: three persons of any kinds, three equally likely states, person `j` bad in state `j` (G3),
the market law and a regulation protecting the persons in `P` and curtailing person `k`. -/
noncomputable abbrev cB (P : Finset (Fin 3)) (k : Fin 3) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit (wB P) (fun _ _ _ => ()) (frB k)

/-- The institutions of the band models: lifting any curtailment gives the market law; every person can judge its
own good. -/
noncomputable abbrev instB (P : Finset (Fin 3)) (k : Fin 3) : Institutions (cB (kd := kd) (hna := hna) P k) :=
  mk3Inst (mk3LibT (fr := frB k) (fun _ => Or.inl rfl) (fun _ _ => True))

theorem sum_yB : ∑ s : Fin 3 × Unit, yB s = 3 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, yB]
  norm_num

/-- The regulation premise holds in every band model. -/
theorem regB (P : Finset (Fin 3)) (k : Fin 3) :
    Contract.Regulation (cB (kd := kd) (hna := hna) P k) P true false (fun _ => 0) 0 yB where
  market s b _ := by
    show wB P true s b = 0 + 0
    simp [wB]
  regulated s b hb := by
    show wB P false s b = 0 + yB s
    simp [wB, hb]
  outside s b hb := by
    show wB P false s b = wB P true s b
    simp [wB, hb]

/-- The regulation wins in expectation (`3 > 0`). -/
theorem gtB (P : Finset (Fin 3)) (k : Fin 3) :
    (∑ s ∈ (cB (kd := kd) (hna := hna) P k).states, (cB (kd := kd) (hna := hna) P k).prob s) * 0 <
      ∑ s ∈ (cB (kd := kd) (hna := hna) P k).states, (cB (kd := kd) (hna := hna) P k).prob s * yB s := by
  show (∑ s : Fin 3 × Unit, (1 : ℝ)) * 0 < ∑ s : Fin 3 × Unit, 1 * yB s
  simp only [one_mul, mul_zero, sum_yB]
  norm_num

/-- In every band model with someone protected, both laws are justified. -/
theorem justifiedB {P : Finset (Fin 3)} (hP : P.Nonempty) (k : Fin 3) :
    (cB (kd := kd) (hna := hna) P k).Justified true ∧ (cB (kd := kd) (hna := hna) P k).Justified false :=
  RegulationMenu.Regulation.both_justified_of_pair (regB P k) hP (gtB P k) (s1 := ((0 : Fin 3), ()))
    (by norm_num [yB]) (by ext l; cases l <;> simp)

/-- In every band model both laws protect ex ante (step 1 of the cascade): the market law causes no suffering, and
against the regulation the market law leaves every being's expected welfare no higher. -/
theorem protectsB (P : Finset (Fin 3)) (k : Fin 3) :
    ProtectsExAnte (cB (kd := kd) (hna := hna) P k) true ∧ ProtectsExAnte (cB (kd := kd) (hna := hna) P k) false := by
  constructor
  · intro s b l' _ hlt
    exfalso
    have h0 : (cB (kd := kd) (hna := hna) P k).suffering true s b = 0 := by
      show max (-(wB P true s b)) 0 = 0
      simp [wB]
    have := (cB (kd := kd) (hna := hna) P k).suffering_nonneg l' s b
    linarith
  · intro s b l' _ hlt
    cases l'
    · exact absurd hlt (lt_irrefl _)
    · right; left
      show ∑ s : Fin 3 × Unit, 1 * wB P true s b ≤ ∑ s : Fin 3 × Unit, 1 * wB P false s b
      by_cases hb : b ∈ P
      · simp only [wB, hb, ite_true, Bool.false_eq_true, ite_false, one_mul, sum_yB]
        norm_num
      · simp [wB, hb]

/-- In every band model with someone protected, both laws survive step 1 of the cascade. -/
theorem cascadeSufferingB {P : Finset (Fin 3)} (hP : P.Nonempty) (k : Fin 3) :
    true ∈ cascadeSuffering (cB (kd := kd) (hna := hna) P k) ∧
      false ∈ cascadeSuffering (cB (kd := kd) (hna := hna) P k) :=
  ⟨mem_filterOr (justifiedB hP k).1 (protectsB P k).1, mem_filterOr (justifiedB hP k).2 (protectsB P k).2⟩

/-- The band model of Article M3(3): the regulation protects persons `1` and `2` and curtails the regulated party
`0`. -/
noncomputable abbrev cR : Contract (pers 3 kd hna) := cB (kd := kd) (hna := hna) {1, 2} 0

/-- The band model of Article M24(2): supervision protects the positions `1` and `2` and curtails the bank `1`, one
of the protected positions. -/
noncomputable abbrev cS : Contract (pers 3 kd hna) := cB (kd := kd) (hna := hna) {1, 2} 1

/-- The band model in which the regulation protects only the being it curtails. -/
noncomputable abbrev cO : Contract (pers 3 kd hna) := cB (kd := kd) (hna := hna) {1} 1

/-- **M3(3): one model meets every premise of the freedom step, with the earlier step of the cascade.** The
regulation protects persons `1` and `2` and curtails the liberty of the regulated party `0`. The regulation premise
holds, the regulation wins in expectation (`3 > 0`) and does worse than the market in the capture state; both laws
are justified and protect ex ante, so both survive step 1 (`cascadeSuffering`); lifting the curtailment gives the
market law, the curtailed being is not protected, and the freedom step keeps both
(`RegulationMenu.Regulation.freedom_step_keeps_both`). G3 holds. -/
theorem regulation_freedom_step :
    (cR (kd := kd) (hna := hna)).Regulation {1, 2} true false (fun _ => 0) 0 yB ∧ yB ((0 : Fin 3), ()) < 0 ∧
      BadMinority (cR (kd := kd) (hna := hna)) ∧ ¬ (cR (kd := kd) (hna := hna)).free false 0 () ∧
      (cR (kd := kd) (hna := hna)).Justified true ∧ (cR (kd := kd) (hna := hna)).Justified false ∧
      true ∈ cascadeSuffering (cR (kd := kd) (hna := hna)) ∧ false ∈ cascadeSuffering (cR (kd := kd) (hna := hna)) ∧
      true ∈ cascadeFreedom (cR (kd := kd) (hna := hna)) (instB {1, 2} 0) ∧
      false ∈ cascadeFreedom (cR (kd := kd) (hna := hna)) (instB {1, 2} 0) := by
  have hP : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  obtain ⟨hsf, hsr⟩ := cascadeSufferingB (kd := kd) (hna := hna) hP 0
  have hlift : ∀ b x, ¬ (cR (kd := kd) (hna := hna)).free false b x →
      (instB (kd := kd) (hna := hna) {1, 2} 0).lift false b x ∈ (cR (kd := kd) (hna := hna)).feasible →
      b ∉ ({1, 2} : Finset (Fin 3)) ∧ ∀ s c, (cR (kd := kd) (hna := hna)).welfare
        ((instB (kd := kd) (hna := hna) {1, 2} 0).lift false b x) s c ≤
          (cR (kd := kd) (hna := hna)).welfare true s c := by
    intro b x hx _
    have hb : b = 0 := by
      by_contra hb
      exact hx (Or.inr hb)
    subst hb
    exact ⟨by simp, fun s c => le_rfl⟩
  obtain ⟨hf, hr⟩ := RegulationMenu.Regulation.freedom_step_keeps_both (regB {1, 2} 0) hP (gtB {1, 2} 0)
    (I := instB {1, 2} 0) hsf hsr (fun _ _ => Or.inl rfl) hlift
  exact ⟨regB _ _, by norm_num [yB], mk3_badMinority _ _ _, fun h => h.elim (by simp) (by simp),
    (justifiedB hP 0).1, (justifiedB hP 0).2, hsf, hsr, hf, hr⟩

/-- The supervision premise SV in the band model whose regulation curtails the protected person `1`: supervision
costs each supervised position `1` and saves it `3` where the supervisor (person `0`) is good. -/
theorem supB : Finance.Supervision (cS (kd := kd) (hna := hna)) {1, 2} true false 0 1 3 (fun s => s.1 ≠ 0) where
  supervised s b hb := by
    have e1 : (cS (kd := kd) (hna := hna)).welfare false s b = yB s := by
      show wB {1, 2} false s b = yB s
      simp [wB, hb]
    have e2 : (cS (kd := kd) (hna := hna)).welfare true s b = 0 := by
      show wB {1, 2} true s b = 0
      simp [wB]
    rw [e1, e2, yB]
    split_ifs <;> simp_all <;> norm_num
  outside s b hb := by
    show wB {1, 2} false s b = wB {1, 2} true s b
    simp [wB, hb]
  capture s hs h := hs (show (0 : Fin 3) = s.1 from h).symm

/-- The supervisor is good in two of the three states. -/
theorem caught_sum {_ : DecidablePred fun s : (cS (kd := kd) (hna := hna)).State => s.1 ≠ 0} :
    ∑ s ∈ (cS (kd := kd) (hna := hna)).states with s.1 ≠ 0, (cS (kd := kd) (hna := hna)).prob s = 2 := by
  show ∑ s ∈ (univ : Finset (Fin 3 × Unit)) with s.1 ≠ 0, (1 : ℝ) = 2
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num

/-- The most the freedom from supervision is worth to a supervised position: `1`, in the state where the
supervisor is bad. -/
theorem loss_sum {dec : ∀ s : (cS (kd := kd) (hna := hna)).State, Decidable (s.1 ≠ 0)} :
    ∑ s ∈ (cS (kd := kd) (hna := hna)).states,
      (cS (kd := kd) (hna := hna)).prob s * max (1 - if s.1 ≠ 0 then (3 : ℝ) else 0) 0 = 1 := by
  show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (1 - if s.1 ≠ 0 then (3 : ℝ) else 0) 0 = 1
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- **M24(2): one model meets every premise of the freedom step for supervision, with the earlier step of the
cascade, the curtailed bank being one of the supervised (protected) positions.** Premise SV holds (cost `1`, loss
stopped `3` where the supervisor is good); supervision passes the capture test (`3 < 6`); each supervised position's
chance times the freedom's worth plus the gain (`1 · (1 + 3)`) is below the gain times the chance of all the
supervised (`3 · 2`); both laws are justified and survive step 1; the freedom step keeps both
(`CoreInstances.Supervision.weighedFreedomStrict`). G3 holds. -/
theorem supervision_freedom_step :
    Finance.Supervision (cS (kd := kd) (hna := hna)) {1, 2} true false 0 1 3 (fun s => s.1 ≠ 0) ∧
      BadMinority (cS (kd := kd) (hna := hna)) ∧ ¬ (cS (kd := kd) (hna := hna)).free false 1 () ∧
      (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) ∧
      (cS (kd := kd) (hna := hna)).Justified true ∧ (cS (kd := kd) (hna := hna)).Justified false ∧
      true ∈ cascadeSuffering (cS (kd := kd) (hna := hna)) ∧ false ∈ cascadeSuffering (cS (kd := kd) (hna := hna)) ∧
      true ∈ cascadeFreedom (cS (kd := kd) (hna := hna)) (instB {1, 2} 1) ∧
      false ∈ cascadeFreedom (cS (kd := kd) (hna := hna)) (instB {1, 2} 1) := by
  have hP : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  obtain ⟨hsf, hsr⟩ := cascadeSufferingB (kd := kd) (hna := hna) hP 1
  have hmass : Contract.mass (cS (kd := kd) (hna := hna)) = 3 := by
    show ∑ s : Fin 3 × Unit, (1 : ℝ) = 3
    norm_num [Fintype.sum_prod_type]
  have hch : ∑ c ∈ ({1, 2} : Finset (Fin 3)), (cS (kd := kd) (hna := hna)).chance c = 2 := by
    show ∑ c ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ) = 2
    norm_num
  have hW : WeighedFreedomStrict (cS (kd := kd) (hna := hna)) (instB {1, 2} 1).competent
      (instB {1, 2} 1).lift false := by
    refine CoreInstances.Supervision.weighedFreedomStrict supB hP (fun _ _ _ _ _ _ => rfl) ?_ ?_
    · rw [hmass, caught_sum]; norm_num
    · intro b _
      have hl := loss_sum (kd := kd) (hna := hna) (dec := fun s => Classical.propDecidable _)
      have h1 : (cS (kd := kd) (hna := hna)).chance b = 1 := rfl
      rw [caught_sum, hmass, hch, h1]
      linarith
  exact ⟨supB, mk3_badMinority _ _ _, fun h => h.elim (by simp) (by simp), by simp,
    (justifiedB hP 1).1, (justifiedB hP 1).2, hsf, hsr,
    mem_filterOr hsf (weighedFreedomStrict_of_free fun _ _ => Or.inl rfl), mem_filterOr hsr hW⟩

/-- **The premise of M3(3) on the curtailed party is needed.** In the band model whose regulation protects only
person `1` and curtails person `1`'s liberty, both laws are justified and survive step 1, but the regulation fails
the strict freedom step (`Regulation.fails_weighing_of_sole`): the freedom step keeps the market law alone. G3
holds. -/
theorem sole_protected_dropped :
    BadMinority (cO (kd := kd) (hna := hna)) ∧ (cO (kd := kd) (hna := hna)).Justified true ∧
      (cO (kd := kd) (hna := hna)).Justified false ∧ true ∈ cascadeSuffering (cO (kd := kd) (hna := hna)) ∧
      false ∈ cascadeSuffering (cO (kd := kd) (hna := hna)) ∧
      true ∈ cascadeFreedom (cO (kd := kd) (hna := hna)) (instB {1} 1) ∧
      false ∉ cascadeFreedom (cO (kd := kd) (hna := hna)) (instB {1} 1) := by
  have hP : ({1} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  obtain ⟨hsf, hsr⟩ := cascadeSufferingB (kd := kd) (hna := hna) hP 1
  have hfree : WeighedFreedomStrict (cO (kd := kd) (hna := hna)) (instB {1} 1).competent (instB {1} 1).lift true :=
    weighedFreedomStrict_of_free fun _ _ => Or.inl rfl
  have hfail : ¬ WeighedFreedomStrict (cO (kd := kd) (hna := hna)) (instB {1} 1).competent
      (instB {1} 1).lift false :=
    Regulation.fails_weighing_of_sole (x := ()) (regB {1} 1) (fun _ _ _ _ _ _ => rfl) (fun _ => trivial)
      (fun h => h.elim (by simp) (by simp)) (Set.mem_univ _)
  refine ⟨mk3_badMinority _ _ _, (justifiedB hP 1).1, (justifiedB hP 1).2, hsf, hsr, mem_filterOr hsf hfree,
    fun h => ?_⟩
  rcases h.2 with h' | h'
  · exact hfail h'
  · exact h' true hsf hfree

end Models

/-! ## 3. Where the lift gives the holder at least as much -/

section HolderGains

open Classical

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

/-- **Where the holder gains from the lift in every state, the lift as judged is the lift.** The floor on the
holder's own welfare (no hard paternalism) is then idle. -/
theorem judged_eq_of_holder_gains {l l' : C.Law} {b : W.Being} (hb : ∀ s, C.welfare l s b ≤ C.welfare l' s b) :
    C.judged compt l l' b = C.welfare l' := by
  funext s c
  unfold Contract.judged
  split_ifs with h
  · rw [h.1]
    exact max_eq_left (hb s)
  · rfl

/-- **The freedom step, where every holder gains from its lift (every contract).** If, for every curtailment of `l`
whose lift is feasible, the holder is in every state at least as well off under the lift, then `l` passes the strict
ex ante weighing if and only if the utilitarian strictly prefers `l` to each such lift over every long enough
horizon. -/
theorem weighedFreedomStrict_iff_of_holder_gains {l : C.Law}
    (hg : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) :
    WeighedFreedomStrict C compt lift l ↔ ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
      ∀ᶠ T in atTop, C.value T id (lift l b x) < C.value T id l := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hf => ?_
  rw [judged_eq_of_holder_gains (hg b x hx hf)]
  rfl

/-- **A law with one lift (every contract).** If every curtailment of `lB` lifts to the same feasible law `lE`, under
which each curtailed holder is in every state at least as well off, and `lB` curtails something, then `lB` passes
the strict ex ante weighing if and only if the utilitarian strictly prefers `lB` to `lE` over every long enough
horizon. -/
theorem weighedFreedomStrict_iff_of_one_lift {lB lE : C.Law} (hlift : ∀ b x, ¬ C.free lB b x → lift lB b x = lE)
    (hfe : lE ∈ C.feasible) (hg : ∀ b x, ¬ C.free lB b x → ∀ s, C.welfare lB s b ≤ C.welfare lE s b)
    (hcur : ∃ b x, ¬ C.free lB b x) :
    WeighedFreedomStrict C compt lift lB ↔ ∀ᶠ T in atTop, C.value T id lE < C.value T id lB := by
  rw [weighedFreedomStrict_iff_of_holder_gains fun b x hx _ => by rw [hlift b x hx]; exact hg b x hx]
  constructor
  · intro h
    obtain ⟨b, x, hx⟩ := hcur
    have := h b x hx (by rw [hlift b x hx]; exact hfe)
    rwa [hlift b x hx] at this
  · intro h b x hx _
    rwa [hlift b x hx]

/-- **M117(3): a ban on home instruction passes the freedom step exactly when the children's expected protection
strictly exceeds the families' loss (every contract).** Let the ban `lB` curtail only guardians' liberty to instruct
at home, lifting it give examined home instruction `lE` (feasible), and each curtailed guardian be at least as well
off under `lE` in every state. Then the ban passes the strict ex ante weighing if and only if the utilitarian strictly
prefers the ban to examined instruction over every long enough horizon: the expected harm the examination misses,
which the ban prevents, strictly exceeds the expected loss to the families for whom home instruction is better
(`Education.ban_iff` is the same comparison for one ward). A tie goes to home instruction. -/
theorem ban_weighing_iff {lB lE : C.Law} (hlift : ∀ b x, ¬ C.free lB b x → lift lB b x = lE)
    (hfe : lE ∈ C.feasible) (hg : ∀ b x, ¬ C.free lB b x → ∀ s, C.welfare lB s b ≤ C.welfare lE s b)
    (hcur : ∃ b x, ¬ C.free lB b x) :
    WeighedFreedomStrict C compt lift lB ↔ ∀ᶠ T in atTop, C.value T id lE < C.value T id lB :=
  weighedFreedomStrict_iff_of_one_lift hlift hfe hg hcur

end HolderGains

/-! ### The utilitarian comparison of two laws with a market's surplus -/

section SurplusValue

variable {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law} {x x' χ : ℝ}

/-- **The utilitarian value of a market's surplus.** If the beings of `G` share the chance `χ`, the laws `l` and `l'`
give them the totals `k0 s + x` and `k0 s + x'` (`Contract.Surplus`) and every other being the same, then over every
horizon that includes `G` the utilitarian values `l` above `l'` by `χ` times the states' weight times `x - x'`. -/
theorem value_sub_of_surplus (hχ : ∀ b ∈ G, C.chance b = χ) (hl : Contract.Surplus C G k0 l x)
    (hl' : Contract.Surplus C G k0 l' x') (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l - C.value T id l' = χ * Contract.mass C * (x - x') := by
  filter_upwards [(Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hTG
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hTG c hc)
  rw [value_eq_states, value_eq_states, ← Finset.sum_sub_distrib]
  have e : ∀ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * id (C.welfare l s b) -
      C.prob s * ∑ b ∈ W.upto T, C.chance b * id (C.welfare l' s b) = χ * (C.prob s * (x - x')) := by
    intro s _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h1 : ∑ b ∈ W.upto T, (C.chance b * id (C.welfare l s b) - C.chance b * id (C.welfare l' s b)) =
        ∑ b ∈ G, (C.chance b * id (C.welfare l s b) - C.chance b * id (C.welfare l' s b)) :=
      (Finset.sum_subset hsub fun b _ hb => by simp only [id, hout s b hb, sub_self]).symm
    have h2 : ∑ b ∈ G, (C.chance b * id (C.welfare l s b) - C.chance b * id (C.welfare l' s b)) =
        χ * (Contract.total C G l s - Contract.total C G l' s) := by
      unfold Contract.total
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b hb => by simp only [id, hχ b hb]
    rw [h1, h2, hl s, hl' s]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Contract.mass, ← Finset.sum_mul]
  ring

/-- **The utilitarian strictly prefers the larger surplus.** Under the hypotheses of `value_sub_of_surplus`, with
`G` nonempty-chanced (`χ > 0`) and some state, `l` is strictly better for the utilitarian over every long horizon if
and only if `x' < x`. -/
theorem util_lt_iff_of_surplus [Nonempty C.State] (hχ0 : 0 < χ) (hχ : ∀ b ∈ G, C.chance b = χ)
    (hl : Contract.Surplus C G k0 l x) (hl' : Contract.Surplus C G k0 l' x')
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    (∀ᶠ T in atTop, C.value T id l' < C.value T id l) ↔ x' < x := by
  have hm : 0 < Contract.mass C := by
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩
  have he := value_sub_of_surplus hχ hl hl' hout
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and he).exists
    by_contra hx
    have : χ * Contract.mass C * (x - x') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hχ0 hm).le (by linarith)
    linarith
  · intro hx
    filter_upwards [he] with T hT
    have : 0 < χ * Contract.mass C * (x - x') := mul_pos (mul_pos hχ0 hm) (by linarith)
    linarith

end SurplusValue

/-! ### Mergers without transfers (Article M8(6)) and the minimum wage (Article M65) -/

section MergerWage

open Classical

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
  {G : Finset W.Being} {k0 : C.State → ℝ} {χ : ℝ}

/-- **M8(6): without transfers, the freedom step applies the total-surplus standard (every contract).** Blocking a
merger (`lB`) curtails the owners' liberty to merge; lifting any of its curtailments gives the merger (`lM`, feasible),
from which each curtailed owner gains in every state. The beings of the markets affected (`G`, of one chance `χ > 0`)
get the totals `k0 s + xB` under blocking and `k0 s + xM` under the merger; nobody else is affected. Then blocking
passes the strict freedom step if and only if the merger lowers the total surplus, `xM < xB`, counting the cost savings
and the buyers' losses alike. A tie goes to the merger. -/
theorem block_weighing_iff_surplus [Nonempty C.State] {lB lM : C.Law} {xB xM : ℝ}
    (hlift : ∀ b x, ¬ C.free lB b x → lift lB b x = lM) (hfe : lM ∈ C.feasible)
    (hg : ∀ b x, ¬ C.free lB b x → ∀ s, C.welfare lB s b ≤ C.welfare lM s b) (hcur : ∃ b x, ¬ C.free lB b x)
    (hχ0 : 0 < χ) (hχ : ∀ b ∈ G, C.chance b = χ) (hB : Contract.Surplus C G k0 lB xB)
    (hM : Contract.Surplus C G k0 lM xM) (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lM s b) :
    WeighedFreedomStrict C compt lift lB ↔ xM < xB := by
  rw [weighedFreedomStrict_iff_of_one_lift hlift hfe hg hcur]
  exact util_lt_iff_of_surplus hχ0 hχ hB hM hout

/-- **M8(6): where the merger keeps or raises the total surplus, the freedom step drops the block.** Under the
hypotheses of `block_weighing_iff_surplus`, with `xB ≤ xM`, if the merger law curtails nothing and survives step 1 of
the cascade, blocking is not kept by the freedom step, whatever the earlier steps did with it. -/
theorem block_dropped [Nonempty C.State] {I : Institutions C} {lB lM : C.Law} {xB xM : ℝ}
    (hlift : ∀ b x, ¬ C.free lB b x → I.lift lB b x = lM) (hfe : lM ∈ C.feasible)
    (hg : ∀ b x, ¬ C.free lB b x → ∀ s, C.welfare lB s b ≤ C.welfare lM s b) (hcur : ∃ b x, ¬ C.free lB b x)
    (hχ0 : 0 < χ) (hχ : ∀ b ∈ G, C.chance b = χ) (hB : Contract.Surplus C G k0 lB xB)
    (hM : Contract.Surplus C G k0 lM xM) (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lM s b)
    (hle : xB ≤ xM) (hMfree : ∀ b x, C.free lM b x) (hMs : lM ∈ cascadeSuffering C) :
    lB ∉ cascadeFreedom C I := by
  intro h
  have hfail : ¬ WeighedFreedomStrict C I.competent I.lift lB := fun hw =>
    absurd ((block_weighing_iff_surplus hlift hfe hg hcur hχ0 hχ hB hM hout).1 hw) (not_lt.2 hle)
  rcases h.2 with h' | h'
  · exact hfail h'
  · exact h' lM hMs (weighedFreedomStrict_of_free hMfree)

/-- **M65: a minimum wage that raises the market's total surplus meets the author's rule against hard paternalism,
and the freedom step (every contract).** A minimum wage (`lW`) curtails employers' liberty to pay below the floor;
lifting any of its curtailments gives the monopsony (`lM`), from which each curtailed employer gains in
every state. The beings of the labour market (`G`, of one chance `χ > 0`) get the totals `k0 s + xW` under the floor
and `k0 s + xM` under the monopsony; nobody else is affected. If the floor raises the total surplus (`xM < xW`, as a
floor strictly inside the monopsony band does: `Employment.minimum_wage_surplus`), the floor passes the strict ex ante
weighing and is among the author's paternalism rules (no curtailment is an enforced surrender). -/
theorem minimumWage_meets_rule [Nonempty C.State] (L : Liberties C) {lW lM : C.Law} {xW xM : ℝ}
    (hlift : ∀ b x, ¬ C.free lW b x → L.lift lW b x = lM)
    (hg : ∀ b x, ¬ C.free lW b x → ∀ s, C.welfare lW s b ≤ C.welfare lM s b)
    (hχ0 : 0 < χ) (hχ : ∀ b ∈ G, C.chance b = χ) (hW : Contract.Surplus C G k0 lW xW)
    (hM : Contract.Surplus C G k0 lM xM) (hout : ∀ s b, b ∉ G → C.welfare lW s b = C.welfare lM s b)
    (hlt : xM < xW) :
    WeighedFreedomStrict C L.competent L.lift lW ∧
      lW ∈ PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) := by
  have hw : WeighedFreedomStrict C L.competent L.lift lW := by
    rw [weighedFreedomStrict_iff_of_holder_gains fun b x hx _ => by rw [hlift b x hx]; exact hg b x hx]
    intro b x hx _
    rw [hlift b x hx]
    exact (util_lt_iff_of_surplus hχ0 hχ hW hM hout).2 hlt
  exact ⟨hw, exAnteFreedomStrict_of_weighed hw, noSurrenderEnforced_of_none fun _ _ _ h => h⟩

/-- **M65, the monopsony band.** With the linear monopsony of `Employment.monopsony` (marginal revenue product `p`,
supply `a + b L`), a floor `m` strictly inside the band (`a + p < 2 m`, `m ≤ p`) and the surpluses of
`Employment.minimum_wage_surplus` as the totals, the floor meets the author's rule against hard paternalism. -/
theorem minimumWage_band_meets_rule [Nonempty C.State] (L : Liberties C) {lW lM : C.Law} {a b p m Lm LM : ℝ}
    (hlift : ∀ c x, ¬ C.free lW c x → L.lift lW c x = lM)
    (hg : ∀ c x, ¬ C.free lW c x → ∀ s, C.welfare lW s c ≤ C.welfare lM s c)
    (hχ0 : 0 < χ) (hχ : ∀ c ∈ G, C.chance c = χ)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hM : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2))
    (hout : ∀ s c, c ∉ G → C.welfare lW s c = C.welfare lM s c) (hb : 0 < b) (hmp : m ≤ p)
    (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) :
    lW ∈ PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) :=
  (minimumWage_meets_rule L hlift hg hχ0 hχ hW hM hout
    ((Employment.minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM)).2

end MergerWage

/-! ### Models: home instruction, a merger, a minimum wage -/

namespace Models

open Classical Worlds

/-! #### Home instruction (Article M117(3)): Lex.Education's model S2 with the ban's curtailment -/

section School

open Education.SchoolModels

/-- Liberties in the school model: the ban on home instruction curtails the parent `0`'s liberty to instruct at home;
the other laws curtail nothing (examined instruction leaves the choice to the parent and checks the outcome). -/
def frE (l : LS) (b : Worlds.Small.B) (_ : Unit) : Prop := l ≠ .school ∨ b ≠ 0

/-- **The school model with liberties**: Lex.Education's model S2 (the examination misses a neglecting parent in
some states), the ban curtailing the parent's liberty. -/
noncomputable abbrev cE : Contract Worlds.Small.world := Worlds.Small.mk LS Set.univ wS2 frE

/-- The institutions of the school model: lifting the ban gives examined home instruction; every adult can judge its
own good. -/
noncomputable def instE : Institutions cE where
  lift l _ _ := if l = .school then .exam else l
  isLift := by
    refine ⟨fun l b x => ?_, fun l b x c y h => ?_⟩
    · show frE (if l = .school then .exam else l) b x
      by_cases hl : l = .school
      · simp [hl, frE]
      · simp only [hl, ite_false]
        exact Or.inl hl
    · show frE (if l = .school then .exam else l) c y
      by_cases hl : l = .school
      · simp [hl, frE]
      · simp only [hl, ite_false]
        exact h
  competent _ _ := True
  holder _ := 0
  holder_actor _ := by decide
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner h := Sum.elim id (fun e => e.elim) h
  owner_member e := e.elim

theorem wS2_pos (l : LS) (s : Worlds.Small.S) (b : Worlds.Small.B) : 0 < wS2 l s b := by
  cases l <;> simp only [wS2, childS2] <;> split_ifs <;> norm_num

/-- In the school model no law causes suffering, so every law protects ex ante. -/
theorem protectsE (l : LS) : ProtectsExAnte cE l := by
  intro s b l' _ hlt
  exfalso
  have h0 : cE.suffering l s b = 0 := by
    show max (-(wS2 l s b)) 0 = 0
    have := wS2_pos l s b
    exact max_eq_right (by linarith)
  have := cE.suffering_nonneg l' s b
  linarith

/-- The veil's verdicts in the school model, as in model S2: examined instruction and the ban are justified, the
parent's absolute right is not. -/
theorem justifiedE : cE.Justified .exam ∧ cE.Justified .school ∧ ¬ cE.Justified .free := by
  have hfree : ∀ s b, cE.welfare .free s b ≤ cE.welfare .exam s b := fun s b => by
    show wS2 .free s b ≤ wS2 .exam s b
    simp only [wS2, childS2]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    Contract.not_justified_of_better (Set.mem_univ LS.exam) hfree
      ⟨((0 : Fin 3), (1 : Fin 2)), 3, by show wS2 .free _ 3 < wS2 .exam _ 3; norm_num [wS2, childS2]⟩⟩
  · cases l' with
    | free => exact Contract.not_superior_of_le hfree
    | exam => exact Contract.superior_irrefl _
    | school =>
      refine Worlds.Small.not_superior_mk ⟨id, chooser_id, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2]
      norm_num
  · cases l' with
    | free =>
      refine Worlds.Small.not_superior_mk ⟨fun x => min x 7, chooser_min 7, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2, min_def]
      norm_num
    | exam =>
      refine Worlds.Small.not_superior_mk ⟨fun x => min x 7, chooser_min 7, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2, min_def]
      norm_num
    | school => exact Contract.superior_irrefl _

/-- **M117(3): the freedom step keeps examined home instruction and drops the ban (model S2 with liberties).**
Where the examination misses some neglect, the veil admits both examined home instruction and the ban (the
utilitarian prefers the first, the cautious `min (·, 7)` the second) and rejects the parent's absolute right; both
admitted laws protect ex ante, so both survive step 0. The ban curtails the parent's liberty to instruct at home;
lifting it gives examined instruction, which leaves the parent as well off; the children's expected protection from
the ban (`6`, the neglect the examination misses) is below the families' loss (`8`), so the ban fails the strict
freedom step (`ban_weighing_iff`), and examined instruction, which curtails nothing, passes it. G3 holds. -/
theorem home_instruction_kept :
    cE.Justified .exam ∧ cE.Justified .school ∧ ¬ cE.Justified .free ∧ BadMinority cE ∧ ¬ cE.free .school 0 () ∧
      LS.exam ∈ cascadeSuffering cE ∧ LS.school ∈ cascadeSuffering cE ∧
      LS.exam ∈ cascadeFreedom cE instE ∧ LS.school ∉ cascadeFreedom cE instE := by
  obtain ⟨hje, hjs, hjf⟩ := justifiedE
  have hcur : ¬ cE.free .school 0 () := by
    show ¬ (LS.school ≠ .school ∨ (0 : Fin 5) ≠ 0)
    simp
  have hse : LS.exam ∈ cascadeSuffering cE := mem_filterOr hje (protectsE _)
  have hss : LS.school ∈ cascadeSuffering cE := mem_filterOr hjs (protectsE _)
  have hwe : WeighedFreedomStrict cE instE.competent instE.lift .exam :=
    weighedFreedomStrict_of_free fun b x => Or.inl (by simp)
  have hfail : ¬ WeighedFreedomStrict cE instE.competent instE.lift .school := by
    rw [ban_weighing_iff (compt := instE.competent) (lift := instE.lift) (lE := LS.exam) (fun b x _ => ite_eq_left rfl)
      (Set.mem_univ _) ?_ ⟨0, (), hcur⟩]
    · intro h
      obtain ⟨T, hT⟩ := h.exists
      rw [Worlds.Small.value_mk, Worlds.Small.value_mk] at hT
      unfold Worlds.Small.V at hT
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] at hT
      norm_num at hT
    · intro b x hx s
      have hb : b = 0 := by
        by_contra hb
        exact hx (Or.inr hb)
      subst hb
      show wS2 .school s 0 ≤ wS2 .exam s 0
      simp [wS2]
  refine ⟨hje, hjs, hjf, Worlds.Small.badMinority_mk, hcur, hse, hss, mem_filterOr hse hwe, fun h => ?_⟩
  rcases h.2 with h' | h'
  · exact hfail h'
  · exact h' .exam hse hwe

end School

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! #### A merger without transfers (Article M8(6)) -/

section Merger

/-- Welfare in the merger model (the numbers of `Antitrust.Models.standard_needs_transfers`): the merger (`true`)
gives the buyer `0`, the owner `5`; blocking (`false`) gives the buyer `1`, the owner `3`; the third person `0`. -/
noncomputable def wMg (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 1 then 5 else 0) else (if b = 0 then 1 else if b = 1 then 3 else 0)

/-- Blocking curtails the owner `1`'s liberty to merge. -/
def frMg (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ 1

/-- **The merger model with liberties.** -/
noncomputable abbrev cM : Contract (pers 3 kd hna) := mk3 (kd := kd) (hna := hna) Unit Bool Unit wMg (fun _ _ _ => ()) frMg

/-- Its institutions: lifting the block gives the merger. -/
noncomputable abbrev instM : Institutions (cM (kd := kd) (hna := hna)) :=
  mk3Inst (mk3LibT (fr := frMg) (fun _ => Or.inl rfl) (fun _ _ => True))

theorem surplusM (l : Bool) :
    Contract.Surplus (cM (kd := kd) (hna := hna)) univ (fun _ => 0) l (if l then 5 else 4) := by
  intro s
  show ∑ b ∈ univ, wMg l s b = 0 + if l then 5 else 4
  cases l <;> norm_num [wMg, Fin.sum_univ_three]

/-- **M8(6): without transfers, the freedom step keeps the merger and drops the block (model).** The merger raises
the total surplus (`5` against `4`) and the buyer loses; both laws are justified (the utilitarian prefers the merger,
the cautious `min (·, 1)` the block), and both survive step 0. Blocking curtails the owner's liberty to merge; the
owner gains from merging; so the block fails the strict freedom step and the merger, which curtails nothing, passes
it (`block_dropped`). G3 holds. -/
theorem merger_kept :
    (cM (kd := kd) (hna := hna)).Justified true ∧ (cM (kd := kd) (hna := hna)).Justified false ∧
      BadMinority (cM (kd := kd) (hna := hna)) ∧ ¬ (cM (kd := kd) (hna := hna)).free false 1 () ∧
      true ∈ cascadeSuffering (cM (kd := kd) (hna := hna)) ∧ false ∈ cascadeSuffering (cM (kd := kd) (hna := hna)) ∧
      true ∈ cascadeFreedom (cM (kd := kd) (hna := hna)) instM ∧
      false ∉ cascadeFreedom (cM (kd := kd) (hna := hna)) instM := by
  have : Nonempty (cM (kd := kd) (hna := hna)).State := ⟨((0 : Fin 3), ())⟩
  have hjt : (cM (kd := kd) (hna := hna)).Justified true := by
    refine (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id ?_)
    refine Filter.Eventually.of_forall fun T => ?_
    rw [mk3_value, mk3_value]
    simp [wMg]
    norm_num
  have hjf : (cM (kd := kd) (hna := hna)).Justified false := by
    refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 1) ?_)
    refine Filter.Eventually.of_forall fun T => ?_
    rw [mk3_value, mk3_value]
    simp [wMg]
  have hprot : ∀ l, ProtectsExAnte (cM (kd := kd) (hna := hna)) l := by
    intro l s b l' _ hlt
    exfalso
    have h0 : (cM (kd := kd) (hna := hna)).suffering l s b = 0 := by
      show max (-(wMg l s b)) 0 = 0
      refine max_eq_right ?_
      unfold wMg
      split_ifs <;> norm_num
    have := (cM (kd := kd) (hna := hna)).suffering_nonneg l' s b
    linarith
  have hcur : ¬ (cM (kd := kd) (hna := hna)).free false 1 () := fun h => h.elim (by simp) (by simp)
  have hst : true ∈ cascadeSuffering (cM (kd := kd) (hna := hna)) := mem_filterOr hjt (hprot true)
  have hsf : false ∈ cascadeSuffering (cM (kd := kd) (hna := hna)) := mem_filterOr hjf (hprot false)
  refine ⟨hjt, hjf, mk3_badMinority _ _ _, hcur, hst, hsf,
    mem_filterOr hst (weighedFreedomStrict_of_free fun _ _ => Or.inl rfl), ?_⟩
  refine block_dropped (G := univ) (χ := 1) (fun _ _ _ => rfl) (Set.mem_univ _) ?_ ⟨1, (), hcur⟩ one_pos
    (fun _ _ => rfl) (surplusM false) (surplusM true) (fun _ b hb => absurd (mem_univ b) hb) (by norm_num)
    (fun _ _ => Or.inl rfl) hst
  intro b x hx s
  have hb : b = 1 := by
    by_contra hb
    exact hx (Or.inr hb)
  subst hb
  show wMg false s 1 ≤ wMg true s 1
  norm_num [wMg]

end Merger

/-! #### A minimum wage in the monopsony band (Article M65) -/

section Wage

/-- Welfare in the monopsony model (the numbers of `Employment.monopsony_example`: marginal revenue product `4`,
supply `L`): under the monopsony (`true`) the employer (person `0`) earns `4` and each of the two workers `1`
(surplus `6`); under a floor of `3` (`false`) the employer earns `3` and each worker `9/4` (surplus `15/2`). -/
noncomputable def wW (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 0 then 4 else 1) else (if b = 0 then 3 else 9 / 4)

/-- The floor curtails the employer `0`'s liberty to pay below it. -/
def frW (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ 0

/-- **The monopsony model with liberties.** -/
noncomputable abbrev cW : Contract (pers 3 kd hna) := mk3 (kd := kd) (hna := hna) Unit Bool Unit wW (fun _ _ _ => ()) frW

/-- Its institutions: lifting the floor gives the monopsony. -/
noncomputable abbrev instW : Institutions (cW (kd := kd) (hna := hna)) :=
  mk3Inst (mk3LibT (fr := frW) (fun _ => Or.inl rfl) (fun _ _ => True))

theorem surplusW (l : Bool) :
    Contract.Surplus (cW (kd := kd) (hna := hna)) univ (fun _ => 0) l (if l then 6 else 15 / 2) := by
  intro s
  show ∑ b ∈ univ, wW l s b = 0 + if l then 6 else 15 / 2
  cases l <;> norm_num [wW, Fin.sum_univ_three]

/-- **M65: a floor in the monopsony band meets the author's rule and the freedom step (model).** The floor of `3`
raises employment and the total surplus (`15/2` against `6`); it curtails the employer's liberty to pay less, and
lifting it restores the monopsony, which the employer prefers. The floor is justified, survives step 1, passes the
strict freedom step and is among the author's paternalism rules: it is not hard paternalism. G3 holds. -/
theorem wage_floor_meets_rule :
    (cW (kd := kd) (hna := hna)).Justified false ∧ BadMinority (cW (kd := kd) (hna := hna)) ∧
      ¬ (cW (kd := kd) (hna := hna)).free false 0 () ∧
      false ∈ PaternalismRules (cW (kd := kd) (hna := hna)) (instW (kd := kd) (hna := hna)).toLiberties
        (fun _ _ _ => False) (fun _ _ _ => False) ∧
      false ∈ cascadeFreedom (cW (kd := kd) (hna := hna)) instW := by
  have : Nonempty (cW (kd := kd) (hna := hna)).State := ⟨((0 : Fin 3), ())⟩
  have hjf : (cW (kd := kd) (hna := hna)).Justified false := by
    refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id ?_)
    refine Filter.Eventually.of_forall fun T => ?_
    rw [mk3_value, mk3_value]
    simp [wW]
    norm_num
  have hprot : ProtectsExAnte (cW (kd := kd) (hna := hna)) false := by
    intro s b l' _ hlt
    exfalso
    have h0 : (cW (kd := kd) (hna := hna)).suffering false s b = 0 := by
      show max (-(wW false s b)) 0 = 0
      refine max_eq_right ?_
      unfold wW
      split_ifs <;> norm_num
    have := (cW (kd := kd) (hna := hna)).suffering_nonneg l' s b
    linarith
  have hcur : ¬ (cW (kd := kd) (hna := hna)).free false 0 () := fun h => h.elim (by simp) (by simp)
  have hg : ∀ b x, ¬ (cW (kd := kd) (hna := hna)).free false b x → ∀ s,
      (cW (kd := kd) (hna := hna)).welfare false s b ≤ (cW (kd := kd) (hna := hna)).welfare true s b := by
    intro b x hx s
    have hb : b = 0 := by
      by_contra hb
      exact hx (Or.inr hb)
    subst hb
    show wW false s 0 ≤ wW true s 0
    norm_num [wW]
  obtain ⟨hw, hr⟩ := minimumWage_meets_rule (G := univ) (χ := 1) (instW (kd := kd) (hna := hna)).toLiberties
    (fun _ _ _ => rfl) hg one_pos (fun _ _ => rfl) (surplusW false) (surplusW true)
    (fun _ b hb => absurd (mem_univ b) hb) (by norm_num)
  exact ⟨hjf, mk3_badMinority _ _ _, hcur, hr, mem_filterOr (mem_filterOr hjf hprot) hw⟩

end Wage

end Models

end Lex.MarketGaps
