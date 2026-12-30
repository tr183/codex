import Lex.BarePrinciples
import Lex.BareReachStates
import Lex.BareRemedy

open Finset Filter

namespace Lex.SubsidiarityFacts

open Contract BareAnyTwo BareStops

variable {W : World} {C : Contract W} {l l' : C.Law}

def Outpays (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ H c : C.State → W.Being → ℝ, (∀ s b, C.welfare l s b + H s b ≤ C.welfare l' s b + c s b) ∧
    Borne (C := C) (C.welfare l') (C.welfare l) ∧
    ∀ᶠ T in atTop, ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * c s b <
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * H s b

open Classical in

def ReachHarms (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ (c : W.Being) (k : W.Being → W.Being) (w : C.State → W.Being → ℝ) (m hc hl : W.Being → ℝ),
    (∀ s b, C.welfare l s b ≤ w s b - if C.bad s c then hc b else 0) ∧
    (∀ s b, w s b - (if C.bad s (k b) then hl b else 0) - m b ≤ C.welfare l' s b) ∧
    (∀ b, 0 ≤ hl b ∧ 0 ≤ m b ∧ hl b + m b ≤ hc b) ∧
    (∀ b v, ∑ s ∈ BareReachStates.alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) ≤
      ∑ s ∈ BareReachStates.alike C w b v, C.prob s * (if C.bad s c then hc b else 0)) ∧
    ∃ b v, ∑ s ∈ BareReachStates.alike C w b v, C.prob s * ((if C.bad s (k b) then hl b else 0) + m b) <
      ∑ s ∈ BareReachStates.alike C w b v, C.prob s * (if C.bad s c then hc b else 0)

def BetterLaw (C : Contract W) (l : C.Law) : Prop := ∃ l' ∈ C.feasible, Outpays C l l' ∨ ReachHarms C l l'

def TaskFacts (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop) (l : C.Law)
    (t : C.Task) : Prop :=
  (∀ b ∈ C.affected t, b ∉ C.scope (C.assigned l t) → BetterLaw C l) ∧
  (¬ can (C.assigned l t) t → BetterLaw C l) ∧
  (∀ k, C.smaller (C.assigned l t) k → can k t → ∀ l₀ ∈ C.feasible, ¬ AsWell C move l₀ t (C.assigned l t) k → BetterLaw C l) ∧
  ∀ j, C.smaller j (C.assigned l t) → Capable C move can j t → BetterLaw C l

theorem outpays_superior (h : Outpays C l l') : C.Superior l' l := by
  obtain ⟨H, c, h1, h2, h3⟩ := h
  exact superiorP_of_amounts h1 h2 h3

theorem reachHarms_superior (h : ReachHarms C l l') : C.Superior l' l := by
  obtain ⟨c, k, w, m, hc, hl, h1, h2, h3, h4, h5⟩ := h
  exact BareReachStates.reach_superior h1 h2 h3 h4 h5

theorem betterLaw_not_justified (h : BetterLaw C l) : ¬ C.Justified l := by
  obtain ⟨l', hf, h | h⟩ := h
  · exact fun hj => hj.2 l' hf (outpays_superior h)
  · exact fun hj => hj.2 l' hf (reachHarms_superior h)

variable {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

theorem misplaced_not_justified {t : C.Task} (hF : TaskFacts C move can l t)
    (hmis : ¬ Capable C move can (C.assigned l t) t ∨ ∃ j, C.smaller j (C.assigned l t) ∧ Capable C move can j t) :
    ¬ C.Justified l := by
  obtain ⟨ha, hb, hc, hd⟩ := hF
  refine betterLaw_not_justified ?_
  rcases hmis with h | ⟨j, hj, hcap⟩
  · by_contra hn
    refine h ⟨fun b hbt => ?_, ?_, fun l₀ hl₀ k hk hck => ?_⟩
    · by_contra hout
      exact hn (ha b hbt hout)
    · by_contra hcan
      exact hn (hb hcan)
    · by_contra hw
      exact hn (hc k hk hck l₀ hl₀ hw)
  · exact hd j hj hcap

theorem subsidiary_of_facts (hj : C.Justified l) (hF : ∀ t, TaskFacts C move can l t) : C.SubsidiaryCapable move can l := fun t => by
  by_contra h
  refine misplaced_not_justified (hF t) ?_ hj
  by_cases hcap : Capable C move can (C.assigned l t) t
  · right
    by_contra hn
    exact h ⟨hcap, fun j hjs hjc => hn ⟨j, hjs, hjc⟩⟩
  · exact Or.inl hcap

theorem task_at_level {t : C.Task} (hj : C.Justified l) (hF : TaskFacts C move can l t) :
    Capable C move can (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ Capable C move can j t := by
  constructor
  · by_contra h
    exact misplaced_not_justified hF (Or.inl h) hj
  · exact fun j hjs hjc => misplaced_not_justified hF (Or.inr ⟨j, hjs, hjc⟩) hj

theorem principles_of_facts [Nonempty C.State] {lS : C.Law} (I : Institutions C) (h : C.Justified l)
    (h1 : EqualRights.PremiseAmong C C.AlikeV) (h2 : Proportionality.MeasuresMatter C)
    (h3 : Checks.CheckPremiseC C I.holder I.toControl) (h4 : ∀ t, TaskFacts C I.move I.can l t)
    (h7 : Suffering.TriageAt C l) (h8 : Freedom.Sovereign C I.competent I.lift)
    {P : W.Being → Prop} {t μ a V : ℝ} {κ : ℕ → ℝ} (hf : lS ∈ C.feasible) (hμ : 0 < μ) (ha : 0 ≤ a)
    (hκ : ∀ n, 0 ≤ κ n) (hsum : Tendsto (fun T => ∑ n ∈ range T, κ n) atTop atTop)
    (hrise : ∀ T, ∑ n ∈ range T, max (κ (n + 1) - κ n) 0 ≤ V)
    (hstep : ∀ s n, BareEarth.above C l P t s n ≤
      κ n * BareEarth.slack (C.env l s .earth) (C.env l s .earth 0) μ a n)
    (hout : ∀ s b, ¬ P b → C.welfare lS s b = C.welfare l s b) (hS : ∀ s b, P b → t ≤ C.welfare lS s b) :
    PrinciplesV3 C I l where
  equal_rights := Derived.p1_equalRights h h1
  proportionality := Derived.p2_proportionality h h2
  checks_and_balances := Derived.p3_checksC I h h3
  subsidiarity := subsidiary_of_facts h h4
  protection_from_suffering := Derived.p5_triageAt h h7
  efficiency := Derived.p6_efficiency h
  freedom := Derived.p7_freedom I h h8
  environment := BareEarth.kept_for_good h hf hμ ha hκ hsum hrise hstep hout hS

theorem facts_of_subsidiary (h : C.SubsidiaryCapable move can l) (t : C.Task) : TaskFacts C move can l t :=
  ⟨fun _ hb hn => absurd ((h t).1.1 hb) hn, fun hn => absurd (h t).1.2.1 hn,
    fun k hk hck l₀ hl₀ hn => absurd ((h t).1.2.2 l₀ hl₀ k hk hck) hn, fun j hj hc => absurd hc ((h t).2 j hj)⟩

theorem fast_task_at_site (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (hD : International.RoundTrip C V delay site response) (hj : C.Justified l) {t : C.Task}
    (hfast : ∀ q, q ≠ site t → response t < delay (site t) q + delay q (site t))
    (hlate : ¬ V.can (C.assigned l t) t → BetterLaw C l) : V.seat (C.assigned l t) = site t := by
  by_contra hne
  exact betterLaw_not_justified (hlate fun hc => absurd (hD.can_rt _ t hc) (not_le.2 (hfast _ hne))) hj

theorem fast_parts_split (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (hD : International.LightDelay C V delay site response) (hj : C.Justified l) {t₁ t₂ : C.Task}
    (h₁ : International.Fast delay site response t₁) (h₂ : International.Fast delay site response t₂) (hne : site t₁ ≠ site t₂)
    (hlate : ∀ t, t = t₁ ∨ t = t₂ → ¬ V.can (C.assigned l t) t → BetterLaw C l) :
    V.seat (C.assigned l t₁) = site t₁ ∧ V.seat (C.assigned l t₂) = site t₂ ∧ C.assigned l t₁ ≠ C.assigned l t₂ := by
  have key : ∀ t, t = t₁ ∨ t = t₂ → International.Fast delay site response t → V.seat (C.assigned l t) = site t := by
    intro t ht hfast
    by_contra hn
    exact betterLaw_not_justified (hlate t ht fun hc => absurd (hD.can_delay _ t hc) (not_le.2 (hfast _ hn))) hj
  refine ⟨key t₁ (Or.inl rfl) h₁, key t₂ (Or.inr rfl) h₂, fun he => hne ?_⟩
  rw [← key t₁ (Or.inl rfl) h₁, ← key t₂ (Or.inr rfl) h₂, he]

theorem secession_level_of_facts (hj : C.Justified l) {t : C.Task} {S R : Set W.Being}
    (hout : ∀ b ∈ S ∪ R, b ∉ C.scope (C.assigned l t) → BetterLaw C l) : S ∪ R ⊆ C.scope (C.assigned l t) := fun b hb => by
  by_contra hn
  exact betterLaw_not_justified (hout b hb hn) hj

theorem outpays_of_pareto (h : C.ParetoBetter l' l) : Outpays C l l' := by
  obtain ⟨h1, s₀, b₀, h2⟩ := h
  refine ⟨fun s b => C.welfare l' s b - C.welfare l s b, fun _ _ => 0, fun s b => by linarith,
    fun s b s' b' _ h => absurd h (not_lt.2 (h1 s' b')), ?_⟩
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  have hn : ∀ s b, 0 ≤ C.chance b * (C.welfare l' s b - C.welfare l s b) := fun s b =>
    mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (h1 s b))
  simp only [mul_zero, Finset.sum_const_zero]
  refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (Finset.sum_nonneg fun b _ => hn s b)) ⟨s₀, C.mem_states s₀, ?_⟩
  exact mul_pos (C.prob_pos s₀) (Finset.sum_pos' (fun b _ => hn s₀ b)
    ⟨b₀, W.mem_upto.2 hT, mul_pos (C.chance_pos b₀) (sub_pos.2 h2)⟩)

theorem outpays_of_net {S : Finset W.Being} (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (hn : 0 < net C S (C.welfare l') (C.welfare l)) : Outpays C l l' := by
  refine ⟨fun s b => C.welfare l' s b - C.welfare l s b, fun _ _ => 0, fun s b => by linarith, hb, ?_⟩
  filter_upwards [value_id_sub (C := C) ho] with T hT
  have e : C.value T id l' - C.value T id l =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * (C.welfare l' s b - C.welfare l s b) := by
    unfold Contract.value
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [id]; ring
  simp only [mul_zero, Finset.sum_const_zero]
  rw [← e, hT]
  exact hn

open Classical in

theorem outpays_of_stops {E : C.State → Prop} {V Q : Set W.Being} {h : W.Being → ℝ} {m : C.State → W.Being → ℝ}
    (hS : Stops C l l' E V Q h m) (hlt : Outweighs C E V Q h m) : Outpays C l l' := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have hm : ∀ s b, 0 ≤ (if b ∈ Q then m s b else 0) := fun s b => by
    split_ifs with hb
    exacts [(h3 s b hb).1, le_rfl]
  refine ⟨fun s b => if E s ∧ b ∈ V then h b else 0, fun s b => if b ∈ Q then m s b else 0, fun s b => ?_, fun s b s' b' hg hl => ?_,
    hlt.mono fun T hT => ?_⟩
  · dsimp only
    by_cases hE : E s ∧ b ∈ V
    · rw [ite_eq_left hE]
      linarith [h1 s hE.1 b hE.2, hm s b]
    · rw [ite_eq_right hE, add_zero]
      by_cases hQ : b ∈ Q
      · rw [ite_eq_left hQ]
        exact (h3 s b hQ).2
      · rw [ite_eq_right hQ, add_zero]
        exact h2 s b hQ
  · have hQ : b' ∈ Q := by
      by_contra hn
      exact absurd hl (not_lt.2 (h2 s' b' hn))
    exact h4 s b s' b' hQ hg hl
  · have eQ : ∀ s, ∑ b ∈ W.upto T, C.chance b * (if b ∈ Q then m s b else 0) =
        ∑ b ∈ (W.upto T).filter (· ∈ Q), C.chance b * m s b := fun s => by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have eV : ∀ s, C.prob s * ∑ b ∈ W.upto T, C.chance b * (if E s ∧ b ∈ V then h b else 0) =
        if E s then C.prob s * ∑ b ∈ (W.upto T).filter (· ∈ V), C.chance b * h b else 0 := fun s => by
      by_cases hE : E s
      · simp only [hE, true_and, ite_true]
        rw [Finset.sum_filter]
        exact congrArg _ (Finset.sum_congr rfl fun b _ => by split_ifs <;> simp)
      · simp [hE]
    simp only [eQ, eV]
    refine lt_of_lt_of_eq hT ?_
    unfold Checks.mass
    rw [Finset.sum_mul, Finset.sum_filter]

theorem outpays_of_needs {P G : Type*} {home : W.Being → P} {fit : P → G} {u : C.State → W.Being → G → ℝ} {h : W.Being → ℝ}
    {m : C.State → W.Being → ℝ} {Q : Set W.Being} {g : G} (hcen : ∀ s b, C.welfare l s b ≤ u s b g)
    (hloc : ∀ s b, u s b (fit (home b)) ≤ C.welfare l' s b + open Classical in if b ∈ Q then m s b else 0)
    (hmiss : ∀ s b, fit (home b) ≠ g → u s b g + h b ≤ u s b (fit (home b)))
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l))
    (hlt : Outweighs C (fun _ => True) (BareSmallerLevel.missed home fit g) Q h m) : Outpays C l l' :=
  ⟨_, _, BareSmallerLevel.needs_amounts hcen hloc hmiss, hlev, BareSmallerLevel.outweighs_amounts hlt⟩

section Worlds

open Subsidiarity.Models

theorem colony_facts : (∀ l t, TaskFacts colony mv colonyCan l t) ∧ ¬ colony.Justified 1 ∧ colony.SubsidiaryCapable mv colonyCan 0 := by
  have hF : ∀ l t, TaskFacts colony mv colonyCan l t := fun l t => by
    have hB : BetterLaw colony (1 : Fin 2) := ⟨(0 : Fin 2), Set.mem_univ _, Or.inl (outpays_of_pareto colony_pareto)⟩
    rcases fin2_cases l with rfl | rfl
    · refine ⟨fun b hb hn => absurd hb hn, fun hn => absurd rfl hn, fun k hk hck => ?_, fun j hj => ?_⟩
      · obtain ⟨-, rfl⟩ := lt_two hk
        exact absurd (show (1 : Fin 2) = 0 from hck) (by decide)
      · exact absurd (lt_two hj).2 (show ¬ (0 : Fin 2) = 1 by decide)
    · exact ⟨fun _ _ _ => hB, fun _ => hB, fun _ _ _ _ _ _ => hB, fun _ _ _ => hB⟩
  exact ⟨hF, misplaced_not_justified (hF 1 ()) (Or.inl fun h => absurd (show (1 : Fin 2) = 0 from h.2.1) (by decide)),
    subsidiary_of_facts colony_result.2.2.2.2.2.1 (hF 0)⟩

theorem scale_facts : (∀ l t, TaskFacts scale mv (fun _ _ => True) l t) ∧ ¬ scale.Justified 0 ∧
    scale.SubsidiaryCapable mv (fun _ _ => True) 1 := by
  have hB : BetterLaw scale (0 : Fin 2) := ⟨(1 : Fin 2), Set.mem_univ _, Or.inl (outpays_of_pareto scale_pareto)⟩
  have hw : ¬ scale.Prefers 0 1 := not_prefers_of_superior (superior_of_paretoBetter scale_pareto)
  have hF : ∀ l t, TaskFacts scale mv (fun _ _ => True) l t := fun l t => by
    rcases fin2_cases l with rfl | rfl
    · exact ⟨fun _ _ _ => hB, fun _ => hB, fun _ _ _ _ _ _ => hB, fun _ _ _ => hB⟩
    · refine ⟨fun b _ hn => absurd (Set.mem_univ b) hn, fun hn => absurd trivial hn, fun k hk => absurd hk (not_one_lt k),
        fun j hj hc => ?_⟩
      obtain ⟨rfl, -⟩ := lt_two hj
      exact absurd (hc.2.2 (1 : Fin 2) (Set.mem_univ _) (1 : Fin 2) (by decide) trivial) hw
  exact ⟨hF, misplaced_not_justified (hF 0 ()) (Or.inl fun h => hw (h.2.2 (1 : Fin 2) (Set.mem_univ _) (1 : Fin 2) (by decide) trivial)),
    subsidiary_of_facts scale_justified (hF 1)⟩

theorem het_facts : (∀ l t, TaskFacts het mv (fun _ _ => True) l t) ∧ ¬ het.Justified 1 ∧
    het.SubsidiaryCapable mv (fun _ _ => True) 0 := by
  have hB : BetterLaw het (1 : Fin 2) := ⟨(0 : Fin 2), Set.mem_univ _, Or.inl (outpays_of_pareto het_oates)⟩
  have hw : het.Prefers 0 1 := (superior_of_paretoBetter het_oates).1
  have hF : ∀ l t, TaskFacts het mv (fun _ _ => True) l t := fun l t => by
    rcases fin2_cases l with rfl | rfl
    · refine ⟨fun b _ hn => absurd (Set.mem_univ b) hn, fun hn => absurd trivial hn, fun k hk _ l₀ _ hn => ?_, fun j hj => ?_⟩
      · obtain ⟨-, rfl⟩ := lt_two hk
        exact absurd hw hn
      · exact absurd (lt_two hj).2 (show ¬ (0 : Fin 2) = 1 by decide)
    · exact ⟨fun _ _ _ => hB, fun _ => hB, fun _ _ _ _ _ _ => hB, fun _ _ _ => hB⟩
  have hcap : Capable het mv (fun _ _ => True) (0 : Fin 2) () := ⟨subset_rfl, trivial, fun l₀ _ k hk _ => by
    obtain ⟨-, rfl⟩ := lt_two hk
    exact hw⟩
  exact ⟨hF, misplaced_not_justified (hF 1 ()) (Or.inr ⟨(0 : Fin 2), (by decide : (0 : Fin 2) < 1), hcap⟩),
    subsidiary_of_facts het_result.1 (hF 0)⟩

theorem contain_facts : ReachHarms contain (1 : Fin 2) (0 : Fin 2) ∧ TaskFacts contain mv (fun _ _ => True) (1 : Fin 2) () ∧
    ¬ contain.Justified 1 := by
  classical
  have hR : ReachHarms contain (1 : Fin 2) (0 : Fin 2) := by
    have hbad : ∀ s : Fin 2, (@ite ℝ (contain.bad s (0 : Fin 2)) (Classical.propDecidable _) 1 0) = if s = 0 then 1 else 0 := fun s => by
      by_cases h : s = 0
      · rw [ite_eq_left (mk_bad.2 h.symm), ite_eq_left h]
      · rw [ite_eq_right fun e => h (mk_bad.1 e).symm, ite_eq_right h]
    have hA : ∀ (b : Fin 2) (v : ℝ) (f : Fin 2 → ℝ), ∑ s ∈ BareReachStates.alike contain (fun _ _ => (2 : ℝ)) b v, f s =
        ∑ s : Fin 2, if (2 : ℝ) = v then f s else 0 := fun b v f => by
      unfold BareReachStates.alike
      rw [Finset.sum_filter]
    refine ⟨(0 : Fin 2), id, fun _ _ => 2, fun _ => 1 / 4, fun _ => 1, fun _ => 0, fun s b => ?_, fun s b => ?_, fun b => by norm_num,
      fun b v => ?_, (0 : Fin 2), 2, ?_⟩
    · rw [mk_welfare]
      rcases fin2_cases s with rfl | rfl <;> norm_num [containE, mk_bad]
    · rw [mk_welfare]
      rcases fin2_cases s with rfl | rfl <;> norm_num [containE]
    · rw [hA, hA]
      show ∑ s : Fin 2, (if (2 : ℝ) = v then (1 : ℝ) * ((@ite ℝ (contain.bad s (id b)) (Classical.propDecidable _) 0 0) + 1 / 4) else 0) ≤
        ∑ s : Fin 2, (if (2 : ℝ) = v then (1 : ℝ) * (@ite ℝ (contain.bad s (0 : Fin 2)) (Classical.propDecidable _) 1 0) else 0)
      simp only [hbad, ite_self, Fin.sum_univ_two]
      by_cases hv : (2 : ℝ) = v
      · subst hv; norm_num
      · simp [hv]
    · rw [hA, hA]
      show ∑ s : Fin 2, (if (2 : ℝ) = 2 then (1 : ℝ) * ((@ite ℝ (contain.bad s (id (0 : Fin 2))) (Classical.propDecidable _) 0 0) + 1 / 4) else 0) <
        ∑ s : Fin 2, (if (2 : ℝ) = 2 then (1 : ℝ) * (@ite ℝ (contain.bad s (0 : Fin 2)) (Classical.propDecidable _) 1 0) else 0)
      simp only [hbad, ite_self, Fin.sum_univ_two]
      norm_num
  have hB : BetterLaw contain (1 : Fin 2) := ⟨(0 : Fin 2), Set.mem_univ _, Or.inr hR⟩
  exact ⟨hR, ⟨fun _ _ _ => hB, fun _ => hB, fun _ _ _ _ _ _ => hB, fun _ _ _ => hB⟩, betterLaw_not_justified hB⟩

theorem mixed_shows_limit : mixed.Justified 0 ∧ ¬ Capable mixed mv (fun _ _ => True) (mixed.assigned (0 : Fin 2) ()) () ∧
    ¬ BetterLaw mixed (0 : Fin 2) := by
  have hj : mixed.Justified 0 := by
    refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
    rcases fin2_cases l' with rfl | rfl
    · exact superior_irrefl _ hs
    · obtain ⟨T, hT, h1⟩ := ((eventually_ge_atTop 1).and (hs.1.apply id chooser_id)).exists
      rw [(mixed_value hT _).1, (mixed_value hT _).2] at h1
      norm_num at h1
  exact ⟨hj, fun h => mixed_not_prefers (h.2.2 (1 : Fin 2) (Set.mem_univ _) (1 : Fin 2) (by decide) trivial),
    fun h => betterLaw_not_justified h hj⟩

end Worlds

end Lex.SubsidiarityFacts
