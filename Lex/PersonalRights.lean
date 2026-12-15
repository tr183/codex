import Lex.Lineages

open Finset Filter

namespace Lex.PersonalRights

open Classical

open Contract (secant_anti slope_swap chordSlope chordSlope_nonneg chord_le_loss gain_le_chord Banded banded_step
  value_sub_le_of_banded prefers_of_banded superior_of_banded not_justified_of_banded Exception honestTotal honestTotal_le
  above_bound bound_lt_half_iff netGain_swap netGain_eq_group
  mass_pos_of_actor pBad_le_mass justifiedWithin_iff_of_dominated)

section Dignity

variable {W : World} {C : Contract W}

end Dignity

section Torture

variable {W : World} {C : Contract W}

noncomputable def useGain (q e S D : ℝ) : ℝ := q * ((1 - e) * S - D)

noncomputable def tortureBound (q e S D A : ℝ) : ℝ := useGain q e S D / (useGain q e S D + A)

theorem torture_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi) (hlh : lo < hi) {q e S D : ℝ}
    (hrel : honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * useGain q e S D)
    (hu : 0 ≤ useGain q e S D) (hA : 0 < A)
    (hp : tortureBound q e S D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  hE.rule_superior hB hlh (hrel.trans_lt (above_bound (mass_pos_of_actor hE.official) hA hu hp))

theorem torture_rule_superior_unreliable {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) {q e S D : ℝ}
    (hrel : honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * useGain q e S D) (hq : 0 ≤ q)
    (he : (1 - e) * S ≤ D) (hA : 0 < A) : C.Superior lR lS := by
  refine hE.rule_superior hB hlh ?_
  have hu : useGain q e S D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq (by linarith)
  have hm := pBad_le_mass (C := C) o
  have hp := Contract.pBad_pos (C := C) hE.official
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hm) hu]

theorem tortureBound_anti {q e S D A A' : ℝ} (hu : 0 ≤ useGain q e S D) (hA : 0 < A) (hAA : A ≤ A') :
    tortureBound q e S D A' ≤ tortureBound q e S D A :=
  div_le_div_of_nonneg_left hu (by linarith) (by linarith)

theorem tortureBound_lt_half_iff {q e S D A : ℝ} (hu : 0 ≤ useGain q e S D) (hA : 0 < A) :
    tortureBound q e S D A < 1 / 2 ↔ useGain q e S D < A :=
  bound_lt_half_iff hu hA

theorem torture_punishment_rejected {lT lF : C.Law} (hF : lF ∈ C.feasible) (h : C.ParetoBetter lF lT) :
    ¬ C.Justified lT :=
  fun hj => hj.2 lF hF (Contract.superior_of_paretoBetter h)

theorem torture_rule_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits : C.Law → Prop)
    (hder : ∀ lS ∈ Contract.ruleBase C [Contract.PaternalismRules C I.toLiberties bySurrender irreversible],
      permits lS → ∃ lR ∈ Contract.ruleBase C [Contract.PaternalismRules C I.toLiberties bySurrender irreversible],
        ¬ permits lR ∧ ∃ (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi q e S D : ℝ),
          Exception C lS lR o G A hon ∧ Banded C lS lR lo hi ∧ lo < hi ∧
          honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * useGain q e S D ∧
          0 ≤ useGain q e S D ∧ 0 < A ∧ tortureBound q e S D A < Contract.pBad C o / Contract.mass C) :
    Contract.OrderL C I t (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits) =
      Contract.Order C I t bySurrender irreversible :=
  Contract.orderL_tRulesV4_eq_order I t bySurrender irreversible permits fun lS hS hp => by
    obtain ⟨lR, hR, hnp, o, G, A, hon, lo, hi, q, e, S, D, hE, hB, hlh, hrel, hu, hA, hb⟩ := hder lS hS hp
    exact ⟨lR, hR, hnp, torture_rule_superior hE hB hlh hrel hu hA hb⟩

end Torture

section Life

variable {W : World} {C : Contract W}

theorem killing_rejected {lP lB : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lP lB k t)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  h.not_justified hB

structure RunsOn (C : Contract W) (lP lB : C.Law) (k b : W.Being) (damaged : C.State → Prop) : Prop where
  actor : W.actor k
  damage_when_bad : ∀ s, C.bad s k → damaged s
  harm : ∀ s, damaged s → C.welfare lP s b < C.welfare lB s b
  no_gain : ∀ s, C.welfare lP s b ≤ C.welfare lB s b
  others : ∀ s c, c ≠ b → C.welfare lP s c ≤ C.welfare lB s c

theorem RunsOn.harmInBadHands {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop} (h : RunsOn C lP lB k b dmg) :
    Contract.HarmInBadHands C lP lB k b :=
  ⟨h.actor, h.no_gain, fun s hs => h.harm s (h.damage_when_bad s hs), h.others⟩

theorem substrate_damage_rejected {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop}
    (h : RunsOn C lP lB k b dmg) (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  h.harmInBadHands.not_justified hB

end Life

section Labour

variable {W : World} {C : Contract W}

theorem forced_labour_rejected [Nonempty C.State] {G D V : Finset W.Being} {lC lP : C.Law} {w0 : ℝ}
    {base : C.State → ℝ} {c : W.Being → ℝ} (hch : ∀ b ∈ G, C.chance b = w0) (hD : D ⊆ G) (hG : G.Nonempty)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = base s - (if b ∈ D then c b else 0))
    (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / G.card)
    (hcheap : ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d)
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b)
    (hstrict : ∃ d ∈ D, (∑ v ∈ V, c v) / G.card < c d) : C.Superior lP lC := by
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  refine Contract.superior_of_equalize (m := fun s => base s - (∑ v ∈ V, c v) / G.card) hch hP (fun s => ?_)
    hout ?_
  · have e1 : ∑ b ∈ G, C.welfare lC s b = G.card * base s - ∑ d ∈ D, c d := by
      rw [Finset.sum_congr rfl (hC s), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.2 hD]
    have e2 : (G.card : ℝ) * ((∑ v ∈ V, c v) / G.card) = ∑ v ∈ V, c v := by field_simp
    show ∑ b ∈ G, C.welfare lC s b ≤ G.card * (base s - (∑ v ∈ V, c v) / G.card)
    rw [e1, mul_sub, e2]
    linarith
  · obtain ⟨d, hd, hlt⟩ := hstrict
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    refine ⟨s₀, d, hD hd, ?_⟩
    rw [hC s₀ d (hD hd)]
    simp only [hd, ↓reduceIte]
    show base s₀ - c d < base s₀ - (∑ v ∈ V, c v) / G.card
    linarith

theorem conscription_not_justified [Nonempty C.State] {G D V : Finset W.Being} {lC lP : C.Law} {w0 : ℝ}
    {base : C.State → ℝ} {c : W.Being → ℝ} (hPf : lP ∈ C.feasible) (hch : ∀ b ∈ G, C.chance b = w0)
    (hD : D ⊆ G) (hG : G.Nonempty)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = base s - (if b ∈ D then c b else 0))
    (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / G.card)
    (hcheap : ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d)
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b)
    (hstrict : ∃ d ∈ D, (∑ v ∈ V, c v) / G.card < c d) : ¬ C.Justified lC :=
  fun hj => hj.2 lP hPf (forced_labour_rejected hch hD hG hC hP hcheap hout hstrict)

end Labour

section Conscience

variable {W : World} {C : Contract W}

theorem selfRegarding_curtailment_fails (D : Disapproval C) {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hOnly : D.Only l (lift l b x) b)
    (hinc : ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare (lift l b x) s b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  have hP : Lineages.ProtectsNoOne C compt l (lift l b x) b :=
    ⟨fun s c hc => D.welfare_le_of_only hOnly s c hc, hinc⟩
  ⟨Lineages.not_weighedStrict hx hf hP, Lineages.not_exAnteStrict hx hf hP⟩

theorem selfRegarding_not_in_cascade (D : Disapproval C) (I : Institutions C) (t : ℝ)
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hOnly : D.Only l (I.lift l b x) b)
    (hinc : ∀ s, ¬ I.competent s b → C.welfare l s b ≤ C.welfare (I.lift l b x) s b) :
    l ∉ Contract.Cascade C I t :=
  Lineages.not_mem_cascade I t hex hx hf ⟨fun s c hc => D.welfare_le_of_only hOnly s c hc, hinc⟩

theorem establishment_rejected {G : Finset W.Being} {lE lN : C.Law} {u : ℝ} (hN : lN ∈ C.feasible)
    (hlevel : ∀ s, ∀ b ∈ G, C.welfare lN s b = u)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lN s b)
    (hloss : ∃ s b, C.welfare lE s b < C.welfare lN s b)
    (hleak : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare lE s b - C.welfare lN s b) ≤ 0) : ¬ C.Justified lE := by
  refine Contract.not_justified_of_regressive hN (m := u) (fun s b => ?_) hloss ?_
  · by_cases hb : b ∈ G
    · rw [hlevel s b hb]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · rw [hout s b hb]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · exact (netGain_eq_group G hout).mono fun T hT => by
      rw [hT]
      exact Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (hleak s)

theorem exemption_self_selects {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {claim comply : C.Action} {burden alt : ℝ} (hcl : C.payoffIf l s b claim = -alt)
    (hco : C.payoffIf l s b comply = -burden) :
    (alt < burden → C.act l s b ≠ comply) ∧ (burden < alt → C.act l s b ≠ claim) :=
  ⟨fun h => Contract.act_ne_of_lt hb hs (a' := claim) (by rw [hco, hcl]; linarith),
    fun h => Contract.act_ne_of_lt hb hs (a' := comply) (by rw [hcl, hco]; linarith)⟩

end Conscience

section Mind

variable {W : World} {C : Contract W}

structure ValuesJudged (C : Contract W) (compt : C.State → W.Being → Prop)
    (altered : C.Law → C.State → W.Being → Prop) where
  after : C.Law → C.State → W.Being → ℝ
  prior : C.Law → C.State → W.Being → ℝ
  welfare_unaltered : ∀ l s b, ¬ altered l s b → C.welfare l s b = after l s b
  welfare_altered : ∀ l s b, altered l s b → compt s b → C.welfare l s b = prior l s b

theorem ValuesJudged.harm {compt : C.State → W.Being → Prop} {altered : C.Law → C.State → W.Being → Prop}
    (V : ValuesJudged C compt altered) {lA lN : C.Law} {s : C.State} {b : W.Being} (hA : altered lA s b)
    (hN : ¬ altered lN s b) (hc : compt s b) (hprior : V.prior lA s b < V.after lN s b) :
    C.welfare lA s b < C.welfare lN s b := by
  rw [V.welfare_altered lA s b hA hc, V.welfare_unaltered lN s b hN]
  exact hprior

theorem alteration_rejected {compt : C.State → W.Being → Prop} {altered : C.Law → C.State → W.Being → Prop}
    (V : ValuesJudged C compt altered) {lA lN : C.Law} {k b : W.Being} (hk : W.actor k) (hN : lN ∈ C.feasible)
    (hle : ∀ s, C.welfare lA s b ≤ C.welfare lN s b)
    (hbad : ∀ s, C.bad s k → altered lA s b ∧ ¬ altered lN s b ∧ compt s b ∧ V.prior lA s b < V.after lN s b)
    (hothers : ∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lN s c) : ¬ C.Justified lA :=
  Contract.HarmInBadHands.not_justified
    ⟨hk, hle, fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hbad s hs
      exact V.harm h1 h2 h3 h4, hothers⟩ hN

end Mind

section Assembly

variable {W : World} {C : Contract W}

theorem permission_at_discretion_rejected {lD lN : C.Law} {o t : W.Being}
    (h : Contract.HarmInBadHands C lD lN o t) (hN : lN ∈ C.feasible) : ¬ C.Justified lD :=
  h.not_justified hN

theorem soft_measure_passes (I : Institutions C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} (h : ∀ b x, C.free l b x) :
    C.WeighedFreedomStrict I.competent I.lift l ∧
      l ∈ Contract.PaternalismRules C I.toLiberties bySurrender irreversible :=
  ⟨Contract.weighedFreedomStrict_of_free h, Contract.mem_paternalismRules_of_free _ h⟩

theorem compulsory_membership_rejected {lM lF : C.Law} (hF : lF ∈ C.feasible) (h : C.ParetoBetter lF lM) :
    ¬ C.Justified lM :=
  fun hj => hj.2 lF hF (Contract.superior_of_paretoBetter h)

end Assembly

section EndOfLife

variable {W : World} {C : Contract W}

theorem ban_fails_of_weighing {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hw : ∀ᶠ T in atTop, Contract.protection C l (lift l b x) b T ≤
      C.chance b * Contract.holderValue C compt l (lift l b x) b + Contract.othersValue C l (lift l b x) b T) :
    ¬ C.WeighedFreedomStrict compt lift l := by
  intro h
  rw [Contract.weighedFreedomStrict_iff] at h
  obtain ⟨T, h1, h2⟩ := ((h b x hx hf).and hw).exists
  linarith

theorem copies_are_others {compt : C.State → W.Being → Prop} {l l' : C.Law} {b c : W.Being} {s : C.State}
    (hc : c ≠ b) : C.judged compt l l' b s c = C.welfare l' s c :=
  Contract.judged_other hc

end EndOfLife

section Forfeiture

variable {W : World} {C : Contract W}

structure ConductSuffices (C : Contract W) (lF lK : C.Law) (b : W.Being) : Prop where
  actor : W.actor b
  others : ∀ s c, c ≠ b → C.welfare lF s c ≤ C.welfare lK s c
  holder_le : ∀ s, C.welfare lF s b ≤ C.welfare lK s b
  holder_lt_good : ∀ s, ¬ C.bad s b → C.welfare lF s b < C.welfare lK s b

theorem forfeiture_rejected {lF lK : C.Law} {b : W.Being} (h : ConductSuffices C lF lK b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lF := by
  obtain ⟨s, hs⟩ := Contract.exists_good (C := C) h.actor
  exact Contract.not_justified_of_unharmed hK h.others h.holder_le ⟨s, h.holder_lt_good s hs⟩

end Forfeiture

section Sen

variable {ι X : Type*}

abbrev Rule (ι X : Type*) := (ι → X → ℝ) → X → X → Prop

def Paretian (F : Rule ι X) : Prop := ∀ u x y, (∀ i, u i y < u i x) → F u x y

def DecisiveOver (F : Rule ι X) (i : ι) (a b : X) : Prop :=
  ∀ u, (u i b < u i a → F u a b) ∧ (u i a < u i b → F u b a)

def Choosing (F : Rule ι X) : Prop := ∀ u (S : Finset X), S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ F u y x

theorem DecisiveOver.symm {F : Rule ι X} {i : ι} {a b : X} (h : DecisiveOver F i a b) : DecisiveOver F i b a :=
  fun u => ⟨(h u).2, (h u).1⟩

noncomputable def rank3 (a b c : X) (v : X) : ℝ := if v = a then 3 else if v = b then 2 else if v = c then 1 else 0

noncomputable def rank4 (a b c d : X) (v : X) : ℝ :=
  if v = a then 4 else if v = b then 3 else if v = c then 2 else if v = d then 1 else 0

theorem sen_shared {F : Rule ι X} (hP : Paretian F) (hC : Choosing F) {i j : ι} (hij : i ≠ j) {x y z : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hi : DecisiveOver F i x y) (hj : DecisiveOver F j x z) : False := by
  let u : ι → X → ℝ := fun k => if k = j then rank3 y z x else rank3 x y z
  have hui : u i = rank3 x y z := by simp [u, hij]
  have huj : u j = rank3 y z x := by simp [u]
  have fx : rank3 x y z x = 3 := by simp [rank3]
  have fy : rank3 x y z y = 2 := by simp [rank3, hxy.symm]
  have fz : rank3 x y z z = 1 := by simp [rank3, hxz.symm, hyz.symm]
  have gx : rank3 y z x x = 1 := by simp [rank3, hxy, hxz]
  have gy : rank3 y z x y = 3 := by simp [rank3]
  have gz : rank3 y z x z = 2 := by simp [rank3, hyz.symm]
  have h1 : F u x y := (hi u).1 (by rw [hui, fx, fy]; norm_num)
  have h2 : F u z x := (hj u).2 (by rw [huj, gx, gz]; norm_num)
  have h3 : F u y z := hP u y z fun k => by
    by_cases hk : k = j
    · rw [hk, huj, gz, gy]; norm_num
    · have : u k = rank3 x y z := by simp [u, hk]
      rw [this, fz, fy]; norm_num
  obtain ⟨m, hm, hmax⟩ := hC u {x, y, z} ⟨x, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hmax z (by simp) h2
  · exact hmax x (by simp) h1
  · exact hmax y (by simp) h3

theorem sen_disjoint {F : Rule ι X} (hP : Paretian F) (hC : Choosing F) {i j : ι} (hij : i ≠ j) {x y z w : X}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hi : DecisiveOver F i x y) (hj : DecisiveOver F j z w) : False := by
  let u : ι → X → ℝ := fun k => if k = j then rank4 y z w x else rank4 w x y z
  have hui : u i = rank4 w x y z := by simp [u, hij]
  have huj : u j = rank4 y z w x := by simp [u]
  have fw : rank4 w x y z w = 4 := by simp [rank4]
  have fx : rank4 w x y z x = 3 := by simp [rank4, hxw]
  have fy : rank4 w x y z y = 2 := by simp [rank4, hyw, hxy.symm]
  have fz : rank4 w x y z z = 1 := by simp [rank4, hzw, hxz.symm, hyz.symm]
  have gy : rank4 y z w x y = 4 := by simp [rank4]
  have gz : rank4 y z w x z = 3 := by simp [rank4, hyz.symm]
  have gw : rank4 y z w x w = 2 := by simp [rank4, hyw.symm, hzw.symm]
  have gx : rank4 y z w x x = 1 := by simp [rank4, hxy, hxz, hxw]
  have h1 : F u x y := (hi u).1 (by rw [hui, fx, fy]; norm_num)
  have h2 : F u z w := (hj u).1 (by rw [huj, gz, gw]; norm_num)
  have hother : ∀ k, k ≠ j → u k = rank4 w x y z := fun k hk => by simp [u, hk]
  have h3 : F u y z := hP u y z fun k => by
    by_cases hk : k = j
    · rw [hk, huj, gz, gy]; norm_num
    · rw [hother k hk, fz, fy]; norm_num
  have h4 : F u w x := hP u w x fun k => by
    by_cases hk : k = j
    · rw [hk, huj, gx, gw]; norm_num
    · rw [hother k hk, fx, fw]; norm_num
  obtain ⟨m, hm, hmax⟩ := hC u {x, y, z, w} ⟨x, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hmax w (by simp) h4
  · exact hmax x (by simp) h1
  · exact hmax y (by simp) h3
  · exact hmax z (by simp) h2

theorem sen {F : Rule ι X} (hP : Paretian F) (hC : Choosing F) {i j : ι} (hij : i ≠ j) {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c))
    (hi : DecisiveOver F i a b) (hj : DecisiveOver F j c d) : False := by
  by_cases hac : a = c
  · subst hac
    exact sen_shared hP hC hij hab hcd (fun h => hne.1 ⟨rfl, h⟩) hi hj
  by_cases had : a = d
  · subst had
    exact sen_shared hP hC hij hab hcd.symm (fun h => hne.2 ⟨rfl, h⟩) hi hj.symm
  by_cases hbc : b = c
  · subst hbc
    exact sen_shared hP hC hij hab.symm hcd had hi.symm hj
  by_cases hbd : b = d
  · subst hbd
    exact sen_shared hP hC hij hab.symm hcd.symm hac hi.symm hj.symm
  exact sen_disjoint hP hC hij hab hac had hbc hbd hcd hi hj

theorem spheres_pareto_optimal {A B : Type*} {v₁ : A → ℝ} {v₂ : B → ℝ} {a₀ : A} {b₀ : B}
    (ha : ∀ a, v₁ a ≤ v₁ a₀) (hb : ∀ b, v₂ b ≤ v₂ b₀) (p : A × B) :
    ¬ ((v₁ a₀ ≤ v₁ p.1 ∧ v₂ b₀ ≤ v₂ p.2) ∧ (v₁ a₀ < v₁ p.1 ∨ v₂ b₀ < v₂ p.2)) := by
  rintro ⟨-, h | h⟩
  · exact absurd (ha p.1) (not_le.2 h)
  · exact absurd (hb p.2) (not_le.2 h)

theorem veil_escapes_sen {W : World} (C : Contract W) :
    (∀ l, ¬ C.Superior l l) ∧
      (∀ l₁ l₂ l₃ : C.Law, C.Superior l₁ l₂ → C.Superior l₂ l₃ → C.Superior l₁ l₃) ∧
      (∀ l l' : C.Law, C.ParetoBetter l l' → C.Superior l l') ∧
      (C.feasible.Finite → C.feasible.Nonempty → ∃ l, C.Justified l) :=
  ⟨Contract.superior_irrefl, fun _ _ _ h₁ h₂ => Contract.superior_trans h₁ h₂,
    fun _ _ h => Contract.superior_of_paretoBetter h, Contract.exists_justified⟩

end Sen

namespace Models

open Worlds.OneBad (mk mk_value mk_pBad mk_mass mk_badMinority)
open Worlds (card_humans)

theorem mk_honest {n : ℕ} {hn : 2 ≤ n} {L : Type} {σ : L → Fin n → Fin n → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (o : Fin n) (hon : Fin n → ℝ) : honestTotal (mk n hn L σ hσ) o hon = ∑ s : Fin n, if o = s then 0 else hon s := by
  rw [honestTotal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : o = s <;> simp [h, Worlds.oneBad]

noncomputable def σT (A : ℝ) (l : Bool) (s b : Fin 4) : ℝ :=
  if l = false ∧ s = 1 ∧ (b = 2 ∨ b = 3) then 3
  else if l = true ∧ s = 1 ∧ b = 1 then 3
  else if l = true ∧ s = 0 ∧ b = 1 then A else 0

theorem σT_nonneg {A : ℝ} (hA : 0 ≤ A) (l : Bool) (s b : Fin 4) : 0 ≤ σT A l s b := by
  unfold σT; split_ifs <;> linarith

noncomputable abbrev tM (A : ℝ) (hA : 0 ≤ A) : Contract (Worlds.humans 4) := mk 4 (by norm_num) Bool (σT A) (σT_nonneg hA)

noncomputable def honT (s : Fin 4) : ℝ := if s = 1 then 3 else 0

theorem tE (A : ℝ) (hA : 0 ≤ A) : Exception (tM A hA) true false 0 univ A honT where
  official := trivial
  outside _ b hb := absurd (Finset.mem_univ b) hb
  bad_net s hs := by
    have h0 : (0 : Fin 4) = s := hs
    subst h0
    show ∑ b : Fin 4, (1 : ℝ) * (-σT A true 0 b - -σT A false 0 b) = -A
    simp [σT]
  good_net s hs := by
    have h0 : ¬ (0 : Fin 4) = s := hs
    show ∑ b : Fin 4, (1 : ℝ) * (-σT A true s b - -σT A false s b) = honT s
    fin_cases s
    · exact absurd rfl h0
    all_goals norm_num [σT, honT, Fin.sum_univ_four]

theorem tM_honest (A : ℝ) (hA : 0 ≤ A) : honestTotal (tM A hA) 0 honT = 3 := by
  rw [mk_honest]
  norm_num [Fin.sum_univ_four, honT]

theorem tBanded4 : Banded (tM 4 (by norm_num)) true false (-3) 0 := by
  intro s b
  show (-σT 4 true s b < -σT 4 false s b → -σT 4 true s b ≤ -3 ∧ -σT 4 false s b ≤ 0) ∧
    (-σT 4 false s b < -σT 4 true s b → -3 ≤ -σT 4 false s b ∧ 0 ≤ -σT 4 true s b)
  fin_cases s <;> fin_cases b <;> norm_num [σT]

theorem abuse_rule_superior : (tM 4 (by norm_num)).Superior false true := by
  refine torture_rule_superior (tE 4 (by norm_num)) tBanded4 (by norm_num) (q := 1 / 3) (e := 0) (S := 6) (D := 3)
    ?_ (by norm_num [useGain]) (by norm_num) ?_
  · rw [tM_honest, mk_pBad, mk_mass]; norm_num [useGain]
  · rw [mk_pBad, mk_mass]; norm_num [tortureBound, useGain]

theorem abuse_model : ¬ (tM 4 (by norm_num)).Justified true ∧ BadMinority (tM 4 (by norm_num)) :=
  ⟨fun hj => hj.2 false (Set.mem_univ _) abuse_rule_superior, mk_badMinority (by norm_num) (by norm_num)⟩

theorem tBanded1 : Banded (tM 1 (by norm_num)) false true (-3) 0 := by
  intro s b
  show (-σT 1 false s b < -σT 1 true s b → -σT 1 false s b ≤ -3 ∧ -σT 1 true s b ≤ 0) ∧
    (-σT 1 true s b < -σT 1 false s b → -3 ≤ -σT 1 true s b ∧ 0 ≤ -σT 1 false s b)
  fin_cases s <;> fin_cases b <;> norm_num [σT]

theorem bomb_model : (tM 1 (by norm_num)).Superior true false ∧ ¬ (tM 1 (by norm_num)).Justified false ∧
    BadMinority (tM 1 (by norm_num)) ∧
    ¬ tortureBound (1 / 3) 0 6 3 1 < Contract.pBad (tM 1 (by norm_num)) 0 / Contract.mass (tM 1 (by norm_num)) := by
  have hsup : (tM 1 (by norm_num)).Superior true false :=
    superior_of_banded tBanded1 (by norm_num) ((tE 1 (by norm_num)).netGain_eq.mono fun T hT => by
      rw [netGain_swap, hT, tM_honest, mk_pBad]; norm_num)
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, mk_badMinority (by norm_num) (by norm_num), ?_⟩
  rw [mk_pBad, mk_mass]
  norm_num [tortureBound, useGain]

theorem rank_models :
    (tM 1 (by norm_num)).JustifiedWithin {l | l = false} false ∧ ¬ (tM 1 (by norm_num)).Justified false ∧
      ∀ l, (tM 4 (by norm_num)).JustifiedWithin {l | l = false} l ↔
        (tM 4 (by norm_num)).Justified l ∧ l = false := by
  refine ⟨⟨Set.mem_univ _, rfl, fun l' _ hl' => ?_⟩, bomb_model.2.1, fun l => ?_⟩
  · have e : l' = false := hl'
    rw [e]
    exact Contract.superior_irrefl _
  · refine justifiedWithin_iff_of_dominated fun l' _ hl' => ⟨false, Set.mem_univ _, rfl, ?_⟩
    have e : l' = true := by
      rcases l' with _ | _
      · exact absurd rfl hl'
      · rfl
    rw [e]
    exact abuse_rule_superior

noncomputable def σSh (l : Bool) (s b : Fin 4) : ℝ :=
  if l = false ∧ s = 1 ∧ b = 2 then 3
  else if l = true ∧ s = 1 ∧ b = 1 then 1
  else if l = true ∧ s = 0 ∧ b ≠ 0 then 1 else 0

theorem σSh_nonneg (l : Bool) (s b : Fin 4) : 0 ≤ σSh l s b := by
  unfold σSh; split_ifs <;> norm_num

noncomputable abbrev shM : Contract (Worlds.humans 4) := mk 4 (by norm_num) Bool σSh σSh_nonneg

noncomputable def honSh (s : Fin 4) : ℝ := if s = 1 then 2 else 0

theorem shE : Exception shM true false 0 univ 3 honSh where
  official := trivial
  outside _ b hb := absurd (Finset.mem_univ b) hb
  bad_net s hs := by
    have h0 : (0 : Fin 4) = s := hs
    subst h0
    show ∑ b : Fin 4, (1 : ℝ) * (-σSh true 0 b - -σSh false 0 b) = -3
    simp [σSh, Fin.sum_univ_four]
    norm_num
  good_net s hs := by
    have h0 : ¬ (0 : Fin 4) = s := hs
    show ∑ b : Fin 4, (1 : ℝ) * (-σSh true s b - -σSh false s b) = honSh s
    fin_cases s
    · exact absurd rfl h0
    all_goals norm_num [σSh, honSh, Fin.sum_univ_four]

theorem shallow_model :
    (∀ᶠ T in atTop, shM.value T id true < shM.value T id false) ∧ shM.Justified true ∧
      ¬ ∃ lo hi, lo < hi ∧ Banded shM true false lo hi := by
  have hmin : ∀ T, shM.value T (fun x => min x (-2)) false < shM.value T (fun x => min x (-2)) true := by
    intro T
    rw [mk_value, mk_value]
    simp [σSh, Fin.sum_univ_four]
    norm_num
  refine ⟨shE.util_iff.2 ?_, ⟨Set.mem_univ _, fun l _ => ?_⟩, ?_⟩
  · rw [mk_pBad]
    rw [mk_honest]
    norm_num [Fin.sum_univ_four, honSh]
  · rcases l with _ | _
    · exact Contract.not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin)
    · exact Contract.superior_irrefl _
  · rintro ⟨lo, hi, -, hB⟩
    have h1 := ((hB 1 1).1 (by show -σSh true 1 1 < -σSh false 1 1; norm_num [σSh])).1
    have h2 := ((hB 1 2).2 (by show -σSh false 1 2 < -σSh true 1 2; norm_num [σSh])).1
    have e1 : shM.welfare true 1 1 = -1 := by show -σSh true 1 1 = -1; norm_num [σSh]
    have e2 : shM.welfare false 1 2 = -3 := by show -σSh false 1 2 = -3; norm_num [σSh]
    linarith

noncomputable def σAfter (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l = false ∧ b = 0 then 1 else 0

noncomputable def σPrior (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if b = 0 then (if l then 2 else 1) else 0

theorem σAfter_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σAfter l s b := by unfold σAfter; split_ifs <;> norm_num

theorem σPrior_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σPrior l s b := by unfold σPrior; split_ifs <;> norm_num

noncomputable abbrev afterM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σAfter σAfter_nonneg

noncomputable abbrev priorM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σPrior σPrior_nonneg

theorem after_endorses_alteration : afterM.Superior true false ∧ ¬ afterM.Justified false := by
  have hP : afterM.ParetoBetter true false := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · show -σAfter false s b ≤ -σAfter true s b
      by_cases hb : b = 0 <;> norm_num [σAfter, hb]
    · show -σAfter false 0 0 < -σAfter true 0 0
      norm_num [σAfter]
  exact ⟨Contract.superior_of_paretoBetter hP, fun hj => hj.2 true (Set.mem_univ _)
    (Contract.superior_of_paretoBetter hP)⟩

def alteredM (l : Bool) (_ : Fin 3) (b : Fin 3) : Prop := l = true ∧ b = 0

noncomputable def priorV : ValuesJudged priorM (fun _ _ => True) alteredM where
  after l s b := -σAfter l s b
  prior l s b := -σPrior l s b
  welfare_unaltered l s b h := by
    show -σPrior l s b = -σAfter l s b
    unfold σPrior σAfter
    cases l <;> by_cases hb : b = 0 <;> simp_all [alteredM]
  welfare_altered _ _ _ _ _ := rfl

theorem prior_rejects_alteration :
    priorV.after true 0 0 > priorV.after false 0 0 ∧ ¬ priorM.Justified true ∧ priorM.Justified false := by
  refine ⟨by show -σAfter true 0 0 > -σAfter false 0 0; norm_num [σAfter], ?_, ?_⟩
  · refine alteration_rejected priorV (k := 1) (b := 0) trivial (Set.mem_univ false) (fun s => ?_)
      (fun s _ => ⟨⟨rfl, rfl⟩, fun h => Bool.false_ne_true h.1, trivial, ?_⟩) (fun s c hc => ?_)
    · show -σPrior true s 0 ≤ -σPrior false s 0
      norm_num [σPrior]
    · show -σPrior true s 0 < -σAfter false s 0
      norm_num [σPrior, σAfter]
    · show -σPrior true s c ≤ -σPrior false s c
      simp [σPrior, hc]
  · refine ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => ?_⟩
    show -σPrior l s b ≤ -σPrior false s b
    by_cases hb : b = 0 <;> cases l <;> norm_num [σPrior, hb]

noncomputable def σL (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then 1 else if b = 0 then 3 else 0

theorem σL_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σL l s b := by unfold σL; split_ifs <;> norm_num

noncomputable abbrev labM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σL σL_nonneg

theorem labour_model : labM.Superior true false ∧ BadMinority labM := by
  have : Nonempty labM.State := ⟨(0 : Fin 3)⟩
  refine ⟨forced_labour_rejected (G := (univ : Finset (Fin 3))) (D := {0}) (V := {0}) (w0 := 1) (base := fun _ => 0)
    (c := fun _ => 3) (fun _ _ => rfl) (Finset.subset_univ _) Finset.univ_nonempty (fun s b _ => ?_)
    (fun s b _ => ?_) le_rfl (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, by simp, by norm_num [card_humans]⟩,
    mk_badMinority (by norm_num) (by norm_num)⟩
  · simp [σL]
  · norm_num [σL, card_humans]

noncomputable def σLN (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then 2 else if b = 0 then 3 else 0

theorem σLN_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σLN l s b := by unfold σLN; split_ifs <;> norm_num

noncomputable abbrev labNM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σLN σLN_nonneg

theorem labour_needed : labNM.Justified false := by
  refine ⟨Set.mem_univ _, fun l _ => ?_⟩
  rcases l with _ | _
  · exact Contract.superior_irrefl _
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
    rw [mk_value, mk_value]
    norm_num [σLN]

noncomputable def σE (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then (if b = 0 then 1 / 2 else 3 / 2) else 1

theorem σE_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σE l s b := by unfold σE; split_ifs <;> norm_num

noncomputable abbrev estM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σE σE_nonneg

theorem establishment_model : ¬ estM.Justified true ∧ BadMinority estM := by
  refine ⟨establishment_rejected (G := univ) (u := -1) (lN := false) (Set.mem_univ _) (fun s b _ => ?_)
    (fun _ b hb => absurd (Finset.mem_univ b) hb) ⟨0, 1, ?_⟩ (fun s => ?_),
    mk_badMinority (by norm_num) (by norm_num)⟩
  · show -σE false s b = -1
    simp [σE]
  · show -σE true 0 1 < -σE false 0 1
    norm_num [σE]
  · show ∑ b : Fin 3, (1 : ℝ) * (-σE true s b - -σE false s b) ≤ 0
    simp [σE, Fin.sum_univ_three]
    norm_num

noncomputable def σF (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = 0 ∧ s = 0 then 1 else 0) else (if b = 0 then 1 else 0)

theorem σF_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σF l s b := by unfold σF; split_ifs <;> norm_num

noncomputable abbrev forfM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σF σF_nonneg

theorem forfeiture_model : ConductSuffices forfM false true 0 ∧ ¬ forfM.Justified false ∧ BadMinority forfM := by
  have hK : ConductSuffices forfM false true 0 := by
    refine ⟨trivial, fun s c hc => ?_, fun s => ?_, fun s hs => ?_⟩
    · show -σF false s c ≤ -σF true s c
      simp [σF, hc]
    · show -σF false s 0 ≤ -σF true s 0
      by_cases hs : s = 0 <;> norm_num [σF, hs]
    · have h0 : ¬ (0 : Fin 3) = s := hs
      show -σF false s 0 < -σF true s 0
      have : ¬ s = 0 := fun h => h0 h.symm
      simp [σF, this]
  exact ⟨hK, forfeiture_rejected hK (Set.mem_univ _), mk_badMinority (by norm_num) (by norm_num)⟩

noncomputable def σFN (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if s = 0 ∧ b = 0 then 1 else if s = 0 ∧ b = 1 then 3 else 0) else (if b = 0 then 1 else 0)

theorem σFN_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σFN l s b := by unfold σFN; split_ifs <;> norm_num

noncomputable abbrev forfNM : Contract (Worlds.humans 3) := mk 3 (by norm_num) Bool σFN σFN_nonneg

theorem forfeiture_needed : forfNM.Justified false ∧ ¬ ConductSuffices forfNM false true 0 := by
  refine ⟨⟨Set.mem_univ _, fun l _ => ?_⟩, fun h => ?_⟩
  · rcases l with _ | _
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mk_value, mk_value]
      simp [σFN, Fin.sum_univ_three]
  · have := h.others 0 1 (by decide)
    have e : -σFN false 0 1 ≤ -σFN true 0 1 := this
    norm_num [σFN] at e

noncomputable def σR (l : Bool) (s : Fin 4) (b : Lineages.M.B) : ℝ := if l = false ∧ s = 0 ∧ b = 3 then 1 else 0

theorem σR_nonneg (l : Bool) (s : Fin 4) (b : Lineages.M.B) : 0 ≤ σR l s b := by unfold σR; split_ifs <;> norm_num

noncomputable abbrev runsM : Contract Lineages.M.world := Lineages.M.con Bool σR σR_nonneg fun _ _ => True

theorem substrate_model : Lineages.M.world.substrate 3 = .cyber ∧ RunsOn runsM false true 0 3 (fun s => s = 0) ∧
    ¬ runsM.Justified false ∧ BadMinority runsM := by
  have hR : RunsOn runsM false true 0 3 (fun s => s = 0) := by
    refine ⟨trivial, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s c hc => ?_⟩
    · have h : Lineages.M.linM 0 = s := hs
      rw [← h]; rfl
    · subst hs
      show -σR false 0 3 < -σR true 0 3
      norm_num [σR]
    · show -σR false s 3 ≤ -σR true s 3
      by_cases hs : s = 0 <;> norm_num [σR, hs]
    · show -σR false s c ≤ -σR true s c
      simp [σR, hc]
  exact ⟨rfl, hR, substrate_damage_rejected hR (Set.mem_univ _), Lineages.M.badMinority _ _ _ _⟩

@[deprecated (since := "2026-12-11")] alias mk := Worlds.OneBad.mk
@[deprecated (since := "2026-12-11")] alias mk_value := Worlds.OneBad.mk_value
@[deprecated (since := "2026-12-11")] alias mk_pBad := Worlds.OneBad.mk_pBad
@[deprecated (since := "2026-12-11")] alias mk_mass := Worlds.OneBad.mk_mass
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Worlds.OneBad.mk_badMinority
@[deprecated (since := "2026-12-11")] alias card_humans := Worlds.card_humans

end Models

@[deprecated (since := "2026-12-11")] alias secant_anti := Contract.secant_anti
@[deprecated (since := "2026-12-11")] alias slope_swap := Contract.slope_swap
@[deprecated (since := "2026-12-11")] alias chordSlope := Contract.chordSlope
@[deprecated (since := "2026-12-11")] alias chordSlope_nonneg := Contract.chordSlope_nonneg
@[deprecated (since := "2026-12-11")] alias chord_le_loss := Contract.chord_le_loss
@[deprecated (since := "2026-12-11")] alias gain_le_chord := Contract.gain_le_chord
@[deprecated (since := "2026-12-11")] alias Banded := Contract.Banded
@[deprecated (since := "2026-12-11")] alias banded_step := Contract.banded_step
@[deprecated (since := "2026-12-11")] alias value_sub_le_of_banded := Contract.value_sub_le_of_banded
@[deprecated (since := "2026-12-11")] alias prefers_of_banded := Contract.prefers_of_banded
@[deprecated (since := "2026-12-11")] alias superior_of_banded := Contract.superior_of_banded
@[deprecated (since := "2026-12-11")] alias not_justified_of_banded := Contract.not_justified_of_banded
@[deprecated (since := "2026-12-11")] alias netGain_swap := Contract.netGain_swap
@[deprecated (since := "2026-12-11")] alias netGain_eq_group := Contract.netGain_eq_group
@[deprecated (since := "2026-12-11")] alias mass_pos_of_actor := Contract.mass_pos_of_actor
@[deprecated (since := "2026-12-11")] alias pBad_le_mass := Contract.pBad_le_mass
@[deprecated (since := "2026-12-11")] alias justifiedWithin_iff_of_dominated := Contract.justifiedWithin_iff_of_dominated

end Lex.PersonalRights

namespace Lex.PersonalRights

@[deprecated (since := "2026-12-11")] alias Exception := Contract.Exception
@[deprecated (since := "2026-12-11")] alias honestTotal := Contract.honestTotal
@[deprecated (since := "2026-12-11")] alias Exception.netGain_eq := Contract.Exception.netGain_eq
@[deprecated (since := "2026-12-11")] alias Exception.util_iff := Contract.Exception.util_iff
@[deprecated (since := "2026-12-11")] alias Exception.rule_superior := Contract.Exception.rule_superior
@[deprecated (since := "2026-12-11")] alias Exception.not_justified := Contract.Exception.not_justified
@[deprecated (since := "2026-12-11")] alias honestTotal_le := Contract.honestTotal_le
@[deprecated (since := "2026-12-11")] alias above_bound := Contract.above_bound
@[deprecated (since := "2026-12-11")] alias Exception.rule_superior_above_bound := Contract.Exception.rule_superior_above_bound
@[deprecated (since := "2026-12-11")] alias Exception.rule_superior_of_useless := Contract.Exception.rule_superior_of_useless
@[deprecated (since := "2026-12-11")] alias bound_lt_half_iff := Contract.bound_lt_half_iff

end Lex.PersonalRights
