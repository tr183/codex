import Lex.PairModels
import Lex.Sustainable
import Lex.CascadeSplitsI
import Lex.CascadeSplitsIII
import Lex.CascadeSplitsIV
import Lex.CascadeSplitsV
import Lex.OrdinalSuffering

namespace Lex.TaxMoneyPairs

open Contract MinCascade

variable {W : World} {C : Contract W}

theorem rights_of_uniform {l : C.Law}
    (h : ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r)) : RightsTest C l :=
  fun r x y cx cy _ => h r x y cx cy

theorem rights_iff_of_uniform {a b : C.Law}
    (ha : ∀ r x y, W.capable x r → W.capable y r → (C.holds a x r ↔ C.holds a y r))
    (hb : ∀ r x y, W.capable x r → W.capable y r → (C.holds b x r ↔ C.holds b y r)) :
    RightsTest C a ↔ RightsTest C b :=
  iff_of_true (rights_of_uniform ha) (rights_of_uniform hb)

theorem sustainable_of_justified_pair (hfin : C.feasible.Finite) {a b : C.Law}
    (hJ : {k | C.Justified k} = {a, b}) {ma mb : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ ma)
    (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hle : ma ≤ mb) : Sustainable.SustainableLevel C mb := by
  have jb : C.Justified b := by
    have : b ∈ {k | C.Justified k} := by rw [hJ]; exact Or.inr rfl
    exact this
  refine ⟨⟨b, jb.1, (hfb mb).2 le_rfl⟩, fun l hl t' hf => ?_⟩
  obtain ⟨k, hk, hfk⟩ := Sustainable.exists_justified_floor hfin ⟨l, hl, hf⟩
  have hk' : k ∈ ({a, b} : Set C.Law) := by rw [← hJ]; exact hk
  rcases hk' with rfl | rfl
  · exact ((hfa t').1 hfk).trans hle
  · exact (hfb t').1 hfk

theorem not_above_of_justified_pair (hfin : C.feasible.Finite) {a b : C.Law}
    (hJ : {k | C.Justified k} = {a, b}) {ma mb : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ ma)
    (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hle : ma ≤ mb) :
    ∀ l ∈ C.feasible, ∀ t, mb < t → ¬ Floor C t l :=
  fun l hl _ ht => Sustainable.SustainableOn.not_above (sustainable_of_justified_pair hfin hJ hfa hfb hle) ht l hl

section Pair

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {a b : C.Law}

theorem od_all_tie {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {t : ℝ}
    (h : ∀ P ∈ odTests C A {a, b} compt lift t, (P a ↔ P b)) :
    OrderOfDecision C A {a, b} compt lift t = {a, b} :=
  PairModels.od_tie h

variable {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}

theorem od_money_above (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) (hfra : ∀ x y, C.free a x y)
    (hfrb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) :
    (ma < mb → OrderOfDecision C id {a, b} compt lift mb = {b}) ∧
      (ma = mb → OrderOfDecision C id {a, b} compt lift mb = {a, b}) := by
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · have hg' : ∀ s x, g b s x = g a s x ∨ (θ ≤ g b s x ∧ θ ≤ g a s x) := fun s x =>
      (hg s x).elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
    have key := (PairModels.money_plain_above (compt := compt) (lift := lift) (t := mb) hD
      (fun s x => (hd s x).symm) hg' hfrb hfra hR.symm).2 ((hfb mb).2 le_rfl)
      (fun h => absurd ((hfa mb).1 h) (not_le.2 hlt))
    rw [Set.pair_comm]; exact key
  · exact (PairModels.money_plain_above (compt := compt) (lift := lift) (t := mb) hD hd hg hfra hfrb hR).1
      (iff_of_true ((hfa mb).2 heq.ge) ((hfb mb).2 le_rfl))

theorem od_money_below (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) (hdep : ∃ s x, σ (g a s x) < σ (g b s x))
    (hfra : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) :
    (mb ≤ ma → OrderOfDecision C id {a, b} compt lift ma = {a}) ∧
      (ma < mb → OrderOfDecision C id {a, b} compt lift mb = {a, b}) := by
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · exact (PairModels.money_plain_below (compt := compt) (lift := lift) (t := ma) hD hd hsafe hdep hfra hR hx).1
      (Or.inl ((hfa ma).2 le_rfl))
  · exact (PairModels.money_plain_below (compt := compt) (lift := lift) (t := mb) hD hd hsafe hdep hfra hR hx).2
      ((hfb mb).2 le_rfl) (fun h => absurd ((hfa mb).1 h) (not_le.2 hlt))

theorem floor_common_low {o : ℝ} {s₀ : C.State} {x₀ : W.Being} (ha0 : C.welfare a s₀ x₀ = o)
    (hb0 : C.welfare b s₀ x₀ = o) (ha : ∀ s x, o ≤ C.welfare a s x) (hb : ∀ s x, o ≤ C.welfare b s x) :
    (∀ t, Floor C t a ↔ t ≤ o) ∧ (∀ t, Floor C t b ↔ t ≤ o) :=
  ⟨fun _ => ⟨fun h => ha0 ▸ h s₀ x₀, fun h s x => h.trans (ha s x)⟩,
    fun _ => ⟨fun h => hb0 ▸ h s₀ x₀, fun h s x => h.trans (hb s x)⟩⟩

theorem floor_tie_common_low {o : ℝ} {s₀ : C.State} {x₀ : W.Being} (ha0 : C.welfare a s₀ x₀ = o)
    (hb0 : C.welfare b s₀ x₀ = o) (ha : ∀ s x, o ≤ C.welfare a s x) (hb : ∀ s x, o ≤ C.welfare b s x) (t : ℝ) :
    Floor C t a ↔ Floor C t b := by
  obtain ⟨h1, h2⟩ := floor_common_low ha0 hb0 ha hb
  rw [h1, h2]

theorem od_money_common_low (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hfra : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b) {o : ℝ} {s₀ : C.State}
    {x₀ : W.Being} (ha0 : C.welfare a s₀ x₀ = o) (hb0 : C.welfare b s₀ x₀ = o)
    (ha : ∀ s x, o ≤ C.welfare a s x) (hb : ∀ s x, o ≤ C.welfare b s x) (t : ℝ) :
    ((∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) → (∀ x y, C.free b x y) →
        OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      ((∀ s x, g a s x < g b s x → θ ≤ g a s x) → (∃ s x, σ (g a s x) < σ (g b s x)) →
        ¬ PrefersP C (C.welfare b) (C.welfare a) → OrderOfDecision C id {a, b} compt lift t = {a}) := by
  have htie := floor_tie_common_low ha0 hb0 ha hb t
  refine ⟨fun hg hfrb => ?_, fun hsafe hdep hx => ?_⟩
  · exact (PairModels.money_plain_above (compt := compt) (lift := lift) (t := t) hD hd hg hfra hfrb hR).1 htie
  · refine (PairModels.money_plain_below (compt := compt) (lift := lift) (t := t) hD hd hsafe hdep hfra hR hx).1 ?_
    by_cases h : Floor C t a
    · exact Or.inl h
    · exact Or.inr fun hb' => h (htie.2 hb')

end Pair

theorem superiorP_asymm {w w' : C.State → W.Being → ℝ} (h : SuperiorP C w w') : ¬ SuperiorP C w' w := by
  rintro ⟨hp, -⟩
  obtain ⟨φ, hφ, hlt⟩ := h.2
  obtain ⟨T, hT1, hT2⟩ := ((hp.apply φ hφ).and hlt).exists
  exact absurd hT1 (not_le.2 hT2)

section Curb

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem curb_exhaustive {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : lift a p x = b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b)
    (hab : ¬ PrefersP C (C.welfare a) (C.welfare b)) (hba : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    (¬ SuperiorP C (negS C a) (negS C b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b})) ∧
    (SuperiorP C (negS C a) (negS C b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) := by
  refine ⟨fun hn => ?_, fun hS => OrdinalSuffering.curb_protect_conflict_sup hx hl hf hfb hS hba hu⟩
  by_cases hS : SuperiorP C (negS C b) (negS C a)
  · exact OrdinalSuffering.curb_harm_sup hfb hR hS hab
  · exact OrdinalSuffering.curb_neither_free hx hl hf hfb hR hn hS hu

end Curb

theorem excise_floor {ι κ : Type*} {g g' : ι → ℝ} {l l' : κ → ℝ} (hg : ∀ i, g i ≤ g' i)
    (hcross : ∀ i j, g' i ≤ l' j) (i₀ : ι) {t : ℝ} (h : (∀ i, t ≤ g i) ∧ (∀ j, t ≤ l j)) :
    (∀ i, t ≤ g' i) ∧ (∀ j, t ≤ l' j) :=
  ⟨fun i => (h.1 i).trans (hg i), fun j => ((h.1 i₀).trans (hg i₀)).trans (hcross i₀ j)⟩

theorem saez_sustainable : Sustainable.SustainableLevel CascadeSplitsIV.cSz (6 / 5) :=
  sustainable_of_justified_pair (Set.toFinite _) (by rw [CascadeSplitsIV.cSz_J, Set.pair_comm])
    CascadeSplitsIV.cSz_floor_credit CascadeSplitsIV.cSz_floor_nit (by norm_num)

theorem a2_sustainable : Sustainable.SustainableLevel CascadeSplitsV.cA2 (5 / 6) :=
  sustainable_of_justified_pair (Set.toFinite _) CascadeSplitsV.a2_J CascadeSplitsV.a2_floor_false CascadeSplitsV.a2_floor_true
    (by norm_num)

theorem support_sustainable : Sustainable.SustainableLevel CopiesPair.Models.supportC (-1) :=
  sustainable_of_justified_pair (Set.toFinite _) (by rw [OrderOnSplits.support_J, Set.pair_comm])
    OrderOnSplits.support_floor0 OrderOnSplits.support_floor1 (by norm_num)

theorem auto_others_below (p : ℝ) (hp : p ≠ 3 / 2) (s : Fin 3) :
    CascadeSplitsI.cA.welfare p s (2 : Worlds.Gen3.B3) < 5 / 6 := by
  show BasicIncome.welA 1 (3 / 2) 1 p 2 < 5 / 6
  rw [BasicIncome.welA_two]
  have := BasicIncome.floor_lt (X := 1) (w := 3 / 2) (q := 1) (p := p) (by norm_num) (by norm_num) (by norm_num) hp
  norm_num at this ⊢
  linarith

theorem auto_sustainable : Sustainable.SustainableLevel CascadeSplitsI.cA (5 / 6) := by
  refine ⟨⟨3 / 2, trivial, (CascadeSplitsI.cA_floor_ubi (5 / 6)).2 le_rfl⟩, fun p _ t' hf => ?_⟩
  by_cases hp : p = 3 / 2
  · subst hp; exact (CascadeSplitsI.cA_floor_ubi t').1 hf
  · exact (hf (0 : Fin 3) (2 : Worlds.Gen3.B3)).trans (auto_others_below p hp 0).le

end Lex.TaxMoneyPairs
