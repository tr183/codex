import Lex.PairModels

namespace Lex.MenuModels

open Contract MinCascade

variable {W : World} {C : Contract W}

def Outdoes (s f r fl : C.Law → Prop) (a b : C.Law) : Prop :=
  ((s a → s b) ∧ (f a → f b) ∧ (r a → r b) ∧ (fl a → fl b)) ∧
    ((s b ∧ ¬ s a) ∨ (f b ∧ ¬ f a) ∨ (r b ∧ ¬ r a) ∨ (fl b ∧ ¬ fl a))

section Menu

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem od_eq_of_results (s f r fl : C.Law → Prop)
    (hs : ∀ l ∈ S, (SufferingTest C A S l ↔ s l)) (hf : ∀ l ∈ S, (WeighedFreedomStrict C compt lift l ↔ f l))
    (hr : ∀ l ∈ S, (RightsTest C l ↔ r l)) (hfl : ∀ l ∈ S, (Floor C t l ↔ fl l)) :
    OrderOfDecision C A S compt lift t = {a | a ∈ S ∧ ∀ b ∈ S, ¬ Outdoes s f r fl a b} := by
  have key : ∀ a ∈ S, ∀ b ∈ S, (Dom (odTests C A S compt lift t) a b ↔ Outdoes s f r fl a b) := by
    intro a ha b hb
    unfold Dom Outdoes
    rw [← hs a ha, ← hs b hb, ← hf a ha, ← hf b hb, ← hr a ha, ← hr b hb, ← hfl a ha, ← hfl b hb]
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left]
  ext a
  simp only [OrderOfDecision, undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun b hb hd => h b hb ((key a ha b hb).2 hd)⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun b hb hd => h b hb ((key a ha b hb).1 hd)⟩

theorem od_floor_congr {t' : ℝ} (h : ∀ l ∈ S, (Floor C t l ↔ Floor C t' l)) :
    OrderOfDecision C A S compt lift t = OrderOfDecision C A S compt lift t' := by
  rw [od_eq_of_results (SufferingTest C A S) (WeighedFreedomStrict C compt lift) (RightsTest C) (Floor C t)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl),
    od_eq_of_results (t := t') (SufferingTest C A S) (WeighedFreedomStrict C compt lift) (RightsTest C) (Floor C t)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun l hl => (h l hl).symm)]

theorem od_regions (m : C.Law → ℝ) (hm : ∀ l ∈ S, ∀ t : ℝ, (Floor C t l ↔ t ≤ m l)) {t' : ℝ}
    (h : ∀ l ∈ S, (t ≤ m l ↔ t' ≤ m l)) :
    OrderOfDecision C A S compt lift t = OrderOfDecision C A S compt lift t' :=
  od_floor_congr fun l hl => by rw [hm l hl t, hm l hl t']; exact h l hl

theorem od_floor_idle (h : ∀ a ∈ S, ∀ b ∈ S, (Floor C t a ↔ Floor C t b)) :
    OrderOfDecision C A S compt lift t =
      undom [SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C] S := by
  unfold OrderOfDecision odTests
  rw [undom_congr (Qs := [Floor C t, SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C])
    (fun P => by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto) S]
  exact undom_cons_const _ _ h

theorem od_of_top {l₀ : C.Law} (h₀ : l₀ ∈ S) (hall : ∀ P ∈ odTests C A S compt lift t, P l₀) :
    OrderOfDecision C A S compt lift t = {a | a ∈ S ∧ ∀ P ∈ odTests C A S compt lift t, P a} := by
  ext a
  simp only [OrderOfDecision, undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, fun P hP => ?_⟩
    by_contra hPa
    exact hn l₀ h₀ ⟨fun Q hQ _ => hall Q hQ, P, hP, hall P hP, hPa⟩
  · rintro ⟨ha, hP⟩
    exact ⟨ha, fun b _ ⟨_, P, hPm, _, hPa⟩ => hPa (hP P hPm)⟩

theorem menu_floor_only (hs : ∀ a ∈ S, ∀ b ∈ S, (SufferingTest C A S a ↔ SufferingTest C A S b))
    (hf : ∀ a ∈ S, ∀ b ∈ S, (WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b))
    (hr : ∀ a ∈ S, ∀ b ∈ S, (RightsTest C a ↔ RightsTest C b)) :
    OrderOfDecision C A S compt lift t = step S (Floor C t) := by
  unfold OrderOfDecision odTests
  refine undom_eq_step_of_single [SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C]
    (Floor C t) fun P hP => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hs
  · exact hf
  · exact hr

theorem suff_const (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b) {l : C.Law} (hl : l ∈ S) : SufferingTest C A S l :=
  OrderOnSplits.sufferingTest_of_negS_eq C A fun l' hl' => hs l' hl' l hl

theorem menu_floor_only_of (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b) (hfree : ∀ l ∈ S, ∀ x y, C.free l x y)
    (hh : ∀ a ∈ S, ∀ b ∈ S, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A S compt lift t = step S (Floor C t) :=
  menu_floor_only (fun _ ha _ hb => iff_of_true (suff_const hs ha) (suff_const hs hb))
    (fun a ha b hb => iff_of_true (PairModels.freedom_free compt lift (hfree a ha))
      (PairModels.freedom_free compt lift (hfree b hb)))
    (fun a ha b hb => PairModels.rights_iff_of_same (hh a ha b hb) (hp a ha b hb))

theorem menu_twins (hw : ∀ a ∈ S, ∀ b ∈ S, C.welfare a = C.welfare b) (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b)
    (hfree : ∀ l ∈ S, ∀ x y, C.free l x y) (hh : ∀ a ∈ S, ∀ b ∈ S, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A S compt lift t = S := by
  rw [menu_floor_only_of hs hfree hh hp]
  ext l
  simp only [step, Set.mem_ofPred_eq]
  refine ⟨fun h => h.1, fun hl => ⟨hl, ?_⟩⟩
  by_cases h : ∃ l' ∈ S, Floor C t l'
  · obtain ⟨l', hl', hf⟩ := h
    exact Or.inl fun s x => by rw [hw l hl l' hl']; exact hf s x
  · exact Or.inr fun l' hl' hf => h ⟨l', hl', hf⟩

theorem menu_twins_curb (hw : ∀ a ∈ S, ∀ b ∈ S, C.welfare a = C.welfare b)
    (hs : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b) (hfr : ∀ a ∈ S, ∀ b ∈ S, ∀ p x, C.free a p x ↔ C.free b p x)
    (hlw : ∀ a ∈ S, ∀ b ∈ S, ∀ p x, C.welfare (lift a p x) = C.welfare (lift b p x))
    (hlf : ∀ a ∈ S, ∀ b ∈ S, ∀ p x, lift a p x ∈ C.feasible ↔ lift b p x ∈ C.feasible)
    (hh : ∀ a ∈ S, ∀ b ∈ S, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A S compt lift t = S := by
  have hf : ∀ a ∈ S, ∀ b ∈ S,
      (WeighedFreedomStrict C compt lift a → WeighedFreedomStrict C compt lift b) := by
    intro a ha b hb h p x hx hfe
    have hj : judged C compt b (lift b p x) p = judged C compt a (lift a p x) p := by
      unfold judged; rw [hw a ha b hb, hlw a ha b hb p x]
    have hv : ∀ T, C.value T id b = C.value T id a := fun T => by
      rw [PairModels.value_eq_valueP, PairModels.value_eq_valueP, hw a ha b hb]
    rw [hj]
    simp only [hv]
    exact h p x (fun h' => hx ((hfr a ha b hb p x).1 h')) ((hlf a ha b hb p x).2 hfe)
  refine PermitOD.orderOfDecision_eq_of_tie C A S compt lift t fun P hP a ha b hb => ?_
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact iff_of_true (suff_const hs ha) (suff_const hs hb)
  · exact ⟨hf a ha b hb, hf b hb a ha⟩
  · exact PairModels.rights_iff_of_same (hh a ha b hb) (hp a ha b hb)
  · unfold Floor; rw [hw a ha b hb]

theorem menu_money_above {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}
    (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ a ∈ S, ∀ b ∈ S, ∀ s x, d a s x = d b s x)
    (hg : ∀ a ∈ S, ∀ b ∈ S, ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x))
    (hfree : ∀ l ∈ S, ∀ x y, C.free l x y) (hh : ∀ a ∈ S, ∀ b ∈ S, ∀ x r, C.holds a x r ↔ C.holds b x r)
    (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ s dm x, C.power a s dm (.inl x) = C.power b s dm (.inl x)) :
    OrderOfDecision C A S compt lift t = step S (Floor C t) :=
  menu_floor_only_of (fun a ha b hb => PairModels.dep_negS_eq hD (hd a ha b hb) (hg a ha b hb)) hfree hh hp

theorem menu_freer {b : C.Law} (hb : b ∈ S) (hfb : ∀ x y, C.free b x y)
    (hcurb : ∀ a ∈ S, a ≠ b → ∃ p x, ¬ C.free a p x ∧ lift a p x = b)
    (hfeas : b ∈ C.feasible) (hu : ∀ a ∈ S, ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b)
    (hs : ∀ a ∈ S, ∀ c ∈ S, negS C a = negS C c) (hR : ∀ a ∈ S, ∀ c ∈ S, (RightsTest C a ↔ RightsTest C c)) :
    OrderOfDecision C A S compt lift t = {a | a ∈ S ∧ (a = b ∨ (Floor C t a ∧ ¬ Floor C t b))} := by
  have hfr : ∀ a ∈ S, (WeighedFreedomStrict C compt lift a ↔ a = b) := by
    intro a ha
    constructor
    · intro h
      by_contra hne
      obtain ⟨p, x, hx, hl⟩ := hcurb a ha hne
      exact PairModels.freedom_fail hx hl hfeas (hu a ha) h
    · rintro rfl; exact PairModels.freedom_free compt lift hfb
  rw [od_eq_of_results (fun _ => True) (· = b) (fun _ => RightsTest C b) (Floor C t)
    (fun l hl => iff_of_true (suff_const hs hl) trivial) hfr (fun l hl => hR l hl b hb) (fun _ _ => Iff.rfl)]
  ext a
  simp only [Set.mem_ofPred_eq]
  unfold Outdoes
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      by_cases hfa : Floor C t a
      · refine ⟨hfa, fun hfb' => ?_⟩
        exact hn b hb ⟨⟨fun _ => trivial, fun h => absurd h hab, id, fun _ => hfb'⟩,
          Or.inr (Or.inl ⟨rfl, hab⟩)⟩
      · exact absurd (hn b hb) (not_not.2 ⟨⟨fun _ => trivial, fun h => absurd h hab, id, fun h => absurd h hfa⟩,
          Or.inr (Or.inl ⟨rfl, hab⟩)⟩)
  · rintro ⟨ha, hab | ⟨hfa, hnb⟩⟩
    · refine ⟨ha, fun c _ ⟨⟨_, hf, _, _⟩, hd⟩ => ?_⟩
      have hca : c = b := hf hab
      rw [hca, ← hab] at hd
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
    · refine ⟨ha, fun c _ ⟨⟨_, _, _, hfl⟩, hd⟩ => ?_⟩
      rcases hd with ⟨h1, h2⟩ | ⟨hcb, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact h2 h1
      · rw [hcb] at hfl; exact hnb (hfl hfa)
      · exact h2 h1
      · exact h2 hfa

end Menu

section Suffering

variable {S : Set C.Law}

theorem suff_iff_least
    (hcmp : ∀ l ∈ S, ∀ l' ∈ S,
      (∀ s x, C.suffering l s x ≤ C.suffering l' s x) ∨ (∀ s x, C.suffering l' s x ≤ C.suffering l s x))
    (hx : ∀ l ∈ S, ∀ l' ∈ S, (∀ s x, C.suffering l' s x ≤ C.suffering l s x) →
      (∃ s x, C.suffering l' s x < C.suffering l s x) → ¬ PrefersP C (C.welfare l) (C.welfare l'))
    {l : C.Law} (hl : l ∈ S) :
    SufferingTest C id S l ↔ ∀ l' ∈ S, ∀ s x, C.suffering l s x ≤ C.suffering l' s x := by
  constructor
  · intro h l' hl' s x
    by_contra hc
    have hlt := not_le.1 hc
    rcases hcmp l hl l' hl' with h1 | h1
    · exact hc (h1 s x)
    · exact PairModels.suff_fail hl' h1 ⟨s, x, hlt⟩ (hx l hl l' hl' h1 ⟨s, x, hlt⟩) h
  · exact PairModels.suff_pass

end Suffering

section Harm

variable {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ} {a b : C.Law}

theorem harm_le (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x ≤ d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) : ∀ s x, C.suffering a s x ≤ C.suffering b s x :=
  hD.suffering_le (l := b) (l' := a) hd hsafe

theorem harm_lt (hD : Step1Goods.Deprivation C g d σ θ)
    (h : ∃ s x, d a s x < d b s x ∧ σ (g a s x) ≤ σ (g b s x)) :
    ∃ s x, C.suffering a s x < C.suffering b s x := by
  obtain ⟨s, x, h1, h2⟩ := h
  exact ⟨s, x, by rw [hD.split, hD.split]; linarith⟩

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem harm_plain (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x ≤ d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x)
    (hstrict : ∃ s x, d a s x < d b s x ∧ σ (g a s x) ≤ σ (g b s x))
    (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b}) :=
  PairModels.plain_less hfa hR (harm_le hD hd hsafe) (harm_lt hD hstrict) hx

theorem harm_curb (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d b s x ≤ d a s x)
    (hsafe : ∀ s x, g b s x < g a s x → θ ≤ g b s x)
    (hstrict : ∃ s x, d b s x < d a s x ∧ σ (g b s x) ≤ σ (g a s x))
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hnx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt lift t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a, b}) :=
  PairModels.curb_harm hfb hR (harm_le hD hd hsafe) (harm_lt hD hstrict) hnx

theorem harm_protect (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x ≤ d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x)
    (hstrict : ∃ s x, d a s x < d b s x ∧ σ (g a s x) ≤ σ (g b s x))
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hl : ∀ p x, ¬ C.free a p x → lift a p x = b) (hf : b ∈ C.feasible)
    {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) :
    ((¬ PrefersP C (C.welfare b) (C.welfare a)) → (∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) →
      OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
    ((∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p) →
      (∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt lift t = {a, b})) :=
  ⟨fun hnx hu => PairModels.curb_protect_conflict hx (hl p x hx) hf hfb (harm_le hD hd hsafe)
      (harm_lt hD hstrict) hnx hu,
    fun hh hu => PairModels.curb_protect_util (fun q y hq _ => hl q y hq) hh hu hR (harm_le hD hd hsafe)
      (harm_lt hD hstrict)⟩

theorem welfare_ge_of_only
    (hG : ∀ s x, C.welfare a s x + C.suffering a s x = C.welfare b s x + C.suffering b s x)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) : ∀ s x, C.welfare b s x ≤ C.welfare a s x := by
  intro s x; linarith [hG s x, hle s x]

theorem floor_of_only
    (hG : ∀ s x, C.welfare a s x + C.suffering a s x = C.welfare b s x + C.suffering b s x)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (t : ℝ) : Floor C t b → Floor C t a :=
  fun h s x => (h s x).trans (welfare_ge_of_only hG hle s x)

theorem value_lt_of_le {w w' : C.State → W.Being → ℝ} (hle : ∀ s b, w' s b ≤ w s b) (hlt : ∃ s b, w' s b < w s b) :
    ∀ᶠ T in Filter.atTop, valueP C T id w' < valueP C T id w := by
  obtain ⟨s, b, hb⟩ := hlt
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  unfold Contract.valueP
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  exact Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le)
    ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (Contract.weight_pos s b)⟩

theorem not_excused_of_only
    (hG : ∀ s x, C.welfare a s x + C.suffering a s x = C.welfare b s x + C.suffering b s x)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x) :
    ¬ PrefersP C (C.welfare b) (C.welfare a) := by
  have hw : ∃ s x, C.welfare b s x < C.welfare a s x := by
    obtain ⟨s, x, h⟩ := hlt; exact ⟨s, x, by linarith [hG s x]⟩
  exact not_prefersP_of_util (value_lt_of_le (welfare_ge_of_only hG hle) hw)

theorem harm_plain_all (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hG : ∀ s x, C.welfare a s x + C.suffering a s x = C.welfare b s x + C.suffering b s x)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x) :
    OrderOfDecision C id {a, b} compt lift t = {a} := by
  refine (PairModels.plain_less hfa hR hle hlt (not_excused_of_only hG hle hlt)).1 ?_
  by_cases h : Floor C t b
  · exact Or.inl (floor_of_only hG hle t h)
  · exact Or.inr h

theorem harm_curb_all (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hG : ∀ s x, C.welfare a s x + C.suffering a s x = C.welfare b s x + C.suffering b s x)
    (hle : ∀ s x, C.suffering b s x ≤ C.suffering a s x) (hlt : ∃ s x, C.suffering b s x < C.suffering a s x) :
    OrderOfDecision C id {a, b} compt lift t = {b} := by
  have hG' : ∀ s x, C.welfare b s x + C.suffering b s x = C.welfare a s x + C.suffering a s x :=
    fun s x => (hG s x).symm
  refine (PairModels.curb_harm hfb hR hle hlt (not_excused_of_only hG' hle hlt)).1 ?_
  by_cases h : Floor C t a
  · exact Or.inl (floor_of_only hG' hle t h)
  · exact Or.inr h

theorem harm_protect_all (hl : ∀ p x, ¬ C.free a p x → lift a p x ∈ C.feasible → lift a p x = b)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p) (hR : RightsTest C a ↔ RightsTest C b)
    (hG : ∀ s x, C.welfare a s x + C.suffering a s x = C.welfare b s x + C.suffering b s x)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x) :
    OrderOfDecision C id {a, b} compt lift t = {a} := by
  have hw : ∃ s x, C.welfare b s x < C.welfare a s x := by
    obtain ⟨s, x, h⟩ := hlt; exact ⟨s, x, by linarith [hG s x]⟩
  have hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a :=
    value_lt_of_le (welfare_ge_of_only hG hle) hw
  refine (PairModels.curb_protect_util hl hh hu hR hle hlt).1 ?_
  by_cases h : Floor C t b
  · exact Or.inl (floor_of_only hG hle t h)
  · exact Or.inr h

theorem menu_least_harm {S : Set C.Law} {l₀ : C.Law} (h₀ : l₀ ∈ S) (hfree : ∀ x y, C.free l₀ x y)
    (hR : ∀ l ∈ S, (RightsTest C l ↔ RightsTest C l₀))
    (hG : ∀ l ∈ S, ∀ s x, C.welfare l₀ s x + C.suffering l₀ s x = C.welfare l s x + C.suffering l s x)
    (hle : ∀ l ∈ S, ∀ s x, C.suffering l₀ s x ≤ C.suffering l s x)
    (hlt : ∀ l ∈ S, l ≠ l₀ → ∃ s x, C.suffering l₀ s x < C.suffering l s x) :
    OrderOfDecision C id S compt lift t = {l₀} := by
  have s0 : SufferingTest C id S l₀ := PairModels.suff_pass hle
  have f0 := PairModels.freedom_free compt lift hfree
  ext l
  simp only [OrderOfDecision, undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hn⟩
    by_contra hne
    refine hn l₀ h₀ ⟨fun P hP hPl => ?_, SufferingTest C id S, (PairModels.mem_odTests C).2 (Or.inl rfl), s0,
      PairModels.suff_fail h₀ (hle l hl) (hlt l hl hne) (not_excused_of_only (hG l hl) (hle l hl) (hlt l hl hne))⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact s0
    · exact f0
    · exact (hR l hl).1 hPl
    · exact floor_of_only (hG l hl) (hle l hl) t hPl
  · rintro rfl
    refine ⟨h₀, fun c hc ⟨_, P, hP, hPc, hPl⟩ => ?_⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact hPl s0
    · exact hPl f0
    · exact hPl ((hR c hc).1 hPc)
    · exact hPl (floor_of_only (hG c hc) (hle c hc) t hPc)

end Harm

end Lex.MenuModels
