import Lex.VeilRobust
import Lex.Remedies
import Lex.PureMathII
import Lex.CompelledDonation
import Lex.DerivedCivilII
import Lex.ThreeActorsII
import Lex.LongRun
import Lex.Bottlenecks

open Finset Filter

namespace Lex
namespace Leftovers

section Security

theorem min_add_shortfall (A Hd : ℝ) : min Hd A + max 0 (Hd - A) = Hd := by
  rcases le_total Hd A with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

def aidGain (p Hp c A Hd : ℝ) : ℝ := p * Hp - (1 - p) * min Hd A - c

def aidCost (p A Hd : ℝ) : ℝ := (1 - p) * max 0 (Hd - A)

theorem aid_splits (p Hp c A Hd : ℝ) : aidGain p Hp c A Hd - aidCost p A Hd = Remedies.socialNet p Hp Hd c := by
  unfold aidGain aidCost Remedies.socialNet
  have := min_add_shortfall A Hd
  have e : (1 - p) * min Hd A + (1 - p) * max 0 (Hd - A) = (1 - p) * Hd := by rw [← mul_add, this]
  linarith

theorem aid_total {ι : Type*} (s : Finset ι) (w p Hp c A Hd : ι → ℝ) :
    (∑ i ∈ s, w i * aidGain (p i) (Hp i) (c i) (A i) (Hd i)) - ∑ i ∈ s, w i * aidCost (p i) (A i) (Hd i) =
      ∑ i ∈ s, w i * Remedies.socialNet (p i) (Hp i) (Hd i) (c i) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, aid_splits]

theorem screen_iff {p Hp Hd c : ℝ} (h : 0 < Hp + Hd) :
    0 ≤ Remedies.socialNet p Hp Hd c ↔ (Hd + c) / (Hp + Hd) ≤ p := by
  unfold Remedies.socialNet
  rw [div_le_iff₀ h]
  constructor <;> intro h' <;> nlinarith

theorem aid_every_chooser_iff {ι : Type*} (s : Finset ι) (w p Hp c A Hd : ι → ℝ) {c₁ c₂ hi lo δ γ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hγ : 0 < γ) (hord : lo + γ ≤ hi - δ)
    (hfund : c₁ * δ = ∑ i ∈ s, w i * aidCost (p i) (A i) (Hd i))
    (hgain : c₂ * γ = ∑ i ∈ s, w i * aidGain (p i) (Hp i) (c i) (A i) (Hd i)) :
    (∀ φ, Chooser φ → c₁ * φ hi + c₂ * φ lo ≤ c₁ * φ (hi - δ) + c₂ * φ (lo + γ)) ↔
      0 ≤ ∑ i ∈ s, w i * Remedies.socialNet (p i) (Hp i) (Hd i) (c i) := by
  rw [VeilRobust.pd_band_iff hc₁ hc₂ hδ hγ hord]
  have := aid_total s w p Hp c A Hd
  constructor <;> intro h <;> linarith

theorem chooser_min (k : ℝ) : Chooser fun x => min x k :=
  ⟨fun _ _ h => min_le_min h le_rfl, (concaveOn_id convex_univ).inf (concaveOn_const k convex_univ)⟩

theorem aid_split {c₁ c₂ hi lo δ γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 0 < γ) (hord : lo + γ ≤ hi - δ)
    (hlt : c₂ * γ < c₁ * δ) :
    c₁ * (hi - δ) + c₂ * (lo + γ) < c₁ * hi + c₂ * lo ∧
      c₁ * min hi (lo + γ) + c₂ * min lo (lo + γ) < c₁ * min (hi - δ) (lo + γ) + c₂ * min (lo + γ) (lo + γ) := by
  have hδ : 0 ≤ δ := by
    by_contra hneg; push Not at hneg; nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [min_eq_right (show lo + γ ≤ hi by linarith), min_eq_left (show lo ≤ lo + γ by linarith),
    min_eq_right hord, min_self]
  nlinarith

end Security

section Speech

noncomputable def careCost (c π h : ℝ) : ℝ := min c (π * h)

open Classical in

noncomputable def owed (c π h : ℝ) : ℝ := if c < π * h then c else 0

def Published (β V c π h : ℝ) : Prop := owed c π h ≤ β * V

open Classical in

noncomputable def negSoc (β V c π h : ℝ) : ℝ := if Published β V c π h then V - careCost c π h else 0

def amSoc (V π h : ℝ) : ℝ := V - π * h

noncomputable def delta (β V c π h : ℝ) : ℝ := negSoc β V c π h - amSoc V π h

theorem delta_published {β V c π h : ℝ} (hp : Published β V c π h) :
    delta β V c π h = π * h - careCost c π h ∧ 0 ≤ delta β V c π h := by
  have e : delta β V c π h = π * h - careCost c π h := by
    unfold delta negSoc amSoc; rw [if_pos hp]; ring
  exact ⟨e, by rw [e, careCost]; linarith [min_le_right c (π * h)]⟩

theorem delta_chilled {β V c π h : ℝ} (hβV : 0 ≤ β * V) (hp : ¬ Published β V c π h) :
    delta β V c π h = π * h - V ∧ c < π * h ∧ β * V < c := by
  have e : delta β V c π h = π * h - V := by
    unfold delta negSoc amSoc; rw [if_neg hp]; ring
  unfold Published owed at hp
  split_ifs at hp with hc
  · exact ⟨e, hc, lt_of_not_ge hp⟩
  · exact absurd hβV hp

theorem full_share_negligence_ge {V c π h : ℝ} (hV : 0 ≤ V) : 0 ≤ delta 1 V c π h := by
  by_cases hp : Published 1 V c π h
  · exact (delta_published hp).2
  · obtain ⟨e, h1, h2⟩ := delta_chilled (by linarith) hp
    rw [e]; linarith

open Classical in

theorem malice_util_iff {ι : Type*} (s : Finset ι) (w β V c π h : ι → ℝ) :
    (∑ i ∈ s, w i * delta (β i) (V i) (c i) (π i) (h i) ≤ 0) ↔
      ∑ i ∈ s.filter (fun i => Published (β i) (V i) (c i) (π i) (h i)),
          w i * (π i * h i - careCost (c i) (π i) (h i)) ≤
        ∑ i ∈ s.filter (fun i => ¬ Published (β i) (V i) (c i) (π i) (h i)), w i * (V i - π i * h i) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => Published (β i) (V i) (c i) (π i) (h i))]
  have e1 : ∑ i ∈ s.filter (fun i => Published (β i) (V i) (c i) (π i) (h i)),
      w i * delta (β i) (V i) (c i) (π i) (h i) =
      ∑ i ∈ s.filter (fun i => Published (β i) (V i) (c i) (π i) (h i)),
        w i * (π i * h i - careCost (c i) (π i) (h i)) :=
    Finset.sum_congr rfl fun i hi => by
      have hp := (Finset.mem_filter.1 hi).2
      unfold delta negSoc amSoc; rw [if_pos hp]; ring
  have e2 : ∑ i ∈ s.filter (fun i => ¬ Published (β i) (V i) (c i) (π i) (h i)),
      w i * delta (β i) (V i) (c i) (π i) (h i) =
      -∑ i ∈ s.filter (fun i => ¬ Published (β i) (V i) (c i) (π i) (h i)), w i * (V i - π i * h i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      have hp := (Finset.mem_filter.1 hi).2
      unfold delta negSoc amSoc; rw [if_neg hp]; ring
  rw [e1, e2]
  constructor <;> intro h' <;> linarith

theorem negligence_out_at_step2 {W : World} {C : Contract W} (I : Institutions C) (t : ℝ) {lN lM : C.Law}
    {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lN b x) (hlift : I.lift lN b x = lM) (hMf : lM ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id lN ≤ C.value T id lM)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lN ∉ Contract.Cascade C I t :=
  Bottlenecks.not_mem_cascade_strict I t (Bottlenecks.prohibition_fails_weighing_strict I hfree hlift hMf hu) hpass

theorem negligence_out_of_model {W : World} {C : Contract W} (I : Institutions C) (t : ℝ) {lN lM : C.Law}
    {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lN b x) (hlift : I.lift lN b x = lM) (hMf : lM ∈ C.feasible)
    {ι : Type*} (s : Finset ι) (w β V c π h : ι → ℝ) (k : ℕ → ℝ) (hk : ∀ T, 0 ≤ k T)
    (hlink : ∀ᶠ T in atTop, C.value T id lN - C.value T id lM =
      k T * ∑ i ∈ s, w i * delta (β i) (V i) (c i) (π i) (h i))
    (hsum : ∑ i ∈ s, w i * delta (β i) (V i) (c i) (π i) (h i) ≤ 0)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lN ∉ Contract.Cascade C I t := by
  refine negligence_out_at_step2 I t hfree hlift hMf (hlink.mono fun T hT => ?_) hpass
  have := mul_nonpos_of_nonneg_of_nonpos (hk T) hsum
  linarith

end Speech

section Median

open PureMathII

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w x : ι → ℝ}

theorem lo_isMed (hw : ∀ j, 0 ≤ w j) {a : ℝ} (ha : IsLo w x a) : IsMed w x a := by
  classical
  refine ⟨ha.1, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsplit : above w x a + (∑ i, if x i < a then w i else 0) = ∑ i, w i := by
    unfold above; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_or_gt a (x i) with h | h
    · rw [if_pos h, if_neg (not_lt.2 h)]; ring
    · rw [if_neg (not_le.2 h), if_pos h]; ring
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  by_cases hne : (Finset.univ.filter fun i => x i < a).Nonempty
  · have hta : (Finset.univ.filter fun i => x i < a).sup' hne x < a :=
      (Finset.sup'_lt_iff hne).2 fun i hi => (Finset.mem_filter.1 hi).2
    have hle : (∑ i, if x i < a then w i else 0) ≤
        below w x ((Finset.univ.filter fun i => x i < a).sup' hne x) := by
      unfold below
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : x i < a
      · rw [if_pos hi, if_pos (Finset.le_sup' x (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))]
      · rw [if_neg hi]; split_ifs <;> first | exact le_rfl | exact hw i
    have := ha.2 _ (by linarith)
    linarith
  · have h0 : (∑ i, if x i < a then w i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : x i < a
      · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩ hne
      · rw [if_neg hi]
    linarith

theorem hi_isMed (hw : ∀ j, 0 ≤ w j) {b : ℝ} (hb : IsHi w x b) : IsMed w x b := by
  classical
  refine ⟨?_, hb.1⟩
  by_contra hlt
  push Not at hlt
  have hsplit : below w x b + (∑ i, if b < x i then w i else 0) = ∑ i, w i := by
    unfold below; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_or_gt (x i) b with h | h
    · rw [if_pos h, if_neg (not_lt.2 h)]; ring
    · rw [if_neg (not_le.2 h), if_pos h]; ring
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  by_cases hne : (Finset.univ.filter fun i => b < x i).Nonempty
  · have hta : b < (Finset.univ.filter fun i => b < x i).inf' hne x :=
      (Finset.lt_inf'_iff hne).2 fun i hi => (Finset.mem_filter.1 hi).2
    have hle : (∑ i, if b < x i then w i else 0) ≤
        above w x ((Finset.univ.filter fun i => b < x i).inf' hne x) := by
      unfold above
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : b < x i
      · rw [if_pos hi, if_pos (Finset.inf'_le x (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))]
      · rw [if_neg hi]; split_ifs <;> first | exact le_rfl | exact hw i
    have := hb.2 _ (by linarith)
    linarith
  · have h0 : (∑ i, if b < x i then w i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : b < x i
      · exact absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩ hne
      · rw [if_neg hi]
    linarith

theorem endpoint_sincere_dominant (hw : ∀ j, 0 ≤ w j) {u : ℝ → ℝ} {p q : ℝ} (hu : SinglePeaked u p) {i : ι}
    {a b a' b' : ℝ} (ha : IsLo w (Function.update x i p) a) (hb : IsHi w (Function.update x i p) b)
    (ha' : IsLo w (Function.update x i q) a') (hb' : IsHi w (Function.update x i q) b') :
    (u a' + u b') / 2 ≤ (u a + u b) / 2 := by
  have hp : Function.update x i p i = p := Function.update_self i p x
  have hu' : SinglePeaked u (Function.update x i p i) := by rw [hp]; exact hu
  have e : Function.update (Function.update x i p) i q = Function.update x i q := Function.update_idem _ _ _
  exact endpoint_draw_strategyProof hw hu' ha hb (by rw [e]; exact ha') (by rw [e]; exact hb')

theorem isMed_two (r : Fin 2 → ℝ) (t : ℝ) :
    IsMed wEx r t ↔ (r 0 ≤ t ∨ r 1 ≤ t) ∧ (t ≤ r 0 ∨ t ≤ r 1) := by
  simp only [IsMed, below, above, wEx, Fin.sum_univ_two]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hc; push Not at hc
      rw [if_neg (not_le.2 hc.1), if_neg (not_le.2 hc.2)] at h1; norm_num at h1
    · by_contra hc; push Not at hc
      rw [if_neg (not_le.2 hc.1), if_neg (not_le.2 hc.2)] at h2; norm_num at h2
  · rintro ⟨h1, h2⟩
    constructor
    · rcases h1 with h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
    · rcases h2 with h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num

open Classical in

noncomputable def ind (r : Fin 2 → ℝ) (t : ℝ) : ℝ := if IsMed wEx r t then 1 else 0

noncomputable def uni (u : ℝ → ℝ) (r : Fin 2 → ℝ) : ℝ :=
  (ind r 0 * u 0 + ind r 1 * u 1 + ind r 2 * u 2) / (ind r 0 + ind r 1 + ind r 2)

noncomputable def u2 (t : ℝ) : ℝ := t / 2

def Opt (a : ℝ) : Prop := a = 0 ∨ a = 1 ∨ a = 2

def Equil (a b : ℝ) : Prop := (∀ a', Opt a' → uni uEx ![a', b] ≤ uni uEx ![a, b]) ∧
  (∀ b', Opt b' → uni u2 ![a, b'] ≤ uni u2 ![a, b])

theorem ind_eval (a b t : ℝ) :
    ind ![a, b] t = if (a ≤ t ∨ b ≤ t) ∧ (t ≤ a ∨ t ≤ b) then 1 else 0 := by
  unfold ind
  have key : IsMed wEx ![a, b] t ↔ (a ≤ t ∨ b ≤ t) ∧ (t ≤ a ∨ t ≤ b) := isMed_two ![a, b] t
  by_cases h : IsMed wEx ![a, b] t
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg fun h' => h (key.2 h')]

theorem uniform_unique_equilibrium :
    Equil 0 2 ∧ ∀ a b, Opt a → Opt b → Equil a b → a = 0 ∧ b = 2 := by
  have hu0 : uEx 0 = 9 / 10 := by unfold uEx; norm_num
  have hu1 : uEx 1 = 1 := by unfold uEx; norm_num
  have hu2 : uEx 2 = 0 := by unfold uEx; norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro a' (rfl | rfl | rfl) <;> simp only [uni, ind_eval, u2, hu0, hu1, hu2] <;> norm_num
  · rintro b' (rfl | rfl | rfl) <;> simp only [uni, ind_eval, u2, hu0, hu1, hu2] <;> norm_num
  · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) ⟨h1, h2⟩
    all_goals first
      | exact ⟨rfl, rfl⟩
      | (have := h1 0 (Or.inl rfl); simp only [uni, ind_eval, u2, hu0, hu1, hu2] at this; norm_num at this; done)
      | (have := h2 2 (Or.inr (Or.inr rfl)); simp only [uni, ind_eval, u2, hu0, hu1, hu2] at this;
          norm_num at this; done)

theorem uniform_induced_beaten :
    ind ![0, 2] 0 / (ind ![0, 2] 0 + ind ![0, 2] 1 + ind ![0, 2] 2) = 1 / 3 ∧
      uEx 0 < uEx 1 ∧ u2 0 < u2 1 ∧ ¬ IsMed wEx xEx 0 := by
  refine ⟨?_, by unfold uEx; norm_num, by unfold u2; norm_num, uniform_draw_manipulable.1.1⟩
  simp only [ind_eval]; norm_num

theorem step4_extension_verdict :
    (Equil 0 2 ∧ (∀ a b, Opt a → Opt b → Equil a b → a = 0 ∧ b = 2) ∧
      ind ![0, 2] 0 / (ind ![0, 2] 0 + ind ![0, 2] 1 + ind ![0, 2] 2) = 1 / 3 ∧
      uEx 0 < uEx 1 ∧ u2 0 < u2 1 ∧ ¬ IsMed wEx xEx 0) ∧
    (∀ {κ : Type} [Fintype κ] [DecidableEq κ] (w x : κ → ℝ), (∀ j, 0 ≤ w j) →
      ∀ (u : ℝ → ℝ) (p q : ℝ), SinglePeaked u p → ∀ (i : κ) (a b a' b' : ℝ),
        IsLo w (Function.update x i p) a → IsHi w (Function.update x i p) b →
        IsLo w (Function.update x i q) a' → IsHi w (Function.update x i q) b' →
        (u a' + u b') / 2 ≤ (u a + u b) / 2 ∧ IsMed w (Function.update x i p) a ∧
          IsMed w (Function.update x i p) b) :=
  ⟨⟨uniform_unique_equilibrium.1, uniform_unique_equilibrium.2, uniform_induced_beaten⟩,
    fun w x hw u p q hu i a b a' b' ha hb ha' hb' =>
      ⟨endpoint_sincere_dominant hw hu ha hb ha' hb', lo_isMed hw ha, hi_isMed hw hb⟩⟩

end Median

section Blood

theorem cheapest_exists {ι : Type*} (s : Finset ι) (κ : ι → ℝ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ D ∈ s.powersetCard k, ∀ S ∈ s.powersetCard k, ∑ i ∈ D, κ i ≤ ∑ i ∈ S, κ i :=
  (s.powersetCard k).exists_min_image _ (Finset.powersetCard_nonempty.2 hk)

theorem selection_le {ι : Type*} (s : Finset ι) (κ : ι → ℝ) {k : ℕ} (hk : k ≤ s.card) (hk0 : 0 < k) :
    ∃ D ∈ s.powersetCard k, (∀ S ∈ s.powersetCard k, (∑ i ∈ D, κ i) / k ≤ (∑ i ∈ S, κ i) / k) ∧
      ∃ P, ∀ i ∈ D, 0 ≤ P - κ i := by
  obtain ⟨D, hD, hmin⟩ := cheapest_exists s κ hk
  have hDne : D.Nonempty := by
    rw [Finset.mem_powersetCard] at hD
    exact Finset.card_pos.1 (by rw [hD.2]; exact hk0)
  refine ⟨D, hD, fun S hS => div_le_div_of_nonneg_right (hmin S hS) (Nat.cast_nonneg k), D.sup' hDne κ,
    fun i hi => sub_nonneg.2 (Finset.le_sup' κ hi)⟩

open CompelledDonation HybridRisk

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

noncomputable def priceNet (R : Regime) (cA lam P aP : ℝ) : ℝ := altNet R R.q cA (aP + (lam - 1) * P * R.q)

theorem price_route_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {cA lam P aP : ℝ}
    {wA wC : C.State → W.Being → ℝ} {m : ℝ} (hA : ∀ b, ex C wA b = m + priceNet R cA lam P aP)
    (hC : ∀ b, ex C wC b = m + R.net) (hb : R.b = 0) (hv : R.v = 0) :
    PrefersH C cap wA wC ↔ aP + (lam - 1) * P * R.q ≤ R.q * (R.c - cA) + R.a + R.h + R.d := by
  rw [alt_iff hcap b₀ R hA hC]
  unfold Regime.net altNet
  rw [hb, hv]
  constructor <;> intro h <;> nlinarith

theorem compel_beats_price_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {cA lam P aP : ℝ}
    {wA wC : C.State → W.Being → ℝ} {m : ℝ} (hA : ∀ b, ex C wA b = m + priceNet R cA lam P aP)
    (hC : ∀ b, ex C wC b = m + R.net) (hb : R.b = 0) (hv : R.v = 0) :
    SuperiorH C cap wC wA ↔ R.q * (R.c - cA) + R.a + R.h + R.d < aP + (lam - 1) * P * R.q := by
  rw [alike_superior_iff hcap b₀ hC hA]
  unfold priceNet Regime.net altNet
  rw [hb, hv]
  constructor <;> intro h <;> nlinarith

theorem price_route_preferred (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {cA lam P aP : ℝ}
    {wA wC : C.State → W.Being → ℝ} {m : ℝ} (hA : ∀ b, ex C wA b = m + priceNet R cA lam P aP)
    (hC : ∀ b, ex C wC b = m + R.net) (hb : R.b = 0) (hv : R.v = 0) (hq : 0 ≤ R.q) (hcA : cA ≤ R.c)
    (hadm : aP + (lam - 1) * P * R.q ≤ R.a + R.h + R.d) : PrefersH C cap wA wC := by
  rw [price_route_iff hcap b₀ R hA hC hb hv]
  have := mul_nonneg hq (sub_nonneg.2 hcA)
  linarith

theorem price_breakpoint (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {cA lam P aP : ℝ}
    {wA wC : C.State → W.Being → ℝ} {m : ℝ} (hA : ∀ b, ex C wA b = m + priceNet R cA lam P aP)
    (hC : ∀ b, ex C wC b = m + R.net) (hb : R.b = 0) (hv : R.v = 0) (hq : 0 < R.q) (hlam : 1 < lam) :
    PrefersH C cap wA wC ↔ P ≤ (R.q * (R.c - cA) + R.a + R.h + R.d - aP) / ((lam - 1) * R.q) := by
  rw [price_route_iff hcap b₀ R hA hC hb hv, le_div_iff₀ (mul_pos (by linarith) hq)]
  constructor <;> intro h <;> nlinarith

end Blood

section Commons

variable {W : World} {C : Contract W}

open Property CivilGaps

open Classical in

theorem openAccess_not_justified_I2_quotas {lo lq : C.Law} {G : Finset W.Being} {A : ℝ → ℝ} {c : ℝ}
    {lvl : C.Action → ℝ} {κ κ' : C.State → W.Being → ℝ} (hO : OpenAccess C lo G A c lvl κ) {Xs : ℝ}
    (hX : IsEfficient A c Xs) (hq : lq ∈ C.feasible)
    (hwo : ∀ s, ∀ b ∈ G, C.welfare lo s b =
      κ' s b + effort lo lvl s b * (A (tot G (effort lo lvl s)) - c))
    (hwq : ∀ s, ∀ b ∈ G, C.welfare lq s b =
      κ' s b + effort lo lvl s b * Xs / tot G (effort lo lvl s) * (A Xs - c))
    (hout : ∀ s b, b ∉ G → C.welfare lo s b ≤ C.welfare lq s b) {j : W.Being} (hj : j ∈ G)
    (hej : ∀ s, 0 < effort lo lvl s j) (hY : ∀ s, 0 < tot G (effort lo lvl s) - effort lo lvl s j)
    (hder : ∀ s, ∃ d < 0, HasDerivAt A d (tot G (effort lo lvl s))) :
    C.ParetoBetter lq lo ∧ ¬ C.Justified lo := by
  have htot : ∀ s, 0 < tot G (effort lo lvl s) := fun s => by linarith [hej s, hY s]
  obtain ⟨s₀, hsel⟩ := Contract.exists_selfish (C := C) (hO.actor j hj)
  have hP : C.ParetoBetter lq lo := by
    refine ⟨fun s b => ?_, s₀, j, ?_⟩
    · by_cases hb : b ∈ G
      · rw [hwo s b hb, hwq s b hb]
        have := proportional_quota_ge (A := A) (c := c) (htot s) (hO.effort_nonneg s b hb)
          (hX.2 _ (htot s).le)
        unfold effort at this ⊢
        linarith
      · exact hout s b hb
    · rw [hwo s₀ j hj, hwq s₀ j hj]
      obtain ⟨d, hd, hA⟩ := hder s₀
      have hw := DerivedCivil.waste_one hX (hej s₀) (hY s₀)
        (fun y hy => DerivedCivil.openAccess_best_response hO hj hsel y hy) hA hd
      have := proportional_quota_gt (A := A) (c := c) (htot s₀) (hej s₀) hw
      linarith
  exact ⟨hP, fun h => h.efficient ⟨lq, hq, hP⟩⟩

end Commons

section G3

open ThreeActorsII

variable {W : World} (C : Contract W) (hhalf : ∀ b, W.actor b → 2 * C.pBad b = ∑ s ∈ C.states, C.prob s)
  (p₀ : W.Being) (hp₀ : W.kind p₀ = .human) (s₀ : C.State)

theorem consentDefect_prefers_G3 {x y : W.Being} {lE lV : C.Law} (h : Contracts.ConsentDefect C x y lE lV)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) :
    BadMinority (g3 C hhalf p₀ hp₀ s₀) ∧ (g3 C hhalf p₀ hp₀ s₀).Prefers lV lE := by
  refine ⟨g3_badMinority C hhalf p₀ hp₀ s₀, ?_⟩
  refine Contract.prefers_of_pair (C := g3 C hhalf p₀ hp₀ s₀) (x := Sum.inl x) (y := Sum.inl y)
    (fun e => hxy (Sum.inl.inj e)) hch (fun s => h.pair s.1) ?_
  rintro s (b | n) hbx hby
  · exact h.rest s.1 b (fun e => hbx (congrArg Sum.inl e)) (fun e => hby (congrArg Sum.inl e))
  · exact le_rfl

theorem consentDefect_literal_fails_G3 {x y : W.Being} {lE lV : C.Law}
    (hgain : ∃ s, C.bad s x ∧ C.welfare lV s x < C.welfare lE s x) :
    ¬ Contracts.ConsentDefect (g3 C hhalf p₀ hp₀ s₀) (Sum.inl x) (Sum.inl y) lE lV := by
  intro h
  obtain ⟨s, -, hs⟩ := hgain
  have hgood : ¬ (g3 C hhalf p₀ hp₀ s₀).bad (s, 2) (Sum.inl x) := fun hb =>
    ((g3_bad_inl C hhalf p₀ hp₀ s₀ (s, 2) x).1 hb).1 rfl
  have := (h.else_le (s, 2) hgood).1
  exact absurd this (not_le.2 hs)

theorem exposure_G3 {l l' : C.Law} {a d : W.Being} (he : Speech.Exposure C l l' a d) :
    Speech.Exposure (g3 C hhalf p₀ hp₀ s₀) l l' (Sum.inl a) (Sum.inl d) :=
  ⟨he.holder_actor, fun s => he.subject_never_worse s.1, fun s hs =>
    he.bad_holder_harms s.1 ((g3_bad_inl C hhalf p₀ hp₀ s₀ s a).1 hs).2⟩

end G3

section Menu

variable {W : World} {C : Contract W}

theorem step2_survives_iff (I : Institutions C) (S : Set C.Law) {l : C.Law}
    (hfail : ¬ Contract.WeighedFreedomStrict C I.competent I.lift l) :
    l ∈ Contract.stepFreedom C I S ↔
      l ∈ Contract.stepSuffering C S ∧
        ∀ l' ∈ Contract.stepSuffering C S, ¬ Contract.WeighedFreedomStrict C I.competent I.lift l' := by
  unfold Contract.stepFreedom Contract.filterOr
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h2 hfail
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inr h2⟩

theorem prohibition_step2_iff (Z : Catastrophe.Hazard C) {lV lP : C.Law} {g w z : ℝ} (I : Institutions C)
    (hV : LongRun.Leaky Z lV g w) (hP : LongRun.Sure C lP z) (hwg : w ≤ g) {Q : ℝ} (hQ : ∀ n, Z.q n ≤ Q)
    (hQm : Q * (g - w) ≤ g - z) {b : W.Being} {x : W.Liberty} (hfree : ¬ C.free lP b x)
    (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible) :
    lP ∈ Contract.cascadeFreedom C I ↔
      lP ∈ Contract.cascadeSuffering C ∧
        ∀ l' ∈ Contract.cascadeSuffering C, ¬ Contract.WeighedFreedomStrict C I.competent I.lift l' :=
  step2_survives_iff I {l | C.Justified l} (Bottlenecks.prohibition_fails_weighing_strict I hfree hlift hVf
    (Eventually.of_forall (LongRun.verification_util_le Z hV hP hwg hQ hQm)))

end Menu

end Leftovers
end Lex
