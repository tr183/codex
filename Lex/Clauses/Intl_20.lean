import Lex.International
import Lex.IntlGaps
import Lex.Cyberspace
import Lex.Space
import Lex.PropertyII
import Lex.Torts

open Finset

namespace Lex
namespace Clauses
namespace Intl

section I6

variable {W : World}

def I6_1 (C : Contract W) : Prop :=
  ∀ (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place) (response : C.Task → ℝ),
    International.LightDelay C V delay site response → International.UnableBeaten C V →
    ∀ l, C.Justified l → ∀ t, International.Fast delay site response t → V.seat (C.assigned l t) = site t

theorem I6_1_iff (C : Contract W) : I6_1 C ↔ True :=
  iff_true_intro fun V _ _ _ hD hU _ hl _ hf => International.Justified.decides_at_site V hD hU hl hf

def I6_1m : Prop :=
  (∀ r : ℝ, r ≤ 180 → r < 54600000000 / 299792458) ∧ (401000000000 : ℝ) / 299792458 < 1340

theorem I6_1m_iff : I6_1m ↔ True :=
  iff_true_intro ⟨fun _ hr => lt_of_le_of_lt hr International.mars_light_delay.1, International.mars_light_delay.2⟩

def I6_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (s s' : C.State) (b : W.Being), C.share l s b = C.share l' s' b →
    C.suffering l s b = C.suffering l' s' b → C.env l s (W.place b) 0 = C.env l' s' (W.place b) 0 →
    (∀ n, C.use l s (W.place b) n = C.use l' s' (W.place b) n) → C.welfare l s b = C.welfare l' s' b

theorem I6_2_iff (C : Contract W) : I6_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h1 h2 h3 h4 => International.colonist_unaffected h1 h2 h3 h4

def I6_4 (C : Contract W) : Prop :=
  ∀ (terr : C.Level → Set Place), International.Territorial C terr →
    ∀ b b' : W.Being, W.place b = W.place b' → ∀ j, (b ∈ C.scope j ↔ b' ∈ C.scope j)

theorem I6_4_iff (C : Contract W) : I6_4 C ↔ True :=
  iff_true_intro fun _ hT _ _ hp j => hT.same_place hp j

def I6_4h (C : Contract W) : Prop :=
  ∀ (G : Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol →
    ∀ (k t : W.Being) (x : G.Site), G.hw k = {x} → ∀ (lU lH : C.Law) (jU : G.Polity), jU ≠ pol x →
      Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU

theorem I6_4h_iff (C : Contract W) : I6_4h C ↔ True :=
  iff_true_intro fun _ _ hP _ _ _ hk _ _ _ hj harm hf => Cyberspace.hardware_rule hP hk hj harm hf

def I6_4m (C : Contract W) : Prop :=
  (∀ (M : IntlGaps.MovingGeo W) (k : W.Being) (t : ℝ) (j : M.Polity),
      (M.hwAt t k).Nonempty → M.hwAt t k ⊆ M.terr j → (M.at t).Enforceable j k) ∧
  (∀ (M : IntlGaps.MovingGeo W) (pol : M.Site → M.Polity), (∀ x j, x ∈ M.terr j ↔ pol x = j) →
      ∀ (k t : W.Being) (τ δ : ℝ) (x y : M.Site), M.hwAt (τ + δ) k = {y} → pol y ≠ pol x →
      ∀ (lU lH : C.Law) (jH : M.Polity), (M.at (τ + δ)).Enforceable jH k →
      Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU)

theorem I6_4m_iff (C : Contract W) : I6_4m C ↔ True :=
  iff_true_intro ⟨fun M _ _ _ hne hsub => IntlGaps.cover_reaches M hne hsub,
    fun M _ h _ _ _ _ _ _ hy hxy _ _ _ hreach harm hf =>
      IntlGaps.hardware_at_decision_rejected M h hy hxy hreach harm hf⟩

end I6

section I13

variable {W : World}

def I13_5 (C : Contract W) (G : Finset W.Being) (o : W.Being) (g : ℝ) (ℓ : C.State → ℝ) : Prop :=
  g * Contract.mass C * ∑ b ∈ G, C.chance b ≤ C.chance o * ∑ s ∈ C.states, C.prob s * ℓ s

theorem I13_5_iff {C : Contract W} {G : Finset W.Being} {o : W.Being} {lc lp : C.Law} {g : ℝ} {ℓ : C.State → ℝ}
    {m : ℝ} (hC : Space.Contamination C G o lc lp g ℓ m) (hloss : ∃ s, 0 < ℓ s) :
    I13_5 C G o g ℓ ↔ C.Superior lp lc :=
  (Space.Contamination.superior_iff hC hloss).symm

def I13_7 (C : Contract W) : Prop :=
  Contract.Continues C → ∀ (lc lu : C.Law) (t g L : ℝ) (N : ℕ), 0 < L → (∀ s b, t ≤ C.welfare lc s b) →
    (∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) →
    (∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) → C.Superior lc lu

theorem I13_7_iff (C : Contract W) : I13_7 C ↔ True :=
  iff_true_intro fun hF _ _ _ _ _ _ hL hfl he hl => Space.superior_of_tipping hL hF hfl he hl

def I13_8 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ) (φ : ℝ → ℝ), Chooser φ → (∀ s ∈ S, 0 ≤ π s) → ∀ (p₁ d₂ : ℝ) (v : σ → ℝ),
    Contract.lot S π φ (fun s => p₁ + v s) ≤ Contract.lot S π φ (fun s => p₁ + max d₂ (v s)) ∧
      Contract.lot S π φ (fun _ => p₁ + d₂) ≤ Contract.lot S π φ (fun s => p₁ + max d₂ (v s))

theorem I13_8_iff : I13_8 ↔ True :=
  iff_true_intro fun _ _ _ _ hφ hπ p₁ d₂ v => flexible_ge hφ hπ p₁ d₂ v

end I13

section I23

variable {W : World}

def I23_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being)
    (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Space.Race C G lr base V c win t e →
    ∀ la ∈ C.feasible, (∀ s b, b ∈ G → base b < C.welfare la s b) →
      (∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) → ¬ C.Justified lr

theorem I23_1_iff (C : Contract W) [Nonempty C.State] : I23_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hR _ hla hg ho => hR.not_justified hla hg ho

def I23_2 : Prop := ∀ v b m : ℝ, Space.vickrey v b m ≤ Space.vickrey v v m

theorem I23_2_iff : I23_2 ↔ True := iff_true_intro Space.vickrey_truthful

def I23_4 {X : Type*} (f : X → ℝ) (R : ℝ) (x : X) : Prop := ∀ y, f y - R ≤ f x - R

theorem I23_4_iff {X : Type*} (f : X → ℝ) (R : ℝ) (x : X) : I23_4 f R x ↔ ∀ y, f y ≤ f x :=
  Space.charge_neutral f R x

def I23_5 (p k R : ℝ) : Prop := R = k / p

theorem I23_5_iff {p k R : ℝ} (hp : 0 < p) :
    I23_5 p k R ↔ IsLeast {R' | 0 ≤ PropertyII.searchPay p R' k} R := by
  constructor
  · rintro rfl
    exact ⟨(PropertyII.searches_iff hp).2 le_rfl, fun R' h => (PropertyII.searches_iff hp).1 h⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (h2 ((PropertyII.searches_iff hp).2 le_rfl)) ((PropertyII.searches_iff hp).1 h1)

end I23

section I24

variable {W : World} {ι : Type*} [DecidableEq ι]

def I24_1 (ι : Type*) [DecidableEq ι] (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lz lc : C.Law) (op : W.Being) (U : Finset W.Being) (R : ℝ) (h v : ι → ℝ) (S Z : Finset ι),
    (∀ k, 0 ≤ v k) → lc ∈ C.feasible →
    (∀ s, C.welfare lz s op = Space.opPay R h S Z) → (∀ s, C.welfare lc s op = Space.opPay R h S (Space.crowd Z h)) →
    (∀ s u, u ∈ U → C.welfare lz s u = Space.userPay v S Z) →
    (∀ s u, u ∈ U → C.welfare lc s u = Space.userPay v S (Space.crowd Z h)) →
    (∀ s b, b ≠ op → b ∉ U → C.welfare lz s b ≤ C.welfare lc s b) →
    U.Nonempty → ∀ k ∈ S, k ∈ Z → h k = 0 → 0 < v k → ¬ C.Justified lz

theorem I24_1_iff (C : Contract W) [Nonempty C.State] : I24_1 ι C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hv hlc hzO hcO hzU hcU hout ⟨_, hu⟩ _ hkS hkZ hk0 hvk =>
    Space.zone_not_justified hv hlc hzO hcO hzU hcU hout hu hkS hkZ hk0 hvk

end I24

section I25

def I25_3 {X : Type*} (c π : X → ℝ) (h A : ℝ) : Prop :=
  h ≤ A → ∀ x, (Minimizes (Torts.cappedCost c π h A) x ↔ Torts.EfficientCare c π h x)

theorem I25_3_iff {X : Type*} (c π : X → ℝ) (h A : ℝ) : I25_3 c π h A ↔ True :=
  iff_true_intro fun hA _ => Torts.minimumAssets_iff hA

def I25_4 (p h A : ℝ) : Prop := p * max (h - A) 0 = 0

theorem I25_4_iff {p h A : ℝ} (hp : 0 < p) : I25_4 p h A ↔ h ≤ A := Space.residual_eq_zero_iff hp

end I25

section I26

variable {W : World}

def I26_1 (m a t : ℝ) : Prop := t = m * (a / (1 + 2 * m))

theorem I26_1_iff {m a t : ℝ} (hm : 0 ≤ m) :
    I26_1 m a t ↔ ∀ x, Space.orbitW m a x ≤ Space.orbitW m a ((a - t) / (1 + m)) := by
  have h1 : (0 : ℝ) < 1 + m := by linarith
  have h2 : (0 : ℝ) < 1 + 2 * m := by linarith
  have key : (a - t) / (1 + m) = a / (1 + 2 * m) ↔ t = m * (a / (1 + 2 * m)) := by
    rw [div_eq_div_iff h1.ne' h2.ne']
    constructor
    · intro h
      field_simp
      nlinarith
    · intro h
      rw [h]; field_simp; ring
  rw [I26_1, ← key]
  constructor
  · intro h x
    have g1 := Space.orbitW_gap hm a x
    have g2 := Space.orbitW_gap hm a ((a - t) / (1 + m))
    rw [h] at g2 ⊢
    nlinarith [sq_nonneg (x - a / (1 + 2 * m))]
  · intro h
    have g := Space.orbitW_gap hm a ((a - t) / (1 + m))
    have := h (a / (1 + 2 * m))
    have hsq : (1 / 2 + m) * ((a - t) / (1 + m) - a / (1 + 2 * m)) ^ 2 = 0 := by
      have : 0 ≤ (1 / 2 + m) * ((a - t) / (1 + m) - a / (1 + 2 * m)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    rcases mul_eq_zero.1 hsq with h0 | h0
    · linarith
    · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)

def I26_2 : Prop :=
  ∀ (γ K D0 : ℝ) (inflow : ℕ → ℝ), 0 < γ → 0 ≤ K → (∀ n, 0 ≤ inflow n) →
    ∀ N, K < Space.debris γ K D0 inflow N → ∀ k, K < Space.debris γ K D0 inflow (N + k)

theorem I26_2_iff : I26_2 ↔ True :=
  iff_true_intro fun _ _ _ _ hγ hK hin _ hN k => Space.debris_irreversible hγ hK hin hN k

def I26_3 (C : Contract W) : Prop :=
  Contract.Continues C → ∀ (lc lu : C.Law) (t g L : ℝ) (N : ℕ), 0 < L → lc ∈ C.feasible →
    (∀ s b, t ≤ C.welfare lc s b) →
    (∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) →
    (∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) → ¬ C.Justified lu

theorem I26_3_iff (C : Contract W) : I26_3 C ↔ True :=
  iff_true_intro fun hF _ _ _ _ _ _ hL hlc hfl he hl => Space.tipping_not_justified hL hF hlc hfl he hl

end I26

section I28

variable {W : World}

def I28 (C : Contract W) : Prop :=
  ∀ (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place) (response : C.Task → ℝ),
    International.LightDelay C V delay site response → International.UnableBeaten C V →
    ∀ l, C.Justified l → ∀ t₁ t₂, International.Fast delay site response t₁ →
      International.Fast delay site response t₂ → site t₁ ≠ site t₂ →
      V.seat (C.assigned l t₁) = site t₁ ∧ V.seat (C.assigned l t₂) = site t₂ ∧ C.assigned l t₁ ≠ C.assigned l t₂

theorem I28_iff (C : Contract W) : I28 C ↔ True :=
  iff_true_intro fun V _ _ _ hD hU _ hl _ _ h₁ h₂ hne => Space.fast_parts_split V hD hU hl h₁ h₂ hne

end I28

section I29

variable {W : World}

def I29_3 (C : Contract W) : Prop :=
  ∀ li lu : C.Law, li ∈ C.feasible → (∀ s b, C.welfare lu s b ≤ C.welfare li s b) →
    (∃ s b, C.welfare lu s b < C.welfare li s b) → ¬ C.Justified lu

theorem I29_3_iff (C : Contract W) : I29_3 C ↔ True :=
  iff_true_intro fun _ _ hi hle ⟨_, _, hlt⟩ => Space.union_not_justified hi hle hlt

def I29_4 (p₁ p₂ τ : ℝ) : Prop := τ < p₂ - p₁

theorem I29_4_iff (p₁ p₂ τ : ℝ) : I29_4 p₁ p₂ τ ↔ ∃ π, 0 < π - p₁ - τ ∧ 0 < p₂ - π :=
  (Space.trade_pays_iff p₁ p₂ τ).symm

end I29

section I30

variable {W : World}

def I30_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lL lA : C.Law) (S F : Finset W.Being) (vS vF kL hL kA hA : ℝ),
    Cyberspace.Localization C lL lA S F vS vF kL hL kA hA → hA ≤ hL → kA < kL → (∃ b ∈ F, b ∉ S) →
    lA ∈ C.feasible → ¬ C.Justified lL

theorem I30_2_iff (C : Contract W) [Nonempty C.State] : I30_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ h hh hk hF hf => h.not_justified hh hk hF hf

end I30

section I32

variable {W : World}

def I32_2 (C : Contract W) : Prop :=
  ∀ (G : Cyberspace.Geography W) (pol : G.Site → G.Polity), G.Partition pol →
    ∀ (k t : W.Being) (lU lH : C.Law) (jU : G.Polity), (∀ y ∈ G.hw k, pol y ≠ jU) → (∃ x, x ∈ G.hw k) →
      Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU

theorem I32_2_iff (C : Contract W) : I32_2 C ↔ True :=
  iff_true_intro fun _ _ hP _ _ _ _ _ hjU ⟨_, hx⟩ harm hf => Cyberspace.unreached_rule_rejected hP hjU hx harm hf

def I32_1 (g r f : ℝ) : Prop := g ≤ r * f

theorem I32_1_iff {g r f : ℝ} (hr : 0 < r) : I32_1 g r f ↔ g / r ≤ f := Cyberspace.cooperation_deters_iff hr

end I32

section I33

variable {W : World}

def I33_1m (π g k : ℝ) : Prop := k = (1 - π) * g / π

theorem I33_1m_iff {π g k : ℝ} (hπ : 0 < π) :
    I33_1m π g k ↔ IsLeast {k' | International.attackGain π g k' ≤ 0} k := by
  constructor
  · rintro rfl
    exact ⟨(Cyberspace.least_countermeasure hπ).2 le_rfl, fun k' h => (Cyberspace.least_countermeasure hπ).1 h⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (h2 ((Cyberspace.least_countermeasure hπ).2 le_rfl)) ((Cyberspace.least_countermeasure hπ).1 h1)

def I33_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (law : ℝ → C.Law) (U : Finset W.Being) (kmin ε w₀ : ℝ), Cyberspace.Countermeasure C law U kmin ε w₀ → 0 < ε →
    U.Nonempty → law kmin ∈ C.feasible → ∀ k, kmin < k → ¬ C.Justified (law k)

theorem I33_1_iff (C : Contract W) [Nonempty C.State] : I33_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hε hU hf _ hk => h.excess_not_justified hε hU hk hf

def I33_2 (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (K : Control C) (l : C.Law), C.Justified l → Checks.CheckPremiseC C holder K →
    ∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a

theorem I33_2_iff (C : Contract W) : I33_2 C ↔ True :=
  iff_true_intro fun _ _ _ h P _ ha => Cyberspace.coercive_cyber_act_needs_concurrence h P ha

open Classical in

def I33_3 (C : Contract W) : Prop :=
  ∀ (lN lC : C.Law) (v : W.Being) (P : Finset W.Being) (L : C.State → ℝ), IntlGaps.Misattributed C lN lC v P L →
    ∀ w0 : ℝ, 0 < w0 → (∀ b ∈ insert v P, C.chance b = w0) → C.Prefers lC lN

open Classical in

theorem I33_3_iff (C : Contract W) : I33_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h _ hw0 hch => h.prefers hw0 hch

end I33

section More

variable {W : World}

open Classical in

def I23_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lp lt : C.Law) (w0 x R : ℝ), 0 < R →
    (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card) →
    (∀ s b, b ∈ L → C.welfare lp s b = x) → (∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card) →
    (∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) → C.Superior lt lp

open Classical in

theorem I23_3_iff (C : Contract W) [Nonempty C.State] : I23_3 C ↔ True :=
  iff_true_intro fun _ _ hdisj hP hL _ _ _ _ _ hR hch hp hl ht hout =>
    Contract.superior_of_trust hdisj hP hL hR hch hp hl ht hout

def I27 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (p : Place) (e0 t a c ρ : ℝ), Environment.MattersEnoughAt C p e0 t a c ρ →
    ∀ (rep : ℕ → W.Being) (n0 : ℕ) (κ : ℝ), (∀ n, n0 ≤ n → W.place (rep n) = p ∧ W.gen (rep n) = n) →
      (∀ b, W.place b = p → n0 ≤ W.gen b → b = rep (W.gen b)) → (∀ n, n0 ≤ n → C.chance (rep n) = κ) →
      ∀ l lS : C.Law, lS ∈ C.feasible →
        (∀ s b, ¬ (W.place b = p ∧ n0 ≤ W.gen b) → C.welfare lS s b = C.welfare l s b) →
        (∀ s b, W.place b = p → n0 ≤ W.gen b → t ≤ C.welfare lS s b) → C.Justified l →
        Environment.NotBelowForGoodAt C p e0 l

theorem I27_iff (C : Contract W) [Nonempty C.State] : I27 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hM _ _ _ hrep huniq hch _ _ hSf hout hS h =>
    Space.colony_protectsEnvForGood hM hrep huniq hch hSf hout hS h

def I30_3 (C : Contract W) : Prop :=
  ∀ (L : Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c) →
    (∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
    (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬ C.ExAnteFreedom L.competent L.lift l

theorem I30_3_iff (C : Contract W) : I30_3 C ↔ True :=
  iff_true_intro fun L _ _ _ hx hf ho hs hg => Cyberspace.own_data_move L hx hf ho hs hg

def I31 (C : Contract W) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (home : W.Being → J) (σ : ℝ), σ ≠ 0 → 2 ≤ Fintype.card J →
    ∀ (p : J → ℝ), Subsidiarity.LocalEquilibrium σ p → ∀ lown lmin : C.Law,
      (∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b)) →
      (∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b)) →
      lmin ∈ C.feasible → C.State → W.Being → ¬ C.Justified lown

theorem I31_iff (C : Contract W) : I31 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hσ hJ _ hp _ _ hown hmin hf s₀ b₀ =>
    Cyberspace.standards_race_rejected hσ hJ hp hown hmin hf s₀ b₀

end More

end Intl
end Clauses
end Lex
