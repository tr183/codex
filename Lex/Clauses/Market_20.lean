import Lex.Employment
import Lex.Step1DefaultsB
import Lex.MarketFailures
import Lex.Administration
import Lex.IPII
import Lex.Majority
import Lex.Finance
import Lex.NydMxiMarkets
import Lex.Insurance
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

section M68

def M68_1 {X : Type*} (κ π : X → ℝ) (H : ℝ) : Prop :=
  ∀ x, (∀ y, Employment.safetyCost κ (fun z => π z * H) x ≤ Employment.safetyCost κ (fun z => π z * H) y) →
    ∀ y, κ x + π x * H ≤ κ y + π y * H

theorem M68_1_iff {X : Type*} (κ π : X → ℝ) (H : ℝ) : M68_1 κ π H ↔ True :=
  iff_true_intro fun _ hx => Employment.rosen hx

end M68

section M69

open Contract ChoicesSettled SettledFamilies Suffering

def M69_2 {W : World} (C : Contract W) (I : Institutions C) (t : ℝ) (ban use : C.Law) (b : W.Being)
    (x : W.Liberty) : Prop :=
  {l | C.Justified l} = {ban, use} → ¬ C.free ban b x → I.lift ban b x = use → use ∈ C.feasible →
    (∀ᶠ T in atTop, C.value T id ban ≤ C.value T id use) → WeighedFreedomStrict C I.competent I.lift use →
      ¬ (VeiledProtects C ban ∧ ¬ VeiledProtects C use) → C.Cascade I t = {use}

theorem M69_2_iff {W : World} (C : Contract W) (I : Institutions C) (t : ℝ) (ban use : C.Law) (b : W.Being)
    (x : W.Liberty) : M69_2 C I t ban use b x ↔ True :=
  iff_true_intro fun hJ hx hlift hfeas hu hF => (Step1DefaultsB.M69_2_trait hJ hx hlift hfeas hu hF).2

def M69_2i {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool) : Prop :=
  ∀ i₀ ∈ I, ((d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) →
    Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))

theorem M69_2i_iff {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool) : M69_2i I θ c d ↔ True :=
  iff_true_intro fun _ hi herr => Lex.individual_beats_group_strict hi herr

end M69

section M21

def M21_1 (v : ℝ → ℝ) (n GN GS g : ℝ) : Prop :=
  1 < n → StrictMono v → ConcaveOn ℝ Set.univ v → 0 < g → (∀ x, GN - g ≤ x → v x - x ≤ v GN - GN) → 0 < GN →
    (∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) → DifferentiableAt ℝ v GN →
    n * v GN - GN < n * v GS - GS ∧ GN < GS

theorem M21_1_iff (v : ℝ → ℝ) (n GN GS g : ℝ) : M21_1 v n GN GS g ↔ True :=
  iff_true_intro fun hn hv hc hg hN hpos hS hd => MarketFailures.publicGood_strict hn hv hc hg hN hpos hS hd

end M21

section M86

def M86_1 (σ θ lam : ℝ) : Prop := (1 - lam) * σ / 2 < θ

theorem M86_1_iff {σ θ lam : ℝ} (hσ : 0 < σ) (hl : lam < 1) :
    M86_1 σ θ lam ↔ Administration.hsv σ θ σ < Administration.hsv σ θ (lam * σ) :=
  (Administration.public_better_iff hσ hl).symm

end M86

section M113

def M113_1 {W : World} (C : Contract W) [Nonempty C.State] (G : Finset W.Being) (lU lF : C.Law) (κ : C.State → ℝ)
    (μ V c ex : ℝ) : Prop :=
  Contract.SharesGain C G lU lF → (∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b) →
    (∀ s, Contract.total C G lU s = κ s + 0) → (∀ s, Contract.total C G lF s = κ s + (μ * V - (1 + ex) * c)) →
    (1 + ex) * c < μ * V → ¬ C.Justified lU

theorem M113_1_iff {W : World} (C : Contract W) [Nonempty C.State] (G : Finset W.Being) (lU lF : C.Law)
    (κ : C.State → ℝ) (μ V c ex : ℝ) : M113_1 C G lU lF κ μ V c ex ↔ True :=
  iff_true_intro fun hS hout hU hF hw => IPII.funding_not_justified_of_sharesGain hS hout hU hF hw

def M113_2 (ρ q : ℝ) : Prop := 0 < ρ → ρ < 1 / 2 → ρ ≤ q → Majority.panelErr ρ < q

theorem M113_2_iff (ρ q : ℝ) : M113_2 ρ q ↔ True :=
  iff_true_intro fun h0 h1 hq => IPII.lot_beats_appointed h0 h1 hq

end M113

section M22

def M22_2_fix (p p' c D : ℝ) : Prop := (1 - p') * c ≤ (p - p') * D

theorem M22_2_fix_iff {p p' b D c : ℝ} (hp' : p' ≤ 1) (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D) :
    M22_2_fix p p' c D ↔
      ∀ φ, Chooser φ → Concentration.lv φ p b (b - D) ≤ Concentration.lv φ p' (b - c) (b - D) :=
  (NydMxiMarkets.guarantee_every_iff hp' hD hc0 hcD).symm

def M22_2 (p p' c D' D : ℝ) : Prop := c ≤ D ∧ D' ≤ D ∧ (1 - p') * c + p' * D' ≤ p * D

theorem chord_le {φ : ℝ → ℝ} (hφ : Chooser φ) {b D x : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    φ b - x / D * (φ b - φ (b - D)) ≤ φ (b - x) := by
  have h0 : 0 ≤ 1 - x / D := by rw [sub_nonneg, div_le_one hD]; exact hxD
  have h1 : 0 ≤ x / D := by positivity
  have h := hφ.2.2 (Set.mem_univ b) (Set.mem_univ (b - D)) h0 h1 (by ring)
  simp only [smul_eq_mul] at h
  have e : (1 - x / D) * b + x / D * (b - D) = b - x := by field_simp; ring
  rw [e] at h
  linarith

theorem M22_2_iff {p p' b c D' D : ℝ} (hp0 : 0 ≤ p') (hp1 : p' ≤ 1) (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D)
    (hD0 : 0 ≤ D') (hDD : D' ≤ D) :
    M22_2 p p' c D' D ↔
      ∀ φ, Chooser φ → Concentration.lv φ p b (b - D) ≤ Concentration.lv φ p' (b - c) (b - D') := by
  constructor
  · rintro ⟨-, -, h⟩ φ hφ
    have h1 := mul_le_mul_of_nonneg_left (chord_le hφ (b := b) hD hc0 hcD) (sub_nonneg.2 hp1)
    have h2 := mul_le_mul_of_nonneg_left (chord_le hφ (b := b) hD hD0 hDD) hp0
    have h3 : φ (b - D) ≤ φ b := hφ.1 (by linarith)
    have h4 : ((1 - p') * c + p' * D') / D ≤ p := by rwa [div_le_iff₀ hD]
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h3)
    have e : ((1 - p') * c + p' * D') / D * (φ b - φ (b - D)) =
        (1 - p') * (c / D * (φ b - φ (b - D))) + p' * (D' / D * (φ b - φ (b - D))) := by ring
    unfold Concentration.lv
    linarith
  · intro h
    refine ⟨hcD, hDD, ?_⟩
    have := h id chooser_id
    simp only [Concentration.lv, id] at this
    linarith

example (b : ℝ) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    Concentration.lv φ (1 / 5) b (b - 100) ≤ Concentration.lv φ (1 / 10) (b - 5) (b - 50) :=
  (M22_2_iff (p := 1 / 5) (p' := 1 / 10) (b := b) (c := 5) (D' := 50) (D := 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 (by unfold M22_2; norm_num) φ hφ

theorem M22_2_same (p p' c D : ℝ) : M22_2 p p' c D D ↔ c ≤ D ∧ M22_2_fix p p' c D := by
  unfold M22_2 M22_2_fix
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, le_rfl, by linarith⟩

theorem M22_2_every_state : M22_2_fix (1 / 5) (1 / 10) 11 100 ∧ ¬ M22_2 (1 / 5) (1 / 10) 11 111 100 ∧
    (1 - 1 / 10) * 11 + 1 / 10 * 111 = (21 : ℝ) ∧ 1 / 5 * 100 = (20 : ℝ) := by
  unfold M22_2 M22_2_fix
  norm_num

theorem M22_2_gap {p p' b D c : ℝ} (hp' : p' ≤ 1) (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D) :
    ¬ (∀ φ, Chooser φ → Concentration.lv φ p b (b - D) ≤ Concentration.lv φ p' (b - c) (b - D)) ↔
      (p - p') * D < (1 - p') * c := by
  rw [← M22_2_fix_iff hp' hD hc0 hcD]
  exact not_le

theorem M22_2_costless {p p' D' D : ℝ} (hp0 : 0 ≤ p') (hp : p' ≤ p) (hD : 0 ≤ D) (hDD : D' ≤ D) :
    M22_2 p p' 0 D' D := by
  refine ⟨hD, hDD, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hDD hp0
  have h2 := mul_le_mul_of_nonneg_right hp hD
  linarith

end M22

section M23

def M23_1 (θ Rh Rs k μ : ℝ) : Prop := Finance.kStar θ Rh Rs + μ / (1 - θ) < k

theorem M23_1_iff {θ Rh Rs k μ : ℝ} (hθ : θ < 1) : M23_1 θ Rh Rs k μ ↔ Finance.riskGain θ Rh Rs k + μ < 0 :=
  (Finance.bad_deterred_iff hθ).symm

def M23_1k (θ Rh Rs k : ℝ) : Prop := 1 - (Rs - θ * Rh) / (1 - θ) ≤ k

theorem M23_1k_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) : M23_1k θ Rh Rs k ↔ Finance.riskGain θ Rh Rs k ≤ 0 :=
  (Finance.riskGain_nonpos_iff hθ).symm

def M23_3 (θ Rh Rs μ : ℝ) : Prop := Rs - θ * Rh < μ → ∀ k ≤ 1, 0 < Finance.riskGain θ Rh Rs k + μ

theorem M23_3_iff {θ Rh Rs μ : ℝ} (hθ : θ ≤ 1) : M23_3 θ Rh Rs μ ↔ True :=
  iff_true_intro fun hμ _ hk => Finance.looter_undeterred hθ hk hμ

end M23

section M24

open Classical

variable {W : World} {C : Contract W} {G : Finset W.Being} {lK lS : C.Law} {sup : W.Being} {κ Δ : ℝ}
  {caught : C.State → Prop}

def M24_1 (C : Contract W) (G : Finset W.Being) (lK lS : C.Law) (sup : W.Being) (κ Δ : ℝ)
    (caught : C.State → Prop) : Prop :=
  Finance.Supervision C G lK lS sup κ Δ caught → 0 ≤ Δ →
    ∀ b ∈ G, Contract.expect C id lK b < Contract.expect C id lS b →
      κ * Contract.mass C < Δ * (Contract.mass C - Contract.pBad C sup)

theorem M24_1_iff : M24_1 C G lK lS sup κ Δ caught ↔ True := by
  refine iff_true_intro fun h hΔ b hb hutil => ?_
  rw [h.expect_eq hb] at hutil
  have hsub : ∑ s ∈ C.states with caught s, C.prob s ≤ ∑ s ∈ C.states with ¬ C.bad s sup, C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, h.capture s (Finset.mem_filter.1 hs).2⟩)
      (fun s _ _ => (C.prob_pos s).le)
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · sup) C.prob
  have hp : ∑ s ∈ C.states with ¬ C.bad s sup, C.prob s = Contract.mass C - Contract.pBad C sup := by
    unfold Contract.mass Contract.pBad
    linarith
  rw [hp] at hsub
  nlinarith

end M24

section M25

def M25 (K x : ℕ → ℝ) : Prop := x 0 ≤ K 1

theorem M25_iff (K x : ℕ → ℝ) : M25 K x ↔ ∀ i, ¬ Finance.Fails K x (i + 1) := by
  refine ⟨fun h => Finance.fails_contained h, fun h => ?_⟩
  have h0 := h 0
  simp only [Finance.Fails, zero_add, true_and, not_lt] at h0
  exact h0

end M25

section M26

def M26_2 (θ Rh Rs eb : ℝ) : Prop := Finance.kStar θ Rh Rs < eb

theorem M26_2_iff {θ Rh Rs eb : ℝ} (hθ : θ < 1) :
    M26_2 θ Rh Rs eb ↔ Finance.riskGainResolvable θ Rh Rs (1 - eb) < 0 := by
  rw [Finance.resolvable_deterred_iff hθ]
  unfold M26_2
  constructor <;> intro h <;> linarith

def M26_3 (β H x : ℝ) : Prop := β * x < H * x ^ 2

theorem M26_3_iff {β H x : ℝ} (hx : 0 < x) (hH : 0 < H) : M26_3 β H x ↔ β / H < x :=
  Finance.rescue_iff hx hH

def M26_6 (N : ℕ) (γ ℓ : ℝ) : Prop := ℓ ≤ 1 / (N * γ)

theorem M26_6_iff {N : ℕ} (hN : 0 < N) {K γ ℓ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) :
    M26_6 N γ ℓ ↔ ∀ E : Fin N → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ ℓ * K) → ∑ i, γ * E i ≤ K :=
  (ChoicesSettled.cap_iff hN hK hγ hℓ).symm

end M26

section M27

def M27_1 (θ Rh Rs e : ℝ) : Prop := Finance.kStar θ Rh Rs < e

theorem M27_1_iff {θ Rh Rs e : ℝ} (hθ : θ < 1) :
    M27_1 θ Rh Rs e ↔ Finance.riskGainResolvable θ Rh Rs (1 - e) < 0 := by
  rw [Finance.resolvable_deterred_iff hθ]
  unfold M27_1
  constructor <;> intro h <;> linarith

def M27_R (γ p H : ℝ) : Prop := ∀ Δ Δ' : ℝ, Δ ≤ Δ' → Finance.capStar γ p Δ' H ≤ Finance.capStar γ p Δ H

theorem M27_R_iff {γ p H : ℝ} (hp : 0 < p) (hH : 0 < H) : M27_R γ p H ↔ True :=
  iff_true_intro fun _ _ hΔ => Finance.capStar_anti hp hH hΔ

end M27

section M28

def M28_1 (b : ℝ) : Prop := b ≠ 0 → Finance.bgLoss b 0 0 < Finance.bgLoss b b b

theorem M28_1_iff (b : ℝ) : M28_1 b ↔ True := iff_true_intro fun hb => Finance.commitment_better hb

end M28

section M44

def M44_1 (θ Rh Rs k μ : ℝ) : Prop := Finance.kStar θ Rh Rs + μ / (1 - θ) < k

theorem M44_1_iff {θ Rh Rs k μ : ℝ} (hθ : θ < 1) : M44_1 θ Rh Rs k μ ↔ Finance.riskGain θ Rh Rs k + μ < 0 :=
  (Finance.bad_deterred_iff hθ).symm

def M44_2 (θ Rh Rs k : ℝ) : Prop :=
  (θ * Rh < Rs → Finance.riskGain θ Rh Rs k - Finance.putValue θ k < 0) ∧
    (θ < 1 → k < Finance.kStar θ Rh Rs → 0 < Finance.riskGain θ Rh Rs k)

theorem M44_2_iff (θ Rh Rs k : ℝ) : M44_2 θ Rh Rs k ↔ True :=
  iff_true_intro ⟨fun h => Insurance.ratedLevy_deters h, fun hθ hk => Insurance.flatLevy_hazard hθ hk⟩

end M44

end Market
end Clauses
end Lex
