import Lex.SocialInsurance
import Lex.SharesGain

namespace Lex.EqualityII

open Finset

section CoateLoury

noncomputable def clNext (F : ℝ → ℝ) (ω πs σ belief : ℝ) : ℝ :=
  F ((if πs ≤ belief then ω else 0) + σ)

noncomputable def clPath (F : ℝ → ℝ) (ω πs : ℝ) (σ : ℕ → ℝ) (b0 : ℝ) : ℕ → ℝ
  | 0 => clNext F ω πs (σ 0) b0
  | n + 1 => clNext F ω πs (σ (n + 1)) (clPath F ω πs σ b0 n)

theorem bad_persists {F : ℝ → ℝ} {ω πs b0 : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hb : b0 < πs) :
    ∀ t, clPath F ω πs (fun _ => 0) b0 t = 0 := by
  intro t
  induction t with
  | zero => simp [clPath, clNext, not_le.2 hb, hF0]
  | succ n ih => simp [clPath, clNext, ih, not_le.2 hπ, hF0]

theorem good_persists {F : ℝ → ℝ} {ω πs b0 : ℝ} (hgood : πs ≤ F ω) (hb : πs ≤ b0) :
    ∀ t, clPath F ω πs (fun _ => 0) b0 t = F ω := by
  intro t
  induction t with
  | zero => simp [clPath, clNext, hb]
  | succ n ih => simp [clPath, clNext, ih, hgood]

theorem temporary_moves {F : ℝ → ℝ} {ω πs σ₀ b0 : ℝ} (hb : b0 < πs) (hσ : πs ≤ F σ₀) (hgood : πs ≤ F ω) :
    clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ ∧
    ∀ t, clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (t + 1) = F ω := by
  have h0 : clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ := by
    simp [clPath, clNext, not_le.2 hb]
  refine ⟨h0, fun t => ?_⟩
  induction t with
  | zero =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0) = F ω
    rw [h0]
    simp [clNext, hσ]
  | succ n ih =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (n + 1)) = F ω
    rw [ih]
    simp [clNext, hgood]

theorem temporary_cost {F : ℝ → ℝ} {ω πs σ₀ b0 : ℝ} (hb : b0 < πs) (N : ℕ) :
    ∑ t ∈ range (N + 1), (if t = 0 then σ₀ else 0) * clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 t =
      σ₀ * F σ₀ := by
  rw [Finset.sum_range_succ']
  have h0 : clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ := by
    simp [clPath, clNext, not_le.2 hb]
  simp [h0]

theorem too_small_fails {F : ℝ → ℝ} {ω πs σ₀ b0 : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hb : b0 < πs)
    (hσ : F σ₀ < πs) : ∀ t, clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (t + 1) = 0 := by
  have h0 : clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0 = F σ₀ := by
    simp [clPath, clNext, not_le.2 hb]
  intro t
  induction t with
  | zero =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 0) = 0
    rw [h0]
    simp [clNext, not_le.2 hσ, hF0]
  | succ n ih =>
    show clNext F ω πs _ (clPath F ω πs (fun t => if t = 0 then σ₀ else 0) b0 (n + 1)) = 0
    rw [ih]
    simp [clNext, not_le.2 hπ, hF0]

theorem patronization {F : ℝ → ℝ} (hF : Monotone F) {ω g g' : ℝ} (hω : 0 ≤ ω) (hg : g' ≤ g) :
    F (ω * g') ≤ F (ω * g) :=
  hF (mul_le_mul_of_nonneg_left hg hω)

theorem patronization_strict {F : ℝ → ℝ} (hF : StrictMono F) {ω g g' : ℝ} (hω : 0 < ω) (hg : g' < g) :
    F (ω * g') < F (ω * g) :=
  hF (mul_lt_mul_of_pos_left hg hω)

theorem preference_raises_iff {F : ℝ → ℝ} (hF : StrictMono F) {ω g g' : ℝ} (hω : 0 < ω) :
    F (ω * g) < F (ω * g') ↔ g < g' := by
  rw [hF.lt_iff_lt]
  constructor
  · intro h
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hω.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left h hω

theorem preference_must_stay {F : ℝ → ℝ} {ω g' πs : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hlow : F (ω * g') < πs) :
    ∀ t, clPath F ω πs (fun _ => 0) (F (ω * g')) t = 0 :=
  bad_persists hF0 hπ hlow

end CoateLoury

section Targeting

end Targeting

section Indirect

theorem screenLoss_eq {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool)
    (hd : ∀ i ∈ I, d i = true → c ≤ θ i) :
    Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i)) - Lex.matchSurplus I θ c d =
      ∑ i ∈ I, (if d i = false ∧ c ≤ θ i then θ i - c else 0) := by
  unfold Lex.matchSurplus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : c ≤ θ i
  · cases hdi : d i
    · simp [h]
    · simp [h]
  · cases hdi : d i
    · simp [h]
    · exact absurd (hd i hi hdi) h

theorem necessary_criterion_unbeaten {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) {d : ι → Bool}
    (hd : ∀ i, d i = decide (c ≤ θ i)) (d' : ι → Bool) :
    Lex.matchSurplus I θ c d' ≤ Lex.matchSurplus I θ c d := by
  have : d = fun i => decide (c ≤ θ i) := funext hd
  rw [this]
  exact Lex.individual_beats_group I θ c d'

end Indirect

section Accommodation

theorem mandate_deters_hiring {v w a : ℝ} (ha : 0 < a) : v - w - a < v - w := by linarith

theorem fund_neutral (v w a : ℝ) : v - w - a + a = v - w := by ring

theorem passthrough_wage (v a : ℝ) : v - (v - a) = a := by ring

theorem reasonable_iff (base gain cost : ℝ) : base ≤ base + gain - cost ↔ cost ≤ gain := by
  constructor <;> intro h <;> linarith

theorem cheapest_adaptation {α : Type*} {A : Finset α} (hA : A.Nonempty) (κ : α → ℝ) (gain : ℝ) :
    ∃ x₀ ∈ A, ∀ x ∈ A, gain - κ x ≤ gain - κ x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := A.exists_min_image κ hA
  exact ⟨x₀, hx₀, fun x hx => by linarith [hmin x hx]⟩

end Accommodation

section Categories

theorem categories_mid {φ : ℝ → ℝ} (hφ : Chooser φ) (u P : ℝ) :
    φ (u + 2 * P) + φ u ≤ φ (u + P) + φ (u + P) := by
  have h := EqualRights.chooser_mid hφ (u + 2 * P) u
  have e : (u + 2 * P + u) / 2 = u + P := by ring
  rw [e] at h
  linarith

end Categories

section Veil

variable {W : World} {C : Contract W}

theorem stuck_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lM : C.Law} {x0 Sbad Sgood K : ℝ} (hS : Contract.SharesGain C G lN lM)
    (hN : Contract.Surplus C G k0 lN (x0 + Sbad)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hK : K < Sgood - Sbad) : ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hMs hout (by linarith)

theorem stuck_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lM : C.Law}
    {x0 Sbad Sgood K : ℝ} (hT : Contract.Transfers C G) (hM : lM ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 + Sbad)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hK : K < Sgood - Sbad) : ¬ C.Justified lN :=
  stuck_not_justified_of_sharesGain (hT.sharesGain hM fun s => by rw [hN s, hMs s]; linarith) hN hMs hout hK

theorem permanentPreference_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lP lM : C.Law} {x0 Sp Sgood K : ℝ} (hS : Contract.SharesGain C G lP lM)
    (hP : Contract.Surplus C G k0 lP (x0 + Sp)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) (hlt : Sp < Sgood - K) : ¬ C.Justified lP :=
  hS.not_justified_of_surplus hP hMs hout (by linarith)

theorem permanentPreference_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lP lM : C.Law} {x0 Sp Sgood K : ℝ} (hT : Contract.Transfers C G) (hM : lM ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Sp)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) (hlt : Sp < Sgood - K) : ¬ C.Justified lP :=
  permanentPreference_not_justified_of_sharesGain (hT.sharesGain hM fun s => by rw [hP s, hMs s]; linarith) hP hMs
    hout hlt

theorem groupTarget_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lG lI : C.Law} {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hS : Contract.SharesGain C G lG lI)
    (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < c) ∨ (D (g i₀) = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  hS.not_justified_of_surplus hG hI hout (by
    have := Lex.individual_beats_group_strict (θ := θ) (c := c) (d := fun i => D (g i)) hi₀ herr
    linarith)

theorem groupTarget_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : Contract.Transfers C G) (hlI : lI ∈ C.feasible)
    (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < c) ∨ (D (g i₀) = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  groupTarget_not_justified_of_sharesGain g D (hT.sharesGain hlI fun s => by
    rw [hG s, hI s]; linarith [Lex.individual_beats_group_strict (θ := θ) (c := c) (d := fun i => D (g i)) hi₀ herr])
    hG hI hout hi₀ herr

theorem proxy_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lZ lA : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d d' : ι → Bool}
    (hS : Contract.SharesGain C G lZ lA) (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hAs : Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d'))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b)
    (hlt : Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c d') : ¬ C.Justified lZ :=
  hS.not_justified_of_surplus hZ hAs hout (by linarith)

theorem proxy_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lA : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d d' : ι → Bool} (hT : Contract.Transfers C G)
    (hA : lA ∈ C.feasible) (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hAs : Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d'))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b)
    (hlt : Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c d') : ¬ C.Justified lZ :=
  proxy_not_justified_of_sharesGain (hT.sharesGain hA fun s => by rw [hZ s, hAs s]; linarith) hZ hAs hout hlt

theorem proxyByGroup_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lZ lI : C.Law} {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (g : ι → κ)
    (D : κ → Bool) (hdg : ∀ i, d i = D (g i)) (hS : Contract.SharesGain C G lZ lI)
    (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lZ := by
  have hd : d = fun i => D (g i) := funext hdg
  subst hd
  exact groupTarget_not_justified_of_sharesGain g D hS hZ hI hout hi₀ herr

theorem proxyByGroup_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (g : ι → κ) (D : κ → Bool)
    (hdg : ∀ i, d i = D (g i)) (hT : Contract.Transfers C G) (hlI : lI ∈ C.feasible)
    (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lZ :=
  proxyByGroup_not_justified_of_sharesGain g D hdg (hT.sharesGain hlI fun s => by
    rw [hZ s, hI s]; linarith [Lex.individual_beats_group_strict (θ := θ) (c := c) (d := d) hi₀ herr])
    hZ hI hout hi₀ herr

theorem ownCost_not_justified {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lT ∧ ¬ C.Justified lT :=
  Insurance.traitRating_not_justified τ ρ hT hB hbud hout hb₀ hdiff hf

theorem unconditionalDuty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lU lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ}
    (hS : Contract.SharesGain C G lU lR)
    (hU : Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hcost : gain i₀ < cost i₀) : ¬ C.Justified lU :=
  hS.not_justified_of_surplus hU hRs hout (by
    have := Lex.individual_beats_group_strict (θ := fun i => gain i - cost i) (c := 0) (d := fun _ => true) hi₀ (Or.inl ⟨rfl, show gain i₀ - cost i₀ < 0 by linarith⟩)
    linarith)

theorem unconditionalDuty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} (hT : Contract.Transfers C G) (hR : lR ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hcost : gain i₀ < cost i₀) : ¬ C.Justified lU :=
  unconditionalDuty_not_justified_of_sharesGain (hT.sharesGain hR fun s => by
    rw [hU s, hRs s]; linarith [Lex.individual_beats_group_strict (θ := fun i => gain i - cost i) (c := 0) (d := fun _ => true) hi₀ (Or.inl ⟨rfl, show gain i₀ - cost i₀ < 0 by linarith⟩)])
    hU hRs hout hi₀ hcost

theorem kindAccommodation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lK lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ}
    (kindOf : ι → Kind) (D : Kind → Bool) (hS : Contract.SharesGain C G lK lR)
    (hK : Contract.Surplus C G k0 lK
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) :
    ¬ C.Justified lK :=
  hS.not_justified_of_surplus hK hRs hout (by
    have := Lex.individual_beats_group_strict (θ := fun i => gain i - cost i) (c := 0) (d := fun i => D (kindOf i)) hi₀ herr
    linarith)

theorem kindAccommodation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lK lR : C.Law}
    {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ} (kindOf : ι → Kind) (D : Kind → Bool)
    (hT : Contract.Transfers C G) (hR : lR ∈ C.feasible)
    (hK : Contract.Surplus C G k0 lK
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) :
    ¬ C.Justified lK :=
  kindAccommodation_not_justified_of_sharesGain kindOf D (hT.sharesGain hR fun s => by
    rw [hK s, hRs s]; linarith [Lex.individual_beats_group_strict (θ := fun i => gain i - cost i) (c := 0) (d := fun i => D (kindOf i)) hi₀ herr])
    hK hRs hout hi₀ herr

theorem inKind_not_justified [Nonempty C.State] {lK lC : C.Law} {b₀ : W.Being} {u a : ℝ} (hC : lC ∈ C.feasible)
    (hK : ∀ s, C.welfare lK s b₀ = C.welfare lC s b₀ - a + u)
    (hrest : ∀ s b, b ≠ b₀ → C.welfare lK s b = C.welfare lC s b) (hua : u < a) : ¬ C.Justified lK := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact Contract.not_justified_of_unharmed hC (fun s b hb => (hrest s b hb).le) (fun s => by rw [hK s]; linarith)
    ⟨s₀, by rw [hK s₀]; linarith⟩

theorem assignedRecord_not_justified {lA lO : C.Law} {b₀ : W.Being} (hO : lO ∈ C.feasible)
    (hrest : ∀ s b, b ≠ b₀ → C.welfare lA s b ≤ C.welfare lO s b) (hb : ∀ s, C.welfare lA s b₀ ≤ C.welfare lO s b₀)
    {s₀ : C.State} (hlt : C.welfare lA s₀ b₀ < C.welfare lO s₀ b₀) : ¬ C.Justified lA :=
  Contract.not_justified_of_unharmed hO hrest hb ⟨s₀, hlt⟩

theorem categories_superior {lO lK : C.Law} {h k : W.Being} (hne : h ≠ k) (hch : C.chance h = C.chance k)
    {u P π : ℝ} (hP : 0 ≤ P) (hπ : 0 < π) [Nonempty C.State]
    (hO : ∀ s, C.welfare lO s h = u + 2 * P ∧ C.welfare lO s k = u)
    (hK : ∀ s, C.welfare lK s h = u + P ∧ C.welfare lK s k = u + P + π)
    (hrest : ∀ s b, b ≠ h → b ≠ k → C.welfare lO s b ≤ C.welfare lK s b) : C.Superior lK lO := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Contract.superior_of_pair hne hch (fun s => ?_) hrest ?_
  · obtain ⟨h1, h2⟩ := hO s
    obtain ⟨h3, h4⟩ := hK s
    refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
    · rw [h2, h3]; linarith
    · rw [h2, h4]; linarith
    · rw [h1, h2, h3, h4]; linarith
  · refine ⟨s₀, ?_⟩
    obtain ⟨h1, h2⟩ := hO s₀
    obtain ⟨h3, h4⟩ := hK s₀
    rw [h1, h2, h3, h4]
    linarith

theorem proxyCategory_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lP lK : C.Law} {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hS : Contract.SharesGain C G lP lK)
    (hP : Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))))
    (hKs : Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < 0) ∨ (D (g i₀) = false ∧ 0 < θ i₀)) : ¬ C.Justified lP :=
  groupTarget_not_justified_of_sharesGain g D hS hP hKs hout hi₀ herr

theorem proxyCategory_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lP lK : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : Contract.Transfers C G) (hK : lK ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))))
    (hKs : Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < 0) ∨ (D (g i₀) = false ∧ 0 < θ i₀)) : ¬ C.Justified lP :=
  proxyCategory_not_justified_of_sharesGain g D (hT.sharesGain hK fun s => by
    rw [hP s, hKs s]; linarith [Lex.individual_beats_group_strict (θ := θ) (c := 0) (d := fun i => D (g i)) hi₀ herr])
    hP hKs hout hi₀ herr

theorem separation_not_justified {lS lI : C.Law} {b₀ : W.Being} (hI : lI ∈ C.feasible)
    (hle : ∀ s b, C.welfare lS s b ≤ C.welfare lI s b) {s₀ : C.State}
    (hlt : C.welfare lS s₀ b₀ < C.welfare lI s₀ b₀) : ¬ C.Justified lS :=
  Contract.not_justified_of_better hI hle ⟨s₀, b₀, hlt⟩

end Veil

namespace Models

open Classical
open Worlds.Kinds (worldK mkF mkF_badMinority not_superior_mkF)

theorem cl_example :
    (∀ t, clPath (fun x => x / 2) 1 (1 / 4) (fun _ => 0) 0 t = 0) ∧
    (∀ t, clPath (fun x => x / 2) 1 (1 / 4) (fun t => if t = 0 then 1 / 2 else 0) 0 (t + 1) = 1 / 2) ∧
    (∀ N, ∑ t ∈ range (N + 1), (if t = 0 then (1 / 2 : ℝ) else 0) *
      clPath (fun x => x / 2) 1 (1 / 4) (fun t => if t = 0 then 1 / 2 else 0) 0 t = 1 / 8) ∧
    ((fun x : ℝ => x / 2) (1 * (1 / 4)) < (fun x : ℝ => x / 2) (1 * (1 / 2))) ∧
    (∀ t, clPath (fun x => x / 2) 1 (1 / 4) (fun _ => 0) ((fun x : ℝ => x / 2) (1 * (1 / 4))) t = 0) := by
  refine ⟨bad_persists (by norm_num) (by norm_num) (by norm_num), fun t => ?_, fun N => ?_, by norm_num,
    preference_must_stay (by norm_num) (by norm_num) (by norm_num)⟩
  · have := (temporary_moves (F := fun x : ℝ => x / 2) (ω := 1) (πs := 1 / 4) (σ₀ := 1 / 2) (b0 := 0)
      (by norm_num) (by norm_num) (by norm_num)).2 t
    exact this.trans (by norm_num)
  · rw [temporary_cost (F := fun x : ℝ => x / 2) (ω := 1) (πs := 1 / 4) (σ₀ := 1 / 2) (b0 := 0) (by norm_num) N]
    norm_num

theorem screen_example :
    Lex.matchSurplus (Finset.univ : Finset (Fin 3)) ![3, 2, 0] 1 (fun i => decide ((1 : ℝ) ≤ ![3, 2, 0] i)) -
      Lex.matchSurplus (Finset.univ : Finset (Fin 3)) ![3, 2, 0] 1 ![true, false, false] = 1 := by
  rw [screenLoss_eq _ _ _ _ (fun i _ hi => by fin_cases i <;> simp_all)]
  simp [Fin.sum_univ_three]
  norm_num

inductive LS

  | surplus

  | equal
  deriving DecidableEq

noncomputable def wS : LS → Fin 3 → Fin 3 → ℝ
  | .surplus, _, b => if b = 1 then 0 else 3
  | .equal, _, b => if b = 1 then 1 else 2

noncomputable abbrev cS : Contract worldK := mkF LS Set.univ wS (fun _ _ _ => True)

theorem split_results : cS.Justified .surplus ∧ cS.Justified .equal ∧ BadMinority cS := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wS, Fin.sum_univ_three])
  · cases l'
    · exact not_superior_mkF (chooser_min 1) (by norm_num [wS, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _

inductive LK

  | own

  | fund
  deriving DecidableEq

noncomputable def wK : LK → Fin 3 → Fin 3 → ℝ
  | .own, _, b => if b = 1 then 1 else 2
  | .fund, _, _ => 5 / 3

noncomputable abbrev cK : Contract worldK := mkF LK Set.univ wK (fun _ _ _ => True)

instance : Nonempty cK.State := ⟨(0 : Fin 3)⟩

theorem k_results : cK.Superior .fund .own ∧ ¬ cK.Justified .own ∧ cK.Justified .fund ∧ BadMinority cK := by
  have h := ownCost_not_justified (C := cK) (G := Finset.univ) (lT := LK.own) (lB := LK.fund) (a := 2) (q := 1 / 3)
    (fun b : Fin 3 => decide (b = 1)) (fun x : Bool => if x then (1 : ℝ) else 0)
    (fun s b _ => by fin_cases b <;> norm_num [wK])
    (fun s b _ => by norm_num [wK])
    (by norm_num [Fin.sum_univ_three])
    (fun s b hb => absurd (Finset.mem_univ b) hb) (b₀ := (1 : Fin 3)) (Finset.mem_univ _) (by norm_num)
    (Set.mem_univ _)
  refine ⟨h.1, h.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact not_superior_mkF (chooser_min (5 / 3)) (by norm_num [wK, Fin.sum_univ_three, min_def])
  · exact Contract.superior_irrefl _

inductive LC

  | kind

  | cash
  deriving DecidableEq

noncomputable def wC : LC → Fin 3 → Fin 3 → ℝ
  | .kind, _, _ => 2
  | .cash, _, b => if b = 1 then 1 else 2

noncomputable abbrev cK2 : Contract worldK := mkF LC Set.univ wC (fun _ _ _ => True)

theorem k2_results : cK2.Justified .kind ∧ ¬ cK2.Justified .cash ∧ BadMinority cK2 := by
  have hle : ∀ s b, wC .cash s b ≤ wC .kind s b := fun s b => by fin_cases b <;> norm_num [wC]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_better (l' := LC.kind) (Set.mem_univ _) hle
    ⟨0, 1, by norm_num [wC]⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hle

inductive LR

  | own

  | assigned
  deriving DecidableEq

noncomputable def wR : LR → Fin 3 → Fin 3 → ℝ
  | .own, _, _ => 2
  | .assigned, _, b => if b = 1 then 1 else 2

noncomputable abbrev cR : Contract worldK := mkF LR Set.univ wR (fun _ _ _ => True)

theorem r_results : ¬ cR.Justified .assigned ∧ cR.Justified .own ∧ BadMinority cR := by
  have hle : ∀ s b, wR .assigned s b ≤ wR .own s b := fun s b => by fin_cases b <;> norm_num [wR]
  refine ⟨assignedRecord_not_justified (C := cR) (b₀ := 1) (s₀ := 0) (Set.mem_univ LR.own)
    (fun s b _ => hle s b) (fun s => hle s 1) (by norm_num [wR]), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hle

noncomputable def wR2 : LR → Fin 3 → Fin 3 → ℝ
  | .own, _, b => if b = 0 then -1 else 2
  | .assigned, _, b => if b = 2 then 2 else 1

noncomputable abbrev cR2 : Contract worldK := mkF LR Set.univ wR2 (fun _ _ _ => True)

theorem r2_results : cR2.Superior .assigned .own ∧ ¬ cR2.Justified .own ∧ cR2.Justified .assigned ∧
    BadMinority cR2 := by
  have hsup : cR2.Superior .assigned .own := by
    refine Contract.superior_of_pair (x := (1 : Fin 3)) (y := (0 : Fin 3)) (by decide) rfl (fun s => ?_)
      (fun s b h1 h0 => ?_) ⟨0, by norm_num [wR2]⟩
    · refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩ <;> norm_num [wR2]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wR2]
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact not_superior_mkF chooser_id (by norm_num [wR2, Fin.sum_univ_three])
  · exact Contract.superior_irrefl _

inductive LCat

  | open

  | cats
  deriving DecidableEq

noncomputable def wCat : LCat → Fin 3 → Fin 3 → ℝ
  | .open, _, b => if b = 0 then 2 else if b = 1 then 0 else 1
  | .cats, _, b => if b = 1 then 3 / 2 else 1

noncomputable abbrev cC : Contract worldK := mkF LCat Set.univ wCat (fun _ _ _ => True)

instance : Nonempty cC.State := ⟨(0 : Fin 3)⟩

theorem c_results : cC.Superior .cats .open ∧ ¬ cC.Justified .open ∧ cC.Justified .cats ∧ BadMinority cC := by
  have hsup : cC.Superior .cats .open :=
    categories_superior (C := cC) (h := (0 : Fin 3)) (k := (1 : Fin 3)) (u := 0) (P := 1) (π := 1 / 2)
      (by decide) rfl (by norm_num) (by norm_num) (fun s => by norm_num [wCat]) (fun s => by norm_num [wCat])
      (fun s b h0 h1 => by
        fin_cases b
        · exact absurd rfl h0
        · exact absurd rfl h1
        · norm_num [wCat])
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact not_superior_mkF chooser_id (by norm_num [wCat, Fin.sum_univ_three])
  · exact Contract.superior_irrefl _

inductive LF

  | sep

  | indiv
  deriving DecidableEq

noncomputable def wF : LF → Fin 3 → Fin 3 → ℝ
  | .sep, _, b => if b = 1 then 1 else 2
  | .indiv, _, _ => 2

noncomputable abbrev cF : Contract worldK := mkF LF Set.univ wF (fun _ _ _ => True)

theorem f_results : ¬ cF.Justified .sep ∧ cF.Justified .indiv ∧ BadMinority cF := by
  have hle : ∀ s b, wF .sep s b ≤ wF .indiv s b := fun s b => by fin_cases b <;> norm_num [wF]
  refine ⟨separation_not_justified (C := cF) (b₀ := 1) (s₀ := 0) (Set.mem_univ LF.indiv) hle (by norm_num [wF]),
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _

end Models

@[deprecated (since := "2026-12-11")] alias groupRule_best := Lex.groupRule_best

end Lex.EqualityII
