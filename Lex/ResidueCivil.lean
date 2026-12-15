import Lex.CareErrorsShips
import Lex.CostlyTransfers
import Lex.General.Shared

open Finset

namespace Lex.ResidueCivil

open CareErrors CareErrorsShips

section Diversified

variable {W : World} {C : Contract W}

def Diversified (C : Contract W) (base κ : W.Being → ℝ) (SC : C.Law → ℝ) : Prop :=
  (∀ b, 0 < κ b) ∧ ∀ l s b, C.welfare l s b = base b - κ b * SC l

theorem diversified_superior {base κ : W.Being → ℝ} {SC : C.Law → ℝ} (h : Diversified C base κ SC) {lA lB : C.Law}
    (hlt : SC lB < SC lA) (hf : lB ∈ C.feasible) (s0 : C.State) (b0 : W.Being) :
    C.Superior lB lA ∧ ¬ C.Justified lA := by
  have hp : C.ParetoBetter lB lA := by
    refine ⟨fun s b => ?_, s0, b0, ?_⟩
    · rw [h.2 lA s b, h.2 lB s b]
      have := mul_le_mul_of_nonneg_left hlt.le (h.1 b).le
      linarith
    · rw [h.2 lA s0 b0, h.2 lB s0 b0]
      have := mul_lt_mul_of_pos_left hlt (h.1 b0)
      linarith
  have hs := Contract.superior_of_paretoBetter hp
  exact ⟨hs, Contract.not_justified_of_superior hf hs⟩

theorem diversified_tie {base κ : W.Being → ℝ} {SC : C.Law → ℝ} (h : Diversified C base κ SC) {lA lB : C.Law}
    (he : SC lA = SC lB) : ¬ C.Superior lA lB ∧ ¬ C.Superior lB lA :=
  BenchmarkGaps.samePath_tie fun s b => by rw [h.2 lA s b, h.2 lB s b, he]

end Diversified

section Graded

noncomputable def propLiab (L f₁ f₂ : ℝ) : ℝ := if f₁ + f₂ = 0 then 0 else f₁ / (f₁ + f₂) * (L * (f₁ + f₂))

theorem propLiab_eq {L f₁ f₂ : ℝ} (h1 : 0 ≤ f₁) (h2 : 0 ≤ f₂) : propLiab L f₁ f₂ = L * f₁ := by
  unfold propLiab
  split_ifs with h
  · have : f₁ = 0 := by linarith
    rw [this, mul_zero]
  · field_simp

noncomputable def priv (a π : ℝ) (lia : ℝ → ℝ) (f : ℝ) : ℝ := -(a * f - f ^ 2 / 2) + π * lia f

theorem br_linear (a π m K g : ℝ) :
    priv a π (fun f => m * f + K) (a - π * m) ≤ priv a π (fun f => m * f + K) g := by
  unfold priv
  nlinarith [sq_nonneg (g - (a - π * m))]

theorem br_prop (a π L f₂ g : ℝ) (hf2 : 0 ≤ f₂) (hg : 0 ≤ g) (ha : 0 ≤ a - π * L) :
    priv a π (fun f => propLiab L f f₂) (a - π * L) ≤ priv a π (fun f => propLiab L f f₂) g := by
  have e : ∀ x, 0 ≤ x → priv a π (fun f => propLiab L f f₂) x = priv a π (fun f => L * f + 0) x := by
    intro x hx; simp only [priv]; rw [propLiab_eq hx hf2, add_zero]
  rw [e _ ha, e _ hg]
  exact br_linear a π L 0 g

theorem br_const (a π L α f₂ g : ℝ) :
    priv a π (fun f => α * (L * (f + f₂))) (a - π * (α * L)) ≤ priv a π (fun f => α * (L * (f + f₂))) g := by
  have e : (fun f => α * (L * (f + f₂))) = fun f => (α * L) * f + α * L * f₂ := by funext f; ring
  rw [e]; exact br_linear a π (α * L) _ g

noncomputable def social (a L f₁ f₂ : ℝ) : ℝ := -(a * f₁ - f₁ ^ 2 / 2) - (a * f₂ - f₂ ^ 2 / 2) + L * (f₁ + f₂)

theorem social_excess (a L f₁ f₂ : ℝ) :
    social a L f₁ f₂ - social a L (a - L) (a - L) = ((f₁ - (a - L)) ^ 2 + (f₂ - (a - L)) ^ 2) / 2 := by
  unfold social; ring

theorem fault_beats_constant {a L π α : ℝ} (hL : 0 < L) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    social a L (a - π * L) (a - π * L) < social a L (a - π * (α * L)) (a - π * ((1 - α) * L)) := by
  have e1 := social_excess a L (a - π * L) (a - π * L)
  have e2 := social_excess a L (a - π * (α * L)) (a - π * ((1 - α) * L))
  have k1 : (a - π * (α * L) - (a - L)) ^ 2 - (a - π * L - (a - L)) ^ 2 =
      L ^ 2 * (π * (1 - α) * (2 - π - π * α)) := by ring
  have k2 : (a - π * ((1 - α) * L) - (a - L)) ^ 2 - (a - π * L - (a - L)) ^ 2 =
      L ^ 2 * (π * α * (2 - π - π * (1 - α))) := by ring
  have hL2 : 0 < L ^ 2 := by positivity
  have p1 : 0 ≤ π * (1 - α) * (2 - π - π * α) :=
    mul_nonneg (mul_nonneg hπ0.le (by linarith)) (by nlinarith)
  have p2 : 0 ≤ π * α * (2 - π - π * (1 - α)) :=
    mul_nonneg (mul_nonneg hπ0.le hα0) (by nlinarith)
  have hsum : 0 < π * (1 - α) * (2 - π - π * α) + π * α * (2 - π - π * (1 - α)) := by
    have e : π * (1 - α) * (2 - π - π * α) + π * α * (2 - π - π * (1 - α)) =
        π * (2 - π - 2 * π * (α * (1 - α))) := by ring
    rw [e]
    refine mul_pos hπ0 ?_
    have hq : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    nlinarith
  nlinarith [mul_pos hL2 hsum]

theorem fault_beats_equal {a L π : ℝ} (hL : 0 < L) (hπ0 : 0 < π) (hπ1 : π ≤ 1) :
    social a L (a - π * L) (a - π * L) < social a L (a - π * (1 / 2 * L)) (a - π * ((1 - 1 / 2) * L)) :=
  fault_beats_constant hL hπ0 hπ1 (by norm_num) (by norm_num)

theorem fault_efficient (a L : ℝ) : a - 1 * L = a - L := by ring

theorem no_passThrough_idle (a L α : ℝ) : a - 0 * (α * L) = a - 0 * L := by ring

end Graded

section GradedVeil

variable {W : World} {C : Contract W}

theorem graded_fault_superior {base κ : W.Being → ℝ} {SC : C.Law → ℝ} (h : Diversified C base κ SC)
    {lF lK : C.Law} {a L π α : ℝ} (hF : SC lF = social a L (a - π * L) (a - π * L))
    (hK : SC lK = social a L (a - π * (α * L)) (a - π * ((1 - α) * L))) (hL : 0 < L) (hπ0 : 0 < π) (hπ1 : π ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf : lF ∈ C.feasible) (s0 : C.State) (b0 : W.Being) :
    C.Superior lF lK ∧ ¬ C.Justified lK :=
  diversified_superior h (by rw [hF, hK]; exact fault_beats_constant hL hπ0 hπ1 hα0 hα1) hf s0 b0

end GradedVeil

namespace Bin

open CareErrorsShips.Bin

variable (M : CareErrorsShips.Bin)

theorem nonempty_of_subadditive (hE : ShipsEfficient M.c₁ M.c₂ M.N₁ M.N₂ M.F true true) (hβ0 : 0 ≤ M.β)
    (hβ1 : M.β ≤ 1) (hp : 0 ≤ M.p₀₀) (h10 : 0 ≤ M.ε₁) (h11 : M.ε₁ ≤ 1) (h20 : 0 ≤ M.ε₂) (h21 : M.ε₂ ≤ 1)
    (hL : 0 ≤ M.L) (hp12 : 0 < M.p₁₂) (hsub : M.p₁₂ ≤ M.p₁ + M.p₂) : ∃ α, M.Keeps α := by
  refine ⟨(M.p₁₂ - M.p₂) / M.p₁₂, M.causal_keeps hE hβ0 hβ1 hp h10 h11 h20 h21 hL ?_ ?_⟩
  · rw [div_mul_cancel₀ _ hp12.ne']
  · have : (1 - (M.p₁₂ - M.p₂) / M.p₁₂) * M.p₁₂ = M.p₂ := by field_simp; ring
    rw [this]; linarith

theorem empty_needs_superadditive (hE : ShipsEfficient M.c₁ M.c₂ M.N₁ M.N₂ M.F true true) (hβ0 : 0 ≤ M.β)
    (hβ1 : M.β ≤ 1) (hp : 0 ≤ M.p₀₀) (h10 : 0 ≤ M.ε₁) (h11 : M.ε₁ ≤ 1) (h20 : 0 ≤ M.ε₂) (h21 : M.ε₂ ≤ 1)
    (hL : 0 ≤ M.L) (hp12 : 0 < M.p₁₂) (hno : ∀ α, ¬ M.Keeps α) : M.p₁ + M.p₂ < M.p₁₂ := by
  by_contra h
  obtain ⟨α, hα⟩ := nonempty_of_subadditive M hE hβ0 hβ1 hp h10 h11 h20 h21 hL hp12 (not_lt.1 h)
  exact hno α hα

noncomputable def fine1 (α t : ℝ) (y₁ y₂ : Bool) : ℝ :=
  M.c₁ y₁ + M.N₁ y₁ y₂ + α * M.F y₁ y₂ + t * (sh M.ε₁ y₁ * sh M.ε₂ y₂ * M.p₁₂)

noncomputable def fine2 (α t : ℝ) (y₁ y₂ : Bool) : ℝ :=
  M.c₂ y₂ + M.N₂ y₁ y₂ + (1 - α) * M.F y₁ y₂ + t * (sh M.ε₁ y₁ * sh M.ε₂ y₂ * M.p₁₂)

def KeepsFine (α t : ℝ) : Prop := Torts.Nash (fine1 M α t) (fine2 M α t) true true

theorem keepsFine_iff {α t : ℝ} : KeepsFine M α t ↔
    M.k₁ ≤ (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂) +
        (1 - M.ε₁) * M.ε₂ * M.p₁₂ * t ∧
      M.k₂ ≤ (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂) +
        (1 - M.ε₂) * M.ε₁ * M.p₁₂ * t := by
  unfold KeepsFine Torts.Nash
  have e1 : fine1 M α t false true - fine1 M α t true true = -M.k₁ +
      ((1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂) +
        (1 - M.ε₁) * M.ε₂ * M.p₁₂ * t) := by
    simp only [fine1, c₁, N₁, F, sh, Bool.false_eq_true, ite_false, ite_true]; ring
  have e2 : fine2 M α t true false - fine2 M α t true true = -M.k₂ +
      ((1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂) +
        (1 - M.ε₂) * M.ε₁ * M.p₁₂ * t) := by
    simp only [fine2, c₂, N₂, F, sh, Bool.false_eq_true, ite_false, ite_true]; ring
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [h1 false], by linarith [h2 false]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun y => ?_, fun y => ?_⟩
    · cases y
      · linarith
      · exact le_rfl
    · cases y
      · linarith
      · exact le_rfl

theorem fine_restores (hP1 : 0 < (1 - M.ε₁) * M.ε₂ * M.p₁₂) (hP2 : 0 < (1 - M.ε₂) * M.ε₁ * M.p₁₂) (α : ℝ) :
    ∃ t, 0 ≤ t ∧ KeepsFine M α t := by
  set A1 := (1 - M.ε₁) * M.L * ((1 - M.ε₂) * (M.p₁ - M.β * M.p₀₀) + M.ε₂ * α * M.p₁₂)
  set A2 := (1 - M.ε₂) * M.L * ((1 - M.ε₁) * (M.p₂ - (1 - M.β) * M.p₀₀) + M.ε₁ * (1 - α) * M.p₁₂)
  refine ⟨max 0 (max ((M.k₁ - A1) / ((1 - M.ε₁) * M.ε₂ * M.p₁₂)) ((M.k₂ - A2) / ((1 - M.ε₂) * M.ε₁ * M.p₁₂))),
    le_max_left _ _, (keepsFine_iff M).2 ⟨?_, ?_⟩⟩
  · have h : (M.k₁ - A1) / ((1 - M.ε₁) * M.ε₂ * M.p₁₂) ≤ max 0 (max ((M.k₁ - A1) / ((1 - M.ε₁) * M.ε₂ * M.p₁₂))
        ((M.k₂ - A2) / ((1 - M.ε₂) * M.ε₁ * M.p₁₂))) := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hP1] at h
    linarith
  · have h : (M.k₂ - A2) / ((1 - M.ε₂) * M.ε₁ * M.p₁₂) ≤ max 0 (max ((M.k₁ - A1) / ((1 - M.ε₁) * M.ε₂ * M.p₁₂))
        ((M.k₂ - A2) / ((1 - M.ε₂) * M.ε₁ * M.p₁₂))) := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hP2] at h
    linarith

end Bin

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) {w kC kD : ℝ} (hC : 0 < kC) (hCD : kC ≤ kD) :
    kD * (φ w - φ (w - kC)) ≤ kC * (φ w - φ (w - kD)) :=
  Chooser.drop_ratio hφ w hC.le hCD

section Burden2

variable {W : World} {C : Contract W}

open Classical in

structure Burden2 (C : Contract W) where
  claim : C.State → Prop
  claimant : W.Being
  defendant : W.Being
  ne : claimant ≠ defendant
  onClaimant : C.Law
  onDefendant : C.Law
  feasC : onClaimant ∈ C.feasible
  w : ℝ
  kC : ℝ
  kD : ℝ
  kC_pos : 0 < kC
  chance_eq : C.chance claimant = C.chance defendant
  welC_cl : ∀ s, C.welfare onClaimant s claimant = w - if claim s then kC else 0
  welC_df : ∀ s, C.welfare onClaimant s defendant = w
  welD_cl : ∀ s, C.welfare onDefendant s claimant = w
  welD_df : ∀ s, C.welfare onDefendant s defendant = w - if claim s then 0 else kD
  other : ∀ s b, b ≠ claimant → b ≠ defendant → C.welfare onClaimant s b = C.welfare onDefendant s b

namespace Burden2

open Classical

variable (B : Burden2 C)

noncomputable def PV : ℝ := ∑ s ∈ C.states, if B.claim s then C.prob s else 0

noncomputable def PN : ℝ := ∑ s ∈ C.states, if B.claim s then 0 else C.prob s

theorem PV_nonneg : 0 ≤ B.PV := sum_nonneg fun s _ => by split_ifs <;> first | exact (C.prob_pos s).le | exact le_rfl

theorem PN_nonneg : 0 ≤ B.PN := sum_nonneg fun s _ => by split_ifs <;> first | exact (C.prob_pos s).le | exact le_rfl

theorem outside {s : C.State} {b : W.Being} (hb : b ∉ ({B.claimant, B.defendant} : Finset W.Being)) :
    C.welfare B.onClaimant s b = C.welfare B.onDefendant s b :=
  General.Shared.welfare_eq_of_not_mem_pair B.other hb

theorem delta_eq (φ : ℝ → ℝ) : C.delta {B.claimant, B.defendant} φ B.onClaimant B.onDefendant =
    C.chance B.claimant * (B.PN * (φ B.w - φ (B.w - B.kD)) - B.PV * (φ B.w - φ (B.w - B.kC))) := by
  unfold Contract.delta PN PV
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair B.ne, B.welC_cl, B.welC_df, B.welD_cl, B.welD_df, ← B.chance_eq]
  by_cases h : B.claim s <;> simp [h] <;> ring

theorem superior (hk : B.kC ≤ B.kD) (hlt : B.PV * B.kC < B.PN * B.kD) :
    C.Superior B.onClaimant B.onDefendant := by
  refine Contract.superior_of_delta _ (fun _ _ hb => B.outside hb) (fun φ hφ => ?_) ?_
  · rw [delta_eq]
    refine mul_nonneg (C.chance_pos _).le ?_
    have hc := chord hφ (w := B.w) B.kC_pos hk
    have hA : 0 ≤ φ B.w - φ (B.w - B.kC) := sub_nonneg.2 (hφ.1 (by linarith [B.kC_pos]))
    have hB : 0 ≤ φ B.w - φ (B.w - B.kD) := sub_nonneg.2 (hφ.1 (by linarith [B.kC_pos]))
    have hD : 0 < B.kD := B.kC_pos.trans_le hk
    have hPV := B.PV_nonneg
    have h1 : B.PV * (φ B.w - φ (B.w - B.kC)) * B.kD ≤ B.PV * B.kC * (φ B.w - φ (B.w - B.kD)) := by
      nlinarith [mul_le_mul_of_nonneg_left hc hPV]
    have h2 : B.PV * B.kC * (φ B.w - φ (B.w - B.kD)) ≤ B.PN * B.kD * (φ B.w - φ (B.w - B.kD)) :=
      mul_le_mul_of_nonneg_right hlt.le hB
    have h3 : B.PV * (φ B.w - φ (B.w - B.kC)) * B.kD ≤ B.PN * (φ B.w - φ (B.w - B.kD)) * B.kD := by nlinarith
    have := le_of_mul_le_mul_right h3 hD
    linarith
  · rw [delta_eq]
    simp only [id]
    have : B.PN * (B.w - (B.w - B.kD)) - B.PV * (B.w - (B.w - B.kC)) = B.PN * B.kD - B.PV * B.kC := by ring
    rw [this]
    exact mul_pos (C.chance_pos _) (by linarith)

theorem not_justified_onDefendant (hk : B.kC ≤ B.kD) (hlt : B.PV * B.kC < B.PN * B.kD) :
    ¬ C.Justified B.onDefendant :=
  Contract.not_justified_of_superior B.feasC (B.superior hk hlt)

end Burden2

end Burden2

theorem passes_of_half {p kA kB : ℝ} (hA : 0 ≤ kA) (hAB : kA ≤ kB) (hp : 1 / 2 ≤ p) :
    (1 - p) * kA ≤ p * kB := by nlinarith

theorem passes_below_half {kA kB : ℝ} (hA : 0 < kA) (hAB : kA < kB) :
    kA / (kA + kB) < 1 / 2 ∧ (1 - kA / (kA + kB)) * kA = kA / (kA + kB) * kB := by
  have hs : 0 < kA + kB := by linarith
  refine ⟨by rw [div_lt_iff₀ hs]; linarith, by field_simp; ring⟩

theorem cover_fails {D c v lam : ℝ} (hDc : D < c) (hcv : c < v) (hlam : 1 ≤ lam) : c - D < lam * (v - D) := by
  nlinarith

namespace V90

open Worlds Tab3

noncomputable def wV (l : Bool) (s b : Fin 3) : ℝ :=
  if b = s then (if l then -7 / 2 else -1) else if b = s + 1 then (if l then 0 else -3) else -2

theorem wV_nonpos (l : Bool) (s b : Fin 3) : wV l s b ≤ 0 := by unfold wV; split_ifs <;> norm_num

theorem wV_sum (l : Bool) (φ : ℝ → ℝ) (s : Fin 3) :
    ∑ b : Fin 3, φ (wV l s b) = φ (if l then -7 / 2 else -1) + φ (if l then 0 else -3) + φ (-2) := by
  fin_cases s <;> simp [wV, Fin.sum_univ_three] <;> (try ring)

theorem choosers_split : (mk3 Bool wV wV_nonpos).Justified true ∧ (mk3 Bool wV wV_nonpos).Justified false := by
  refine ⟨justified_bool chooser_id ?_, justified_bool (chooser_min (-1)) ?_⟩
  · simp [wV, Fin.sum_univ_three]; norm_num
  · simp [wV, Fin.sum_univ_three]; norm_num

end V90

namespace V183

open Worlds Tab3

noncomputable def wM (l : Bool) (s b : Fin 3) : ℝ :=
  if b = s then (if l then -2 else -3) else if b = s + 1 then (if l then -5 / 2 else -1) else -2

theorem wM_nonpos (l : Bool) (s b : Fin 3) : wM l s b ≤ 0 := by unfold wM; split_ifs <;> norm_num

theorem wM_sum (l : Bool) (φ : ℝ → ℝ) (s : Fin 3) :
    ∑ b : Fin 3, φ (wM l s b) = φ (if l then -2 else -3) + φ (if l then -5 / 2 else -1) + φ (-2) := by
  fin_cases s <;> simp [wM, Fin.sum_univ_three] <;> (try ring)

theorem choosers_split : (mk3 Bool wM wM_nonpos).Justified false ∧ (mk3 Bool wM wM_nonpos).Justified true := by
  refine ⟨justified_bool chooser_id ?_, justified_bool (chooser_min (-2)) ?_⟩
  · simp [wM, Fin.sum_univ_three]; norm_num
  · simp [wM, Fin.sum_univ_three]; norm_num

end V183

section Regime

variable {W : World} {C : Contract W}

theorem regime_gain_sub_loss {G : Finset W.Being} {l l' : C.Law} {τ δ : C.State → W.Being → ℝ}
    (hdec : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + τ s b - δ s b) (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (s : C.State) : Contract.gainOf C G l l' s - Contract.lossOf C G l l' s = ∑ b ∈ G, δ s b := by
  rw [Contract.gainOf_sub_lossOf]
  unfold Contract.total
  rw [← Finset.sum_sub_distrib]
  have : ∑ b ∈ G, (C.welfare l' s b - C.welfare l s b) = ∑ b ∈ G, (δ s b - τ s b) :=
    Finset.sum_congr rfl fun b hb => by rw [hdec s b hb]; ring
  rw [this, Finset.sum_sub_distrib, hτ s, sub_zero]

theorem regime_total_le {G : Finset W.Being} {l l' : C.Law} {τ δ : C.State → W.Being → ℝ}
    (hdec : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + τ s b - δ s b) (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hδ : ∀ s b, 0 ≤ δ s b) (s : C.State) : Contract.total C G l s ≤ Contract.total C G l' s := by
  have := regime_gain_sub_loss hdec hτ s
  rw [Contract.gainOf_sub_lossOf] at this
  have h0 : 0 ≤ ∑ b ∈ G, δ s b := Finset.sum_nonneg fun b _ => hδ s b
  linarith

theorem regime_not_justified {G : Finset W.Being} {l l' : C.Law} {τ δ : C.State → W.Being → ℝ} {lam : ℝ}
    (hT : Contract.CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hdec : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + τ s b - δ s b) (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hcover : ∀ s, (lam - 1) * Contract.lossOf C G l l' s ≤ ∑ b ∈ G, δ s b)
    (hgt : ∃ s, (lam - 1) * Contract.lossOf C G l l' s < ∑ b ∈ G, δ s b) : ¬ C.Justified l := by
  have e : ∀ s, Contract.total C G l' s - Contract.total C G l s = ∑ b ∈ G, δ s b := fun s => by
    rw [← Contract.gainOf_sub_lossOf]; exact regime_gain_sub_loss hdec hτ s
  refine Contract.not_justified_of_costly_total hT hlam hl' hout (fun s => ?_) ?_
  · rw [e s]; exact hcover s
  · obtain ⟨s, hs⟩ := hgt; exact ⟨s, by rw [e s]; exact hs⟩

end Regime

end Lex.ResidueCivil
