import Lex.PropertyII
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.CulturalProperty

open Contract

section Restitution

variable {W : World} {C : Contract W}

theorem stolenWork_owner_wins_of_sharesGain [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    {lKeep lReturn : C.Law} (hS : Contract.SharesGain C {o, bu} lKeep lReturn) {κ : C.State → ℝ} {k a L : ℝ}
    (hka : k < a) (hkL : k < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ s, Contract.total C {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ s, Contract.total C {o, bu} lReturn s = κ s - PropertyII.borne k L) : ¬ C.Justified lKeep :=
  hS.costlier_not_justified hout hK hRt (PropertyII.cheaper_avoider_lt hka hkL)

theorem stolenWork_owner_wins [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    (hT : Transfers C {o, bu}) {lKeep lReturn : C.Law} (hR : lReturn ∈ C.feasible) {κ : C.State → ℝ}
    {k a L : ℝ} (hka : k < a) (hkL : k < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ s, total C {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ s, total C {o, bu} lReturn s = κ s - PropertyII.borne k L) :
    ¬ C.Justified lKeep :=
  stolenWork_owner_wins_of_sharesGain
    (hT.sharesGain hR fun s => by rw [hK s, hRt s]; linarith [PropertyII.cheaper_avoider_lt hka hkL]) hka hkL hout hK
    hRt

def diligencePay (q L r : ℝ) : ℝ := q * L - r

theorem theftPeriod_no_diligence {q r : ℝ} (hr : 0 < r) : diligencePay q 0 r < 0 := by
  unfold diligencePay; linarith

theorem diligenceRule_wider {q0 q1 L r : ℝ} (hq0 : 0 ≤ q0) (hL : 0 ≤ L)
    (h : 0 ≤ diligencePay (q1 - q0) L r) : 0 ≤ diligencePay q1 L r := by
  unfold diligencePay at *; nlinarith [mul_nonneg hq0 hL]

theorem diligenceRule_gap {q0 q1 L r : ℝ} (hlow : (q1 - q0) * L < r) (hhigh : r ≤ q1 * L) :
    diligencePay (q1 - q0) L r < 0 ∧ 0 ≤ diligencePay q1 L r := by
  unfold diligencePay; constructor <;> linarith

theorem registeredStolen_no_best {a : ℝ → ℝ} (ha : StrictAnti a) {c g0 : ℝ} (hc : 0 < c) (T : ℝ) :
    c * a (T + 1) + g0 < c * a T + g0 :=
  PropertyII.registered_no_best ha hc T

end Restitution

section Export

variable {W : World} {C : Contract W}

noncomputable def optionSurplus (vf vd g : ℝ) : ℝ := max vf (vd + g)

theorem option_ge_export (vf vd g : ℝ) : vf ≤ optionSurplus vf vd g := le_max_left _ _

theorem option_ge_ban (vf vd g : ℝ) : vd + g ≤ optionSurplus vf vd g := le_max_right _ _

theorem option_gt_ban {vf vd g : ℝ} (h : vd + g < vf) : vd + g < optionSurplus vf vd g :=
  lt_of_lt_of_le h (le_max_left _ _)

theorem option_retains_iff {vf vd g : ℝ} : optionSurplus vf vd g = vd + g ↔ vf ≤ vd + g := max_eq_right_iff

theorem banNoAccess_not_justified [Nonempty C.State] {lB lE : C.Law} (hE : lE ∈ C.feasible) {o : W.Being}
    (hown : ∀ s, C.welfare lB s o < C.welfare lE s o)
    (hothers : ∀ s b, b ≠ o → C.welfare lB s b ≤ C.welfare lE s b) : ¬ C.Justified lB := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_superior hE
    (superior_of_paretoBetter (paretoBetter_of_one hothers (fun s => (hown s).le) ⟨s₀, hown s₀⟩))

theorem costlyBan_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lB lO : C.Law}
    (hS : Contract.SharesGain C G lB lO) {κ : C.State → ℝ} {vf vd g : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ s, Contract.total C G lB s = κ s + (vd + g))
    (hOt : ∀ s, Contract.total C G lO s = κ s + optionSurplus vf vd g) (hlt : vd + g < vf) : ¬ C.Justified lB :=
  hS.costlier_not_justified hout (x := -(vd + g)) (y := -optionSurplus vf vd g)
    (fun s => by rw [hB s]; ring) (fun s => by rw [hOt s]; ring) (by have := option_gt_ban hlt; linarith)

theorem costlyBan_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : Transfers C G) {lB lO : C.Law}
    (hO : lO ∈ C.feasible) {κ : C.State → ℝ} {vf vd g : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ s, total C G lB s = κ s + (vd + g)) (hOt : ∀ s, total C G lO s = κ s + optionSurplus vf vd g)
    (hlt : vd + g < vf) : ¬ C.Justified lB :=
  costlyBan_not_justified_of_sharesGain
    (hT.sharesGain hO fun s => by rw [hB s, hOt s]; linarith [option_ge_ban vf vd g]) hout hB hOt hlt

theorem spread_four {φ : ℝ → ℝ} (hφ : Chooser φ) (g d : ℝ) :
    φ (g - 4 * d) + 3 * φ g ≤ 4 * φ (g - d) := by
  have := Lex.Contract.spread_n hφ (n := 4) (by norm_num) g d
  norm_num at this
  linarith

end Export

section MoralRights

variable {W : World} {C : Contract W}

theorem nonWaivable_not_justified [Nonempty C.State] {lN lW : C.Law} (hW : lW ∈ C.feasible) {a o : W.Being}
    (ha : ∀ s, C.welfare lN s a ≤ C.welfare lW s a) (ho : ∀ s, C.welfare lN s o < C.welfare lW s o)
    (hthird : ∀ s b, b ≠ a → b ≠ o → C.welfare lN s b ≤ C.welfare lW s b) : ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_superior hW (superior_of_paretoBetter
    (paretoBetter_of_pair ha (fun s => (ho s).le) hthird ⟨s₀, Or.inr (ho s₀)⟩))

noncomputable def destroyFree (v d : ℝ) : ℝ := if 0 < d then d else v

noncomputable def destroyOffer (v d : ℝ) : ℝ := max v d

theorem offer_ge_free (v d : ℝ) : destroyFree v d ≤ destroyOffer v d := by
  unfold destroyFree destroyOffer
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem offer_ge_ban (v d : ℝ) : v ≤ destroyOffer v d := le_max_left _ _

theorem free_loses {v d : ℝ} (h0 : 0 < d) (hdv : d < v) : destroyFree v d < destroyOffer v d := by
  unfold destroyFree destroyOffer
  rw [max_eq_left hdv.le]
  split_ifs
  exact hdv

theorem ban_loses {v d : ℝ} (h : v < d) : v < destroyOffer v d :=
  lt_of_lt_of_le h (le_max_right _ _)

end MoralRights

section Royalty

def firstPrice (v δ ρ R : ℝ) : ℝ := v + δ * (1 - ρ) * R

theorem royalty_deferred_price (v δ ρ R : ℝ) :
    firstPrice v δ ρ R + δ * ρ * R = firstPrice v δ 0 R := by
  unfold firstPrice; ring

theorem royalty_costly {v δ ρ R c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    firstPrice v δ ρ R + δ * (ρ * R - c) < firstPrice v δ 0 R := by
  unfold firstPrice; nlinarith [mul_pos hδ hc]

theorem royalty_lottery_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x y : ℝ} (hx : x ≤ 0) (hxy : x + y ≤ 0) :
    φ x + φ y ≤ φ 0 + φ 0 :=
  spread_le hφ hx hx (by linarith)

end Royalty

namespace Models

open Worlds.Space4

noncomputable def wRet (l : Bool) (s : Fin 4) (b : B4) : ℝ := if l then 0 else if b = s then -3 else 1

theorem wRet_total (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wRet l s b) = if l then 16 * φ 0 else 4 * φ (-3) + 12 * φ 1 := by
  cases l <;> simp [wRet, Fin.sum_univ_four] <;> ring

theorem compensated_superior :
    (spaceC Bool Set.univ wRet fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wRet fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wRet fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wRet fun _ _ => 2).Superior true false := by
    refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, fun x => min x 0, chooser_min 0,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wRet_total, wRet_total]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := spread_four hφ 1 1
      norm_num at this
      linarith
    · rw [spaceC_value hT, spaceC_value hT]
      simp [wRet, Fin.sum_univ_four]
      norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, spaceC_badMinority⟩

noncomputable def wBan (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 0 else if b = 0 then -1 else 0

theorem banNoAccess_consistent :
    ¬ (spaceC Bool Set.univ wBan fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wBan fun _ _ => 2) := by
  refine ⟨banNoAccess_not_justified (W := sw) (C := spaceC Bool Set.univ wBan fun _ _ => 2) (lE := true)
    (Set.mem_univ _) (o := (0 : B4)) (fun s => ?_) (fun s b hb => ?_), spaceC_badMinority⟩
  · show wBan false s 0 < wBan true s 0
    norm_num [wBan]
  · show wBan false s b ≤ wBan true s b
    simp [wBan, hb]

noncomputable def wBan2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then 0 else if b = 0 then -1 else 1

theorem banAccess_needed : (spaceC Bool Set.univ wBan2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wBan2, Fin.sum_univ_four]

noncomputable def wMR (l : Bool) (_ : Fin 4) (b : B4) : ℝ := if l then (if b = 0 ∨ b = 1 then 1 else 0) else 0

theorem moralRights_consistent :
    ¬ (spaceC Bool Set.univ wMR fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wMR fun _ _ => 2) := by
  refine ⟨nonWaivable_not_justified (W := sw) (C := spaceC Bool Set.univ wMR fun _ _ => 2) (lW := true)
    (Set.mem_univ _) (a := (0 : B4)) (o := (1 : B4)) (fun s => ?_) (fun s => ?_) (fun s b hba hbo => ?_),
    spaceC_badMinority⟩
  · show wMR false s 0 ≤ wMR true s 0
    norm_num [wMR]
  · show wMR false s 1 < wMR true s 1
    norm_num [wMR]
  · show wMR false s b ≤ wMR true s b
    simp [wMR, hba, hbo]

noncomputable def wMR2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if l then (if b = 0 ∨ b = 1 then 1 else -2) else 0

theorem moralRights_needed : (spaceC Bool Set.univ wMR2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wMR2, Fin.sum_univ_four]
    norm_num

noncomputable def wRoy (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if l then (if b = 0 then (if s.val < 2 then -1 else 1) else 0) else 0

theorem wRoy_total (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wRoy l s b) =
      if l then 2 * φ (-1) + 2 * φ 1 + 12 * φ 0 else 16 * φ 0 := by
  cases l <;> simp [wRoy, Fin.sum_univ_four] <;> ring

theorem royalty_consistent :
    (spaceC Bool Set.univ wRoy fun _ _ => 2).Superior false true ∧
      ¬ (spaceC Bool Set.univ wRoy fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wRoy fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wRoy fun _ _ => 2).Superior false true := by
    refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, fun x => min x 0, chooser_min 0,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wRoy_total, wRoy_total]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := royalty_lottery_le hφ (x := -1) (y := 1) (by norm_num) (by norm_num)
      linarith
    · rw [spaceC_value hT, spaceC_value hT]
      simp [wRoy, Fin.sum_univ_four]
  exact ⟨hsup, fun hj => hj.2 false (Set.mem_univ _) hsup, spaceC_badMinority⟩

noncomputable def wRoy2 (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then (if s.val < 2 then -1 else 1) else 0)
  else if b = 1 then (if l then (if s.val < 2 then -1 else 1) else (if s.val < 2 then -2 else 2)) else 0

theorem royalty_needed : (spaceC Bool Set.univ wRoy2 fun _ _ => 2).Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wRoy2, Fin.sum_univ_four]
    norm_num
  · exact superior_irrefl _

end Models

end Lex.CulturalProperty
