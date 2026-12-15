import Lex.PropertyII
import Lex.TaxBases
import Lex.Criminal
import Lex.SharesGain

open Finset

namespace Lex.Transitions

open Contract

section Anticipation

def privX (v p L r : ℝ) : ℝ := v - p * (1 - r) * L

def socX (v p L : ℝ) : ℝ := v - p * L

theorem privX_zero (v p L : ℝ) : privX v p L 0 = socX v p L := by
  unfold privX socX; ring

theorem privX_eq (v p L r : ℝ) : privX v p L r = socX v p L + p * r * L := by
  unfold privX socX; ring

theorem invests_noRelief_iff (v p L y : ℝ) : y ≤ privX v p L 0 ↔ y ≤ socX v p L := by
  rw [privX_zero]

noncomputable def surplus (v p L r y : ℝ) : ℝ := if y ≤ privX v p L r then socX v p L else y

theorem surplus_zero (v p L y : ℝ) : surplus v p L 0 y = max (socX v p L) y := by
  unfold surplus
  rw [privX_zero]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (not_le.1 h).le).symm

theorem surplus_le (v p L r y : ℝ) : surplus v p L r y ≤ surplus v p L 0 y := by
  rw [surplus_zero]
  unfold surplus
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem relief_overinvests {v p L r y : ℝ} (hsoc : socX v p L < y) (hpriv : y ≤ privX v p L r) :
    surplus v p L r y < surplus v p L 0 y := by
  rw [surplus_zero, max_eq_right hsoc.le]
  unfold surplus
  simp only [hpriv, ↓reduceIte]
  exact hsoc

theorem band_nonempty {v p L r : ℝ} (hp : 0 < p) (hL : 0 < L) (hr : 0 < r) : socX v p L < privX v p L r := by
  rw [privX_eq]
  have := mul_pos (mul_pos hp hr) hL
  linarith

noncomputable def paid (v p L r y : ℝ) : ℝ := if y ≤ privX v p L r then r * L else 0

theorem holder_le (v p L r y : ℝ) :
    max (privX v p L r) y ≤ max (socX v p L) y + p * paid v p L r y := by
  unfold paid
  split_ifs with h
  · rw [max_eq_left h, privX_eq]
    have e : p * (r * L) = p * r * L := by ring
    have := le_max_left (socX v p L) y
    linarith
  · rw [max_eq_right (not_le.1 h).le, mul_zero, add_zero]
    exact le_max_right _ _

theorem kaplow_role_lottery {φ : ℝ → ℝ} (hφ : Chooser φ) {v p L r y t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    φ (max (privX v p L r) y) + (p * φ (t - paid v p L r y) + (1 - p) * φ t) ≤
      φ (max (socX v p L) y + p * paid v p L r y) + φ (t - p * paid v p L r y) := by
  have h1 := hφ.1 (holder_le v p L r y)
  have h2 := Contract.jensen2 hφ (a := t - paid v p L r y) (b := t) hp0 hp1
  have e : p * (t - paid v p L r y) + (1 - p) * t = t - p * paid v p L r y := by ring
  rw [e] at h2
  linarith

theorem kaplow_strict {v p L r y t : ℝ} (hsoc : socX v p L < y) (hpriv : y ≤ privX v p L r) :
    max (privX v p L r) y + (p * (t - paid v p L r y) + (1 - p) * t) <
      (max (socX v p L) y + p * paid v p L r y) + (t - p * paid v p L r y) := by
  have hp : paid v p L r y = r * L := by unfold paid; simp only [hpriv, ↓reduceIte]
  rw [hp, max_eq_left hpriv, max_eq_right hsoc.le, privX_eq]
  have e : p * (r * L) = p * r * L := by ring
  nlinarith

theorem kaplow_id (v p L r y t : ℝ) :
    max (privX v p L r) y + (t - p * paid v p L r y) ≤ max (socX v p L) y + t := by
  have := holder_le v p L r y
  linarith

theorem transfer_needed :
    min (max (socX 3 (1 / 2) 4) 0) 2 + min 10 2 <
      min (max (privX 3 (1 / 2) 4 (1 / 2)) 0) 2 +
        (1 / 2 * min (10 - paid 3 (1 / 2) 4 (1 / 2) 0) 2 + (1 - 1 / 2) * min 10 2) := by
  norm_num [socX, privX, paid]

end Anticipation

section Assurance

theorem compensated_revokes_iff (G R : ℝ) : 0 < G - R ↔ R < G := by
  constructor <;> intro h <;> linarith

theorem uncompensated_overrevokes {G R : ℝ} (hG : 0 < G) (hGR : G < R) : 0 < G - 0 ∧ G - R < 0 := by
  constructor <;> linarith

end Assurance

section Grandfathering

noncomputable def gfCost (P E : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) : ℝ := ∑ t ∈ P, if t ∈ E then h else c t

noncomputable def effSet (P : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) : Finset ℕ := P.filter fun t => h < c t

theorem gf_term_le {P E : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} {t : ℕ} (ht : t ∈ P) :
    (if t ∈ effSet P h c then h else c t) ≤ (if t ∈ E then h else c t) := by
  simp only [effSet, Finset.mem_filter]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact h1.2.le
  · push Not at h1
    exact h1 ht
  · exact le_rfl

theorem gfCost_opt (P E : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) : gfCost P (effSet P h c) h c ≤ gfCost P E h c :=
  Finset.sum_le_sum fun _ ht => gf_term_le ht

theorem effSet_initial {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hc : Antitone c) {t t' : ℕ} (ht : t ∈ effSet P h c)
    (hle : t' ≤ t) (ht' : t' ∈ P) : t' ∈ effSet P h c := by
  simp only [effSet, Finset.mem_filter] at ht ⊢
  exact ⟨ht', ht.2.trans_le (hc hle)⟩

theorem permanent_lt {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    gfCost P (effSet P h c) h c < gfCost P P h c := by
  refine Finset.sum_lt_sum (fun _ hs => gf_term_le hs) ⟨t, ht, ?_⟩
  have hn : t ∉ effSet P h c := by
    simp only [effSet, Finset.mem_filter, not_and, not_lt]
    exact fun _ => hlt.le
  simp only [hn, ht, ↓reduceIte]
  exact hlt

theorem permanent_grandfathering_not_justified_of_sharesGain {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lP lE : C.Law} (hS : Contract.SharesGain C G lP lE) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b)
    (hP : ∀ s, Contract.total C G lP s = κ s - gfCost P P h c)
    (hE : ∀ s, Contract.total C G lE s = κ s - gfCost P (effSet P h c) h c) {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    ¬ C.Justified lP :=
  hS.costlier_not_justified hout hP hE (permanent_lt ht hlt)

theorem permanent_grandfathering_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} (hT : Transfers C G) {lP lE : C.Law} (hlE : lE ∈ C.feasible) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b)
    (hP : ∀ s, total C G lP s = κ s - gfCost P P h c)
    (hE : ∀ s, total C G lE s = κ s - gfCost P (effSet P h c) h c) {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    ¬ C.Justified lP :=
  permanent_grandfathering_not_justified_of_sharesGain
    (hT.sharesGain hlE fun s => by rw [hP s, hE s]; linarith [permanent_lt (h := h) ht hlt]) hout hP hE ht hlt

end Grandfathering

section Sunset

noncomputable def sunsetCost (m τ D c k : ℝ) : ℝ := if τ ≤ m then c * (min m (τ + D) - τ) else k + c * D

theorem sunset_le_of_lapsed {m τ D c k : ℝ} (hτ : τ ≤ m) (hc : 0 ≤ c) : sunsetCost m τ D c k ≤ c * D := by
  unfold sunsetCost
  simp only [hτ, ↓reduceIte]
  have : min m (τ + D) - τ ≤ D := by have := min_le_right m (τ + D); linarith
  exact mul_le_mul_of_nonneg_left this hc

theorem sunset_lt_of_lapsed {m τ D c k : ℝ} (hτ : τ ≤ m) (hm : m < τ + D) (hc : 0 < c) :
    sunsetCost m τ D c k < c * D := by
  unfold sunsetCost
  simp only [hτ, ↓reduceIte]
  rw [min_eq_left hm.le]
  exact mul_lt_mul_of_pos_left (by linarith) hc

theorem sunset_extra {m τ D c k : ℝ} (hτ : m < τ) : sunsetCost m τ D c k - c * D = k := by
  unfold sunsetCost
  simp only [not_le.2 hτ, ↓reduceIte]
  ring

theorem sunset_better_iff {ι : Type*} (S : Finset ι) (π τ : ι → ℝ) (m D c k : ℝ) :
    ∑ i ∈ S, π i * sunsetCost m (τ i) D c k ≤ ∑ i ∈ S, π i * (c * D) ↔
      ∑ i ∈ S, π i * (if τ i ≤ m then 0 else k) ≤
        ∑ i ∈ S, π i * (if τ i ≤ m then c * (τ i + D - min m (τ i + D)) else 0) := by
  have e : ∀ i ∈ S, π i * sunsetCost m (τ i) D c k - π i * (c * D) =
      π i * (if τ i ≤ m then 0 else k) - π i * (if τ i ≤ m then c * (τ i + D - min m (τ i + D)) else 0) := by
    intro i _
    unfold sunsetCost
    split_ifs <;> ring
  rw [← sub_nonpos, ← Finset.sum_sub_distrib, Finset.sum_congr rfl e, Finset.sum_sub_distrib, sub_nonpos]

end Sunset

section Promulgation

theorem unpublished_sanction_not_justified {W : World} {C : Contract W} {S : DueProcess.Sanctions C}
    (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S) {l : C.Law} (hr : S.Retroactive l) :
    ¬ C.Justified l := fun h => by
  obtain ⟨s, b, hlt⟩ := hr
  exact absurd (DueProcess.nulla_poena hA hC h s b) (not_le.2 hlt)

theorem seen_margin_lt {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E]
    (T : DueProcess.Trial C E) (r : Finset E) {π : ℝ} (hπ : π < 1) (hm : 0 < Criminal.margin T r) :
    π * Criminal.margin T r < Criminal.margin T r := by
  nlinarith

def Deterred (π m S g : ℝ) : Prop := g ≤ π * m * S

theorem deterred_mono {π π' m S g : ℝ} (hππ : π ≤ π') (hm : 0 ≤ m) (hS : 0 ≤ S) (h : Deterred π m S g) :
    Deterred π' m S g := by
  unfold Deterred at *
  have : π * m * S ≤ π' * m * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hππ hm) hS
  linarith

def Chilled (a S u : ℝ) : Prop := u < a * S

theorem clear_no_chill {S u : ℝ} (hu : 0 ≤ u) : ¬ Chilled 0 S u := by
  unfold Chilled; simp [hu]

theorem vague_chills {a S : ℝ} (ha : 0 < a) (hS : 0 < S) : 0 < a * S / 2 ∧ Chilled a S (a * S / 2) := by
  unfold Chilled
  have := mul_pos ha hS
  constructor <;> linarith

open Classical in

noncomputable def chillLoss {ι : Type*} (A : Finset ι) (u : ι → ℝ) (a S : ℝ) : ℝ :=
  ∑ i ∈ A.filter (fun i => Chilled a S (u i)), u i

theorem chillLoss_mono {ι : Type*} (A : Finset ι) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {a a' S : ℝ} (haa : a ≤ a')
    (hS : 0 ≤ S) : chillLoss A u a S ≤ chillLoss A u a' S := by
  classical
  unfold chillLoss
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hu i)
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨h1, lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right haa hS)⟩

end Promulgation

section Legacy

theorem legacy_liability {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g c k : ℝ} (hk : 0 ≤ k)
    (hck : c ≤ (n + 1) * k) (hg : c ≤ g) :
    n * φ (w - k) + φ (w + g - k) ≤ n * φ w + φ (w + g - c) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total k c with hkc | hck'
  · have := Chooser.gain_loss_weighted hφ (α := 1) (β := (n : ℝ)) (x₁ := w + g - c) (y₁ := w + g - k) (x₂ := w)
      (y₂ := w - k) zero_le_one hn (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hφ.1 (show w - k ≤ w by linarith)) hn
    have h2 := hφ.1 (show w + g - k ≤ w + g - c by linarith)
    linarith

theorem legacy_id_gain (n : ℕ) (w g c k : ℝ) :
    (n * w + (w + g - c)) - (n * (w - k) + (w + g - k)) = (n + 1) * k - c := by
  ring

theorem legacy_capped {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g m kr k' : ℝ} (hk' : 0 ≤ k')
    (hmk : m ≤ (n + 1) * k') (hg : m ≤ g) :
    n * φ (w - (kr + k')) + φ (w + g - (kr + k')) ≤ n * φ (w - kr) + φ (w + g - m - kr) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total k' m with hkm | hmk'
  · have := Chooser.gain_loss_weighted hφ (α := 1) (β := (n : ℝ)) (x₁ := w + g - m - kr) (y₁ := w + g - (kr + k'))
      (x₂ := w - kr) (y₂ := w - (kr + k')) zero_le_one hn (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hφ.1 (show w - (kr + k') ≤ w - kr by linarith)) hn
    have h2 := hφ.1 (show w + g - (kr + k') ≤ w + g - m - kr by linarith)
    linarith

theorem legacy_no_gain_split {n : ℕ} {w c k : ℝ} (hkc : k < c) (hck : c < (n + 1) * k) :
    w - c < w - k ∧ 0 < (n * w + (w + 0 - c)) - (n * (w - k) + (w + 0 - k)) := by
  rw [legacy_id_gain]
  constructor <;> linarith

end Legacy

section RetroAmnesty

theorem prospective_beats_retro {φ : ℝ → ℝ} (hφ : Chooser φ) {q w x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * φ (w - x) + (1 - q) * φ w ≤ φ (w - q * x) := by
  have := Contract.jensen2 hφ (a := w - x) (b := w) hq0 hq1
  have e : q * (w - x) + (1 - q) * w = w - q * x := by ring
  rw [e] at this
  exact this

theorem retro_id_eq (q w x : ℝ) : q * (w - x) + (1 - q) * w = w - q * x := by ring

noncomputable def evadeCost (q θ ρ t f : ℝ) : ℝ := q * min (t * (1 - θ)) (ρ * (t + f)) + (1 - q) * (ρ * (t + f))

theorem evadeCost_zero (θ ρ t f : ℝ) : evadeCost 0 θ ρ t f = ρ * (t + f) := by
  unfold evadeCost; ring

theorem evadeCost_le {q θ ρ t f : ℝ} (hq : 0 ≤ q) : evadeCost q θ ρ t f ≤ ρ * (t + f) := by
  unfold evadeCost
  have := mul_le_mul_of_nonneg_left (min_le_right (t * (1 - θ)) (ρ * (t + f))) hq
  linarith

theorem evadeCost_lt {q θ ρ t f : ℝ} (hq : 0 < q) (h : t * (1 - θ) < ρ * (t + f)) :
    evadeCost q θ ρ t f < ρ * (t + f) := by
  unfold evadeCost
  rw [min_eq_left h.le]
  nlinarith

theorem bar_deters {θ ρ t f : ℝ} (h : t ≤ ρ * (t + f)) : t ≤ evadeCost 0 θ ρ t f := by
  rw [evadeCost_zero]; exact h

theorem discretion_unravels {θ ρ t f : ℝ} (hθ : 0 < θ) (ht : 0 < t) : evadeCost 1 θ ρ t f < t := by
  unfold evadeCost
  have h1 : min (t * (1 - θ)) (ρ * (t + f)) ≤ t * (1 - θ) := min_le_left _ _
  have h2 : t * (1 - θ) < t := by nlinarith
  linarith

theorem oneOff_better_iff (R qb F : ℝ) : 0 < R - qb * F ↔ qb * F < R := by
  constructor <;> intro h <;> linarith

end RetroAmnesty

section Capitalized

noncomputable def priceN (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ) : ℝ := ∑ t ∈ range N, (1 - τ t) * ρ / (1 + i) ^ (t + 1)

noncomputable def revenuePV (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ) : ℝ := ∑ t ∈ range N, τ t * ρ / (1 + i) ^ (t + 1)

theorem holder_loss_path (ρ i : ℝ) (τ : ℕ → ℝ) (N : ℕ) :
    priceN ρ i (fun _ => 0) N - priceN ρ i τ N = revenuePV ρ i τ N := by
  unfold priceN revenuePV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

noncomputable def price (ρ i τ : ℝ) : ℝ := (1 - τ) * ρ / i

theorem holder_bears_all (ρ i τ : ℝ) : price ρ i 0 - price ρ i τ = τ * ρ / i := by
  unfold price; ring

theorem later_buyer_return {ρ i τ : ℝ} (hi : i ≠ 0) (hτ : τ ≠ 1) (hρ : ρ ≠ 0) : (1 - τ) * ρ / price ρ i τ = i := by
  unfold price
  have h1 : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  field_simp

theorem deferral_neutral (x i : ℝ) (d : ℕ) (hi : 1 + i ≠ 0) : x * (1 + i) ^ d / (1 + i) ^ d = x := by
  field_simp

end Capitalized

theorem x18_transition_basis_free (V B B' rA r τ : ℝ) :
    TaxBases.switchVal V B r τ - TaxBases.retroKeep V B rA r τ =
      TaxBases.switchVal V B' r τ - TaxBases.retroKeep V B' rA r τ := by
  rw [TaxBases.retrospective_neutral, TaxBases.retrospective_neutral]

namespace Models

open Worlds.Space4

def reform (s : Fin 4) : Prop := s.val < 2

instance (s : Fin 4) : Decidable (reform s) := inferInstanceAs (Decidable (s.val < 2))

noncomputable def wK (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 13 else 14) else if b = 1 then (if l then 0 else if reform s then -4 else 0) else 0

theorem wK_value (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wK l s b) =
      if l then 4 * φ 13 + 12 * φ 0 else 4 * φ 14 + 2 * φ (-4) + 10 * φ 0 := by
  cases l <;> simp [wK, reform, Fin.sum_univ_four] <;> ring

theorem kaplow_consistent :
    (spaceC Bool Set.univ wK fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wK fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wK fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wK fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wK fun _ _ => 2).Superior true false := by
    refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, id, chooser_id,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wK_value, wK_value]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have key := gain_loss hφ (x := -4) (g := 4) (y := 14) (d := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at key
      have h0 : φ (-4) ≤ φ 0 := hφ.1 (by norm_num)
      linarith
    · rw [spaceC_value hT, spaceC_value hT, wK_value, wK_value]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    spaceC_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

noncomputable def wS (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 3 else 0) else (if l then 5 else 6)

theorem wS_value (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wS l s b) = if l then 4 * φ 3 + 12 * φ 5 else 4 * φ 0 + 12 * φ 6 := by
  cases l <;> simp [wS, Fin.sum_univ_four] <;> ring

theorem gains_consistent :
    (spaceC Bool Set.univ wS fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wS fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wS fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wS fun _ _ => 2).Superior true false := by
    refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, fun x => min x 3, chooser_min 3,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT, wS_value, wS_value]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have key := Contract.share_loss hφ (n := 3) (by norm_num) (wL := 0) (wG := 6) (x := 3) (by norm_num) (by norm_num)
      norm_num at key
      linarith
    · rw [spaceC_value hT, spaceC_value hT,
        show (∑ s : Fin 4, ∑ b : B4, min (wS false s b) 3) = _ from wS_value (fun x => min x 3) false,
        show (∑ s : Fin 4, ∑ b : B4, min (wS true s b) 3) = _ from wS_value (fun x => min x 3) true]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

noncomputable def wU (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then (if reform s then 0 else 8) else (if reform s then 3 else 7))
  else if b = 1 then (if l then 8 else if reform s then 4 else 8) else 0

theorem wU_value (φ : ℝ → ℝ) (l : Bool) :
    ∑ s : Fin 4, ∑ b : B4, φ (wU l s b) =
      if l then 6 * φ 8 + 10 * φ 0 else 2 * φ 3 + 2 * φ 7 + 2 * φ 4 + 2 * φ 8 + 8 * φ 0 := by
  cases l <;> simp [wU, reform, Fin.sum_univ_four] <;> ring

theorem uninsurable_split :
    (spaceC Bool Set.univ wU fun _ _ => 2).Justified true ∧
      (spaceC Bool Set.univ wU fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT, wU_value, wU_value]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min 3) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT,
        show (∑ s : Fin 4, ∑ b : B4, min (wU false s b) 3) = _ from wU_value (fun x => min x 3) false,
        show (∑ s : Fin 4, ∑ b : B4, min (wU true s b) 3) = _ from wU_value (fun x => min x 3) true]
      norm_num

end Models

@[deprecated (since := "2026-12-11")] alias jensen2 := Contract.jensen2
@[deprecated (since := "2026-12-11")] alias share_loss := Contract.share_loss

end Lex.Transitions
