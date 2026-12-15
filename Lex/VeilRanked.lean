import Lex.RankedRules
import Lex.PersonalRights
import Lex.Defences
import Lex.CoreInstances
import Lex.RetreatRegion
import Lex.Population
import Lex.General.Thresholds

open Finset Filter

namespace VeilRanked

open Lex

def Region (u q A : ℝ) : Prop := (1 - q) * u < q * A

theorem region_iff_bound {u q A : ℝ} (hu : 0 ≤ u) (hA : 0 < A) : Region u q A ↔ u / (u + A) < q :=
  Chooser.two_error_lt_iff (by linarith)

theorem region_of_nonpos {u q A : ℝ} (hu : u ≤ 0) (hq0 : 0 < q) (hq1 : q ≤ 1) (hA : 0 < A) : Region u q A := by
  unfold Region
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - q) hu, mul_pos hq0 hA]

theorem region_mono {u u' q q' A : ℝ} (h : Region u q A) (huu : u' ≤ u) (hqq : q ≤ q') (hq0 : 0 ≤ q)
    (hq1 : q' ≤ 1) (hA : 0 < A) : Region u' q' A := by
  unfold Region at *
  have h1 : (1 - q') * u' ≤ (1 - q') * u := mul_le_mul_of_nonneg_left huu (by linarith)
  have h2 : q * A ≤ q' * A := mul_le_mul_of_nonneg_right hqq hA.le
  rcases le_total 0 u with hu | hu
  · have h3 : (1 - q') * u ≤ (1 - q) * u := mul_le_mul_of_nonneg_right (by linarith) hu
    linarith
  · have h3 : (1 - q') * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu
    rcases hq0.eq_or_lt with e | hpos
    · subst e
      have : (1 - 0) * u < 0 * A := h
      have h4 : 0 ≤ q' * A := mul_nonneg (by linarith) hA.le
      nlinarith
    · nlinarith [mul_pos (lt_of_lt_of_le hpos hqq) hA]

section Exceptions

variable {W : World} {C : Contract W}

theorem rule_superior_of_region {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    {u : ℝ} (hu : ∀ s, ¬ C.bad s o → hon s ≤ u)
    (hreg : Region u (Contract.pBad C o / Contract.mass C) A) : C.Superior lR lS := by
  refine hE.rule_superior hB hlh ((Contract.honestTotal_le hu).trans_lt ?_)
  have hm := Contract.mass_pos_of_actor (C := C) hE.official
  unfold Region at hreg
  set m := Contract.mass C
  set p := Contract.pBad C o
  have e1 : (m - p) * u = m * ((1 - p / m) * u) := by field_simp
  have e2 : p * A = m * (p / m * A) := by field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hreg hm

theorem certified_permission_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {c e S D : ℝ}
    (hcert : ∀ s, ¬ C.bad s o → hon s ≤ PersonalRights.useGain c e S D)
    (hreg : Region (PersonalRights.useGain c e S D) (Contract.pBad C o / Contract.mass C) A) :
    RankedRules.Verdict C lR lS :=
  RankedRules.verdict_of_superior (rule_superior_of_region hE hB hlh hcert hreg)

theorem certified_bound {c e S D A q : ℝ} (hu : 0 ≤ PersonalRights.useGain c e S D) (hA : 0 < A) :
    Region (PersonalRights.useGain c e S D) q A ↔ PersonalRights.tortureBound c e S D A < q :=
  region_iff_bound hu hA

theorem region_of_unreliable {c e S D A q : ℝ} (hc : 0 ≤ c) (he : (1 - e) * S ≤ D) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hA : 0 < A) : Region (PersonalRights.useGain c e S D) q A :=
  region_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)) hq0 hq1 hA

theorem certified_region_mono {c e e' S D A q q' : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hee : e ≤ e')
    (h : Region (PersonalRights.useGain c e S D) q A) (hqq : q ≤ q') (hq0 : 0 ≤ q) (hq1 : q' ≤ 1) (hA : 0 < A) :
    Region (PersonalRights.useGain c e' S D) q' A := by
  refine region_mono h ?_ hqq hq0 hq1 hA
  unfold PersonalRights.useGain
  exact mul_le_mul_of_nonneg_left (by nlinarith) hc

end Exceptions

theorem verified_residue {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} :
    (∀ c S D A : ℝ, 0 < PersonalRights.useGain c 0 S D → ¬ Region (PersonalRights.useGain c 0 S D) 0 A) ∧
      ∃ (C : Contract (Worlds.pers 3 kd hna)) (lT lB : C.Law) (M : RankedRules.Torture C lT lB),
        ¬ M.Unreliable ∧ BadMinority C ∧ C.Superior lT lB ∧ ¬ C.Justified lB ∧ C.Justified lT := by
  refine ⟨fun c S D A hu h => ?_, RankedRules.Models.bomb_boundary⟩
  unfold Region at h
  linarith

section Private

variable {W : World} {C : Contract W}

theorem private_rescue_rejected {lS lR : C.Law} {p o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR p G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {c e S D : ℝ}
    (hcert : ∀ s, ¬ C.bad s p → hon s ≤ PersonalRights.useGain c e S D)
    (hpo : Contract.pBad C o ≤ Contract.pBad C p) (hA : 0 < A)
    (hreg : Region (PersonalRights.useGain c e S D) (Contract.pBad C o / Contract.mass C) A) :
    RankedRules.Verdict C lR lS := by
  have hm := Contract.mass_pos_of_actor (C := C) hE.official
  refine RankedRules.verdict_of_superior (rule_superior_of_region hE hB hlh hcert ?_)
  refine region_mono hreg le_rfl (div_le_div_of_nonneg_right hpo hm.le)
    (div_nonneg (Finset.sum_nonneg fun s _ => (C.prob_pos s).le) hm.le) ?_ hA
  rw [div_le_one hm]
  exact Contract.pBad_le_mass p

noncomputable def doomGain (c e g D : ℝ) : ℝ := c * ((1 - e) * g - e * D)

theorem doomGain_anti {c e e' g D : ℝ} (hc : 0 ≤ c) (hgD : 0 ≤ g + D) (hee : e ≤ e') :
    doomGain c e' g D ≤ doomGain c e g D := by
  unfold doomGain
  exact mul_le_mul_of_nonneg_left (by nlinarith) hc

theorem unverified_doom_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {c e g D : ℝ}
    (hjudge : ∀ s, ¬ C.bad s o → hon s ≤ doomGain c e g D)
    (hreg : Region (doomGain c e g D) (Contract.pBad C o / Contract.mass C) A) :
    RankedRules.Verdict C lR lS :=
  RankedRules.verdict_of_superior (rule_superior_of_region hE hB hlh hjudge hreg)

theorem doom_bound {c e g D A q : ℝ} (hu : 0 ≤ doomGain c e g D) (hA : 0 < A) :
    Region (doomGain c e g D) q A ↔ doomGain c e g D / (doomGain c e g D + A) < q :=
  region_iff_bound hu hA

theorem verified_doom_residue {c g D : ℝ} {lP lK : C.Law} (hK : lK ∈ C.feasible)
    (hle : ∀ s b, C.welfare lP s b ≤ C.welfare lK s b) (hlt : ∃ s b, C.welfare lP s b < C.welfare lK s b) :
    doomGain c 0 g D = c * g ∧ C.Superior lK lP ∧ ¬ C.Justified lP :=
  ⟨by unfold doomGain; ring, Defences.doomed_anyway hK hle hlt⟩

end Private

theorem containment_from_large_exposure {K E x : ℕ → ℝ} {ℓ : ℝ} (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1))
    (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, x i ≤ E i) :
    (∀ i, x i ≤ K (i + 1)) ∧ ∀ i, ¬ Finance.Fails K x (i + 1) := by
  have h : ∀ i, x i ≤ K (i + 1) := fun i =>
    (hx i).trans ((hE i).trans (mul_le_of_le_one_left (hK i) hℓ))
  exact ⟨h, Finance.fails_contained (h 0)⟩

section Chain

open Classical

variable {W : World} {C : Contract W}

theorem chain_of_large_exposure {G : Finset W.Being} {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ}
    {K xU xE E : ℕ → ℝ} {n : ℕ} {ℓ : ℝ}
    (hU : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * CoreInstances.failed K xU n else 0))
    (hEl : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam * CoreInstances.failed K xE n else 0))
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lU s b) (hspr : ∀ i, K (i + 1) < xU i)
    (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1)) (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, xE i ≤ E i) :
    CoreInstances.Chain C G lU lE fail g gE lam K xU xE n :=
  ⟨hU, hEl, hout, hspr, (containment_from_large_exposure hℓ hK hE hx).1 0⟩

theorem superior_of_large_exposure {G : Finset W.Being} {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ}
    {K xU xE E : ℕ → ℝ} {n : ℕ} {ℓ : ℝ}
    (hU : ∀ s b, b ∈ G → C.welfare lU s b = g - (if fail s then lam * CoreInstances.failed K xU n else 0))
    (hEl : ∀ s b, b ∈ G → C.welfare lE s b = gE - (if fail s then lam * CoreInstances.failed K xE n else 0))
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lU s b) (hspr : ∀ i, K (i + 1) < xU i)
    (hℓ : ℓ ≤ 1) (hK : ∀ i, 0 ≤ K (i + 1)) (hE : ∀ i, E i ≤ ℓ * K (i + 1)) (hx : ∀ i, xE i ≤ E i)
    (hlam : 0 ≤ lam) (hgE : gE ≤ g) (hcost : g - gE ≤ lam * n)
    (hmean : Contract.mass C * (g - gE) < (∑ s ∈ C.states with fail s, C.prob s) * (lam * n))
    (hG : G.Nonempty) (hlE : lE ∈ C.feasible) : C.Superior lE lU ∧ ¬ C.Justified lU :=
  (chain_of_large_exposure hU hEl hout hspr hℓ hK hE hx).superior hlam hgE hcost hmean hG hlE

end Chain

theorem fine_cannot_bind {F g : ℝ} (hF : 0 ≤ F) (hg : 0 < g) : min F 0 = 0 ∧ min F 0 < g := by
  rw [min_eq_right hF]
  exact ⟨rfl, hg⟩

noncomputable def valFines (φ : ℝ → ℝ) (w π H : ℝ) : ℝ := φ w + (π * φ (w - H) + (1 - π) * φ w)

noncomputable def valConf (φ : ℝ → ℝ) (w L : ℝ) : ℝ := φ (w - L) + φ w

theorem confinement_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w π H ≤ valConf φ w L) ↔ L ≤ π * H :=
  (Lex.General.Thresholds.le_iff_of_mean (x := w - H) (y := w) (z := w - L) one_pos hπ0 hπ1 fun φ => by
    unfold valFines valConf; ring).trans
    (by constructor <;> intro h <;> linarith)

theorem fines_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    (∀ φ : ℝ → ℝ, Chooser φ → valConf φ w L ≤ valFines φ w π H) ↔ π = 0 ∨ H ≤ L := by
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_le] at hn
    obtain ⟨hπ, hHL⟩ := hn
    have hpos : 0 < π := lt_of_le_of_ne hπ0 (Ne.symm hπ)
    have := h _ (chooser_min (w - L))
    simp only [valFines, valConf, min_self, min_eq_right (by linarith : w - L ≤ w),
      min_eq_left (by linarith : w - H ≤ w - L)] at this
    nlinarith
  · rintro (rfl | hHL) φ hφ
    · simp only [valFines, valConf]
      have := hφ.1 (by linarith : w - L ≤ w)
      linarith
    · simp only [valFines, valConf]
      have h1 := hφ.1 (by linarith : w - L ≤ w - H)
      have h2 := hφ.1 (by linarith : w - L ≤ w)
      nlinarith [mul_le_mul_of_nonneg_left h1 hπ0, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - π)]

theorem confinement_split_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    (¬ (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w π H ≤ valConf φ w L) ∧
        ¬ (∀ φ : ℝ → ℝ, Chooser φ → valConf φ w L ≤ valFines φ w π H)) ↔
      π * H < L ∧ L < H ∧ 0 < π := by
  rw [confinement_iff hπ0 hπ1, fines_iff hπ0 hπ1 hL, not_le, not_or, not_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, lt_of_le_of_ne hπ0 (Ne.symm h2)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ne_of_gt h3, h2⟩

theorem confinement_vs_fines {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    ((∀ φ : ℝ → ℝ, Chooser φ → valFines φ w π H ≤ valConf φ w L) ↔ L ≤ π * H) ∧
      ((∀ φ : ℝ → ℝ, Chooser φ → valConf φ w L ≤ valFines φ w π H) ↔ π = 0 ∨ H ≤ L) ∧
      (π * H < L → L < H → 0 < π →
        valConf id w L < valFines id w π H ∧
          valFines (fun x => min x (w - L)) w π H < valConf (fun x => min x (w - L)) w L) := by
  refine ⟨confinement_iff hπ0 hπ1, fines_iff hπ0 hπ1 hL, fun h1 h2 h3 => ⟨?_, ?_⟩⟩
  · simp only [valFines, valConf, id]
    nlinarith
  · simp only [valFines, valConf, min_self, min_eq_right (by linarith : w - L ≤ w),
      min_eq_left (by linarith : w - H ≤ w - L)]
    nlinarith

section Retreat

variable {W : World} {C : Contract W}

open RetreatRegion in

theorem retreat_safe {lS lR : C.Law} {att vic : C.State → W.Being} {f w : ℝ}
    (h : RetreatAt C lS lR att vic 0 f w w) (hf : 0 ≤ f) : C.Prefers lR lS := by
  rw [retreat_prefers_iff h le_rfl hf, zero_mul]
  exact mul_nonneg hf foughtMass_nonneg

theorem retreat_with_bystanders {lS lS' lR : C.Law} (h : C.Prefers lR lS)
    (hby : ∀ s b, C.welfare lS' s b ≤ C.welfare lS s b) : C.Prefers lR lS' :=
  Contract.prefers_trans h (Contract.prefers_of_le hby)

end Retreat

noncomputable def mandateGap (φ : ℝ → ℝ) (a c u z : ℝ) : ℝ := (φ u - φ z) - (φ a - φ (a - c))

theorem mandate_change_eq {ι : Type*} [DecidableEq ι] {σ : ι → ℝ} {φ : ℝ → ℝ} {P Q : Population.Prospect ι}
    {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex)
    (hs : ∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) {a c u z : ℝ}
    (hPx : Population.mean φ P x = φ a) (hQx : Population.mean φ Q x = φ (a - c))
    (hQj : Population.mean φ Q j = φ u) (hσ : σ x = σ j) :
    Population.cl σ φ z Q = Population.cl σ φ z P + σ x * mandateGap φ a c u z := by
  rw [Population.cl_create_change hx hj hex hs z, hPx, hQx, hQj, ← hσ]
  unfold mandateGap
  ring

theorem mandate_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z ≤ a - c) :
    (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z) ↔ z + c ≤ u := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [mandateGap, id] at this
    linarith
  · intro hu φ hφ
    have h1 : φ a - φ (a - c) ≤ φ (z + c) - φ z := Contract.chooser_incr hφ hz (by linarith) (by ring)
    have h2 : φ (z + c) ≤ φ u := hφ.1 hu
    unfold mandateGap
    linarith

theorem liberty_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z < a - c) :
    (∀ φ : ℝ → ℝ, Chooser φ → mandateGap φ a c u z ≤ 0) ↔ u ≤ z := by
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    set t := min u (a - c)
    have htz : z < t := lt_min hn hz
    have htu : t ≤ u := min_le_left _ _
    have hta : t ≤ a - c := min_le_right _ _
    have := h _ (chooser_min t)
    simp only [mandateGap, min_eq_right htu, min_eq_left htz.le, min_eq_right hta,
      min_eq_right (by linarith : t ≤ a)] at this
    linarith
  · intro hu φ hφ
    have h1 := hφ.1 hu
    have h2 := hφ.1 (by linarith : a - c ≤ a)
    unfold mandateGap
    linarith

theorem mandate_split_iff {a c u z : ℝ} (hc : 0 ≤ c) (hz : z < a - c) :
    (¬ (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ mandateGap φ a c u z) ∧
        ¬ (∀ φ : ℝ → ℝ, Chooser φ → mandateGap φ a c u z ≤ 0)) ↔ z < u ∧ u < z + c := by
  rw [mandate_iff hc hz.le, liberty_iff hc hz, not_le, not_le]
  exact And.comm

end VeilRanked
