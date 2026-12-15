import Lex.ProcedureContract

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Lex.Inst.QuotaBand

open Lex.ProcedureContract

noncomputable def dgain (φ : ℝ → ℝ) (L s : ℝ) : ℝ := φ (L + s) - φ L

theorem gains_ordered {φ : ℝ → ℝ} (hφ : Chooser φ) (L : ℝ) {sX sY : ℝ} (hY : 0 ≤ sY) (hXY : sY ≤ sX) :
    0 ≤ dgain φ L sY ∧ dgain φ L sY ≤ dgain φ L sX ∧ sY * dgain φ L sX ≤ sX * dgain φ L sY := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dgain; exact sub_nonneg.2 (hφ.1 (by linarith))
  · unfold dgain; linarith [hφ.1 (show L + sY ≤ L + sX by linarith)]
  · unfold dgain
    rcases hY.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hX : 0 < sX := lt_of_lt_of_le hpos hXY
      have hX0 : sX ≠ 0 := hX.ne'
      have hab : (sX - sY) / sX + sY / sX = 1 := by
        rw [← add_div, sub_add_cancel, div_self hX0]
      have h := hφ.2.2 (Set.mem_univ L) (Set.mem_univ (L + sX)) (div_nonneg (sub_nonneg.2 hXY) hX.le)
        (div_nonneg hY hX.le) hab
      have e : ((sX - sY) / sX) • L + (sY / sX) • (L + sX) = L + sY := by
        rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hX0]
        ring
      rw [e] at h
      simp only [smul_eq_mul] at h
      have h2 := mul_le_mul_of_nonneg_left h hX.le
      have e1 : sX * ((sX - sY) / sX * φ L + sY / sX * φ (L + sX)) = (sX - sY) * φ L + sY * φ (L + sX) := by
        field_simp
      rw [e1] at h2
      nlinarith

theorem cutoff_mem_band {dX dY sX sY : ℝ} (hY : 0 < sY) (hXY : sY ≤ sX) (h1 : dY ≤ dX)
    (h2 : sY * dX ≤ sX * dY) (hpos : 0 < dX + dY) :
    sY / (sX + sY) ≤ dY / (dX + dY) ∧ dY / (dX + dY) ≤ 1 / 2 := by
  have hs : 0 < sX + sY := by linarith
  constructor
  · rw [div_le_div_iff₀ hs hpos]; nlinarith
  · rw [div_le_div_iff₀ hpos (by norm_num)]; linarith

theorem chooser_cutoff_mem_band {φ : ℝ → ℝ} (hφ : Chooser φ) (L : ℝ) {sX sY : ℝ} (hY : 0 < sY) (hXY : sY ≤ sX)
    (hpos : 0 < dgain φ L sX + dgain φ L sY) :
    sY / (sX + sY) ≤ dgain φ L sY / (dgain φ L sX + dgain φ L sY) ∧
      dgain φ L sY / (dgain φ L sX + dgain φ L sY) ≤ 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := gains_ordered hφ L hY.le hXY
  exact cutoff_mem_band hY hXY h1 h2 hpos

theorem dgain_id (L s : ℝ) : dgain id L s = s := by simp [dgain]

theorem cutoff_id (L : ℝ) {sX sY : ℝ} :
    dgain id L sY / (dgain id L sX + dgain id L sY) = sY / (sX + sY) := by
  simp only [dgain_id]

theorem dgain_cap (L : ℝ) {s sY : ℝ} (hY : 0 ≤ sY) (hs : sY ≤ s) :
    dgain (fun z => min z (L + sY)) L s = sY := by
  show min (L + s) (L + sY) - min L (L + sY) = sY
  rw [min_eq_right (by linarith), min_eq_left (by linarith)]
  ring

theorem cutoff_cap (L : ℝ) {sX sY : ℝ} (hY : 0 < sY) (hXY : sY ≤ sX) :
    dgain (fun z => min z (L + sY)) L sY /
      (dgain (fun z => min z (L + sY)) L sX + dgain (fun z => min z (L + sY)) L sY) = 1 / 2 := by
  rw [dgain_cap L hY.le hXY, dgain_cap L hY.le le_rfl]
  field_simp
  ring

theorem x_preferred_of_half {φ : ℝ → ℝ} (hφ : Chooser φ) (L : ℝ) {sX sY q : ℝ} (hY : 0 ≤ sY) (hXY : sY ≤ sX)
    (hq : 1 / 2 ≤ q) : (1 - q) * dgain φ L sY ≤ q * dgain φ L sX := by
  obtain ⟨h0, h1, -⟩ := gains_ordered hφ L hY hXY
  nlinarith

theorem y_preferred_of_low {φ : ℝ → ℝ} (hφ : Chooser φ) (L : ℝ) {sX sY q : ℝ} (hY : 0 < sY) (hXY : sY ≤ sX)
    (hq0 : 0 ≤ q) (hq : q * (sX + sY) ≤ sY) : q * dgain φ L sX ≤ (1 - q) * dgain φ L sY := by
  obtain ⟨h0, -, h2⟩ := gains_ordered hφ L hY.le hXY
  have hqs : q * sX ≤ (1 - q) * sY := by linarith
  have a : sY * (q * dgain φ L sX) ≤ sY * ((1 - q) * dgain φ L sY) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hq0, mul_le_mul_of_nonneg_right hqs h0]
  exact le_of_mul_le_mul_left a hY

theorem both_strict_inside (L : ℝ) {sX sY q : ℝ} (hY : 0 < sY) (hXY : sY ≤ sX) (hlo : sY < q * (sX + sY))
    (hhi : q < 1 / 2) :
    (1 - q) * dgain id L sY < q * dgain id L sX ∧
      q * dgain (fun z => min z (L + sY)) L sX < (1 - q) * dgain (fun z => min z (L + sY)) L sY := by
  rw [dgain_id, dgain_id, dgain_cap L hY.le hXY, dgain_cap L hY.le le_rfl]
  constructor <;> nlinarith

section TwoLevel

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin 2}

def TwoLevel (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (rank : Pf → V → Λ → Fin 2) (L : ℝ) (s : Λ → ℝ) : Prop :=
  ∀ ω v l, u ω v l = L + if rank (ballot ω) v l = 0 then s l else 0

noncomputable def tval (μ : Ω → ℝ) (ballot : Ω → Pf) (w : V → ℝ) (rank : Pf → V → Λ → Fin 2) (φ : ℝ → ℝ) (L : ℝ)
    (s : Λ → ℝ) (P : Pf → Λ) : ℝ :=
  ∑ p, mass μ ballot p * (stand w rank p (P p) * dgain φ L (s (P p)))

noncomputable def U (μ : Ω → ℝ) (ballot : Ω → Pf) (w : V → ℝ) (rank : Pf → V → Λ → Fin 2) (s : Λ → ℝ)
    (P : Pf → Λ) : ℝ :=
  ∑ p, mass μ ballot p * (stand w rank p (P p) * s (P p))

noncomputable def N (μ : Ω → ℝ) (ballot : Ω → Pf) (w : V → ℝ) (rank : Pf → V → Λ → Fin 2) (P : Pf → Λ) : ℝ :=
  ∑ p, mass μ ballot p * stand w rank p (P p)

theorem sum_by_profile (f : Pf → ℝ) : ∑ ω, μ ω * f (ballot ω) = ∑ p, mass μ ballot p * f p := by
  unfold mass
  rw [← Finset.sum_fiberwise univ ballot (fun ω => μ ω * f (ballot ω))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

theorem pval_twoLevel {L : ℝ} {s : Λ → ℝ} (h : TwoLevel u ballot rank L s) (φ : ℝ → ℝ) (P : Pf → Λ) :
    pval μ w u ballot φ P = tval μ ballot w rank φ L s P + (∑ ω, μ ω) * ((∑ v, w v) * φ L) := by
  have hin : ∀ ω, ∑ v, w v * φ (u ω v (P (ballot ω))) =
      (∑ v, w v) * φ L + stand w rank (ballot ω) (P (ballot ω)) * dgain φ L (s (P (ballot ω))) := by
    intro ω
    unfold stand dgain
    rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h]
    split_ifs
    · ring
    · rw [add_zero]; ring
  unfold pval tval
  simp_rw [hin]
  have hs := sum_by_profile (μ := μ) (ballot := ballot) (fun p => stand w rank p (P p) * dgain φ L (s (P p)))
  rw [← hs, Finset.sum_mul univ μ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem pval_le_iff {L : ℝ} {s : Λ → ℝ} (h : TwoLevel u ballot rank L s) (φ : ℝ → ℝ) (P Q : Pf → Λ) :
    pval μ w u ballot φ P ≤ pval μ w u ballot φ Q ↔ tval μ ballot w rank φ L s P ≤ tval μ ballot w rank φ L s Q := by
  rw [pval_twoLevel h, pval_twoLevel h]; constructor <;> intro h' <;> linarith

theorem pval_lt_iff {L : ℝ} {s : Λ → ℝ} (h : TwoLevel u ballot rank L s) (φ : ℝ → ℝ) (P Q : Pf → Λ) :
    pval μ w u ballot φ P < pval μ w u ballot φ Q ↔ tval μ ballot w rank φ L s P < tval μ ballot w rank φ L s Q := by
  rw [pval_twoLevel h, pval_twoLevel h]; constructor <;> intro h' <;> linarith

theorem tval_cone {φ : ℝ → ℝ} {L a b : ℝ} {s : Λ → ℝ} (hd : ∀ l, dgain φ L (s l) = a * s l + b) (P : Pf → Λ) :
    tval μ ballot w rank φ L s P = a * U μ ballot w rank s P + b * N μ ballot w rank P := by
  unfold tval U N
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hd]; ring

theorem cone_decomp {φ : ℝ → ℝ} (hφ : Chooser φ) (L : ℝ) {sX sY : ℝ} {s : Λ → ℝ} (hY : 0 < sY) (hXY : sY ≤ sX)
    (hs : ∀ l, s l = sX ∨ s l = sY) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ l, dgain φ L (s l) = a * s l + b := by
  obtain ⟨h0, h1, h2⟩ := gains_ordered hφ L hY.le hXY
  rcases hXY.eq_or_lt with heq | hlt
  · refine ⟨0, dgain φ L sY, le_rfl, h0, fun l => ?_⟩
    rcases hs l with h | h
    · rw [h, ← heq]; ring
    · rw [h]; ring
  · have hd : 0 < sX - sY := sub_pos.2 hlt
    have hd0 : sX - sY ≠ 0 := hd.ne'
    refine ⟨(dgain φ L sX - dgain φ L sY) / (sX - sY),
      dgain φ L sY - (dgain φ L sX - dgain φ L sY) / (sX - sY) * sY, div_nonneg (by linarith) hd.le, ?_,
      fun l => ?_⟩
    · rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith
    · rcases hs l with h | h
      · rw [h]; field_simp; ring
      · rw [h]; ring

variable {L sX sY : ℝ} {s : Λ → ℝ}

theorem tval_id (P : Pf → Λ) : tval μ ballot w rank id L s P = U μ ballot w rank s P := by
  have hd : ∀ l, dgain id L (s l) = 1 * s l + 0 := fun l => by rw [dgain_id]; ring
  rw [tval_cone hd]; ring

theorem tval_cap (hY : 0 < sY) (hXY : sY ≤ sX) (hs : ∀ l, s l = sX ∨ s l = sY) (P : Pf → Λ) :
    tval μ ballot w rank (fun z => min z (L + sY)) L s P = sY * N μ ballot w rank P := by
  have hd : ∀ l, dgain (fun z => min z (L + sY)) L (s l) = 0 * s l + sY := fun l => by
    rcases hs l with h | h <;> rw [h]
    · rw [dgain_cap L hY.le hXY]; ring
    · rw [dgain_cap L hY.le le_rfl]; ring
  rw [tval_cone hd]
  ring

theorem psup_iff_extremes (h : TwoLevel u ballot rank L s) (hY : 0 < sY) (hXY : sY ≤ sX)
    (hs : ∀ l, s l = sX ∨ s l = sY) (Q P : Pf → Λ) :
    PSup μ w u ballot Q P ↔
      (U μ ballot w rank s P ≤ U μ ballot w rank s Q ∧ N μ ballot w rank P ≤ N μ ballot w rank Q) ∧
        (U μ ballot w rank s P < U μ ballot w rank s Q ∨ N μ ballot w rank P < N μ ballot w rank Q) := by
  constructor
  · rintro ⟨hall, φ, hφ, hlt⟩
    have hU : U μ ballot w rank s P ≤ U μ ballot w rank s Q := by
      have := (pval_le_iff h id P Q).1 (hall id chooser_id)
      rwa [tval_id, tval_id] at this
    have hN : N μ ballot w rank P ≤ N μ ballot w rank Q := by
      have := (pval_le_iff h _ P Q).1 (hall _ (chooser_min (L + sY)))
      rw [tval_cap hY hXY hs, tval_cap hY hXY hs] at this
      exact le_of_mul_le_mul_left this hY
    refine ⟨⟨hU, hN⟩, ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨a, b, ha, hb, hd⟩ := cone_decomp hφ L hY hXY hs
    have := (pval_lt_iff h φ P Q).1 hlt
    rw [tval_cone hd, tval_cone hd] at this
    have e1 : U μ ballot w rank s P = U μ ballot w rank s Q := le_antisymm hU hc.1
    have e2 : N μ ballot w rank P = N μ ballot w rank Q := le_antisymm hN hc.2
    rw [e1, e2] at this
    exact lt_irrefl _ this
  · rintro ⟨⟨hU, hN⟩, hstr⟩
    refine ⟨fun φ hφ => ?_, ?_⟩
    · obtain ⟨a, b, ha, hb, hd⟩ := cone_decomp hφ L hY hXY hs
      rw [pval_le_iff h, tval_cone hd, tval_cone hd]
      nlinarith [mul_le_mul_of_nonneg_left hU ha, mul_le_mul_of_nonneg_left hN hb]
    · rcases hstr with hU' | hN'
      · refine ⟨id, chooser_id, ?_⟩
        rw [pval_lt_iff h, tval_id, tval_id]; exact hU'
      · refine ⟨_, chooser_min (L + sY), ?_⟩
        rw [pval_lt_iff h, tval_cap hY hXY hs, tval_cap hY hXY hs]
        exact mul_lt_mul_of_pos_left hN' hY

theorem unrejected_iff_pareto_extremes (h : TwoLevel u ballot rank L s) (hY : 0 < sY) (hXY : sY ≤ sX)
    (hs : ∀ l, s l = sX ∨ s l = sY) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔
      ∀ Q, ¬ ((U μ ballot w rank s P ≤ U μ ballot w rank s Q ∧ N μ ballot w rank P ≤ N μ ballot w rank Q) ∧
        (U μ ballot w rank s P < U μ ballot w rank s Q ∨ N μ ballot w rank P < N μ ballot w rank Q)) :=
  forall_congr' fun Q => not_congr (psup_iff_extremes h hY hXY hs Q P)

def BothBest (w : V → ℝ) (rank : Pf → V → Λ → Fin 2) (s : Λ → ℝ) (p : Pf) (l : Λ) : Prop :=
  ∀ l', stand w rank p l' * s l' ≤ stand w rank p l * s l ∧ stand w rank p l' ≤ stand w rank p l

theorem sum_update (m : Pf → ℝ) (f : Pf → Λ → ℝ) (P : Pf → Λ) (p0 : Pf) (z : Λ) :
    ∑ p, m p * f p (Function.update P p0 z p) - ∑ p, m p * f p (P p) = m p0 * (f p0 z - f p0 (P p0)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p0 (fun q _ hq => by simp [Function.update_apply, hq])
    (by simp)]
  simp only [Function.update_apply, ite_true]
  ring

theorem unrejected_iff_bothBest (hμ : ∀ ω, 0 ≤ μ ω) (h : TwoLevel u ballot rank L s) (hY : 0 < sY)
    (hXY : sY ≤ sX) (hs : ∀ l, s l = sX ∨ s l = sY)
    (hnc : ∀ p, 0 < mass μ ballot p → ∃ l, BothBest w rank s p l) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ ∀ p, 0 < mass μ ballot p → BothBest w rank s p (P p) := by
  rw [unrejected_iff_pareto_extremes h hY hXY hs]
  constructor
  · intro hP p hp
    by_contra hnb
    obtain ⟨z, hz⟩ := hnc p hp
    have hU : ∑ q, mass μ ballot q * (stand w rank q (Function.update P p z q) * s (Function.update P p z q)) -
        ∑ q, mass μ ballot q * (stand w rank q (P q) * s (P q)) =
          mass μ ballot p * (stand w rank p z * s z - stand w rank p (P p) * s (P p)) :=
      sum_update (mass μ ballot) (fun q l => stand w rank q l * s l) P p z
    have hN : ∑ q, mass μ ballot q * stand w rank q (Function.update P p z q) -
        ∑ q, mass μ ballot q * stand w rank q (P q) =
          mass μ ballot p * (stand w rank p z - stand w rank p (P p)) :=
      sum_update (mass μ ballot) (fun q l => stand w rank q l) P p z
    refine hP (Function.update P p z) ⟨⟨?_, ?_⟩, ?_⟩
    · have := mul_le_mul_of_nonneg_left (sub_nonneg.2 (hz (P p)).1) hp.le
      unfold U; linarith
    · have := mul_le_mul_of_nonneg_left (sub_nonneg.2 (hz (P p)).2) hp.le
      unfold N; linarith
    · unfold BothBest at hnb
      push Not at hnb
      obtain ⟨l', hl'⟩ := hnb
      by_cases h1 : stand w rank p l' * s l' ≤ stand w rank p (P p) * s (P p)
      · right
        have h3 := lt_of_lt_of_le (hl' h1) (hz l').2
        have := mul_lt_mul_of_pos_left (sub_pos.2 h3) hp
        unfold N; linarith
      · left
        push Not at h1
        have h3 := lt_of_lt_of_le h1 (hz l').1
        have := mul_lt_mul_of_pos_left (sub_pos.2 h3) hp
        unfold U; linarith
  · intro hP Q hQ
    obtain ⟨⟨-, -⟩, hstr⟩ := hQ
    have hUle : U μ ballot w rank s Q ≤ U μ ballot w rank s P := by
      unfold U
      refine Finset.sum_le_sum fun p _ => ?_
      rcases (mass_nonneg (ballot := ballot) hμ p).lt_or_eq with hp | hp
      · exact mul_le_mul_of_nonneg_left (hP p hp (Q p)).1 hp.le
      · rw [← hp]; simp
    have hNle : N μ ballot w rank Q ≤ N μ ballot w rank P := by
      unfold N
      refine Finset.sum_le_sum fun p _ => ?_
      rcases (mass_nonneg (ballot := ballot) hμ p).lt_or_eq with hp | hp
      · exact mul_le_mul_of_nonneg_left (hP p hp (Q p)).2 hp.le
      · rw [← hp]; simp
    rcases hstr with h1 | h1 <;> linarith

theorem stand_nonneg (hw : ∀ v, 0 ≤ w v) (p : Pf) (l : Λ) : 0 ≤ stand w rank p l :=
  Finset.sum_nonneg fun v _ => hw v

theorem stand_add {x y : Λ} (hsplit : ∀ p v, rank p v x = 0 ↔ ¬ rank p v y = 0) (p : Pf) :
    stand w rank p x + stand w rank p y = ∑ v, w v := by
  unfold stand
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => rank p v x = 0) w]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun v _ => by rw [hsplit]; tauto) fun _ _ => rfl

theorem bothBest_x_iff (hw : ∀ v, 0 ≤ w v) (hY : 0 < sY) (hXY : sY ≤ sX) {x y : Λ} (hxy : ∀ l, l = x ∨ l = y)
    (hsx : s x = sX) (hsy : s y = sY) (p : Pf) :
    BothBest w rank s p x ↔ stand w rank p y ≤ stand w rank p x := by
  constructor
  · intro hb; exact (hb y).2
  · intro hle l'
    rcases hxy l' with e | e <;> rw [e]
    · exact ⟨le_rfl, le_rfl⟩
    · refine ⟨?_, hle⟩
      rw [hsx, hsy]
      have h0 := stand_nonneg (rank := rank) hw p x
      nlinarith [mul_le_mul_of_nonneg_right hle hY.le, mul_le_mul_of_nonneg_left hXY h0]

theorem bothBest_y_iff (hw : ∀ v, 0 ≤ w v) (hY : 0 < sY) (hXY : sY ≤ sX) {x y : Λ} (hxy : ∀ l, l = x ∨ l = y)
    (hsx : s x = sX) (hsy : s y = sY) (p : Pf) :
    BothBest w rank s p y ↔ sX * stand w rank p x ≤ sY * stand w rank p y := by
  have h0 := stand_nonneg (rank := rank) hw p x
  constructor
  · intro hb
    have := (hb x).1
    rw [hsx, hsy] at this
    linarith
  · intro hle l'
    have hxy' : stand w rank p x ≤ stand w rank p y := by
      have : sY * stand w rank p x ≤ sY * stand w rank p y := by
        nlinarith [mul_le_mul_of_nonneg_right hXY h0]
      exact le_of_mul_le_mul_left this hY
    rcases hxy l' with e | e <;> rw [e]
    · refine ⟨?_, hxy'⟩
      rw [hsx, hsy]; linarith
    · exact ⟨le_rfl, le_rfl⟩

theorem two_law_iff_of_gap (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) (h : TwoLevel u ballot rank L s) (hY : 0 < sY)
    (hXY : sY ≤ sX) {x y : Λ} (hxy : ∀ l, l = x ∨ l = y) (hsx : s x = sX) (hsy : s y = sY)
    (hgap : ∀ p, 0 < mass μ ballot p →
      stand w rank p y ≤ stand w rank p x ∨ sX * stand w rank p x ≤ sY * stand w rank p y) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ ∀ p, 0 < mass μ ballot p →
      (P p = x ∧ stand w rank p y ≤ stand w rank p x) ∨
        (P p = y ∧ sX * stand w rank p x ≤ sY * stand w rank p y) := by
  have hs : ∀ l, s l = sX ∨ s l = sY := fun l => by
    rcases hxy l with e | e <;> rw [e]
    · exact Or.inl hsx
    · exact Or.inr hsy
  have hnc : ∀ p, 0 < mass μ ballot p → ∃ l, BothBest w rank s p l := fun p hp => by
    rcases hgap p hp with h1 | h1
    · exact ⟨x, (bothBest_x_iff hw hY hXY hxy hsx hsy p).2 h1⟩
    · exact ⟨y, (bothBest_y_iff hw hY hXY hxy hsx hsy p).2 h1⟩
  rw [unrejected_iff_bothBest hμ h hY hXY hs hnc]
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  constructor
  · intro hb
    rcases hxy (P p) with e | e <;> rw [e] at hb ⊢
    · exact Or.inl ⟨rfl, (bothBest_x_iff hw hY hXY hxy hsx hsy p).1 hb⟩
    · exact Or.inr ⟨rfl, (bothBest_y_iff hw hY hXY hxy hsx hsy p).1 hb⟩
  · rintro (⟨e, hle⟩ | ⟨e, hle⟩) <;> rw [e]
    · exact (bothBest_x_iff hw hY hXY hxy hsx hsy p).2 hle
    · exact (bothBest_y_iff hw hY hXY hxy hsx hsy p).2 hle

end TwoLevel

theorem three_voters_gap_iff {sX sY : ℝ} (hY : 0 < sY) :
    (∀ k : ℕ, k ≤ 3 → (3 - (k : ℝ) ≤ k ∨ sX * k ≤ sY * (3 - k))) ↔ sX ≤ 2 * sY := by
  constructor
  · intro h
    rcases h 1 (by norm_num) with h1 | h1
    · norm_num at h1
    · norm_num at h1; linarith
  · intro h k hk
    interval_cases k
    · right; push_cast; linarith
    · right; push_cast; linarith
    · left; norm_num
    · left; norm_num

namespace Three

variable {Ω Λ Pf : Type*} [Fintype Ω] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {u : Ω → Fin 3 → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → Fin 3 → Λ → Fin 2}

theorem stand_eq_card (p : Pf) (l : Λ) :
    stand (fun _ => (1 : ℝ)) rank p l = ((univ.filter fun v => rank p v l = 0).card : ℝ) := by
  unfold stand
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_le_three (p : Pf) (l : Λ) : (univ.filter fun v => rank p v l = 0).card ≤ 3 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem gap {x y : Λ} (hsplit : ∀ p v, rank p v x = 0 ↔ ¬ rank p v y = 0) (p : Pf) :
    stand (fun _ => (1 : ℝ)) rank p y ≤ stand (fun _ => (1 : ℝ)) rank p x ∨
      3 * stand (fun _ => (1 : ℝ)) rank p x ≤ 2 * stand (fun _ => (1 : ℝ)) rank p y := by
  have htot := stand_add (w := fun _ => (1 : ℝ)) hsplit p
  have hk := card_le_three (rank := rank) p x
  rw [stand_eq_card p x] at htot ⊢
  have hy : stand (fun _ => (1 : ℝ)) rank p y =
      3 - ((univ.filter fun v => rank p v x = 0).card : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at htot
    linarith
  rw [hy]
  rcases (three_voters_gap_iff (sX := 3) (sY := 2) (by norm_num)).2 (by norm_num) _ hk with h | h
  · exact Or.inl h
  · right; linarith

theorem y_cond_iff {x y : Λ} (hsplit : ∀ p v, rank p v x = 0 ↔ ¬ rank p v y = 0) (p : Pf) :
    3 * stand (fun _ => (1 : ℝ)) rank p x ≤ 2 * stand (fun _ => (1 : ℝ)) rank p y ↔
      stand (fun _ => (1 : ℝ)) rank p x < stand (fun _ => (1 : ℝ)) rank p y := by
  have htot := stand_add (w := fun _ => (1 : ℝ)) hsplit p
  have hk := card_le_three (rank := rank) p x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at htot
  have hy : stand (fun _ => (1 : ℝ)) rank p y = 3 - stand (fun _ => (1 : ℝ)) rank p x := by linarith
  rw [hy, stand_eq_card p x]
  generalize (univ.filter fun v => rank p v x = 0).card = k at hk ⊢
  interval_cases k <;> norm_num

theorem majority_iff (hμ : ∀ ω, 0 ≤ μ ω) {L : ℝ} {s : Λ → ℝ} (h : TwoLevel u ballot rank L s) {x y : Λ}
    (hxy : ∀ l, l = x ∨ l = y) (hsx : s x = 3) (hsy : s y = 2)
    (hsplit : ∀ p v, rank p v x = 0 ↔ ¬ rank p v y = 0) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ (fun _ => (1 : ℝ)) u ballot Q P) ↔ ∀ p, 0 < mass μ ballot p →
      (P p = x ∧ stand (fun _ => (1 : ℝ)) rank p y ≤ stand (fun _ => (1 : ℝ)) rank p x) ∨
        (P p = y ∧ stand (fun _ => (1 : ℝ)) rank p x < stand (fun _ => (1 : ℝ)) rank p y) := by
  rw [two_law_iff_of_gap hμ (fun _ => zero_le_one) h (by norm_num) (by norm_num) hxy hsx hsy
    (fun p _ => gap hsplit p) P]
  simp_rw [y_cond_iff hsplit]

end Three

namespace ModelNM

def rank : Fin 2 → Fin 3 → Fin 2 → Fin 2 := fun p v l =>
  if v = 0 ∨ (v = 1 ∧ p = 0) then l else (if l = 0 then 1 else 0)

noncomputable def w : Fin 3 → ℝ := ![42, 3, 55]

noncomputable def μ : Fin 2 → ℝ := ![1, 5]

def ballot : Fin 2 → Fin 2 := id

noncomputable def s : Fin 2 → ℝ := ![3, 2]

noncomputable def u : Fin 2 → Fin 3 → Fin 2 → ℝ := fun ω v l => 0 + if rank (ballot ω) v l = 0 then s l else 0

theorem twoLevel : TwoLevel u ballot rank 0 s := fun _ _ _ => rfl

theorem hs : ∀ l, s l = 3 ∨ s l = 2 := by
  intro l; fin_cases l <;> simp [s]

def NM : Fin 2 → Fin 2 := ![1, 0]

theorem stand_vals : stand w rank 0 0 = 45 ∧ stand w rank 0 1 = 55 ∧ stand w rank 1 0 = 42 ∧
    stand w rank 1 1 = 58 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stand, rank, w, Finset.sum_filter, Fin.sum_univ_three] <;> norm_num

theorem mass_vals : mass μ ballot 0 = 1 ∧ mass μ ballot 1 = 5 := by
  constructor <;> (unfold mass; rw [Finset.sum_filter, Fin.sum_univ_two]; simp [μ, ballot])

theorem NM_nonmonotone : stand w rank 1 0 < stand w rank 0 0 ∧ NM 0 = 1 ∧ NM 1 = 0 := by
  refine ⟨?_, rfl, rfl⟩
  rw [stand_vals.1, stand_vals.2.2.1]; norm_num

theorem U_eq (Q : Fin 2 → Fin 2) : U μ ballot w rank s Q =
    stand w rank 0 (Q 0) * s (Q 0) + 5 * (stand w rank 1 (Q 1) * s (Q 1)) := by
  simp [U, Fin.sum_univ_two, mass_vals.1, mass_vals.2]

theorem N_eq (Q : Fin 2 → Fin 2) : N μ ballot w rank Q = stand w rank 0 (Q 0) + 5 * stand w rank 1 (Q 1) := by
  simp [N, Fin.sum_univ_two, mass_vals.1, mass_vals.2]

theorem nonmonotone_unrejected : ∀ Q, ¬ PSup μ w u ballot Q NM := by
  rw [unrejected_iff_pareto_extremes twoLevel (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3) hs]
  intro Q
  rw [U_eq, U_eq, N_eq, N_eq]
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨h1, h2', h3, h4⟩ := stand_vals
  rcases h2 (Q 0) with e0 | e0 <;> rcases h2 (Q 1) with e1 | e1 <;>
    simp [e0, e1, NM, h1, h2', h3, h4, s] <;> norm_num

end ModelNM

namespace EqualMeans

noncomputable def u : Fin 2 → Fin 2 → Fin 2 → ℝ := fun ω v l =>
  if v = 0 then (if l = 0 then (if ω = 0 then 1 else 3) else 0) else (if l = 1 then 2 else 0)

noncomputable def μ : Fin 2 → ℝ := fun _ => 1 / 2

noncomputable def w : Fin 2 → ℝ := ![11, 9]

def ballot : Fin 2 → Unit := fun _ => ()

def rank : Unit → Fin 2 → Fin 2 → Fin 2 := fun _ v l => if v = 0 then l else (if l = 0 then 1 else 0)

theorem sincere : Sincere u ballot rank := by
  intro ω v x y h
  fin_cases ω <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp [rank, ballot, u] at h ⊢

theorem equal_means : ∑ ω, μ ω * u ω 0 0 = 2 ∧ ∑ ω, μ ω * u ω 1 1 = 2 := by
  constructor <;> simp [μ, u, Fin.sum_univ_two] <;> norm_num

theorem not_majority : ¬ FollowsMajority μ w ballot rank (fun _ => 1) := by
  intro h
  have hm : 0 < mass μ ballot () := by norm_num [mass, μ, ballot, Fin.sum_univ_two]
  have := h () hm 0
  norm_num [stand, rank, w, Finset.sum_filter, Fin.sum_univ_two] at this

theorem minority_unrejected : ∀ Q : Unit → Fin 2, ¬ PSup μ w u ballot Q (fun _ => 1) := by
  intro Q ⟨hall, φ, hφ, hlt⟩
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (Q ()) with h0 | h1
  · have hQ : Q = fun _ => 0 := funext fun _ => h0
    subst hQ
    have := hall (fun z => min z 2) (chooser_min 2)
    norm_num [pval, μ, w, u, ballot, Fin.sum_univ_two, min_def] at this
  · have hQ : Q = fun _ => 1 := funext fun _ => h1
    subst hQ
    exact lt_irrefl _ hlt

theorem majority_unrejected : ∀ Q : Unit → Fin 2, ¬ PSup μ w u ballot Q (fun _ => 0) := by
  intro Q ⟨hall, φ, hφ, hlt⟩
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (Q ()) with h0 | h1
  · have hQ : Q = fun _ => 0 := funext fun _ => h0
    subst hQ
    exact lt_irrefl _ hlt
  · have hQ : Q = fun _ => 1 := funext fun _ => h1
    subst hQ
    have := hall id chooser_id
    norm_num [pval, μ, w, u, ballot, Fin.sum_univ_two] at this

end EqualMeans

end Lex.Inst.QuotaBand
