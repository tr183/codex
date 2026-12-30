import Lex.OrdinalSuffering
import Mathlib.Analysis.LocallyConvex.Separation

namespace Lex.ScheduleConverse

open Finset OrdinalSuffering

variable {ι κ : Type*} {P : Finset ι} {w : ι → ℝ} (Q : Finset κ) (DA DB : ι → κ → ℝ)

theorem certificate_of_all (hw : ∀ i ∈ P, 0 ≤ w i)
    (h : ∀ z : κ → ℝ, (∀ k ∈ Q, 0 ≤ z k) → ∀ v : ℝ,
      ∑ i ∈ P, w i * max (loss Q DA z i - v) 0 ≤ ∑ i ∈ P, w i * max (loss Q DB z i - v) 0)
    (I : Finset ι) (hI : I ⊆ P) :
    ∃ n : ι → ℝ, (∀ i ∈ P, 0 ≤ n i ∧ n i ≤ w i) ∧ ∑ i ∈ P, n i = ∑ i ∈ I, w i ∧
      ∀ k ∈ Q, ∑ i ∈ I, w i * DA i k ≤ ∑ i ∈ P, n i * DB i k := by
  classical

  let F : (P → ℝ) →L[ℝ] ℝ × (Q → ℝ) :=
    ContinuousLinearMap.prod (∑ i : P, ContinuousLinearMap.proj i)
      (ContinuousLinearMap.pi fun k => ∑ i : P, DB i k • ContinuousLinearMap.proj i)
  have hF1 : ∀ n, (F n).1 = ∑ i : P, n i := fun n => by simp [F]
  have hF2 : ∀ n k, (F n).2 k = ∑ i : P, DB i k * n i := fun n k => by simp [F]
  let box : Set (P → ℝ) := Set.Icc 0 fun i => w i
  let s : Set (ℝ × (Q → ℝ)) := F '' box
  let t : Set (ℝ × (Q → ℝ)) := {q | q.1 = ∑ i ∈ I, w i ∧ ∀ k : Q, ∑ i ∈ I, w i * DA i k ≤ q.2 k}
  by_cases hdis : Disjoint s t
  · exfalso
    have hs1 : Convex ℝ s := (convex_Icc _ _).linear_image F.toLinearMap
    have hs2 : IsCompact s := isCompact_Icc.image F.continuous
    have ht1 : Convex ℝ t := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      refine ⟨?_, fun k => ?_⟩
      · show a * x.1 + b * y.1 = _
        rw [hx1, hy1, ← add_mul, hab, one_mul]
      · show _ ≤ a * x.2 k + b * y.2 k
        have e1 := mul_le_mul_of_nonneg_left (hx2 k) ha
        have e2 := mul_le_mul_of_nonneg_left (hy2 k) hb
        have e3 : a * (∑ i ∈ I, w i * DA i k) + b * (∑ i ∈ I, w i * DA i k) = ∑ i ∈ I, w i * DA i k := by
          rw [← add_mul, hab, one_mul]
        linarith
    have ht2 : IsClosed t := by
      have h1 : IsClosed {q : ℝ × (Q → ℝ) | q.1 = ∑ i ∈ I, w i} := isClosed_eq continuous_fst continuous_const
      have h2 : IsClosed {q : ℝ × (Q → ℝ) | ∀ k : Q, ∑ i ∈ I, w i * DA i k ≤ q.2 k} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k).comp continuous_snd)
      exact h1.inter h2
    obtain ⟨f, a, b, hfs, hab, hft⟩ := geometric_hahn_banach_compact_closed hs1 hs2 ht1 ht2 hdis

    obtain ⟨c, hc⟩ : ∃ c, c = f (1, 0) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Q → ℝ, ∀ k, z k = f (0, Pi.single k 1) := ⟨_, fun _ => rfl⟩
    have hf : ∀ q : ℝ × (Q → ℝ), f q = q.1 * c + ∑ k, q.2 k * z k := fun q => by
      have e : q = q.1 • ((1 : ℝ), (0 : Q → ℝ)) + ∑ k, q.2 k • ((0 : ℝ), (Pi.single k (1 : ℝ) : Q → ℝ)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · funext j
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_sum]
      simp only [map_smul, smul_eq_mul, hc, hz]
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ × (Q → ℝ), q₀ = (∑ i ∈ I, w i, fun k : Q => ∑ i ∈ I, w i * DA i k) := ⟨_, rfl⟩
    have hz0 : ∀ k, 0 ≤ z k := fun k => by
      by_contra hneg
      push Not at hneg

      obtain ⟨M, hM⟩ : ∃ M : ℝ, M * z k = b - f q₀ - 1 := ⟨(b - f q₀ - 1) / z k, div_mul_cancel₀ _ hneg.ne⟩
      have hM' : 0 ≤ max M 0 := le_max_right _ _
      have hmem : (q₀ + (0, Pi.single k (max M 0))) ∈ t := by
        rw [hq₀]
        refine ⟨by simp, fun j => ?_⟩
        show ∑ i ∈ I, w i * DA i j ≤ ∑ i ∈ I, w i * DA i j + (Pi.single k (max M 0) : Q → ℝ) j
        have : 0 ≤ (Pi.single k (max M 0) : Q → ℝ) j := by
          rw [Pi.single_apply]; split_ifs
          · exact hM'
          · exact le_rfl
        linarith
      have h1 := hft _ hmem
      have h2 : f (0, Pi.single k (max M 0)) = max M 0 * z k := by
        rw [hf]; simp [Pi.single_apply]
      rw [map_add, h2] at h1
      have h3 := mul_le_mul_of_nonpos_right (le_max_left M 0) hneg.le
      linarith

    let Z : κ → ℝ := fun k => if hk : k ∈ Q then z ⟨k, hk⟩ else 0
    have hZ : ∀ k : Q, Z k = z k := fun k => by simp [Z]
    have hloss : ∀ (D : ι → κ → ℝ) i, loss Q D Z i = ∑ k : Q, D i k * z k := fun D i => by
      unfold loss
      rw [← Finset.sum_coe_sort Q]
      exact Finset.sum_congr rfl fun k _ => by rw [hZ]
    let n : P → ℝ := fun i => if 0 < loss Q DB Z i + c then w i else 0
    have hn : n ∈ box := by
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> show _ ≤ _ <;> simp only [n]
      · split_ifs
        · exact hw i i.2
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact hw i i.2
    have h1 := hfs _ ⟨n, hn, rfl⟩
    have h2 := hft q₀ (by rw [hq₀]; exact ⟨rfl, fun _ => le_rfl⟩)
    have e1 : f (F n) = ∑ i ∈ P, w i * max (loss Q DB Z i - -c) 0 := by
      rw [hf, hF1]
      simp only [hF2, sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ k : Q, DB i k * n i * z k = n i * loss Q DB Z i := by
        rw [hloss, mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, sub_neg_eq_add, ← mul_add, add_comm c]
      simp only [n]
      split_ifs with hp
      · rw [max_eq_left hp.le]
      · rw [max_eq_right (not_lt.1 hp)]; ring
    have e2 : f q₀ = ∑ i ∈ I, w i * (loss Q DA Z i - -c) := by
      rw [hf, hq₀]
      simp only [sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hloss, sub_neg_eq_add, mul_add, mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := h Z (fun k hk => by have := hz0 ⟨k, hk⟩; rwa [← hZ] at this) (-c)
    have h4 : ∑ i ∈ I, w i * (loss Q DA Z i - -c) ≤ ∑ i ∈ P, w i * max (loss Q DA Z i - -c) 0 :=
      (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i (hI hi))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hI fun i hi _ => mul_nonneg (hw i hi) (le_max_right _ _))
    rw [e1] at h1; rw [e2] at h2
    linarith
  · rw [Set.not_disjoint_iff] at hdis
    obtain ⟨_, ⟨n, hn, rfl⟩, h1, h2⟩ := hdis
    refine ⟨fun i => if hi : i ∈ P then n ⟨i, hi⟩ else 0, fun i hi => ?_, ?_, fun k hk => ?_⟩
    · simp only [hi, dite_true]; exact ⟨hn.1 ⟨i, hi⟩, hn.2 ⟨i, hi⟩⟩
    · rw [← h1, hF1, ← Finset.sum_coe_sort P]
      exact Finset.sum_congr rfl fun i _ => by simp
    · have := h2 ⟨k, hk⟩
      rw [hF2] at this
      refine this.trans (le_of_eq ?_)
      rw [← Finset.sum_coe_sort P]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem certificate_iff (hw : ∀ i ∈ P, 0 ≤ w i) :
    (∀ I ⊆ P, ∃ n : ι → ℝ, (∀ i ∈ P, 0 ≤ n i ∧ n i ≤ w i) ∧ ∑ i ∈ P, n i = ∑ i ∈ I, w i ∧
      ∀ k ∈ Q, ∑ i ∈ I, w i * DA i k ≤ ∑ i ∈ P, n i * DB i k) ↔
    ∀ z : κ → ℝ, (∀ k ∈ Q, 0 ≤ z k) → ∀ u : ℝ → ℝ, Chooser u →
      ∑ i ∈ P, w i * u (-loss Q DB z i) ≤ ∑ i ∈ P, w i * u (-loss Q DA z i) := by
  constructor
  · exact fun h z hz u hu => certificate_chooser Q DA DB h hz hu
  · intro h I hI
    refine certificate_of_all Q DA DB hw (fun z hz v => ?_) I hI
    have h1 := (shortfall_iff (P := P) (w := w) (xA := fun i => -loss Q DA z i) (xB := fun i => -loss Q DB z i)).2
      (fun u hu => h z hz u hu) (-v)
    have e : ∀ D : ι → κ → ℝ, ∀ i, max (-v - -loss Q D z i) 0 = max (loss Q D z i - v) 0 := fun D i => by congr 1; ring
    simpa only [shortfall, e] using h1

theorem objector_of_no_certificate (hw : ∀ i ∈ P, 0 ≤ w i) {I : Finset ι} (hI : I ⊆ P)
    (hno : ¬ ∃ n : ι → ℝ, (∀ i ∈ P, 0 ≤ n i ∧ n i ≤ w i) ∧ ∑ i ∈ P, n i = ∑ i ∈ I, w i ∧
      ∀ k ∈ Q, ∑ i ∈ I, w i * DA i k ≤ ∑ i ∈ P, n i * DB i k) :
    ∃ z : κ → ℝ, (∀ k ∈ Q, 0 ≤ z k) ∧ ∃ u : ℝ → ℝ, Chooser u ∧
      ∑ i ∈ P, w i * u (-loss Q DA z i) < ∑ i ∈ P, w i * u (-loss Q DB z i) := by
  by_contra hcon
  push Not at hcon
  exact hno ((certificate_iff Q DA DB hw).2 hcon I hI)

example : (∀ I ⊆ (univ : Finset (Fin 2)), ∃ n : Fin 2 → ℝ, (∀ i ∈ univ, 0 ≤ n i ∧ n i ≤ 1) ∧ ∑ i, n i = ∑ _i ∈ I, 1 ∧
      ∀ k ∈ (univ : Finset (Fin 2)), ∑ i ∈ I, 1 * (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i k ≤
        ∑ i, n i * (![![1, 1], ![0, 0]] : Fin 2 → Fin 2 → ℝ) i k) ∧
    ∃ z : Fin 2 → ℝ, (∀ k ∈ (univ : Finset (Fin 2)), 0 ≤ z k) ∧ ∃ u : ℝ → ℝ, Chooser u ∧
      ∑ i, 1 * u (-loss univ (![![1, 1], ![0, 0]] : Fin 2 → Fin 2 → ℝ) z i) <
        ∑ i, 1 * u (-loss univ (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) z i) := by
  constructor
  · refine (certificate_iff univ _ _ fun _ _ => zero_le_one).2 fun z hz u hu => ?_
    have h0 := hz 0 (mem_univ _)
    have h1 := hz 1 (mem_univ _)
    simp only [loss, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]

    rcases (add_nonneg h0 h1).eq_or_lt with h | h
    · have e0 : z 0 = 0 := by linarith
      have e1 : z 1 = 0 := by linarith
      rw [e0, e1]; simp
    · have a1 := hu.2.2 (Set.mem_univ (-(z 0 + z 1))) (Set.mem_univ (0 : ℝ)) (div_nonneg h0 h.le) (div_nonneg h1 h.le)
        (by rw [← add_div, div_self h.ne'])
      have a2 := hu.2.2 (Set.mem_univ (-(z 0 + z 1))) (Set.mem_univ (0 : ℝ)) (div_nonneg h1 h.le) (div_nonneg h0 h.le)
        (by rw [← add_div, add_comm, div_self h.ne'])
      simp only [smul_eq_mul, mul_zero, add_zero] at a1 a2
      rw [show z 0 / (z 0 + z 1) * -(z 0 + z 1) = -z 0 by field_simp] at a1
      rw [show z 1 / (z 0 + z 1) * -(z 0 + z 1) = -z 1 by field_simp] at a2
      have e : z 0 / (z 0 + z 1) + z 1 / (z 0 + z 1) = 1 := by rw [← add_div, div_self h.ne']
      have e2 : u (-(z 0 + z 1)) + u 0 = (z 0 / (z 0 + z 1) + z 1 / (z 0 + z 1)) * (u (-(z 0 + z 1)) + u 0) := by
        rw [e, one_mul]
      simp only [neg_zero]
      linarith
  · refine ⟨fun _ => 1, fun _ _ => zero_le_one, fun y => min y (-1), chooser_min _, ?_⟩
    simp only [loss, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Lex.ScheduleConverse
