import Lex.BoundedTransfers
import Lex.Torts

open Finset

namespace Lex.StatusLifts

variable {W : World} {C : Contract W}

structure ReleaseAny (C : Contract W) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law) : Prop where
  injurer : ∀ s, C.welfare lB s x = C.welfare lP s x + k
  third : ∀ s, C.welfare lB s t = C.welfare lP s t - k - dmg s
  dmg_nonneg : ∀ s, 0 ≤ dmg s
  rest : ∀ s b, b ≠ x → b ≠ t → C.welfare lB s b ≤ C.welfare lP s b

theorem release_not_justified_bt [DecidableEq W.Being] {x t : W.Being} {k : ℝ} {dmg : C.State → ℝ}
    {lB lP : C.Law} (h : ReleaseAny C x t k dmg lB lP) (hxt : x ≠ t)
    (hT : Contract.BoundedTransfers C {x, t}) (hd : ∃ s, 0 < dmg s) (hf : lP ∈ C.feasible) :
    ¬ C.Justified lB := by
  have htot : ∀ s, Contract.total C {x, t} lB s = Contract.total C {x, t} lP s - dmg s := fun s => by
    unfold Contract.total
    rw [Finset.sum_pair hxt, Finset.sum_pair hxt, h.injurer s, h.third s]
    ring
  refine hT.not_justified_of_redistribution hf (fun s b hb => ?_) (fun s => ?_) ?_
  · have hb' : b ≠ x ∧ b ≠ t := by simpa [not_or] using hb
    exact h.rest s b hb'.1 hb'.2
  · rw [htot s]; linarith [h.dmg_nonneg s]
  · obtain ⟨s, hs⟩ := hd
    exact ⟨s, by rw [htot s]; linarith⟩

section Polities

variable {J : Type*} [Fintype J]

noncomputable def rhoH (β κ : J → ℝ) (a : ℝ) (t : J → ℝ) : ℝ := a - (∑ i, β i * t i + ∑ i, κ i) / ∑ i, β i

noncomputable def kH (β κ : J → ℝ) (a : ℝ) (t : J → ℝ) (i : J) : ℝ := β i * (a - t i - rhoH β κ a t)

noncomputable def VH (β κ ν : J → ℝ) (a : ℝ) (t : J → ℝ) (i : J) : ℝ :=
  kH β κ a t i ^ 2 / (2 * β i) + rhoH β κ a t * κ i + ν i * (t i * kH β κ a t i)

theorem sum_kH {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a : ℝ) (t : J → ℝ) :
    ∑ i, kH β κ a t i = ∑ i, κ i := by
  unfold kH rhoH
  have hB : (∑ i, β i) ≠ 0 := hβ.ne'
  have e : ∀ i, β i * (a - t i - (a - (∑ j, β j * t j + ∑ j, κ j) / ∑ j, β j)) =
      β i * ((∑ j, β j * t j + ∑ j, κ j) / ∑ j, β j) - β i * t i := fun i => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring

theorem rhoH_shift {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a d : ℝ) (t : J → ℝ) :
    rhoH β κ a (fun i => t i + d) = rhoH β κ a t - d := by
  unfold rhoH
  have hB : (∑ i, β i) ≠ 0 := hβ.ne'
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  field_simp
  ring

theorem kH_shift {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a d : ℝ) (t : J → ℝ) (i : J) :
    kH β κ a (fun j => t j + d) i = kH β κ a t i := by
  unfold kH
  rw [rhoH_shift hβ]
  ring

theorem VH_shift {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a d : ℝ) (t : J → ℝ) (i : J) :
    VH β κ ν a (fun j => t j + d) i - VH β κ ν a t i = d * (ν i * kH β κ a t i - κ i) := by
  unfold VH
  rw [kH_shift hβ, rhoH_shift hβ]
  ring

theorem total_shift_gain {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a d : ℝ) (t : J → ℝ) :
    ∑ i, VH β κ ν a (fun j => t j + d) i - ∑ i, VH β κ ν a t i =
      d * ∑ i, (ν i - 1) * kH β κ a t i := by
  rw [← Finset.sum_sub_distrib]
  simp only [VH_shift hβ]
  rw [← Finset.mul_sum]
  congr 1
  have := sum_kH hβ κ a t
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_comm (ν _)] at this ⊢
  rw [this]

theorem total_shift_pos {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a : ℝ) {d : ℝ} (hd : 0 < d)
    (t : J → ℝ) (hν : ∀ i, 1 < ν i) (hk : ∀ i, 0 ≤ kH β κ a t i) (hk' : ∃ i, 0 < kH β κ a t i) :
    ∑ i, VH β κ ν a t i < ∑ i, VH β κ ν a (fun j => t j + d) i := by
  have e := total_shift_gain hβ κ ν a d t
  obtain ⟨i₀, hi₀⟩ := hk'
  have hpos : 0 < ∑ i, (ν i - 1) * kH β κ a t i :=
    lt_of_lt_of_le (mul_pos (sub_pos.2 (hν i₀)) hi₀)
      (Finset.single_le_sum (f := fun i => (ν i - 1) * kH β κ a t i)
        (fun i _ => mul_nonneg (sub_pos.2 (hν i)).le (hk i)) (Finset.mem_univ i₀))
  nlinarith [mul_pos hd hpos]

theorem race_not_justified_bt [Nonempty C.State] {G : Finset W.Being} (hT : Contract.BoundedTransfers C G)
    {β κ ν : J → ℝ} (hβ : 0 < ∑ i, β i) {a d : ℝ} (hd : 0 < d) {t : J → ℝ} {κ₀ : C.State → ℝ}
    {lloc lco : C.Law} (hloc : ∀ s, Contract.total C G lloc s = κ₀ s + ∑ i, VH β κ ν a t i)
    (hco : ∀ s, Contract.total C G lco s = κ₀ s + ∑ i, VH β κ ν a (fun j => t j + d) i)
    (hout : ∀ s b, b ∉ G → C.welfare lloc s b ≤ C.welfare lco s b) (hf : lco ∈ C.feasible)
    (hν : ∀ i, 1 < ν i) (hk : ∀ i, 0 ≤ kH β κ a t i) (hk' : ∃ i, 0 < kH β κ a t i) : ¬ C.Justified lloc :=
  hT.not_justified_of_total hf hout hloc hco (total_shift_pos hβ κ ν a hd t hν hk hk')

theorem owner_polity_loses (a : ℝ) {d : ℝ} (hd : 0 < d) :
    VH (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] (fun _ => 3 / 2) a (fun _ => d) 0 <
      VH (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] (fun _ => 3 / 2) a (fun _ => 0) 0 := by
  have hβ : (0 : ℝ) < ∑ _i : Fin 2, (1 : ℝ) := by norm_num
  have e := VH_shift hβ ![2, 0] (fun _ => (3 / 2 : ℝ)) a d (fun _ => 0) 0
  have hk : kH (fun _ : Fin 2 => (1 : ℝ)) ![2, 0] a (fun _ => 0) 0 = 1 := by
    unfold kH rhoH
    norm_num [Fin.sum_univ_two]
  rw [hk] at e
  norm_num at e
  linarith

end Polities

section Monopsony

noncomputable def surplus (a b p q : ℝ) : ℝ := (p - a) * q - b * q ^ 2 / 2

theorem exemption_short_of_efficient {a b p w qw qC : ℝ} (hb : 0 < b) (hqw : b * qw = w - a) (hqC : b * qC = p - a)
    (hwp : w < p) : surplus a b p qw < surplus a b p qC := by
  unfold surplus
  have hlt : qw < qC := by nlinarith
  have hp : p - a = b * qC := hqC.symm
  rw [hp]
  nlinarith [mul_pos hb (mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt))]

theorem exemption_beats_monopsony {a b p w qw qM : ℝ} (hb : 0 < b) (hqw : b * qw = w - a)
    (hqM : 2 * b * qM = p - a) (hwM : a + p < 2 * w) (hwp : w ≤ p) : surplus a b p qM < surplus a b p qw := by
  unfold surplus
  have h1 : qM < qw := by nlinarith
  have h2 : qw ≤ 2 * qM := by nlinarith
  have hp : p - a = 2 * b * qM := hqM.symm
  rw [hp]
  have h3 : 0 < 3 * qM - qw + (2 * qM - qw) := by nlinarith
  nlinarith [mul_pos hb (mul_pos (sub_pos.2 h1) h3), mul_nonneg hb.le (mul_nonneg (sub_pos.2 h1).le
    (sub_nonneg.2 h2))]

theorem exemption_rejected_bt [Nonempty C.State] {G : Finset W.Being} (hT : Contract.BoundedTransfers C G)
    {a b p w qw qC : ℝ} (hb : 0 < b) (hqw : b * qw = w - a) (hqC : b * qC = p - a) (hwp : w < p)
    {κ₀ : C.State → ℝ} {lE lR : C.Law} (hE : ∀ s, Contract.total C G lE s = κ₀ s + surplus a b p qw)
    (hR : ∀ s, Contract.total C G lR s = κ₀ s + surplus a b p qC)
    (hout : ∀ s c, c ∉ G → C.welfare lE s c ≤ C.welfare lR s c) (hf : lR ∈ C.feasible) : ¬ C.Justified lE :=
  hT.not_justified_of_total hf hout hE hR (exemption_short_of_efficient hb hqw hqC hwp)

theorem monopsony_rejected_bt [Nonempty C.State] {G : Finset W.Being} (hT : Contract.BoundedTransfers C G)
    {a b p w qw qM : ℝ} (hb : 0 < b) (hqw : b * qw = w - a) (hqM : 2 * b * qM = p - a) (hwM : a + p < 2 * w)
    (hwp : w ≤ p) {κ₀ : C.State → ℝ} {lM lE : C.Law}
    (hM : ∀ s, Contract.total C G lM s = κ₀ s + surplus a b p qM)
    (hE : ∀ s, Contract.total C G lE s = κ₀ s + surplus a b p qw)
    (hout : ∀ s c, c ∉ G → C.welfare lM s c ≤ C.welfare lE s c) (hf : lE ∈ C.feasible) : ¬ C.Justified lM :=
  hT.not_justified_of_total hf hout hM hE (exemption_beats_monopsony hb hqw hqM hwM hwp)

end Monopsony

section Security

variable {X : Type*}

theorem no_liability_rejected_bt [Nonempty C.State] [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} {x xs : X}
    (hc : StrictMono c) (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥)
    (hx : Lex.Minimizes c x) (hs : Torts.EfficientCare c π H xs) {G : Finset W.Being} {lN lL : C.Law}
    {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lN lL κ (Torts.socialCost c π H x) (Torts.socialCost c π H xs))
    (hT : Contract.BoundedTransfers C G) (hf : lL ∈ C.feasible) : ¬ C.Justified lN := by
  refine h.not_justified_bt hT hf ?_
  have hne := Torts.none_inefficient hc hpays hx
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact lt_of_le_of_lt (hs y) (not_le.1 hy)

end Security

end Lex.StatusLifts
