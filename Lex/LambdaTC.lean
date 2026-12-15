import Lex.LambdaDerived
import Lex.Markets
import Lex.Property

open Finset

namespace Lex.LambdaTC

section Scarcity

variable {A G : Type} [Fintype A]

noncomputable def recvG (x x' : A → G → ℝ) (g : G) : ℝ := ∑ i, max (x' i g - x i g) 0

noncomputable def paidG (x x' : A → G → ℝ) (g : G) : ℝ := ∑ i, max (-(x' i g - x i g)) 0

theorem recv_sub_paid (x x' : A → G → ℝ) (g : G) :
    recvG x x' g - paidG x x' g = ∑ i, x' i g - ∑ i, x i g := by
  unfold recvG paidG
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Contract.max_zero_sub_max_neg_zero _

theorem lam_ge_one_scarce [Fintype G] (E : Markets.Economy A G) {x x' : A → G → ℝ} (hx' : E.Feasible x')
    (hx : ∀ g, ∑ i, x i g = ∑ i, E.endow i g) (g : G) : recvG x x' g ≤ paidG x x' g := by
  have h1 := recv_sub_paid x x' g
  have h2 := hx'.2 g
  rw [hx g] at h1
  linarith

theorem exhaust_needed :
    recvG (fun (_ : Fin 1) (_ : Fin 1) => (0 : ℝ)) (fun _ _ => 1) 0 = 1 ∧
      paidG (fun (_ : Fin 1) (_ : Fin 1) => (0 : ℝ)) (fun _ _ => 1) 0 = 0 := by
  simp [recvG, paidG]

theorem lam_ge_one_of_Scarce {W : World} [Fintype W.Being] {G : Type} [Fintype G] {C : Contract W}
    {E : C.State → Markets.Economy W.Being G} {alloc : C.Law → C.State → W.Being → G → ℝ}
    (hS : Markets.Scarce C E alloc) {l l' : C.Law} (hl' : l' ∈ C.feasible) (s : C.State)
    (hx : ∀ g, ∑ b, alloc l s b g = ∑ b, (E s).endow b g) (g : G) :
    recvG (alloc l s) (alloc l' s) g ≤ paidG (alloc l s) (alloc l' s) g :=
  lam_ge_one_scarce (E s) (hS l' hl' s) hx g

end Scarcity

structure TCosts where
  e : ℝ
  a : ℝ
  c : ℝ
  v : ℝ
  δ : ℝ
  he : 0 ≤ e
  ha : 0 ≤ a
  hc : 0 ≤ c
  hv : 0 ≤ v
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1

namespace TCosts

variable (t : TCosts)

def burden : ℝ := 1 + t.e + t.a + t.c + t.v

noncomputable def lam : ℝ := t.burden / t.δ

noncomputable def leak : ℝ := t.burden * (1 / t.δ - 1)

theorem decompose : t.lam = 1 + t.e + t.a + t.c + t.v + t.leak := by
  have := t.hδ0
  unfold lam leak burden
  field_simp
  ring

theorem leak_nonneg : 0 ≤ t.leak := by
  unfold leak burden
  have h1 : 1 ≤ 1 / t.δ := by rw [le_div_iff₀ t.hδ0]; linarith [t.hδ1]
  have h2 : 0 ≤ 1 + t.e + t.a + t.c + t.v := by linarith [t.he, t.ha, t.hc, t.hv]
  exact mul_nonneg h2 (by linarith)

theorem lam_ge_one : 1 ≤ t.lam := by
  rw [decompose]; linarith [t.he, t.ha, t.hc, t.hv, t.leak_nonneg]

def Zero : Prop := t.e = 0 ∧ t.a = 0 ∧ t.c = 0 ∧ t.v = 0 ∧ t.δ = 1

theorem lam_eq_one_iff : t.lam = 1 ↔ t.Zero := by
  constructor
  · intro h
    unfold lam burden at h
    rw [div_eq_one_iff_eq t.hδ0.ne'] at h
    have := t.he; have := t.ha; have := t.hc; have := t.hv; have := t.hδ1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    unfold lam burden
    rw [h1, h2, h3, h4, h5]; norm_num

theorem lam_gt_one_iff : 1 < t.lam ↔ ¬ t.Zero := by
  rw [← t.lam_eq_one_iff]
  constructor
  · intro h e; linarith
  · intro h; exact lt_of_le_of_ne t.lam_ge_one (Ne.symm h)

theorem lam_gt_one_of_pos (h : 0 < t.e ∨ 0 < t.a ∨ 0 < t.c ∨ 0 < t.v ∨ t.δ < 1) : 1 < t.lam := by
  rw [lam_gt_one_iff]
  rintro ⟨h1, h2, h3, h4, h5⟩
  rcases h with h | h | h | h | h <;> linarith

theorem zero_tc_bounded {W : World} {C : Contract W} {G : Finset W.Being} (h : t.Zero) :
    Contract.CostlyTransfers C G t.lam ↔ Contract.BoundedTransfers C G := by
  rw [(t.lam_eq_one_iff).2 h]
  exact Contract.costlyTransfers_one_iff

end TCosts

theorem mirrlees_term {ι : Type} [Fintype ι] (E : LambdaDerived.Economy ι) (x : LambdaDerived.Scheme ι)
    (hB : E.Balanced x) (hr : 0 < E.received x) :
    0 ≤ E.paid x / E.received x - 1 ∧
      (E.IC x → E.Unique → ∀ i j, E.slack i j < E.gain x j - E.gain x i → 0 < E.paid x / E.received x - 1) := by
  refine ⟨?_, fun hIC hU i j h => ?_⟩
  · have := E.lam_ge_one x hB
    have : 1 ≤ E.paid x / E.received x := (one_le_div₀ hr).2 this
    linarith
  · have := E.lam_gt_one x hIC hB hU h
    have : 1 < E.paid x / E.received x := (one_lt_div₀ hr).2 this
    linarith

end Lex.LambdaTC
