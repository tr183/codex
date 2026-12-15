import Lex.DoubleDistortion
import Lex.Employment

open Finset Filter

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

theorem justified_of_equalize_bound {G : Finset W.Being} {l : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hl : l ∈ C.feasible) (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l s b = m s)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, ∑ b ∈ G, C.welfare l' s b ≤ G.card * m s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b) : C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  have hp : C.Prefers l l' := prefers_of_equalize_ge hch heq (hbound l' hl') (hout l' hl')
  obtain ⟨φ, hφ, hlt⟩ := hsup.2
  obtain ⟨T, h1, h2⟩ := ((hp.apply φ hφ).and hlt).exists
  linarith

theorem justified_of_equalShare {G : Finset W.Being} {l : C.Law} (hl : l ∈ C.feasible)
    (hch : ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b')
    (hshare : ∀ s, ∀ b ∈ G, ∀ b' ∈ G, C.welfare l s b = C.welfare l s b')
    (hmax : ∀ l' ∈ C.feasible, ∀ s, ∑ b ∈ G, C.welfare l' s b ≤ ∑ b ∈ G, C.welfare l s b)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b) : C.Justified l := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · exact justified_of_equalize_bound (m := fun _ => 0) (w0 := 0) hl (by simp) (by simp) (by simp) hout
  refine justified_of_equalize_bound (m := fun s => C.welfare l s b₀) (w0 := C.chance b₀) hl
    (fun b hb => hch b hb b₀ hb₀) (fun s b hb => hshare s b hb b₀ hb₀) (fun l' hl' s => ?_) hout
  refine (hmax l' hl' s).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun b hb => hshare s b hb b₀ hb₀, Finset.sum_const, nsmul_eq_mul]

end Contract

namespace EqualizeBound

open DoubleDistortion DoubleDistortion.Models

noncomputable abbrev Rstar : Regime Bool := ksReplace (fun _ => 1) R₀ bE

theorem Rstar_feasible : Rstar ∈ ksC.feasible :=
  ⟨Or.inr rfl, selfSelects_ksReplace _ _ R₀_selfSelects,
    budget_ksReplace _ (by norm_num [Fintype.sum_bool]) R₀_budget⟩

theorem ks_total_le {R : Regime Bool} (hR : R ∈ ksC.feasible) :
    util vM R false (R.y false) + util vM R true (R.y true) ≤ 11 / 4 := by
  obtain ⟨hb, hS, hB⟩ := hR
  have hyf : R.y false = 1 ∨ R.y false = 2 := (hS false).1
  have hyt : R.y true = 1 ∨ R.y true = 2 := (hS true).1
  have hB' : 2 * R.g ≤ R.T (R.y false) + R.T (R.y true) := by
    simp only [Budget, Fintype.sum_bool] at hB
    linarith
  have key : util vM R false (R.y false) + util vM R true (R.y true) ≤
      1 - R.b (R.y false) + (3 * R.y true + 1) / 4 - R.b (R.y true) := by
    show (R.y false - (R.y false - 1) - R.T (R.y false) - R.b (R.y false) + R.g) +
      (R.y true - (R.y true - 1) / 4 - R.T (R.y true) - R.b (R.y true) + R.g) ≤ _
    linarith
  have hb' : R.b = bR ∨ R.b = bE := hb
  rcases hb' with hb | hb <;> rw [hb] at key <;> rcases hyf with h1 | h1 <;> rcases hyt with h2 | h2 <;>
    rw [h1, h2] at key ⊢ <;> norm_num [bR, bE] at key ⊢ <;> linarith

theorem Rstar_welfare (s : Fin 3) : ∀ b ∈ ({0, 1} : Finset Worlds.Gen3.B3), ksC.welfare Rstar s b = 11 / 8 := by
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  have hf := ks_instance.2 false
  have ht := ks_instance.2 true
  rcases hb with rfl | rfl
  · show wR Rstar s 0 = 11 / 8
    simp only [wR, ite_true]
    linarith
  · show wR Rstar s 1 = 11 / 8
    simp only [wR]
    norm_num
    linarith

theorem ks_efficient_justified_witness : ksC.Justified Rstar := by
  refine Contract.justified_of_equalize_bound (G := {0, 1}) (m := fun _ => 11 / 8) (w0 := 1) Rstar_feasible
    (fun _ _ => rfl) Rstar_welfare (fun R hR s => ?_) (fun R _ s b hb => ?_)
  · rw [Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    show wR R s 0 + wR R s 1 ≤ _
    simp only [wR]
    norm_num
    linarith [ks_total_le hR]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    show wR R s b ≤ wR Rstar s b
    simp [wR, hb.1, hb.2]

theorem efficient_rule_witness :
    ksC.Justified Rstar ∧ SelfSelects vM {1, 2} Rstar ∧ Budget (fun _ => 1) 0 Rstar ∧
      burden (fun _ => 1) Rstar.b Rstar.y < burden (fun _ => 1) bR Rstar.y ∧
      (∀ bₑ ∈ ({bR, bE} : Set (ℝ → ℝ)),
        burden (fun _ => 1) (ksP.regime Rstar).b (ksP.regime Rstar).y ≤
          burden (fun _ => 1) bₑ (ksP.regime Rstar).y) ∧
      ¬ ksC.Justified R₀ ∧ BadMinority ksC := by
  have : Nonempty ksC.State := ⟨(0 : Fin 3)⟩
  have hJ := ks_efficient_justified_witness
  obtain ⟨-, hS, hB⟩ := Rstar_feasible
  refine ⟨hJ, hS, hB, ?_, fun bₑ hbₑ => Justified.efficient_rule ksP ⟨0, by simp⟩ hJ hS hB hbₑ,
    ks_consistent.1, ks_consistent.2⟩
  norm_num [burden, bE, bR, ksReplace, R₀, Fintype.sum_bool]

open Employment.Models

theorem employment_equal_split_justified : cT.Justified (LM.free, eqT) := by
  refine Contract.justified_of_equalize_bound (G := Finset.univ) (m := fun _ => 4 / 3) (w0 := 1)
    ⟨Set.mem_univ _, fun s => ?_⟩ (fun _ _ => rfl) (fun s b _ => ?_) (fun q hq s => ?_)
    (fun _ _ _ b hb => absurd (Finset.mem_univ b) hb)
  · show ∑ b, (4 / 3 - wM .free s b) = 0
    norm_num [wM, Fin.sum_univ_three]
  · show wM .free s b + (4 / 3 - wM .free s b) = 4 / 3
    ring
  · obtain ⟨l, τ⟩ := q
    have h := hq.2 s
    simp only [Fin.sum_univ_three] at h
    rw [Finset.card_univ, Fintype.card_fin]
    show ∑ b, (wM l s b + τ s b) ≤ _
    simp only [Fin.sum_univ_three]
    cases l <;> norm_num [wM] <;> linarith

end EqualizeBound

end Lex
