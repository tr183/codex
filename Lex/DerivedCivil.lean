import Lex.Checks
import Lex.IP
import Lex.Contracts
import Lex.ContinuumExistence
import Lex.BoundedTransfers
import Lex.Succession
import Lex.Property
import Lex.CivilGaps
import Lex.GeneralTheorems

open Finset Filter

namespace Lex
namespace DerivedCivil

section Pattern

variable {W : World} {C : Contract W}

theorem value_id_lt_of_group {l l' : C.Law} {G : Finset W.Being} {κ : ℝ} (hκ : ∀ b ∈ G, C.chance b = κ)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hle : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ ∑ b ∈ G, C.welfare l' s b)
    (hlt : ∃ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := hlt
  have hG : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with h | h
    · simp [h] at hs₀
    · exact h
  obtain ⟨b₀, hb₀⟩ := hG
  have hκ0 : 0 < κ := hκ b₀ hb₀ ▸ C.chance_pos b₀
  refine (eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have key : ∀ s, C.prob s * κ * (∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) ≤
      ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) := by
    intro s
    rw [← Finset.sum_sdiff hsub]
    have e : ∑ b ∈ G, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) =
        C.prob s * κ * (∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [hκ b hb]
    have hn : 0 ≤ ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) :=
      Finset.sum_nonneg fun b hb => mul_nonneg (Contract.weight_pos s b).le
        (sub_nonneg.2 (hout s b (Finset.mem_sdiff.1 hb).2))
    linarith
  unfold Contract.value
  simp only [id]
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  have e2 : ∀ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * C.welfare l' s b -
      ∑ b ∈ W.upto T, C.prob s * C.chance b * C.welfare l s b =
      ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) := fun s _ => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl e2]
  refine Finset.sum_pos' (fun s _ => le_trans ?_ (key s)) ⟨s₀, C.mem_states s₀, lt_of_lt_of_le ?_ (key s₀)⟩
  · exact mul_nonneg (mul_nonneg (C.prob_pos s).le hκ0.le) (sub_nonneg.2 (hle s))
  · exact mul_pos (mul_pos (C.prob_pos s₀) hκ0) (sub_pos.2 hs₀)

theorem value_id_lt_of_group_expect {l l' : C.Law} {G : Finset W.Being} {κ : ℝ} (hκ : ∀ b ∈ G, C.chance b = κ)
    (hG : G.Nonempty) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l s b <
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨b₀, hb₀⟩ := hG
  have hκ0 : 0 < κ := hκ b₀ hb₀ ▸ C.chance_pos b₀
  refine (eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have key : ∀ s, C.prob s * κ * (∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) ≤
      ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) := by
    intro s
    rw [← Finset.sum_sdiff hsub]
    have e : ∑ b ∈ G, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) =
        C.prob s * κ * (∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [hκ b hb]
    have hn : 0 ≤ ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) :=
      Finset.sum_nonneg fun b hb => mul_nonneg (Contract.weight_pos s b).le
        (sub_nonneg.2 (hout s b (Finset.mem_sdiff.1 hb).2))
    linarith
  unfold Contract.value
  simp only [id]
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  have e2 : ∀ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * C.welfare l' s b -
      ∑ b ∈ W.upto T, C.prob s * C.chance b * C.welfare l s b =
      ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) := fun s _ => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl e2]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ C.states) => key s
  have e3 : ∑ s ∈ C.states, C.prob s * κ * (∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) =
      κ * (∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l' s b -
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l s b) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have := mul_pos hκ0 (sub_pos.2 hlt)
  linarith

theorem justified_of_group_best_expect {lE : C.Law} {G : Finset W.Being} {κ : ℝ} (hκ : ∀ b ∈ G, C.chance b = κ)
    (hG : G.Nonempty) (hE : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b) ∧
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l s b <
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare lE s b) :
    C.Justified lE :=
  Checks.justified_of_util_best hE fun l hl hne =>
    let ⟨h1, h2⟩ := hfam l hl hne
    value_id_lt_of_group_expect hκ hG h1 h2

theorem justified_of_group_best {lE : C.Law} {G : Finset W.Being} {κ : ℝ} (hκ : ∀ b ∈ G, C.chance b = κ)
    (hE : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE → (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b) ∧
      (∀ s, ∑ b ∈ G, C.welfare l s b ≤ ∑ b ∈ G, C.welfare lE s b) ∧
      ∃ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare lE s b) :
    C.Justified lE :=
  Checks.justified_of_util_best hE fun l hl hne =>
    let ⟨h1, h2, h3⟩ := hfam l hl hne
    value_id_lt_of_group hκ h1 h2 h3

theorem justified_of_pair_best {lE : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hE : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE →
      (∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare lE s x + C.welfare lE s y) ∧
      (∃ s, C.welfare l s x + C.welfare l s y < C.welfare lE s x + C.welfare lE s y) ∧
      ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare lE s b) :
    C.Justified lE :=
  Checks.justified_of_util_best hE fun l hl hne =>
    let ⟨h1, h2, h3⟩ := hfam l hl hne
    Contract.value_id_lt_of_total hxy hch h1 h2 h3

end Pattern

section LeastTerm

variable {W : World} {C : Contract W} {ip : ℝ → C.Law} {cr : W.Being} {U : Finset W.Being} {wk : IP.Work}
  {val pay dw : W.Being → ℝ} {base' : C.State → W.Being → ℝ}

theorem least_justified_wide [DecidableEq W.Being] (h : IP.OneWork C ip cr U wk val pay dw base') {κ : ℝ}
    (hκ : ∀ b ∈ insert cr U, C.chance b = κ) (hu : wk.UniqueOpt)
    (hall : ∀ l ∈ C.feasible, ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ l = ip x) : C.Justified (ip wk.least) := by
  have hl0 : 0 ≤ wk.least := IP.Work.least_nonneg
  have hl1 : wk.least ≤ 1 := IP.Work.least_le_one hu.prof_pos hu.le_one
  refine Checks.justified_of_util_best (h.feasible _ hl0 hl1) fun l hl hne => ?_
  obtain ⟨x, hx0, hx1, rfl⟩ := hall l hl
  have hx : x ≠ wk.least := fun e => hne (by rw [e])
  exact h.utilitarian_lt hκ hx0 hx1 hl0 hl1 (IP.Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx0 hx)

end LeastTerm

section Proceeds

theorem every_chooser_iff_thresholds {ι : Type*} (I : Finset ι) (w a b : ι → ℝ) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i)) ↔
      ∀ t : ℝ, ∑ i ∈ I, w i * min (a i) t ≤ ∑ i ∈ I, w i * min (b i) t :=
  Chooser.chooser_le_iff_stopLoss I w b a

theorem proceeds_many_iff {ι : Type*} (I : Finset ι) (w a b : ι → ℝ) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i)) ↔
      ∀ t : ℝ, ∑ i ∈ I, w i * min (a i) t ≤ ∑ i ∈ I, w i * min (b i) t :=
  Chooser.chooser_le_iff_stopLoss I w b a

theorem min_incr {u v x t : ℝ} (huv : u ≤ v) (hx : 0 ≤ x) :
    0 ≤ min (v + x) t - min v t ∧ min (v + x) t - min v t ≤ min (u + x) t - min u t := by
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem proceeds_transfer_prefers {ι : Type*} [DecidableEq ι] {I : Finset ι} {w a b : ι → ℝ} {i₀ j : ι}
    (hi₀ : i₀ ∈ I) (hj : j ∈ I) (hne : i₀ ≠ j) {u v x : ℝ} (ha₀ : a i₀ = v + x) (hb₀ : b i₀ = v) (haj : a j = u)
    (hbj : b j = u + x) (hrest : ∀ i ∈ I, i ≠ i₀ → i ≠ j → a i = b i) (huv : u ≤ v) (hx : 0 ≤ x)
    (hw0 : 0 ≤ w i₀) (hw : w i₀ ≤ w j) :
    ∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i) := by
  refine (every_chooser_iff_thresholds I w a b).2 fun t => ?_
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have hsub : ({i₀, j} : Finset ι) ⊆ I := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hi₀
    · rw [Finset.mem_singleton.1 hi]; exact hj
  have hz : ∀ i ∈ I, i ∉ ({i₀, j} : Finset ι) → w i * min (b i) t - w i * min (a i) t = 0 := by
    intro i hi hn
    have h1 : i ≠ i₀ := fun e => hn (by rw [e]; exact Finset.mem_insert_self _ _)
    have h2 : i ≠ j := fun e => hn (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hrest i hi h1 h2, sub_self]
  rw [← Finset.sum_subset hsub hz, Finset.sum_pair hne, ha₀, hb₀, haj, hbj]
  obtain ⟨h1, h2⟩ := min_incr (t := t) huv hx
  have hwj : 0 ≤ w j := hw0.trans hw
  nlinarith [mul_le_mul_of_nonneg_right hw h1, mul_le_mul_of_nonneg_left h2 hwj]

theorem proceeds_leak_many {ι : Type*} {I : Finset ι} {w a b : ι → ℝ}
    (hlt : ∑ i ∈ I, w i * b i < ∑ i ∈ I, w i * a i) :
    ¬ ∀ φ : ℝ → ℝ, Chooser φ → ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i) :=
  fun h => absurd (h id chooser_id) (not_le.2 hlt)

end Proceeds

section Remedies

variable {W : World} {C : Contract W}

open Contracts

theorem expectation_justified_wide {lE : C.Law} {bu se : W.Being} {v pE : ℝ} {cost : C.State → ℝ}
    (hbs : bu ≠ se) (hch : C.chance bu = C.chance se) (hE : ExpectationPlays C bu se v pE cost lE)
    (hEf : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE → (∃ pX D t q, Plays C bu se v pX cost l D t q) ∧
      (∃ s, C.welfare l s bu + C.welfare l s se < C.welfare lE s bu + C.welfare lE s se) ∧
      ∀ s b, b ≠ bu → b ≠ se → C.welfare l s b ≤ C.welfare lE s b) :
    C.Justified lE :=
  justified_of_pair_best hbs hch hEf fun l hl hne => by
    obtain ⟨⟨pX, D, t, q, hX⟩, hlt, hrest⟩ := hfam l hl hne
    exact ⟨pair_le_expectation hX hE, hlt, hrest⟩

open Classical in

theorem expectation_justified_damages {lE : C.Law} {bu se : W.Being} {v pE : ℝ} {cost : C.State → ℝ}
    (hbs : bu ≠ se) (hch : C.chance bu = C.chance se) (hE : ExpectationPlays C bu se v pE cost lE)
    (hEf : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE →
      ((∃ pX D, Plays C bu se v pX cost l D true (fun s => decide (cost s ≤ D)) ∧
          ∃ s, D < cost s ∧ cost s < v ∨ v < cost s ∧ cost s ≤ D) ∨
        (∃ pX D, Plays C bu se v pX cost l D true (fun _ => true)) ∧ ∃ s, v < cost s) ∧
      ∀ s b, b ≠ bu → b ≠ se → C.welfare l s b ≤ C.welfare lE s b) :
    C.Justified lE := by
  refine expectation_justified_wide hbs hch hE hEf fun l hl hne => ?_
  obtain ⟨hf, hrest⟩ := hfam l hl hne
  rcases hf with ⟨pX, D, hX, hc⟩ | ⟨⟨pX, D, hX⟩, s, hs⟩
  · exact ⟨⟨pX, D, true, _, hX⟩, damages_misallocate hX hE hc, hrest⟩
  · refine ⟨⟨pX, D, true, _, hX⟩, ⟨s, ?_⟩, hrest⟩
    have e : C.welfare lE s bu + C.welfare lE s se = joint v (cost s) v := by
      rw [(hE s).1, (hE s).2]; exact joint_eq _ _ _ _
    rw [e, joint_expectation, max_eq_right (by linarith), (hX s).1, (hX s).2]
    simp only [buyerPay, sellerWelfare]
    linarith

open Classical in

theorem leaving_justified_wide {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hDf : lD ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lD →
      (l = lS ∨ ∃ pN, Plays C x y v pN cost l 0 true (fun s => decide (cost s ≤ 0))) ∧
      ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare lD s b)
    (habuse : ∃ s, v < cost s) (hcheap : ∃ s, 0 < cost s ∧ cost s < v) : C.Justified lD := by
  have hE : ExpectationPlays C x y v p cost lD := fun s => ⟨h.exit_x s, h.exit_y s⟩
  have hS : Plays C x y v p cost lS 0 true (fun _ => true) := fun s => by
    refine ⟨?_, ?_⟩
    · rw [h.bound_x]; rfl
    · rw [h.bound_y]; rfl
  refine expectation_justified_damages hxy hch hE hDf fun l hl hne => ?_
  obtain ⟨hf, hrest⟩ := hfam l hl hne
  refine ⟨?_, hrest⟩
  rcases hf with rfl | ⟨pN, hN⟩
  · exact Or.inr ⟨⟨p, 0, hS⟩, habuse⟩
  · obtain ⟨s, h1, h2⟩ := hcheap
    exact Or.inl ⟨pN, 0, hN, s, Or.inl ⟨h1, h2⟩⟩

end Remedies

section Spendthrift

variable {W : World} {C : Contract W}

theorem spendthrift_pair_superior {lS lV : C.Law} {k c : W.Being} {t : C.State → ℝ} (hkc : k ≠ c)
    (hch : C.chance k = C.chance c)
    (hk : ∀ s, C.welfare lV s k = C.welfare lS s k - t s) (hc : ∀ s, C.welfare lV s c = C.welfare lS s c + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lS s c ≤ C.welfare lS s k - t s)
    (hrest : ∀ s b, b ≠ k → b ≠ c → C.welfare lS s b ≤ C.welfare lV s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lS s c + t s ≤ C.welfare lS s k - t s) : C.Superior lV lS :=
  Contract.transfer_superior hkc hch hk hc ht hmeans hrest hpos

theorem spendthrift_pair_not_justified {lS lV : C.Law} {k c : W.Being} {t : C.State → ℝ} (hkc : k ≠ c)
    (hch : C.chance k = C.chance c)
    (hk : ∀ s, C.welfare lV s k = C.welfare lS s k - t s) (hc : ∀ s, C.welfare lV s c = C.welfare lS s c + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lS s c ≤ C.welfare lS s k - t s)
    (hrest : ∀ s b, b ≠ k → b ≠ c → C.welfare lS s b ≤ C.welfare lV s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lS s c + t s ≤ C.welfare lS s k - t s) (hVf : lV ∈ C.feasible) :
    ¬ C.Justified lS :=
  fun hj => hj.2 lV hVf (spendthrift_pair_superior hkc hch hk hc ht hmeans hrest hpos)

theorem threshold_one_to_many {m : ℕ} (g : ℝ) (r τ : Fin m → ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (hmeans : ∀ i, r i + τ i ≤ g - ∑ j, τ j) (t : ℝ) :
    min g t + ∑ i, min (r i) t ≤ min (g - ∑ j, τ j) t + ∑ i, min (r i + τ i) t := by
  by_cases hT : t ≤ g - ∑ j, τ j
  · have hg : min g t = t := min_eq_right (hT.trans (by linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) => hτ j]))
    rw [hg, min_eq_right hT]
    have := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
      min_le_min_right t (show r i ≤ r i + τ i by linarith [hτ i])
    linarith
  · have hT' : g - ∑ j, τ j < t := lt_of_not_ge hT
    rw [min_eq_left hT'.le]
    have e1 : ∑ i, min (r i + τ i) t = ∑ i, (r i + τ i) :=
      Finset.sum_congr rfl fun i _ => min_eq_left (by linarith [hmeans i])
    have e2 : ∑ i, min (r i) t = ∑ i, r i :=
      Finset.sum_congr rfl fun i _ => min_eq_left (by linarith [hmeans i, hτ i])
    rw [e1, e2, Finset.sum_add_distrib]
    linarith [min_le_left g t]

theorem transfer_many_superior [DecidableEq W.Being] {m : ℕ} {lS lV : C.Law} {k : W.Being} {r : Fin m → W.Being}
    {τ : Fin m → C.State → ℝ} (hinj : Function.Injective r) (hkr : ∀ i, r i ≠ k)
    (hch : ∀ i, C.chance (r i) = C.chance k)
    (hk : ∀ s, C.welfare lV s k = C.welfare lS s k - ∑ j, τ j s)
    (hr : ∀ s i, C.welfare lV s (r i) = C.welfare lS s (r i) + τ i s) (hτ : ∀ i s, 0 ≤ τ i s)
    (hmeans : ∀ s i, C.welfare lS s (r i) + τ i s ≤ C.welfare lS s k - ∑ j, τ j s)
    (hout : ∀ s b, b ≠ k → (∀ i, b ≠ r i) → C.welfare lS s b = C.welfare lV s b)
    (hpos : ∃ i s, 0 < τ i s) : C.Superior lV lS := by
  set G : Finset W.Being := insert k (Finset.univ.map ⟨r, hinj⟩) with hGdef
  have hkG : k ∉ Finset.univ.map ⟨r, hinj⟩ := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, not_exists]
    exact fun i => hkr i

  have hsumG : ∀ (l : C.Law) (φ : ℝ → ℝ), Contract.gsum C G φ l =
      C.chance k * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s k) + ∑ i, φ (C.welfare l s (r i))) := by
    intro l φ
    unfold Contract.gsum Contract.expect
    rw [hGdef, Finset.sum_insert hkG, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hch, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]

  have hthr : ∀ s t, min (C.welfare lS s k) t + ∑ i, min (C.welfare lS s (r i)) t ≤
      min (C.welfare lV s k) t + ∑ i, min (C.welfare lV s (r i)) t := by
    intro s t
    rw [hk s]
    simp only [hr s]
    exact threshold_one_to_many (C.welfare lS s k) (fun i => C.welfare lS s (r i)) (fun i => τ i s)
      (fun i => hτ i s) (fun i => hmeans s i) t

  have hstate : ∀ φ, Chooser φ → ∀ s, φ (C.welfare lS s k) + ∑ i, φ (C.welfare lS s (r i)) ≤
      φ (C.welfare lV s k) + ∑ i, φ (C.welfare lV s (r i)) := by
    intro φ hφ s
    have := ContinuumExistence.dominance_weak (Finset.univ : Finset (Option (Fin m))) (fun _ => 1)
      (fun o => Option.elim o (C.welfare lS s k) fun i => C.welfare lS s (r i))
      (fun o => Option.elim o (C.welfare lV s k) fun i => C.welfare lV s (r i)) (fun t => by
        simp only [Fintype.sum_option, Option.elim, one_mul]
        exact hthr s t) hφ
    simpa only [Fintype.sum_option, Option.elim, one_mul] using this
  have hout' : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lV s b := by
    intro s b hb
    rw [hGdef, Finset.mem_insert, not_or, Finset.mem_map] at hb
    exact hout s b hb.1 fun i e => hb.2 ⟨i, Finset.mem_univ _, by simp [e]⟩
  obtain ⟨i₀, s₀, hpos₀⟩ := hpos
  set t₀ := C.welfare lV s₀ k
  refine Contract.superior_of_gsum G hout' (fun φ hφ => ?_) (chooser_min t₀) ?_
  · rw [hsumG, hsumG]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hstate φ hφ s) (C.prob_pos s).le) (C.chance_pos k).le
  · rw [hsumG, hsumG]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (hstate _ (chooser_min t₀) s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩) (C.chance_pos k)

    have hk0 : min (C.welfare lS s₀ k) t₀ = t₀ := by
      refine min_eq_right ?_
      show C.welfare lV s₀ k ≤ C.welfare lS s₀ k
      rw [hk s₀]; linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) => hτ j s₀]
    have hk1 : min (C.welfare lV s₀ k) t₀ = t₀ := min_self _
    have hlt0 : min (C.welfare lS s₀ (r i₀)) t₀ < min (C.welfare lV s₀ (r i₀)) t₀ := by
      have h1 : C.welfare lV s₀ (r i₀) ≤ t₀ := by
        show C.welfare lV s₀ (r i₀) ≤ C.welfare lV s₀ k
        rw [hr s₀ i₀, hk s₀]; exact hmeans s₀ i₀
      have h2 : C.welfare lS s₀ (r i₀) ≤ t₀ := by linarith [hr s₀ i₀, hτ i₀ s₀]
      rw [min_eq_left h1, min_eq_left h2, hr s₀ i₀]
      linarith
    have hle0 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        min (C.welfare lS s₀ (r i)) t₀ ≤ min (C.welfare lV s₀ (r i)) t₀ := fun i _ =>
      min_le_min_right t₀ (by rw [hr s₀ i]; linarith [hτ i s₀])
    have := Finset.sum_lt_sum hle0 ⟨i₀, Finset.mem_univ _, hlt0⟩
    rw [hk0, hk1]
    linarith

theorem spendthrift_many_not_justified [DecidableEq W.Being] {m : ℕ} {lS lV : C.Law} {k : W.Being}
    {r : Fin m → W.Being} {τ : Fin m → C.State → ℝ} (hinj : Function.Injective r) (hkr : ∀ i, r i ≠ k)
    (hch : ∀ i, C.chance (r i) = C.chance k)
    (hk : ∀ s, C.welfare lV s k = C.welfare lS s k - ∑ j, τ j s)
    (hr : ∀ s i, C.welfare lV s (r i) = C.welfare lS s (r i) + τ i s) (hτ : ∀ i s, 0 ≤ τ i s)
    (hmeans : ∀ s i, C.welfare lS s (r i) + τ i s ≤ C.welfare lS s k - ∑ j, τ j s)
    (hout : ∀ s b, b ≠ k → (∀ i, b ≠ r i) → C.welfare lS s b = C.welfare lV s b)
    (hpos : ∃ i s, 0 < τ i s) (hVf : lV ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lV hVf (transfer_many_superior hinj hkr hch hk hr hτ hmeans hout hpos)

end Spendthrift

section ForeignTrust

variable {W : World} {C : Contract W}

theorem foreign_trust_recognized {lN lR lD : C.Law} (hRf : lR ∈ C.feasible)
    (heq : ∀ s b, C.welfare lR s b = C.welfare lD s b) (hle : ∀ s b, C.welfare lN s b ≤ C.welfare lD s b)
    (hlt : ∃ s b, C.welfare lN s b < C.welfare lD s b) : ¬ C.Justified lN := by
  refine fun hj => hj.2 lR hRf (Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩)
  · rw [heq]; exact hle s b
  · obtain ⟨s, b, h⟩ := hlt
    exact ⟨s, b, by rw [heq]; exact h⟩

theorem foreign_trust_justified_iff {lR lD : C.Law} (hRf : lR ∈ C.feasible) (hDf : lD ∈ C.feasible)
    (heq : ∀ s b, C.welfare lR s b = C.welfare lD s b) : C.Justified lR ↔ C.Justified lD :=
  General.justified_iff_congr hRf hDf fun s b => (heq s b).symm

theorem foreign_shield_not_recognized {lR lS lV : C.Law} {k t : W.Being} (h : Succession.ShieldHarm C k t lS lV)
    (hk : W.actor k) (hVf : lV ∈ C.feasible) (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lS s b) :
    ¬ C.Justified lR :=
  Contract.through_another_le hVf (h.superior hk) hle

end ForeignTrust

section Sorting

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

theorem justified_sorts {lE l : C.Law} {go : C.State → ι → Prop} (hS : Contract.Sorting v ok)
    (hT : Contract.BoundedTransfers C G) (hE : Contract.Alloc C G lE I base v ok) (hEf : lE ∈ C.feasible)
    (hX : Contract.Alloc C G l I base v go) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hj : C.Justified l) : ∀ s, ∀ i ∈ I, (0 < v s i → go s i) ∧ (v s i < 0 → ¬ go s i) := by
  intro s i hi
  refine ⟨fun hv => ?_, fun hv hg => ?_⟩
  · by_contra hg
    have hok : ok s i := by
      by_contra hn
      exact absurd (hS.fail s i hn) (not_le.2 hv)
    exact Contract.Sorting.not_justified_bt hS hX hE hout ⟨s, i, hi, Or.inr ⟨hok, hg, hv⟩⟩ hT hEf hj
  · have hok : ¬ ok s i := fun h => absurd (hS.pass s i h) (not_le.2 hv)
    exact Contract.Sorting.not_justified_bt hS hX hE hout ⟨s, i, hi, Or.inl ⟨hg, hok, hv⟩⟩ hT hEf hj

variable {baseb : C.State → W.Being → ℝ} {θ : W.Being → ℝ}

theorem nested_test_paretoBetter {lA lB : C.Law} {goA goB : C.State → ι → Prop} (hS : Contract.Sorting v ok)
    (hθ : ∀ b ∈ G, 0 ≤ θ b) (hA : CivilGaps.SharedAlloc C G lA I baseb θ v goA)
    (hB : CivilGaps.SharedAlloc C G lB I baseb θ v goB)
    (hnest : ∀ s, ∀ i ∈ I, ¬ (goA s i ↔ goB s i) → (goA s i ↔ ok s i))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lA s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ (goA s i ↔ goB s i) ∧ v s i ≠ 0) (hpos : ∃ b ∈ G, 0 < θ b) :
    C.ParetoBetter lA lB := by
  have hitem : ∀ s, ∀ i ∈ I, Contract.gated (goB s i) (v s i) ≤ Contract.gated (goA s i) (v s i) := by
    intro s i hi
    refine Contract.gated_le (fun hb ha => ?_) (fun ha hb => ?_)
    · have hd : ¬ (goA s i ↔ goB s i) := fun e => ha (e.2 hb)
      exact hS.fail s i fun ho => ha ((hnest s i hi hd).2 ho)
    · have hd : ¬ (goA s i ↔ goB s i) := fun e => hb (e.1 ha)
      exact hS.pass s i ((hnest s i hi hd).1 ha)
  have hsum : ∀ s, ∑ i ∈ I, Contract.gated (goB s i) (v s i) ≤ ∑ i ∈ I, Contract.gated (goA s i) (v s i) :=
    fun s => Finset.sum_le_sum (hitem s)
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hA.welfare_eq s b hb, hB.welfare_eq s b hb]
      nlinarith [mul_le_mul_of_nonneg_left (hsum s) (hθ b hb)]
    · exact hout s b hb
  · obtain ⟨s, i, hi, hd, hv⟩ := herr
    obtain ⟨b, hb, hθb⟩ := hpos
    have hlt : Contract.gated (goB s i) (v s i) < Contract.gated (goA s i) (v s i) := by
      have hc := hnest s i hi hd
      refine Contract.gated_lt ?_
      rcases lt_or_gt_of_ne hv with hv | hv
      ·
        have hno : ¬ ok s i := fun h => absurd (hS.pass s i h) (not_le.2 hv)
        have ha : ¬ goA s i := fun h => hno (hc.1 h)
        exact Or.inl ⟨by by_contra hb'; exact hd ⟨fun h => absurd h ha, fun h => absurd h hb'⟩, ha, hv⟩
      · have hyes : ok s i := by
          by_contra hn
          exact absurd (hS.fail s i hn) (not_le.2 hv)
        have ha : goA s i := hc.2 hyes
        exact Or.inr ⟨ha, fun hb' => hd ⟨fun _ => hb', fun _ => ha⟩, hv⟩
    have hsl : ∑ j ∈ I, Contract.gated (goB s j) (v s j) < ∑ j ∈ I, Contract.gated (goA s j) (v s j) :=
      Finset.sum_lt_sum (hitem s) ⟨i, hi, hlt⟩
    refine ⟨s, b, ?_⟩
    rw [hA.welfare_eq s b hb, hB.welfare_eq s b hb]
    nlinarith [mul_lt_mul_of_pos_left hsl hθb]

theorem nested_test_not_justified {lA lB : C.Law} {goA goB : C.State → ι → Prop} (hS : Contract.Sorting v ok)
    (hθ : ∀ b ∈ G, 0 ≤ θ b) (hA : CivilGaps.SharedAlloc C G lA I baseb θ v goA)
    (hB : CivilGaps.SharedAlloc C G lB I baseb θ v goB)
    (hnest : ∀ s, ∀ i ∈ I, ¬ (goA s i ↔ goB s i) → (goA s i ↔ ok s i))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lA s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ (goA s i ↔ goB s i) ∧ v s i ≠ 0) (hpos : ∃ b ∈ G, 0 < θ b)
    (hAf : lA ∈ C.feasible) : ¬ C.Justified lB :=
  fun hj => hj.2 lA hAf (Contract.superior_of_paretoBetter
    (nested_test_paretoBetter hS hθ hA hB hnest hout herr hpos))

end Sorting

section Thresholds

variable {W : World} {C : Contract W}

theorem gsum_eq_product (G : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) :
    Contract.gsum C G φ l = ∑ x ∈ G ×ˢ C.states, C.chance x.1 * C.prob x.2 * φ (C.welfare l x.2 x.1) :=
  General.gsum_eq_product G φ l

theorem prefers_iff_thresholds {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) :
    C.Prefers lP lN ↔ ∀ t : ℝ, Contract.gsum C G (fun x => min x t) lN ≤ Contract.gsum C G (fun x => min x t) lP :=
  General.prefers_iff_cutoffs G hout

theorem superior_of_threshold {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b)
    (h : ∀ t : ℝ, Contract.gsum C G (fun x => min x t) lN ≤ Contract.gsum C G (fun x => min x t) lP) {t₀ : ℝ}
    (h₀ : Contract.gsum C G (fun x => min x t₀) lN < Contract.gsum C G (fun x => min x t₀) lP) :
    C.Superior lP lN :=
  General.superior_of_cutoff G hout h h₀

end Thresholds

section Takings

variable {W : World} {C : Contract W}

open Classical in

noncomputable def takeGain (bad : C.State → Prop) (V : C.State → ℝ) (v k : ℝ) (s : C.State) : ℝ :=
  if bad s ∨ k < V s then V s - v else 0

open Classical in

theorem takeGain_le (bad : C.State → Prop) (V : C.State → ℝ) (v k : ℝ) (s : C.State) :
    takeGain bad V v k s ≤ takeGain bad V v v s := by
  unfold takeGain
  by_cases hb : bad s
  · simp [hb]
  · simp only [hb, false_or]
    split_ifs <;> linarith

open Classical in

theorem takeGain_lt {bad : C.State → Prop} {V : C.State → ℝ} {v k : ℝ} {s : C.State} (hb : ¬ bad s)
    (h : k < V s ∧ V s < v ∨ v < V s ∧ V s ≤ k) : takeGain bad V v k s < takeGain bad V v v s := by
  unfold takeGain
  simp only [hb, false_or]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h2.le)]; linarith
  · rw [ite_eq_right (not_lt.2 h2), ite_eq_left h1]; linarith

theorem compensation_justified_wide {lk : C.Law} {G : Finset W.Being} {κ : ℝ} (hκ : ∀ b ∈ G, C.chance b = κ)
    {official : W.Being} {V : C.State → ℝ} {v : ℝ} {base : C.State → ℝ} (hkf : lk ∈ C.feasible)
    (hk : ∀ s, ∑ b ∈ G, C.welfare lk s b = base s + takeGain (fun s => C.bad s official) V v v s)
    (hfam : ∀ l ∈ C.feasible, l ≠ lk → ∃ k, k ≠ v ∧
      (∀ s, ∑ b ∈ G, C.welfare l s b = base s + takeGain (fun s => C.bad s official) V v k s) ∧
      (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lk s b) ∧
      ∃ s, ¬ C.bad s official ∧ (k < V s ∧ V s < v ∨ v < V s ∧ V s ≤ k)) :
    C.Justified lk := by
  refine justified_of_group_best hκ hkf fun l hl hne => ?_
  obtain ⟨k, -, htot, hout, s₀, hb, hV⟩ := hfam l hl hne
  refine ⟨hout, fun s => ?_, ⟨s₀, ?_⟩⟩
  · rw [htot, hk]; linarith [takeGain_le (fun s => C.bad s official) V v k s]
  · rw [htot, hk]; linarith [takeGain_lt (bad := fun s => C.bad s official) hb hV]

end Takings

end DerivedCivil
end Lex
