import Lex.BareTerms
import Lex.BareShares

open Finset Filter

namespace Lex.BareWorks

open Contract BareAnyTwo BareTransfers

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem net_states (S : Finset W.Being) (u v : C.State → W.Being → ℝ) :
    net C S u v = ∑ s ∈ C.states, C.prob s * ∑ b ∈ S, C.chance b * (u s b - v s b) := by
  unfold net
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem longer_term_less [DecidableEq W.Being] {cr : W.Being} {U : Finset W.Being} {pay dw : C.State → W.Being → ℝ} (hcr : cr ∉ U)
    (gain : ∀ s, C.welfare l' s cr ≤ C.welfare l s cr + ∑ u ∈ U, pay s u)
    (lose : ∀ s, ∀ u ∈ U, C.welfare l' s u ≤ C.welfare l s u - pay s u - dw s u) (hpay : ∀ s, ∀ u ∈ U, 0 ≤ pay s u)
    (hdw : ∀ s, ∀ u ∈ U, 0 ≤ dw s u) (counts : ∀ u ∈ U, C.chance cr ≤ C.chance u) (hs : ∃ s, ∃ u ∈ U, 0 < dw s u) :
    net C (insert cr U) (C.welfare l') (C.welfare l) < 0 := by
  have key : ∀ s, ∑ b ∈ insert cr U, C.chance b * (C.welfare l' s b - C.welfare l s b) ≤ -∑ u ∈ U, C.chance u * dw s u := fun s => by
    rw [Finset.sum_insert hcr, ← Finset.sum_neg_distrib]
    have h1 : C.chance cr * (C.welfare l' s cr - C.welfare l s cr) ≤ ∑ u ∈ U, C.chance u * pay s u :=
      calc C.chance cr * (C.welfare l' s cr - C.welfare l s cr) ≤ C.chance cr * ∑ u ∈ U, pay s u :=
            mul_le_mul_of_nonneg_left (by linarith [gain s]) (C.chance_pos cr).le
        _ = ∑ u ∈ U, C.chance cr * pay s u := Finset.mul_sum _ _ _
        _ ≤ ∑ u ∈ U, C.chance u * pay s u :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (counts u hu) (hpay s u hu)
    have h2 : ∑ u ∈ U, C.chance u * (C.welfare l' s u - C.welfare l s u) ≤ ∑ u ∈ U, (-(C.chance u * dw s u) - C.chance u * pay s u) :=
      Finset.sum_le_sum fun u hu => by
        have := mul_le_mul_of_nonneg_left (show C.welfare l' s u - C.welfare l s u ≤ -(pay s u + dw s u) by linarith [lose s u hu]) (C.chance_pos u).le
        linarith
    rw [Finset.sum_sub_distrib] at h2
    linarith
  rw [net_states]
  obtain ⟨s₀, u₀, hu₀, h0⟩ := hs
  refine Finset.sum_neg' (fun s _ => mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le ((key s).trans ?_)) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact neg_nonpos.2 (Finset.sum_nonneg fun u hu => mul_nonneg (C.chance_pos u).le (hdw s u hu))
  · refine mul_neg_of_pos_of_neg (C.prob_pos s₀) ((key s₀).trans_lt (neg_neg_of_pos ?_))
    exact Finset.sum_pos' (fun u hu => mul_nonneg (C.chance_pos u).le (hdw s₀ u hu)) ⟨u₀, hu₀, mul_pos (C.chance_pos u₀) h0⟩

theorem longer_term_verdicts [DecidableEq W.Being] {cr : W.Being} {U : Finset W.Being} (ho : ∀ s b, b ∉ insert cr U → C.welfare l' s b = C.welfare l s b)
    (h : net C (insert cr U) (C.welfare l') (C.welfare l) < 0) :
    ¬ C.Superior l' l ∧ ∀ᶠ T in atTop, C.value T id l' < C.value T id l :=
  ⟨not_superior_of_net_neg ho h, (value_id_sub ho).mono fun T hT => by linarith⟩

theorem least_term_kept [DecidableEq W.Being] {cr : W.Being} {U : Finset W.Being} (hl : l ∈ C.feasible) (hcr : cr ∉ U)
    (counts : ∀ u ∈ U, C.chance cr ≤ C.chance u) (ho : ∀ k ∈ C.feasible, ∀ s b, b ∉ insert cr U → C.welfare k s b = C.welfare l s b)
    (menu : ∀ k ∈ C.feasible, k ≠ l →
      ((∀ s, ∀ b ∈ insert cr U, C.welfare k s b ≤ C.welfare l s b) ∧ ∃ s, ∃ b ∈ insert cr U, C.welfare k s b < C.welfare l s b) ∨
      ∃ pay dw : C.State → W.Being → ℝ, (∀ s, C.welfare k s cr ≤ C.welfare l s cr + ∑ u ∈ U, pay s u) ∧
        (∀ s, ∀ u ∈ U, C.welfare k s u ≤ C.welfare l s u - pay s u - dw s u ∧ 0 ≤ pay s u ∧ 0 ≤ dw s u) ∧ ∃ s, ∃ u ∈ U, 0 < dw s u) :
    C.Justified l := by
  refine BareTerms.justified_of_totals hl fun k hk hne => ⟨insert cr U, ho k hk, ?_⟩
  rcases menu k hk hne with ⟨h1, s₀, b₀, hb₀, h2⟩ | ⟨pay, dw, h1, h2, h3⟩
  · rw [net_states]
    refine Finset.sum_neg' (fun s _ => mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (Finset.sum_nonpos fun b hb =>
      mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le (sub_nonpos.2 (h1 s b hb)))) ⟨s₀, C.mem_states s₀, mul_neg_of_pos_of_neg (C.prob_pos s₀) ?_⟩
    exact Finset.sum_neg' (fun b hb => mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le (sub_nonpos.2 (h1 s₀ b hb)))
      ⟨b₀, hb₀, mul_neg_of_pos_of_neg (C.chance_pos b₀) (sub_neg.2 h2)⟩
  · exact longer_term_less hcr h1 (fun s u hu => (h2 s u hu).1) (fun s u hu => (h2 s u hu).2.1) (fun s u hu => (h2 s u hu).2.2) counts h3

theorem charge_pays_at_cost {G : Finset W.Being} {lam h : ℝ} (hlam : 0 ≤ lam) {p : C.State → ℝ → ℝ} {q q' κ : C.State → ℝ}
    (free : ∀ s, total C G l s ≤ κ s + p s (q s) - h * q s) (charged : ∀ s, κ s + p s (q' s) - h * q' s ≤ total C G l' s)
    (cost : ∀ s, (lam - 1) * lossOf C G l l' s ≤ (p s (q' s) - h * q' s) - (p s (q s) - h * q s))
    (hs : ∃ s, (lam - 1) * lossOf C G l l' s < (p s (q' s) - h * q' s) - (p s (q s) - h * q s))
    (hP : Payback C G lam l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : ¬ C.Justified l := by
  have e := fun s => gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  refine not_justified_of_payback hP hlam hout (fun s => by linarith [e s, free s, charged s, cost s]) ?_
  obtain ⟨s, h0⟩ := hs
  exact ⟨s, by linarith [e s, free s, charged s]⟩

theorem charge_pays {G : Finset W.Being} {h : ℝ} {p : C.State → ℝ → ℝ} {q q' κ : C.State → ℝ}
    (free : ∀ s, total C G l s ≤ κ s + p s (q s) - h * q s) (charged : ∀ s, κ s + p s (q' s) - h * q' s ≤ total C G l' s)
    (choice : ∀ s x, p s x - h * x ≤ p s (q' s) - h * q' s) (hs : ∃ s, p s (q s) - h * q s < p s (q' s) - h * q' s)
    (hP : Payback C G 1 l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : ¬ C.Justified l := by
  refine charge_pays_at_cost zero_le_one free charged (fun s => by linarith [choice s (q s)]) ?_ hP hout
  obtain ⟨s, h0⟩ := hs
  exact ⟨s, by linarith⟩

theorem injuries_pooled {S : Finset W.Being} {m : ℝ} {a k t : W.Being → ℝ} (hout : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (pool : ∀ s, ∀ b ∈ S, C.welfare l' s b = m) (expect : ∀ b ∈ S, C.expWelfare l b ≤ Contract.mass C * (a b - k b + t b))
    (cancel : ∑ b ∈ S, C.chance b * t b ≤ 0) (covers : ∑ b ∈ S, C.chance b * (a b - k b) ≤ (∑ b ∈ S, C.chance b) * m) : C.Prefers l' l := by
  refine (BareGoods.even_prefers_iff hout pool).2 ?_
  have hM : 0 ≤ Contract.mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  calc ∑ b ∈ S, C.chance b * C.expWelfare l b ≤ ∑ b ∈ S, C.chance b * (Contract.mass C * (a b - k b + t b)) :=
        Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (expect b hb) (C.chance_pos b).le
    _ = Contract.mass C * (∑ b ∈ S, C.chance b * (a b - k b) + ∑ b ∈ S, C.chance b * t b) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ Contract.mass C * ((∑ b ∈ S, C.chance b) * m) := mul_le_mul_of_nonneg_left (by linarith) hM
    _ = _ := by ring

theorem likeStart_case {S : Finset W.Being} {β K K' : ℝ} {t : W.Being → ℝ} (hout : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (pool : ∀ s, ∀ b ∈ S, C.welfare l' s b = β - K') (hL : PremiseFacts.LikeStart C S l β K t) (hK : K' ≤ K) : C.Prefers l' l :=
  injuries_pooled (a := fun _ => β) (k := fun _ => K) (t := t) hout pool (fun b hb => (hL.mean b hb).le) hL.cancel.le (by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun b _ => (C.chance_pos b).le))

namespace Models

open Freedom.Small BareShares.Models

theorem two_mem {b : B3} (h : b ∈ ({0, 1} : Finset B3)) : b = 0 ∨ b = 1 := by revert h; revert b; decide

theorem dolphin {x y x' y' : ℝ} (k l : Bool) (s : S4) (b : B3) (h : b ∉ ({0, 1} : Finset B3)) :
    (twoM x y x' y').welfare k s b = (twoM x y x' y').welfare l s b := le_antisymm (out2 k l s b h) (out2 l k s b h)

example : (twoM 6 6 8 5).Justified true := by
  refine least_term_kept (cr := (1 : Fin 3)) (U := {0}) (Set.mem_univ _) (by decide) (fun u hu => ?_) (fun k _ s b hb => dolphin k true s b fun h => hb ?_)
    fun k _ hne => Or.inr ⟨fun _ _ => 1, fun _ _ => 1, fun s => ?_, fun s u hu => ⟨?_, by norm_num, by norm_num⟩, (0, 0), 0, Finset.mem_singleton_self _, by norm_num⟩
  · rw [Finset.mem_singleton.1 hu]; show chance3 1 ≤ chance3 0; simp [chance3]
  · rcases two_mem h with e | e <;> rw [e] <;> decide
  · have hk : k = false := by cases k <;> simp_all
    rw [hk, Finset.sum_singleton]; show twoW 6 6 8 5 false s 1 ≤ twoW 6 6 8 5 true s 1 + 1; norm_num [twoW]
  · have hk : k = false := by cases k <;> simp_all
    rw [hk, Finset.mem_singleton.1 hu]; show twoW 6 6 8 5 false s 0 ≤ twoW 6 6 8 5 true s 0 - 1 - 1; norm_num [twoW]

example : ¬ (twoM 8 (-8) 8 (-6)).Justified false := by
  have ht : ∀ (m : Bool) (s : S4), Contract.total (twoM 8 (-8) 8 (-6)) ({0, 1} : Finset B3) m s = twoW 8 (-8) 8 (-6) m s 0 + twoW 8 (-8) 8 (-6) m s 1 :=
    fun m s => Finset.sum_pair (by decide)
  refine charge_pays (l' := true) (G := ({0, 1} : Finset B3)) (h := 2) (p := fun _ x => 4 * x - x ^ 2 / 2) (q := fun _ => 4) (q' := fun _ => 2) (κ := fun _ => 0)
    (fun s => ?_) (fun s => ?_) (fun s x => ?_) ⟨(0, 0), by norm_num⟩ (BareTerms.payback_of_no_loser (Set.mem_univ _) fun s b hb => ?_) fun s b hb => out2 _ _ s b hb
  · rw [ht]; norm_num [twoW]
  · rw [ht]; norm_num [twoW]
  · nlinarith [sq_nonneg (x - 2)]
  · rcases two_mem hb with e | e <;> rw [e]
    · show twoW 8 (-8) 8 (-6) false s 0 ≤ twoW 8 (-8) 8 (-6) true s 0; norm_num [twoW]
    · show twoW 8 (-8) 8 (-6) false s 1 ≤ twoW 8 (-8) 8 (-6) true s 1; norm_num [twoW]

example : (twoM 8 6 (15 / 2) (15 / 2)).Prefers true false := by
  refine injuries_pooled (S := ({0, 1} : Finset B3)) (m := 15 / 2) (a := fun _ => 10) (k := fun _ => 3) (t := fun b => if b = 0 then 1 else -1)
    (fun s b hb => dolphin _ _ s b hb) (fun s b hb => ?_) (fun b hb => ?_) ?_ ?_
  · rcases two_mem hb with e | e <;> rw [e]
    · show twoW 8 6 (15 / 2) (15 / 2) true s 0 = 15 / 2; norm_num [twoW]
    · show twoW 8 6 (15 / 2) (15 / 2) true s 1 = 15 / 2; norm_num [twoW]
  · unfold Contract.expWelfare Contract.mass
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ((twoM 8 6 (15 / 2) (15 / 2)).prob_pos s).le
    rcases two_mem hb with e | e <;> rw [e]
    · show twoW 8 6 (15 / 2) (15 / 2) false s 0 ≤ _; norm_num [twoW]
    · show twoW 8 6 (15 / 2) (15 / 2) false s 1 ≤ _; norm_num [twoW]
  · show ∑ b ∈ ({0, 1} : Finset B3), chance3 b * (if b = 0 then (1 : ℝ) else -1) ≤ 0
    rw [Finset.sum_pair (by decide)]; norm_num [chance3]
  · show ∑ b ∈ ({0, 1} : Finset B3), chance3 b * ((10 : ℝ) - 3) ≤ (∑ b ∈ ({0, 1} : Finset B3), chance3 b) * (15 / 2)
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [chance3]

end Models

end Lex.BareWorks
