import Lex.AmountDue
import Lex.PairKept

namespace Lex.ReliefKept

open Finset Contract FiniteLots MinCascade OrdinalSuffering

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {h : ι} {s : ℝ → ℝ} {t o : ℝ}

structure Relief (P : Finset ι) (w x y : ι → ℝ) (h : ι) : Prop where
  nonneg : ∀ i ∈ P, 0 ≤ w i
  mem : h ∈ P
  pos : 0 < w h
  raised : y h < x h
  low : ∀ j ∈ P, x j < y j → x h ≤ x j

section Table

variable (R : Relief P w x y h)
include R

theorem not_weak : ¬ Weak P w y x := fun hW => by
  refine absurd (weak_iff_caps.1 hW (x h)) (not_le.2 (sum_lt_sum (fun i hi => ?_) ⟨h, R.mem, ?_⟩))
  · refine mul_le_mul_of_nonneg_left ?_ (R.nonneg i hi)
    rcases le_or_gt (y i) (x i) with h1 | h1
    · exact min_le_min_right _ h1
    · rw [min_eq_right (R.low i hi h1)]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ R.pos
    rw [min_self]; exact (min_le_left _ _).trans_lt R.raised

theorem suffering_not_sup (s0 : ∀ a, 0 ≤ s a) (anti : Antitone s) (strict : ∀ a b, a < b → 0 < s a → s b < s a) :
    ¬ Sup P w (fun i => -s (y i)) (fun i => -s (x i)) := by
  rcases eq_or_lt_of_le (s0 (y h)) with e | e
  ·
    intro hS
    obtain ⟨φ, hφ, hlt⟩ := hS.2
    refine absurd hlt (not_lt.2 (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 ?_) (R.nonneg i hi)))
    rcases le_or_gt (y i) (x i) with h1 | h1
    · exact neg_le_neg (anti h1)
    · have : s (x i) ≤ s (y h) := anti (R.raised.le.trans (R.low i hi h1))
      show -s (y i) ≤ -s (x i)
      linarith [s0 (y i)]
  · intro hS
    refine absurd (weak_iff_caps.1 hS.1 (-s (x h))) (not_le.2 (sum_lt_sum (fun i hi => ?_) ⟨h, R.mem, ?_⟩))
    · refine mul_le_mul_of_nonneg_left ?_ (R.nonneg i hi)
      rcases le_or_gt (y i) (x i) with h1 | h1
      · exact min_le_min_right _ (neg_le_neg (anti h1))
      · show min (-s (y i)) _ ≤ min (-s (x i)) _
        rw [min_eq_right (neg_le_neg (anti (R.low i hi h1)))]; exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ R.pos
      show min (-s (y h)) _ < min (-s (x h)) _
      rw [min_self]; exact (min_le_left _ _).trans_lt (neg_lt_neg (strict _ _ R.raised e))

theorem floor_up (hy : ∀ i ∈ P, t ≤ y i) : ∀ i ∈ P, t ≤ x i := fun i hi => by
  rcases le_or_gt (y i) (x i) with h1 | h1
  · exact (hy i hi).trans h1
  · exact (hy h R.mem).trans (R.raised.le.trans (R.low i hi h1))

theorem sup_of_cheap (ht : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) (hsep : ∀ i ∈ P, y i < x i → ∀ j ∈ P, x j < y j → x i ≤ x j) :
    Sup P w x y := by
  classical
  obtain ⟨g, hg, hmax⟩ := exists_max_image (P.filter fun i => y i < x i) x ⟨h, mem_filter.2 ⟨R.mem, R.raised⟩⟩
  rw [mem_filter] at hg
  exact AmountDue.sup_of_separated (m := x g) R.nonneg (fun j hj hlt => hsep g hg.1 hg.2 j hj hlt)
    (fun i hi hlt => hmax i (mem_filter.2 ⟨hi, hlt⟩)) ht ⟨h, R.mem, R.pos, R.raised⟩

end Table

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {r n : C.Law}

structure Laws (C : Contract W) (compt : C.State → W.Being → Prop) (r n : C.Law) (P : Finset ι) (w x y : ι → ℝ) (h : ι)
    (s : ℝ → ℝ) (o t : ℝ) : Prop extends Relief P w x y h where
  relief_mem : r ∈ C.feasible
  none_mem : n ∈ C.feasible
  gives : OnLots C (C.welfare r) (C.welfare n) P w x y
  suffers : OnLots C (negS C r) (negS C n) P w (fun i => -s (x i)) (fun i => -s (y i))
  s0 : ∀ a, 0 ≤ s a
  anti : Antitone s
  strict : ∀ a b, a < b → 0 < s a → s b < s a
  floorR : Floor C t r ↔ t ≤ o ∧ ∀ i ∈ P, t ≤ x i
  floorN : Floor C t n ↔ t ≤ o ∧ ∀ i ∈ P, t ≤ y i
  freeR : FreedomTest C compt r
  freeN : FreedomTest C compt n
  rights : RightsTest C r ↔ RightsTest C n

variable (L : Laws C compt r n P w x y h s o t)
include L

theorem relief_left : C.JustifiedWithin {r, n} r :=
  (FiniteLots.within_pair L.relief_mem L.none_mem).2 fun hs => not_weak L.toRelief ((superior_iff L.gives.symm).1 hs).1

theorem none_left_iff : C.JustifiedWithin {r, n} n ↔ ¬ Sup P w x y := by
  rw [Set.pair_comm]
  exact (FiniteLots.within_pair L.none_mem L.relief_mem).trans (not_congr (superior_iff L.gives))

theorem none_left_of_cost (hc : ∑ i ∈ P, w i * x i < ∑ i ∈ P, w i * y i) : C.JustifiedWithin {r, n} n :=
  (none_left_iff L).2 fun hs => absurd hs.1.mean (not_le.2 hc)

theorem none_not_left (ht : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i)
    (hsep : ∀ i ∈ P, y i < x i → ∀ j ∈ P, x j < y j → x i ≤ x j) : ¬ C.JustifiedWithin {r, n} n := fun hj =>
  (none_left_iff L).1 hj (sup_of_cheap L.toRelief ht hsep)

theorem relief_suffering : SufferingTest C id {r, n} r := by
  have h1 : ¬ SuperiorP C (negS C n) (negS C r) := fun hs =>
    suffering_not_sup L.toRelief L.s0 L.anti L.strict ((superiorP_iff L.suffers.symm).1 hs)
  by_cases h2 : SuperiorP C (negS C r) (negS C n)
  · exact suff_pass_pref h2.1
  · exact (suff_both_of_neither h2 h1).1

theorem floor_of (hf : Floor C t n) : Floor C t r :=
  L.floorR.2 ⟨(L.floorN.1 hf).1, floor_up L.toRelief (L.floorN.1 hf).2⟩

theorem relief_kept : r ∈ OrderOfDecision C id {r, n} compt t := by
  refine (PairKept.kept_left L.rights).2 ?_
  rintro ⟨-, h1 | h1 | h1⟩
  exacts [h1.2 (relief_suffering L), h1.2 L.freeR, h1.2 (floor_of L h1.1)]

theorem none_kept_iff : n ∈ OrderOfDecision C id {r, n} compt t ↔
    ¬ Sup P w (fun i => -s (x i)) (fun i => -s (y i)) ∧ (Floor C t r → Floor C t n) := by
  have hx : ¬ PrefersP C (C.welfare n) (C.welfare r) := fun hp => not_weak L.toRelief ((prefersP_iff L.gives.symm).1 hp)
  have h1 : SufferingTest C id {r, n} n ↔ ¬ Sup P w (fun i => -s (x i)) (fun i => -s (y i)) := by
    rw [← superiorP_iff L.suffers]
    refine ⟨fun h hs => suff_fail_sup hs hx h, fun h => (suff_both_of_neither h fun hs => ?_).2⟩
    exact suffering_not_sup L.toRelief L.s0 L.anti L.strict ((superiorP_iff L.suffers.symm).1 hs)
  rw [PairKept.kept_right L.rights, ← h1]
  have a := relief_suffering L
  have b := L.freeR
  have c := L.freeN
  have d := floor_of L
  generalize SufferingTest C id {r, n} r = Sr at *
  generalize SufferingTest C id {r, n} n = Sn at *
  generalize FreedomTest C compt r = Fr at *
  generalize FreedomTest C compt n = Fn at *
  generalize Floor C t r = Lr at *
  generalize Floor C t n = Ln at *
  tauto

end Lex.ReliefKept
