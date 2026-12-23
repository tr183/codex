import Lex.GroupLift
import Lex.MarketGaps
import Lex.ConstGapsII

open Finset Filter

namespace Lex

open Contract

namespace GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {G : Finset W.Being}

theorem change_of_gain {l l' : C.Law} {D : ℝ} (hout : ∀ s c, c ∉ G → C.welfare l s c = C.welfare l' s c)
    (hgain : ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare l s c - C.welfare l' s c) = D) :
    ∀ᶠ T in atTop, change C T l l' = -(D * ∑ c ∈ G, C.chance c) := by
  filter_upwards [(Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  unfold change
  rw [value_by_being, value_by_being, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset hsub fun c _ hc => by simp only [id, hout _ c hc, sub_self], Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← hgain c hc, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring

theorem eventually_neg_iff {f : ℕ → ℝ} {a k : ℝ} (h : ∀ᶠ T in atTop, f T = a) :
    (∀ᶠ T in atTop, f T + k < 0) ↔ k < -a := by
  constructor
  · intro H
    obtain ⟨T, h1, h2⟩ := (H.and h).exists
    rw [h2] at h1; linarith
  · intro H
    filter_upwards [h] with T hT
    rw [hT]; linarith

theorem aside_outside {l l' : C.Law} {b : W.Being} (h : ∀ s, C.welfare l s b = C.welfare l' s b) :
    aside C compt l l' b = 0 := by
  classical
  unfold aside
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [h s, sub_self, max_self, ite_self, mul_zero]

theorem aside_le (l l' : C.Law) (b : W.Being) :
    aside C compt l l' b ≤ ∑ s ∈ C.states, C.prob s * max (C.welfare l s b - C.welfare l' s b) 0 := by
  classical
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  split_ifs
  exacts [le_rfl, le_max_right _ _]

theorem aside_eq {l l' : C.Law} {b : W.Being} (h : ∀ s, compt s b) :
    aside C compt l l' b = ∑ s ∈ C.states, C.prob s * max (C.welfare l s b - C.welfare l' s b) 0 := by
  classical
  unfold aside
  exact Finset.sum_congr rfl fun s _ => by split_ifs with e; exacts [rfl, absurd (h s) e]

theorem pos_part_sum (f : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * max (f s) 0 = ∑ s ∈ C.states, C.prob s * max (-f s) 0 + ∑ s ∈ C.states, C.prob s * f s := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_add]
  congr 1
  rcases le_total 0 (f s) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

end GroupLift

namespace CoreInstances

open GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {G : Finset W.Being} {l : C.Law}

theorem freedomTest_iff_of_gain_exact {D : C.Law → ℝ}
    (hout : EachLift C l fun _ _ l' => ∀ s c, c ∉ G → C.welfare l s c = C.welfare l' s c)
    (hgain : EachLift C l fun _ _ l' =>
      ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare l s c - C.welfare l' s c) = D l') :
    FreedomTest C compt l ↔
      EachLift C l fun b _ l' => C.chance b * aside C compt l l' b < D l' * ∑ c ∈ G, C.chance c := by
  rw [freedomTest_iff]
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun l' =>
    forall_congr' fun hf => forall_congr' fun hl => ?_
  beta_reduce
  rw [eventually_neg_iff (change_of_gain (hout b x hx l' hf hl) (hgain b x hx l' hf hl)), neg_neg]

theorem weighedFreedomStrict_of_gain_exact {D Lb : C.Law → ℝ}
    (hout : EachLift C l fun _ _ l' => ∀ s c, c ∉ G → C.welfare l s c = C.welfare l' s c)
    (hgain : EachLift C l fun _ _ l' =>
      ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare l s c - C.welfare l' s c) = D l')
    (hloss : EachLift C l fun _ _ l' =>
      ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * max (C.welfare l' s c - C.welfare l s c) 0 ≤ Lb l')
    (hG : G.Nonempty) (hD : EachLift C l fun _ _ l' => 0 < D l')
    (hprot : EachLift C l fun b _ l' => b ∈ G → C.chance b * (Lb l' + D l') < D l' * ∑ c ∈ G, C.chance c) :
    FreedomTest C compt l := by
  refine (freedomTest_iff_of_gain_exact hout hgain).2 fun b x hx l' hf hl => ?_
  by_cases hb : b ∈ G
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le) (hprot b x hx l' hf hl hb)
    refine (aside_le l l' b).trans ?_
    rw [pos_part_sum (fun s => C.welfare l s b - C.welfare l' s b), hgain b x hx l' hf hl b hb]
    have := hloss b x hx l' hf hl b hb
    simp only [neg_sub]
    linarith
  · beta_reduce
    rw [aside_outside fun s => hout b x hx l' hf hl s b hb, mul_zero]
    exact mul_pos (hD b x hx l' hf hl) (Finset.sum_pos (fun c _ => C.chance_pos c) hG)

theorem not_weighedFreedomStrict_of_gain_exact {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {b : ι → W.Being}
    {x : ι → W.Liberty} {L : ι → C.Law} {D : ι → ℝ} (hx : ∀ i ∈ I, ¬ C.free l (b i) (x i))
    (hl : ∀ i ∈ I, ExactLift C l (b i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (hout : ∀ i ∈ I, ∀ s c, c ∉ G → C.welfare l s c = C.welfare (L i) s c)
    (hgain : ∀ i ∈ I, ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare l s c - C.welfare (L i) s c) = D i)
    (hD : ∑ i ∈ I, D i ≤ 0) : ¬ FreedomTest C compt l := by
  refine fails_of_weighted (w := fun _ => 1) hI (fun _ _ => one_pos) hx hl hf (Filter.Eventually.frequently ?_)
  filter_upwards [(Filter.eventually_all_finset I).2 fun i hi => change_of_gain (hout i hi) (hgain i hi)] with T hT
  rw [Finset.sum_congr rfl fun i hi => by rw [one_mul, hT i hi], Finset.sum_neg_distrib, ← Finset.sum_mul]
  have : 0 ≤ ∑ c ∈ G, C.chance c := Finset.sum_nonneg fun c _ => (C.chance_pos c).le
  nlinarith

end CoreInstances

namespace GroupLift

variable {W : World} {C : Contract W} {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ}
  {y : C.State → ℝ}

def Leaves (C : Contract W) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (l' : C.Law) (z : C.State → ℝ) :
    Prop :=
  (∀ s c, c ∈ G → C.welfare l' s c = base c + z s) ∧ ∀ s c, c ∉ G → C.welfare lr s c = C.welfare l' s c

theorem Leaves.gain (hR : C.Regulation G lf lr base m y) {l' : C.Law} {z : C.State → ℝ}
    (h : Leaves C G lr base l' z) : ∀ c ∈ G,
      ∑ s ∈ C.states, C.prob s * (C.welfare lr s c - C.welfare l' s c) = ∑ s ∈ C.states, C.prob s * (y s - z s) :=
  fun c hc => Finset.sum_congr rfl fun s _ => by rw [hR.regulated s c hc, h.1 s c hc]; ring

end GroupLift

namespace MarketGaps

open GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {G : Finset W.Being} {lf lr : C.Law}
  {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.weighedFreedomStrict_iff_protected_exact (hR : C.Regulation G lf lr base m y)
    {z : C.Law → C.State → ℝ} (hz : EachLift C lr fun _ _ l' => Leaves C G lr base l' (z l'))
    (hin : EachLift C lr fun b _ _ => b ∈ G ∧ ∀ s, compt s b) :
    FreedomTest C compt lr ↔ EachLift C lr fun b _ l' =>
      C.chance b * (∑ s ∈ C.states, C.prob s * max (z l' s - y s) 0 + ∑ s ∈ C.states, C.prob s * (y s - z l' s)) <
        (∑ s ∈ C.states, C.prob s * (y s - z l' s)) * ∑ c ∈ G, C.chance c := by
  rw [CoreInstances.freedomTest_iff_of_gain_exact (G := G)
    (D := fun l' => ∑ s ∈ C.states, C.prob s * (y s - z l' s)) (fun b x hx l' hf hl => (hz b x hx l' hf hl).2)
    fun b x hx l' hf hl => (hz b x hx l' hf hl).gain hR]
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun l' =>
    forall_congr' fun hf => forall_congr' fun hl => ?_
  obtain ⟨hb, hc⟩ := hin b x hx l' hf hl
  have e : aside C compt lr l' b = ∑ s ∈ C.states, C.prob s * max (z l' s - y s) 0 +
      ∑ s ∈ C.states, C.prob s * (y s - z l' s) := by
    have h1 : ∀ s, C.welfare lr s b - C.welfare l' s b = y s - z l' s := fun s => by
      rw [hR.regulated s b hb, (hz b x hx l' hf hl).1 s b hb]; ring
    rw [aside_eq hc]
    simp only [h1]
    rw [pos_part_sum (fun s => y s - z l' s)]
    simp only [neg_sub]
  beta_reduce
  rw [e]

end MarketGaps

namespace RegulationMenu

open GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {G : Finset W.Being} {lf lr : C.Law}
  {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.weighedFreedomStrict_exact (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    {z : C.Law → C.State → ℝ} (hz : EachLift C lr fun _ _ l' => Leaves C G lr base l' (z l'))
    (hin : EachLift C lr fun b _ _ => b ∉ G) :
    FreedomTest C compt lr ↔
      EachLift C lr fun _ _ l' => ∑ s ∈ C.states, C.prob s * z l' s < ∑ s ∈ C.states, C.prob s * y s := by
  rw [CoreInstances.freedomTest_iff_of_gain_exact (G := G)
    (D := fun l' => ∑ s ∈ C.states, C.prob s * (y s - z l' s)) (fun b x hx l' hf hl => (hz b x hx l' hf hl).2)
    fun b x hx l' hf hl => (hz b x hx l' hf hl).gain hR]
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun l' =>
    forall_congr' fun hf => forall_congr' fun hl => ?_
  have hχ : 0 < ∑ c ∈ G, C.chance c := Finset.sum_pos (fun c _ => C.chance_pos c) hG
  beta_reduce
  rw [aside_outside fun s => (hz b x hx l' hf hl).2 s b (hin b x hx l' hf hl), mul_zero]
  have e : ∑ s ∈ C.states, C.prob s * (y s - z l' s) =
      ∑ s ∈ C.states, C.prob s * y s - ∑ s ∈ C.states, C.prob s * z l' s := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]
  constructor
  · intro h
    by_contra hn
    exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hχ.le))
  · intro h
    exact mul_pos (by linarith) hχ

end RegulationMenu

namespace ConstGapsII

open GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {G : Finset W.Being} {lf lr : C.Law}
  {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.weighedFreedomStrict_protected_exact (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty)
    {z : C.Law → C.State → ℝ} (hz : EachLift C lr fun _ _ l' => Leaves C G lr base l' (z l'))
    (hlow : EachLift C lr fun _ _ l' => 0 < ∑ s ∈ C.states, C.prob s * (y s - z l' s))
    (hcond : EachLift C lr fun b _ l' => b ∈ G → C.chance b * aside C compt lr l' b <
      (∑ s ∈ C.states, C.prob s * (y s - z l' s)) * ∑ c ∈ G, C.chance c) : FreedomTest C compt lr := by
  refine (CoreInstances.freedomTest_iff_of_gain_exact (G := G)
    (D := fun l' => ∑ s ∈ C.states, C.prob s * (y s - z l' s)) (fun b x hx l' hf hl => (hz b x hx l' hf hl).2)
    fun b x hx l' hf hl => (hz b x hx l' hf hl).gain hR).2 fun b x hx l' hf hl => ?_
  by_cases hb : b ∈ G
  · exact hcond b x hx l' hf hl hb
  · beta_reduce
    rw [aside_outside fun s => (hz b x hx l' hf hl).2 s b hb, mul_zero]
    exact mul_pos (hlow b x hx l' hf hl) (Finset.sum_pos (fun c _ => C.chance_pos c) hG)

end ConstGapsII

namespace CoreInstances

open GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {G : Finset W.Being} {lf lr : C.Law}
  {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.tie_fails_weighing_exact (hR : C.Regulation G lf lr base m y) {ι : Type*} {I : Finset ι}
    (hI : I.Nonempty) {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law} {z : ι → C.State → ℝ}
    (hx : ∀ i ∈ I, ¬ C.free lr (b i) (x i)) (hl : ∀ i ∈ I, ExactLift C lr (b i) (x i) (L i))
    (hf : ∀ i ∈ I, L i ∈ C.feasible) (hz : ∀ i ∈ I, Leaves C G lr base (L i) (z i))
    (hsum : (∑ s ∈ C.states, C.prob s) * m - ∑ s ∈ C.states, C.prob s * y s ≤
      ∑ i ∈ I, ∑ s ∈ C.states, C.prob s * (z i s - y s))
    (hle : ∑ s ∈ C.states, C.prob s * y s ≤ (∑ s ∈ C.states, C.prob s) * m) : ¬ FreedomTest C compt lr := by
  refine not_weighedFreedomStrict_of_gain_exact (G := G) (D := fun i => ∑ s ∈ C.states, C.prob s * (y s - z i s)) hI
    hx hl hf (fun i hi => (hz i hi).2) (fun i hi => (hz i hi).gain hR) ?_
  have e : ∑ i ∈ I, ∑ s ∈ C.states, C.prob s * (y s - z i s) =
      -∑ i ∈ I, ∑ s ∈ C.states, C.prob s * (z i s - y s) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  rw [e]; linarith

variable {lS : C.Law} {supervisor : W.Being}

theorem Supervision.weighedFreedomStrict_exact {κ Δ : C.Law → ℝ} {caught : C.Law → C.State → Prop}
    (h : EachLift C lS fun _ _ l' => Finance.Supervision C G l' lS supervisor (κ l') (Δ l') (caught l'))
    (hG : G.Nonempty)
    (hgt : EachLift C lS fun _ _ l' => ∀ c ∈ G,
      0 < ∑ s ∈ C.states, C.prob s * (C.welfare lS s c - C.welfare l' s c))
    (hprot : EachLift C lS fun b _ l' => b ∈ G →
      C.chance b * (∑ s ∈ C.states, C.prob s * max (C.welfare l' s b - C.welfare lS s b) 0 +
        ∑ s ∈ C.states, C.prob s * (C.welfare lS s b - C.welfare l' s b)) <
      (∑ s ∈ C.states, C.prob s * (C.welfare lS s b - C.welfare l' s b)) * ∑ c ∈ G, C.chance c) :
    FreedomTest C compt lS := by
  classical
  obtain ⟨c0, hc0⟩ := hG
  have hg : EachLift C lS fun _ _ l' => ∀ c ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare lS s c - C.welfare l' s c) =
      ∑ s ∈ C.states, C.prob s * (C.welfare lS s c0 - C.welfare l' s c0) := by
    intro b x hx l' hf hl c hc
    rw [Supervision.gain (h b x hx l' hf hl) hc, Supervision.gain (h b x hx l' hf hl) hc0]
  refine (freedomTest_iff_of_gain_exact (G := G)
    (D := fun l' => ∑ s ∈ C.states, C.prob s * (C.welfare lS s c0 - C.welfare l' s c0))
    (fun b x hx l' hf hl s c hc => (h b x hx l' hf hl).outside s c hc) hg).2 fun b x hx l' hf hl => ?_
  by_cases hb : b ∈ G
  · have h1 := hprot b x hx l' hf hl hb
    rw [hg b x hx l' hf hl b hb] at h1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((aside_le lS l' b).trans ?_) (C.chance_pos b).le) h1
    rw [pos_part_sum (fun s => C.welfare lS s b - C.welfare l' s b), hg b x hx l' hf hl b hb]
    simp only [neg_sub]
    exact le_rfl
  · beta_reduce
    rw [aside_outside fun s => (h b x hx l' hf hl).outside s b hb, mul_zero]
    exact mul_pos (hgt b x hx l' hf hl c0 hc0) (Finset.sum_pos (fun c _ => C.chance_pos c) ⟨c0, hc0⟩)

open Classical in

theorem Supervision.tie_fails_weighing_exact {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {b : ι → W.Being}
    {x : ι → W.Liberty} {L : ι → C.Law} {κ Δ : ι → ℝ} {caught : ι → C.State → Prop}
    (hx : ∀ i ∈ I, ¬ C.free lS (b i) (x i)) (hl : ∀ i ∈ I, ExactLift C lS (b i) (x i) (L i))
    (hf : ∀ i ∈ I, L i ∈ C.feasible)
    (h : ∀ i ∈ I, Finance.Supervision C G (L i) lS supervisor (κ i) (Δ i) (caught i))
    (hle : ∑ i ∈ I, ((∑ s ∈ C.states with caught i s, C.prob s) * Δ i - κ i * mass C) ≤ 0) :
    ¬ FreedomTest C compt lS :=
  not_weighedFreedomStrict_of_gain_exact (G := G) hI hx hl hf (fun i hi s c hc => (h i hi).outside s c hc)
    (fun i hi _ hc => Supervision.gain (h i hi) hc) hle

end CoreInstances

namespace MarketGaps

open GroupLift

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop}

theorem ban_weighing_iff_exact {lB : C.Law}
    (hg : EachLift C lB fun b _ l' => ∀ s, C.welfare lB s b ≤ C.welfare l' s b) :
    FreedomTest C compt lB ↔ EachLift C lB fun _ _ l' => ∀ᶠ T in atTop, C.value T id l' < C.value T id lB :=
  freedomTest_iff_of_holder_gains fun b x hx l' hf hl s _ => hg b x hx l' hf hl s

theorem ban_separate {ι : Type*} {I : Finset ι} {b : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law}
    {K : ι → Set W.Being} {lB lE : C.Law} (hs : Separate C I lB lE L K) (hI : I.Nonempty)
    (hx : ∀ i ∈ I, ¬ C.free lB (b i) (x i)) (hl : ∀ i ∈ I, ExactLift C lB (b i) (x i) (L i))
    (hf : ∀ i ∈ I, L i ∈ C.feasible) :
    (FreedomTest C compt lB → ∀ᶠ T in atTop, C.value T id lE < C.value T id lB) ∧
      (ProvisionsComplete C → (∀ c y, ¬ C.free lB c y → ∃ i ∈ I, c = b i ∧ y = x i) →
        (∀ i ∈ I, ∀ s, C.welfare lB s (b i) ≤ C.welfare (L i) s (b i)) →
        (∃ δ : ℕ → ℝ, ∀ᶠ T in atTop, ∀ i ∈ I, change C T lB (L i) = δ T) →
        (FreedomTest C compt lB ↔ ∀ᶠ T in atTop, C.value T id lE < C.value T id lB)) := by
  refine ⟨fun h => ?_, fun hP hall hg ⟨δ, hδ⟩ =>
    separate_alike_iff hs hP hI hx hall hl hf (fun i hi s _ => hg i hi s) hδ⟩
  filter_upwards [all_lower h hx hl hf] with T hT
  have := Finset.sum_neg hT hI
  rw [separate_sum hs T] at this
  unfold change at this; linarith

section Surplus

variable {G : Finset W.Being} {k0 : C.State → ℝ} {χ : ℝ}

theorem block_weighing_iff_surplus_exact [Nonempty C.State] {lB : C.Law} {xB : ℝ} {xL : C.Law → ℝ}
    (hg : EachLift C lB fun b _ l' => ∀ s, C.welfare lB s b ≤ C.welfare l' s b) (hχ0 : 0 < χ)
    (hχ : ∀ b ∈ G, C.chance b = χ) (hB : Contract.Surplus C G k0 lB xB)
    (hL : EachLift C lB fun _ _ l' => Contract.Surplus C G k0 l' (xL l'))
    (hout : EachLift C lB fun _ _ l' => ∀ s b, b ∉ G → C.welfare lB s b = C.welfare l' s b) :
    FreedomTest C compt lB ↔ EachLift C lB fun _ _ l' => xL l' < xB := by
  rw [ban_weighing_iff_exact hg]
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun l' =>
    forall_congr' fun hf => forall_congr' fun hl => ?_
  exact util_lt_iff_of_surplus hχ0 hχ hB (hL b x hx l' hf hl) (hout b x hx l' hf hl)

theorem block_one_party_iff [Nonempty C.State] (hP : ProvisionsComplete C) {lB lM : C.Law} {xB xM : ℝ} {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free lB b x) (hsole : ∀ c y, ¬ C.free lB c y → c = b ∧ y = x)
    (hl : ExactLift C lB b x lM) (hf : lM ∈ C.feasible) (hg : ∀ s, C.welfare lB s b ≤ C.welfare lM s b) (hχ0 : 0 < χ)
    (hχ : ∀ b ∈ G, C.chance b = χ) (hB : Contract.Surplus C G k0 lB xB) (hM : Contract.Surplus C G k0 lM xM)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lM s b) : FreedomTest C compt lB ↔ xM < xB := by
  rw [← util_lt_iff_of_surplus hχ0 hχ hB hM hout,
    freedomTest_iff_of_list (I := Finset.univ) (b := fun _ : Unit => b) (x := fun _ => x) (L := fun _ => lM) hP
      (fun _ _ => hx) (fun c y hc => ⟨(), Finset.mem_univ _, hsole c y hc⟩) (fun _ _ => hl) (fun _ _ => hf)
      fun _ _ s _ => hg s]
  constructor
  · intro h
    filter_upwards [h () (Finset.mem_univ _)] with T hT
    unfold change at hT; linarith
  · intro h _ _
    filter_upwards [h] with T hT
    unfold change; linarith

theorem block_both_parties [Nonempty C.State] (hP : ProvisionsComplete C) {lB l₁ lM : C.Law} {xB xM : ℝ}
    {a b : W.Being} {x y : W.Liberty} (ha : ¬ C.free lB a x) (hl₁ : ExactLift C lB a x l₁) (hf₁ : l₁ ∈ C.feasible)
    (hidle : C.welfare l₁ = C.welfare lB) (hb : ¬ C.free l₁ b y) (hl : ExactLift C l₁ b y lM) (hf : lM ∈ C.feasible)
    (hfree : ∀ c z, C.free lM c z) (hg : ∀ s, C.welfare lB s b ≤ C.welfare lM s b) (hχ0 : 0 < χ)
    (hχ : ∀ b ∈ G, C.chance b = χ) (hB : Contract.Surplus C G k0 lB xB) (hM : Contract.Surplus C G k0 lM xM)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lM s b) :
    ¬ FreedomTest C compt lB ∧ (FreedomTest C compt l₁ ↔ xM < xB) := by
  refine ⟨fails_of_idle_lift ha hl₁ hf₁ hidle, block_one_party_iff hP hb (fun c z hc => sole_of_free hl hfree hc) hl hf
    (fun s => by rw [hidle]; exact hg s) hχ0 hχ (fun s => ?_) hM fun s c hc => by rw [hidle]; exact hout s c hc⟩
  have : Contract.total C G l₁ s = Contract.total C G lB s := by unfold Contract.total; rw [hidle]
  rw [this]; exact hB s

theorem idle_bound_dropped {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {t : ℝ}
    {lB l₁ : C.Law} {a : W.Being} {x : W.Liberty} (ha : ¬ C.free lB a x) (hl₁ : ExactLift C lB a x l₁)
    (hf₁ : l₁ ∈ C.feasible) (hS : l₁ ∈ S) (hw : C.welfare l₁ = C.welfare lB) (hs : C.suffering l₁ = C.suffering lB)
    (hT : AlikeReading.TiedAlike C A l₁ lB) (hF : FreedomTest C compt l₁) : lB ∉ OrderOfDecision C A S compt t := by
  rintro ⟨-, hn⟩
  have hns : negS C l₁ = negS C lB := by unfold negS; rw [hs]
  refine hn l₁ hS ⟨fun P hP h => ?_, FreedomTest C compt, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), hF,
    fails_of_idle_lift ha hl₁ hf₁ hw⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · intro l' hl' hsup
    rw [hns] at hsup
    have := h l' hl' hsup
    unfold ExcusedV at this ⊢
    rwa [hw]
  · exact hF
  · exact (AlikeReading.rightsTestR_congr hl₁.holds_eq hT).2 h
  · intro s b
    rw [hw]; exact h s b

theorem minimumWage_meets_rule_exact [Nonempty C.State] (L : Liberties C) {lW : C.Law} {xW : ℝ} {xL : C.Law → ℝ}
    (hg : EachLift C lW fun b _ l' => ∀ s, C.welfare lW s b ≤ C.welfare l' s b) (hχ0 : 0 < χ)
    (hχ : ∀ b ∈ G, C.chance b = χ) (hW : Contract.Surplus C G k0 lW xW)
    (hL : EachLift C lW fun _ _ l' => Contract.Surplus C G k0 l' (xL l'))
    (hout : EachLift C lW fun _ _ l' => ∀ s b, b ∉ G → C.welfare lW s b = C.welfare l' s b)
    (hlt : EachLift C lW fun _ _ l' => xL l' < xW) :
    FreedomTest C L.competent lW ∧ lW ∈ PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) := by
  have hF : FreedomTest C L.competent lW := (block_weighing_iff_surplus_exact hg hχ0 hχ hW hL hout).2 hlt
  have hw : WeighedFreedomStrict C L.competent L.lift lW :=
    fun b x hx hf => hF b x hx _ hf (L.exact lW b x hx hf)
  exact ⟨hF, exAnteFreedomStrict_of_weighed hw, noSurrenderEnforced_of_none fun _ _ _ h => h⟩

end Surplus

namespace TwoParties

open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE freeE)

noncomputable def w (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l.1 = true ∧ l.2 = true then (if b = 0 then 1 else if b = 1 then 1 else if b = 2 then -3 else 0) else 0

theorem w_ge (l : Bool × Bool) (s : Fin 3) (b : Fin 5) : -3 ≤ w l s b := by unfold w; split_ifs <;> norm_num

theorem w_le (l : Bool × Bool) (s : Fin 3) (b : Fin 5) : w l s b ≤ 1 := by unfold w; split_ifs <;> norm_num

noncomputable abbrev cT : Contract world :=
  Assemble.assemble (Bool × Bool) Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.offset w 3 20 (fun l s b => by linarith [w_ge l s b]) (by norm_num) fun l s _ _ g _ => by
      calc ∑ b ∈ g, (w l s b + 3) ≤ ∑ b : Fin 5, (w l s b + 3) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun b _ _ => by linarith [w_ge l s b]
        _ ≤ ∑ _b : Fin 5, (4 : ℝ) := Finset.sum_le_sum fun b _ => by linarith [w_le l s b]
        _ = 20 := by norm_num)
    (N := { free := fun l b _ => freeE l b })

theorem lift_zero (y : Bool) : ExactLift cT (false, y) (0 : Fin 5) () (true, y) := by
  refine ⟨⟨fun _ => rfl, fun h => absurd h (by decide)⟩, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc : c ≠ 0 := fun e => hn ⟨e, rfl⟩
  exact and_congr (iff_of_true (fun e => absurd e hc) fun e => absurd e hc) Iff.rfl

theorem lift_one (y : Bool) : ExactLift cT (y, false) (1 : Fin 5) () (y, true) := by
  refine ⟨⟨fun h => absurd h (by decide), fun _ => rfl⟩, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc : c ≠ 1 := fun e => hn ⟨e, rfl⟩
  exact and_congr Iff.rfl (iff_of_true (fun e => absurd e hc) fun e => absurd e hc)

theorem provisions : ProvisionsComplete cT := by
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
  have h0 := h.free_eq (0 : Fin 5) ()
  have h1 := h.free_eq (1 : Fin 5) ()
  have e0 : a = a' := by
    have : (a = true) ↔ (a' = true) := by simpa [freeE] using h0
    cases a <;> cases a' <;> simp_all
  have e1 : b = b' := by
    have : (b = true) ↔ (b' = true) := by simpa [freeE] using h1
    cases b <;> cases b' <;> simp_all
  rw [e0, e1]

theorem surplus (l : Bool × Bool) :
    Contract.Surplus cT (Finset.univ : Finset (Fin 5)) (fun _ => 0) l (if l.1 = true ∧ l.2 = true then -1 else 0) := by
  intro s
  show ∑ b : Fin 5, w l s b = 0 + _
  unfold w
  split_ifs with h
  · simp [Fin.sum_univ_five]; norm_num
  · simp

theorem verdict (compt : cT.State → world.Being → Prop) :
    ¬ FreedomTest cT compt (false, false) ∧ FreedomTest cT compt (true, false) ∧
      cT.welfare (true, false) = cT.welfare (false, false) ∧
      ∀ t, OrderOfDecision cT id {((true, false) : Bool × Bool), (false, false)} compt t = {(true, false)} := by
  have hw : cT.welfare (true, false) = cT.welfare (false, false) := by
    funext s b; show w (true, false) s b = w (false, false) s b; simp [w]
  have h := block_both_parties (compt := compt) (G := (Finset.univ : Finset (Fin 5))) (k0 := fun _ => 0) (χ := 1)
    provisions (lB := (false, false)) (l₁ := (true, false)) (lM := (true, true)) (a := (0 : Fin 5)) (b := (1 : Fin 5))
    (x := ()) (y := ()) (xB := 0) (xM := -1) (fun h => absurd (h.1 rfl) (by simp)) (lift_zero false) (Set.mem_univ _) hw
    (fun h => absurd (h.2 rfl) (by simp)) (lift_one true) (Set.mem_univ _) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (fun s => by show w (false, false) s 1 ≤ w (true, true) s 1; simp [w]) one_pos (fun _ _ => rfl)
    (by simpa using surplus (false, false)) (by simpa using surplus (true, true))
    (fun s b hb => absurd (Finset.mem_univ b) hb)
  have hp : FreedomTest cT compt (true, false) := h.2.2 (by norm_num)
  refine ⟨h.1, hp, hw, fun t => PairModels.od_left ⟨fun P hP hh => ?_, _,
    (PairModels.mem_odTests cT).2 (Or.inr (Or.inl rfl)), hp, h.1⟩⟩
  rcases (PairModels.mem_odTests cT).1 hP with rfl | rfl | rfl | rfl
  · exact (PairModels.suff_eq id (C := cT) (a := (true, false)) (b := (false, false)) rfl).1
  · exact hp
  · exact (AlikeReading.rightsTestR_congr (C := cT) (a := (true, false)) (b := (false, false)) (fun _ _ => Iff.rfl)
      (AlikeReading.TiedAlike.of_uniform fun _ _ _ _ _ => Iff.rfl)).2 hh
  · intro s b; rw [hw]; exact hh s b

end TwoParties

end MarketGaps

end Lex
