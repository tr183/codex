import Lex.BareRescue

namespace Lex.BareRetreatLevels

open Finset Filter Contract
open BareLosses (lostG superior_iff_losses prefers_iff_lossesG)
open BareLifeBans (massOf massOf_nonneg)
open RetreatRegion (GainCovers gain_covers_iff)

variable {W : World} {C : Contract W} {lS lR : C.Law} {G : Finset W.Being} {A D : C.State → W.Being → Prop} {c f wA wD : ℝ}

def below (w x k : ℝ) : ℝ := min w k - min (w - x) k

theorem below_nonneg {w x : ℝ} (hx : 0 ≤ x) (k : ℝ) : 0 ≤ below w x k :=
  sub_nonneg.2 (min_le_min_right k (by linarith))

structure RetreatCase (C : Contract W) (lS lR : C.Law) (G : Finset W.Being) (A D : C.State → W.Being → Prop) (c f wA wD : ℝ) : Prop where
  force : 0 ≤ f
  retreat : 0 ≤ c
  counted : ∀ s b, A s b ∨ D s b → b ∈ G
  struck : ∀ s b, A s b → C.welfare lR s b = wA ∧ C.welfare lS s b = wA - f
  retreats : ∀ s b, D s b → C.welfare lR s b = wD - c ∧ C.welfare lS s b = wD
  others : ∀ s b, ¬ A s b → ¬ D s b → C.welfare lR s b = C.welfare lS s b

namespace RetreatCase

variable (h : RetreatCase C lS lR G A D c f wA wD)

include h

theorem out (s : C.State) (b : W.Being) (hb : b ∉ G) : C.welfare lR s b = C.welfare lS s b :=
  h.others s b (fun k => hb (h.counted s b (Or.inl k))) fun k => hb (h.counted s b (Or.inr k))

theorem lost_retreat (k : ℝ) : lostG C G lS lR k = massOf C G D * below wD c k := by
  classical
  unfold lostG BareLifeBans.massOf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc (C.prob s * C.chance b)]
  congr 1
  by_cases hD : D s b
  · rw [ite_eq_left hD, one_mul, (h.retreats s b hD).1, (h.retreats s b hD).2]
    exact max_eq_left (below_nonneg h.retreat k)
  · rw [ite_eq_right hD, zero_mul]
    refine max_eq_right (sub_nonpos.2 (min_le_min_right k ?_))
    by_cases hA : A s b
    · rw [(h.struck s b hA).1, (h.struck s b hA).2]; linarith [h.force]
    · exact (h.others s b hA hD).ge

theorem lost_stand (k : ℝ) : lostG C G lR lS k = massOf C G A * below wA f k := by
  classical
  unfold lostG BareLifeBans.massOf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc (C.prob s * C.chance b)]
  congr 1
  by_cases hA : A s b
  · rw [ite_eq_left hA, one_mul, (h.struck s b hA).1, (h.struck s b hA).2]
    exact max_eq_left (below_nonneg h.force k)
  · rw [ite_eq_right hA, zero_mul]
    refine max_eq_right (sub_nonpos.2 (min_le_min_right k ?_))
    by_cases hD : D s b
    · rw [(h.retreats s b hD).1, (h.retreats s b hD).2]; linarith [h.retreat]
    · exact (h.others s b hA hD).le

theorem retreat_exact :
    (C.Prefers lR lS ↔ ∀ k, massOf C G D * below wD c k ≤ massOf C G A * below wA f k) ∧
      (C.Prefers lS lR ↔ ∀ k, massOf C G A * below wA f k ≤ massOf C G D * below wD c k) ∧
      (C.Superior lR lS ↔ (∀ k, massOf C G D * below wD c k ≤ massOf C G A * below wA f k) ∧
        ¬ ∀ k, massOf C G A * below wA f k ≤ massOf C G D * below wD c k) ∧
      (C.Superior lS lR ↔ (∀ k, massOf C G A * below wA f k ≤ massOf C G D * below wD c k) ∧
        ¬ ∀ k, massOf C G D * below wD c k ≤ massOf C G A * below wA f k) := by
  have o1 := h.out
  have o2 : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b := fun s b hb => (h.out s b hb).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prefers_iff_lossesG o1]; simp only [h.lost_retreat, h.lost_stand]
  · rw [prefers_iff_lossesG o2]; simp only [h.lost_retreat, h.lost_stand]
  · rw [superior_iff_losses o1]; simp only [h.lost_retreat, h.lost_stand, not_forall, not_le]
  · rw [superior_iff_losses o2]; simp only [h.lost_retreat, h.lost_stand, not_forall, not_le]

end RetreatCase

theorem levels_iff {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hf : 0 ≤ f) (hc : 0 ≤ c) :
    (∀ k, Q * below wD c k ≤ P * below wA f k) ↔ GainCovers P Q f c wA wD := by
  constructor
  · intro H
    by_cases hQc : Q * c = 0
    · exact Or.inl hQc
    have hQ0 : 0 < Q := lt_of_le_of_ne hQ fun h => hQc (by rw [← h, zero_mul])
    have hc0 : 0 < c := lt_of_le_of_ne hc fun h => hQc (by rw [← h, mul_zero])
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hlt
      have hlt := not_le.1 hlt
      have h1 := H (wA - f)
      unfold below at h1
      rw [min_eq_right (by linarith : wA - f ≤ wA), min_self, min_eq_left hlt.le, sub_self, mul_zero] at h1
      have h2 : wD - c < min wD (wA - f) := lt_min (by linarith) hlt
      have := mul_pos hQ0 (sub_pos.2 h2)
      linarith
    · have h1 := H wD
      unfold below at h1
      rw [min_self, min_eq_left (by linarith : wD - c ≤ wD)] at h1
      rcases le_or_gt wA wD with hw | hw
      · rw [max_eq_right (by linarith)]
        rw [min_eq_left hw, min_eq_left (by linarith : wA - f ≤ wD)] at h1
        linarith
      · rw [max_eq_left (by linarith)]
        rw [min_eq_right hw.le] at h1
        refine le_trans (by linarith) (h1.trans (mul_le_mul_of_nonneg_left ?_ hP))
        rcases le_total (wA - f) wD with h2 | h2
        · rw [min_eq_left h2]; linarith
        ·
          exfalso
          have h3 := H (wA - f)
          unfold below at h3
          rw [min_eq_right (by linarith : wA - f ≤ wA), min_self, sub_self, mul_zero, min_eq_left h2,
            min_eq_left (by linarith : wD - c ≤ wA - f)] at h3
          have := mul_pos hQ0 hc0
          linarith
  · exact fun H k => (gain_covers_iff hP hQ hf hc).2 H (fun x => min x k) (chooser_min k)

theorem retreat_exact_numbers (h : RetreatCase C lS lR G A D c f wA wD) :
    (C.Prefers lR lS ↔ GainCovers (massOf C G A) (massOf C G D) f c wA wD) ∧
      (C.Prefers lS lR ↔ GainCovers (massOf C G D) (massOf C G A) c f wD wA) ∧
      (C.Superior lR lS ↔ GainCovers (massOf C G A) (massOf C G D) f c wA wD ∧
        ¬ GainCovers (massOf C G D) (massOf C G A) c f wD wA) ∧
      (C.Superior lS lR ↔ GainCovers (massOf C G D) (massOf C G A) c f wD wA ∧
        ¬ GainCovers (massOf C G A) (massOf C G D) f c wA wD) ∧
      (¬ GainCovers (massOf C G A) (massOf C G D) f c wA wD → ¬ GainCovers (massOf C G D) (massOf C G A) c f wD wA →
        ¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR ∧ ¬ C.Superior lR lS ∧ ¬ C.Superior lS lR) := by
  have hA := massOf_nonneg (C := C) G A
  have hD := massOf_nonneg (C := C) G D
  have e1 := levels_iff (wA := wA) (wD := wD) hA hD h.force h.retreat
  have e2 := levels_iff (wA := wD) (wD := wA) hD hA h.retreat h.force
  obtain ⟨h1, h2, h3, h4⟩ := h.retreat_exact
  rw [e1] at h1; rw [e2] at h2; rw [e1, e2] at h3; rw [e1, e2] at h4
  exact ⟨h1, h2, h3, h4, fun n1 n2 => ⟨fun p => n1 (h1.1 p), fun p => n2 (h2.1 p), fun p => n1 (h3.1 p).1, fun p => n2 (h4.1 p).1⟩⟩

section Numbers

open SmallTable

def uneven (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l then 6 else 1) else if s = 0 ∧ b = 3 then (if l then 2 else 4) else 5

theorem uneven_case : RetreatCase (mk uneven) false true ({2, 3} : Finset (Fin 5)) (fun s b => s = (0 : Fin 3) ∧ b = (2 : Fin 5))
    (fun s b => s = (0 : Fin 3) ∧ b = (3 : Fin 5)) 2 5 6 4 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rintro s b (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rintro s b ⟨rfl, rfl⟩
    show uneven true 0 2 = 6 ∧ uneven false 0 2 = 6 - 5
    norm_num [uneven]
  · rintro s b ⟨rfl, rfl⟩
    show uneven true 0 3 = 4 - 2 ∧ uneven false 0 3 = 4
    norm_num [uneven]
  · intro s b h1 h2
    show uneven true s b = uneven false s b
    have h1 : ¬ (s = (0 : Fin 3) ∧ b = (2 : Fin 5)) := h1
    have h2 : ¬ (s = (0 : Fin 3) ∧ b = (3 : Fin 5)) := h2
    simp [uneven, h1, h2]

example : (mk uneven).Superior true false := by
  classical
  have m : ∀ c : Fin 5, c = 2 ∨ c = 3 →
      massOf (mk uneven) ({2, 3} : Finset (Fin 5)) (fun s b => s = (0 : Fin 3) ∧ b = c) = 1 := by
    intro c hc
    have e : massOf (mk uneven) ({2, 3} : Finset (Fin 5)) (fun s b => s = (0 : Fin 3) ∧ b = c) =
        ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (if s = 0 ∧ b = c then 1 else 0) := by
      unfold BareLifeBans.massOf
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by congr 1; congr
    rw [e]
    rcases hc with rfl | rfl <;> simp [Fin.sum_univ_three] <;> rfl
  refine (retreat_exact_numbers uneven_case).2.2.1.2 ⟨?_, ?_⟩ <;> rw [m 2 (Or.inl rfl), m 3 (Or.inr rfl)] <;> unfold GainCovers <;> norm_num

end Numbers

end Lex.BareRetreatLevels
