import Lex.BareAtLeast
import Lex.Courts
import Lex.Representation

namespace Lex.BareCaseMore

open Contract Finset Filter BareAtLeast

variable {W : World} {C : Contract W} {l l' : C.Law}

section Division

variable {a d : W.Being} {ua ud e x x' : ℝ}

theorem division_bounds [Nonempty C.State] (hne : a ≠ d) (hch : C.chance d < C.chance a) (hxx : x < x')
    (hlev : ua + x + x' ≤ ud + e) (ha' : ∀ s, ua + x' ≤ C.welfare l' s a) (hd' : ∀ s, ud + (e - x') ≤ C.welfare l' s d)
    (ha : ∀ s, C.welfare l s a ≤ ua + x) (hd : ∀ s, C.welfare l s d ≤ ud + (e - x))
    (ho : ∀ s b, b ≠ a → b ≠ d → C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l := by
  classical
  refine superior_of_bounds {a, d} (z := fun _ b => if b = a then ua + x' else ud + (e - x'))
    (a := fun _ b => if b = a then ua + x else ud + (e - x)) (fun b hb s => ?_) (fun b hb s => ?_) (fun b hb s => ?_)
    (fun b hb b' hb' s s' h1 h2 => ?_) ?_
  · rcases mem_insert.1 hb with rfl | hb
    · rw [ite_eq_left rfl]; exact ha' s
    · obtain rfl := mem_singleton.1 hb; rw [ite_eq_right hne.symm]; exact hd' s
  · rcases mem_insert.1 hb with rfl | hb
    · rw [ite_eq_left rfl]; exact ha s
    · obtain rfl := mem_singleton.1 hb; rw [ite_eq_right hne.symm]; exact hd s
  · exact ho s b (fun h => hb (h ▸ mem_insert_self _ _)) fun h => hb (h ▸ mem_insert_of_mem (mem_singleton_self _))
  · rcases mem_insert.1 hb with rfl | hb
    · rcases mem_insert.1 hb' with rfl | hb'
      · simp only [ite_true] at h2; linarith
      · obtain rfl := mem_singleton.1 hb'
        simp only [ite_true, hne.symm, ite_false]
        constructor <;> linarith
    · obtain rfl := mem_singleton.1 hb
      simp only [hne.symm, ite_false] at h1; linarith
  · refine Finset.sum_pos (fun s _ => ?_) ⟨Classical.arbitrary _, C.mem_states _⟩
    rw [Finset.sum_pair hne]
    simp only [ite_true, hne.symm, ite_false]
    have : C.prob s * C.chance a * (ua + x' - (ua + x)) + C.prob s * C.chance d * (ud + (e - x') - (ud + (e - x))) =
        C.prob s * ((C.chance a - C.chance d) * (x' - x)) := by ring
    rw [this]
    exact mul_pos (C.prob_pos s) (mul_pos (by linarith) (by linarith))

theorem division_unbeaten_bounds [Nonempty C.State] (hne : a ≠ d) (hch : C.chance d < C.chance a)
    (hlev : ud + (e - x) ≤ ua + x) (ha' : ∀ s, C.welfare l' s a ≤ ua + x') (hd' : ∀ s, C.welfare l' s d ≤ ud + (e - x'))
    (ha : ∀ s, ua + x ≤ C.welfare l s a) (hd : ∀ s, ud + (e - x) ≤ C.welfare l s d)
    (ho : ∀ s b, b ≠ a → b ≠ d → C.welfare l' s b ≤ C.welfare l s b) : ¬ C.Superior l' l := by
  classical
  intro h
  let z : ℝ → C.State → W.Being → ℝ := fun y s b => if b = a then ua + y else if b = d then ud + (e - y) else C.welfare l s b
  have za : ∀ y s, z y s a = ua + y := fun y s => ite_eq_left rfl
  have zd : ∀ y s, z y s d = ud + (e - y) := fun y s => by
    show (if d = a then _ else if d = d then _ else _) = _
    rw [ite_eq_right hne.symm, ite_eq_left rfl]
  have zo : ∀ y s b, b ≠ a → b ≠ d → z y s b = C.welfare l s b := fun y s b h1 h2 => by
    show (if b = a then _ else if b = d then _ else _) = _
    rw [ite_eq_right h1, ite_eq_right h2]
  have hs : SuperiorP C (z x') (z x) := by
    refine superiorP_mono (C := C) (u := C.welfare l') (v := C.welfare l) h (fun s b => ?_) fun s b => ?_
    · by_cases h1 : b = a
      · subst h1; rw [za]; exact ha' s
      · by_cases h2 : b = d
        · subst h2; rw [zd]; exact hd' s
        · rw [zo _ _ _ h1 h2]; exact ho s b h1 h2
    · by_cases h1 : b = a
      · subst h1; rw [za]; exact ha s
      · by_cases h2 : b = d
        · subst h2; rw [zd]; exact hd s
        · rw [zo _ _ _ h1 h2]
  have hM : 0 < ∑ s ∈ C.states, C.prob s :=
    Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩
  have caps := (BareAnyTwo.prefersP_iff_caps (C := C) (S := {a, d}) (u := z x') (v := z x) (fun s b hb => by
    have h1 : b ≠ a := fun h => hb (h ▸ mem_insert_self _ _)
    have h2 : b ≠ d := fun h => hb (h ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [zo _ _ _ h1 h2, zo _ _ _ h1 h2])).1 hs.1
  have red : ∀ k y, ∑ i ∈ C.states ×ˢ ({a, d} : Finset W.Being), C.prob i.1 * C.chance i.2 * min (z y i.1 i.2) k =
      (∑ s ∈ C.states, C.prob s) * (C.chance a * min (ua + y) k + C.chance d * min (ud + (e - y)) k) := by
    intro k y
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair hne]
    show C.prob s * C.chance a * min (z y s a) k + C.prob s * C.chance d * min (z y s d) k = _
    rw [za, zd]; ring
  have ineq : ∀ k, C.chance a * min (ua + x) k + C.chance d * min (ud + (e - x)) k ≤
      C.chance a * min (ua + x') k + C.chance d * min (ud + (e - x')) k := fun k => by
    have := caps k
    rw [red, red] at this
    exact le_of_mul_le_mul_left this hM
  rcases lt_trichotomy x' x with hlt | rfl | hgt
  · have h1 := ineq (max (max (ua + x) (ud + (e - x))) (max (ua + x') (ud + (e - x'))))
    rw [min_eq_left ((le_max_left _ _).trans (le_max_left _ _)), min_eq_left ((le_max_right _ _).trans (le_max_left _ _)),
      min_eq_left ((le_max_left _ _).trans (le_max_right _ _)), min_eq_left ((le_max_right _ _).trans (le_max_right _ _))] at h1
    nlinarith [mul_pos (show 0 < C.chance a - C.chance d by linarith) (show 0 < x - x' by linarith)]
  · obtain ⟨-, φ, _, h2⟩ := hs
    obtain ⟨T, hT⟩ := h2.exists
    exact lt_irrefl _ hT
  · have h1 := ineq (ud + (e - x))
    rw [min_eq_right hlev, min_self, min_eq_right (by linarith : ud + (e - x) ≤ ua + x'),
      min_eq_left (by linarith : ud + (e - x') ≤ ud + (e - x))] at h1
    nlinarith [mul_pos (C.chance_pos d) (show 0 < x' - x by linarith)]

end Division

section Guardians

open Representation

variable {P : W.Being → Prop} {τ : W.Being}

open Classical in

noncomputable def row (C : Contract W) (P : W.Being → Prop) (τ : W.Being) (p : Params) (i : Inst) (s : C.State)
    (b : W.Being) : ℝ :=
  if P b then (if C.bad s τ then (i.out p true).voter p else (i.out p false).voter p)
  else (if C.bad s τ then (i.out p true).other p else (i.out p false).other p)

theorem guardians_bounds {p : Params} (hτ : W.actor τ) (hP : ∃ b, P b) (hQ : ∃ b, ¬ P b) (hw : p.v < p.w)
    (hcond : ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T) (i j : Inst)
    (hij : (i, j) ∈ ({(.checkedVeto, .veto), (.veto, .weighted), (.floor, .majority), (.checkedVeto, .majority),
      (.floor, .checkedVeto), (.floor, .veto)} : Set (Inst × Inst)))
    (hu : ∀ s b, row C P τ p i s b ≤ C.welfare l' s b) (hv : ∀ s b, C.welfare l s b ≤ row C P τ p j s b) :
    C.Superior l' l := by
  let I : Fin 5 → Inst := ![.majority, .floor, .veto, .weighted, .checkedVeto]
  have key := guardians_ranked (C := drawn C (fun _ : Fin 5 => l) fun k => row C P τ p (I k)) (P := P) (τ := τ) (p := p)
    (lM := (0 : Fin 5)) (lF := (1 : Fin 5)) (lV := (2 : Fin 5)) (lW := (3 : Fin 5)) (lK := (4 : Fin 5)) hτ hP hQ hw
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hcond
  have go : ∀ {i j : Inst}, SuperiorP C (row C P τ p i) (row C P τ p j) → (∀ s b, row C P τ p i s b ≤ C.welfare l' s b) →
      (∀ s b, C.welfare l s b ≤ row C P τ p j s b) → C.Superior l' l := fun h h1 h2 => superiorP_mono (C := C) h h1 h2
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go k1 hu hv
  · exact go k2 hu hv
  · exact go k3 hu hv
  · exact go k4 hu hv
  · exact go k5 hu hv
  · exact go k6 hu hv

end Guardians

section Rights

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {a b : C.Law}

def Uniform (m : C.Law) (r : W.Right) : Prop := ∀ x y, W.capable x r → W.capable y r → (C.holds m x r ↔ C.holds m y r)

theorem passes_of_uniform (h : ∀ r, Uniform a r) : AlikeReading.RightsTestR C A a := fun r x y hx hy _ => h r x y hx hy

theorem passes_over (h : ∀ r, Uniform b r ∨ (∀ x, W.capable x r → (C.holds a x r ↔ C.holds b x r)) ∧
      ∀ x y, W.capable x r → W.capable y r → ¬ (C.holds b x r ↔ C.holds b y r) → AlikeReading.AlikeAt C A b x y → AlikeReading.AlikeAt C A a x y)
    (ha : AlikeReading.RightsTestR C A a) : AlikeReading.RightsTestR C A b := by
  intro r x y hx hy hal
  rcases h r with hu | ⟨hs, hp⟩
  · exact hu x y hx hy
  · by_contra hne
    exact hne ((hs x hx).symm.trans ((ha r x y hx hy (hp x y hx hy hne hal)).trans (hs y hy)))

theorem rights_tie (h : ∀ r, (Uniform a r ∧ Uniform b r) ∨ (∀ x, W.capable x r → (C.holds a x r ↔ C.holds b x r)) ∧
      ∀ x y, W.capable x r → W.capable y r → ¬ (C.holds a x r ↔ C.holds a y r) →
        (AlikeReading.AlikeAt C A a x y ↔ AlikeReading.AlikeAt C A b x y)) :
    AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b := by
  refine ⟨passes_over fun r => ?_, passes_over fun r => ?_⟩
  · refine (h r).imp And.right fun ⟨hs, hp⟩ => ⟨hs, fun x y hx hy hne => (hp x y hx hy fun e => hne ?_).2⟩
    exact (hs x hx).symm.trans (e.trans (hs y hy))
  · exact (h r).imp And.left fun ⟨hs, hp⟩ => ⟨fun x hx => (hs x hx).symm, fun x y hx hy hne => (hp x y hx hy hne).1⟩

end Rights

section Joint

variable {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l')

theorem harmMass_nonneg : 0 ≤ R.harmMass :=
  Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (R.harm_nonneg b)

theorem check_worth_of_joint (hZ : 0 < Checks.total C) {q : ℝ}
    (hq : Checks.jointBad C (holder R.acting) (holder R.checking) ≤ q)
    (h : R.burden / Checks.total C < (Checks.badChance C (holder R.acting) - q) * R.harmMass) : R.Worth :=
  (R.worth_iff hZ).2 (h.trans_le (mul_le_mul_of_nonneg_right (by linarith) (harmMass_nonneg R)))

theorem check_idle_of_joint (hZ : 0 < Checks.total C) {q : ℝ}
    (hq : q ≤ Checks.jointBad C (holder R.acting) (holder R.checking))
    (h : (Checks.badChance C (holder R.acting) - q) * R.harmMass ≤ R.burden / Checks.total C) : ¬ R.Worth := fun hw =>
  absurd ((R.worth_iff hZ).1 hw)
    (not_lt.2 ((mul_le_mul_of_nonneg_right (by linarith) (harmMass_nonneg R)).trans h))

theorem check_worth_of_not_together (hZ : 0 < Checks.total C)
    (hq : Checks.jointBad C (holder R.acting) (holder R.checking) ≤
      Checks.badChance C (holder R.acting) * Checks.badChance C (holder R.checking))
    (h : R.burden / Checks.total C <
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.checking)) * R.harmMass) : R.Worth :=
  check_worth_of_joint R hZ hq (h.trans_eq (by ring))

theorem review_gain (F G : C.State → Prop) :
    Checks.mass C (fun s => F s ∧ ¬ G s) - Checks.mass C (fun s => ¬ F s ∧ G s) = Checks.mass C F - Checks.mass C G := by
  classical
  unfold Checks.mass
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : F s <;> by_cases h2 : G s <;> simp [h1, h2]

theorem review_helps_iff (F G : C.State → Prop) :
    0 < Checks.mass C (fun s => F s ∧ ¬ G s) - Checks.mass C (fun s => ¬ F s ∧ G s) ↔ Checks.mass C G < Checks.mass C F := by
  rw [review_gain, sub_pos]

end Joint

theorem bench_by_count (Lad : Courts.Ladder C) (hp : Lad.Progressive)
    (hE : ∀ m n, m < n → n ≤ Lad.K → Lad.E n < Lad.E m) (hV : 0 < Lad.stake) {n : ℕ} (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔
      ∀ m, n < m → m ≤ Lad.K → (Lad.E n - Lad.E m) * Lad.stake < ((m : ℝ) - n) * Lad.perRung := by
  constructor
  · intro hj m hnm hm
    by_contra hlt
    push Not at hlt
    refine hj.2 _ (Lad.feasible_lay _ hm) ((Lad.reform n m hnm.le hm).superior_of_le
      (Courts.Ladder.reform_progressive hp _ hm)
      (Courts.Reform.lowers_of_rates _ (Courts.Ladder.reform_rates hnm.le hm) (hE n m hnm hm).le Lad.case_nonneg) ?_ ?_)
    · rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden]; exact hlt
    · rw [Courts.Ladder.reform_gain]; exact mul_pos (sub_pos.2 (hE n m hnm hm)) hV
  · intro h
    refine ⟨Lad.feasible_lay n hn, fun k hk hsup => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay k hk
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · refine (Lad.reform m n hmn.le hn).not_superior_back (Courts.Ladder.reform_progressive hp _ hn) ?_ hsup
      rw [Courts.Ladder.reform_gain]
      exact mul_pos (sub_pos.2 (hE m n hmn hn)) hV
    · exact Contract.superior_irrefl _ hsup
    · refine (Lad.reform n m hnm.le hm).not_superior ?_ hsup
      rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden]
      exact h m hnm hm

end Lex.BareCaseMore

#print axioms Lex.BareCaseMore.division_bounds
#print axioms Lex.BareCaseMore.division_unbeaten_bounds
#print axioms Lex.BareCaseMore.guardians_bounds
#print axioms Lex.BareCaseMore.passes_of_uniform
#print axioms Lex.BareCaseMore.passes_over
#print axioms Lex.BareCaseMore.rights_tie
#print axioms Lex.BareCaseMore.check_worth_of_joint
#print axioms Lex.BareCaseMore.check_idle_of_joint
#print axioms Lex.BareCaseMore.check_worth_of_not_together
#print axioms Lex.BareCaseMore.review_gain
#print axioms Lex.BareCaseMore.review_helps_iff
#print axioms Lex.BareCaseMore.bench_by_count
