import Lex.SanctionCost
import Lex.LevelRange

namespace Lex.AmountDue

open Finset Contract FiniteLots

structure Amounts {ι : Type*} [Fintype ι] (S : Set ℝ) (w : ι → ℝ) (x : ℝ → ι → ℝ) (i₀ : ι) (l : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  mem : l ∈ S

  harmed : ∀ v ∈ S, ∀ v' ∈ S, v < v' → x v i₀ < x v' i₀

  others : ∀ v ∈ S, ∀ v' ∈ S, v < v' → ∀ i, i ≠ i₀ → x v' i ≤ x v i

  level : ∀ v ∈ S, ∀ v' ∈ S, v < v' → v' ≤ l → ∀ i, i ≠ i₀ → x v' i < x v i → x v' i₀ ≤ x v' i

  beyond : ∀ v ∈ S, l < v → ∀ i, i ≠ i₀ → x v i < x l i → x l i ≤ x l i₀

  costly : ∀ v ∈ S, l < v → ∑ i, w i * x v i ≤ ∑ i, w i * x l i

section Tables

variable {ι : Type*} [Fintype ι] {S : Set ℝ} {w : ι → ℝ} {x : ℝ → ι → ℝ} {i₀ : ι} {l v v' : ℝ}

omit [Fintype ι] in
theorem total_eq {P : Finset ι} {w x y : ι → ℝ} :
    ∑ i ∈ P, w i * x i - ∑ i ∈ P, w i * y i = ∑ i ∈ P, w i * max (x i - y i) 0 - SanctionCost.cost P w x y := by
  unfold SanctionCost.cost
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (x i) (y i) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

omit [Fintype ι] in

theorem sup_of_separated {P : Finset ι} {w x y : ι → ℝ} {m : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i)
    (hpay : ∀ i ∈ P, x i < y i → m ≤ x i) (hgain : ∀ i ∈ P, y i < x i → x i ≤ m)
    (ht : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) (hg : ∃ i ∈ P, 0 < w i ∧ y i < x i) : Sup P w x y := by
  refine SanctionCost.sup_of_repaid hw hpay ?_ hg
  have e : SanctionCost.spared P w x y m = ∑ i ∈ P, w i * max (x i - y i) 0 := by
    refine sum_congr rfl fun i hi => ?_
    split_ifs with h
    · rfl
    · rw [max_eq_right, mul_zero]
      by_contra hc
      exact h (hgain i hi (by linarith))
  have := total_eq (P := P) (w := w) (x := x) (y := y)
  linarith

variable (A : Amounts S w x i₀ l)
include A

theorem larger_sup_iff (hv : v ∈ S) (hv' : v' ∈ S) (h : v < v') (hl : v' ≤ l) :
    Sup univ w (x v') (x v) ↔ ∑ i, w i * x v i ≤ ∑ i, w i * x v' i := by
  refine ⟨fun hs => hs.1.mean, fun ht => sup_of_separated (m := x v' i₀) (fun i _ => (A.pos i).le) (fun i _ hi => ?_)
    (fun i _ hi => ?_) ht ⟨i₀, mem_univ _, A.pos _, A.harmed v hv v' hv' h⟩⟩
  · rcases eq_or_ne i i₀ with rfl | hne
    · exact le_rfl
    · exact A.level v hv v' hv' h hl i hne hi
  · rcases eq_or_ne i i₀ with rfl | hne
    · exact le_rfl
    · exact absurd hi (not_lt.2 (A.others v hv v' hv' h i hne))

theorem smaller_not_weak (hv : v ∈ S) (hv' : v' ∈ S) (h : v < v') (hl : v' ≤ l) : ¬ Weak univ w (x v) (x v') := by
  intro hW
  refine absurd (weak_iff_caps.1 hW (x v' i₀)) (not_le.2 (sum_lt_sum (fun i _ => ?_) ⟨i₀, mem_univ _, ?_⟩))
  · refine mul_le_mul_of_nonneg_left ?_ (A.pos i).le
    rcases eq_or_ne i i₀ with rfl | hne
    · exact min_le_min_right _ (A.harmed v hv v' hv' h).le
    · rcases eq_or_lt_of_le (A.others v hv v' hv' h i hne) with e | e
      · rw [e]
      · rw [min_eq_right (A.level v hv v' hv' h hl i hne e)]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ (A.pos i₀)
    rw [min_self]; exact (min_le_left _ _).trans_lt (A.harmed v hv v' hv' h)

theorem due_sup_larger (hv : v ∈ S) (h : l < v) : Sup univ w (x l) (x v) := by
  have ht := A.costly v hv h
  refine sup_of_separated (m := x l i₀) (fun i _ => (A.pos i).le) (fun i _ hi => ?_) (fun i _ hi => ?_) ht ?_
  · rcases eq_or_ne i i₀ with rfl | hne
    · exact le_rfl
    · exact absurd hi (not_lt.2 (A.others l A.mem v hv h i hne))
  · rcases eq_or_ne i i₀ with rfl | hne
    · exact le_rfl
    · exact A.beyond v hv h i hne hi
  · by_contra hc
    push Not at hc
    exact absurd ht (not_le.2 (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i (mem_univ i) (A.pos i)) (A.pos i).le)
      ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left (A.harmed l A.mem v hv h) (A.pos i₀)⟩))

theorem menu_iff (hv : v ∈ S) : (∀ v' ∈ S, ¬ Sup univ w (x v') (x v)) ↔
    v ≤ l ∧ ∀ v' ∈ S, v < v' → v' ≤ l → ∑ i, w i * x v' i < ∑ i, w i * x v i := by
  constructor
  · intro h
    refine ⟨not_lt.1 fun hlt => h l A.mem (due_sup_larger A hv hlt), fun v' hv' hlt hl => not_le.1 fun hle => ?_⟩
    exact h v' hv' ((larger_sup_iff A hv hv' hlt hl).2 hle)
  · rintro ⟨h1, h2⟩ v' hv' hs
    rcases lt_trichotomy v v' with hlt | rfl | hlt
    · rcases le_or_gt v' l with hl | hl
      · exact absurd ((larger_sup_iff A hv hv' hlt hl).1 hs) (not_le.2 (h2 v' hv' hlt hl))
      · have h3 := hs.1.mean
        have h4 := A.costly v' hv' hl
        rcases eq_or_lt_of_le h1 with e | e
        · subst e; exact (due_sup_larger A hv' hl).not_symm hs
        · exact absurd (h3.trans h4) (not_le.2 (h2 l A.mem e le_rfl))
    · exact not_sup_self hs
    · exact smaller_not_weak A hv' hv hlt h1 hs.1

theorem suffering_not_sup {s : ℝ → ℝ} (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s)
    (hst : ∀ x y, x < y → 0 < s x → s y < s x) (hv : v ∈ S) (hv' : v' ∈ S) (h : v < v') (hl : v' ≤ l) :
    ¬ Sup univ w (fun i => -s (x v i)) (fun i => -s (x v' i)) := by
  have h0 := A.harmed v hv v' hv' h
  have ho : ∀ i, i ≠ i₀ → x v' i = x v i ∨ (x v' i₀ ≤ x v' i ∧ x v' i < x v i) := fun i hne => by
    rcases eq_or_lt_of_le (A.others v hv v' hv' h i hne) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨A.level v hv v' hv' h hl i hne e, e⟩
  rcases eq_or_lt_of_le (hs0 (x v i₀)) with e | e
  · refine not_sup_of_same fun i _ _ => ?_
    have hz : ∀ y, x v i₀ ≤ y → s y = 0 := fun y hy => le_antisymm (e ▸ hsa hy) (hs0 y)
    rcases eq_or_ne i i₀ with rfl | hne
    · show -s _ = -s _; rw [hz _ le_rfl, hz _ h0.le]
    · rcases ho i hne with e' | ⟨h1, h2⟩
      · show -s _ = -s _; rw [e']
      · show -s _ = -s _; rw [hz _ (h0.le.trans h1), hz _ (h0.le.trans (h1.trans h2.le))]
  · intro hS
    refine absurd (weak_iff_caps.1 hS.1 (-s (x v' i₀))) (not_le.2 (sum_lt_sum (fun i _ => ?_) ⟨i₀, mem_univ _, ?_⟩))
    · refine mul_le_mul_of_nonneg_left ?_ (A.pos i).le
      rcases eq_or_ne i i₀ with rfl | hne
      · exact min_le_min_right _ (neg_le_neg (hsa h0.le))
      · rcases ho i hne with e' | ⟨h1, -⟩
        · show min (-s _) _ ≤ min (-s _) _; rw [e']
        · show min (-s (x v i)) _ ≤ min (-s (x v' i)) _
          rw [min_eq_right (neg_le_neg (hsa h1))]; exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ (A.pos i₀)
      show min (-s (x v i₀)) _ < min (-s (x v' i₀)) _
      rw [min_self]; exact (min_le_left _ _).trans_lt (neg_lt_neg (hst _ _ h0 e))

end Tables

section InContract

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {S : Set ℝ} {w : ι → ℝ} {x : ℝ → ι → ℝ} {i₀ : ι}
  {l v v' M t : ℝ} {law : ℝ → C.Law} {s : ℝ → ℝ} {compt : C.State → W.Being → Prop}

structure Menu (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (w : ι → ℝ) (x : ℝ → ι → ℝ) (i₀ : ι) (l : ℝ) : Prop
    extends Amounts S w x i₀ l where
  feasible : ∀ v ∈ S, law v ∈ C.feasible
  gives : ∀ v ∈ S, ∀ v' ∈ S, OnLots C (C.welfare (law v)) (C.welfare (law v')) univ w (x v) (x v')

section Contract

variable (R : Menu C law S w x i₀ l)
include R

theorem justified_iff (hv : v ∈ S) : C.JustifiedWithin (law '' S) (law v) ↔
    v ≤ l ∧ ∀ v' ∈ S, v < v' → v' ≤ l → ∑ i, w i * x v' i < ∑ i, w i * x v i := by
  rw [← menu_iff R.toAmounts hv]
  constructor
  · intro h v' hv' hs
    exact h.2.2 _ (R.feasible v' hv') ⟨v', hv', rfl⟩ ((superior_iff (R.gives v' hv' v hv)).2 hs)
  · refine fun h => ⟨R.feasible v hv, ⟨v, hv, rfl⟩, ?_⟩
    rintro _ - ⟨v', hv', rfl⟩ hs
    exact h v' hv' ((superior_iff (R.gives v' hv' v hv)).1 hs)

theorem due_justified : C.JustifiedWithin (law '' S) (law l) :=
  (justified_iff R R.mem).2 ⟨le_rfl, fun _ _ h h' => absurd h (not_lt.2 h')⟩

theorem due_alone (ht : ∀ v ∈ S, v < l → ∑ i, w i * x v i ≤ ∑ i, w i * x l i) (hv : v ∈ S) :
    C.JustifiedWithin (law '' S) (law v) ↔ v = l := by
  refine ⟨fun h => ?_, fun e => e ▸ due_justified R⟩
  obtain ⟨h1, h2⟩ := (justified_iff R hv).1 h
  rcases eq_or_lt_of_le h1 with e | e
  · exact e
  · exact absurd (ht v hv e) (not_le.2 (h2 l R.mem e le_rfl))

end Contract

structure Tests (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (w : ι → ℝ) (x : ℝ → ι → ℝ) (i₀ : ι) (l M : ℝ)
    (s : ℝ → ℝ) : Prop extends Menu C law S w x i₀ l where
  suf : ∀ v ∈ S, ∀ v' ∈ S, OnLots C (negS C (law v)) (negS C (law v')) univ w (fun i => -s (x v i)) (fun i => -s (x v' i))
  s0 : ∀ x, 0 ≤ s x
  anti : Antitone s
  strict : ∀ x y, x < y → 0 < s x → s y < s x
  free : ∀ v ∈ S, ∀ b z, C.free (law v) b z
  rights : ∀ v ∈ S, ∀ v' ∈ S, RightsTest C (law v) → RightsTest C (law v')
  floor : ∀ v ∈ S, ∀ t, Floor C t (law v) ↔ t ≤ M ∧ ∀ i, t ≤ x v i

def left (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) : Set C.Law := {a | C.JustifiedWithin (law '' S) a}

variable (R : Tests C law S w x i₀ l M s)
include R

theorem floor_up (hv : v ∈ S) (h : v ≤ l) (hf : Floor C t (law v)) : Floor C t (law l) := by
  rcases eq_or_lt_of_le h with e | e
  · rwa [← e]
  obtain ⟨h1, h2⟩ := (R.floor v hv t).1 hf
  refine (R.floor l R.mem t).2 ⟨h1, fun i => ?_⟩
  have h0 := (h2 i₀).trans (R.harmed v hv l R.mem e).le
  rcases eq_or_ne i i₀ with rfl | hne
  · exact h0
  · rcases eq_or_lt_of_le (R.others v hv l R.mem e i hne) with e' | e'
    · rw [e']; exact h2 i
    · exact h0.trans (R.level v hv l R.mem e le_rfl i hne e')

theorem suffering_iff (hv : v ∈ S) (hj : C.JustifiedWithin (law '' S) (law v)) :
    SufferingTest C id (left C law S) (law v) ↔ ∀ v' ∈ S, v < v' → C.JustifiedWithin (law '' S) (law v') →
      ¬ SuperiorP C (negS C (law v')) (negS C (law v)) := by
  have hvl := ((justified_iff R.toMenu hv).1 hj).1
  constructor
  · intro h v' hv' hlt hj' hsup
    have hl' := ((justified_iff R.toMenu hv').1 hj').1
    have hw : PrefersP C (C.welfare (law v)) (C.welfare (law v')) := h _ hj' hsup
    exact smaller_not_weak R.toAmounts hv hv' hlt hl' ((prefersP_iff (R.gives v hv v' hv')).1 hw)
  · rintro h a ha hsup
    obtain ⟨v', hv', rfl⟩ := ha.2.1
    refine absurd hsup ?_
    rcases lt_trichotomy v v' with hlt | rfl | hlt
    · exact h v' hv' hlt ha
    · exact fun hs => not_sup_self ((superiorP_iff (R.suf v hv v hv)).1 hs)
    · intro hs
      exact suffering_not_sup R.toAmounts R.s0 R.anti R.strict hv' hv hlt hvl ((superiorP_iff (R.suf v' hv' v hv)).1 hs)

theorem due_suffering : SufferingTest C id (left C law S) (law l) :=
  (suffering_iff R R.mem (due_justified R.toMenu)).2 fun _ hv' h hj =>
    absurd ((justified_iff R.toMenu hv').1 hj).1 (not_le.2 h)

theorem due_kept : law l ∈ OrderOfDecision C id (left C law S) compt t := by
  refine ⟨due_justified R.toMenu, ?_⟩
  rintro a ha ⟨-, P, hP, h1, h2⟩
  obtain ⟨v, hv, rfl⟩ := ha.2.1
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact h2 (due_suffering R)
  · exact h2 (freedomTest_of_free C (R.free l R.mem))
  · exact h2 (R.rights v hv l R.mem h1)
  · exact h2 (floor_up R hv ((justified_iff R.toMenu hv).1 ha).1 h1)

theorem less_kept_iff (hv : v ∈ S) (hj : C.JustifiedWithin (law '' S) (law v)) :
    law v ∈ OrderOfDecision C id (left C law S) compt t ↔
      (∀ v' ∈ S, v < v' → C.JustifiedWithin (law '' S) (law v') → ¬ SuperiorP C (negS C (law v')) (negS C (law v))) ∧
        (Floor C t (law l) → Floor C t (law v)) := by
  rw [← suffering_iff R hv hj]
  have hvl := ((justified_iff R.toMenu hv).1 hj).1
  have hall : ∀ P ∈ odTests C id (left C law S) compt t, P (law v) → P (law l) := by
    intro P hP h
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact due_suffering R
    · exact freedomTest_of_free C (R.free l R.mem)
    · exact R.rights v hv l R.mem h
    · exact floor_up R hv hvl h
  constructor
  · rintro ⟨-, hn⟩
    have hd := hn _ (due_justified R.toMenu)
    refine ⟨?_, fun h => ?_⟩
    · by_contra hc
      exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inl rfl), due_suffering R, hc⟩
    · by_contra hc
      exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h, hc⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hj, ?_⟩
    rintro a ha ⟨-, P, hP, h3, h4⟩
    obtain ⟨v', hv', rfl⟩ := ha.2.1
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h4 h1
    · exact h4 (freedomTest_of_free C (R.free v hv))
    · exact h4 (R.rights v' hv' v hv h3)
    · exact h4 (h2 (floor_up R hv' ((justified_iff R.toMenu hv').1 ha).1 h3))

theorem alone_of (h : ∀ v ∈ S, v < l → C.JustifiedWithin (law '' S) (law v) →
    law v ∉ OrderOfDecision C id (left C law S) compt t) : OrderOfDecision C id (left C law S) compt t = {law l} := by
  ext a
  constructor
  · intro ha
    obtain ⟨v, hv, rfl⟩ := ha.1.2.1
    rcases eq_or_lt_of_le ((justified_iff R.toMenu hv).1 ha.1).1 with e | e
    · rw [e]; rfl
    · exact absurd ha (h v hv e ha.1)
  · intro ha; rw [Set.mem_singleton_iff.1 ha]; exact due_kept R

theorem alone_of_floor (hf : Floor C t (law l)) (h : ∀ v ∈ S, v < l → x v i₀ < t) :
    OrderOfDecision C id (left C law S) compt t = {law l} :=
  alone_of R fun v hv hlt hj hk =>
    absurd (((R.floor v hv t).1 (((less_kept_iff R hv hj).1 hk).2 hf)).2 i₀) (not_le.2 (h v hv hlt))

theorem alone_of_deprivation (hd : ∀ v ∈ S, v < l → 0 < s (x v i₀))
    (hp : ∀ v ∈ S, v < l → ∀ i, i ≠ i₀ → x l i < x v i → s (x l i) = 0) :
    OrderOfDecision C id (left C law S) compt t = {law l} := by
  refine alone_of R fun v hv hlt hj hk => ?_
  refine ((less_kept_iff R hv hj).1 hk).1 l R.mem hlt (due_justified R.toMenu) ((superiorP_iff (R.suf l R.mem v hv)).2
    (sup_of_le (fun i _ => (R.pos i).le) (fun i _ => neg_le_neg ?_) (mem_univ i₀) (R.pos i₀)
      (neg_lt_neg (R.strict _ _ (R.harmed v hv l R.mem hlt) (hd v hv hlt)))))
  rcases eq_or_ne i i₀ with rfl | hne
  · exact R.anti (R.harmed v hv l R.mem hlt).le
  · rcases eq_or_lt_of_le (R.others v hv l R.mem hlt i hne) with e | e
    · rw [e]
    · rw [hp v hv hlt i hne e]; exact R.s0 _

theorem sustainable (h : Floor C t (law l)) (ht : t = M ∨ ∃ i, t = x l i) :
    ∀ v ∈ S, v ≤ l → ∀ t', Floor C t' (law v) → t' ≤ t := by
  intro v hv hvl t' hf
  obtain ⟨h1, h2⟩ := (R.floor l R.mem t').1 (floor_up R hv hvl hf)
  rcases ht with rfl | ⟨i, rfl⟩
  · exact h1
  · exact h2 i

end InContract

section Single

variable {P Q u y L lam : ℝ} {U : ℝ → ℝ} {D : Set ℝ}

def two (U : ℝ → ℝ) (u y c k : ℝ) : Fin 2 → ℝ := ![U (u + k), U (y - c * k)]

theorem gain_le_loss (hU : ConcaveOn ℝ D U) {a b c d : ℝ} (hba : b ≤ a) (hc : 0 < c) (hd : 0 < d) (h1 : a + d ∈ D)
    (h2 : b - c * d ∈ D) (ha : a ∈ D) (hb : b ∈ D) : c * (U (a + d) - U a) ≤ U b - U (b - c * d) := by
  have hcd : 0 < c * d := mul_pos hc hd

  have key : (U (a + d) - U a) / d ≤ (U b - U (b - c * d)) / (c * d) := by
    have e1 : a + d - a = d := by ring
    have e2 : b - (b - c * d) = c * d := by ring
    rcases eq_or_lt_of_le hba with e | e
    · subst e
      have := hU.slope_anti_adjacent h2 h1 (y := b) (by linarith) (by linarith)
      rwa [e1, e2] at this
    · have h3 := hU.slope_anti_adjacent h2 ha (y := b) (by linarith) e
      have h4 := hU.slope_anti_adjacent hb h1 (y := a) e (by linarith)
      rw [e2] at h3; rw [e1] at h4
      exact h4.trans h3
  rw [div_le_div_iff₀ hd hcd] at key
  have : d * (c * (U (a + d) - U a)) ≤ d * (U b - U (b - c * d)) := by linarith
  exact le_of_mul_le_mul_left this hd

theorem single {S : Set ℝ} {l : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hlam : 1 ≤ lam) (hU : ConcaveOn ℝ D U)
    (hm : StrictMonoOn U D) (hD : ∀ k ∈ S, u + k ∈ D ∧ y - lam * P / Q * k ∈ D) (hl : l ∈ S)
    (hlow : ∀ v ∈ S, v < l → u + l ≤ y - lam * P / Q * l) (hhigh : ∀ v ∈ S, l < v → y - lam * P / Q * l ≤ u + l) :
    Amounts S ![P, Q] (two U u y (lam * P / Q)) 0 l := by
  have hc : 0 < lam * P / Q := by positivity
  have h1 : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
  refine ⟨fun i => by fin_cases i <;> simpa, hl, fun v hv v' hv' h => ?_, fun v hv v' hv' h i hi => ?_,
    fun v hv v' hv' h h' i hi _ => ?_, fun v hv h i hi _ => ?_, fun v hv h => ?_⟩
  · exact hm (hD v hv).1 (hD v' hv').1 (by linarith)
  · rw [h1 i hi]
    exact (hm (hD v' hv').2 (hD v hv).2 (by linarith [mul_lt_mul_of_pos_left h hc])).le
  · rw [h1 i hi]
    have := hlow v hv (h.trans_le h')
    exact (hm.le_iff_le (hD v' hv').1 (hD v' hv').2).2 (by linarith [mul_le_mul_of_nonneg_left h' hc.le])
  · rw [h1 i hi]
    exact (hm.le_iff_le (hD l hl).2 (hD l hl).1).2 (hhigh v hv h)
  · have hk := gain_le_loss hU (hhigh v hv h) hc (sub_pos.2 h) (by rw [show u + l + (v - l) = u + v by ring]; exact (hD v hv).1)
      (by rw [show y - lam * P / Q * l - lam * P / Q * (v - l) = y - lam * P / Q * v by ring]; exact (hD v hv).2)
      (hD l hl).1 (hD l hl).2
    rw [show u + l + (v - l) = u + v by ring,
      show y - lam * P / Q * l - lam * P / Q * (v - l) = y - lam * P / Q * v by ring] at hk
    have h2 : 0 ≤ U (u + v) - U (u + l) := sub_nonneg.2 (hm (hD l hl).1 (hD v hv).1 (by linarith)).le
    have h3 := mul_le_mul_of_nonneg_left hk hQ.le
    have e : Q * (lam * P / Q * (U (u + v) - U (u + l))) = lam * (P * (U (u + v) - U (u + l))) := by field_simp
    rw [e] at h3
    simp only [Fin.sum_univ_two, two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_le_mul_of_nonneg_right hlam (mul_nonneg hP.le h2)]

noncomputable def dueOf (P Q u y L lam : ℝ) : ℝ := max 0 (min L (Q * (y - u) / (Q + lam * P)))

theorem dueOf_mem (hL : 0 ≤ L) : dueOf P Q u y L lam ∈ Set.Icc 0 L :=
  ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩

theorem dueOf_level (hP : 0 < P) (hQ : 0 < Q) (hlam : 1 ≤ lam) (hL : 0 ≤ L) :
    Amounts (Set.Icc 0 L) ![P, Q] (two id u y (lam * P / Q)) 0 (dueOf P Q u y L lam) := by
  have hD : 0 < Q + lam * P := by positivity
  have hc : 0 < lam * P / Q := by positivity
  have hx : ∀ k, y - lam * P / Q * k - (u + k) = (Q + lam * P) / Q * (Q * (y - u) / (Q + lam * P) - k) := fun k => by
    field_simp; ring
  have hq : 0 < (Q + lam * P) / Q := by positivity
  refine single (D := Set.univ) hP hQ hlam (concaveOn_id convex_univ) strictMonoOn_id (fun _ _ => ⟨trivial, trivial⟩)
    (dueOf_mem hL) (fun v hv h => ?_) (fun v hv h => ?_)
  · have h1 : dueOf P Q u y L lam ≤ Q * (y - u) / (Q + lam * P) := by
      unfold dueOf at h ⊢
      rcases le_total (min L (Q * (y - u) / (Q + lam * P))) 0 with h2 | h2
      · rw [max_eq_left h2] at h; exact absurd hv.1 (not_le.2 h)
      · rw [max_eq_right h2]; exact min_le_right _ _
    have := mul_nonneg hq.le (sub_nonneg.2 h1)
    rw [← hx] at this; linarith
  · have h1 : Q * (y - u) / (Q + lam * P) ≤ dueOf P Q u y L lam := by
      by_contra hc'; push Not at hc'
      have h2 : L ≤ dueOf P Q u y L lam := by
        unfold dueOf at hc' ⊢
        rcases le_total L (Q * (y - u) / (Q + lam * P)) with h3 | h3
        · rw [min_eq_left h3]; exact le_max_right _ _
        · rw [min_eq_right h3] at hc'; exact absurd (le_max_right _ _) (not_le.2 hc')
      exact absurd hv.2 (not_le.2 (h2.trans_lt h))
    have := mul_nonneg hq.le (sub_nonneg.2 h1)
    have e := hx (dueOf P Q u y L lam)
    nlinarith

end Single

section Several

variable {ι : Type*} [Fintype ι] {q y : ι → ℝ} {P u lam : ℝ}

noncomputable def raised (q y : ι → ℝ) (c : ℝ) : ℝ := ∑ i, q i * (y i - min (y i) c)

theorem topDown_sup {t : ι → ℝ} {c : ℝ} (hq : ∀ i, 0 < q i) (ht : ∀ i, 0 ≤ t i) (hs : raised q y c ≤ ∑ i, q i * t i)
    (hne : ∃ i, y i - t i ≠ min (y i) c) : Sup univ q (fun i => min (y i) c) (fun i => y i - t i) := by
  have hle : ∑ i, q i * (y i - t i) ≤ ∑ i, q i * min (y i) c := by
    have : ∑ i, q i * min (y i) c - ∑ i, q i * (y i - t i) = ∑ i, q i * t i - raised q y c := by
      unfold raised; rw [← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith
  have hlow : ∀ i k, k ≤ c → min (y i - t i) k ≤ min (min (y i) c) k := fun i k hk =>
    le_min (le_min ((min_le_left _ _).trans (by linarith [ht i])) ((min_le_right _ _).trans hk)) (min_le_right _ _)
  have hcap : ∀ k, ∑ i, q i * min (y i - t i) k ≤ ∑ i, q i * min (min (y i) c) k := fun k => by
    rcases le_total k c with hk | hk
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlow i k hk) (hq i).le
    · refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hq i).le).trans (hle.trans (le_of_eq ?_))
      exact sum_congr rfl fun i _ => by rw [min_eq_left ((min_le_right _ _).trans hk)]
  refine sup_iff_caps.2 ⟨hcap, ?_⟩
  by_contra hno
  push Not at hno
  have h1 : ∀ i, min (y i - t i) c = min (y i) c := by
    have h2 : ∑ i, q i * min (y i - t i) c = ∑ i, q i * min (min (y i) c) c := le_antisymm (hcap c) (hno c)
    have h3 := (sum_eq_sum_iff_of_le fun i _ => mul_le_mul_of_nonneg_left (hlow i c le_rfl) (hq i).le).1 h2
    intro i
    have := mul_left_cancel₀ (hq i).ne' (h3 i (mem_univ i))
    rw [this, min_eq_left (min_le_right _ _)]
  have h4 : ∀ i, min (y i) c ≤ y i - t i := fun i => (h1 i).symm ▸ min_le_left _ _
  obtain ⟨j, hj⟩ := hne
  exact absurd hle (not_le.2 (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h4 i) (hq i).le)
    ⟨j, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (h4 j) (Ne.symm hj)) (hq j)⟩))

theorem cut_exists [Nonempty ι] (hq : ∀ i, 0 < q i) {T : ℝ} (hT : 0 ≤ T) : ∃ c, raised q y c = T := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨m, -, hm⟩ := (univ : Finset ι).exists_max_image y ⟨j, mem_univ _⟩
  have h0 : raised q y (y m) = 0 := sum_eq_zero fun i _ => by rw [min_eq_left (hm i (mem_univ i)), sub_self, mul_zero]
  let a := min (y m) (y j - T / q j)
  have h1 : T ≤ raised q y a := by
    refine le_trans ?_ (single_le_sum (f := fun i => q i * (y i - min (y i) a))
      (fun i _ => mul_nonneg (hq i).le (sub_nonneg.2 (min_le_left _ _))) (mem_univ j))
    have h2 : min (y j) a ≤ y j - T / q j := (min_le_right _ _).trans (min_le_right _ _)
    calc T = q j * (T / q j) := by rw [mul_div_cancel₀ _ (hq j).ne']
      _ ≤ q j * (y j - min (y j) a) := mul_le_mul_of_nonneg_left (by linarith) (hq j).le
  have hcont : Continuous (raised q y) := by unfold raised; fun_prop
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (min_le_left _ _ : a ≤ y m) hcont.continuousOn ⟨h0.trans_le hT, h1⟩
  exact ⟨c, hc⟩

theorem raised_anti (hq : ∀ i, 0 < q i) : Antitone (raised q y) := fun _ _ h =>
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [min_le_min_left (y i) h]) (hq i).le

noncomputable def many (u : ℝ) (y : ι → ℝ) (c : ℝ → ℝ) (k : ℝ) : Option ι → ℝ
  | none => u + k
  | some i => min (y i) (c k)

def wts (P : ℝ) (q : ι → ℝ) : Option ι → ℝ
  | none => P
  | some i => q i

theorem payers {S : Set ℝ} {l : ℝ} {c : ℝ → ℝ} (hP : 0 < P) (hq : ∀ i, 0 < q i) (hlam : 1 ≤ lam)
    (hc : ∀ k ∈ S, raised q y (c k) = lam * P * k) (hl : l ∈ S) (hlow : ∀ v ∈ S, v < l → u + l ≤ c l)
    (hhigh : ∀ v ∈ S, l < v → c l ≤ u + l) : Amounts S (wts P q) (many u y c) none l := by
  have hanti : ∀ v ∈ S, ∀ v' ∈ S, v < v' → c v' ≤ c v := fun v hv v' hv' h => by
    by_contra hcon; push Not at hcon
    have := raised_anti (y := y) hq hcon.le
    rw [hc v hv, hc v' hv'] at this
    nlinarith [mul_pos (mul_pos (zero_lt_one.trans_le hlam) hP) (sub_pos.2 h)]
  refine ⟨fun i => by cases i <;> simp [wts, hP, hq], hl, fun v _ v' _ h => by show u + v < u + v'; linarith,
    fun v hv v' hv' h i hi => ?_, fun v hv v' hv' h h' i hi hlt => ?_, fun v hv h i hi hlt => ?_, fun v hv h => ?_⟩
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hi
    exact min_le_min_left _ (hanti v hv v' hv' h)
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hi
    change min (y i) (c v') < min (y i) (c v) at hlt
    show u + v' ≤ min (y i) (c v')
    have h1 : c v' < y i := by
      by_contra hcon; push Not at hcon
      rw [min_eq_left hcon] at hlt; exact absurd hlt (not_lt.2 (min_le_left _ _))
    rw [min_eq_right h1.le]
    have h2 := hlow v hv (h.trans_le h')
    rcases eq_or_lt_of_le h' with e | e
    · rw [e]; exact h2
    · linarith [hanti v' hv' l hl e]
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hi
    exact (min_le_right _ _).trans (hhigh v hv h)
  · have e : ∀ k ∈ S, ∑ i, wts P q i * many u y c k i = P * (u + k) + (∑ i, q i * y i - lam * P * k) := fun k hk => by
      rw [Fintype.sum_option, ← hc k hk]
      unfold raised
      rw [← sum_sub_distrib]
      show P * (u + k) + ∑ i, q i * min (y i) (c k) = _
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e v hv, e l hl]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hlam) hP.le) (sub_nonneg.2 h.le)]

end Several

section Wrongdoer

theorem prevention_sup {P Q a L k p y r r' : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hr' : 0 < r') (hr : r' ≤ r) (hk : 0 < k)
    (hkL : k ≤ L) (hp : 0 ≤ p) (hcost : r' * Q * p ≤ r' * P * k + (r - r') * P * L) (hy : a ≤ y - p) :
    Sup univ ![r' * P, (r - r') * P, r' * Q] ![a - L + k, a, y - p] ![a - L, a - L, y] := by
  have h1 : 0 < r' * P := mul_pos hr' hP
  have h2 : 0 ≤ (r - r') * P := mul_nonneg (sub_nonneg.2 hr) hP.le
  have h3 : 0 < r' * Q := mul_pos hr' hQ
  refine sup_of_separated (m := a) (fun i _ => ?_) (fun i _ h => ?_) (fun i _ h => ?_) ?_
    ⟨0, mem_univ _, h1, by simpa using hk⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp at h ⊢ <;> linarith
  · fin_cases i <;> simp at h ⊢ <;> linarith
  · simp [Fin.sum_univ_three]; linarith

variable {α V L due : ℝ}

theorem charge_on_loss (hα : 0 < α) : 0 < α * V - α * L ↔ L < V := by
  rw [← mul_sub, mul_pos_iff_of_pos_left hα, sub_pos]

theorem charge_on_due (hα : 0 < α) (hd : due < L) :
    (0 < α * V - α * due ↔ due < V) ∧ ∃ V, 0 < α * V - α * due ∧ V < L := by
  refine ⟨charge_on_loss hα, (due + L) / 2, (charge_on_loss hα).2 (by linarith), by linarith⟩

theorem deterring_sup {P Q v d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) : Sup univ ![P, Q] ![v, d] ![v - L, d] := by
  refine sup_of_le (fun i _ => ?_) (fun i _ => ?_) (mem_univ 0) (by simpa using hP) (by simpa using hL)
  · fin_cases i <;> simp [hP.le, hQ.le]
  · fin_cases i <;> simp [hL.le]

theorem undeterred {P Q z d f g : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hf : 0 < f) (hg : 0 ≤ g) (hz : d ≤ z)
    (hc : P * g ≤ Q * f) : Sup univ ![P, Q] ![z, d] ![z + g, d - f] := by
  refine sup_of_separated (m := d) (fun i _ => ?_) (fun i _ h => ?_) (fun i _ h => ?_) ?_
    ⟨1, mem_univ _, by simpa using hQ, by simpa using hf⟩
  · fin_cases i <;> simp [hP.le, hQ.le]
  · fin_cases i
    · simpa using hz
    · simp at h; linarith
  · fin_cases i
    · simp at h; linarith
    · simp
  · simp [Fin.sum_univ_two]; linarith

end Wrongdoer

theorem averaged_none {W : World} {C : Contract W} {cap : W.Being → Prop} {l₀ l₁ : C.Law} (s₀ : C.State)
    (b₀ : W.Being)
    {a r L k lam : ℝ} (hr : 0 < r) (hk : 0 < k) (hlam : 1 < lam)
    (h0 : ∀ s b, C.apgProfile cap (C.welfare l₀) s b = a - r * L)
    (h1 : ∀ s b, C.apgProfile cap (C.welfare l₁) s b = a - r * L + r * k - r * (lam * k)) : C.SuperiorAPG cap l₀ l₁ := by
  have hlt : a - r * L + r * k - r * (lam * k) < a - r * L := by
    nlinarith [mul_pos (mul_pos hr hk) (sub_pos.2 hlam)]
  refine (superiorP_iff (OnLots.of_common (C := C) (u := C.apgProfile cap (C.welfare l₀))
    (v := C.apgProfile cap (C.welfare l₁)) (x := fun _ => a - r * L) (y := fun _ => a - r * L + r * k - r * (lam * k)) b₀
    h0 h1)).2 ?_
  exact sup_of_le (fun s _ => (C.prob_pos s).le) (fun _ _ => hlt.le) (C.mem_states s₀) (C.prob_pos s₀) hlt

theorem figures : dueOf 1 1 6 10 4 2 = 4 / 3 ∧ dueOf 1 4 6 10 4 2 = 8 / 3 ∧ dueOf 1 100 6 10 4 2 = 200 / 51 := by
  unfold dueOf; norm_num

namespace Example

open Checks.TwoOffices (world)
open HigherMinimum.Example (short short_nonneg short_anti short_strict)

variable {X : ℝ → Fin 2 → ℝ} {o l t v : ℝ} {S : Set ℝ}

noncomputable def wt (X : ℝ → Fin 2 → ℝ) (o k : ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then X k 0 else if b = 1 then X k 1 else o

noncomputable abbrev cT (X : ℝ → Fin 2 → ℝ) (o : ℝ) : Contract world := SmallTable.mk (wt X o)

theorem tests (A : Amounts S ![3, 3] X 0 l) : Tests (cT X o) (fun k => k) S ![3, 3] X 0 l o short := by
  have h0 : ∀ k s, wt X o k s 0 = X k 0 := fun _ _ => rfl
  have h1 : ∀ k s, wt X o k s 1 = X k 1 := fun _ _ => rfl
  have h2 : ∀ k k' s b, b ≠ 0 → b ≠ 1 → wt X o k s b = wt X o k' s b := fun _ _ _ b h h' => by simp [wt, h, h']
  refine { A with
    feasible := fun _ _ => Set.mem_univ _
    gives := fun v _ v' _ => LevelRange.Example.small_lots (h0 v) (h1 v) (h0 v') (h1 v') (h2 v v')
    suf := fun v _ v' _ => LevelRange.Example.small_lots (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun s b h h' => ?_
    s0 := short_nonneg, anti := short_anti, strict := short_strict
    free := fun _ _ _ _ => trivial
    rights := fun _ _ v' _ _ => SmallTable.rights _
    floor := fun v _ t => ?_ }
  · show -short (wt X o v s b) = -short (wt X o v' s b); rw [h2 v v' s b h h']
  · constructor
    · intro h
      have h' : ∀ b : Fin 5, t ≤ wt X o v 0 b := fun b => h (0 : Fin 3) b
      refine ⟨by simpa [wt] using h' 2, fun i => ?_⟩
      fin_cases i
      · exact h' 0
      · exact h' 1
    · rintro ⟨h3, h4⟩ s b
      show t ≤ wt X o v s b
      unfold wt; split_ifs
      exacts [h4 0, h4 1, h3]

theorem left_eq : left (cT X o) (fun k => k) S = {v | (cT X o).JustifiedWithin S v} := by
  unfold left; rw [show ((fun k => k : ℝ → (cT X o).Law) '' S) = S from Set.image_id' _]

noncomputable abbrev Xl : ℝ → Fin 2 → ℝ := two id 6 10 (2 * 3 / 3)

theorem due_is : dueOf 3 3 6 10 4 2 = 4 / 3 := by unfold dueOf; norm_num

theorem level_start (ho : 0 ≤ o) (ht : t = min (22 / 3) o) :
    (∀ v ∈ Set.Icc (0 : ℝ) 4, (cT Xl o).JustifiedWithin (Set.Icc (0 : ℝ) 4) v ↔ v ≤ 4 / 3) ∧
    (4 / 3 : ℝ) ∈ OrderOfDecision (cT Xl o) id {v | (cT Xl o).JustifiedWithin (Set.Icc (0 : ℝ) 4) v} (fun _ _ => True) t ∧
    ∀ v ∈ Set.Icc (0 : ℝ) 4, v < 4 / 3 → (v ∈ OrderOfDecision (cT Xl o) id
      {v | (cT Xl o).JustifiedWithin (Set.Icc (0 : ℝ) 4) v} (fun _ _ => True) t ↔ o ≤ 6 + v) := by
  have A : Amounts (Set.Icc 0 4) ![3, 3] Xl 0 (4 / 3) := by
    have := dueOf_level (P := 3) (Q := 3) (u := 6) (y := 10) (L := 4) (lam := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [due_is] at this
  have R := tests (o := o) A
  have e0 : ∀ k, Xl k 0 = 6 + k := fun k => rfl
  have e1 : ∀ k, Xl k 1 = 10 - 2 * k := fun k => by simp [two]
  have hS : ((fun k => k : ℝ → (cT Xl o).Law) '' Set.Icc 0 4) = Set.Icc 0 4 := Set.image_id' _
  have hj : ∀ v ∈ Set.Icc (0 : ℝ) 4, (cT Xl o).JustifiedWithin (Set.Icc (0 : ℝ) 4) v ↔ v ≤ 4 / 3 := by
    intro v hv
    have := justified_iff R.toMenu hv
    rw [hS] at this
    rw [this]
    refine and_iff_left_of_imp fun _ v' _ h _ => ?_
    simp only [Fin.sum_univ_two, e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have k1 := due_kept R (compt := fun _ _ => True) (t := t)
  rw [left_eq] at k1
  refine ⟨hj, k1, fun v hv hlt => ?_⟩
  have hjv : (cT Xl o).JustifiedWithin ((fun k => k : ℝ → (cT Xl o).Law) '' Set.Icc 0 4) v := by
    rw [hS]; exact (hj v hv).2 hlt.le
  have k2 := less_kept_iff R hv hjv (compt := fun _ _ => True) (t := t)
  rw [left_eq] at k2
  have fl : ∀ v ∈ Set.Icc (0 : ℝ) 4, ∀ t, Floor (cT Xl o) t v ↔ t ≤ o ∧ t ≤ 6 + v ∧ t ≤ 10 - 2 * v := fun v hv t => by
    have h := R.floor v hv t
    rw [h, Fin.forall_fin_two, e0, e1]
  have hL := fl (4 / 3) R.mem t
  have hV := fl v hv t
  refine k2.trans ?_
  constructor
  · rintro ⟨-, h⟩
    have h1 := (hV.1 (h (hL.2 ⟨ht.le.trans (min_le_right _ _), by linarith [ht.le.trans (min_le_left _ _)],
      by linarith [ht.le.trans (min_le_left _ _)]⟩))).2.1
    rcases min_cases (22 / 3) o with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ht <;> linarith
  · intro h
    refine ⟨fun v' hv' _ _ hs => ?_, fun _ => hV.2 ?_⟩
    · have hz : ∀ v ∈ Set.Icc (0 : ℝ) 4, negS (cT Xl o) v = fun _ _ => 0 := fun v hv =>
        SmallTable.negS_zero fun s b => by
          unfold wt; rw [e0, e1]; split_ifs <;> linarith [hv.1, hv.2]
      have e := (hz v' hv').trans (hz v hv).symm
      have hs' := ((superiorP_iff (R.suf v' hv' v hv)).1 hs)
      have hs2 : SuperiorP (cT Xl o) (negS (cT Xl o) v) (negS (cT Xl o) v') := by rw [e] at hs ⊢; exact hs
      exact hs'.not_symm ((superiorP_iff (R.suf v hv v' hv')).1 hs2)
    · have h1 := ht.le.trans (min_le_right _ _)
      exact ⟨h1, h1.trans h, by linarith⟩

noncomputable abbrev Xr : ℝ → Fin 2 → ℝ := two Real.sqrt 1 36 (11 / 8 * 3 / 3)

theorem root : (Xr 0 0 = 1 ∧ Xr 0 1 = 6 ∧ Xr 8 0 = 3 ∧ Xr 8 1 = 5) ∧
    ∀ v ∈ Set.Icc (0 : ℝ) 8, (cT Xr o).JustifiedWithin (Set.Icc (0 : ℝ) 8) v ↔ v = 8 := by
  have s1 : ∀ a : ℝ, 0 ≤ a → Real.sqrt (a * a) = a := fun a h => Real.sqrt_mul_self h
  have a1 : Xr 8 0 = 3 := by show Real.sqrt (1 + 8) = 3; rw [← s1 3 (by norm_num)]; norm_num
  have a2 : Xr 8 1 = 5 := by show Real.sqrt (36 - 11 / 8 * 3 / 3 * 8) = 5; rw [← s1 5 (by norm_num)]; norm_num
  refine ⟨⟨?_, ?_, a1, a2⟩, fun v hv => ?_⟩
  · show Real.sqrt (1 + 0) = 1; norm_num
  · show Real.sqrt (36 - 11 / 8 * 3 / 3 * 0) = 6; rw [← s1 6 (by norm_num)]; norm_num
  · have A : Amounts (Set.Icc 0 8) ![3, 3] Xr 0 8 := by
      refine single (P := 3) (Q := 3) (lam := 11 / 8) (D := Set.Ici 0) (by norm_num) (by norm_num) (by norm_num)
        Real.strictConcaveOn_sqrt.concaveOn (fun a ha b _ h => Real.sqrt_lt_sqrt ha h) (fun k hk => ?_)
        ⟨by norm_num, le_rfl⟩ (fun _ _ _ => by norm_num) (fun k hk h => absurd hk.2 (not_le.2 h))
      constructor
      · show 0 ≤ 1 + k; linarith [hk.1]
      · show 0 ≤ 36 - 11 / 8 * 3 / 3 * k; linarith [hk.2]
    have := due_alone (tests (o := o) A).toMenu (fun k hk _ => ?_) hv
    · rwa [show ((fun k => k : ℝ → (cT Xr o).Law) '' Set.Icc 0 8) = Set.Icc 0 8 from Set.image_id' _] at this
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a1, a2]
      have b1 : Xr k 0 ≤ (10 + k) / 6 := by
        show Real.sqrt (1 + k) ≤ _
        rw [Real.sqrt_le_left (by linarith [hk.1])]; nlinarith [sq_nonneg (k - 8)]
      have b2 : Xr k 1 ≤ (61 - 11 / 8 * k) / 10 := by
        show Real.sqrt (36 - 11 / 8 * 3 / 3 * k) ≤ _
        rw [Real.sqrt_le_left (by linarith [hk.2])]; nlinarith [sq_nonneg (k - 8)]
      linarith [hk.2]

end Example

end Lex.AmountDue
