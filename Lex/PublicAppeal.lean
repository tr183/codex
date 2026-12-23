import Lex.FiniteLots
import Lex.CrossingLottery
import Lex.SmallTable

namespace Lex.PublicAppeal

open Finset Contract FiniteLots

section Tables

variable {J : Type*} [Fintype J] {m : Option J → ℝ} {a d : ℝ} {β κ : J → ℝ}

def fin (a d : ℝ) (β : J → ℝ) : Option J → ℝ
  | none => a - d
  | some j => β j

def app (a : ℝ) (β κ : J → ℝ) : Option J → ℝ
  | none => a
  | some j => β j - κ j

noncomputable def lostBelow (m : Option J → ℝ) (β κ : J → ℝ) (k : ℝ) : ℝ :=
  ∑ j, m (some j) * (min (β j) k - min (β j - κ j) k)

noncomputable def sparedBelow (m : Option J → ℝ) (a d k : ℝ) : ℝ := m none * (min a k - min (a - d) k)

theorem cap_diff (k : ℝ) : ∑ i, m i * min (fin a d β i) k - ∑ i, m i * min (app a β κ i) k =
    lostBelow m β κ k - sparedBelow m a d k := by
  simp only [Fintype.sum_option, fin, app, lostBelow, sparedBelow, mul_sub, Finset.sum_sub_distrib]
  ring

theorem fin_sup_iff : Sup univ m (fin a d β) (app a β κ) ↔
    (∀ k, sparedBelow m a d k ≤ lostBelow m β κ k) ∧ ∃ k, sparedBelow m a d k < lostBelow m β κ k := by
  rw [sup_iff_caps]
  refine and_congr (forall_congr' fun k => ?_) (exists_congr fun k => ?_) <;>
    · have := cap_diff (m := m) (a := a) (d := d) (β := β) (κ := κ) k
      constructor <;> intro h <;> linarith

theorem appeal_stands_iff : ¬ Sup univ m (fin a d β) (app a β κ) ↔
    (∃ k, lostBelow m β κ k < sparedBelow m a d k) ∨ ∀ k, lostBelow m β κ k = sparedBelow m a d k := by
  rw [fin_sup_iff]
  constructor
  · intro h
    by_cases h1 : ∃ k, lostBelow m β κ k < sparedBelow m a d k
    · exact Or.inl h1
    · push Not at h1
      refine Or.inr fun k => le_antisymm ?_ (h1 k)
      by_contra hc
      exact h ⟨h1, k, not_le.1 hc⟩
  · rintro (⟨k, hk⟩ | he) ⟨h1, k', hk'⟩
    · exact absurd (h1 k) (not_le.2 hk)
    · exact absurd (he k') hk'.ne'

theorem stands_of_cheap (h : ∑ j, m (some j) * κ j < m none * d) : ¬ Sup univ m (fin a d β) (app a β κ) := by
  intro hs
  have := hs.1.mean
  simp only [Fintype.sum_option, fin, app, mul_sub, Finset.sum_sub_distrib] at this
  linarith

theorem below_strict (hw : 0 < m none) (hd : 0 < d) (hκ : ∀ j, 0 ≤ κ j) (h : ∀ j, a - d < β j - κ j) :
    ∃ k, lostBelow m β κ k < sparedBelow m a d k := by
  classical
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, a - d < k ∧ k ≤ a ∧ ∀ j, k ≤ β j - κ j := by
    refine ⟨(insert a (univ.image fun j => β j - κ j)).min' (by simp), ?_, min'_le _ _ (by simp),
      fun j => min'_le _ _ (by simp)⟩
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact h j
  refine ⟨k, ?_⟩
  have e : lostBelow m β κ k = 0 := Finset.sum_eq_zero fun j _ => by
    rw [min_eq_right (hk3 j), min_eq_right (by linarith [hk3 j, hκ j]), sub_self, mul_zero]
  rw [e, sparedBelow, min_eq_right hk2, min_eq_left hk1.le]
  exact mul_pos hw (by linarith)

theorem stands_of_below (hw : 0 < m none) (hd : 0 < d) (hκ : ∀ j, 0 ≤ κ j) (h : ∀ j, a - d < β j - κ j) :
    ¬ Sup univ m (fin a d β) (app a β κ) := appeal_stands_iff.2 (Or.inl (below_strict hw hd hκ h))

variable {b q : ℝ}

theorem lost_alike (k : ℝ) : lostBelow m (fun _ => b) (fun _ => q) k =
    (∑ j, m (some j)) * (min b k - min (b - q) k) := by
  unfold lostBelow; rw [Finset.sum_mul]

theorem alike_iff (hw : 0 < m none) (hd : 0 < d) (hq : 0 < q) (hm : m none ≤ ∑ j, m (some j)) :
    ¬ Sup univ m (fin a d (fun _ : J => b)) (app a (fun _ => b) (fun _ => q)) ↔
      (∑ j, m (some j)) * q < m none * d ∨ a - d < b - q ∨ (m none = ∑ j, m (some j) ∧ q = d ∧ a = b) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hdom : ∀ k, sparedBelow m a d k ≤ lostBelow m (fun _ : J => b) (fun _ => q) k := by
      intro k
      rw [lost_alike, sparedBelow]
      rcases le_total k (a - d) with hk | hk
      · rw [min_eq_right hk, min_eq_right (by linarith : k ≤ a), sub_self, mul_zero]
        exact mul_nonneg (hw.le.trans hm) (by linarith [min_le_min_right k (by linarith : b - q ≤ b)])
      · rw [min_eq_left hk, min_eq_left (h2.trans hk)]
        rcases le_total b k with hb | hb
        · rw [min_eq_left hb]
          nlinarith [mul_le_mul_of_nonneg_left (min_le_left a k) hw.le]
        · rw [min_eq_right hb]
          have : m none * (k - (a - d)) ≤ (∑ j, m (some j)) * (k - (b - q)) :=
            mul_le_mul hm (by linarith) (by linarith) (hw.le.trans hm)
          nlinarith [mul_le_mul_of_nonneg_left (min_le_right a k) hw.le]
    rcases appeal_stands_iff.1 h with ⟨k, hk⟩ | he
    · exact absurd (hdom k) (not_le.2 hk)
    have hm' : 0 < ∑ j, m (some j) := hw.trans_le hm

    have e1 := he (a - d)
    rw [lost_alike, sparedBelow, min_self, min_eq_right (by linarith : a - d ≤ a), sub_self, mul_zero,
      min_eq_left h2] at e1
    have e1' : min b (a - d) = b - q := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h hm'.ne'
      · linarith
    have e2 : b - q = a - d := by
      rcases min_choice b (a - d) with h | h
      · rw [h] at e1'; linarith
      · rw [h] at e1'; exact e1'.symm
    have e3 := he (max a b)
    rw [lost_alike, sparedBelow, min_eq_left (le_max_right a b), min_eq_left (le_max_left a b),
      min_eq_left (by linarith [le_max_right a b] : b - q ≤ max a b),
      min_eq_left (by linarith [le_max_left a b] : a - d ≤ max a b)] at e3
    have e4 := he (min a b)
    have l1 : a - d ≤ min a b := le_min (by linarith) (by linarith)
    rw [lost_alike, sparedBelow, min_eq_right (min_le_right a b), min_eq_right (min_le_left a b),
      min_eq_left (e2.le.trans l1), min_eq_left l1, e2] at e4
    have l2 : a - d < min a b := lt_min (by linarith) (by linarith)
    have hmm : m none = ∑ j, m (some j) := (mul_right_cancel₀ (sub_pos.2 l2).ne' e4).symm
    rw [hmm] at e3
    have hqd : q = d := by
      have := mul_left_cancel₀ hm'.ne' e3
      linarith
    exact h3 hmm hqd (by linarith)
  · rintro (h | h | ⟨h1, h2, h3⟩)
    · exact stands_of_cheap (by rw [← Finset.sum_mul]; exact h)
    · exact stands_of_below hw hd (fun _ => hq.le) fun _ => h
    · refine appeal_stands_iff.2 (Or.inr fun k => ?_)
      rw [lost_alike, sparedBelow, h1, h2, h3]

theorem fewer_payers : ¬ Sup univ (fun i : Option Unit => if i = none then 9 / 10 else 4 / 5)
    (fin (-1) 2 (fun _ : Unit => 0)) (app (-1) (fun _ => 0) (fun _ => 3)) ∧ (9 / 10 : ℝ) * 2 ≤ 4 / 5 * 3 ∧
      (0 : ℝ) - 3 ≤ -1 - 2 := by
  refine ⟨appeal_stands_iff.2 (Or.inl ⟨-1, ?_⟩), by norm_num, by norm_num⟩
  simp [lostBelow, sparedBelow]; norm_num

end Tables

section InContract

variable {W : World} {C : Contract W} {J : Type*} [Fintype J] [DecidableEq J] {G : Finset W.Being}
  {role : C.State → W.Being → Option (Option J)} {lF lA : C.Law} {a d : ℝ} {β κ : J → ℝ}

structure Laws (C : Contract W) (G : Finset W.Being) (role : C.State → W.Being → Option (Option J)) (lF lA : C.Law)
    (a d : ℝ) (β κ : J → ℝ) : Prop where
  outside : ∀ s b, b ∉ G → role s b = none
  final : ∀ s b i, role s b = some i → C.welfare lF s b = fin a d β i
  appeal : ∀ s b i, role s b = some i → C.welfare lA s b = app a β κ i
  alike : ∀ s b, role s b = none → C.welfare lF s b = C.welfare lA s b
  wronged : ∃ s, ∃ b ∈ G, role s b = some none
  loss : 0 < d
  cost : ∀ j, 0 ≤ κ j
  feasF : lF ∈ C.feasible
  feasA : lA ∈ C.feasible

variable (H : Laws C G role lF lA a d β κ)
include H

theorem lots : OnLots C (C.welfare lF) (C.welfare lA) univ (mass C G role) (fin a d β) (app a β κ) :=
  OnLots.of_roles role H.outside H.final H.appeal H.alike

theorem justified_iff : C.JustifiedWithin {lF, lA} lA ↔ ¬ Sup univ (mass C G role) (fin a d β) (app a β κ) := by
  rw [Set.pair_comm, within_pair H.feasA H.feasF, superior_iff (lots H)]

omit [Fintype J] in
theorem wronged_pos : 0 < mass C G role none := by
  obtain ⟨s, b, hb, h⟩ := H.wronged
  exact mass_pos hb h

variable {compt : C.State → W.Being → Prop} {t : ℝ}

omit H [Fintype J] [DecidableEq J] in

theorem order_of_appeal (hf : ∀ x y, C.free lA x y) (hR : RightsTest C lA ↔ RightsTest C lF)
    (hs : ∀ s b, negS C lF s b ≤ negS C lA s b) (hs' : ∃ s b, negS C lF s b < negS C lA s b)
    (hw : ¬ PrefersP C (C.welfare lF) (C.welfare lA)) :
    ((Floor C t lA ∨ ¬ Floor C t lF) → OrderOfDecision C id {lA, lF} compt t = {lA}) ∧
      (Floor C t lF → ¬ Floor C t lA → OrderOfDecision C id {lA, lF} compt t = {lA, lF}) :=
  OrdinalSuffering.plain_sup hf hR (superiorP_of_le hs hs') hw

theorem alone_of_below (h : ∀ j, a - d < β j - κ j) (hf : ∀ x y, C.free lA x y)
    (hR : RightsTest C lA ↔ RightsTest C lF) (hs : ∀ s b, negS C lF s b ≤ negS C lA s b)
    (hs' : ∃ s b, negS C lF s b < negS C lA s b) :
    C.JustifiedWithin {lF, lA} lA ∧ OrderOfDecision C id {lA, lF} compt t = {lA} ∧
      OrderOfDecision C id {lA} compt t = {lA} := by
  have hb := below_strict (β := β) (a := a) (wronged_pos H) H.loss H.cost h
  refine ⟨(justified_iff H).2 (appeal_stands_iff.2 (Or.inl hb)), (order_of_appeal hf hR hs hs' fun hp => ?_).1 ?_,
    od_singleton lA⟩
  · obtain ⟨k, hk⟩ := hb
    have h1 := weak_iff_caps.1 ((prefersP_iff (lots H)).1 hp) k
    have h2 := cap_diff (m := mass C G role) (a := a) (d := d) (β := β) (κ := κ) k
    linarith
  · refine or_iff_not_imp_right.2 fun hF s b => ?_
    have hF := not_not.1 hF
    obtain ⟨s₀, b₀, -, h₀⟩ := H.wronged
    have h1 := hF s₀ b₀
    rw [H.final _ _ _ h₀] at h1
    have h1 : t ≤ a - d := h1
    rcases hr : role s b with _ | _ | j
    · rw [← H.alike s b hr]; exact hF s b
    · rw [H.appeal s b _ hr]; show t ≤ a; linarith [H.loss]
    · rw [H.appeal s b _ hr]; show t ≤ β j - κ j; linarith [h j]

theorem final_of_dear {b q : ℝ} (hβ : ∀ j, β j = b) (hκ : ∀ j, κ j = q) (hq : 0 < q)
    (hm : mass C G role none ≤ ∑ j, mass C G role (some j))
    (h1 : mass C G role none * d ≤ (∑ j, mass C G role (some j)) * q) (h2 : b - q ≤ a - d)
    (h3 : ¬ (mass C G role none = ∑ j, mass C G role (some j) ∧ q = d ∧ a = b)) :
    C.Superior lF lA ∧ OrderOfDecision C id {lF} compt t = {lF} := by
  obtain rfl : β = fun _ => b := funext hβ
  obtain rfl : κ = fun _ => q := funext hκ
  refine ⟨(superior_iff (lots H)).2 ?_, od_singleton lF⟩
  by_contra hc
  rcases (alike_iff (wronged_pos H) H.loss hq hm).1 hc with h | h | h
  · linarith
  · linarith
  · exact h3 h

end InContract

namespace Example

open Checks.TwoOffices (world)

noncomputable def wA (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 0 then (if l then 0 else -3) else if b = 1 then (if l then 5 else 9) else 0

noncomputable abbrev cA : Contract world := SmallTable.mk wA

def roleA (s : Fin 3) (b : Fin 5) : Option (Option Unit) :=
  if s = 0 ∧ b = 0 then some none else if b = 1 then some (some ()) else none

theorem laws : Laws (J := Unit) cA (Finset.univ : Finset (Fin 5)) roleA false true 0 3 (fun _ => 9) (fun _ => 4) where
  outside := fun _ b h => absurd (Finset.mem_univ b) h
  final := fun s b i h => by
    show wA false s b = _
    unfold roleA at h; unfold wA
    split_ifs at h ⊢ <;> simp_all <;> subst h <;> simp [fin]
  appeal := fun s b i h => by
    show wA true s b = _
    unfold roleA at h; unfold wA
    split_ifs at h ⊢ <;> simp_all <;> subst h <;> (norm_num [app])
  alike := fun s b h => by
    show wA false s b = wA true s b
    unfold roleA at h; unfold wA
    split_ifs at h ⊢; simp_all
  wronged := ⟨(0 : Fin 3), (0 : Fin 5), Finset.mem_univ _, rfl⟩
  loss := by norm_num
  cost := fun _ => by norm_num
  feasF := Set.mem_univ _
  feasA := Set.mem_univ _

theorem dear_and_kept (t : ℝ) : cA.JustifiedWithin {false, true} true ∧
    OrderOfDecision cA id {true, false} (fun _ _ => True) t = {true} := by
  have h := alone_of_below (compt := fun _ _ => True) (t := t) laws (fun _ => by norm_num) (fun _ _ => trivial)
    (iff_of_true (SmallTable.rights _) (SmallTable.rights _)) (fun s b => ?_) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩
  · exact ⟨h.1, h.2.1⟩
  · rw [SmallTable.negS_eq, SmallTable.negS_eq]
    show min (wA false s b) 0 ≤ min (wA true s b) 0
    simp only [wA, ite_true, Bool.false_eq_true, ite_false]; split_ifs <;> norm_num
  · rw [SmallTable.negS_eq, SmallTable.negS_eq]
    show min (wA false 0 0) 0 < min (wA true 0 0) 0
    simp [wA]

end Example

end Lex.PublicAppeal
