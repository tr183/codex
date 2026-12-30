import Lex.NewLow
import Lex.SmallTable

namespace Lex.ChecksTogether

open Finset Contract FiniteLots

section Many

variable {σ β : Type*} {St : Finset σ} {B : Finset β} {p : σ → β → ℝ} {u saved : σ → β → ℝ} {cost : β → ℝ}

theorem kept_of_worst_case (hp : ∀ a ∈ St, ∀ b ∈ B, 0 ≤ p a b) (hc : ∀ b ∈ B, 0 ≤ cost b)
    (free : ∀ b ∈ B, cost b = 0 → ∀ a ∈ St, saved a b = 0) (pays : ∃ b ∈ B, 0 < cost b)
    (fail : ∀ b ∈ B, 0 < cost b → ∃ a ∈ St, 0 < p a b ∧ (∀ a' ∈ St, u a b ≤ u a' b) ∧ saved a b = 0) :
    ¬ Weak (St ×ˢ B) (fun q => p q.1 q.2) (fun q => u q.1 q.2 + saved q.1 q.2 - cost q.2) (fun q => u q.1 q.2) := by
  classical
  obtain ⟨b₁, hb₁, hc₁⟩ := pays
  have : Nonempty σ := ⟨(fail b₁ hb₁ hc₁).choose⟩
  choose! wc h1 h2 h3 h4 using fail
  obtain ⟨b₀, hb₀, hmin⟩ := exists_min_image (B.filter fun b => 0 < cost b) (fun b => u (wc b) b)
    ⟨b₁, mem_filter.2 ⟨hb₁, hc₁⟩⟩
  rw [mem_filter] at hb₀
  refine NewLow.not_weak_of_new_low (c := u (wc b₀) b₀) (j := (wc b₀, b₀)) (fun q hq => ?_) (fun q hq => ?_)
    (mem_product.2 ⟨h1 _ hb₀.1 hb₀.2, hb₀.1⟩) (h2 _ hb₀.1 hb₀.2) le_rfl ?_
  · exact hp _ (mem_product.1 hq).1 _ (mem_product.1 hq).2
  · obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    rcases (hc _ hq2).eq_or_lt with h0 | h0
    · left; rw [free _ hq2 h0.symm _ hq1, ← h0]; ring
    · exact Or.inr ((hmin _ (mem_filter.2 ⟨hq2, h0⟩)).trans (h3 _ hq2 h0 _ hq1))
  · rw [h4 _ hb₀.1 hb₀.2]; linarith [hb₀.2]

theorem not_sup_of_worst_case (hp : ∀ a ∈ St, ∀ b ∈ B, 0 ≤ p a b) (hc : ∀ b ∈ B, 0 ≤ cost b)
    (free : ∀ b ∈ B, cost b = 0 → ∀ a ∈ St, saved a b = 0) (pays : ∃ b ∈ B, 0 < cost b)
    (fail : ∀ b ∈ B, 0 < cost b → ∃ a ∈ St, 0 < p a b ∧ (∀ a' ∈ St, u a b ≤ u a' b) ∧ saved a b = 0) :
    ¬ Sup (St ×ˢ B) (fun q => p q.1 q.2) (fun q => u q.1 q.2 + saved q.1 q.2 - cost q.2) (fun q => u q.1 q.2) :=
  fun h => kept_of_worst_case hp hc free pays fail h.1

end Many

section One

variable {σ κ : Type*} {St : Finset σ} {J : Finset κ} {w : σ → ℝ} {bad : σ → Prop} {works : κ → σ → Prop} {s H C : ℝ}
  [DecidablePred bad] [∀ j a, Decidable (works j a)]

def without (s H : ℝ) (bad : σ → Prop) [DecidablePred bad] (a : σ) : ℝ := s - if bad a then H else 0

def withAll (s H C : ℝ) (J : Finset κ) (bad : σ → Prop) (works : κ → σ → Prop) [DecidablePred bad]
    [∀ j a, Decidable (works j a)] (a : σ) : ℝ := s - C - if bad a ∧ ∀ j ∈ J, ¬ works j a then H else 0

theorem withAll_of_sure {a : σ} (h : bad a → ∃ j ∈ J, works j a) : withAll s H C J bad works a = s - C := by
  unfold withAll
  rw [ite_eq_right, sub_zero]
  rintro ⟨h1, h2⟩
  obtain ⟨j, hj, hw⟩ := h h1
  exact h2 j hj hw

theorem one_being_iff (hw : ∀ a ∈ St, 0 < w a) (hH : 0 ≤ H) (hC : 0 < C) :
    Weak St w (withAll s H C J bad works) (without s H bad) ↔
      (∀ a ∈ St, bad a → ∃ j ∈ J, works j a) ∧ C * ∑ a ∈ St, w a ≤ H * ∑ a ∈ St.filter bad, w a := by
  have hsum : ∑ a ∈ St, w a * without s H bad a = s * ∑ a ∈ St, w a - H * ∑ a ∈ St.filter bad, w a := by
    rw [mul_sum, mul_sum, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold without
    split_ifs <;> ring
  have key : (∀ a ∈ St, bad a → ∃ j ∈ J, works j a) →
      ∑ a ∈ St, w a * withAll s H C J bad works a = s * ∑ a ∈ St, w a - C * ∑ a ∈ St, w a := fun hs => by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a ha => by rw [withAll_of_sure (hs a ha)]; ring
  constructor
  · intro hW
    have hs : ∀ a ∈ St, bad a → ∃ j ∈ J, works j a := by
      intro a ha hb
      by_contra hno
      push Not at hno
      refine NewLow.not_weak_of_new_low (c := s - H) (j := a) (fun i hi => (hw i hi).le) (fun i _ => Or.inr ?_) ha
        (hw a ha) ?_ ?_ hW
      · unfold without; split_ifs <;> linarith
      · unfold without; rw [ite_eq_left hb]
      · unfold withAll; rw [ite_eq_left ⟨hb, hno⟩]; linarith
    have := hW.mean
    rw [hsum, key hs] at this
    exact ⟨hs, by linarith⟩
  · rintro ⟨hs, hle⟩
    refine (weak_and_sup_or_same (fun a ha => (hw a ha).le) (fun i hi j hj hij => ?_) ?_).1
    · rw [withAll_of_sure (hs i hi), withAll_of_sure (hs j hj)] at hij
      exact absurd hij (lt_irrefl _)
    · rw [hsum, key hs]; linarith

theorem one_being_sup (hw : ∀ a ∈ St, 0 < w a) (hH : 0 ≤ H) (hC : 0 < C)
    (sure : ∀ a ∈ St, bad a → ∃ j ∈ J, works j a) (hle : C * ∑ a ∈ St, w a ≤ H * ∑ a ∈ St.filter bad, w a)
    (good : ∃ a ∈ St, ¬ bad a) : Sup St w (withAll s H C J bad works) (without s H bad) := by
  refine ⟨(one_being_iff hw hH hC).2 ⟨sure, hle⟩, ?_⟩
  obtain ⟨g, hg, hgb⟩ := good
  by_contra hno
  push Not at hno
  have hW := (one_being_iff (s := s) (J := J) hw hH hC).2 ⟨sure, hle⟩
  refine (?_ : ¬ Sup St w (withAll s H C J bad works) (without s H bad)) ?_
  · rintro ⟨-, φ, hφ, hlt⟩; exact absurd (hno φ hφ) (not_le.2 hlt)
  refine (weak_and_sup_or_same (fun a ha => (hw a ha).le) (fun i hi j hj hij => ?_) hW.mean).2.resolve_right fun h => ?_
  · rw [withAll_of_sure (sure i hi), withAll_of_sure (sure j hj)] at hij
    exact absurd hij (lt_irrefl _)
  · have := h g hg (hw g hg)
    rw [withAll_of_sure (sure g hg)] at this
    unfold without at this
    rw [ite_eq_right hgb] at this
    linarith

end One

section Order

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
  {compt : C.State → W.Being → Prop} {t : ℝ} {l₀ : C.Law}

def NewLowAt (u : C.Law → C.State → W.Being → ℝ) (m l₀ : C.Law) : Prop :=
  ∃ k, (∀ s b, u m s b = u l₀ s b ∨ k ≤ u l₀ s b) ∧ ∃ s b, u m s b < k ∧ k ≤ u l₀ s b

theorem NewLowAt.not_prefersP {u : C.Law → C.State → W.Being → ℝ} {m : C.Law} (h : NewLowAt u m l₀) :
    ¬ PrefersP C (u m) (u l₀) := by
  obtain ⟨k, h1, s, b, h2, h3⟩ := h
  intro hp
  obtain ⟨T, h4, h5⟩ := (hp.and (Filter.eventually_ge_atTop (W.gen b))).exists
  have key : ∀ s' b', min (u m s' b') k ≤ min (u l₀ s' b') k := fun s' b' => by
    rcases h1 s' b' with e | e
    · rw [e]
    · rw [min_eq_right e]; exact min_le_right _ _
  refine absurd (h4 _ (chooser_min k)) (not_le.2 (Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (key s' c) (C.weight_pos s' c).le) ⟨s, C.mem_states s, Finset.sum_lt_sum (fun c _ =>
      mul_le_mul_of_nonneg_left (key s c) (C.weight_pos s c).le) ⟨b, W.mem_upto.2 h5, ?_⟩⟩))
  refine mul_lt_mul_of_pos_left ?_ (C.weight_pos s b)
  show min (u m s b) k < min (u l₀ s b) k
  rw [min_eq_left h2.le, min_eq_right h3]; exact h2

theorem NewLowAt.floor {m : C.Law} (h : NewLowAt C.welfare m l₀) (hm : Floor C t m) : Floor C t l₀ := by
  obtain ⟨k, h1, s, b, h2, -⟩ := h
  intro s' b'
  rcases h1 s' b' with e | e
  · rw [← e]; exact hm s' b'
  · exact ((hm s b).trans h2.le).trans e

theorem not_superior {m : C.Law} (h : NewLowAt C.welfare m l₀) : ¬ C.Superior m l₀ := fun hs => h.not_prefersP hs.1

theorem passes (hfree : ∀ b x, C.free l₀ b x) (hR : ∀ m ∈ S, m ≠ l₀ → AlikeReading.RightsTestR C A m →
    AlikeReading.RightsTestR C A l₀)
    (hw : ∀ m ∈ S, m ≠ l₀ → NewLowAt C.welfare m l₀) (hs : ∀ m ∈ S, m ≠ l₀ → NewLowAt (fun l => A (negS C l)) m l₀)
    {m : C.Law} (hm : m ∈ S) (hne : m ≠ l₀) : ∀ P ∈ odTests C A S compt t, P m → P l₀ := by
  intro P hP hPm
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · intro l hl hsup
    by_cases e : l = l₀
    · rw [e] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · exact absurd hsup.1 (hs l hl e).not_prefersP
  · exact freedomTest_of_free C hfree
  · exact hR m hm hne hPm
  · exact (hw m hm hne).floor hPm

theorem kept_on_menu (h0 : l₀ ∈ S) (hfree : ∀ b x, C.free l₀ b x)
    (hR : ∀ m ∈ S, m ≠ l₀ → AlikeReading.RightsTestR C A m → AlikeReading.RightsTestR C A l₀)
    (hw : ∀ m ∈ S, m ≠ l₀ → NewLowAt C.welfare m l₀) (hs : ∀ m ∈ S, m ≠ l₀ → NewLowAt (fun l => A (negS C l)) m l₀) :
    l₀ ∈ OrderOfDecision C A S compt t := by
  refine ⟨h0, fun m hm hd => ?_⟩
  obtain ⟨-, P, hP, h1, h2⟩ := hd
  by_cases e : m = l₀
  · exact h2 (e ▸ h1)
  · exact h2 (passes hfree hR hw hs hm e P hP h1)

theorem alone_on_menu (h0 : l₀ ∈ S) (hfree : ∀ b x, C.free l₀ b x)
    (hR : ∀ m ∈ S, m ≠ l₀ → AlikeReading.RightsTestR C A m → AlikeReading.RightsTestR C A l₀)
    (hw : ∀ m ∈ S, m ≠ l₀ → NewLowAt C.welfare m l₀) (hs : ∀ m ∈ S, m ≠ l₀ → NewLowAt (fun l => A (negS C l)) m l₀)
    (hF : Floor C t l₀) (below : ∀ m ∈ S, m ≠ l₀ → ∃ s b, C.welfare m s b < t) :
    OrderOfDecision C A S compt t = {l₀} := by
  ext m
  rw [Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => h ▸ kept_on_menu h0 hfree hR hw hs⟩
  by_contra e
  obtain ⟨s, b, hb⟩ := below m h.1 e
  exact h.2 l₀ h0 ⟨passes hfree hR hw hs h.1 e, Floor C t,
    (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), hF, fun hc => absurd (hc s b) (not_le.2 hb)⟩

end Order

def exU (a : Bool × Bool) (_ : Fin 1) : ℝ := 20 - (if a.1 then 10 else 0) - if a.2 then 4 else 0

def exSaved (a : Bool × Bool) (_ : Fin 1) : ℝ := if a.1 then (if a.2 then 0 else 10) else if a.2 then 4 else 0

example : ¬ Weak (univ ×ˢ univ) (fun _ => 1 / 4) (fun q => exU q.1 q.2 + exSaved q.1 q.2 - 2) fun q => exU q.1 q.2 := by
  refine kept_of_worst_case (p := fun _ _ => 1 / 4) (cost := fun _ => 2) (fun _ _ _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ h => absurd h (by norm_num)) ⟨0, mem_univ _, by norm_num⟩ fun _ _ _ =>
    ⟨(true, true), mem_univ _, by norm_num, fun a _ => ?_, by simp [exSaved]⟩
  rcases a with ⟨x, y⟩
  cases x <;> cases y <;> norm_num [exU]

def exTab (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (![![-6, -6, 4], ![-7, 3, 3], ![-8, 2, 2]] : Fin 3 → Fin 3 → ℝ) l s else 5

example (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (SmallTable.mk exTab) id Set.univ compt (-6) = {(0 : Fin 3)} := by
  have low : ∀ m : Fin 3, m ≠ 0 → (∀ s b, exTab m s b = exTab 0 s b ∨ -6 ≤ exTab 0 s b) ∧
      ∃ s b, exTab m s b < -6 ∧ -6 ≤ exTab 0 s b := fun m hm =>
    ⟨fun s b => Or.inr (by unfold exTab; split_ifs <;> fin_cases s <;> norm_num), 0, 0, by
      fin_cases m
      · exact absurd rfl hm
      · norm_num [exTab]
      · norm_num [exTab]⟩
  have lowS : ∀ m : Fin 3, m ≠ 0 → (∀ s b, min (exTab m s b) 0 = min (exTab 0 s b) 0 ∨ -6 ≤ min (exTab 0 s b) 0) ∧
      ∃ s b, min (exTab m s b) 0 < -6 ∧ -6 ≤ min (exTab 0 s b) 0 := fun m hm => by
    obtain ⟨h1, s, b, h2, h3⟩ := low m hm
    refine ⟨fun s b => Or.inr ?_, s, b, (min_le_left _ _).trans_lt h2, le_min h3 (by norm_num)⟩
    rcases h1 s b with e | e
    · unfold exTab; split_ifs <;> fin_cases s <;> norm_num
    · exact le_min e (by norm_num)
  refine alone_on_menu (C := SmallTable.mk exTab) (l₀ := (0 : Fin 3)) (Set.mem_univ _) (fun _ _ => trivial)
    (fun _ _ _ _ => SmallTable.rights _) (fun m _ hm => ⟨-6, low m hm⟩) (fun m _ hm => ⟨-6, ?_⟩) (fun s b => ?_)
    fun m _ hm => ?_
  · show (∀ s b, negS (SmallTable.mk exTab) m s b = negS (SmallTable.mk exTab) (0 : Fin 3) s b ∨
      -6 ≤ negS (SmallTable.mk exTab) (0 : Fin 3) s b) ∧ ∃ s b, negS (SmallTable.mk exTab) m s b < -6 ∧
      -6 ≤ negS (SmallTable.mk exTab) (0 : Fin 3) s b
    rw [SmallTable.negS_eq, SmallTable.negS_eq]
    exact lowS m hm
  · show (-6 : ℝ) ≤ exTab 0 s b
    change Fin 3 at s
    unfold exTab; split_ifs <;> fin_cases s <;> norm_num
  · obtain ⟨-, s, b, h, -⟩ := low m hm
    exact ⟨s, b, h⟩

def exBad (a : Fin 4) : Prop := a = 2 ∨ a = 3

def exWorks (j : Bool) (a : Fin 4) : Prop := (j = true ∧ a = 2) ∨ (j = false ∧ a = 3)

instance : DecidablePred exBad := fun a => inferInstanceAs (Decidable (a = 2 ∨ a = 3))

instance : ∀ j a, Decidable (exWorks j a) := fun j a =>
  inferInstanceAs (Decidable ((j = true ∧ a = 2) ∨ (j = false ∧ a = 3)))

theorem two_that_never_fail_together :
    (¬ Weak univ (fun _ => 1 / 4) (withAll 20 10 1 {true} exBad exWorks) (without 20 10 exBad)) ∧
    (¬ Weak univ (fun _ => 1 / 4) (withAll 20 10 1 {false} exBad exWorks) (without 20 10 exBad)) ∧
    Sup univ (fun _ => 1 / 4) (withAll 20 10 2 {true, false} exBad exWorks) (without 20 10 exBad) := by
  have hf : (univ.filter exBad) = {2, 3} := by decide
  refine ⟨fun h => ?_, fun h => ?_, one_being_sup (fun _ _ => by norm_num) (by norm_num) (by norm_num) ?_ ?_
    ⟨0, mem_univ _, by decide⟩⟩
  · obtain ⟨j, hj, hw⟩ := ((one_being_iff (fun _ _ => by norm_num) (by norm_num) (by norm_num)).1 h).1 3 (mem_univ _)
      (by decide)
    rw [mem_singleton.1 hj] at hw
    exact absurd hw (by decide)
  · obtain ⟨j, hj, hw⟩ := ((one_being_iff (fun _ _ => by norm_num) (by norm_num) (by norm_num)).1 h).1 2 (mem_univ _)
      (by decide)
    rw [mem_singleton.1 hj] at hw
    exact absurd hw (by decide)
  · rintro a - (h | h)
    · exact ⟨true, by simp, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨false, by simp, Or.inr ⟨rfl, h⟩⟩
  · rw [hf]; norm_num

end Lex.ChecksTogether
