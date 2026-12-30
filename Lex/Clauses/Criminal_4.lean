import Lex.Clauses.Criminal_3
import Lex.CriminalGaps
import Lex.Policing
import Lex.LiabilityPayer
import Lex.LivesAgainstLives

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R28

open Step1Veiled Suffering

def R28_4_before (m n x y : ℝ) (c : Bool) : Prop := R2_4_before m n x y c

def R28_4a (m n x y : ℝ) : Prop := n * y < m * x

def R28_4a_full {κ : Type*} (O : Finset κ) (a b D : κ → ℝ) (m n x y X Y d : ℝ) : Prop :=
  R28_4a m n x y ∧ ∀ o ∈ O, b o < Y → D o ≤ d → R28_4a m n (X - a o) (Y - b o)

def R28_4a_sure (sure except : Prop) (v w v' w' : ℝ) : Prop := sure → w ≤ v ∧ (except ∨ w' ≤ v')

theorem R28_4a_sure_none {sure except : Prop} (h : ¬ sure) (v w v' w' : ℝ) : R28_4a_sure sure except v w v' w' := fun k => absurd k h

theorem R28_4a_sure_bars (v w : ℝ) : ¬ R28_4a_sure True False v w 0 1 := fun h => by linarith [(h trivial).2.resolve_left not_false]

theorem R28_4a_sure_hostage : R28_4a_sure True True (20 * (1 / 4)) 1 0 1 ∧ ¬ R28_4a_sure True False (20 * (1 / 4)) 1 0 1 :=
  ⟨fun _ => ⟨by norm_num, Or.inl trivial⟩, R28_4a_sure_bars _ _⟩

theorem R28_4a_full_alone {κ : Type*} {O : Finset κ} {a b D : κ → ℝ} {m n x y X Y d : ℝ} (h : ∀ o ∈ O, Y ≤ b o) :
    R28_4a_full O a b D m n x y X Y d ↔ R28_4a m n x y :=
  ⟨fun k => k.1, fun k => ⟨k, fun o ho l _ => absurd l (not_lt.2 (h o ho))⟩⟩

theorem R28_4a_full_as_sure {κ : Type*} {O : Finset κ} {a b D : κ → ℝ} {m n x y X Y d : ℝ} {o : κ} (ho : o ∈ O) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (ha : X ≤ a o) (hb : b o < Y) (hd : D o ≤ d) : ¬ R28_4a_full O a b D m n x y X Y d := fun h => by
  have k := h.2 o ho hb hd
  unfold R28_4a at k
  linarith [mul_nonneg hn (sub_nonneg.2 hb.le), mul_nonneg hm (sub_nonneg.2 ha)]

theorem R28_4a_full_least {κ : Type*} {O : Finset κ} {a b D : κ → ℝ} {m n x y X Y d : ℝ} (h : ∀ o ∈ O, d < D o) :
    R28_4a_full O a b D m n x y X Y d ↔ R28_4a m n x y :=
  ⟨fun k => k.1, fun k => ⟨k, fun o ho _ l => absurd l (not_le.2 (h o ho))⟩⟩

theorem R28_4a_full_barred {κ : Type*} {O : Finset κ} {a b D : κ → ℝ} {m n x y X Y d : ℝ} (h : R28_4a m n x y) :
    ¬ R28_4a_full O a b D m n x y X Y d ↔ ∃ o ∈ O, b o < Y ∧ D o ≤ d ∧ m * (X - a o) ≤ n * (Y - b o) := by
  constructor
  · intro k
    by_contra hc
    refine k ⟨h, fun o ho l e => ?_⟩
    by_contra g
    unfold R28_4a at g
    exact hc ⟨o, ho, l, e, not_lt.1 g⟩
  · rintro ⟨o, ho, l, e, g⟩ k
    have g' := k.2 o ho l e
    unfold R28_4a at g'
    exact absurd g' (not_lt.2 g)

theorem R28_4a_left {κ : Type*} {S : Finset κ} (hS : S.Nonempty) (X Y : κ → ℝ) (m n : ℝ) :
    ∃ s ∈ S, ∀ o ∈ S, Y o < Y s → R28_4a m n (X s - X o) (Y s - Y o) := by
  classical
  obtain ⟨a, ha⟩ := hS
  obtain ⟨s, hs, hs'⟩ := (S.filter fun o => m * X a - n * Y a ≤ m * X o - n * Y o).exists_min_image Y ⟨a, mem_filter.2 ⟨ha, le_rfl⟩⟩
  obtain ⟨s1, s2⟩ := mem_filter.1 hs
  refine ⟨s, s1, fun o ho l => ?_⟩
  unfold R28_4a
  by_contra hn
  have e : m * X a - n * Y a ≤ m * X o - n * Y o := by linarith [not_lt.1 hn]
  exact absurd l (not_lt.2 (hs' o (mem_filter.2 ⟨ho, e⟩)))

theorem R28_4a_gas {D d : ℝ} (hD : D ≤ 10) : R28_4a 20 10 1 1 ∧
    ¬ R28_4a_full (Finset.univ : Finset Unit) (fun _ => 1) (fun _ => 0) (fun _ => D) 20 10 1 1 1 1 10 ∧
    R28_4a_full (Finset.univ : Finset Unit) (fun _ => 1) (fun _ => 1) (fun _ => 10) 20 10 1 0 1 0 d := by
  refine ⟨by norm_num [R28_4a], R28_4a_full_as_sure (o := ()) (Finset.mem_univ _) (by norm_num) (by norm_num) le_rfl (by norm_num) hD, ?_⟩
  exact (R28_4a_full_alone (O := Finset.univ) (a := fun _ : Unit => (1 : ℝ)) (b := fun _ => 1) (D := fun _ => 10) (Y := 0) (fun _ _ => zero_le_one)).2
    (by norm_num [R28_4a])

theorem R28_4a_only_means {a b D : Unit → ℝ} {d : ℝ} :
    R28_4a_full (∅ : Finset Unit) a b D 400 1000 (1 / 20) (1 / 100) (1 / 20) (1 / 100) d :=
  (R28_4a_full_alone (O := ∅) (a := a) (b := b) (D := D) (by simp)).2 (by norm_num [R28_4a])

theorem R28_4a_mad (r e : ℝ) : R28_4a_full (Finset.univ : Finset Unit) (fun _ => 1 - e) (fun _ => 0) (fun _ => r) 1 1 (1 - e) (1 / 50) (1 - e)
    (1 / 50) (1 / 50) ↔ 1 / 50 < r ∧ e < 49 / 50 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hr
      exact absurd h (R28_4a_full_as_sure (o := ()) (Finset.mem_univ _) zero_le_one zero_le_one le_rfl (by norm_num) (not_lt.1 hr))
    · have k := h.1
      unfold R28_4a at k
      linarith
  · rintro ⟨hr, he⟩
    refine (R28_4a_full_least fun _ _ => hr).2 ?_
    unfold R28_4a
    linarith

theorem R28_4a_iff {β : Type*} {P : Finset β} {ω a d : β → ℝ} {c m n x y : ℝ} (hω : ∀ b ∈ P, 0 ≤ ω b)
    (hd : ∀ b ∈ P, 0 ≤ d b) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    R28_4a m n x y ↔ FiniteLots.Sup P ω (fun b => a b - c * (n * y) * d b) (fun b => a b - c * (m * x) * d b) := by
  have h := LivesAgainstLives.averaged_sup_iff (a := a) (n := n) (g := y) (k := 0) (m := m * x) hω hd hc hj hωj hdj
  rw [LivesAgainstLives.taken, add_zero] at h
  exact h.symm

theorem R28_4a_left_out : R28_4a 1 1 (1 / 10) (1 / 12) ∧ ¬ R28_4a 1 1 (1 / 10) (1 / 12 + 1 / 20) := by
  norm_num [R28_4a]

theorem R28_4a_beyond_iff {β : Type*} {P : Finset β} {ω l d : β → ℝ} {c m n X Y a b T : ℝ} (hω : ∀ i ∈ P, 0 ≤ ω i)
    (hd : ∀ i ∈ P, 0 ≤ d i) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    R28_4a m n (X - a) (Y - b) ↔ FiniteLots.Sup P ω (fun i => l i - c * (n * Y + m * (T - X)) * d i) (fun i => l i - c * (n * b + m * (T - a)) * d i) := by
  have h := R28_4a_iff (a := fun i => l i - c * (n * b + m * (T - X)) * d i) (m := m) (n := n) (x := X - a) (y := Y - b) hω hd hc hj hωj hdj
  have e1 : (fun i => l i - c * (n * b + m * (T - X)) * d i - c * (n * (Y - b)) * d i) = fun i => l i - c * (n * Y + m * (T - X)) * d i := by
    funext i; ring
  have e2 : (fun i => l i - c * (n * b + m * (T - X)) * d i - c * (m * (X - a)) * d i) = fun i => l i - c * (n * b + m * (T - a)) * d i := by
    funext i; ring
  exact h.trans (Iff.of_eq (congrArg₂ (FiniteLots.Sup P ω) e1 e2))

theorem R28_4a_bar {β : Type*} {P : Finset β} {ω a d : β → ℝ} {c m n x y : ℝ} (hω : ∀ b ∈ P, 0 ≤ ω b)
    (hd : ∀ b ∈ P, 0 ≤ d b) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    ¬ R28_4a m n x y ↔ FiniteLots.Sup P ω (fun b => a b - c * (m * x) * d b) (fun b => a b - c * (n * y) * d b) ∨
      m * x = n * y := by
  have h := LivesAgainstLives.bar_sup_iff (a := a) (n := n) (g := y) (k := 0) (m := m * x) hω hd hc hj hωj hdj
  rw [LivesAgainstLives.taken, add_zero] at h
  rw [h, R28_4a, not_lt, le_iff_lt_or_eq]

theorem R28_4a_groups (M : TGData) (hyx : M.y < M.x) :
    (R28_4a M.m M.n M.x M.y → {l | (contract M.spec).Justified l} = ({false} : Set Bool)) ∧
      (M.m * M.x < M.n * M.y → {l | (contract M.spec).Justified l} = Set.univ) ∧
      ((M.m : ℝ) * M.x = M.n * M.y → {l | (contract M.spec).Justified l} = ({false} : Set Bool)) := by
  obtain ⟨h1, h2⟩ := tg_justified_set M hyx
  exact ⟨fun h => h1 h.le, h2, fun h => h1 h.ge⟩

def R28_4b (A : Prop) (x' y' : ℝ) : Prop := A ∧ x' < y'

def R28_4b_strong {ι : Type*} (N F : Finset ι) (x y : ι → ℝ) (M : ℝ) : Prop :=
  ∑ i ∈ N, y i ≤ ∑ i ∈ F with M ≤ x i, x i

def R28_4b_rule (A held gentle met strong kill lives chance polity count law : Prop) (x' y' : ℝ) : Prop :=
  A ∧ (held → R28_4b A x' y' → gentle ∨ ((met ∨ strong ∨ ((kill → lives) ∧ chance)) ∧ (polity → count)) ∨ law)

theorem R28_4b_rule_private {A gentle met strong kill lives chance polity count law : Prop} {x' y' : ℝ} :
    R28_4b_rule A False gentle met strong kill lives chance polity count law x' y' ↔ A := by
  simp [R28_4b_rule]

theorem R28_4b_rule_met {A gentle strong kill lives chance count law : Prop} {x' y' : ℝ} :
    R28_4b_rule A True gentle True strong kill lives chance True count law x' y' ↔ A ∧ (R28_4b A x' y' → gentle ∨ count ∨ law) := by
  simp [R28_4b_rule]

theorem R28_4b_officer : (1 + 1 : ℝ) ≤ 20 * (1 / 4) ∧ ¬ (1 + 1 : ℝ) ≤ 2 * (85 / 100) ∧ (1 : ℝ) ≤ 2 * (85 / 100) := by norm_num

def R28_4b_depth {ι : Type*} (P : Finset ι) (p l l' : ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∑ i ∈ P, p i * max (l i - t) 0 ≤ ∑ i ∈ P, p i * max (l' i - t) 0

theorem R28_4b_depth_iff {ι : Type*} {P : Finset ι} {p l l' : ι → ℝ} (a : ℝ) (hl : ∀ i ∈ P, 0 ≤ l i) (hl' : ∀ i ∈ P, 0 ≤ l' i) :
    R28_4b_depth P p l l' ↔ FiniteLots.Weak P p (fun i => a - l i) (fun i => a - l' i) := by
  have key : ∀ (m : ι → ℝ) (t : ℝ), ∑ i ∈ P, p i * min (a - m i) (a - t) = (∑ i ∈ P, p i) * (a - t) - ∑ i ∈ P, p i * max (m i - t) 0 := by
    intro m t
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (m i) t with h | h
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have low : ∀ (m : ι → ℝ) (k : ℝ), (∀ i ∈ P, 0 ≤ m i) → a ≤ k → ∑ i ∈ P, p i * min (a - m i) k = ∑ i ∈ P, p i * min (a - m i) (a - 0) := by
    intro m k hm hk
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [min_eq_left (by linarith [hm i hi]), min_eq_left (by linarith [hm i hi])]
  rw [FiniteLots.weak_iff_caps]
  constructor
  · intro h k
    show ∑ i ∈ P, p i * min (a - l' i) k ≤ ∑ i ∈ P, p i * min (a - l i) k
    rcases le_total k a with hk | hk
    · have e := h (a - k) (by linarith)
      have e1 := key l (a - k)
      have e2 := key l' (a - k)
      rw [sub_sub_cancel] at e1 e2
      rw [e1, e2]
      linarith
    · rw [low l k hl hk, low l' k hl' hk, key l' 0, key l 0]
      linarith [h 0 le_rfl]
  · intro h t _
    have e : ∑ i ∈ P, p i * min (a - l' i) (a - t) ≤ ∑ i ∈ P, p i * min (a - l i) (a - t) := h (a - t)
    rw [key l' t, key l t] at e
    linarith

theorem R28_4b_strong_enough {ι : Type*} [DecidableEq ι] {N F : Finset ι} {x y : ι → ℝ} {M : ℝ} (hd : Disjoint N F) (hy : ∀ i ∈ N, 0 ≤ y i)
    (hM : ∀ i ∈ N, y i ≤ M) (hx : ∀ i ∈ F, 0 ≤ x i) (h : R28_4b_strong N F x y M) (a : ℝ) :
    FiniteLots.Weak (N ∪ F) (fun _ => 1) (fun i => a - if i ∈ N then y i else 0) (fun i => a - if i ∈ N then 0 else x i) := by
  have hF : ∀ i ∈ F, i ∉ N := fun i hi hn => Finset.disjoint_left.1 hd hn hi
  refine (R28_4b_depth_iff a (fun i _ => ?_) (fun i hi => ?_)).1 fun t ht => ?_
  · show 0 ≤ if i ∈ N then y i else 0
    split_ifs with k
    exacts [hy i k, le_rfl]
  · show 0 ≤ if i ∈ N then 0 else x i
    split_ifs with k
    exacts [le_rfl, hx i ((Finset.mem_union.1 hi).resolve_left k)]
  rw [Finset.sum_union hd, Finset.sum_union hd]
  have e1 : ∑ i ∈ F, (1 : ℝ) * max ((if i ∈ N then y i else 0) - t) 0 = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [if_neg (hF i hi), max_eq_right (by linarith), mul_zero]
  have e2 : ∑ i ∈ N, (1 : ℝ) * max ((if i ∈ N then 0 else x i) - t) 0 = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [if_pos hi, max_eq_right (by linarith), mul_zero]
  have e3 : ∑ i ∈ N, (1 : ℝ) * max ((if i ∈ N then y i else 0) - t) 0 = ∑ i ∈ N, max (y i - t) 0 :=
    Finset.sum_congr rfl fun i hi => by rw [if_pos hi, one_mul]
  have e4 : ∑ i ∈ F, (1 : ℝ) * max ((if i ∈ N then 0 else x i) - t) 0 = ∑ i ∈ F, max (x i - t) 0 :=
    Finset.sum_congr rfl fun i hi => by rw [if_neg (hF i hi), one_mul]
  rw [e1, e2, e3, e4, add_zero, zero_add]
  rcases le_or_gt M t with hMt | hMt
  · rw [Finset.sum_eq_zero fun i hi => max_eq_right (by linarith [hM i hi])]
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  have hMp : 0 < M := lt_of_le_of_lt ht hMt
  have hc : 0 ≤ (M - t) / M := div_nonneg (by linarith) hMp.le
  have hcM : (M - t) / M * M = M - t := div_mul_cancel₀ _ hMp.ne'
  have hc1 : (M - t) / M ≤ 1 := (div_le_one hMp).2 (by linarith)
  calc ∑ i ∈ N, max (y i - t) 0 ≤ ∑ i ∈ N, (M - t) / M * y i := Finset.sum_le_sum fun i hi =>
        max_le (by nlinarith [hM i hi]) (mul_nonneg hc (hy i hi))
    _ = (M - t) / M * ∑ i ∈ N, y i := (Finset.mul_sum _ _ _).symm
    _ ≤ (M - t) / M * ∑ i ∈ F with M ≤ x i, x i := mul_le_mul_of_nonneg_left h hc
    _ = ∑ i ∈ F with M ≤ x i, (M - t) / M * x i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ F with M ≤ x i, max (x i - t) 0 := Finset.sum_le_sum fun i hi =>
        le_max_of_le_left (by nlinarith [(Finset.mem_filter.1 hi).2])
    _ ≤ ∑ i ∈ F, max (x i - t) 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => le_max_right _ _

def R28_4a_light {ι : Type*} (N F : Finset ι) (x y : ι → ℝ) (M : ℝ) : Prop :=
  (∀ i ∈ F, x i ≤ M) ∧ (∀ i ∈ N, M ≤ y i) ∧ ∑ i ∈ F, x i < ∑ i ∈ N, y i

theorem R28_4a_light_enough {ι : Type*} [DecidableEq ι] {N F : Finset ι} {x y : ι → ℝ} {M : ℝ} (hd : Disjoint F N) (hx : ∀ i ∈ F, 0 ≤ x i)
    (hy : ∀ i ∈ N, 0 ≤ y i) (h : R28_4a_light N F x y M) (a : ℝ) :
    FiniteLots.Weak (F ∪ N) (fun _ => 1) (fun i => a - if i ∈ F then x i else 0) (fun i => a - if i ∈ F then 0 else y i) :=
  R28_4b_strong_enough hd hx h.1 hy (by
    unfold R28_4b_strong
    rw [Finset.filter_true_of_mem h.2.1]
    exact h.2.2.le) a

theorem R28_4b_child : R28_4a 10 1 (1 / 2) (1 / 10) ∧ ¬ R28_4b (R28_4a 10 1 (1 / 2) (1 / 10)) (1 / 2) (1 / 10) ∧
    ¬ R28_4b_depth (Finset.univ : Finset (Fin 2)) ![10, 1 / 10] ![0, 1] ![1 / 2, 0] := by
  refine ⟨by norm_num [R28_4a], by norm_num [R28_4b, R28_4a], fun h => ?_⟩
  have e := h (1 / 2) (by norm_num)
  norm_num [Fin.sum_univ_two, max_def] at e

theorem R28_4b_groups (M : TGData) (h : M.y < M.x) :
    (R28_4b (R28_4a M.n M.m M.y M.x) M.y M.x ↔ {l | (contract M.spec).Justified l} = Set.univ) ∧
      (¬ R28_4a M.n M.m M.y M.x ↔ {l | (contract M.spec).Justified l} = ({false} : Set Bool)) := by
  obtain ⟨h1, h2⟩ := tg_justified_set M h
  have ne : (Set.univ : Set Bool) ≠ {false} := fun e => by
    have : true ∈ ({false} : Set Bool) := e ▸ Set.mem_univ _
    exact Bool.noConfusion (Set.mem_singleton_iff.1 this)
  rw [R28_4b, and_iff_left h]
  unfold R28_4a
  refine ⟨⟨h2, fun e => ?_⟩, ⟨fun hn => h1 (not_lt.1 hn), fun e hlt => ne ((h2 hlt).symm.trans e)⟩⟩
  by_contra hn
  exact ne (e.symm.trans (h1 (not_lt.1 hn)))

def R28_4_fix (m n x y : ℝ) (c : Bool) : Prop := R2_4_fix m n x y c

theorem R28_4_fix_iff (M : TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x) (c : Bool) :
    R28_4_fix M.m M.n M.x M.y c ↔
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {c} :=
  R2_4_fix_iff M ht0 htx hyx c

theorem R28_4_gap (m n x y : ℝ) (heq : m * x = n * y) (hyx : y < x) :
    R28_4_before m n x y true ∧ ¬ R28_4_fix m n x y true :=
  R2_4_gap m n x y heq hyx

variable {W : World} {C : Contract W}

def R28_4c (honest abuse : ℝ) : Prop := honest ≤ abuse

theorem R28_4c_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A) :
    R28_4c (Contract.honestTotal C o hon) (Contract.pBad C o * A) ↔ C.Superior lR lS :=
  (CriminalGaps.rule_superior_iff hE hB hlh hd hA).symm

theorem R28_4c_bars {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A K : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A) (hK : 0 ≤ K)
    (h : R28_4c (Contract.honestTotal C o hon + K) (Contract.pBad C o * A)) : C.Superior lR lS :=
  (R28_4c_iff hE hB hlh hd hA).1 ((le_add_of_nonneg_right hK).trans h)

end R28

section R31_36

variable {W : World} {C : Contract W}

def R31_1 (l c : C.Law) : Prop := c = l

theorem R31_1_iff (L : Contract.Ledger C) {l lX : C.Law} (hm : C.feasible = {l, lX}) (hact : C.act l = C.act lX)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b) (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lX s b) (c : C.Law) : R31_1 l c ↔ C.Justified c :=
  (pick2 hm (Policing.excess_force_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R31_4 (θ β : ℝ) : Prop := θ = β

theorem R31_4_iff {β θ E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    R31_4 θ β ↔ ∀ V : ℝ, θ * E ≤ β * V ↔ E ≤ V :=
  (LiabilityPayer.share_aligns_iff hβ hE).symm

def R32_1 (lGuard c : C.Law) : Prop := c = lGuard

theorem R32_1_iff (L : Contract.Ledger C) {lGuard lPunish : C.Law} (hm : C.feasible = {lGuard, lPunish})
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) (c : C.Law) : R32_1 lGuard c ↔ C.Justified c :=
  (pick2 hm (CriminalProcedure.punish_incapable_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R32_2 (B : Evidence.Burden C) (c : C.Law) : Prop := c = B.onClaimant

theorem R32_2_iff (B : Evidence.Burden C) (hrare : B.PV < B.PN) (hm : C.feasible = {B.onClaimant, B.onDefendant})
    (c : C.Law) : R32_2 B c ↔ C.Justified c :=
  (pick2_sup hm (Defences.incapacity_burden B hrare) c).symm

def R34_1 (T p Smax : ℝ) : Prop := p * Smax ≤ T

theorem R34_1_iff {T p Smax : ℝ} (hp : 0 ≤ p) : R34_1 T p Smax ↔ ∀ S, S ≤ Smax → p * S ≤ T :=
  ⟨fun h _ hS => (mul_le_mul_of_nonneg_left hS hp).trans h, fun h => h Smax le_rfl⟩

def R36_1 (lD c : C.Law) : Prop := c = lD

theorem R36_1_iff {lU lD : C.Law} (hm : C.feasible = {lD, lU}) (hle : ∀ s b, C.welfare lU s b ≤ C.welfare lD s b)
    (hlt : ∃ s b, C.welfare lU s b < C.welfare lD s b) (c : C.Law) : R36_1 lD c ↔ C.Justified c :=
  (pick2_sup hm (Policing.entrapment_defence_superior (by rw [hm]; simp) hle hlt).1 c).symm

end R31_36

end Criminal
end Clauses
end Lex
