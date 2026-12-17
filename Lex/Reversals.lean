import Lex.DrawRanges

open Set

namespace Lex.Reversals

variable {α : Type*}

def Dom (Ps : List (α → Prop)) (a b : α) : Prop :=
  (∀ P ∈ Ps, P a → P b) ∧ ∃ P ∈ Ps, P b ∧ ¬ P a

def undom (Ps : List (α → Prop)) (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, ¬ Dom Ps a b}

theorem undom_subset (Ps : List (α → Prop)) (S : Set α) : undom Ps S ⊆ S := fun _ h => h.1

open Classical in

noncomputable def passes (Ps : List (α → Prop)) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin Ps.length => Ps.get i a).card

theorem passes_le (Ps : List (α → Prop)) (a : α) : passes Ps a ≤ Ps.length := by
  classical
  unfold passes
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem passes_lt_of_dom {Ps : List (α → Prop)} {a b : α} (h : Dom Ps a b) : passes Ps a < passes Ps b := by
  classical
  unfold passes
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨P, hP, hPb, hPa⟩ := h.2
    obtain ⟨i, rfl⟩ := List.get_of_mem hP
    exact ⟨i, by simpa using hPb, by simpa using hPa⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h.1 _ (List.get_mem _ _) hi

theorem exists_undom_above (Ps : List (α → Prop)) (S : Set α) :
    ∀ a ∈ S, ∃ z ∈ undom Ps S, ∀ P ∈ Ps, P a → P z := by
  suffices H : ∀ n, ∀ a ∈ S, Ps.length - passes Ps a = n → ∃ z ∈ undom Ps S, ∀ P ∈ Ps, P a → P z by
    intro a ha; exact H _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    by_cases hu : ∀ b ∈ S, ¬ Dom Ps a b
    · exact ⟨a, ⟨ha, hu⟩, fun _ _ h => h⟩
    · push Not at hu
      obtain ⟨b, hb, hab⟩ := hu
      have hlt := passes_lt_of_dom hab
      have hle := passes_le Ps b
      obtain ⟨z, hz, hbz⟩ := ih (Ps.length - passes Ps b) (by omega) b hb rfl
      exact ⟨z, hz, fun P hP h => hbz P hP (hab.1 P hP h)⟩

theorem undom_nonempty (Ps : List (α → Prop)) {S : Set α} (hS : S.Nonempty) : (undom Ps S).Nonempty := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨z, hz, -⟩ := exists_undom_above Ps S a ha
  exact ⟨z, hz⟩

theorem forced_all (Ps : List (α → Prop)) {S : Set α} (hS : S.Nonempty) {Q : α → Prop} (hQ : ∀ x ∈ S, Q x) :
    (∃ x ∈ undom Ps S, Q x) ∧ ∀ x ∈ undom Ps S, Q x := by
  obtain ⟨z, hz⟩ := undom_nonempty Ps hS
  exact ⟨⟨z, hz, hQ z hz.1⟩, fun x hx => hQ x hx.1⟩

theorem not_dom_self (Ps : List (α → Prop)) (a : α) : ¬ Dom Ps a a := fun ⟨_, _, _, h1, h2⟩ => h2 h1

theorem undom_singleton (Ps : List (α → Prop)) (a : α) : undom Ps {a} = {a} := by
  ext x
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun b hb => by rw [mem_singleton_iff.1 hb]; exact not_dom_self Ps x⟩

theorem mem_undom_of_sole_pass {Ps : List (α → Prop)} {S : Set α} {P : α → Prop} {a : α} (hP : P ∈ Ps) (ha : a ∈ S)
    (hPa : P a) (hsole : ∀ x ∈ S, P x → x = a) : a ∈ undom Ps S := by
  refine ⟨ha, fun b hb hab => ?_⟩
  have hb' : b = a := hsole b hb (hab.1 P hP hPa)
  subst hb'
  exact not_dom_self Ps b hab

theorem undom_eq_singleton_iff {Ps : List (α → Prop)} {S : Set α} {P : α → Prop} {a : α} (hP : P ∈ Ps) (ha : a ∈ S)
    (hPa : P a) (hsole : ∀ x ∈ S, P x → x = a) :
    undom Ps S = {a} ↔ ∀ x ∈ S, ∀ Q ∈ Ps, Q x → Q a := by
  constructor
  · intro h x hx Q hQ hQx
    obtain ⟨z, hz, hxz⟩ := exists_undom_above Ps S x hx
    rw [h, mem_singleton_iff] at hz
    exact hz ▸ hxz Q hQ hQx
  · intro h
    ext x
    constructor
    · intro hx
      by_contra hne
      have hPx : ¬ P x := fun hPx => hne (hsole x hx.1 hPx)
      exact hx.2 a ha ⟨fun Q hQ hQx => h x hx.1 Q hQ hQx, P, hP, hPa, hPx⟩
    · rintro rfl
      exact mem_undom_of_sole_pass hP ha hPa hsole

theorem no_common_P {b : ℝ} (hb : 0 < b) (P : Set ℝ) : ¬ ((∀ t ∈ P, t = 0) ∧ Icc 0 b ⊆ P) := by
  rintro ⟨h0, hsub⟩
  have := h0 b (hsub ⟨hb.le, le_rfl⟩)
  linarith

theorem no_common_P_singleton (P : Set ℝ) : ¬ ((∀ t ∈ P, t = 0) ∧ P = {1 / 3}) := by
  rintro ⟨h0, rfl⟩
  have := h0 (1 / 3) rfl
  norm_num at this

open DrawRanges

def jNV (h : ℝ) : Set ℝ := {t | Permitted (AbolitionNV.V h) t}

theorem jNV_two : jNV 2 = {1 / 3} := by
  ext t
  constructor
  · intro h
    exact (AbolitionNV.threshold_permitted_iff h.1).1 h
  · intro h
    rw [mem_singleton_iff] at h
    have ht : t ∈ Icc (0 : ℝ) 1 := by rw [h]; constructor <;> norm_num
    exact (AbolitionNV.threshold_permitted_iff ht).2 h

theorem nv2_order_eq (Ps : List (ℝ → Prop)) : undom Ps (jNV 2) = {1 / 3} := by
  rw [jNV_two, undom_singleton]

theorem nv2_c2_refuted (Ps : List (ℝ → Prop)) : ∃ t ∈ undom Ps (jNV 2), 0 < t :=
  ⟨1 / 3, by rw [nv2_order_eq]; rfl, by norm_num⟩

theorem jNV_three : jNV 3 = Icc 0 (1 / 4) := by
  ext t
  constructor
  · intro h
    exact ⟨h.1.1, (AbolitionNV.permitted_iff h.1).1 h⟩
  · intro h
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h.1, by linarith [h.2]⟩
    exact (AbolitionNV.permitted_iff ht).2 h.2

theorem jR : {t | Permitted AbolitionR.V t} = Icc 0 (1 / 2) := by
  ext t
  constructor
  · intro h
    exact ⟨h.1.1, (AbolitionR.permitted_iff h.1).1 h⟩
  · intro h
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h.1, by linarith [h.2]⟩
    exact (AbolitionR.permitted_iff ht).2 h.2

def realized {n : ℕ} (perm ban : List (Fin n → ℝ)) (t : ℝ) : Set (Fin n → ℝ) :=
  {v | (0 < t ∧ v ∈ perm) ∨ (t < 1 ∧ v ∈ ban)}

def MeetsFloor {n : ℕ} (perm ban : List (Fin n → ℝ)) (d t : ℝ) : Prop :=
  ∀ v ∈ realized perm ban t, ∀ i, d ≤ v i

def permR : List (Fin 3 → ℝ) := [![0, 0, -3], ![-2, 0, -3]]
def banR : List (Fin 3 → ℝ) := [![-2, 0, 0]]

def permNV : List (Fin 3 → ℝ) := [![-3, 0, 0]]
def banNV : List (Fin 3 → ℝ) := [![0, -1, -1]]

theorem R_guarantee_le {d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : MeetsFloor permR banR d t) : d ≤ -2 := by
  rcases lt_or_eq_of_le ht.2 with h1 | h1
  · have := h ![-2, 0, 0] (Or.inr ⟨h1, by simp [banR]⟩) 0
    simpa using this
  · have := h ![-2, 0, -3] (Or.inl ⟨by linarith, by simp [permR]⟩) 0
    simpa using this

theorem R_floor_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MeetsFloor permR banR (-2) t ↔ t = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have := h ![0, 0, -3] (Or.inl ⟨hpos, by simp [permR]⟩) 2
    norm_num at this
  · rintro rfl v hv i
    rcases hv with ⟨h, -⟩ | ⟨-, hv⟩
    · exact absurd h (lt_irrefl 0)
    · simp only [banR, List.mem_singleton] at hv
      subst hv
      fin_cases i <;> norm_num

theorem nv3_guarantee_le {d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : MeetsFloor permNV banNV d t) : d ≤ -1 := by
  rcases lt_or_eq_of_le ht.2 with h1 | h1
  · have := h ![0, -1, -1] (Or.inr ⟨h1, by simp [banNV]⟩) 1
    simpa using this
  · have := h ![-3, 0, 0] (Or.inl ⟨by linarith, by simp [permNV]⟩) 0
    simp at this
    linarith

theorem nv3_floor_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MeetsFloor permNV banNV (-1) t ↔ t = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have := h ![-3, 0, 0] (Or.inl ⟨hpos, by simp [permNV]⟩) 0
    norm_num at this
  · rintro rfl v hv i
    rcases hv with ⟨h, -⟩ | ⟨-, hv⟩
    · exact absurd h (lt_irrefl 0)
    · simp only [banNV, List.mem_singleton] at hv
      subst hv
      fin_cases i <;> norm_num

theorem R_ban_permitted {Ps : List (ℝ → Prop)} (hF : MeetsFloor permR banR (-2) ∈ Ps) :
    (0 : ℝ) ∈ undom Ps (Icc 0 (1 / 2)) := by
  refine mem_undom_of_sole_pass hF ⟨le_rfl, by norm_num⟩ ((R_floor_iff ⟨le_rfl, by norm_num⟩).2 rfl) ?_
  intro x hx hPx
  exact (R_floor_iff ⟨hx.1, by linarith [hx.2]⟩).1 hPx

theorem R_ban_alone_iff {Ps : List (ℝ → Prop)} (hF : MeetsFloor permR banR (-2) ∈ Ps) :
    undom Ps (Icc 0 (1 / 2)) = {0} ↔ ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ Q ∈ Ps, Q t → Q 0 :=
  undom_eq_singleton_iff hF ⟨le_rfl, by norm_num⟩ ((R_floor_iff ⟨le_rfl, by norm_num⟩).2 rfl)
    (fun x hx hPx => (R_floor_iff ⟨hx.1, by linarith [hx.2]⟩).1 hPx)

theorem nv3_ban_permitted {Ps : List (ℝ → Prop)} (hF : MeetsFloor permNV banNV (-1) ∈ Ps) :
    (0 : ℝ) ∈ undom Ps (jNV 3) := by
  rw [jNV_three]
  refine mem_undom_of_sole_pass hF ⟨le_rfl, by norm_num⟩ ((nv3_floor_iff ⟨le_rfl, by norm_num⟩).2 rfl) ?_
  intro x hx hPx
  exact (nv3_floor_iff ⟨hx.1, by linarith [hx.2]⟩).1 hPx

theorem nv3_ban_alone_iff {Ps : List (ℝ → Prop)} (hF : MeetsFloor permNV banNV (-1) ∈ Ps) :
    undom Ps (jNV 3) = {0} ↔ ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ Q ∈ Ps, Q t → Q 0 := by
  rw [jNV_three]
  exact undom_eq_singleton_iff hF ⟨le_rfl, by norm_num⟩ ((nv3_floor_iff ⟨le_rfl, by norm_num⟩).2 rfl)
    (fun x hx hPx => (nv3_floor_iff ⟨hx.1, by linarith [hx.2]⟩).1 hPx)

def Weak2 (x y : ℝ × ℝ) : Prop := ∀ φ, Chooser φ → φ y.1 + φ y.2 ≤ φ x.1 + φ x.2

def Beats2 (x y : ℝ × ℝ) : Prop := Weak2 x y ∧ ∃ φ, Chooser φ ∧ φ y.1 + φ y.2 < φ x.1 + φ x.2

theorem weak2_iff (x y : ℝ × ℝ) : Weak2 x y ↔ min y.1 y.2 ≤ min x.1 x.2 ∧ y.1 + y.2 ≤ x.1 + x.2 := by
  constructor
  · intro h
    refine ⟨?_, by simpa using h id chooser_id⟩
    by_contra hlt
    push Not at hlt
    have hc := h (fun v => min v (min y.1 y.2)) (chooser_min _)
    simp only [min_le_iff, le_refl, true_or, or_true, min_eq_right] at hc
    have hx : min x.1 (min y.1 y.2) + min x.2 (min y.1 y.2) < min y.1 y.2 + min y.1 y.2 := by
      rcases min_lt_iff.1 hlt with h1 | h1
      · have : min x.1 (min y.1 y.2) = x.1 := min_eq_left h1.le
        have : min x.2 (min y.1 y.2) ≤ min y.1 y.2 := min_le_right _ _
        linarith
      · have : min x.2 (min y.1 y.2) = x.2 := min_eq_left h1.le
        have : min x.1 (min y.1 y.2) ≤ min y.1 y.2 := min_le_right _ _
        linarith
    linarith
  · rintro ⟨hm, hs⟩ φ hφ
    rcases le_total y.1 y.2 with h12 | h12
    · have h := Chooser.two_point_spread hφ (a := y.1) (b := x.1) (c := x.2) (d := y.2)
        (by have := min_le_left x.1 x.2; rw [min_eq_left h12] at hm; linarith)
        (by have := min_le_right x.1 x.2; rw [min_eq_left h12] at hm; linarith) (by linarith)
      linarith
    · have h := Chooser.two_point_spread hφ (a := y.2) (b := x.1) (c := x.2) (d := y.1)
        (by have := min_le_left x.1 x.2; rw [min_eq_right h12] at hm; linarith)
        (by have := min_le_right x.1 x.2; rw [min_eq_right h12] at hm; linarith) (by linarith)
      linarith

theorem beats2_iff (x y : ℝ × ℝ) : Beats2 x y ↔ (min y.1 y.2 ≤ min x.1 x.2 ∧ y.1 + y.2 ≤ x.1 + x.2) ∧
    (min y.1 y.2 < min x.1 x.2 ∨ y.1 + y.2 < x.1 + x.2) := by
  have hs : (∃ φ, Chooser φ ∧ φ y.1 + φ y.2 < φ x.1 + φ x.2) ↔ ¬ Weak2 y x := by
    unfold Weak2; push Not; rfl
  unfold Beats2
  rw [hs, weak2_iff, weak2_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    push Not at hc
    exact h2 ⟨hc.1, hc.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨a, b⟩ => ?_⟩
    rcases h2 with h | h <;> linarith

theorem pay_beats_liberty_iff {a b z : ℝ} (hz : z < a) : Beats2 (a, b) (a, z) ↔ z < b := by
  rw [beats2_iff]
  simp only [min_eq_right hz.le]
  constructor
  · rintro ⟨-, h | h⟩
    · exact lt_of_lt_of_le h (min_le_right _ _)
    · linarith
  · intro h
    exact ⟨⟨le_min hz.le h.le, by linarith⟩, Or.inr (by linarith)⟩

theorem pay_beats_duty_iff {a u C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    Beats2 (a, u - L) (a - C, u) ↔ L ≤ C ∧ a - C ≤ u - L ∧ (L < C ∨ a - C < u - L) := by
  rw [beats2_iff]
  simp only
  constructor
  · rintro ⟨⟨hm, hs⟩, hst⟩
    have h2 : a - C ≤ u - L := by
      rcases min_le_iff.1 (le_trans hm (min_le_right _ _)) with h | h
      · exact h
      · linarith
    refine ⟨by linarith, h2, ?_⟩
    rcases hst with h | h
    · right
      rcases min_lt_iff.1 h with h' | h'
      · exact lt_of_lt_of_le h' (min_le_right _ _)
      · have := min_le_right a (u - L); linarith
    · left; linarith
  · rintro ⟨h1, h2, h3⟩
    have hle : min (a - C) u ≤ a - C := min_le_left _ _
    refine ⟨⟨le_trans hle (le_min (by linarith) h2), by linarith⟩, ?_⟩
    rcases h3 with h | h
    · right; linarith
    · left; exact lt_of_le_of_lt hle (lt_min (by linarith) h)

theorem payment_beats_both_iff {a u z C L : ℝ} (hz : z < a) (hC : 0 < C) (hL : 0 < L) :
    (Beats2 (a, u - L) (a, z) ∧ Beats2 (a, u - L) (a - C, u)) ↔
      z < u - L ∧ L ≤ C ∧ a - C ≤ u - L ∧ (L < C ∨ a - C < u - L) := by
  rw [pay_beats_liberty_iff hz, pay_beats_duty_iff hC hL]

theorem tie_duty_payment : ¬ Beats2 ((4 : ℝ), 4 - 2) (4 - 2, 4) ∧ ¬ Beats2 ((4 : ℝ) - 2, 4) (4, 4 - 2) := by
  constructor <;> (rw [beats2_iff]; norm_num)

theorem tie_all : ¬ Beats2 ((3 : ℝ), 3 - 2) (3, 1) ∧ ¬ Beats2 ((3 : ℝ), 3 - 2) (3 - 2, 3) := by
  constructor <;> (rw [beats2_iff]; norm_num)

theorem ccprime_excludes_payment {u z c lam : ℝ} (hc : 0 < c) (hlam : 1 ≤ lam) (hcc : u - z < c)
    (hpay : lam * c ≤ u - z) : False := by
  nlinarith

end Lex.Reversals
