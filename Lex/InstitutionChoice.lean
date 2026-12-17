import Mathlib

namespace Lex
namespace InstitutionChoice

section PassSets

variable {α ι : Type*} [Fintype ι]

def Perm (J : Set α) (pass : α → Finset ι) (l : α) : Prop :=
  l ∈ J ∧ ∀ l' ∈ J, ¬ pass l ⊂ pass l'

theorem exists_perm_superset (J : Set α) (pass : α → Finset ι) :
    ∀ l ∈ J, ∃ l' ∈ J, pass l ⊆ pass l' ∧ Perm J pass l' := by
  intro l hl
  induction hn : Fintype.card ι - (pass l).card using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hp : Perm J pass l
    · exact ⟨l, hl, subset_refl _, hp⟩
    · have : ∃ l' ∈ J, pass l ⊂ pass l' := by
        by_contra hc
        push Not at hc
        exact hp ⟨hl, hc⟩
      obtain ⟨l', hl', hss⟩ := this
      have hc1 : (pass l).card < (pass l').card := Finset.card_lt_card hss
      have hc2 : (pass l').card ≤ Fintype.card ι := Finset.card_le_univ _
      obtain ⟨l'', hl'', hsub, hperm⟩ :=
        ih (Fintype.card ι - (pass l').card) (by omega) l' hl' rfl
      exact ⟨l'', hl'', hss.subset.trans hsub, hperm⟩

theorem test_exists (J : Set α) (pass : α → Finset ι) (t : ι) {l : α} (hl : l ∈ J) (ht : t ∈ pass l) :
    ∃ l' , Perm J pass l' ∧ t ∈ pass l' := by
  obtain ⟨l', _, hsub, hp⟩ := exists_perm_superset J pass l hl
  exact ⟨l', hp, hsub ht⟩

theorem all_pass_iff (J : Set α) (pass : α → Finset ι) (t : ι) :
    (∀ l, Perm J pass l → t ∈ pass l) ↔
      ∀ l ∈ J, t ∉ pass l → ∃ l' ∈ J, t ∈ pass l' ∧ pass l ⊂ pass l' := by
  constructor
  · intro hall l hl ht
    obtain ⟨l', hl', hsub, hp⟩ := exists_perm_superset J pass l hl
    have ht' := hall l' hp
    refine ⟨l', hl', ht', ?_⟩
    exact Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => ht (by rw [he]; exact ht')⟩
  · intro hcrit l hp
    by_contra ht
    obtain ⟨l', hl', _, hss⟩ := hcrit l hp.1 ht
    exact hp.2 l' hl' hss

theorem otherwise_fails (J : Set α) (pass : α → Finset ι) (t : ι)
    (hno : ¬ ∀ l ∈ J, t ∉ pass l → ∃ l' ∈ J, t ∈ pass l' ∧ pass l ⊂ pass l') :
    ∃ l, Perm J pass l ∧ t ∉ pass l := by
  by_contra hc
  push Not at hc
  exact hno ((all_pass_iff J pass t).1 hc)

end PassSets

section ListForm

variable {α : Type*}

def DomL (Ps : List (α → Prop)) (a b : α) : Prop :=
  (∀ P ∈ Ps, P a → P b) ∧ ∃ P ∈ Ps, P b ∧ ¬ P a

def undomL (Ps : List (α → Prop)) (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, ¬ DomL Ps a b}

open Classical in

noncomputable def passOf (Ps : List (α → Prop)) (a : α) : Finset (Fin Ps.length) :=
  Finset.univ.filter (fun i => Ps.get i a)

theorem mem_passOf (Ps : List (α → Prop)) (a : α) (i : Fin Ps.length) : i ∈ passOf Ps a ↔ Ps.get i a := by
  classical
  unfold passOf; simp

theorem domL_iff (Ps : List (α → Prop)) (a b : α) : DomL Ps a b ↔ passOf Ps a ⊂ passOf Ps b := by
  constructor
  · rintro ⟨h1, P, hP, hb, hna⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hP
    have hsub : passOf Ps a ⊆ passOf Ps b := by
      intro j hj
      rw [mem_passOf] at hj ⊢
      exact h1 _ (List.mem_iff_get.2 ⟨j, rfl⟩) hj
    exact (Finset.ssubset_iff_of_subset hsub).2 ⟨i, (mem_passOf _ _ _).2 hb, fun h => hna ((mem_passOf _ _ _).1 h)⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro P hP hPa
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hP
      exact (mem_passOf _ _ _).1 (h.subset ((mem_passOf _ _ _).2 hPa))
    · obtain ⟨x, hxb, hxa⟩ := Finset.exists_of_ssubset h
      exact ⟨Ps.get x, List.mem_iff_get.2 ⟨x, rfl⟩, (mem_passOf _ _ _).1 hxb,
        fun h' => hxa ((mem_passOf _ _ _).2 h')⟩

theorem mem_undomL_iff (Ps : List (α → Prop)) (S : Set α) (a : α) :
    a ∈ undomL Ps S ↔ Perm S (passOf Ps) a := by
  show (a ∈ S ∧ ∀ b ∈ S, ¬ DomL Ps a b) ↔ (a ∈ S ∧ ∀ l' ∈ S, ¬ passOf Ps a ⊂ passOf Ps l')
  simp only [domL_iff]

theorem undomL_all_iff (Ps : List (α → Prop)) {P : α → Prop} (hP : P ∈ Ps) (S : Set α) :
    (∀ a ∈ undomL Ps S, P a) ↔ ∀ a ∈ S, ¬ P a → ∃ b ∈ S, P b ∧ DomL Ps a b := by
  obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hP
  have key := all_pass_iff S (passOf Ps) t
  simp only [mem_passOf] at key
  constructor
  · intro h a ha hna
    obtain ⟨b, hb, hPb, hss⟩ := key.1 (fun l hl => h l ((mem_undomL_iff _ _ _).2 hl)) a ha hna
    exact ⟨b, hb, hPb, (domL_iff _ _ _).2 hss⟩
  · intro h a ha
    exact key.2 (fun l hl hnl => by
      obtain ⟨b, hb, hPb, hd⟩ := h l hl hnl
      exact ⟨b, hb, hPb, (domL_iff _ _ _).1 hd⟩) a ((mem_undomL_iff _ _ _).1 ha)

theorem undomL_test_exists (Ps : List (α → Prop)) {P : α → Prop} (hP : P ∈ Ps) (S : Set α) {b : α} (hb : b ∈ S)
    (hPb : P b) : ∃ a ∈ undomL Ps S, P a := by
  obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hP
  obtain ⟨a, ha, hta⟩ := test_exists S (passOf Ps) t hb ((mem_passOf _ _ _).2 hPb)
  exact ⟨a, (mem_undomL_iff _ _ _).2 ha, (mem_passOf _ _ _).1 hta⟩

theorem undomL_nonempty (Ps : List (α → Prop)) (S : Set α) {b : α} (hb : b ∈ S) : (undomL Ps S).Nonempty := by
  obtain ⟨a, _, _, ha⟩ := exists_perm_superset S (passOf Ps) b hb
  exact ⟨a, (mem_undomL_iff _ _ _).2 ha⟩

theorem undomL_otherwise (Ps : List (α → Prop)) {P : α → Prop} (hP : P ∈ Ps) (S : Set α)
    (hno : ¬ ∀ a ∈ S, ¬ P a → ∃ b ∈ S, P b ∧ DomL Ps a b) : ∃ a ∈ undomL Ps S, ¬ P a := by
  by_contra hc
  push Not at hc
  exact hno ((undomL_all_iff Ps hP S).1 hc)

end ListForm

def holderH (a b d : ℚ) : ℚ := (-4 + 5 / 4) + (1 / 2) * (6 + a) + (1 / 2) * (d + b)

def payerH (f d : ℚ) : ℚ := (1 / 2) * (41 / 4 - 1 - f - 2) + (1 / 2) * (41 / 4 - 1 - f - 3 / 2 * d)

def holderL (a b d : ℚ) : ℚ := -2 + (1 / 2) * (6 + a) + (1 / 2) * (3 / 4 * 2 + 1 / 4 * d + b)

def hgain (a b d : ℚ) : ℚ := holderH a b d - 5 / 2

def ggain (a b f d : ℚ) : ℚ := holderH a b d + payerH f d - (5 / 2 + 19 / 4)

def cc (T f : ℚ) : ℚ := 1 / 8 + 3 * T / 4 - f

def A (a : ℚ) : ℚ := 1 / 8 + a / 2

def U (T f : ℚ) : ℚ := 1 / 6 + T / 2 - 2 * f / 3

def N (f : ℚ) : ℚ := 29 / 6 - 4 * f / 3

theorem hgain_eq (a b d : ℚ) : hgain a b d = (d - 9 / 2) / 2 + (a + b) / 2 := by
  unfold hgain holderH; ring

theorem ggain_eq (a b f d : ℚ) : ggain a b f d = cc (a + b) f - hgain a b d / 2 := by
  unfold ggain cc hgain holderH payerH; ring

theorem incentive_eq (a b d : ℚ) : holderH a b d - holderL a b d = 3 * (d - 4) / 8 := by
  unfold holderH holderL; ring

theorem funding_iff (f d : ℚ) : 8 + 3 * d + 4 * f ≤ 45 / 2 ↔ d ≤ N f := by
  unfold N; constructor <;> intro h <;> linarith

theorem holder_floor_iff (a b d : ℚ) : 2 ≤ -4 + 5 / 4 + d + b ↔ A a ≤ hgain a b d := by
  rw [hgain_eq]; unfold A; constructor <;> intro h <;> linarith

theorem payer_floor (f d : ℚ) (hd : d ≤ N f) : 2 + f ≤ 41 / 4 - 1 - f - 3 / 2 * d := by
  unfold N at hd; linarith

theorem upper_iff (a b f d : ℚ) : hgain a b d ≤ U (a + b) f ↔ d ≤ N f := by
  rw [hgain_eq]; unfold U N; constructor <;> intro h <;> linarith

theorem basic_payer_below (f w : ℚ) (hf : 0 < f) (hw : 4 ≤ w) : 9 - 1 - f - 3 / 2 * w < 2 := by linarith

theorem range_nonempty_iff (a b f : ℚ) : A a ≤ U (a + b) f ↔ f ≤ 1 / 16 + 3 * b / 4 := by
  unfold A U; constructor <;> intro h <;> linarith

theorem cc_eq (T f : ℚ) : cc T f = 3 * U T f / 2 - 1 / 8 := by unfold cc U; ring

theorem same_prospects (a b a' b' f d : ℚ) (hT : a + b = a' + b') :
    hgain a b d = hgain a' b' d ∧ ggain a b f d = ggain a' b' f d := by
  refine ⟨?_, ?_⟩
  · rw [hgain_eq, hgain_eq, hT]
  · rw [ggain_eq, ggain_eq, hT, hgain_eq, hgain_eq, hT]

theorem split_moves_A (a a' : ℚ) (h : a < a') : A a < A a' := by unfold A; linarith

def m (h g : ℚ) : ℚ := min h (9 / 4 + g - h)

theorem line_undominated (C h g h' g' : ℚ) (hline : g + h / 2 = C) (hm : h ≤ 9 / 4 + g - h)
    (hb : g' + h' / 2 ≤ C) :
    ¬ (m h g ≤ m h' g' ∧ g ≤ g' ∧ (m h g < m h' g' ∨ g < g')) := by
  rintro ⟨h1, h2, h3⟩
  have hmh : m h g = h := min_eq_left hm
  have hm' : m h' g' ≤ h' := min_le_left _ _
  rw [hmh] at h1 h3
  rcases h3 with h3 | h3 <;> linarith

theorem threshold_iff (V : ℚ) : 1 / 8 - 1 / 164 ≤ 3 * V / 2 - 1 / 8 ↔ 20 / 123 ≤ V := by
  constructor <;> intro h <;> linarith

theorem paid_point : (37 / 984 : ℚ) + (20 / 123) / 2 = 1 / 8 - 1 / 164 := by norm_num

theorem paid_rival :
    let p : ℚ := 8 / 41
    let d : ℚ := p * ((67 / 12 + 4) / 2) + (1 - p) * (29 / 6)
    let e : ℚ := 1 + (1 / 2) * (p / 2 * (1 / 2 * 2 + 1 / 2 * (67 / 12)) + p / 2 * 4 + (1 - p) * (29 / 6))
    (d - 9 / 2) / 2 = 20 / 123 ∧ d - e = 3 / 2 ∧ (8 : ℚ) + 1 / 8 + 3 / 2 * (67 / 12 + 4) = 45 / 2 ∧
      (1 / 2) * (p / 2) * (1 / 8) = 1 / 164 := by
  norm_num

theorem weaker_replaced (V Uj h : ℚ) (hU : Uj < V) :
    (3 * Uj / 2 - 1 / 8 - h / 2) < (3 * V / 2 - 1 / 8 - h / 2) := by linarith

theorem below_threshold_draw (t X Y c P h : ℚ) (htX : t < X) (hY : Y + X / 2 = P) :
    let w := (h - t) / (X - t)
    (1 - w) * t + w * X = h ∧ (1 - w) * (c - t / 2) + w * Y = c - h / 2 + w * (P - c) := by
  intro w
  have hne : X - t ≠ 0 := by linarith
  have hw : w * (X - t) = h - t := div_mul_cancel₀ (h - t) hne
  exact ⟨by linear_combination hw, by linear_combination (-1 / 2 : ℚ) * hw + w * hY⟩

theorem funded_defeat :
    ((1 / 8 - (-1 / 4)) / (20 / 123 - (-1 / 4)) : ℚ) * ((1 / 8 - 1 / 164) - (1 / 8 - 1 / 128)) = 81 / 51968 ∧
      U 0 (1 / 128) < 20 / 123 := by
  unfold U; norm_num

theorem first_range : A (1 / 12) = 1 / 6 ∧ U (1 / 12) (1 / 24) = 13 / 72 := by unfold A U; norm_num

theorem second_range : U (1 / 6) (1 / 12) = 7 / 36 ∧ A (1 / 6) = 5 / 24 ∧ U (1 / 6) (1 / 12) < A (1 / 6) ∧
    U (1 / 12) (1 / 24) < U (1 / 6) (1 / 12) := by
  unfold A U; norm_num

theorem second_table :
    let h : ℚ := 13 / 72
    let d1 := 2 * h - 1 / 12 + 9 / 2
    let d2 := 2 * h - 1 / 6 + 9 / 2
    d1 = 43 / 9 ∧ d2 = 169 / 36 ∧ cc (1 / 12) (1 / 24) - h / 2 = 1 / 18 ∧ cc (1 / 6) (1 / 12) - h / 2 = 11 / 144 ∧
      -11 / 4 + d1 = 73 / 36 ∧ -11 / 4 + d2 = 35 / 18 ∧ 8 + 3 * d1 + 4 * (1 / 24) = 45 / 2 ∧
      8 + 3 * d2 + 4 * (1 / 12) = 269 / 12 ∧ -11 / 4 + N (1 / 12) < 2 := by
  unfold cc N; norm_num

theorem repair (β : ℚ) :
    U ((1 / 6 - β) + β) (1 / 12) = 7 / 36 ∧ (A (1 / 6 - β) ≤ 7 / 36 ↔ 1 / 36 ≤ β) := by
  unfold A U; constructor
  · norm_num
  · constructor <;> intro h <;> linarith

theorem repair_values : A (1 / 6 - 1 / 36) = 7 / 36 ∧ A (1 / 6 - 1 / 18) = 13 / 72 := by unfold A; norm_num

def Adm (a T f : ℚ) : Prop := 0 ≤ a ∧ a ≤ T ∧ T ≤ 1 / 4 ∧ 0 < f ∧ f ≤ 1 / 8

theorem durable_iff (V : ℚ) :
    (∀ a T f, Adm a T f → V < U T f → A a ≤ U T f) ↔ 1 / 4 ≤ V := by
  constructor
  · intro h
    by_contra hV
    push Not at hV
    set f : ℚ := 1 / 16 + min (1 / 16) (3 / 4 * (1 / 4 - V)) with hf
    have hm1 : min (1 / 16) (3 / 4 * (1 / 4 - V)) ≤ 1 / 16 := min_le_left _ _
    have hm2 : min (1 / 16) (3 / 4 * (1 / 4 - V)) ≤ 3 / 4 * (1 / 4 - V) := min_le_right _ _
    have hm3 : 0 < min (1 / 16) (3 / 4 * (1 / 4 - V)) := lt_min (by norm_num) (by linarith)
    have hadm : Adm (1 / 4) (1 / 4) f := ⟨by norm_num, le_refl _, le_refl _, by linarith, by linarith⟩
    have hlead : V < U (1 / 4) f := by unfold U; linarith
    have := h (1 / 4) (1 / 4) f hadm hlead
    unfold A U at this
    linarith
  · intro hV a T f hadm hlead
    obtain ⟨ha0, haT, hT, hf0, hf⟩ := hadm
    unfold A
    unfold U at hlead ⊢
    linarith

def R : ℚ := 5 / 31
def G0 : ℚ := 9 / 248

theorem delta_add_D (Astar V : ℚ) :
    (Astar - R) + (V - Astar) = V - R ∧ (3 * V / 2 - 1 / 8 - V / 2) - G0 = V - R ∧
      ∀ h : ℚ, (19 / 4 + (3 * V / 2 - 1 / 8 - h / 2) - h) - (19 / 4 + G0 - R) = 3 * (V - h) / 2 := by
  unfold R G0; refine ⟨by ring, by ring, fun h => by ring⟩

theorem W_ge (V : ℚ) (hV : 20 / 123 ≤ V) : 5 / 3813 ≤ V - R := by unfold R; linarith

theorem example_values :
    U (1 / 12) (1 / 24) = 13 / 72 ∧ A 0 - R = -9 / 248 ∧ A (1 / 12) - R = 1 / 186 ∧ A (9 / 124) - R = 0 ∧
      (1 / 12 : ℚ) - 9 / 124 = 1 / 93 ∧ 13 / 72 - A (9 / 124) = 43 / 2232 ∧ 13 / 72 - A (1 / 12) = 1 / 72 := by
  unfold U A R; norm_num

theorem inverse_iff (T a f ε L : ℚ) :
    (20 / 123 ≤ U T f ∧ ε ≤ A a - R ∧ L ≤ U T f - A a) ↔
      (f ≤ 1 / 164 + 3 * T / 4 ∧ 9 / 124 + 2 * ε ≤ a ∧ a ≤ T + 1 / 12 - 4 * f / 3 - 2 * L) := by
  unfold U A R
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

theorem fee_switch : (1 / 124 : ℚ) - 3 / 2 * (5 / 3813) = 1 / 164 := by norm_num

theorem threshold_u : (1 / 8 + (81 / 124) / 18 : ℚ) = R ∧ (5 / 8 : ℚ) < 81 / 124 ∧ (81 / 124 : ℚ) < 2 / 3 := by
  unfold R; norm_num

theorem miss_le (p : ℚ) (hmean : 3 / 4 ≤ p * (5 / 8) + (1 - p) * 1) : p ≤ 2 / 3 := by linarith

theorem miss_attained : (2 / 3 : ℚ) * (5 / 8) + (1 / 3) * 1 = 3 / 4 := by norm_num

theorem joint_table :
    (1 / 8 + (5 / 12) / 18 + (1 - 5 / 12) * (88 / 1953) / 2 : ℚ) = R ∧
      (1 / 8 + (1 / 4) / 18 + (1 - 1 / 4) * (50 / 837) / 2 : ℚ) = R ∧ (1 / 8 + (9 / 124) / 2 : ℚ) = R ∧
      (1 / 8 + (3 / 4) / 18 : ℚ) ≥ R := by
  unfold R; norm_num

theorem table_fails :
    let s2 : ℚ := min 2 (2 - 2 + 1)
    let s3 : ℚ := min 2 (s2 - 1 + 1)
    let s4 : ℚ := min 2 (s3 - 1 + 1)
    s2 = 1 ∧ s3 = 1 ∧ s4 = 1 ∧ s4 < 2 := by
  norm_num [min_def]

theorem stock_100 : (100 : ℚ) + (100 / 3 : ℕ) + min 1 (100 % 3 : ℕ) - (100 - 1) * 1 = 35 := by norm_num

theorem rule_iff {Hist Obs Act : Type*} (obs : Hist → Obs) (adm : Hist → Set Act) :
    (∃ rule : Obs → Act, ∀ h, rule (obs h) ∈ adm h) ↔ ∀ o, ∃ a, ∀ h, obs h = o → a ∈ adm h := by
  constructor
  · rintro ⟨rule, hr⟩ o
    exact ⟨rule o, fun h ho => ho ▸ hr h⟩
  · intro hall
    choose rule hrule using hall
    exact ⟨rule, fun h => hrule (obs h) h rfl⟩

def S3 : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

theorem pairwise_not_enough : (∀ i j, (S3 i ∩ S3 j).Nonempty) ∧ ¬ ∃ a, ∀ i, a ∈ S3 i := by
  unfold S3; decide

end InstitutionChoice
end Lex
