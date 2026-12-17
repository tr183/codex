import Lex.Discover

namespace Lex

namespace DiscoverDemo

open Discover

section Pairs

variable {R : Type*} [LinearOrder R] [Add R]

def GLge (a b : R × R) : Prop := min b.1 b.2 ≤ min a.1 a.2 ∧ b.1 + b.2 ≤ a.1 + a.2

def GLbeats (a b : R × R) : Prop := GLge a b ∧ (min b.1 b.2 < min a.1 a.2 ∨ b.1 + b.2 < a.1 + a.2)

instance (a b : R × R) : Decidable (GLge a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : R × R) : Decidable (GLbeats a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem GLbeats_irrefl (a : R × R) : ¬ GLbeats a a := by
  rintro ⟨-, h | h⟩ <;> exact lt_irrefl _ h

theorem GLbeats_trans {a b c : R × R} (h1 : GLbeats a b) (h2 : GLbeats b c) : GLbeats a c := by
  obtain ⟨⟨m1, s1⟩, st1⟩ := h1
  obtain ⟨⟨m2, s2⟩, st2⟩ := h2
  refine ⟨⟨m2.trans m1, s2.trans s1⟩, ?_⟩
  rcases st1 with h | h
  · exact Or.inl (lt_of_le_of_lt m2 h)
  · exact Or.inr (lt_of_le_of_lt s2 h)

theorem GLbeats_asymm {a b : R × R} (h1 : GLbeats a b) : ¬ GLbeats b a := fun h2 =>
  GLbeats_irrefl a (GLbeats_trans h1 h2)

theorem GLbeats_of_pareto {a b : R × R} (h1 : b.1 ≤ a.1) (h2 : b.2 ≤ a.2) (hs : b.1 + b.2 < a.1 + a.2) :
    GLbeats a b :=
  ⟨⟨min_le_min h1 h2, hs.le⟩, Or.inr hs⟩

end Pairs

def hear : ℚ × ℚ := (3, 3)

def sel (ρ p : ℚ) : ℚ × ℚ := (3 + ρ * (3 * p - 2), 3 + ρ * (p - 1 / 2))

theorem sel_eq (ρ p : ℚ) :
    sel ρ p = (3 + ρ * (p * 1 + (1 - p) * (-2)), 3 + ρ * (p * (1 / 2) + (1 - p) * (-1 / 2))) := by
  simp only [sel, Prod.mk.injEq]; constructor <;> ring

theorem sel_beats_hear_iff {ρ p : ℚ} (hρ : 0 < ρ) : GLbeats (sel ρ p) hear ↔ 2 / 3 ≤ p := by
  unfold GLbeats GLge sel hear
  simp only [min_self, le_min_iff]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -⟩, -⟩
    by_contra hp
    push Not at hp
    have : ρ * (3 * p - 2) < 0 := mul_neg_of_pos_of_neg hρ (by linarith)
    linarith
  · intro hp
    have h1 : 0 ≤ ρ * (3 * p - 2) := mul_nonneg hρ.le (by linarith)
    have h2 : 0 ≤ ρ * (p - 1 / 2) := mul_nonneg hρ.le (by linarith)
    have h3 : 0 < ρ * (4 * p - 5 / 2) := mul_pos hρ (by linarith)
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, Or.inr (by linarith)⟩

theorem hear_beats_sel_iff {ρ p : ℚ} (hρ : 0 < ρ) : GLbeats hear (sel ρ p) ↔ p ≤ 5 / 8 := by
  unfold GLbeats GLge sel hear
  simp only [min_self]
  constructor
  · rintro ⟨⟨-, hs⟩, -⟩
    by_contra hp
    push Not at hp
    have : 0 < ρ * (4 * p - 5 / 2) := mul_pos hρ (by linarith)
    linarith
  · intro hp
    have h1 : ρ * (3 * p - 2) < 0 := mul_neg_of_pos_of_neg hρ (by linarith)
    have h3 : ρ * (4 * p - 5 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le (by linarith)
    have hm : min (3 + ρ * (3 * p - 2)) (3 + ρ * (p - 1 / 2)) < 3 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨⟨hm.le, by linarith⟩, Or.inl hm⟩

theorem exists_survivor_ne_hear {α : Type*} [DecidableEq α] (w : α → ℚ × ℚ) {M : Finset α} {h x : α}
    (hh : w h = hear) (hx : x ∈ M) {ρ p : ℚ} (hρ : 0 < ρ) (hxw : w x = sel ρ p) (hp : 5 / 8 < p) :
    ∃ s ∈ survivors (fun a b => GLbeats (w a) (w b)) M, s ≠ h := by
  have hne : x ≠ h := by
    intro hxh
    have := hear_beats_sel_iff (p := p) hρ
    have hb : ¬ GLbeats hear (sel ρ p) := fun hb => absurd (this.1 hb) (not_le.2 hp)
    apply hb

    have heq : sel ρ p = hear := by rw [← hxw, ← hh, hxh]
    have hp' : 0 < ρ * (4 * p - 5 / 2) := mul_pos hρ (by linarith)
    exfalso
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [sel, hear] at h1 h2
    linarith
  obtain ⟨s, hs, hsx⟩ := exists_survivor_of_mem (beats := fun a b => GLbeats (w a) (w b))
    (fun a => GLbeats_irrefl _) (fun a b c => GLbeats_trans) hx
  refine ⟨s, hs, fun hsh => ?_⟩
  subst hsh
  rcases hsx with hsx | hsx
  · exact hne hsx.symm
  · simp only [hh, hxw] at hsx
    exact absurd ((hear_beats_sel_iff hρ).1 hsx) (not_le.2 hp)

theorem survivors_eq_hear {α : Type*} [DecidableEq α] (w : α → ℚ × ℚ) {M : Finset α} {h : α}
    (hh : w h = hear) (hM : h ∈ M)
    (hsel : ∀ x ∈ M, x ≠ h → ∃ ρ p, 0 < ρ ∧ p ≤ 5 / 8 ∧ w x = sel ρ p) :
    survivors (fun a b => GLbeats (w a) (w b)) M = {h} := by
  ext x
  rw [mem_survivors, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hnb⟩
    by_contra hxh
    obtain ⟨ρ, p, hρ, hp, hxw⟩ := hsel x hx hxh
    exact hnb h hM (by rw [hh, hxw]; exact (hear_beats_sel_iff hρ).2 hp)
  · intro hxh
    rw [hxh]
    refine ⟨hM, fun y hy hyb => ?_⟩
    by_cases hyh : y = h
    · rw [hyh] at hyb; exact GLbeats_irrefl _ hyb
    · obtain ⟨ρ, p, hρ, hp, hyw⟩ := hsel y hy hyh
      rw [hyw, hh] at hyb
      have := (sel_beats_hear_iff hρ).1 hyb
      linarith

theorem hear_rejected {α : Type*} [DecidableEq α] (w : α → ℚ × ℚ) {M : Finset α} {h x : α}
    (hh : w h = hear) (hx : x ∈ M) {ρ p : ℚ} (hρ : 0 < ρ) (hxw : w x = sel ρ p) (hp : 2 / 3 ≤ p) :
    h ∉ survivors (fun a b => GLbeats (w a) (w b)) M := by
  intro hs
  exact (mem_survivors.1 hs).2 x hx (by rw [hh, hxw]; exact (sel_beats_hear_iff hρ).2 hp)

def sig (q u v : ℚ) : ℚ × ℚ :=
  (3 + u * (3 * q - 2) / 2 + v * (1 - 3 * q) / 2, 3 + u * (2 * q - 1) / 4 + v * (1 - 2 * q) / 4)

def box : Set (ℚ × ℚ) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}

def sigSurvivors (q : ℚ) : Set (ℚ × ℚ) :=
  {x | x ∈ box ∧ ∀ y ∈ box, ¬ GLbeats (sig q y.1 y.2) (sig q x.1 x.2)}

theorem sig_audit_13_20 : sig (13 / 20) 1 0 = (119 / 40, 123 / 40) := by
  unfold sig; norm_num

theorem sig_audit_3_4 : sig (3 / 4) 1 0 = (25 / 8, 25 / 8) := by
  unfold sig; norm_num

theorem sig_zero (q : ℚ) : sig q 0 0 = hear := by unfold sig hear; norm_num

theorem audit_13_20_split : ¬ GLbeats (sig (13 / 20) 1 0) hear ∧ ¬ GLbeats hear (sig (13 / 20) 1 0) := by
  rw [sig_audit_13_20]; unfold GLbeats GLge hear; norm_num

theorem audit_3_4_beats : GLbeats (sig (3 / 4) 1 0) hear := by
  rw [sig_audit_3_4]; unfold GLbeats GLge hear; norm_num

theorem sig_survivors_low {q : ℚ} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 5 / 8) : sigSurvivors q = {(0, 0)} := by
  ext ⟨u, v⟩
  simp only [sigSurvivors, box, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hu0, hu1, hv0, hv1⟩, hnb⟩
    by_contra hne
    have hpos : 0 < u * (2 - 3 * q) + v * (3 * q - 1) := by
      rcases not_and_or.1 hne with hu | hv
      · have : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        nlinarith
      · have : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
        nlinarith
    apply hnb (0, 0) ⟨le_refl _, zero_le_one, le_refl _, zero_le_one⟩
    simp only [sig]
    have hsum : u * (8 * q - 5) + v * (3 - 8 * q) ≤ 0 := by nlinarith
    have hm : min (3 + u * (3 * q - 2) / 2 + v * (1 - 3 * q) / 2) (3 + u * (2 * q - 1) / 4 + v * (1 - 2 * q) / 4)
        < min (3 + 0 * (3 * q - 2) / 2 + 0 * (1 - 3 * q) / 2) (3 + 0 * (2 * q - 1) / 4 + 0 * (1 - 2 * q) / 4) := by
      simp only [zero_mul, zero_div, add_zero, min_self]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨⟨hm.le, by linarith⟩, Or.inl hm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨le_refl _, zero_le_one, le_refl _, zero_le_one⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu0, -, hv0, -⟩ hb
    simp only [sig, zero_mul, zero_div, add_zero] at hb
    obtain ⟨⟨hm, -⟩, hst⟩ := hb
    simp only [min_self, le_min_iff] at hm
    have h1 : u' * (2 - 3 * q) + v' * (3 * q - 1) ≤ 0 := by linarith [hm.1]
    have hu : u' * (2 - 3 * q) = 0 := by nlinarith
    have hv : v' * (3 * q - 1) = 0 := by nlinarith
    have hu' : u' = 0 := by
      rcases mul_eq_zero.1 hu with h | h
      · exact h
      · linarith
    have hv' : v' = 0 := by
      rcases mul_eq_zero.1 hv with h | h
      · exact h
      · linarith
    subst hu' hv'
    simp only [zero_mul, zero_div, add_zero, min_self] at hst
    rcases hst with h | h <;> exact lt_irrefl _ h

theorem sig_survivors_mid {q : ℚ} (hq1 : 5 / 8 < q) (hq2 : q < 2 / 3) :
    sigSurvivors q = {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = 0} := by
  ext ⟨u, v⟩
  simp only [sigSurvivors, box, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hu0, hu1, hv0, hv1⟩, hnb⟩
    refine ⟨hu0, hu1, ?_⟩
    by_contra hv
    have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
    apply hnb (u, 0) ⟨hu0, hu1, le_refl _, zero_le_one⟩
    apply GLbeats_of_pareto <;> simp only [sig] <;> nlinarith
  · rintro ⟨hu0, hu1, rfl⟩
    refine ⟨⟨hu0, hu1, le_refl _, zero_le_one⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu0', hu1', hv0', -⟩ hb
    simp only [sig, zero_mul, zero_div, add_zero] at hb
    obtain ⟨⟨hm, hs⟩, hst⟩ := hb

    have hmin : min (3 + u * (3 * q - 2) / 2) (3 + u * (2 * q - 1) / 4) = 3 + u * (3 * q - 2) / 2 :=
      min_eq_left (by nlinarith)
    rw [hmin] at hm hst
    have hm1 : 3 + u * (3 * q - 2) / 2 ≤ 3 + u' * (3 * q - 2) / 2 + v' * (1 - 3 * q) / 2 :=
      hm.trans (min_le_left _ _)

    have hle : u' ≤ u := by nlinarith
    have hge : u ≤ u' := by nlinarith
    have heq : u' = u := le_antisymm hle hge
    subst heq
    have hv' : v' = 0 := by nlinarith
    subst hv'
    simp only [zero_mul, zero_div, add_zero] at hst
    rcases hst with h | h
    · exact lt_irrefl _ (lt_of_lt_of_le h (min_le_left _ _))
    · exact lt_irrefl _ h

theorem sig_survivors_high {q : ℚ} (hq1 : 2 / 3 ≤ q) : sigSurvivors q = {(1, 0)} := by
  have key : ∀ u v : ℚ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → (u, v) ≠ (1, 0) →
      GLbeats (sig q 1 0) (sig q u v) := by
    intro u v hu0 hu1 hv0 hv1 hne
    have hpos : 0 < (1 - u) + v := by
      rcases lt_or_eq_of_le hu1 with h | h
      · linarith
      · subst h
        have : v ≠ 0 := fun hv => hne (by rw [hv])
        have := lt_of_le_of_ne hv0 (Ne.symm this)
        linarith
    apply GLbeats_of_pareto <;> simp only [sig] <;> nlinarith
  ext ⟨u, v⟩
  simp only [sigSurvivors, box, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hu0, hu1, hv0, hv1⟩, hnb⟩
    by_contra hne
    exact hnb (1, 0) ⟨zero_le_one, le_refl _, le_refl _, zero_le_one⟩ (key u v hu0 hu1 hv0 hv1 hne)
  · intro h
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨zero_le_one, le_refl _, le_refl _, zero_le_one⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu0, hu1, hv0, hv1⟩ hb
    by_cases hne : (u', v') = (1, 0)
    · rw [Prod.mk.injEq] at hne
      obtain ⟨rfl, rfl⟩ := hne
      exact GLbeats_irrefl _ hb
    · exact GLbeats_asymm (key u' v' hu0 hu1 hv0 hv1 hne) hb

inductive Law5 | H | D | X | Y | Z
  deriving DecidableEq, Repr

open Law5

def wel : Law5 → ℤ × ℤ
  | H => (2, 6) | D => (1, 3) | X => (3, 4) | Y => (2, 7) | Z => (4, 5)

def negSuf : Law5 → ℤ × ℤ
  | H => (-1, -1) | D => (0, 0) | X => (-2, -2) | Y => (-3, -3) | Z => (-1, -1)

def hearing : Law5 → Bool
  | H => true | D => false | X => false | Y => true | Z => true

def cbeats (a b : Law5) : Prop := GLbeats (wel a) (wel b)

instance : DecidableRel cbeats := fun a b => inferInstanceAs (Decidable (GLbeats (wel a) (wel b)))

def surv (M : Finset Law5) : Finset Law5 := survivors cbeats M

def sufPass (J : Finset Law5) (l : Law5) : Prop :=
  ∀ l' ∈ J, GLbeats (negSuf l') (negSuf l) → GLge (wel l) (wel l')

instance (J : Finset Law5) : DecidablePred (sufPass J) := fun l =>
  inferInstanceAs (Decidable (∀ l' ∈ J, GLbeats (negSuf l') (negSuf l) → GLge (wel l) (wel l')))

def permitted (M : Finset Law5) : Finset Law5 :=
  (surv M).filter (fun l => sufPass (surv M) l ∨ ∀ b ∈ surv M, ¬ sufPass (surv M) b)

theorem permitted_eq_undom (M : Finset Law5) {rest : List (Law5 → Prop)}
    (h : ∀ P ∈ rest, ∀ a ∈ (surv M : Set Law5), ∀ b ∈ (surv M : Set Law5), (P a ↔ P b)) :
    ((permitted M : Finset Law5) : Set Law5) =
      MinCascade.undom (sufPass (surv M) :: rest) (surv M : Set Law5) := by
  rw [undom_cons_of_const h]
  ext a
  simp [permitted]

def menu (S : Finset Law5) : Finset Law5 := {H, D} ∪ S

def optional : Finset Law5 := {X, Y, Z}

theorem hearing_required_iff :
    ∀ S ∈ optional.powerset,
      ((∀ l ∈ permitted (menu S), hearing l = true) ↔ ¬ (X ∈ S ∧ Y ∈ S ∧ Z ∉ S)) := by
  decide

theorem permitted_XY : permitted (menu {X, Y}) = {X} := by decide

theorem survivors_XY : surv (menu {X, Y}) = {X, Y} := by decide

theorem survivor_sets_card : (optional.powerset.image (fun S => surv (menu S))).card = 5 := by decide

end DiscoverDemo

end Lex
