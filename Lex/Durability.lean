import Lex.Axioms
import Lex.Synthesis
import Lex.CommonOrderMix

noncomputable section

open Classical Finset

namespace Lex

namespace Durability

open Synthesis (WeakAll FailsAgainst)

abbrev Variant := ℝ × ℝ

def InSq (v : Variant) : Prop := 0 ≤ v.1 ∧ v.1 ≤ 3 ∧ 0 ≤ v.2 ∧ v.2 ≤ 3

def gain (v : Variant) : ℝ := v.1 - v.2

inductive Law
  | A | B | U | V | Y
  | X (v : Variant)

def welfare : Law → Fin 3 → ℝ
  | .A => ![0, 4, 7]
  | .B => ![0, 1, 12]
  | .U => ![1, 2, 9]
  | .V => ![1, 4, 4]
  | .Y => ![1, 4, 6]
  | .X v => ![1, 3, 8 + v.1 - v.2]

def loss : Law → ℝ
  | .A => 0
  | .B => 2
  | .U => 1
  | .V => 1
  | .Y => 3
  | .X v => 3 - v.1

def sprof (l : Law) : Fin 3 → ℝ := ![0, 0, loss l]

def g (l : Law) : ℝ := min (welfare l 0) (min (welfare l 1) (welfare l 2))

def one : Fin 3 → ℝ := fun _ => 1

def menu (T : Finset Variant) : Set Law :=
  {l | l = .A ∨ l = .B ∨ l = .U ∨ l = .V ∨ l = .Y ∨ ∃ v ∈ T, l = .X v}

def J (T : Finset Variant) : Set Law :=
  {l | l ∈ menu T ∧ ∀ l' ∈ menu T, ¬ Synthesis.Beats one (welfare l') (welfare l)}

def Suff (T : Finset Variant) (l : Law) : Prop :=
  ∀ l' ∈ J T, ¬ FailsAgainst one (welfare l) (welfare l') (sprof l) (sprof l')

def tests (T : Finset Variant) (h : ℝ) : List (Law → Prop) :=
  [Suff T, fun _ => True, fun _ => True, fun l => h ≤ g l]

def P (T : Finset Variant) (h : ℝ) : Set Law := MinCascade.undom (tests T h) (J T)

def Guaranteed (T : Finset Variant) (h : ℝ) : Prop := ∀ l ∈ P T h, h ≤ g l

def W (T : Finset Variant) (h : ℝ) : EReal := ⨅ l ∈ P T h, (g l : EReal)

def IsBestGain (T : Finset Variant) (d : ℝ) : Prop := (∃ v ∈ T, gain v = d) ∧ ∀ v ∈ T, gain v ≤ d

def Portfolio (T : Finset Variant) : Prop := (∀ v ∈ T, InSq v) ∧ ((0 : ℝ), (0 : ℝ)) ∈ T

def Ok : Law → Prop
  | .X v => InSq v
  | _ => True

def Wk (l l' : Law) : Prop :=
  welfare l' 0 ≤ welfare l 0 ∧ welfare l' 0 + welfare l' 1 ≤ welfare l 0 + welfare l 1 ∧
    welfare l' 0 + welfare l' 1 + welfare l' 2 ≤ welfare l 0 + welfare l 1 + welfare l 2

def rk : Fin 3 → ℝ := fun i => ((i : ℕ) : ℝ)

theorem up_of_ok {l : Law} (hl : Ok l) : welfare l 0 ≤ welfare l 1 ∧ welfare l 1 ≤ welfare l 2 := by
  cases l with
  | X v =>
    obtain ⟨_, _, _, h4⟩ := hl
    simp only [welfare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    constructor <;> linarith
  | _ => constructor <;> norm_num [welfare]

theorem sorted_of_up {a : Fin 3 → ℝ} (h : a 0 ≤ a 1 ∧ a 1 ≤ a 2) : CommonOrderMix.Sorted rk univ a := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;> simp [rk] at hij ⊢ <;> linarith [h.1, h.2]

theorem pre_vals (a : Fin 3 → ℝ) :
    CommonOrderMix.pre rk univ one a 0 = a 0 ∧ CommonOrderMix.pre rk univ one a 1 = a 0 + a 1 ∧
      CommonOrderMix.pre rk univ one a 2 = a 0 + a 1 + a 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [CommonOrderMix.pre, CommonOrderMix.below, rk, one, Finset.sum_filter, Fin.sum_univ_three]

theorem weakAll_iff {a b : Fin 3 → ℝ} (ha : a 0 ≤ a 1 ∧ a 1 ≤ a 2) (hb : b 0 ≤ b 1 ∧ b 1 ≤ b 2) :
    WeakAll one a b ↔ b 0 ≤ a 0 ∧ b 0 + b 1 ≤ a 0 + a 1 ∧ b 0 + b 1 + b 2 ≤ a 0 + a 1 + a 2 := by
  have key := CommonOrderMix.chooser_le_iff_prefix (r := rk) (I := univ) (w := one) (a := a) (b := b)
    (fun _ _ => zero_le_one) (sorted_of_up ha) (sorted_of_up hb)
  have e : WeakAll one a b ↔ ∀ φ, Chooser φ → ∑ i ∈ univ, one i * φ (b i) ≤ ∑ i ∈ univ, one i * φ (a i) :=
    Iff.rfl
  rw [e, key]
  obtain ⟨a0, a1, a2⟩ := pre_vals a
  obtain ⟨b0, b1, b2⟩ := pre_vals b
  constructor
  · intro h
    have h0 := h 0 (mem_univ _)
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    rw [a0, b0] at h0; rw [a1, b1] at h1; rw [a2, b2] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ j _
    fin_cases j
    · show CommonOrderMix.pre rk univ one b 0 ≤ CommonOrderMix.pre rk univ one a 0
      rw [a0, b0]; exact h0
    · show CommonOrderMix.pre rk univ one b 1 ≤ CommonOrderMix.pre rk univ one a 1
      rw [a1, b1]; exact h1
    · show CommonOrderMix.pre rk univ one b 2 ≤ CommonOrderMix.pre rk univ one a 2
      rw [a2, b2]; exact h2

theorem beats_iff_weak {a b : Fin 3 → ℝ} : Synthesis.Beats one a b ↔ WeakAll one a b ∧ ¬ WeakAll one b a := by
  constructor
  · rintro ⟨h, u, hu, hlt⟩
    exact ⟨h, fun H => absurd (H u hu) (not_le.2 hlt)⟩
  · rintro ⟨h, hn⟩
    simp only [WeakAll, not_forall, not_le] at hn
    obtain ⟨u, hu, hlt⟩ := hn
    exact ⟨h, u, hu, hlt⟩

theorem weak_law {l l' : Law} (hl : Ok l) (hl' : Ok l') : WeakAll one (welfare l) (welfare l') ↔ Wk l l' :=
  weakAll_iff (up_of_ok hl) (up_of_ok hl')

theorem beats_law {l l' : Law} (hl : Ok l) (hl' : Ok l') :
    Synthesis.Beats one (welfare l) (welfare l') ↔ Wk l l' ∧ ¬ Wk l' l := by
  rw [beats_iff_weak, weak_law hl hl', weak_law hl' hl]

theorem sbeats_iff (L L' : ℝ) :
    Synthesis.Beats one (fun i => - (![0, 0, L'] : Fin 3 → ℝ) i) (fun i => - (![0, 0, L] : Fin 3 → ℝ) i) ↔ L' < L := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine Synthesis.not_beats_of_le (fun _ => zero_le_one) (fun i => ?_) h
    fin_cases i <;> simp; linarith
  · intro h
    refine Synthesis.beats_of_le (fun _ => zero_le_one) (fun i => ?_) ?_
    · fin_cases i <;> simp; linarith
    · simp [Synthesis.val, one, Fin.sum_univ_three]; linarith

theorem fails_iff (l l' : Law) (hl : Ok l) (hl' : Ok l') :
    FailsAgainst one (welfare l) (welfare l') (sprof l) (sprof l') ↔ loss l' < loss l ∧ ¬ Wk l l' := by
  unfold FailsAgainst sprof
  rw [sbeats_iff, weak_law hl hl']

theorem ok_of_mem {T : Finset Variant} (hsq : ∀ v ∈ T, InSq v) {l : Law} (hl : l ∈ menu T) : Ok l := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact hsq v hv

theorem okY : Ok .Y := trivial
theorem okB : Ok .B := trivial

theorem mem_menu_X {T : Finset Variant} {v : Variant} (hv : v ∈ T) : Law.X v ∈ menu T :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))))

theorem mem_menu_B (T : Finset Variant) : Law.B ∈ menu T := Or.inr (Or.inl rfl)
theorem mem_menu_Y (T : Finset Variant) : Law.Y ∈ menu T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

def p1 : Law → ℝ
  | .A => 0
  | .B => 0
  | .U => 1
  | .V => 1
  | .Y => 1
  | .X _ => 1

def p2 : Law → ℝ
  | .A => 4
  | .B => 1
  | .U => 3
  | .V => 5
  | .Y => 5
  | .X _ => 4

def p3 : Law → ℝ
  | .A => 11
  | .B => 13
  | .U => 12
  | .V => 9
  | .Y => 11
  | .X v => 12 + v.1 - v.2

theorem Wk_iff (l l' : Law) : Wk l l' ↔ p1 l' ≤ p1 l ∧ p2 l' ≤ p2 l ∧ p3 l' ≤ p3 l := by
  cases l <;> cases l' <;>
    simp only [Wk, welfare, p1, p2, p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem beats_p {l l' : Law} (hl : Ok l) (hl' : Ok l') :
    Synthesis.Beats one (welfare l) (welfare l') ↔
      (p1 l' ≤ p1 l ∧ p2 l' ≤ p2 l ∧ p3 l' ≤ p3 l) ∧ ¬ (p1 l ≤ p1 l' ∧ p2 l ≤ p2 l' ∧ p3 l ≤ p3 l') := by
  rw [beats_law hl hl', Wk_iff, Wk_iff]

theorem weak_p {l l' : Law} (hl : Ok l) (hl' : Ok l') :
    WeakAll one (welfare l) (welfare l') ↔ p1 l' ≤ p1 l ∧ p2 l' ≤ p2 l ∧ p3 l' ≤ p3 l := by
  rw [weak_law hl hl', Wk_iff]

set_option hygiene false in

macro "close_beats" : tactic => `(tactic| (simp only [p1, p2, p3]; refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> first
  | (rintro ⟨h1, h2, h3⟩; (try norm_num at h1 h2 h3) <;> linarith)
  | ((try norm_num) <;> linarith)))

set_option hygiene false in

macro "refute_beats" : tactic => `(tactic| (simp only [p1, p2, p3] at hb; rcases hb with ⟨⟨h1, h2, h3⟩, hn⟩; first
  | (norm_num at h1 h2 h3; done)
  | (norm_num at h1 h2 h3 <;> linarith)
  | (exact hn ⟨(by norm_num), (by norm_num), (by linarith)⟩)
  | (exact hn ⟨(by linarith), (by linarith), (by linarith)⟩)))

theorem ok_X {v : Variant} (h : InSq v) : Ok (.X v) := h

section Justified

variable {T : Finset Variant} {d : ℝ}

theorem d_nonneg (hT : Portfolio T) (hd : IsBestGain T d) : 0 ≤ d := by
  have := hd.2 _ hT.2
  simp [gain] at this
  linarith

theorem mem_J_iff (hT : Portfolio T) (hd : IsBestGain T d) (l : Law) :
    l ∈ J T ↔ l = .Y ∨ (∃ v ∈ T, gain v = d ∧ l = .X v) ∨ (l = .B ∧ d < 1) := by
  have hd0 := d_nonneg hT hd
  obtain ⟨w, hwT, hwd⟩ := hd.1
  have hw := hT.1 w hwT
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have hwd' : w.1 - w.2 = d := hwd
  constructor
  · rintro ⟨hl, hnb⟩
    rcases hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩
    · exfalso
      apply hnb .Y (mem_menu_Y T)
      rw [beats_p (l := .Y) (l' := .A) trivial trivial]
      close_beats
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      by_contra hc
      push Not at hc
      apply hnb (.X w) (mem_menu_X hwT)
      rw [beats_p (l := .X w) (l' := .B) (ok_X (hT.1 w hwT)) trivial]
      close_beats
    · exfalso
      apply hnb (.X w) (mem_menu_X hwT)
      rw [beats_p (l := .X w) (l' := .U) (ok_X (hT.1 w hwT)) trivial]
      close_beats
    · exfalso
      apply hnb .Y (mem_menu_Y T)
      rw [beats_p (l := .Y) (l' := .V) trivial trivial]
      close_beats
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨v, hv, ?_, rfl⟩)
      have hvd := hd.2 v hv
      by_contra hne
      have hlt : gain v < d := lt_of_le_of_ne hvd hne
      simp only [gain] at hlt
      apply hnb (.X w) (mem_menu_X hwT)
      rw [beats_p (l := .X w) (l' := .X v) (ok_X (hT.1 w hwT)) (ok_X (hT.1 v hv))]
      close_beats
  · intro h
    have hmem : l ∈ menu T := by
      rcases h with rfl | ⟨v, hv, _, rfl⟩ | ⟨rfl, _⟩
      · exact mem_menu_Y T
      · exact mem_menu_X hv
      · exact mem_menu_B T
    refine ⟨hmem, fun l' hl' hb => ?_⟩
    have hok' := ok_of_mem hT.1 hl'
    have hok := ok_of_mem hT.1 hmem
    rw [beats_p hok' hok] at hb
    rcases h with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, hd1⟩
    · rcases hl' with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩
      · refute_beats
      · refute_beats
      · refute_beats
      · refute_beats
      · refute_beats
      · have := hd.2 u hu; simp only [gain] at this; refute_beats
    · have hvd' : v.1 - v.2 = d := hvd
      rcases hl' with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩
      · refute_beats
      · refute_beats
      · refute_beats
      · refute_beats
      · refute_beats
      · have := hd.2 u hu; simp only [gain] at this; refute_beats
    · rcases hl' with rfl | rfl | rfl | rfl | rfl | ⟨u, hu, rfl⟩
      · refute_beats
      · refute_beats
      · refute_beats
      · refute_beats
      · refute_beats
      · have := hd.2 u hu; simp only [gain] at this; refute_beats

end Justified

section Order

variable {T : Finset Variant} {d : ℝ}

theorem suff_iff (hT : Portfolio T) {l : Law} (hl : l ∈ menu T) :
    Suff T l ↔ ∀ l' ∈ J T, loss l' < loss l → (p1 l' ≤ p1 l ∧ p2 l' ≤ p2 l ∧ p3 l' ≤ p3 l) := by
  unfold Suff
  constructor
  · intro h l' hl' hlt
    by_contra hc
    exact h l' hl' ((fails_iff l l' (ok_of_mem hT.1 hl) (ok_of_mem hT.1 hl'.1)).2 ⟨hlt, by rwa [Wk_iff]⟩)
  · intro h l' hl' hf
    rw [fails_iff l l' (ok_of_mem hT.1 hl) (ok_of_mem hT.1 hl'.1), Wk_iff] at hf
    exact hf.2 (h l' hl' hf.1)

theorem not_suff_Y (hT : Portfolio T) (hd : IsBestGain T d) : ¬ Suff T .Y := by
  rw [suff_iff hT (mem_menu_Y T)]
  intro h
  by_cases hd1 : d < 1
  · have hB : Law.B ∈ J T := (mem_J_iff hT hd .B).2 (Or.inr (Or.inr ⟨rfl, hd1⟩))
    have := h .B hB (by norm_num [loss])
    simp only [p1, p2, p3] at this
    norm_num at this
  · push Not at hd1
    obtain ⟨w, hwT, hwd⟩ := hd.1
    have hX : Law.X w ∈ J T := (mem_J_iff hT hd _).2 (Or.inr (Or.inl ⟨w, hwT, hwd, rfl⟩))
    obtain ⟨w1, w2, w3, w4⟩ := hT.1 w hwT
    have hwd' : w.1 - w.2 = d := hwd
    have := h (.X w) hX (by simp only [loss]; linarith)
    simp only [p1, p2, p3] at this
    linarith [this.2.2]

theorem suff_X_iff (hT : Portfolio T) (hd : IsBestGain T d) {w : Variant} (hwT : w ∈ T) (hwd : gain w = d) :
    Suff T (.X w) ↔ (1 ≤ d ∨ 1 ≤ w.1) := by
  rw [suff_iff hT (mem_menu_X hwT)]
  obtain ⟨w1, w2, w3, w4⟩ := hT.1 w hwT
  have hwd' : w.1 - w.2 = d := hwd
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hB := (mem_J_iff hT hd .B).2 (Or.inr (Or.inr ⟨rfl, hc.1⟩))
    have := h .B hB (by simp only [loss]; linarith)
    simp only [p1, p2, p3] at this
    linarith [this.2.2]
  · intro hc l' hl' hlt
    rcases (mem_J_iff hT hd l').1 hl' with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, hd1⟩
    · simp only [loss] at hlt; linarith
    · have hvd' : v.1 - v.2 = d := hvd
      simp only [p1, p2, p3]
      exact ⟨le_refl _, le_refl _, by linarith⟩
    · simp only [loss] at hlt
      rcases hc with hc | hc <;> linarith

theorem suff_B_iff (hT : Portfolio T) (hd : IsBestGain T d) :
    Suff T .B ↔ ∀ v ∈ T, gain v = d → v.1 ≤ 1 := by
  rw [suff_iff hT (mem_menu_B T)]
  constructor
  · intro h v hv hvd
    by_contra hc
    push Not at hc
    have hX := (mem_J_iff hT hd _).2 (Or.inr (Or.inl ⟨v, hv, hvd, rfl⟩))
    have := h (.X v) hX (by simp only [loss]; linarith)
    simp only [p1, p2, p3] at this
    norm_num at this
  · intro h l' hl' hlt
    rcases (mem_J_iff hT hd l').1 hl' with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, _⟩
    · simp only [loss] at hlt; norm_num at hlt
    · simp only [loss] at hlt; have := h v hv hvd; linarith
    · simp only [loss] at hlt; linarith

theorem g_Y : g .Y = 1 := by norm_num [g, welfare]
theorem g_B : g .B = 0 := by norm_num [g, welfare]
theorem g_X {v : Variant} (hv : InSq v) : g (.X v) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  simp only [g, welfare, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact min_eq_left (le_min (by norm_num) (by linarith))

theorem g_nonneg_J (hT : Portfolio T) (hd : IsBestGain T d) {l : Law} (hl : l ∈ J T) : 0 ≤ g l := by
  rcases (mem_J_iff hT hd l).1 hl with rfl | ⟨v, hv, _, rfl⟩ | ⟨rfl, _⟩
  · rw [g_Y]; norm_num
  · rw [g_X (hT.1 v hv)]; norm_num
  · rw [g_B]

theorem dom_iff (T : Finset Variant) (hh : ℝ) (a b : Law) :
    MinCascade.Dom (tests T hh) a b ↔
      (Suff T a → Suff T b) ∧ (hh ≤ g a → hh ≤ g b) ∧
        ((Suff T b ∧ ¬ Suff T a) ∨ (hh ≤ g b ∧ ¬ hh ≤ g a)) := by
  unfold MinCascade.Dom tests
  constructor
  · rintro ⟨hall, Q, hQ, hQb, hQa⟩
    refine ⟨hall _ (by simp), hall (fun l => hh ≤ g l) (by simp), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hQb, hQa⟩
    · exact absurd trivial hQa
    · exact absurd trivial hQa
    · exact Or.inr ⟨hQb, hQa⟩
  · rintro ⟨hs, hf, hx⟩
    refine ⟨fun Q hQ => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · exact hs
      · exact fun _ => trivial
      · exact fun _ => trivial
      · exact hf
    · rcases hx with hx | hx
      · exact ⟨Suff T, by simp, hx⟩
      · exact ⟨fun l => hh ≤ g l, by simp, hx⟩

theorem X_mem_P (hT : Portfolio T) (hd : IsBestGain T d) {w : Variant} (hwT : w ∈ T) (hwd : gain w = d)
    (hw1 : 1 ≤ w.1) : Law.X w ∈ P T 1 := by
  refine ⟨(mem_J_iff hT hd _).2 (Or.inr (Or.inl ⟨w, hwT, hwd, rfl⟩)), fun b _ hdom => ?_⟩
  rw [dom_iff] at hdom
  have hS := (suff_X_iff hT hd hwT hwd).2 (Or.inr hw1)
  have hg : (1 : ℝ) ≤ g (.X w) := (g_X (hT.1 w hwT)).ge
  rcases hdom.2.2 with h | h
  · exact h.2 hS
  · exact h.2 hg

theorem B_mem_P (hT : Portfolio T) (hd : IsBestGain T d) (hc : ∀ v ∈ T, gain v = d → v.1 < 1) :
    Law.B ∈ P T 1 := by
  obtain ⟨w, hwT, hwd⟩ := hd.1
  obtain ⟨w1, w2, w3, w4⟩ := hT.1 w hwT
  have hwd' : w.1 - w.2 = d := hwd
  have hd1 : d < 1 := by have := hc w hwT hwd; linarith
  have hSB : Suff T .B := (suff_B_iff hT hd).2 fun v hv hvd => (hc v hv hvd).le
  refine ⟨(mem_J_iff hT hd .B).2 (Or.inr (Or.inr ⟨rfl, hd1⟩)), fun b hb hdom => ?_⟩
  rw [dom_iff] at hdom
  rcases (mem_J_iff hT hd b).1 hb with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, _⟩
  · exact not_suff_Y hT hd (hdom.1 hSB)
  · rcases (suff_X_iff hT hd hv hvd).1 (hdom.1 hSB) with h | h
    · linarith
    · linarith [hc v hv hvd]
  · rcases hdom.2.2 with h | h
    · exact h.2 h.1
    · exact h.2 h.1

theorem guaranteed_iff (hT : Portfolio T) (hd : IsBestGain T d) :
    Guaranteed T 1 ↔ ∃ v ∈ T, gain v = d ∧ 1 ≤ v.1 := by
  constructor
  · intro hG
    by_contra hc
    push Not at hc
    have := hG .B (B_mem_P hT hd hc)
    rw [g_B] at this
    norm_num at this
  · rintro ⟨w, hwT, hwd, hw1⟩ l hl
    rcases (mem_J_iff hT hd l).1 hl.1 with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, hd1⟩
    · exact g_Y.ge
    · exact (g_X (hT.1 v hv)).ge
    · exfalso
      apply hl.2 (.X w) (X_mem_P hT hd hwT hwd hw1).1
      rw [dom_iff]
      have hS := (suff_X_iff hT hd hwT hwd).2 (Or.inr hw1)
      refine ⟨fun _ => hS, fun _ => (g_X (hT.1 w hwT)).ge, Or.inr ⟨(g_X (hT.1 w hwT)).ge, ?_⟩⟩
      rw [g_B]
      norm_num

theorem guaranteed_iff_r (hT : Portfolio T) (hd : IsBestGain T d) (hne : (T.filter fun v => gain v = d).Nonempty) :
    Guaranteed T 1 ↔ 1 ≤ (T.filter fun v => gain v = d).sup' hne Prod.fst := by
  rw [guaranteed_iff hT hd, Finset.le_sup'_iff]
  simp only [Finset.mem_filter, and_assoc]

theorem P_nonempty (hT : Portfolio T) (hd : IsBestGain T d) : (P T 1).Nonempty := by
  by_cases hc : ∃ v ∈ T, gain v = d ∧ 1 ≤ v.1
  · obtain ⟨w, hwT, hwd, hw1⟩ := hc
    exact ⟨_, X_mem_P hT hd hwT hwd hw1⟩
  · push Not at hc
    exact ⟨_, B_mem_P hT hd hc⟩

theorem W_eq (hT : Portfolio T) (hd : IsBestGain T d) :
    W T 1 = if ∃ v ∈ T, gain v = d ∧ 1 ≤ v.1 then 1 else 0 := by
  unfold W
  split_ifs with hc
  · obtain ⟨w, hwT, hwd, hw1⟩ := hc
    apply le_antisymm
    · have := iInf₂_le (f := fun l (_ : l ∈ P T 1) => (g l : EReal)) (.X w) (X_mem_P hT hd hwT hwd hw1)
      simpa [g_X (hT.1 w hwT)] using this
    · refine le_iInf₂ fun l hl => ?_
      have := (guaranteed_iff hT hd).2 ⟨w, hwT, hwd, hw1⟩ l hl
      exact_mod_cast this
  · push Not at hc
    apply le_antisymm
    · have := iInf₂_le (f := fun l (_ : l ∈ P T 1) => (g l : EReal)) .B (B_mem_P hT hd hc)
      simpa [g_B] using this
    · refine le_iInf₂ fun l hl => ?_
      have := g_nonneg_J hT hd hl.1
      exact_mod_cast this

theorem W_attained (hT : Portfolio T) (hd : IsBestGain T d) : ∃ l ∈ P T 1, (g l : EReal) = W T 1 := by
  rw [W_eq hT hd]
  split_ifs with hc
  · obtain ⟨w, hwT, hwd, hw1⟩ := hc
    exact ⟨_, X_mem_P hT hd hwT hwd hw1, by rw [g_X (hT.1 w hwT)]; rfl⟩
  · push Not at hc
    exact ⟨_, B_mem_P hT hd hc, by rw [g_B]; rfl⟩

end Order

theorem exists_best (T : Finset Variant) (hne : T.Nonempty) : ∃ d, IsBestGain T d := by
  obtain ⟨w, hw, hmax⟩ := T.exists_max_image gain hne
  exact ⟨gain w, ⟨w, hw, rfl⟩, hmax⟩

theorem W_eq_G {T : Finset Variant} (hT : Portfolio T) : W T 1 = if Guaranteed T 1 then 1 else 0 := by
  obtain ⟨d, hd⟩ := exists_best T ⟨_, hT.2⟩
  by_cases hc : ∃ v ∈ T, gain v = d ∧ 1 ≤ v.1
  · rw [W_eq hT hd, ite_eq_left hc, ite_eq_left ((guaranteed_iff hT hd).2 hc)]
  · rw [W_eq hT hd, ite_eq_right hc, ite_eq_right (fun h => hc ((guaranteed_iff hT hd).1 h))]

theorem inSq_zero : InSq ((0 : ℝ), (0 : ℝ)) := ⟨le_refl _, by norm_num, le_refl _, by norm_num⟩

theorem portfolio_pair {v : Variant} (hv : InSq v) : Portfolio {((0 : ℝ), (0 : ℝ)), v} := by
  refine ⟨fun u hu => ?_, by simp⟩
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact inSq_zero
  · rw [Finset.mem_singleton] at hu; rw [hu]; exact hv

theorem best_pair (v : Variant) : IsBestGain {((0 : ℝ), (0 : ℝ)), v} (max 0 (gain v)) := by
  refine ⟨?_, fun u hu => ?_⟩
  · rcases le_total 0 (gain v) with h | h
    · exact ⟨v, by simp, (max_eq_right h).symm⟩
    · exact ⟨((0 : ℝ), (0 : ℝ)), by simp, by rw [max_eq_left h]; simp [gain]⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · simp [gain]
    · rw [Finset.mem_singleton] at hu; rw [hu]; exact le_max_right _ _

theorem single_iff {v : Variant} (hv : InSq v) :
    Guaranteed {((0 : ℝ), (0 : ℝ)), v} 1 ↔ 1 ≤ v.1 ∧ v.2 ≤ v.1 := by
  rw [guaranteed_iff (portfolio_pair hv) (best_pair v)]
  constructor
  · rintro ⟨u, hu, hud, hu1⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · norm_num at hu1
    · rw [Finset.mem_singleton] at hu
      subst hu
      refine ⟨hu1, ?_⟩
      have := le_max_left 0 (gain u)
      rw [← hud] at this
      simp only [gain] at this
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨v, by simp, ?_, h1⟩
    rw [max_eq_right]
    simp only [gain]
    linarith

theorem row_none : W {((0 : ℝ), (0 : ℝ))} 1 = 0 := by
  have hT : Portfolio {((0 : ℝ), (0 : ℝ))} := ⟨fun v hv => by rw [Finset.mem_singleton.1 hv]; exact inSq_zero, by simp⟩
  have hd : IsBestGain {((0 : ℝ), (0 : ℝ))} 0 :=
    ⟨⟨_, Finset.mem_singleton_self _, by simp [gain]⟩, fun v hv => by rw [Finset.mem_singleton.1 hv]; simp [gain]⟩
  rw [W_eq hT hd, ite_eq_right]
  rintro ⟨v, hv, -, h1⟩
  rw [Finset.mem_singleton.1 hv] at h1
  norm_num at h1

theorem row_one : W {((0 : ℝ), (0 : ℝ)), (1, 1)} 1 = 1 := by
  have hv : InSq ((1 : ℝ), (1 : ℝ)) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [W_eq_G (portfolio_pair hv), ite_eq_left ((single_iff hv).2 ⟨le_refl _, le_refl _⟩)]

def T3 : Finset Variant := {((0 : ℝ), (0 : ℝ)), (1, 1), (3/4, 1/4)}
def T4 : Finset Variant := {((0 : ℝ), (0 : ℝ)), (1, 1), (3/4, 1/4), (2, 1)}

theorem row_two : W T3 1 = 0 := by
  have hT : Portfolio T3 := by
    refine ⟨fun v hv => ?_, by simp [T3]⟩
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hd : IsBestGain T3 (1/2) := by
    refine ⟨⟨(3/4, 1/4), by simp [T3], by norm_num [gain]⟩, fun v hv => ?_⟩
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num [gain]
  rw [W_eq hT hd, ite_eq_right]
  rintro ⟨v, hv, hvd, h1⟩
  simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> first | (norm_num [gain] at hvd; done) | (norm_num at h1)

theorem row_three : W T4 1 = 1 := by
  have hT : Portfolio T4 := by
    refine ⟨fun v hv => ?_, by simp [T4]⟩
    simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hd : IsBestGain T4 1 := by
    refine ⟨⟨(2, 1), by simp [T4], by norm_num [gain]⟩, fun v hv => ?_⟩
    simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num [gain]
  rw [W_eq hT hd, ite_eq_left ⟨(2, 1), by simp [T4], by norm_num [gain], by norm_num⟩]

def AdmSq : Set (Finset Variant) := {E | ∀ v ∈ E, InSq v}

def Wdur (T : Finset Variant) (Adm : Set (Finset Variant)) (h : ℝ) : EReal := ⨅ E ∈ Adm, W (T ∪ E) h

theorem portfolio_union {T E : Finset Variant} (hT : Portfolio T) (hE : ∀ v ∈ E, InSq v) : Portfolio (T ∪ E) :=
  ⟨fun v hv => (Finset.mem_union.1 hv).elim (hT.1 v) (hE v), Finset.mem_union_left _ hT.2⟩

theorem empty_adm : (∅ : Finset Variant) ∈ AdmSq := fun v hv => absurd hv (Finset.notMem_empty v)

theorem rival_adm {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : ({((1 + d) / 2, (0 : ℝ))} : Finset Variant) ∈ AdmSq := by
  intro v hv
  rw [Finset.mem_singleton.1 hv]
  exact ⟨by linarith, by linarith, le_refl _, by norm_num⟩

theorem rival_breaks {T : Finset Variant} {d : ℝ} (hT : Portfolio T) (hd : IsBestGain T d) (hd1 : d < 1) :
    ¬ Guaranteed (T ∪ {((1 + d) / 2, (0 : ℝ))}) 1 := by
  have hd0 := d_nonneg hT hd
  have hU := portfolio_union hT (rival_adm hd0 hd1)
  have hd' : IsBestGain (T ∪ {((1 + d) / 2, (0 : ℝ))}) ((1 + d) / 2) := by
    refine ⟨⟨((1 + d) / 2, 0), by simp, by simp [gain]⟩, fun v hv => ?_⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · have := hd.2 v hv; linarith
    · rw [Finset.mem_singleton.1 hv]; simp [gain]
  rw [guaranteed_iff hU hd']
  rintro ⟨u, hu, hud, hu1⟩
  rcases Finset.mem_union.1 hu with hu | hu
  · have := hd.2 u hu; linarith
  · rw [Finset.mem_singleton.1 hu] at hu1
    simp only at hu1
    linarith

theorem durable_iff {T : Finset Variant} {d : ℝ} (hT : Portfolio T) (hd : IsBestGain T d) :
    (∀ E ∈ AdmSq, Guaranteed (T ∪ E) 1) ↔ 1 ≤ d := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact rival_breaks hT hd hc (h _ (rival_adm (d_nonneg hT hd) hc))
  · intro hd1 E hE
    have hU := portfolio_union hT hE
    obtain ⟨d', hd'⟩ := exists_best (T ∪ E) ⟨_, hU.2⟩
    rw [guaranteed_iff hU hd']
    obtain ⟨w, hwT, hwd⟩ := hd'.1
    refine ⟨w, hwT, hwd, ?_⟩
    obtain ⟨v, hvT, hvd⟩ := hd.1
    have h1 := hd'.2 v (Finset.mem_union_left _ hvT)
    obtain ⟨_, _, w3, _⟩ := hU.1 w hwT
    simp only [gain] at hwd h1 hvd
    linarith

theorem Wdur_eq {T : Finset Variant} {d : ℝ} (hT : Portfolio T) (hd : IsBestGain T d) :
    Wdur T AdmSq 1 = if 1 ≤ d then 1 else 0 := by
  unfold Wdur
  split_ifs with hc
  · have hall := (durable_iff hT hd).2 hc
    apply le_antisymm
    · have := iInf₂_le (f := fun E (_ : E ∈ AdmSq) => W (T ∪ E) 1) ∅ empty_adm
      rw [W_eq_G (portfolio_union hT empty_adm), ite_eq_left (hall _ empty_adm)] at this
      exact this
    · refine le_iInf₂ fun E hE => ?_
      rw [W_eq_G (portfolio_union hT hE), ite_eq_left (hall E hE)]
  · push Not at hc
    have hR := rival_adm (d_nonneg hT hd) hc
    apply le_antisymm
    · have := iInf₂_le (f := fun E (_ : E ∈ AdmSq) => W (T ∪ E) 1) _ hR
      rw [W_eq_G (portfolio_union hT hR), ite_eq_right (rival_breaks hT hd hc)] at this
      exact this
    · refine le_iInf₂ fun E hE => ?_
      rw [W_eq_G (portfolio_union hT hE)]
      split_ifs <;> norm_num

theorem Wdur_attained {T : Finset Variant} {d : ℝ} (hT : Portfolio T) (hd : IsBestGain T d) :
    ∃ E ∈ AdmSq, W (T ∪ E) 1 = Wdur T AdmSq 1 := by
  rw [Wdur_eq hT hd]
  split_ifs with hc
  · exact ⟨∅, empty_adm, by rw [W_eq_G (portfolio_union hT empty_adm),
      ite_eq_left ((durable_iff hT hd).2 hc _ empty_adm)]⟩
  · push Not at hc
    exact ⟨_, rival_adm (d_nonneg hT hd) hc, by
      rw [W_eq_G (portfolio_union hT (rival_adm (d_nonneg hT hd) hc)), ite_eq_right (rival_breaks hT hd hc)]⟩

def Tech (η b : ℝ) (v : Variant) : Prop := InSq v ∧ v.1 ≤ η * v.2 ∧ v.2 ≤ b

def AdmTech (η b : ℝ) : Set (Finset Variant) := {E | ∀ v ∈ E, Tech η b v}

theorem cost_now {η b : ℝ} (hη : 0 < η) {v : Variant} (hv : Tech η b v)
    (hG : Guaranteed {((0 : ℝ), (0 : ℝ)), v} 1) : 1 ≤ η ∧ 1 / η ≤ v.2 := by
  obtain ⟨h1, h2⟩ := (single_iff hv.1).1 hG
  have ht := hv.2.1
  have hc : 0 < v.2 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h hη.le
    linarith
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have := mul_lt_of_lt_one_left hc h
    linarith
  · rw [div_le_iff₀ hη]
    linarith [mul_comm η v.2]

theorem cost_now_portfolio {T : Finset Variant} (hT : Portfolio T) (hG : Guaranteed T 1) {η b : ℝ} (hη : 0 < η)
    (htech : ∀ v ∈ T, v ≠ ((0 : ℝ), (0 : ℝ)) → Tech η b v) : ∃ v ∈ T, 1 ≤ v.1 ∧ 1 / η ≤ v.2 := by
  obtain ⟨d, hd⟩ := exists_best T ⟨_, hT.2⟩
  obtain ⟨v, hv, -, hv1⟩ := (guaranteed_iff hT hd).1 hG
  have hne : v ≠ ((0 : ℝ), (0 : ℝ)) := by rintro rfl; norm_num at hv1
  have ht := (htech v hv hne).2.1
  refine ⟨v, hv, hv1, ?_⟩
  rw [div_le_iff₀ hη]
  linarith [mul_comm η v.2]

theorem achieve_now {η b : ℝ} (h1 : 1 ≤ η) (hb : 1 / η ≤ b) :
    Tech η b (1, 1 / η) ∧ Guaranteed {((0 : ℝ), (0 : ℝ)), (1, 1 / η)} 1 := by
  have hη : 0 < η := by linarith
  have hle : 1 / η ≤ 1 := by rw [div_le_one hη]; exact h1
  have hpos : 0 ≤ 1 / η := by positivity
  have hv : InSq ((1 : ℝ), 1 / η) := ⟨by norm_num, by norm_num, hpos, by linarith⟩
  refine ⟨⟨hv, ?_, hb⟩, (single_iff hv).2 ⟨le_refl _, hle⟩⟩
  show (1 : ℝ) ≤ η * (1 / η)
  rw [mul_one_div_cancel hη.ne']

theorem same_tech_durable {η b : ℝ} (h1 : 1 ≤ η) (E : Finset Variant) (hE : E ∈ AdmTech η b) :
    Guaranteed ({((0 : ℝ), (0 : ℝ)), (1, 1 / η)} ∪ E) 1 := by
  have hη : 0 < η := by linarith
  have hle : 1 / η ≤ 1 := by rw [div_le_one hη]; exact h1
  have hpos : 0 ≤ 1 / η := by positivity
  have hv : InSq ((1 : ℝ), 1 / η) := ⟨by norm_num, by norm_num, hpos, by linarith⟩
  have hU := portfolio_union (portfolio_pair hv) (fun v hv => (hE v hv).1)
  obtain ⟨d', hd'⟩ := exists_best _ ⟨_, hU.2⟩
  rw [guaranteed_iff hU hd']
  have hdes : ((1 : ℝ), 1 / η) ∈ ({((0 : ℝ), (0 : ℝ)), (1, 1 / η)} ∪ E) := by simp
  have hgd := hd'.2 _ hdes
  by_cases heq : gain (1, 1 / η) = d'
  · exact ⟨_, hdes, heq, le_refl _⟩
  · by_contra hc
    push Not at hc
    have hlt : gain (1, 1 / η) < d' := lt_of_le_of_ne hgd heq
    simp only [gain] at hlt
    obtain ⟨w, hw, hwd⟩ := hd'.1
    have hw1 := hc w hw hwd
    simp only [gain] at hwd
    rcases Finset.mem_union.1 hw with hw0 | hwE
    · rcases Finset.mem_insert.1 hw0 with rfl | hw0
      · simp only at hwd; linarith
      · rw [Finset.mem_singleton.1 hw0] at hw1; simp at hw1
    · obtain ⟨⟨w1, w2, w3, w4⟩, wt, wb⟩ := hE w hwE
      have hc' : w.1 / η ≤ w.2 := by rw [div_le_iff₀ hη]; linarith [mul_comm η w.2]
      have e : w.1 * (1 - 1 / η) = w.1 - w.1 / η := by ring
      have hk : 0 ≤ 1 - 1 / η := by linarith
      have := mul_le_of_le_one_left hk hw1.le
      linarith

theorem Wdur_same_tech {η b : ℝ} (h1 : 1 ≤ η) :
    Wdur {((0 : ℝ), (0 : ℝ)), (1, 1 / η)} (AdmTech η b) 1 = 1 := by
  have hη : 0 < η := by linarith
  have hle : 1 / η ≤ 1 := by rw [div_le_one hη]; exact h1
  have hpos : 0 ≤ 1 / η := by positivity
  have hv : InSq ((1 : ℝ), 1 / η) := ⟨by norm_num, by norm_num, hpos, by linarith⟩
  have he : (∅ : Finset Variant) ∈ AdmTech η b := fun v hv => absurd hv (Finset.notMem_empty v)
  unfold Wdur
  apply le_antisymm
  · have := iInf₂_le (f := fun E (_ : E ∈ AdmTech η b) => W ({((0 : ℝ), (0 : ℝ)), (1, 1 / η)} ∪ E) 1) ∅ he
    rw [W_eq_G (portfolio_union (portfolio_pair hv) (fun v hv => (he v hv).1)),
      ite_eq_left (same_tech_durable h1 ∅ he)] at this
    exact this
  · refine le_iInf₂ fun E hE => ?_
    rw [W_eq_G (portfolio_union (portfolio_pair hv) (fun v hv => (hE v hv).1)),
      ite_eq_left (same_tech_durable h1 E hE)]

theorem durable_cost {η b : ℝ} {v : Variant} (hv : Tech η b v) (hg : 1 ≤ gain v) :
    3 / 2 ≤ η ∧ 1 / (η - 1) ≤ v.2 := by
  obtain ⟨⟨t0, t3, c0, c3⟩, ht, hb⟩ := hv
  simp only [gain] at hg
  have e : (η - 1) * v.2 = η * v.2 - v.2 := by ring
  have h1 : 1 ≤ (η - 1) * v.2 := by linarith
  have hη : 1 < η := by
    by_contra h
    push Not at h
    nlinarith
  have hcost : 1 / (η - 1) ≤ v.2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_comm (η - 1) v.2]
  refine ⟨?_, hcost⟩
  have h2 : 1 / (η - 1) ≤ 2 := by linarith
  rw [div_le_iff₀ (by linarith)] at h2
  linarith

theorem durable_needs {T : Finset Variant} {d : ℝ} (hT : Portfolio T) (hd : IsBestGain T d)
    (hdur : ∀ E ∈ AdmSq, Guaranteed (T ∪ E) 1) : ∃ v ∈ T, 1 ≤ gain v := by
  obtain ⟨v, hv, hvd⟩ := hd.1
  exact ⟨v, hv, hvd ▸ (durable_iff hT hd).1 hdur⟩

theorem durable_achieve {η b : ℝ} (h : 3 / 2 ≤ η) (hb : 1 / (η - 1) ≤ b) :
    Tech η b (η / (η - 1), 1 / (η - 1)) ∧
      ∀ E ∈ AdmSq, Guaranteed ({((0 : ℝ), (0 : ℝ)), (η / (η - 1), 1 / (η - 1))} ∪ E) 1 := by
  have hp : 0 < η - 1 := by linarith
  have hc2 : 1 / (η - 1) ≤ 2 := by rw [div_le_iff₀ hp]; linarith
  have hc0 : 0 ≤ 1 / (η - 1) := by positivity
  have et : η / (η - 1) = 1 + 1 / (η - 1) := by field_simp; ring
  have hg : gain (η / (η - 1), 1 / (η - 1)) = 1 := by simp only [gain]; rw [et]; ring
  have hv : InSq (η / (η - 1), 1 / (η - 1)) := ⟨by rw [et]; linarith, by rw [et]; linarith, hc0, by linarith⟩
  refine ⟨⟨hv, ?_, hb⟩, ?_⟩
  · show η / (η - 1) ≤ η * (1 / (η - 1))
    rw [mul_one_div]
  · refine (durable_iff (portfolio_pair hv) ?_).2 (le_refl _)
    have := best_pair (η / (η - 1), 1 / (η - 1))
    rwa [hg, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at this

theorem tech2_gain_le {v : Variant} (hv : Tech 2 3 v) : gain v ≤ 3 / 2 := by
  obtain ⟨⟨t0, t3, c0, c3⟩, ht, hb⟩ := hv
  simp only [gain]
  rcases le_total v.2 (3 / 2) with h | h <;> linarith

theorem keep_version (E : Finset Variant) (hE : E ∈ AdmTech 2 3) :
    Law.X (3, 3 / 2) ∈ P ({((0 : ℝ), (0 : ℝ)), (3, 3 / 2)} ∪ E) 1 := by
  have hv : InSq ((3 : ℝ), (3 / 2 : ℝ)) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hU := portfolio_union (portfolio_pair hv) (fun v hv => (hE v hv).1)
  have hd : IsBestGain ({((0 : ℝ), (0 : ℝ)), (3, 3 / 2)} ∪ E) (3 / 2) := by
    refine ⟨⟨(3, 3 / 2), by simp, by norm_num [gain]⟩, fun v hv => ?_⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · norm_num [gain]
      · rw [Finset.mem_singleton.1 hv]; norm_num [gain]
    · exact tech2_gain_le (hE v hv)
  exact X_mem_P hU hd (by simp) (by norm_num [gain]) (by norm_num)

theorem keep_version_least {T : Finset Variant} {v : Variant} (hv : Tech 2 3 v) (hc : v.2 < 3 / 2) (hvT : v ∈ T)
    (hrT : ((3 : ℝ), (3 / 2 : ℝ)) ∈ T) (hsq : ∀ u ∈ T, InSq u) : Law.X v ∉ J T := by
  rintro ⟨_, hnb⟩
  apply hnb (.X (3, 3 / 2)) (mem_menu_X hrT)
  rw [beats_p (ok_X (hsq _ hrT)) (ok_X (hsq _ hvT))]
  have ht := hv.2.1
  have : v.1 - v.2 < 3 / 2 := by linarith
  close_beats

theorem rival_tech2 : Tech 2 3 ((3 : ℝ), (3 / 2 : ℝ)) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

theorem no_version_survives_square {T : Finset Variant} {η b : ℝ} {v : Variant} (hv : Tech η b v) (hvT : v ∈ T)
    (h30 : ((3 : ℝ), (0 : ℝ)) ∈ T) (hsq : ∀ u ∈ T, InSq u) : Law.X v ∉ J T := by
  rintro ⟨_, hnb⟩
  apply hnb (.X (3, 0)) (mem_menu_X h30)
  rw [beats_p (ok_X (hsq _ h30)) (ok_X (hsq _ hvT))]
  obtain ⟨⟨t0, t3, c0, c3⟩, ht, hb⟩ := hv
  have hlt : v.1 - v.2 < 3 := by
    by_contra h
    push Not at h
    have hc : v.2 = 0 := by linarith
    rw [hc, mul_zero] at ht
    linarith
  close_beats

section Lotteries

def mfin (T : Finset Variant) : Finset Law :=
  insert .A (insert .B (insert .U (insert .V (insert .Y (T.image Law.X)))))

theorem mem_mfin {T : Finset Variant} {l : Law} : l ∈ mfin T ↔ l ∈ menu T := by
  unfold mfin menu
  simp only [Finset.mem_insert, Finset.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h | h | h | h | ⟨v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))))
  · rintro (h | h | h | h | h | ⟨v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))))

structure Lot (T : Finset Variant) where
  w : Law → ℝ
  nonneg : ∀ l, 0 ≤ w l
  supp : ∀ l, w l ≠ 0 → l ∈ mfin T
  sum : ∑ l ∈ mfin T, w l = 1

variable {T : Finset Variant}

def avg (q : Lot T) (F : Law → ℝ) : ℝ := ∑ l ∈ mfin T, q.w l * F l

def meanW (q : Lot T) : Fin 3 → ℝ := fun i => avg q (fun l => welfare l i)

def mloss (q : Lot T) : ℝ := avg q loss

def gL (q : Lot T) : ℝ := min (meanW q 0) (min (meanW q 1) (meanW q 2))

def JL (T : Finset Variant) : Set (Lot T) := {q | ∀ q' : Lot T, ¬ Synthesis.Beats one (meanW q') (meanW q)}

def SuffL (T : Finset Variant) (q : Lot T) : Prop :=
  ∀ q' ∈ JL T, ¬ FailsAgainst one (meanW q) (meanW q') ![0, 0, mloss q] ![0, 0, mloss q']

def testsL (T : Finset Variant) (h : ℝ) : List (Lot T → Prop) :=
  [SuffL T, fun _ => True, fun _ => True, fun q => h ≤ gL q]

def PL (T : Finset Variant) (h : ℝ) : Set (Lot T) := MinCascade.undom (testsL T h) (JL T)

def GuarL (T : Finset Variant) (h : ℝ) : Prop := ∀ q ∈ PL T h, h ≤ gL q

theorem avg_le (q : Lot T) (F : Law → ℝ) (M : ℝ) (h : ∀ l ∈ mfin T, q.w l ≠ 0 → F l ≤ M) : avg q F ≤ M := by
  calc avg q F ≤ ∑ l ∈ mfin T, q.w l * M := Finset.sum_le_sum fun l hl => by
        by_cases hw : q.w l = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left (h l hl hw) (q.nonneg l)
    _ = M := by rw [← Finset.sum_mul, q.sum, one_mul]

theorem le_avg (q : Lot T) (F : Law → ℝ) (M : ℝ) (h : ∀ l ∈ mfin T, q.w l ≠ 0 → M ≤ F l) : M ≤ avg q F := by
  calc M = ∑ l ∈ mfin T, q.w l * M := by rw [← Finset.sum_mul, q.sum, one_mul]
    _ ≤ avg q F := Finset.sum_le_sum fun l hl => by
        by_cases hw : q.w l = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left (h l hl hw) (q.nonneg l)

theorem avg_const (q : Lot T) (M : ℝ) : ∑ l ∈ mfin T, q.w l * M = M := by
  rw [← Finset.sum_mul, q.sum, one_mul]

theorem avg_sub (q : Lot T) (F : Law → ℝ) (M : ℝ) : avg q F - M = ∑ l ∈ mfin T, q.w l * (F l - M) := by
  unfold avg
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, avg_const]

theorem sub_avg (q : Lot T) (F : Law → ℝ) (M : ℝ) : M - avg q F = ∑ l ∈ mfin T, q.w l * (M - F l) := by
  unfold avg
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, avg_const]

theorem exists_w_ne (q : Lot T) : ∃ l ∈ mfin T, q.w l ≠ 0 := by
  by_contra h
  push Not at h
  have := q.sum
  rw [Finset.sum_eq_zero h] at this
  norm_num at this

theorem lt_avg (q : Lot T) (F : Law → ℝ) (M : ℝ) (h : ∀ l ∈ mfin T, q.w l ≠ 0 → M < F l) : M < avg q F := by
  have e := avg_sub q F M
  have : 0 < ∑ l ∈ mfin T, q.w l * (F l - M) := by
    refine Finset.sum_pos' (fun l hl => ?_) ?_
    · by_cases hw : q.w l = 0
      · simp [hw]
      · exact mul_nonneg (q.nonneg l) (by linarith [h l hl hw])
    · obtain ⟨l, hl, hw⟩ := exists_w_ne q
      exact ⟨l, hl, mul_pos (lt_of_le_of_ne (q.nonneg l) (Ne.symm hw)) (by linarith [h l hl hw])⟩
  linarith

theorem avg_lt (q : Lot T) (F : Law → ℝ) (M : ℝ) (h : ∀ l ∈ mfin T, q.w l ≠ 0 → F l ≤ M)
    (h' : ∃ l ∈ mfin T, q.w l ≠ 0 ∧ F l < M) : avg q F < M := by
  have e := sub_avg q F M
  have : 0 < ∑ l ∈ mfin T, q.w l * (M - F l) := by
    refine Finset.sum_pos' (fun l hl => ?_) ?_
    · by_cases hw : q.w l = 0
      · simp [hw]
      · exact mul_nonneg (q.nonneg l) (by linarith [h l hl hw])
    · obtain ⟨l, hl, hw, hlt⟩ := h'
      exact ⟨l, hl, mul_pos (lt_of_le_of_ne (q.nonneg l) (Ne.symm hw)) (by linarith)⟩
  linarith

theorem avg_lin (q : Lot T) (a b c : ℝ) (F G H : Law → ℝ) :
    a * avg q F + b * avg q G + c * avg q H = avg q (fun l => a * F l + b * G l + c * H l) := by
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem welfare_p (l : Law) :
    welfare l 0 = p1 l ∧ welfare l 0 + welfare l 1 = p2 l ∧ welfare l 0 + welfare l 1 + welfare l 2 = p3 l := by
  cases l <;> refine ⟨?_, ?_, ?_⟩ <;> simp [welfare, p1, p2, p3] <;> ring

theorem meanW_pre (q : Lot T) :
    meanW q 0 = avg q p1 ∧ meanW q 0 + meanW q 1 = avg q p2 ∧ meanW q 0 + meanW q 1 + meanW q 2 = avg q p3 := by
  unfold meanW avg
  refine ⟨Finset.sum_congr rfl fun l _ => by beta_reduce; rw [(welfare_p l).1], ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← mul_add, (welfare_p l).2.1]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← mul_add, ← mul_add, (welfare_p l).2.2]

theorem meanW_up (hT : Portfolio T) (q : Lot T) : meanW q 0 ≤ meanW q 1 ∧ meanW q 1 ≤ meanW q 2 := by
  have key : ∀ i j : Fin 3, (∀ l, Ok l → welfare l i ≤ welfare l j) → meanW q i ≤ meanW q j := by
    intro i j hij
    refine Finset.sum_le_sum fun l hl => ?_
    by_cases hw : q.w l = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hij l (ok_of_mem hT.1 (mem_mfin.1 (q.supp l hw)))) (q.nonneg l)
  exact ⟨key 0 1 fun l hl => (up_of_ok hl).1, key 1 2 fun l hl => (up_of_ok hl).2⟩

theorem weakL (hT : Portfolio T) (q q' : Lot T) :
    WeakAll one (meanW q) (meanW q') ↔ avg q' p1 ≤ avg q p1 ∧ avg q' p2 ≤ avg q p2 ∧ avg q' p3 ≤ avg q p3 := by
  rw [weakAll_iff (meanW_up hT q) (meanW_up hT q')]
  obtain ⟨a0, a1, a2⟩ := meanW_pre q
  obtain ⟨b0, b1, b2⟩ := meanW_pre q'
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem beatsL (hT : Portfolio T) (q q' : Lot T) :
    Synthesis.Beats one (meanW q') (meanW q) ↔
      (avg q p1 ≤ avg q' p1 ∧ avg q p2 ≤ avg q' p2 ∧ avg q p3 ≤ avg q' p3) ∧
        ¬ (avg q' p1 ≤ avg q p1 ∧ avg q' p2 ≤ avg q p2 ∧ avg q' p3 ≤ avg q p3) := by
  rw [beats_iff_weak, weakL hT, weakL hT]

theorem mem_JL_of_max (hT : Portfolio T) (q : Lot T) (a b c M : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hall : ∀ l ∈ mfin T, a * p1 l + b * p2 l + c * p3 l ≤ M)
    (hq : a * avg q p1 + b * avg q p2 + c * avg q p3 = M) : q ∈ JL T := by
  intro q' hb'
  rw [beatsL hT] at hb'
  obtain ⟨⟨h1, h2, h3⟩, hn⟩ := hb'
  have hM : a * avg q' p1 + b * avg q' p2 + c * avg q' p3 ≤ M := by
    rw [avg_lin]; exact avg_le q' _ M fun l hl _ => hall l hl
  apply hn
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h ha]
  · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hb]
  · by_contra h; push Not at h; nlinarith [mul_lt_mul_of_pos_left h hc]

def pure (l : Law) (hl : l ∈ mfin T) : Lot T where
  w k := if k = l then 1 else 0
  nonneg k := by split_ifs <;> norm_num
  supp k hk := by
    split_ifs at hk with h
    · exact h ▸ hl
    · exact absurd rfl hk
  sum := by simp [hl]

theorem avg_pure (l : Law) (hl : l ∈ mfin T) (F : Law → ℝ) : avg (pure l hl) F = F l := by
  simp [avg, pure, hl]

theorem w_zero_of_beaten (hT : Portfolio T) {q : Lot T} (hq : q ∈ JL T) {l l' : Law} (hl : l ∈ mfin T)
    (hl' : l' ∈ mfin T) (hle : p1 l ≤ p1 l' ∧ p2 l ≤ p2 l' ∧ p3 l ≤ p3 l')
    (hlt : p1 l < p1 l' ∨ p2 l < p2 l' ∨ p3 l < p3 l') : q.w l = 0 := by
  by_contra hw
  have hpos : 0 < q.w l := lt_of_le_of_ne (q.nonneg l) (Ne.symm hw)
  have hne : l ≠ l' := by rintro rfl; rcases hlt with h | h | h <;> exact lt_irrefl _ h
  let q' : Lot T :=
    { w := fun k => q.w k + (if k = l' then q.w l else 0) - (if k = l then q.w l else 0)
      nonneg := fun k => by
        by_cases h1 : k = l
        · subst h1; simp [hne]
        · by_cases h2 : k = l'
          · subst h2; simp [h1]; linarith [q.nonneg k]
          · simp [h1, h2]; exact q.nonneg k
      supp := fun k hk => by
        by_cases h1 : k = l
        · exact h1 ▸ hl
        · by_cases h2 : k = l'
          · exact h2 ▸ hl'
          · simp [h1, h2] at hk; exact q.supp k hk
      sum := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, q.sum]
        simp [hl, hl'] }
  have hav : ∀ F : Law → ℝ, avg q' F = avg q F + q.w l * (F l' - F l) := by
    intro F
    simp only [avg, q']
    have : ∀ k, (q.w k + (if k = l' then q.w l else 0) - (if k = l then q.w l else 0)) * F k =
        q.w k * F k + (if k = l' then q.w l * F l' else 0) - (if k = l then q.w l * F l else 0) := by
      intro k
      by_cases h1 : k = l
      · subst h1
        simp only [hne, ↓reduceIte]
        ring
      · by_cases h2 : k = l'
        · subst h2
          simp only [h1, ↓reduceIte]
          ring
        · simp only [h1, h2, ↓reduceIte]
          ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [hl, hl']
    ring
  apply hq q'
  rw [beatsL hT, hav, hav, hav]
  obtain ⟨h1, h2, h3⟩ := hle
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rintro ⟨k1, k2, k3⟩
    rcases hlt with h | h | h <;> nlinarith

theorem mem_mfin_X {v : Variant} (hv : v ∈ T) : Law.X v ∈ mfin T := mem_mfin.2 (mem_menu_X hv)
theorem mem_mfin_B : Law.B ∈ mfin T := mem_mfin.2 (mem_menu_B T)
theorem mem_mfin_Y : Law.Y ∈ mfin T := mem_mfin.2 (mem_menu_Y T)
theorem mem_mfin_A : Law.A ∈ mfin T := mem_mfin.2 (Or.inl rfl)
theorem mem_mfin_U : Law.U ∈ mfin T := mem_mfin.2 (Or.inr (Or.inr (Or.inl rfl)))
theorem mem_mfin_V : Law.V ∈ mfin T := mem_mfin.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

variable {d : ℝ}

theorem supp_JL (hT : Portfolio T) (hd : IsBestGain T d) {q : Lot T} (hq : q ∈ JL T) (l : Law) (hw : q.w l ≠ 0) :
    l = .Y ∨ (∃ v ∈ T, gain v = d ∧ l = .X v) ∨ (l = .B ∧ d < 1) := by
  have hd0 := d_nonneg hT hd
  obtain ⟨w, hwT, hwd⟩ := hd.1
  have hwd' : w.1 - w.2 = d := hwd
  have hl := q.supp l hw
  rcases mem_mfin.1 hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩
  · exact absurd (w_zero_of_beaten hT hq hl mem_mfin_Y (by simp only [p1, p2, p3]; norm_num)
      (by simp only [p1, p2, p3]; norm_num)) hw
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    by_contra h
    push Not at h
    exact hw (w_zero_of_beaten hT hq hl (mem_mfin_X hwT) (by simp only [p1, p2, p3]; refine ⟨by norm_num, by norm_num, by linarith⟩)
      (by simp only [p1, p2, p3]; norm_num))
  · exact absurd (w_zero_of_beaten hT hq hl (mem_mfin_X hwT)
      (by simp only [p1, p2, p3]; refine ⟨by norm_num, by norm_num, by linarith⟩)
      (by simp only [p1, p2, p3]; norm_num)) hw
  · exact absurd (w_zero_of_beaten hT hq hl mem_mfin_Y (by simp only [p1, p2, p3]; norm_num)
      (by simp only [p1, p2, p3]; norm_num)) hw
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨v, hv, ?_, rfl⟩)
    by_contra hne
    have hlt : gain v < d := lt_of_le_of_ne (hd.2 v hv) hne
    simp only [gain] at hlt
    exact hw (w_zero_of_beaten hT hq hl (mem_mfin_X hwT)
      (by simp only [p1, p2, p3]; refine ⟨le_refl _, le_refl _, by linarith⟩)
      (by simp only [p1, p2, p3]; right; right; linarith))

theorem sbeatsL (L L' : ℝ) :
    Synthesis.Beats one (fun i => - (![0, 0, L'] : Fin 3 → ℝ) i) (fun i => - (![0, 0, L] : Fin 3 → ℝ) i) ↔ L' < L :=
  sbeats_iff L L'

theorem suffL_iff (hT : Portfolio T) (q : Lot T) :
    SuffL T q ↔ ∀ q' ∈ JL T, mloss q' < mloss q →
      (avg q' p1 ≤ avg q p1 ∧ avg q' p2 ≤ avg q p2 ∧ avg q' p3 ≤ avg q p3) := by
  unfold SuffL FailsAgainst
  constructor
  · intro h q' hq' hlt
    by_contra hc
    exact h q' hq' ⟨(sbeats_iff _ _).2 hlt, by rwa [weakL hT]⟩
  · rintro h q' hq' ⟨hs, hn⟩
    rw [sbeats_iff] at hs
    rw [weakL hT] at hn
    exact hn (h q' hq' hs)

theorem gL_eq (hT : Portfolio T) (q : Lot T) : gL q = avg q p1 := by
  obtain ⟨h1, h2⟩ := meanW_up hT q
  unfold gL
  rw [min_eq_left (le_min h1 (h1.trans h2)), (meanW_pre q).1]

theorem p1_le_one (l : Law) : p1 l ≤ 1 := by cases l <;> norm_num [p1]

theorem g_eq_p1 {l : Law} (hl : Ok l) : g l = p1 l := by
  obtain ⟨h1, h2⟩ := up_of_ok hl
  unfold g
  rw [min_eq_left (le_min h1 (h1.trans h2)), (welfare_p l).1]

theorem floor_avg_iff_realized (hT : Portfolio T) (q : Lot T) :
    1 ≤ gL q ↔ ∀ l, q.w l ≠ 0 → 1 ≤ g l := by
  rw [gL_eq hT]
  constructor
  · intro h l hw
    have hok := ok_of_mem hT.1 (mem_mfin.1 (q.supp l hw))
    rw [g_eq_p1 hok]
    by_contra hc
    push Not at hc
    have := avg_lt q p1 1 (fun k _ _ => p1_le_one k) ⟨l, q.supp l hw, hw, hc⟩
    linarith
  · intro h
    refine le_avg q p1 1 fun l hl hw => ?_
    have := h l hw
    rwa [g_eq_p1 (ok_of_mem hT.1 (mem_mfin.1 hl))] at this

theorem domL_iff (T : Finset Variant) (hh : ℝ) (a b : Lot T) :
    MinCascade.Dom (testsL T hh) a b ↔
      (SuffL T a → SuffL T b) ∧ (hh ≤ gL a → hh ≤ gL b) ∧
        ((SuffL T b ∧ ¬ SuffL T a) ∨ (hh ≤ gL b ∧ ¬ hh ≤ gL a)) := by
  unfold MinCascade.Dom testsL
  constructor
  · rintro ⟨hall, Q, hQ, hQb, hQa⟩
    refine ⟨hall _ (by simp), hall (fun q => hh ≤ gL q) (by simp), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hQb, hQa⟩
    · exact absurd trivial hQa
    · exact absurd trivial hQa
    · exact Or.inr ⟨hQb, hQa⟩
  · rintro ⟨hs, hf, hx⟩
    refine ⟨fun Q hQ => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · exact hs
      · exact fun _ => trivial
      · exact fun _ => trivial
      · exact hf
    · rcases hx with hx | hx
      · exact ⟨SuffL T, by simp, hx⟩
      · exact ⟨fun q => hh ≤ gL q, by simp, hx⟩

theorem pureX_mem_JL (hT : Portfolio T) (hd : IsBestGain T d) {w : Variant} (hwT : w ∈ T) (hwd : gain w = d) :
    pure (.X w) (mem_mfin_X hwT) ∈ JL T := by
  have hd0 := d_nonneg hT hd
  have hwd' : w.1 - w.2 = d := hwd
  refine mem_JL_of_max hT _ 1 (1 / 2) 1 (15 + d) one_pos (by norm_num) one_pos (fun l hl => ?_) ?_
  · rcases mem_mfin.1 hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ <;> simp only [p1, p2, p3]
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · have := hd.2 v hv; simp only [gain] at this; linarith
  · rw [avg_pure, avg_pure, avg_pure]; simp only [p1, p2, p3]; linarith

theorem pureB_mem_JL (hT : Portfolio T) (hd : IsBestGain T d) (hd1 : d < 1) : pure .B mem_mfin_B ∈ JL T := by
  have hd0 := d_nonneg hT hd
  set κ := (1 - d) / 8 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκ1 : κ ≤ 1 / 8 := by rw [hκ]; linarith
  refine mem_JL_of_max hT _ κ κ 1 (13 + κ) hκ0 hκ0 one_pos (fun l hl => ?_) ?_
  · rcases mem_mfin.1 hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ <;> simp only [p1, p2, p3]
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · have := hd.2 v hv; simp only [gain] at this; linarith
  · rw [avg_pure, avg_pure, avg_pure]; simp only [p1, p2, p3]; ring

theorem lot_guaranteed_iff (hT : Portfolio T) (hd : IsBestGain T d) :
    GuarL T 1 ↔ ∃ v ∈ T, gain v = d ∧ 1 ≤ v.1 := by
  have hd0 := d_nonneg hT hd
  constructor
  · intro hG
    by_contra hc
    push Not at hc
    obtain ⟨w, hwT, hwd⟩ := hd.1
    obtain ⟨w1, w2, w3, w4⟩ := hT.1 w hwT
    have hwd' : w.1 - w.2 = d := hwd
    have hd1 : d < 1 := by have := hc w hwT hwd; linarith
    set qB := pure (T := T) .B mem_mfin_B
    have hBJ := pureB_mem_JL hT hd hd1

    have hloss : ∀ q ∈ JL T, ∀ l, q.w l ≠ 0 → l ≠ .B → 2 < loss l := by
      intro q hq l hw hne
      rcases supp_JL hT hd hq l hw with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, _⟩
      · norm_num [loss]
      · simp only [loss]; linarith [hc v hv hvd]
      · exact absurd rfl hne
    have hSB : SuffL T qB := by
      rw [suffL_iff hT]
      intro q hq hlt
      exfalso
      have : 2 ≤ mloss q := le_avg q loss 2 fun l _ hw => by
        by_cases hB : l = .B
        · subst hB; norm_num [loss]
        · exact (hloss q hq l hw hB).le
      have e : mloss qB = 2 := by simp only [mloss, qB]; rw [avg_pure]; norm_num [loss]
      linarith
    have hBP : qB ∈ PL T 1 := by
      refine ⟨hBJ, fun q hq hdom => ?_⟩
      rw [domL_iff] at hdom
      have hSq := hdom.1 hSB
      have hfloor : 1 ≤ gL q := by
        rcases hdom.2.2 with h | h
        · exact absurd hSB h.2
        · exact h.1
      have hnoB : q.w .B = 0 := by
        by_contra hw
        rw [floor_avg_iff_realized hT] at hfloor
        have := hfloor .B hw
        rw [g_B] at this; norm_num at this
      have hlq : 2 < mloss q := lt_avg q loss 2 fun l _ hw =>
        hloss q hq l hw (by rintro rfl; exact hw hnoB)
      have e : mloss qB = 2 := by simp only [mloss, qB]; rw [avg_pure]; norm_num [loss]
      have := ((suffL_iff hT q).1 hSq) qB hBJ (by rw [e]; exact hlq)
      have h3 : avg q p3 ≤ 12 + d := avg_le q p3 _ fun l _ hw => by
        rcases supp_JL hT hd hq l hw with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, _⟩
        · simp only [p3]; linarith
        · simp only [gain] at hvd; simp only [p3]; linarith
        · exact absurd hw (by rw [hnoB]; exact not_not.2 rfl)
      have := this.2.2
      simp only [qB] at this
      rw [avg_pure] at this
      simp only [p3] at this
      linarith
    have := hG qB hBP
    rw [gL_eq hT] at this
    simp only [qB] at this
    rw [avg_pure] at this
    norm_num [p1] at this
  · rintro ⟨w0, hw0T, hw0d, hw01⟩ q hq

    have hne : (T.filter fun v => gain v = d).Nonempty := ⟨w0, Finset.mem_filter.2 ⟨hw0T, hw0d⟩⟩
    obtain ⟨w, hwF, hwmax⟩ := Finset.exists_max_image _ Prod.fst hne
    obtain ⟨hwT, hwd⟩ := Finset.mem_filter.1 hwF
    have hw1 : 1 ≤ w.1 := le_trans hw01 (hwmax w0 (Finset.mem_filter.2 ⟨hw0T, hw0d⟩))
    have hwsq := hT.1 w hwT
    set qX := pure (T := T) (.X w) (mem_mfin_X hwT)
    have hXJ := pureX_mem_JL hT hd hwT hwd
    have hSX : SuffL T qX := by
      rw [suffL_iff hT]
      intro q' hq' hlt
      exfalso
      have : 3 - w.1 ≤ mloss q' := le_avg q' loss _ fun l _ hw => by
        rcases supp_JL hT hd hq' l hw with rfl | ⟨v, hv, hvd, rfl⟩ | ⟨rfl, _⟩
        · simp only [loss]; linarith [hwsq.1]
        · simp only [loss]; linarith [hwmax v (Finset.mem_filter.2 ⟨hv, hvd⟩)]
        · simp only [loss]; linarith
      have e : mloss qX = 3 - w.1 := by simp only [mloss, qX]; rw [avg_pure]; rfl
      linarith
    have hgX : 1 ≤ gL qX := by
      rw [gL_eq hT]; simp only [qX]; rw [avg_pure]; norm_num [p1]
    by_contra hlt
    apply hq.2 qX hXJ
    rw [domL_iff]
    exact ⟨fun _ => hSX, fun _ => hgX, Or.inr ⟨hgX, hlt⟩⟩

theorem guarL_iff_guaranteed (hT : Portfolio T) : GuarL T 1 ↔ Guaranteed T 1 := by
  obtain ⟨d, hd⟩ := exists_best T ⟨_, hT.2⟩
  rw [lot_guaranteed_iff hT hd, guaranteed_iff hT hd]

theorem lot_durable_iff (hT : Portfolio T) (hd : IsBestGain T d) :
    (∀ E ∈ AdmSq, GuarL (T ∪ E) 1) ↔ 1 ≤ d := by
  rw [← durable_iff hT hd]
  exact forall₂_congr fun E hE => guarL_iff_guaranteed (portfolio_union hT hE)

theorem lot_keep_version (E : Finset Variant) (hE : E ∈ AdmTech 2 3) :
    pure (.X (3, 3 / 2)) (mem_mfin_X (v := ((3 : ℝ), (3 / 2 : ℝ))) (by simp)) ∈ PL ({((0 : ℝ), (0 : ℝ)), (3, 3 / 2)} ∪ E) 1 := by
  have hv : InSq ((3 : ℝ), (3 / 2 : ℝ)) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hU := portfolio_union (portfolio_pair hv) (fun v hv => (hE v hv).1)
  have hd : IsBestGain ({((0 : ℝ), (0 : ℝ)), (3, 3 / 2)} ∪ E) (3 / 2) := by
    refine ⟨⟨(3, 3 / 2), by simp, by norm_num [gain]⟩, fun v hv => ?_⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · norm_num [gain]
      · rw [Finset.mem_singleton.1 hv]; norm_num [gain]
    · exact tech2_gain_le (hE v hv)
  have hJ := pureX_mem_JL hU hd (w := ((3 : ℝ), (3 / 2 : ℝ))) (by simp) (by norm_num [gain])
  refine ⟨hJ, fun q hq hdom => ?_⟩
  rw [domL_iff] at hdom
  have hS : SuffL _ (pure (T := {((0 : ℝ), (0 : ℝ)), (3, 3 / 2)} ∪ E) (.X (3, 3 / 2)) (mem_mfin_X (v := ((3 : ℝ), (3 / 2 : ℝ))) (by simp))) := by
    rw [suffL_iff hU]
    intro q' _ hlt
    exfalso
    have : 0 ≤ mloss q' := le_avg q' loss 0 fun l hl _ => by
      rcases mem_mfin.1 hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ <;> simp only [loss] <;> norm_num
      linarith [(hU.1 v hv).2.1]
    simp only [mloss] at hlt
    rw [avg_pure] at hlt
    simp only [loss] at hlt
    simp only [mloss] at this
    linarith
  have hg : (1 : ℝ) ≤ gL (pure (T := {((0 : ℝ), (0 : ℝ)), (3, 3 / 2)} ∪ E) (.X (3, 3 / 2)) (mem_mfin_X (v := ((3 : ℝ), (3 / 2 : ℝ))) (by simp))) := by
    rw [gL_eq hU, avg_pure]; norm_num [p1]
  rcases hdom.2.2 with h | h
  · exact h.2 hS
  · exact h.2 hg

end Lotteries

theorem tech_gain_le {η b : ℝ} (h1 : 1 ≤ η) {v : Variant} (hv : Tech η b v) : gain v ≤ 3 - 3 / η := by
  obtain ⟨⟨t0, t3, c0, c3⟩, ht, hb⟩ := hv
  have hη : 0 < η := by linarith
  simp only [gain]
  rcases le_total v.2 (3 / η) with h | h
  · have e : (η - 1) * (3 / η) = 3 - 3 / η := by field_simp
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ η - 1)
    nlinarith
  · linarith

theorem tech_best {η b : ℝ} (h1 : 1 ≤ η) (hb : 3 / η ≤ b) : Tech η b (3, 3 / η) ∧ gain (3, 3 / η) = 3 - 3 / η := by
  have hη : 0 < η := by linarith
  have h3 : 3 / η ≤ 3 := by rw [div_le_iff₀ hη]; linarith
  refine ⟨⟨⟨by norm_num, by norm_num, by positivity, h3⟩, ?_, hb⟩, by simp [gain]⟩
  show (3 : ℝ) ≤ η * (3 / η)
  rw [mul_div_cancel₀ _ hη.ne']

theorem founding_tech {η b : ℝ} (h1 : 1 ≤ η) (hb : 3 / η ≤ b) {T : Finset Variant} (hT : Portfolio T)
    (htech : ∀ v ∈ T, v ≠ ((0 : ℝ), (0 : ℝ)) → Tech η b v) (hbest : ((3 : ℝ), 3 / η) ∈ T) :
    (∀ v ∈ T, Law.X v ∈ J T ↔ gain v = 3 - 3 / η) ∧ Guaranteed T 1 ∧
      ((∀ E ∈ AdmSq, Guaranteed (T ∪ E) 1) ↔ 3 / 2 ≤ η) := by
  have hη : 0 < η := by linarith
  obtain ⟨_, hg⟩ := tech_best h1 hb
  have hd : IsBestGain T (3 - 3 / η) := by
    refine ⟨⟨_, hbest, hg⟩, fun v hv => ?_⟩
    by_cases h0 : v = ((0 : ℝ), (0 : ℝ))
    · subst h0
      have : 3 / η ≤ 3 := by rw [div_le_iff₀ hη]; linarith
      simp [gain]; linarith
    · exact tech_gain_le h1 (htech v hv h0)
  refine ⟨fun v hv => ?_, (guaranteed_iff hT hd).2 ⟨_, hbest, hg, by norm_num⟩, ?_⟩
  · rw [mem_J_iff hT hd]
    constructor
    · rintro (h | ⟨u, _, hud, h⟩ | ⟨h, _⟩)
      · cases h
      · cases h; exact hud
      · cases h
    · intro h; exact Or.inr (Or.inl ⟨v, hv, h, rfl⟩)
  · rw [durable_iff hT hd]
    constructor
    · intro h
      have : 3 / η ≤ 2 := by linarith
      rw [div_le_iff₀ hη] at this
      linarith
    · intro h
      have : 3 / η ≤ 2 := by rw [div_le_iff₀ hη]; linarith
      linarith

end Durability

end Lex
