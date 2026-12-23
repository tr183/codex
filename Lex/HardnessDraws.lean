import Lex.HardnessReduction

namespace Lex.HardnessDraws

open Lex.Hardness Lex.HardnessReduction

section General

variable {L : Type*} [Fintype L]

def IsDraw (S : Finset L) (x : L → ℝ) : Prop := (∀ c, 0 ≤ x c) ∧ (∀ c, c ∉ S → x c = 0) ∧ ∑ c, x c = 1

def E (x : L → ℝ) (g : L → ℝ) : ℝ := ∑ c, x c * g c

def Ge (g : L → Fin 3 → ℝ) (y x : L → ℝ) : Prop := ∀ k, E x (fun c => g c k) ≤ E y (fun c => g c k)

variable (u v : L → Fin 3 → ℝ) (fl : L → Prop)

def J (S : Finset L) : Set (L → ℝ) := {x | IsDraw S x ∧ ∀ y, IsDraw S y → ¬ (Ge u y x ∧ ¬ Ge u x y)}

def Suff (S : Finset L) (x : L → ℝ) : Prop := ∀ y ∈ J u S, (Ge v y x ∧ ¬ Ge v x y) → Ge u x y

def Fl (x : L → ℝ) : Prop := ∀ c, 0 < x c → fl c

def tests (S : Finset L) : List ((L → ℝ) → Prop) := [Suff u v S, fun _ => True, fun _ => True, Fl fl]

def Permitted (S : Finset L) : Set (L → ℝ) := MinCascade.undom (tests u v fl S) (J u S)

def Fails (S : Finset L) : Prop := ∃ x ∈ Permitted u v fl S, ¬ Fl fl x

variable {u v fl}

theorem not_fails_of {S : Finset L} {x : L → ℝ} (hx : x ∈ J u S) (hs : Suff u v S x) (hf : Fl fl x) :
    ¬ Fails u v fl S := by
  rintro ⟨a, ha, hfa⟩
  refine ha.2 x hx ⟨?_, Fl fl, by simp [tests], hf, hfa⟩
  intro P hP _
  simp only [tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hs
  · trivial
  · trivial
  · exact hf

theorem fails_of {S : Finset L} {x : L → ℝ} (hx : x ∈ J u S) (hs : Suff u v S x) (hf : ¬ Fl fl x)
    (hno : ∀ y ∈ J u S, Fl fl y → ¬ Suff u v S y) : Fails u v fl S := by
  refine ⟨x, ⟨hx, ?_⟩, hf⟩
  rintro b hb ⟨hall, P, hP, hPb, hPm⟩
  simp only [tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hPm hs
  · exact hPm trivial
  · exact hPm trivial
  · exact hno b hb hPb (hall _ (by simp [tests]) hs)

noncomputable def pt (c : L) : L → ℝ := by classical exact fun c' => if c' = c then 1 else 0

omit [Fintype L] in
theorem pt_self (c : L) : pt c c = 1 := by simp [pt]
omit [Fintype L] in
theorem pt_ne {c c' : L} (h : c' ≠ c) : pt c c' = 0 := by simp [pt, h]
theorem E_pt (c : L) (g : L → ℝ) : E (pt c) g = g c := by classical simp [E, pt]
theorem E_add (x y g : L → ℝ) : E (x + y) g = E x g + E y g := by
  simp [E, add_mul, Finset.sum_add_distrib]
theorem E_smul (a : ℝ) (x g : L → ℝ) : E (a • x) g = a * E x g := by
  simp [E, Finset.mul_sum, mul_assoc]
theorem sum_pt (c : L) : ∑ c', pt c c' = 1 := by classical simp [pt]

theorem isDraw_pt {S : Finset L} {c : L} (hc : c ∈ S) : IsDraw S (pt c) := by
  classical
  refine ⟨fun c' => by unfold pt; split <;> norm_num, fun c' h => pt_ne ?_, sum_pt c⟩
  rintro rfl; exact h hc

theorem eq_pt {g : L → Fin 3 → ℝ} {S : Finset L} {y : L → ℝ} {c : L} (hy : IsDraw S y) (w : Fin 3 → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hmax : ∀ c', 0 < y c' → c' ≠ c → ∑ k, w k * g c' k < ∑ k, w k * g c k)
    (h : Ge g y (pt c)) : y = pt c := by
  classical
  have h1 : ∑ k, w k * g c k ≤ ∑ c', y c' * ∑ k, w k * g c' k := by
    calc ∑ k, w k * g c k ≤ ∑ k, w k * E y (fun c => g c k) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (by simpa [E_pt] using h k) (hw k))
      _ = _ := by
          simp only [E, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h2 : ∑ c', y c' * (∑ k, w k * g c k - ∑ k, w k * g c' k) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [hy.2.2]; linarith
  have h3 : ∀ c' ∈ Finset.univ, 0 ≤ y c' * (∑ k, w k * g c k - ∑ k, w k * g c' k) := by
    intro c' _
    rcases (hy.1 c').eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · by_cases hc : c' = c
      · subst hc; simp
      · exact mul_nonneg h0.le (by linarith [hmax c' h0 hc])
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm h2 (Finset.sum_nonneg h3))
  have h5 : ∀ c', c' ≠ c → y c' = 0 := by
    intro c' hc
    by_contra hne
    have h0 := lt_of_le_of_ne (hy.1 c') (Ne.symm hne)
    have := h4 c' (Finset.mem_univ _)
    have := hmax c' h0 hc
    nlinarith
  funext c'
  by_cases hc : c' = c
  · subst hc
    have := hy.2.2
    rw [Finset.sum_eq_single c' (fun b _ hb => h5 b hb) (by simp)] at this
    rw [this, pt_self]
  · rw [h5 c' hc, pt_ne hc]

theorem pt_J {S : Finset L} {c : L} (hc : c ∈ S) (w : Fin 3 → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hmax : ∀ c' ∈ S, c' ≠ c → ∑ k, w k * u c' k < ∑ k, w k * u c k) : pt c ∈ J u S := by
  refine ⟨isDraw_pt hc, fun y hy ⟨h1, h2⟩ => h2 ?_⟩
  rw [eq_pt hy w hw (fun c' h0 hne => hmax c' (by by_contra hn; rw [hy.2.1 c' hn] at h0; exact lt_irrefl _ h0) hne) h1]
  exact fun _ => le_rfl

theorem no_gain {S : Finset L} {x : L → ℝ} (hx : x ∈ J u S) (e : L → ℝ) (h0 : ∀ c, 0 ≤ x c + e c)
    (hS : ∀ c, c ∉ S → e c = 0) (hs : ∑ c, e c = 0) (hk : ∀ k, 0 ≤ E e (fun c => u c k)) (k : Fin 3) :
    E e (fun c => u c k) ≤ 0 := by
  by_contra hc; push Not at hc
  refine hx.2 (x + e) ⟨h0, fun c hc => by simp [hx.1.2.1 c hc, hS c hc], ?_⟩ ⟨fun k => ?_, fun h => ?_⟩
  · simp [Finset.sum_add_distrib, hs, hx.1.2.2]
  · rw [E_add]; linarith [hk k]
  · have := h k; rw [E_add] at this; linarith

theorem zero_of_beaten {S : Finset L} {x : L → ℝ} (hx : x ∈ J u S) {b c : L} (hc : c ∈ S)
    (h1 : ∀ k, u b k ≤ u c k) {k : Fin 3} (h2 : u b k < u c k) : x b = 0 := by
  classical
  by_contra hne
  have hb0 := lt_of_le_of_ne (hx.1.1 b) (Ne.symm hne)
  have hbS : b ∈ S := by by_contra h; exact hne (hx.1.2.1 b h)
  have hbc : b ≠ c := by rintro rfl; exact lt_irrefl _ h2
  have hE : ∀ k, E (x b • pt c + (-x b) • pt b) (fun c => u c k) = x b * (u c k - u b k) := fun k => by
    rw [E_add, E_smul, E_smul, E_pt, E_pt]; ring
  have := no_gain hx (x b • pt c + (-x b) • pt b) (fun a => ?_) (fun a ha => ?_) ?_ (fun k => ?_) k
  · rw [hE] at this; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h; rw [pt_self, pt_ne hbc]; linarith
    · rw [pt_ne h]; have := hx.1.1 a
      by_cases h' : a = c
      · subst h'; rw [pt_self]; linarith
      · rw [pt_ne h']; linarith
  · have h3 : a ≠ b := by rintro rfl; exact ha hbS
    have h4 : a ≠ c := by rintro rfl; exact ha hc
    simp [pt_ne h3, pt_ne h4]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pt]
  · rw [hE]; exact mul_nonneg hb0.le (by linarith [h1 k])

theorem zero_of_guard {S : Finset L} {x : L → ℝ} (hx : x ∈ J u S) {a b c : L} (hc : c ∈ S) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (h1 : ∀ k, u a k + u b k ≤ 2 * u c k) {k : Fin 3}
    (h2 : u a k + u b k < 2 * u c k) : x a = 0 ∨ x b = 0 := by
  classical
  by_contra hne; push Not at hne
  have ha0 := lt_of_le_of_ne (hx.1.1 a) (Ne.symm hne.1)
  have hb0 := lt_of_le_of_ne (hx.1.1 b) (Ne.symm hne.2)
  have haS : a ∈ S := by by_contra h; exact hne.1 (hx.1.2.1 a h)
  have hbS : b ∈ S := by by_contra h; exact hne.2 (hx.1.2.1 b h)
  set t := min (x a) (x b) with ht
  have ht0 : 0 < t := lt_min ha0 hb0
  have hta : t ≤ x a := min_le_left _ _
  have htb : t ≤ x b := min_le_right _ _
  have hE : ∀ k, E ((2 * t) • pt c + ((-t) • pt a + (-t) • pt b)) (fun c => u c k)
      = t * (2 * u c k - (u a k + u b k)) := fun k => by
    rw [E_add, E_add, E_smul, E_smul, E_smul, E_pt, E_pt, E_pt]; ring
  have := no_gain hx ((2 * t) • pt c + ((-t) • pt a + (-t) • pt b)) (fun d => ?_) (fun d hd => ?_) ?_ (fun k => ?_) k
  · rw [hE] at this; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1.1 d
    by_cases h : d = a
    · subst h; rw [pt_self, pt_ne hab, pt_ne hca.symm]; linarith
    · by_cases h' : d = b
      · subst h'; rw [pt_self, pt_ne h, pt_ne hcb.symm]; linarith
      · rw [pt_ne h, pt_ne h']
        by_cases h'' : d = c
        · subst h''; rw [pt_self]; linarith
        · rw [pt_ne h'']; linarith
  · have h3 : d ≠ a := by rintro rfl; exact hd haS
    have h4 : d ≠ b := by rintro rfl; exact hd hbS
    have h5 : d ≠ c := by rintro rfl; exact hd hc
    simp [pt_ne h3, pt_ne h4, pt_ne h5]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pt]; ring
  · rw [hE]; exact mul_nonneg ht0.le (by linarith [h1 k])

end General

section Rows

variable {P : Type} {a d : ℕ} (F : NF P a d)

theorem cert_B (l : P × Bool) (c : NF.Law F) (h1 : c ≠ .B l) (h2 : c ≠ .X l) :
    2 * F.r l * (F.u c).2.1 + (F.u c).2.2 < 2 * F.r l * (F.u (.B l)).2.1 + (F.u (.B l)).2.2 := by
  have hr := F.r_pos l
  have other : ∀ b, b ≠ l → 1 ≤ (F.r l - F.r b) ^ 2 := fun b hb => by
    have : F.r l - F.r b ≠ 0 := fun h => hb (F.r_inj (by linarith))
    have := Int.one_le_abs this
    rw [← sq_abs]; nlinarith
  have hM := F.M_ge
  cases c with
  | U t =>
    have hi := F.idx_ge t
    simp only [NF.u, NF.z]
    nlinarith [sq_nonneg (F.r l - F.M * F.idx t), mul_nonneg (by linarith : 0 ≤ F.M) (by linarith : 0 ≤ F.idx t)]
  | B b => have := other b (by rintro rfl; exact h1 rfl); simp only [NF.u, NF.z]; nlinarith
  | X b => have := other b (by rintro rfl; exact h2 rfl); simp only [NF.u, NF.z]; nlinarith
  | G p =>
    have a1 := F.idx_ge p.1.1; have a2 := F.idx_ge p.1.2
    have b1 : F.M ≤ F.M * F.idx p.1.1 := by nlinarith
    have b2 : F.M ≤ F.M * F.idx p.1.2 := by nlinarith
    simp only [NF.u, NF.z]
    nlinarith [sq_nonneg (F.r l - F.M * F.idx p.1.1), sq_nonneg (F.r l - F.M * F.idx p.1.2)]

theorem cert_U [DecidableEq P] (t : NF.Term P a) (c : NF.Law F) (h1 : c ≠ .U t) (h2 : ∀ b ∈ F.neg' t, c ≠ .X b) :
    (4 * F.N + 3) * (F.u c).1 + 2 * (F.M * F.idx t) * (F.u c).2.1 + (F.u c).2.2 <
      (4 * F.N + 3) * (F.u (.U t)).1 + 2 * (F.M * F.idx t) * (F.u (.U t)).2.1 + (F.u (.U t)).2.2 := by
  have hM := F.M_ge; have hi := F.idx_ge t; have hm := F.m_pos
  have hiN : F.M * F.idx t + 1 ≤ F.N := by
    have : F.M * F.idx t ≤ F.M * F.m := mul_le_mul_of_nonneg_left (F.idx_le t) (by linarith)
    unfold NF.N; linarith

  have term : ∀ t', t' ≠ t →
      2 ≤ (F.M * F.idx t - F.M * F.idx t') ^ 2 + 2 * (F.M * F.idx t') - 2 * (F.M * F.idx t) := fun t' ht => by
    have h0 : F.idx t - F.idx t' ≠ 0 := fun h => ht (F.idx_inj (by linarith))
    have h3 := Int.one_le_abs h0
    have h4 : F.M ≤ |F.M * F.idx t - F.M * F.idx t'| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ F.M)]; nlinarith
    have h5 := le_abs_self (F.M * F.idx t - F.M * F.idx t')
    rw [← sq_abs]; nlinarith
  cases c with
  | U t' =>
    have := term t' (by rintro rfl; exact h1 rfl)
    simp only [NF.u, NF.z]; nlinarith
  | B b =>
    simp only [NF.u, NF.z]; nlinarith [sq_nonneg (F.M * F.idx t - F.r b)]
  | X b =>
    obtain ⟨h3, h4⟩ := F.r_bounds b
    have h0 : F.idx t - F.idx (.abs b.1) ≠ 0 := fun h => by
      have : t = .abs b.1 := F.idx_inj (by linarith)
      subst this
      exact h2 b (by obtain ⟨k, s⟩ := b; cases s <;> simp [NF.neg']) rfl
    have h5 := Int.one_le_abs h0
    have h6 : F.M ≤ |F.M * F.idx t - F.M * F.idx (.abs b.1)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ F.M)]; nlinarith
    have h7 : F.M - 1 ≤ |F.M * F.idx t - F.r b| := by
      have := abs_sub_abs_le_abs_sub (F.M * F.idx t - F.M * F.idx (.abs b.1)) (F.r b - F.M * F.idx (.abs b.1))
      rw [abs_of_nonneg (by linarith : 0 ≤ F.r b - F.M * F.idx (.abs b.1))] at this
      have e : F.M * F.idx t - F.M * F.idx (.abs b.1) - (F.r b - F.M * F.idx (.abs b.1)) = F.M * F.idx t - F.r b := by
        ring
      rw [e] at this; linarith
    have h8 : (F.M - 1) ^ 2 ≤ (F.M * F.idx t - F.r b) ^ 2 := by
      rw [← sq_abs (F.M * F.idx t - F.r b)]; nlinarith
    have h9 : 2 * (F.M * F.idx t) + 2 ≤ (F.M - 1) ^ 2 := by
      have e1 : F.M * F.idx t ≤ F.M * F.m := mul_le_mul_of_nonneg_left (F.idx_le t) (by linarith)
      have e2 : 2 * (F.m : ℤ) + 3 ≤ F.M := by have := F.M_big; have : F.M = 4 * (F.m : ℤ) ^ 2 + 4 := rfl; nlinarith
      nlinarith
    simp only [NF.u, NF.z]; nlinarith
  | G p =>
    have a1 := F.idx_ge p.1.1; have a2 := F.idx_ge p.1.2
    have hne : p.1.1 ≠ p.1.2 := fun h => by have := p.2; rw [h] at this; exact lt_irrefl _ this
    have g : ∀ t', 0 ≤ (F.M * F.idx t - F.M * F.idx t') ^ 2 + 2 * (F.M * F.idx t') - 2 * (F.M * F.idx t) := by
      intro t'
      by_cases h : t' = t
      · subst h; simp
      · linarith [term t' h]
    simp only [NF.u, NF.z]
    by_cases h : p.1.1 = t
    · have := term p.1.2 (by rw [← h]; exact hne.symm)
      rw [h]; nlinarith
    · have := term p.1.1 h; have := g p.1.2; nlinarith

theorem cert_first (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ a + d) (c : NF.Law F)
    (hU : ∀ t, c = .U t → F.idx t ≠ i) (hB : ∀ b j, c = .B b → F.occ b = some j → (j.val : ℤ) + 1 ≠ i) :
    (F.v c).1 + 2 * i * (F.v c).2.1 < F.A i + 2 * i * (2 * F.M * i) := by
  have hM := F.M_ge; have hm := F.m_eq; have hb := F.M_big; have hm1 := F.m_pos
  have him : i ≤ F.m := by omega
  have peak : ∀ i', i' ≠ i → F.A i' + 2 * i * (2 * F.M * i') + 2 * F.M ≤ F.A i + 2 * i * (2 * F.M * i) := by
    intro i' h
    have h0 : i - i' ≠ 0 := fun h' => h (by linarith)
    have h3 : 1 ≤ (i - i') ^ 2 := by have := Int.one_le_abs h0; rw [← sq_abs]; nlinarith
    unfold NF.A; nlinarith
  have him2 : i * (F.m : ℤ) ≤ (F.m : ℤ) ^ 2 := by nlinarith
  have low : ∀ t : ℤ, t ≤ F.N → 2 * i * (2 * t) < F.A i + 2 * i * (2 * F.M * i) := by
    intro t ht
    have h3 : i * t ≤ i * F.N := mul_le_mul_of_nonneg_left ht (by linarith)
    have h4 : i * F.N = F.M * (i * F.m) + i * F.m := by unfold NF.N; ring
    have h5 : F.A i + 2 * i * (2 * F.M * i) = 2 * F.M * ((F.m : ℤ) ^ 2 + 1 + i ^ 2) := by unfold NF.A; ring
    rw [h5]; nlinarith [mul_nonneg (by linarith : 0 ≤ F.M) (sq_nonneg ((F.m : ℤ) - i))]
  cases c with
  | U t =>
    cases t with
    | orig j => have := peak _ (hU _ rfl); simp only [NF.v]; simp only [NF.idx] at this; linarith
    | abs k => have := peak _ (hU _ rfl); simp only [NF.v]; simp only [NF.idx] at this; linarith
    | cyc k => have := low _ (F.t_le k); simp only [NF.v]; linarith
  | B b =>
    cases h : F.occ b with
    | none => have := low _ (F.t_le (F.cy b)); simp only [NF.v, NF.bo, h]; linarith
    | some j =>
      have h3 := peak _ (hB b j rfl h)
      have h4 := F.lk_of_occ h
      have h5 := F.numd (F.cy b)
      simp only [NF.v]; rw [F.bo_of_some h, NF.t, h4]
      have h6 : i * ((F.num (F.cy b) : ℤ) + 1) ≤ (F.m : ℤ) ^ 2 := by
        have : i * ((F.num (F.cy b) : ℤ) + 1) ≤ i * F.m := mul_le_mul_of_nonneg_left (by have := F.pos; omega) (by linarith)
        linarith
      nlinarith
  | X b => have := low 0 (by linarith [F.N_pos]); simp only [NF.v]; linarith
  | G p => have := low 0 (by linarith [F.N_pos]); simp only [NF.v]; linarith

theorem cert_cyc [Fintype P] [DecidableEq P] (k : P) (c : NF.Law F) (hU : c ≠ .U (.cyc k)) (hB : ∀ b ∈ F.pos' (.cyc k), c ≠ .B b) :
    2 * F.t k * (F.v c).2.1 + (F.v c).2.2 < 2 * F.t k * (2 * F.t k) + F.z (F.t k) := by
  have ht := F.t_pos k; have htN := F.t_le k; have hM := F.M_ge
  have other : ∀ k', k' ≠ k → 1 ≤ (F.t k - F.t k') ^ 2 := fun k' h => by
    have : F.t k - F.t k' ≠ 0 := fun h' => h (F.t_inj (by linarith))
    have := Int.one_le_abs this
    rw [← sq_abs]; nlinarith
  have low : ∀ i : ℤ, F.M * i ≤ F.N → 2 * F.t k * (2 * F.M * i) < 2 * F.t k * (2 * F.t k) + F.z (F.t k) := by
    intro i hi
    have : F.t k * (F.M * i) ≤ F.t k * F.N := mul_le_mul_of_nonneg_left hi (by linarith)
    unfold NF.z; nlinarith [sq_nonneg (F.N - F.t k)]
  have lowT : ∀ t : NF.Term P a, F.M * F.idx t ≤ F.N := fun t => by
    have : F.M * F.idx t ≤ F.M * F.m := mul_le_mul_of_nonneg_left (F.idx_le t) (by linarith)
    have := F.m_pos; unfold NF.N; linarith
  cases c with
  | U t =>
    cases t with
    | orig j => have := low _ (lowT (.orig j)); simp only [NF.v]; simp only [NF.idx] at this; linarith
    | abs k' => have := low _ (lowT (.abs k')); simp only [NF.v]; simp only [NF.idx] at this; linarith
    | cyc k' =>
      have := other k' (by rintro rfl; exact hU rfl)
      simp only [NF.v, NF.z]; nlinarith
  | B b =>
    have := other (F.cy b) (fun h => hB b (F.mem_cyc h) rfl)
    simp only [NF.v, NF.z]; nlinarith
  | X b => have := F.z_t k; simp only [NF.v]; nlinarith
  | G p => have := F.z_t k; simp only [NF.v]; nlinarith

def cumW (c : NF.Law F) : Fin 3 → ℝ :=
  ![(F.w c 0 : ℝ), F.w c 0 + F.w c 1, F.w c 0 + F.w c 1 + F.w c 2]

def cumS (c : NF.Law F) : Fin 3 → ℝ :=
  ![-(F.l c 0 : ℝ), -(F.l c 0 + F.l c 1), -(F.l c 0 + F.l c 1 + F.l c 2)]

theorem cumW_eq (c : NF.Law F) : cumW F c =
    ![((F.u c).1 : ℝ), (F.K : ℝ) + (F.u c).2.1, 3 * (F.K : ℝ) + (F.u c).2.2] := by
  simp only [cumW, NF.w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  congr 1; congr 1
  · ring
  · congr 1; ring

theorem cumS_eq (c : NF.Law F) : cumS F c =
    ![-3 * (F.K : ℝ) + (F.v c).1, -5 * (F.K : ℝ) + (F.v c).2.1, -6 * (F.K : ℝ) + (F.v c).2.2] := by
  simp only [cumS, NF.l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  congr 1
  · ring
  · congr 1
    · ring
    · congr 1; ring

theorem wlt {c c' : NF.Law F} {x y z : ℤ}
    (h : x * (F.u c').1 + y * (F.u c').2.1 + z * (F.u c').2.2 < x * (F.u c).1 + y * (F.u c).2.1 + z * (F.u c).2.2) :
    ∑ k, (![(x : ℝ), y, z] : Fin 3 → ℝ) k * cumW F c' k < ∑ k, (![(x : ℝ), y, z] : Fin 3 → ℝ) k * cumW F c k := by
  rw [cumW_eq, cumW_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have : (x * (F.u c').1 + y * (F.u c').2.1 + z * (F.u c').2.2 : ℝ) < x * (F.u c).1 + y * (F.u c).2.1 + z * (F.u c).2.2 := by
    exact_mod_cast h
  linarith

theorem slt {c c' : NF.Law F} {x y z : ℤ}
    (h : x * (F.v c').1 + y * (F.v c').2.1 + z * (F.v c').2.2 < x * (F.v c).1 + y * (F.v c).2.1 + z * (F.v c).2.2) :
    ∑ k, (![(x : ℝ), y, z] : Fin 3 → ℝ) k * cumS F c' k < ∑ k, (![(x : ℝ), y, z] : Fin 3 → ℝ) k * cumS F c k := by
  rw [cumS_eq, cumS_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have : (x * (F.v c').1 + y * (F.v c').2.1 + z * (F.v c').2.2 : ℝ) < x * (F.v c).1 + y * (F.v c).2.1 + z * (F.v c).2.2 := by
    exact_mod_cast h
  linarith

theorem w3_nonneg {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (k : Fin 3) :
    0 ≤ (![(x : ℝ), y, z] : Fin 3 → ℝ) k := by
  fin_cases k <;> simp <;> assumption

variable [Fintype P] [DecidableEq P]

def FailsD (S : Finset (NF.Law F)) : Prop := Fails (cumW F) (cumS F) (fun c => 1 ≤ F.w c 0) S

theorem B_zero {s : Finset (P × Bool)} {x : NF.Law F → ℝ} (hx : x ∈ J (cumW F) (F.gadget.menu s)) {b : P × Bool}
    (hb : b ∈ s) : x (.B b) = 0 := by
  refine zero_of_beaten hx (c := .X b) (F.gadget.X_mem.2 hb) (fun k => ?_) (k := 0) ?_
  · rw [cumW_eq, cumW_eq]; fin_cases k <;> simp [NF.u]
  · rw [cumW_eq, cumW_eq]; simp [NF.u]

theorem not_fails {s : Finset (P × Bool)} {t : NF.Term P a} (h : F.gadget.TermTrue t s) :
    ¬ FailsD F (F.gadget.menu s) := by
  obtain ⟨hpos, hneg⟩ := h
  have hM := F.M_ge; have hi := F.idx_ge t; have hN := F.N_pos
  have hJ : pt (.U t) ∈ J (cumW F) (F.gadget.menu s) := by
    refine pt_J (F.gadget.U_mem s t) _ (w3_nonneg (x := 4 * F.N + 3) (y := 2 * (F.M * F.idx t)) (z := 1)
      (by linarith) (by nlinarith) (by norm_num)) (fun c hc hne => wlt F ?_)
    have := cert_U F t c hne (by
      rintro b hb rfl
      exact hneg b hb (F.gadget.X_mem.1 hc))
    linarith
  refine not_fails_of hJ ?_ ?_
  ·
    intro y hy ⟨h1, h2⟩
    exfalso
    have hB : ∀ b ∈ F.pos' t, ∀ c, 0 < y c → c ≠ .B b := by
      rintro b hb c hc rfl
      rw [B_zero F hy (hpos hb)] at hc; exact lt_irrefl _ hc
    have e : y = pt (.U t) := by
      have first : 1 ≤ F.idx t → F.idx t ≤ a + d → F.v (.U t) = (F.A (F.idx t), 2 * F.M * F.idx t, 0) →
          (∀ b j, F.occ b = some j → (j.val : ℤ) + 1 = F.idx t → b ∈ F.pos' t) → y = pt (.U t) := by
        intro i1 i2 hv hocc
        refine eq_pt hy.1 _ (w3_nonneg (x := 1) (y := 2 * F.idx t) (z := 0) (by norm_num) (by linarith) le_rfl)
          (fun c hc hne => slt F ?_) h1
        have := cert_first F (F.idx t) i1 i2 c (by rintro t' rfl h; exact hne (by rw [F.idx_inj h]))
          (fun b j hcb ho hj => hB b (hocc b j ho hj) c hc hcb)
        rw [hv]; simp only; linarith
      cases t with
      | orig i =>
        refine first hi (by have := i.2; simp only [NF.idx]; omega) (by simp only [NF.v, NF.idx]) (fun b j ho hj => ?_)
        have : j = i := by simp only [NF.idx] at hj; ext; omega
        subst this; exact F.mem_orig.2 ho
      | abs k =>
        refine first hi (by have := F.numd k; simp only [NF.idx]; omega) (by simp only [NF.v, NF.idx]) (fun b j ho hj => ?_)
        exfalso; have := j.2; simp only [NF.idx] at hj; omega
      | cyc k =>
        refine eq_pt hy.1 _ (w3_nonneg (x := 0) (y := 2 * F.t k) (z := 1) le_rfl (by linarith [F.t_pos k]) (by norm_num))
          (fun c hc hne => slt F ?_) h1
        have := cert_cyc F k c hne (fun b hb => hB b hb c hc)
        have e : F.v (.U (.cyc k)) = (0, 2 * F.t k, F.z (F.t k)) := rfl
        rw [e]; simp only; linarith
    exact h2 (by rw [e]; exact fun _ => le_rfl)
  · intro c hc
    by_cases h : c = .U t
    · subst h; simp [NF.w, NF.u]
    · rw [pt_ne h] at hc; exact absurd hc (lt_irrefl _)

theorem fails {s : Finset (P × Bool)} (h : ∀ t, ¬ F.gadget.TermTrue t s) {l : P × Bool} (hl : l ∉ s)
    (hp : ∀ b ∈ F.pos' (.cyc (F.cy l)), b ≠ l → b ∈ s) : FailsD F (F.gadget.menu s) := by
  have hBJ : ∀ b, b ∉ s → pt (.B b) ∈ J (cumW F) (F.gadget.menu s) := by
    intro b hb
    refine pt_J (F.gadget.B_mem s b) _ (w3_nonneg (x := 0) (y := 2 * F.r b) (z := 1) le_rfl
      (by linarith [F.r_pos b]) (by norm_num)) (fun c hc hne => wlt F ?_)
    have := cert_B F b c hne (by rintro rfl; exact hb (F.gadget.X_mem.1 hc))
    linarith
  refine fails_of (hBJ l hl) ?_ ?_ ?_
  · intro y hy ⟨h1, h2⟩
    exfalso
    have e : y = pt (.B l) := by
      refine eq_pt hy.1 _ (w3_nonneg (x := 0) (y := 2 * F.t (F.cy l)) (z := 1) le_rfl
        (by linarith [F.t_pos (F.cy l)]) (by norm_num)) (fun c hc hne => slt F ?_) h1
      have e : F.v (.B l) = (F.bo l, 2 * F.t (F.cy l), F.z (F.t (F.cy l)) + 1) := rfl
      rw [e]; simp only
      by_cases hc' : c = .U (.cyc (F.cy l))
      · subst hc'; simp only [NF.v]; linarith
      · have := cert_cyc F (F.cy l) c hc' (by
          rintro b hb rfl
          by_cases hbl : b = l
          · subst hbl; exact hne rfl
          · rw [B_zero F hy (hp b hb hbl)] at hc; exact lt_irrefl _ hc)
        linarith
    exact h2 (by rw [e]; exact fun _ => le_rfl)
  · intro hf
    have := hf (.B l) (by rw [pt_self]; norm_num)
    simp [NF.w, NF.u] at this
  ·
    intro y hy hf hs
    have hyB : ∀ b, y (.B b) = 0 := by
      intro b; by_contra hne
      have := hf (.B b) (lt_of_le_of_ne (hy.1.1 _) (Ne.symm hne))
      simp [NF.w, NF.u] at this
    have hyw : E y (fun c => cumW F c 0) = 1 := by
      rw [← hy.1.2.2]; refine Finset.sum_congr rfl (fun c _ => ?_)
      cases c with
      | B b => rw [hyB]; ring
      | _ => simp [cumW, NF.w, NF.u]

    have obj : ∀ b, b ∉ s → (∀ c, 0 < y c → ∀ k, cumS F c k ≤ cumS F (.B b) k) → False := by
      intro b hb hc
      have hle : Ge (cumS F) (pt (.B b)) y := by
        intro k; rw [E_pt]
        calc E y (fun c => cumS F c k) ≤ ∑ c, y c * cumS F (.B b) k := Finset.sum_le_sum (fun c _ => by
              rcases (hy.1.1 c).eq_or_lt with h0 | h0
              · rw [← h0]; simp
              · exact mul_le_mul_of_nonneg_left (hc c h0 k) h0.le)
          _ = _ := by rw [← Finset.sum_mul, hy.1.2.2, one_mul]
      have hlt : ¬ Ge (cumS F) y (pt (.B b)) := by
        intro h3
        have h3 := h3 2
        rw [E_pt] at h3
        have : E y (fun c => cumS F c 2) ≤ ∑ c, y c * (cumS F (.B b) 2 - 1) := Finset.sum_le_sum (fun c _ => by
          rcases (hy.1.1 c).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ h0.le
            have h4 := hc c h0 1
            show cumS F c 2 ≤ _
            rw [cumS_eq, cumS_eq] at h4 ⊢
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h4 ⊢
            have hz := F.z_t (F.cy b)
            cases c with
            | B b' => rw [hyB] at h0; exact absurd h0 (lt_irrefl _)
            | X b' =>
              have : (2 : ℝ) ≤ (F.z (F.t (F.cy b)) : ℝ) := by exact_mod_cast hz
              simp only [NF.v]; push_cast; linarith
            | G p =>
              have : (2 : ℝ) ≤ (F.z (F.t (F.cy b)) : ℝ) := by exact_mod_cast hz
              simp only [NF.v]; push_cast; linarith
            | U t =>
              cases t with
              | orig i =>
                have : (2 : ℝ) ≤ (F.z (F.t (F.cy b)) : ℝ) := by exact_mod_cast hz
                simp only [NF.v]; push_cast; linarith
              | abs i =>
                have : (2 : ℝ) ≤ (F.z (F.t (F.cy b)) : ℝ) := by exact_mod_cast hz
                simp only [NF.v]; push_cast; linarith
              | cyc k =>
                have h5 : F.t k ≤ F.t (F.cy b) := by
                  have : ((2 * F.t k : ℤ) : ℝ) ≤ ((2 * F.t (F.cy b) : ℤ) : ℝ) := by
                    simp only [NF.v] at h4; linarith
                  have := (Int.cast_le (R := ℝ)).1 this; linarith
                have h6 := hc _ h0 2
                rw [cumS_eq, cumS_eq] at h6
                simp only [Matrix.cons_val] at h6
                have h7 : F.z (F.t k) ≤ F.z (F.t (F.cy b)) := by
                  have h8 : ((F.z (F.t k) : ℤ) : ℝ) ≤ ((F.z (F.t (F.cy b)) + 1 : ℤ) : ℝ) := by
                    simp only [NF.v] at h6; linarith
                  have h8 := (Int.cast_le (R := ℝ)).1 h8
                  have h9 : F.z (F.t k) - F.z (F.t (F.cy b)) = 2 * (F.t (F.cy b) ^ 2 - F.t k ^ 2) := by
                    unfold NF.z; ring
                  omega
                have : (F.z (F.t k) : ℝ) ≤ (F.z (F.t (F.cy b)) : ℝ) := by exact_mod_cast h7
                simp only [NF.v]; push_cast; linarith)
        rw [← Finset.sum_mul, hy.1.2.2, one_mul] at this
        linarith
      have := hs _ (hBJ b hb) ⟨hle, hlt⟩ 0
      have h4 := hs _ (hBJ b hb) ⟨hle, hlt⟩

      refine (hBJ b hb).2 y hy.1 ⟨h4, fun h5 => ?_⟩
      have h6 := h5 0
      rw [E_pt, hyw] at h6
      simp [cumW, NF.w, NF.u] at h6
      norm_num at h6

    have zero : ∀ b (c : NF.Law F), F.v c = (0, 0, 0) → ∀ k, cumS F c k ≤ cumS F (.B b) k := by
      intro b c hc k
      have h1 : (0 : ℝ) ≤ F.bo b := by exact_mod_cast F.bo_nonneg b
      have h2 : (1 : ℝ) ≤ F.t (F.cy b) := by exact_mod_cast F.t_pos (F.cy b)
      have h3 : (2 : ℝ) ≤ F.z (F.t (F.cy b)) := by exact_mod_cast F.z_t (F.cy b)
      rw [cumS_eq, cumS_eq, hc]
      have h4 : (0 : ℤ) ≤ F.bo b := F.bo_nonneg b
      have h5 : (0 : ℤ) ≤ F.t (F.cy b) := by linarith [F.t_pos (F.cy b)]
      fin_cases k <;> simp [NF.v] <;> linarith
    by_cases hU : ∃ t, 0 < y (.U t)
    · obtain ⟨t, ht⟩ := hU

      have hone : ∀ t', t' ≠ t → y (.U t') = 0 := by
        intro t' hne
        have key : ∀ t1 t2 : NF.Term P a, F.idx t1 < F.idx t2 → y (.U t1) = 0 ∨ y (.U t2) = 0 := by
          intro t1 t2 hlt
          have hG : NF.Law.G ⟨(t1, t2), hlt⟩ ∈ F.gadget.menu s := by
            simp only [Gadget.menu, Finset.mem_filter, Finset.mem_univ, true_and]
            left; intro b hb; exact absurd hb (by simp [NF.gadget])
          refine zero_of_guard hy hG (by intro h; injection h with h; subst h; exact lt_irrefl _ hlt)
            (by simp) (by simp) (fun k => ?_) (k := 2) ?_
          · rw [cumW_eq, cumW_eq, cumW_eq]
            fin_cases k <;> simp [NF.u, NF.z] <;> linarith
          · rw [cumW_eq, cumW_eq, cumW_eq]; simp [NF.u, NF.z]; linarith
        rcases lt_trichotomy (F.idx t') (F.idx t) with h | h | h
        · exact (key _ _ h).resolve_right ht.ne'
        · exact absurd (F.idx_inj h) hne
        · exact (key _ _ h).resolve_left ht.ne'

      have hneg : ∀ b ∈ F.neg' t, b ∉ s := by
        intro b hb hbs
        have hbt := F.gadget.UJ2 t b hb
        rw [show F.gadget.X b = NF.Law.X b from rfl, show F.gadget.U t = NF.Law.U t from rfl, F.beats_iff] at hbt
        obtain ⟨⟨e1, e2, e3⟩, e4⟩ := hbt
        have r1 : ((F.u (.U t)).1 : ℝ) ≤ (F.u (.X b)).1 := by exact_mod_cast e1
        have r2 : ((F.u (.U t)).2.1 : ℝ) ≤ (F.u (.X b)).2.1 := by exact_mod_cast e2
        have r3 : ((F.u (.U t)).2.2 : ℝ) ≤ (F.u (.X b)).2.2 := by exact_mod_cast e3
        have hle : ∀ k, cumW F (.U t) k ≤ cumW F (.X b) k := by
          intro k; rw [cumW_eq, cumW_eq]; fin_cases k <;> simp <;> assumption
        have : ∃ k, cumW F (.U t) k < cumW F (.X b) k := by
          by_contra hc; push Not at hc
          have c1 := hc 0; have c2 := hc 1; have c3 := hc 2
          rw [cumW_eq, cumW_eq] at c1 c2 c3
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c1 c2 c3
          exact e4 ⟨by exact_mod_cast c1, by have : ((F.u (.X b)).2.1 : ℝ) ≤ (F.u (.U t)).2.1 := by linarith
                                             exact_mod_cast this,
            by have : ((F.u (.X b)).2.2 : ℝ) ≤ (F.u (.U t)).2.2 := by linarith
               exact_mod_cast this⟩
        obtain ⟨k, hk⟩ := this
        exact ht.ne' (zero_of_beaten hy (F.gadget.X_mem.2 hbs) hle hk)
      have hps : ¬ F.pos' t ⊆ s := fun hp => h t ⟨hp, hneg⟩
      obtain ⟨b, hb, hbs⟩ := Finset.not_subset.1 hps
      refine obj b hbs (fun c hc k => ?_)
      cases c with
      | B b' => rw [hyB] at hc; exact absurd hc (lt_irrefl _)
      | X b' => exact zero b _ rfl k
      | G p => exact zero b _ rfl k
      | U t' =>
        have : t' = t := by by_contra hne; rw [hone t' hne] at hc; exact lt_irrefl _ hc
        subst this
        have hbt := F.gadget.OB t' b hb
        rw [show F.gadget.B b = NF.Law.B b from rfl, show F.gadget.U t' = NF.Law.U t' from rfl, F.sup_iff] at hbt
        obtain ⟨⟨e1, e2, e3⟩, _⟩ := hbt
        have r1 : ((F.v (.U t')).1 : ℝ) ≤ (F.v (.B b)).1 := by exact_mod_cast e1
        have r2 : ((F.v (.U t')).2.1 : ℝ) ≤ (F.v (.B b)).2.1 := by exact_mod_cast e2
        have r3 : ((F.v (.U t')).2.2 : ℝ) ≤ (F.v (.B b)).2.2 := by exact_mod_cast e3
        rw [cumS_eq, cumS_eq]; fin_cases k <;> simp <;> assumption
    · push Not at hU
      refine obj l hl (fun c hc k => ?_)
      cases c with
      | B b' => rw [hyB] at hc; exact absurd hc (lt_irrefl _)
      | X b' => exact zero l _ rfl k
      | G p => exact zero l _ rfl k
      | U t' => exact absurd hc (not_lt.2 (hU t'))

end Rows

variable {n a : ℕ} (T : Fin (a + 1) → Finset (Fin n × Bool))

theorem fails_iff_pure (hn : 0 < n) (s : Finset ((Fin n × Fin (4 * (a + 1))) × Bool)) :
    FailsD (DNF.nf T) (DNF.menu T s) ↔ (DNF.nf T).C.Fails (DNF.menu T s) := by
  constructor
  · intro h
    rw [DNF.menu, Gadget.fails_iff_none]
    exact fun t ht => not_fails (DNF.nf T) ht h
  · intro h
    obtain ⟨v, rfl, _⟩ := (DNF.fails_iff T s).1 h
    rw [DNF.menu, Gadget.fails_iff_none] at h
    set x : Fin n := ⟨0, hn⟩
    refine fails (DNF.nf T) h (l := ((x, 0), !v x)) (by rw [DNF.mem_enc]; simp) (fun b hb hne => ?_)
    rw [DNF.mem_enc]

    have hx : b.1.1 = x := by
      have h1 : ∀ k : Fin n × Fin (4 * (a + 1)), ((DNF.nf T).nxt k).1 = k.1 := fun _ => rfl
      have h2 : ((DNF.nf T).cy ((x, 0), !v x)).1 = x := by
        unfold NF.cy; split
        · rfl
        · have := h1 ((DNF.nf T).nxt.symm (x, 0)); rw [Equiv.apply_symm_apply] at this; exact this.symm
      simp only [NF.pos', Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact h2
      · exact (h1 _).trans h2
    rw [hx]
    by_contra hc
    have hs : b.2 = !v x := by cases h1 : b.2 <;> cases h2 : v x <;> simp_all
    refine hne ?_
    have hcy := (DNF.nf T).cy_of_mem hb
    obtain ⟨k, σ⟩ := b
    simp only at hs; subst hs
    unfold NF.cy at hcy
    cases hv : v x with
    | true => rw [hv] at hcy; simp at hcy; rw [hcy]
    | false => rw [hv] at hcy; simp at hcy; rw [hcy]

theorem fails_iff (hn : 0 < n) (s : Finset ((Fin n × Fin (4 * (a + 1))) × Bool)) :
    FailsD (DNF.nf T) (DNF.menu T s) ↔ ∃ v, s = DNF.enc v ∧ ∀ i, ¬ DNF.Holds T v i :=
  (fails_iff_pure T hn s).trans (DNF.fails_iff T s)

theorem exists_fails_iff (hn : 0 < n) : (∃ s, FailsD (DNF.nf T) (DNF.menu T s)) ↔ ∃ v, ∀ i, ¬ DNF.Holds T v i := by
  simp only [fails_iff_pure T hn]; exact DNF.exists_fails_iff T

open Quant in

theorem commit_iff {k nz t : ℕ} (hk : 0 < k) (Φ : Fin (t + 1) → Finset ((Fin k ⊕ Fin nz) × Bool)) :
    (∃ Q : Finset (Bit k nz t), ∑ b ∈ Q, price b ≤ k ∧
      ∀ s, Q ⊆ s → ¬ FailsD (DNF.nf (Quant.T Φ)) (DNF.menu (Quant.T Φ) s)) ↔
    ∃ x, ∀ z, True' Φ x z := by
  have hn : 0 < Fintype.card (V k nz) := by
    rw [Fintype.card_pos_iff]; exact ⟨.inl (.inl ⟨0, hk⟩)⟩
  simp only [fails_iff_pure _ hn]; exact Quant.commit_iff Φ

end Lex.HardnessDraws
