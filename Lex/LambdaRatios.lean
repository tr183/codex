import Lex.CostlyTransfers
import Lex.Property

open Finset

namespace Lex.LambdaRatios

open Contract

section Breakpoint

def Admitted (lam : ℝ) : Prop := 103 / 100 ≤ lam ∧ lam ≤ 4

def Passes (lam g L : ℝ) : Prop := lam * L < g

variable {lam mu g L S : ℝ}

theorem passes_iff_lt_ratio (hL : 0 < L) : Passes lam g L ↔ lam < g / L := by
  unfold Passes; rw [lt_div_iff₀ hL]

theorem passes_total_iff (hL : 0 < L) : Passes lam (S + L) L ↔ lam < 1 + S / L := by
  rw [passes_iff_lt_ratio hL, add_div, div_self hL.ne', add_comm]

theorem Passes.anti (h : Passes mu g L) (hL : 0 ≤ L) (hle : lam ≤ mu) : Passes lam g L :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hL) h

theorem holds_iff (hL : 0 < L) : (∀ lam, Admitted lam → Passes lam g L) ↔ 4 < g / L := by
  constructor
  · intro h; exact (passes_iff_lt_ratio hL).1 (h 4 ⟨by norm_num, le_rfl⟩)
  · intro h lam hl; exact (passes_iff_lt_ratio hL).2 (lt_of_le_of_lt hl.2 h)

theorem fails_iff (hL : 0 < L) : (∀ lam, Admitted lam → ¬ Passes lam g L) ↔ g / L ≤ 103 / 100 := by
  constructor
  · intro h; by_contra h'
    exact h (103 / 100) ⟨le_rfl, by norm_num⟩ ((passes_iff_lt_ratio hL).2 (not_le.1 h'))
  · intro h lam hl hp; have := (passes_iff_lt_ratio hL).1 hp; linarith [hl.1]

theorem depends_iff (hL : 0 < L) :
    ((∃ lam, Admitted lam ∧ Passes lam g L) ∧ (∃ lam, Admitted lam ∧ ¬ Passes lam g L)) ↔
      103 / 100 < g / L ∧ g / L ≤ 4 := by
  constructor
  · rintro ⟨⟨l1, h1, p1⟩, ⟨l2, h2, p2⟩⟩
    have a := (passes_iff_lt_ratio hL).1 p1
    have b : g / L ≤ l2 := not_lt.1 fun h => p2 ((passes_iff_lt_ratio hL).2 h)
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨103 / 100, ⟨le_rfl, by norm_num⟩, (passes_iff_lt_ratio hL).2 h1⟩,
      ⟨4, ⟨by norm_num, le_rfl⟩, fun hp => by have := (passes_iff_lt_ratio hL).1 hp; linarith⟩⟩

theorem passes_of_no_loss (hg : 0 < g) : Passes lam g 0 := by unfold Passes; rw [mul_zero]; exact hg

theorem small_distortion_fails {Q K d : ℝ} (hlam : 1 ≤ lam) (hd : 0 ≤ d) (hS : S ≤ Q * d ^ 2) (hL : K * d ≤ L)
    (hsmall : Q * d ≤ (lam - 1) * K) : ¬ Passes lam (S + L) L := by
  unfold Passes
  have h1 : (lam - 1) * (K * d) ≤ (lam - 1) * L := mul_le_mul_of_nonneg_left hL (by linarith)
  have h2 : Q * d * d ≤ (lam - 1) * K * d := mul_le_mul_of_nonneg_right hsmall hd
  nlinarith

theorem envelope_passes {A B t : ℝ} (hlam : 1 ≤ lam) (ht : 0 < t) (hS : B * t ≤ S)
    (hL : L ≤ A * t ^ 2) (hsmall : (lam - 1) * A * t < B) : Passes lam (S + L) L := by
  unfold Passes
  have h1 : (lam - 1) * L ≤ (lam - 1) * (A * t ^ 2) := mul_le_mul_of_nonneg_left hL (by linarith)
  have h2 : (lam - 1) * A * t * t < B * t := mul_lt_mul_of_pos_right hsmall ht
  nlinarith

theorem envelope_exists {A B t0 : ℝ} (hlam : 1 ≤ lam) (hA : 0 ≤ A) (hB : 0 < B) (ht0 : 0 < t0) :
    ∃ t, 0 < t ∧ t ≤ t0 ∧ (lam - 1) * A * t < B := by
  have hk : 0 ≤ (lam - 1) * A := mul_nonneg (by linarith) hA
  have hpos : 0 < (lam - 1) * A + 1 := by linarith
  set m := min t0 (B / (2 * ((lam - 1) * A + 1))) with hm
  have hm0 : 0 < m := lt_min ht0 (by positivity)
  have hm1 : m ≤ B / (2 * ((lam - 1) * A + 1)) := min_le_right _ _
  have h2 : ((lam - 1) * A + 1) * m ≤ B / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    rw [le_div_iff₀ (by positivity)] at hm1
    linarith
  exact ⟨m, hm0, min_le_left _ _, by nlinarith⟩

end Breakpoint

section Veil

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem not_justified_of_gain_loss [Nonempty C.State] {g L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hg : ∀ s, g ≤ gainOf C G l l' s) (hL : ∀ s, lossOf C G l l' s ≤ L) (hp : Passes lam g L) :
    ¬ C.Justified l := by
  have hc : ∀ s, lam * lossOf C G l l' s < gainOf C G l l' s := fun s =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hL s) hlam) (lt_of_lt_of_le hp (hg s))
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_costly hT hlam hl' hout (fun s => (hc s).le) ⟨s₀, hc s₀⟩

theorem gainOf_lossOf_split [DecidableEq W.Being] {A : Finset W.Being} (hA : A ⊆ G) (s : C.State)
    (hgain : ∀ b ∈ A, C.welfare l s b ≤ C.welfare l' s b)
    (hlose : ∀ b ∈ G \ A, C.welfare l' s b ≤ C.welfare l s b) :
    gainOf C G l l' s = ∑ b ∈ A, (C.welfare l' s b - C.welfare l s b) ∧
      lossOf C G l l' s = ∑ b ∈ G \ A, (C.welfare l s b - C.welfare l' s b) := by
  constructor
  · unfold gainOf
    rw [← Finset.sum_sdiff hA]
    have h1 : ∑ b ∈ G \ A, max (C.welfare l' s b - C.welfare l s b) 0 = 0 :=
      Finset.sum_eq_zero fun b hb => max_eq_right (sub_nonpos.2 (hlose b hb))
    have h2 : ∑ b ∈ A, max (C.welfare l' s b - C.welfare l s b) 0 =
        ∑ b ∈ A, (C.welfare l' s b - C.welfare l s b) :=
      Finset.sum_congr rfl fun b hb => max_eq_left (sub_nonneg.2 (hgain b hb))
    rw [h1, h2, zero_add]
  · unfold lossOf
    rw [← Finset.sum_sdiff hA]
    have h1 : ∑ b ∈ G \ A, max (C.welfare l s b - C.welfare l' s b) 0 =
        ∑ b ∈ G \ A, (C.welfare l s b - C.welfare l' s b) :=
      Finset.sum_congr rfl fun b hb => max_eq_left (sub_nonneg.2 (hlose b hb))
    have h2 : ∑ b ∈ A, max (C.welfare l s b - C.welfare l' s b) 0 = 0 :=
      Finset.sum_eq_zero fun b hb => max_eq_right (sub_nonpos.2 (hgain b hb))
    rw [h1, h2, add_zero]

theorem not_justified_of_split [Nonempty C.State] [DecidableEq W.Being] {A : Finset W.Being} {g L : ℝ} (hA : A ⊆ G)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ A, C.welfare l s b ≤ C.welfare l' s b)
    (hlose : ∀ s, ∀ b ∈ G \ A, C.welfare l' s b ≤ C.welfare l s b)
    (hg : ∀ s, ∑ b ∈ A, (C.welfare l' s b - C.welfare l s b) = g)
    (hL : ∀ s, ∑ b ∈ G \ A, (C.welfare l s b - C.welfare l' s b) = L) (hp : Passes lam g L) :
    ¬ C.Justified l :=
  not_justified_of_gain_loss hT hlam hl' hout
    (fun s => by rw [(gainOf_lossOf_split hA s (hgain s) (hlose s)).1, hg s])
    (fun s => by rw [(gainOf_lossOf_split hA s (hgain s) (hlose s)).2, hL s]) hp

theorem not_justified_of_split_lt_ratio [Nonempty C.State] [DecidableEq W.Being] {A : Finset W.Being} {g L : ℝ}
    (hA : A ⊆ G) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ A, C.welfare l s b ≤ C.welfare l' s b)
    (hlose : ∀ s, ∀ b ∈ G \ A, C.welfare l' s b ≤ C.welfare l s b)
    (hg : ∀ s, ∑ b ∈ A, (C.welfare l' s b - C.welfare l s b) = g)
    (hL : ∀ s, ∑ b ∈ G \ A, (C.welfare l s b - C.welfare l' s b) = L) (hLpos : 0 < L) (hlt : lam < g / L) :
    ¬ C.Justified l :=
  not_justified_of_split hA hT hlam hl' hout hgain hlose hg hL ((passes_iff_lt_ratio hLpos).2 hlt)

theorem exit_charge_not_justified_costly [Nonempty C.State] [DecidableEq W.Being] {A : Finset W.Being}
    {g F x : ℝ} (hA : A ⊆ G) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ A, C.welfare l s b ≤ C.welfare l' s b)
    (hlose : ∀ s, ∀ b ∈ G \ A, C.welfare l' s b ≤ C.welfare l s b)
    (hg : ∀ s, ∑ b ∈ A, (C.welfare l' s b - C.welfare l s b) = F - x)
    (hL : ∀ s, ∑ b ∈ G \ A, (C.welfare l s b - C.welfare l' s b) = g + F - x) (hg1 : x - F < g)
    (hlt : lam < (F - x) / (g + F - x)) : ¬ C.Justified l :=
  not_justified_of_split_lt_ratio hA hT hlam hl' hout hgain hlose hg hL (by linarith) hlt

theorem not_justified_of_pair [Nonempty C.State] [DecidableEq W.Being] {x y : W.Being} {a c : ℝ} (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ ({x, y} : Finset W.Being) → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ s, C.welfare l' s x - C.welfare l s x = a) (hy : ∀ s, C.welfare l s y - C.welfare l' s y = c)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : Passes lam a c) : ¬ C.Justified l := by
  have hsd : ({x, y} : Finset W.Being) \ {x} = {y} := by
    ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl; exact ⟨Or.inr rfl, fun h => hxy h.symm⟩
  refine not_justified_of_split (A := {x}) (by simp) hT hlam hl' hout (fun s b hb => ?_) (fun s b hb => ?_)
    (fun s => by rw [Finset.sum_singleton]; exact hx s)
    (fun s => by rw [hsd, Finset.sum_singleton]; exact hy s) hp
  · rw [Finset.mem_singleton] at hb; subst hb; linarith [hx s]
  · rw [hsd, Finset.mem_singleton] at hb; subst hb; linarith [hy s]

end Veil

namespace Plane

def Moves (lam : ℝ) : Set (ℝ × ℝ) := {d | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ d = (s - lam * r, r - lam * s)}

def Reached (lam a c : ℝ) : Set (ℝ × ℝ) := {v | ∃ d ∈ Moves lam, v = d ∨ v = (a, -c) + d}

def ParetoAbove (v w : ℝ × ℝ) : Prop := w.1 ≤ v.1 ∧ w.2 ≤ v.2 ∧ (w.1 < v.1 ∨ w.2 < v.2)

theorem pareto_iff {lam a c : ℝ} (hlam : 1 ≤ lam) (hc : 0 < c) :
    (∃ v ∈ Reached lam a c, ParetoAbove v 0) ↔ lam * c < a := by
  constructor
  · rintro ⟨v, ⟨d, ⟨r, s, hr, hs, rfl⟩, rfl | rfl⟩, h1, h2, h3⟩
    · simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
      have k1 := mul_nonneg (sub_nonneg.2 hlam) hr
      have k2 := mul_nonneg (sub_nonneg.2 hlam) hs
      exfalso
      rcases h3 with h3 | h3 <;> nlinarith
    · simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add] at h1 h2 h3
      by_contra hn
      have hn' : a ≤ lam * c := not_lt.1 hn
      have k2 : 0 ≤ (lam ^ 2 - 1) * s := mul_nonneg (by nlinarith) hs
      have k3 : 0 ≤ lam * (-c + (r - lam * s)) := mul_nonneg (by linarith) h2
      rcases h3 with h3 | h3
      · nlinarith
      · nlinarith [mul_pos (by linarith : (0:ℝ) < lam) h3]
  · intro h
    refine ⟨(a, -c) + (0 - lam * c, c - lam * 0), ⟨_, ⟨c, 0, hc.le, le_refl _, rfl⟩, Or.inr rfl⟩, ?_⟩
    show (0 : ℝ) ≤ a + (0 - lam * c) ∧ (0 : ℝ) ≤ -c + (c - lam * 0) ∧
      ((0 : ℝ) < a + (0 - lam * c) ∨ (0 : ℝ) < -c + (c - lam * 0))
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

theorem choosers_split {lam a c : ℝ} (hlam : 1 ≤ lam) (hc : 0 < c) (hca : c < a) (hal : a ≤ lam * c) :
    Chooser id ∧ Chooser (fun x => min x 0) ∧ id (0 : ℝ) + id 0 < id a + id (-c) ∧
      min a 0 + min (-c) 0 < min (0 : ℝ) 0 + min 0 0 ∧ ¬ ∃ v ∈ Reached lam a c, ParetoAbove v 0 := by
  refine ⟨chooser_id, chooser_min 0, by simp only [id]; linarith, ?_, fun h => ?_⟩
  · rw [min_eq_right (by linarith : (0 : ℝ) ≤ a), min_eq_left (by linarith : -c ≤ 0), min_self]; linarith
  · have := (pareto_iff hlam hc).1 h; linarith

end Plane

section Exit

noncomputable def exitLeaver (g F x : ℝ) : ℝ := if x ≤ g + F then g + F - x else 0

noncomputable def exitOthers (g F x : ℝ) : ℝ := if x ≤ g + F then x - F else 0

theorem exit_split (g F x : ℝ) : exitLeaver g F x + exitOthers g F x = if x ≤ g + F then g else 0 := by
  unfold exitLeaver exitOthers; split_ifs <;> ring

theorem exit_shelter {g F x : ℝ} (hg1 : x - F < g) (hg0 : g < 0) :
    exitLeaver g F x - exitLeaver g F F = g + F - x ∧ exitOthers g F F - exitOthers g F x = F - x ∧
      0 < g + F - x ∧ 0 < F - x := by
  have h1 : x ≤ g + F := by linarith
  have h2 : ¬ F ≤ g + F := by linarith
  simp only [exitLeaver, exitOthers, h1, h2, ↓reduceIte]
  exact ⟨by ring, by ring, by linarith, by linarith⟩

theorem exit_passes_iff {lam g F x : ℝ} (hg1 : x - F < g) :
    Passes lam (F - x) (g + F - x) ↔ lam < (F - x) / (g + F - x) :=
  passes_iff_lt_ratio (by linarith)

theorem exit_holds_iff {g F x : ℝ} (hg1 : x - F < g) :
    (∀ lam, Admitted lam → Passes lam (F - x) (g + F - x)) ↔ g < -(3 * (F - x) / 4) := by
  have hL : 0 < g + F - x := by linarith
  rw [holds_iff hL, lt_div_iff₀ hL]; constructor <;> intro h <;> linarith

theorem exit_fails_iff {g F x : ℝ} (hg1 : x - F < g) :
    (∀ lam, Admitted lam → ¬ Passes lam (F - x) (g + F - x)) ↔ -(3 * (F - x) / 103) ≤ g := by
  have hL : 0 < g + F - x := by linarith
  rw [fails_iff hL, div_le_iff₀ hL]; constructor <;> intro h <;> linarith

theorem exit_above_no_loss {g F x : ℝ} (hg : 0 ≤ g) (hgx : g + F < x) :
    exitLeaver g F F - exitLeaver g F x = g ∧ exitOthers g F F - exitOthers g F x = 0 := by
  have h1 : F ≤ g + F := by linarith
  have h2 : ¬ x ≤ g + F := by linarith
  simp only [exitLeaver, exitOthers, h1, h2, ↓reduceIte]
  exact ⟨by ring, by ring⟩

end Exit

section Verifiers

def missChance (p e : ℝ) : ℝ := p + (1 - p) * e

theorem verifier_passes_iff {lam π p e j H c : ℝ} (hD : 0 < π * (missChance p e - missChance p j) * H) :
    Passes lam c (π * (missChance p e - missChance p j) * H) ↔ lam < c / (π * ((1 - p) * (e - j)) * H) := by
  have e1 : missChance p e - missChance p j = (1 - p) * (e - j) := by unfold missChance; ring
  rw [passes_iff_lt_ratio hD, e1]

theorem verifier_not_both {lam c D : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) (hD : 0 ≤ D) :
    ¬ (Passes lam c D ∧ Passes lam D c) := by
  rintro ⟨h1, h2⟩; unfold Passes at h1 h2; nlinarith

end Verifiers

section Monopsony

theorem monopsony_split {a b p m : ℝ} (hb : 0 < b) (hap : a < p) :
    (p - a) / 2 * ((p - a) / (2 * b)) - (p - m) * ((m - a) / b) =
        ((m - a) / (p - a) - 1 / 2) ^ 2 * ((p - a) ^ 2 / b) ∧
      (m - a) ^ 2 / (2 * b) - (p - a) / 2 * ((p - a) / (2 * b)) / 2 =
        (((m - a) / (p - a)) ^ 2 / 2 - 1 / 8) * ((p - a) ^ 2 / b) := by
  have hpa : p - a ≠ 0 := (sub_pos.2 hap).ne'
  have hb' : b ≠ 0 := hb.ne'
  constructor <;> (field_simp; ring)

theorem monopsony_ratio {x : ℝ} (hx : 1 / 2 < x) :
    (x ^ 2 / 2 - 1 / 8) / (x - 1 / 2) ^ 2 = (2 * x + 1) / (2 * (2 * x - 1)) := by
  have h : (x - 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have h2 : 2 * (2 * x - 1) ≠ 0 := by
    have : 2 * x - 1 ≠ 0 := by linarith
    exact mul_ne_zero two_ne_zero this
  rw [div_eq_div_iff h h2]; ring

theorem monopsony_ratio_ge {x : ℝ} (hx : 1 / 2 < x) (hx1 : x ≤ 1) : 3 / 2 ≤ (2 * x + 1) / (2 * (2 * x - 1)) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem monopsony_passes_iff {lam x : ℝ} (hlam : 1 / 2 < lam) (hx : 1 / 2 < x) :
    Passes lam (x ^ 2 / 2 - 1 / 8) ((x - 1 / 2) ^ 2) ↔ x < (2 * lam + 1) / (2 * (2 * lam - 1)) := by
  unfold Passes
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h
  · nlinarith [mul_pos (by linarith : (0:ℝ) < x - 1 / 2) (by linarith : (0:ℝ) < x - 1 / 2)]
  · nlinarith [mul_pos (by linarith : (0:ℝ) < x - 1 / 2) (by linarith : (0:ℝ) < x - 1 / 2)]

theorem monopsony_some_floor_passes {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ x, 1 / 2 < x ∧ x ≤ 1 ∧ Passes lam (x ^ 2 / 2 - 1 / 8) ((x - 1 / 2) ^ 2) := by
  have hl : 0 < lam := by linarith
  set w := 1 / (4 * lam) with hwdef
  have hw : lam * w = 1 / 4 := by rw [hwdef]; field_simp
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 4 := by nlinarith
  refine ⟨1 / 2 + w, by linarith, by linarith, ?_⟩
  unfold Passes
  have e : lam * (1 / 2 + w - 1 / 2) ^ 2 = w / 4 := by
    rw [show 1 / 2 + w - 1 / 2 = w by ring, sq, ← mul_assoc, hw]; ring
  rw [e]
  nlinarith

theorem monopsony_at_p : (2 * (1 : ℝ) + 1) / (2 * (2 * 1 - 1)) = 3 / 2 := by norm_num

end Monopsony

section Others

variable {lam : ℝ}

theorem selfpref_passes_iff {v₀ k₀ v₁ k₁ e M : ℝ} (hM : 0 < M) :
    Passes lam (((v₁ - k₁) - e - (v₀ - k₀)) + M) M ↔ lam < 1 + ((v₁ - k₁) - e - (v₀ - k₀)) / M :=
  passes_total_iff hM

theorem moderation_passes_iff {L u : ℝ} (hu : 0 < u) : Passes lam L u ↔ lam < L / u := passes_iff_lt_ratio hu

theorem priority_passes_iff {D n c₁ c₂ Lo : ℝ} (hLo : 0 < Lo) :
    Passes lam ((D - n * ((c₁ - c₂) / 2)) + Lo) Lo ↔ lam < 1 + (D - n * ((c₁ - c₂) / 2)) / Lo :=
  passes_total_iff hLo

theorem priority_flows (c₁ c₂ : ℝ) : (c₁ + 2 * c₁) / 2 - c₁ = c₁ / 2 ∧ 2 * c₂ - (c₂ + 2 * c₂) / 2 = c₂ / 2 := by
  constructor <;> ring

theorem clearing_passes_iff {priv ext cost : ℝ} (h : priv < cost) :
    Passes lam ext (cost - priv) ↔ lam < ext / (cost - priv) := passes_iff_lt_ratio (by linarith)

theorem clearing_book {ι : Type*} (I : Finset ι) (ext gap : ι → ℝ) :
    Passes lam (∑ i ∈ I, ext i) (∑ i ∈ I, gap i) ↔ lam * ∑ i ∈ I, gap i < ∑ i ∈ I, ext i := Iff.rfl

theorem nash_passes_iff {gap Lo : ℝ} (hLo : 0 < Lo) : Passes lam (gap + Lo) Lo ↔ lam < 1 + gap / Lo :=
  passes_total_iff hLo

end Others

namespace X8

def heirs (u : ℝ) : ℝ := -u

noncomputable def giver (u : ℝ) : ℝ := -(u ^ 2) / 2

theorem model_restated (β k τ : ℝ) :
    β * (1 - τ) * k = β * k + k * heirs (β * τ) ∧
      β ^ 2 * k * (1 - τ ^ 2) / 2 = β ^ 2 * k / 2 + k * giver (β * τ) := by
  unfold heirs giver; constructor <;> ring

theorem band_vs_best {lam u : ℝ} :
    ((-1 < u ∧ u < 1) → (Passes lam (heirs (-1) - heirs u) (giver u - giver (-1)) ↔ lam * (1 - u) < 2)) ∧
    (u < -1 → (Passes lam (giver (-1) - giver u) (heirs u - heirs (-1)) ↔ u < 1 - 2 * lam)) := by
  unfold Passes heirs giver
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · have hp : 0 < 1 + u := by linarith
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hp.le]
    · intro h
      nlinarith [mul_lt_mul_of_pos_right h hp]
  · have hp : 0 < -1 - u := by linarith
    constructor
    · intro h'
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hp.le]
    · intro h'
      nlinarith [mul_lt_mul_of_pos_right h' hp]

theorem band_upper_iff {lam u : ℝ} (hlam : 0 < lam) : lam * (1 - u) < 2 ↔ 1 - 2 / lam < u := by
  rw [sub_lt_comm, lt_div_iff₀ hlam, mul_comm]

end X8

section Coase

variable {W : World} {C : Contract W}

theorem coase_scheme_needs_lam_one {G : Finset W.Being} {τ : C.State → W.Being → ℝ} {s : C.State} {lam : ℝ}
    (hsum : ∑ b ∈ G, τ s b = 0) (hpos : 0 < received C G τ s) :
    paid C G τ s = lam * received C G τ s ↔ lam = 1 := by
  have e := received_sub_paid (C := C) (G := G) τ s
  rw [hsum] at e
  constructor
  · intro h
    have : (lam - 1) * received C G τ s = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · rintro rfl; linarith

end Coase

end Lex.LambdaRatios

namespace Lex.Property.Bounded

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedRedistributable total WithTransfers WithinReach)

theorem coase_zero_tc_veil_of_justified {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : BoundedRedistributable C G l') (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) (hj : C.Justified l) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ C.Justified l'' := by
  obtain ⟨l'', hl'', hw, heq, hJ⟩ := Property.coase_zero_tc_veil_of_boundedRedistributable hR
    (fun _ _ _ => Contract.withinReach_of_between hj.1 hj.1 le_rfl le_rfl) hd hd' hl hl' hout
  exact ⟨l'', hl'', hw, heq, hJ hj⟩

end Lex.Property.Bounded
