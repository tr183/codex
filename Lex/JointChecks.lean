import Mathlib

namespace Lex.JointChecks

open Finset

theorem ratio_eq_iff {x y u v : ℚ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    x / (x + y) = u / (u + v) ↔ x * v = u * y := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem product_iff {π a b s₁ s₂ f₁ f₂ : ℚ} (hπ0 : 0 < π) (hπ1 : π < 1) (ha : 0 < a) (hb : 0 < b)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    π * a / (π * a + (1 - π) * b) = π * (s₁ * s₂) / (π * (s₁ * s₂) + (1 - π) * (f₁ * f₂)) ↔
      a * (f₁ * f₂) = b * (s₁ * s₂) := by
  have h1 : 0 < 1 - π := by linarith
  rw [ratio_eq_iff (by positivity) (by positivity) (by positivity) (by positivity)]
  constructor
  · intro h
    have : (π * (1 - π)) * (a * (f₁ * f₂)) = (π * (1 - π)) * (b * (s₁ * s₂)) := by linear_combination h
    exact mul_left_cancel₀ (by positivity) this
  · intro h; linear_combination (π * (1 - π)) * h

theorem common_factor {π s₁ s₂ f₁ f₂ k : ℚ} (hπ0 : 0 < π) (hπ1 : π < 1) (hk : 0 < k)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    π * (k * (s₁ * s₂)) / (π * (k * (s₁ * s₂)) + (1 - π) * (k * (f₁ * f₂))) =
      π * (s₁ * s₂) / (π * (s₁ * s₂) + (1 - π) * (f₁ * f₂)) :=
  (product_iff hπ0 hπ1 (by positivity) (by positivity) hs₁ hs₂ hf₁ hf₂).2 (by ring)

theorem unconditional_insufficient :

    ((4 + 0 : ℚ) + (9 + 23) = 36) ∧ ((4 + 0 : ℚ) + (9 + 23) = 36) ∧ ((0 : ℚ) + 9 = 9) ∧
    ((36 : ℚ) / 144 * (36 / 144) = 9 / 144) ∧
    ((8 + 4 : ℚ) / 16 = 3 / 4) ∧ ((9 + 23 : ℚ) / 128 = 1 / 4) ∧
    ((16 : ℚ) / 144 * ((3 / 4) * (3 / 4)) / (16 / 144 * ((3 / 4) * (3 / 4)) + 128 / 144 * ((1 / 4) * (1 / 4)))
      = 9 / 17) ∧
    ((8 : ℚ) / (8 + 9) = 8 / 17) ∧ ((8 : ℚ) / 17 < 1 / 2) ∧ ((1 : ℚ) / 2 < 9 / 17) := by
  norm_num

def labeled (j : ℕ) : ℕ := Nat.choose 20 j * Nat.choose 8 (12 - j) ^ 2 * Nat.choose 44 (j - 8)

theorem labeled_counts :
    labeled 8 = 617253000 ∧ labeled 9 = 23175792640 ∧ labeled 10 = 137026873984 ∧
    labeled 11 = 142365583360 ∧ labeled 12 = 17100553470 := by
  simp only [labeled, Nat.choose_eq_descFactorial_div_factorial]
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem labeled_posterior :
    ((8 * 617253000 + 9 * 23175792640 + 10 * 137026873984 + 11 * 142365583360 + 12 * 17100553470 : ℚ) /
      (20 * (617253000 + 23175792640 + 137026873984 + 142365583360 + 17100553470)) = 317065 / 605371) ∧
    (1 : ℚ) / 2 < 317065 / 605371 := by
  norm_num

theorem uniform_count_posterior : ((8 + 9 + 10 + 11 + 12 : ℚ) / 5) / 20 = 1 / 2 := by norm_num

theorem added_charge_iff {b q d V H : ℚ} (hb : 0 < b) (hq : 0 < q) :
    0 < b * V - (b * (d * H) + q * (b / q) * H) ↔ (1 + d) * H < V := by
  have e : q * (b / q) = b := by field_simp
  rw [e, show b * V - (b * (d * H) + b * H) = b * (V - (1 + d) * H) by ring]
  constructor
  · intro h; have := pos_of_mul_pos_right h hb.le; linarith
  · intro h; exact mul_pos hb (by linarith)

theorem added_charge_example :
    (1 : ℚ) < 6 / 5 ∧ (1 / 2 : ℚ) * 1 = 1 / 2 ∧
    (1 / 2 : ℚ) * (4 / 5 * 1) + 1 / 2 * ((1 / 2) / (1 / 2)) * 1 = 9 / 10 ∧ (1 / 2 : ℚ) * (6 / 5) = 3 / 5 ∧
    ¬ (0 < (1 / 2 : ℚ) * (6 / 5) - ((1 / 2) * ((4 / 5) * 1) + (1 / 2) * ((1 / 2) / (1 / 2)) * 1)) := by
  norm_num

theorem residual_charge_iff {b q d V H : ℚ} (hb : 0 < b) (hq : 0 < q) :
    0 < b * V - (b * (d * H) + q * (b / q) * ((1 - d) * H)) ↔ H < V := by
  have e : q * (b / q) = b := by field_simp
  rw [e, show b * V - (b * (d * H) + b * ((1 - d) * H)) = b * (V - H) by ring]
  constructor
  · intro h; have := pos_of_mul_pos_right h hb.le; linarith
  · intro h; exact mul_pos hb (by linarith)

def pr (p : ℚ) (b : Bool) : ℚ := if b then p else 1 - p

def lossOne (π H L : ℚ) (b₁ : Bool) : ℚ := if b₁ then π * H + (1 - π) * L else 0

def lossTwo (π H L : ℚ) (b₁ b₂ : Bool) : ℚ :=
  (if b₁ && b₂ then π * H else 0) + (if b₁ || b₂ then (1 - π) * L else 0)

theorem veto_gain_eq (p π H L : ℚ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, pr p b₁ * pr p b₂ * (lossOne π H L b₁ - lossTwo π H L b₁ b₂) =
      p * (1 - p) * (π * H - (1 - π) * L) := by
  simp [pr, lossOne, lossTwo]; ring

theorem pass_only_gain_eq (p π H : ℚ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      pr p b₁ * pr p b₂ * ((if b₁ then π * H else 0) - (if b₁ && b₂ then π * H else 0)) =
      p * (1 - p) * (π * H) := by
  simp [pr]

theorem veto_example :
    (1 - 1 / 10 * (1 / 5) ^ 2) * (1 / 100 : ℚ) = 249 / 25000 ∧ (1 / 10 : ℚ) * (1 / 5) * (1 - 1 / 5) * 1 = 2 / 125 ∧
    (249 / 25000 : ℚ) < 2 / 125 ∧
    (1 / 5 : ℚ) * (1 - 1 / 5) * (1 / 10 * 1 - (1 - 1 / 10) * 1) = -(16 / 125) := by
  norm_num

theorem two_disagree :
    ∃ t₁ t₂ : Bool, t₁ ≠ t₂ ∧ ∀ rule : Bool × Bool → Bool, rule (t₁, !t₁) = rule (!t₂, t₂) ∧
      (rule (t₁, !t₁) ≠ t₁ ∨ rule (!t₂, t₂) ≠ t₂) := by
  refine ⟨true, false, by decide, fun rule => ⟨rfl, ?_⟩⟩
  cases rule (true, false) <;> simp

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem majority_three (t a b c : Bool)
    (h : (a ≠ t ∧ b ≠ t) → False) (h' : (a ≠ t ∧ c ≠ t) → False) (h'' : (b ≠ t ∧ c ≠ t) → False) :
    maj a b c = t := by
  cases t <;> cases a <;> cases b <;> cases c <;> simp_all [maj]

theorem agree_two (t a b : Bool) (h : (a ≠ t ∧ b ≠ t) → False) (hab : a = b) : a = t := by
  cases t <;> cases a <;> cases b <;> simp_all

section Transcripts

variable {S β τ : Type*}

def WorksT (A : S → Set β) (R : S → Set τ) : Prop :=
  ∀ t, (∃ s, t ∈ R s) → ∃ a, ∀ s, t ∈ R s → a ∈ A s

def SepT (A : S → Set β) (R : S → Set τ) : Prop :=
  ∀ F : Set S, F.Nonempty → (∀ a, ∃ s ∈ F, a ∉ A s) → ¬ ∃ t, ∀ s ∈ F, t ∈ R s

theorem works_iff_transcripts (A : S → Set β) (R : S → Set τ) : WorksT A R ↔ SepT A R := by
  constructor
  · rintro hw F ⟨s0, hs0⟩ hno ⟨t, ht⟩
    obtain ⟨a, ha⟩ := hw t ⟨s0, ht s0 hs0⟩
    obtain ⟨s, hs, has⟩ := hno a
    exact has (ha s (ht s hs))
  · intro hsep t ⟨s0, hs0⟩
    by_contra hcon
    push Not at hcon
    exact hsep {s | t ∈ R s} ⟨s0, hs0⟩ (fun a => by
      obtain ⟨s, hs, has⟩ := hcon a
      exact ⟨s, hs, has⟩) ⟨t, fun s hs => hs⟩

def CoordSep {ι V : Type*} (A : S → Set β) (B : ι → S → Set V) : Prop :=
  ∀ F : Set S, F.Nonempty → (∀ a, ∃ s ∈ F, a ∉ A s) → ∃ o, ∀ v, ∃ s ∈ F, v ∉ B o s

def parA (s : Bool) : Set Bool := {s}
def parR (s : Bool) : Set (Bool × Bool) := {t | (t.1 == t.2) = s}

def parB (o : Bool) (s : Bool) : Set Bool := {v | ∃ t ∈ parR s, (if o then t.2 else t.1) = v}

theorem parity_coordinates : WorksT parA parR ∧ ¬ CoordSep parA parB := by
  constructor
  · rintro t ⟨s, hs⟩
    refine ⟨s, fun s' hs' => ?_⟩
    simp only [parR, Set.mem_ofPred_eq] at hs hs'
    simp [parA, ← hs, ← hs']
  · intro h
    obtain ⟨o, ho⟩ := h Set.univ ⟨true, trivial⟩ (fun a => ⟨!a, trivial, by simp [parA]⟩)
    obtain ⟨s, -, hs⟩ := ho true
    apply hs
    cases o <;> cases s
    · exact ⟨(true, false), by simp [parR], rfl⟩
    · exact ⟨(true, true), by simp [parR], rfl⟩
    · exact ⟨(false, true), by simp [parR], rfl⟩
    · exact ⟨(true, true), by simp [parR], rfl⟩

end Transcripts

section Probes

variable {H : Type*} [Fintype H] [DecidableEq H]

def repair (P c y x : H → ℚ) : ℚ := ∑ h, P h * (y h * (3 * c h / 4 + 9 * (1 - c h) / 16) + 3 * x h / 4)
def spoil (P c y x : H → ℚ) : ℚ := ∑ h, P h * (y h * (c h / 4 + (1 - c h) / 16) + x h / 4)
def Serves (P c y x : H → ℚ) : Prop := 1 / 5 ≤ repair P c y x ∧ spoil P c y x ≤ 1 / 20

def bump (P : H → ℚ) (s : ℚ) (h l : H) (t : ℚ) : H → ℚ :=
  fun k => s + (if k = h then t / P h else 0) - (if k = l then t / P l else 0)

omit [DecidableEq H] in
theorem spoil_split (P c y x : H → ℚ) :
    spoil P c y x = ∑ h, P h * (y h / 16 + x h / 4) + 3 / 16 * ∑ h, P h * y h * c h := by
  unfold spoil; rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun h _ => by ring

omit [DecidableEq H] in

theorem probe_no_singles (P y x : H → ℚ) (hP : ∀ h, 0 < P h) (hx : ∀ h, 0 ≤ x h)
    (hs : Serves P (fun _ => 5 / 9) y x) : ∀ h, x h = 0 := by
  obtain ⟨hr, hsp⟩ := hs
  unfold repair at hr; unfold spoil at hsp
  have key : ∑ h, P h * x h ≤ 0 := by
    have e : ∑ h, P h * (y h * (3 * (5 / 9 : ℚ) / 4 + 9 * (1 - 5 / 9) / 16) + 3 * x h / 4) -
        4 * ∑ h, P h * (y h * ((5 / 9 : ℚ) / 4 + (1 - 5 / 9) / 16) + x h / 4) = -(1 / 4) * ∑ h, P h * x h := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun h _ => by ring
    linarith
  have hnn : ∀ h ∈ (univ : Finset H), 0 ≤ P h * x h := fun h _ => mul_nonneg (hP h).le (hx h)
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm key (sum_nonneg hnn))
  intro h
  rcases mul_eq_zero.1 (hz h (mem_univ h)) with h1 | h1
  · exact absurd h1 (hP h).ne'
  · exact h1

omit [DecidableEq H] in

theorem probe_mass (P y x : H → ℚ) (hP : ∀ h, 0 < P h) (hx : ∀ h, 0 ≤ x h)
    (hs : Serves P (fun _ => 5 / 9) y x) : ∑ h, P h * y h = 3 / 10 := by
  have h0 := probe_no_singles P y x hP hx hs
  obtain ⟨hr, hsp⟩ := hs
  unfold repair at hr; unfold spoil at hsp
  have er : ∑ h, P h * (y h * (3 * (5 / 9 : ℚ) / 4 + 9 * (1 - 5 / 9) / 16) + 3 * x h / 4) =
      2 / 3 * ∑ h, P h * y h := by
    rw [mul_sum]; refine sum_congr rfl fun h _ => by rw [h0 h]; ring
  have es : ∑ h, P h * (y h * ((5 / 9 : ℚ) / 4 + (1 - 5 / 9) / 16) + x h / 4) = 1 / 6 * ∑ h, P h * y h := by
    rw [mul_sum]; refine sum_congr rfl fun h _ => by rw [h0 h]; ring
  rw [er] at hr; rw [es] at hsp
  linarith

theorem probe_constant (P y x : H → ℚ) (hP : ∀ h, 0 < P h) (hx : ∀ h, 0 ≤ x h) (ε : ℚ) (hε : 0 < ε)
    (hs : Serves P (fun _ => 5 / 9) y x)
    (hb : ∀ h l, h ≠ l → ∀ t, 0 < t → t ≤ ε → Serves P (bump P (5 / 9) h l t) y x) :
    ∀ h l, y h ≤ y l := by
  intro h l
  by_contra hlt
  push Not at hlt
  have hne : h ≠ l := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have h0 := probe_no_singles P y x hP hx hs
  have hm := probe_mass P y x hP hx hs
  obtain ⟨-, hsp⟩ := hb h l hne ε hε le_rfl
  rw [spoil_split] at hsp
  have e1 : ∑ k, P k * (y k / 16 + x k / 4) = 1 / 16 * ∑ k, P k * y k := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [h0 k]; ring
  have e2 : ∑ k, P k * y k * bump P (5 / 9) h l ε k =
      5 / 9 * ∑ k, P k * y k + y h * ε - y l * ε := by
    have : ∀ k, P k * y k * bump P (5 / 9) h l ε k =
        5 / 9 * (P k * y k) + (if k = h then y h * ε else 0) - (if k = l then y l * ε else 0) := by
      intro k
      unfold bump
      by_cases kh : k = h <;> by_cases kl : k = l
      · exact absurd (kh.symm.trans kl) hne
      · subst kh; simp [kl]; field_simp [(hP k).ne']
      · subst kl; simp [kh]; field_simp [(hP k).ne']
      · simp [kh, kl]; ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  rw [e1, e2, hm] at hsp
  have : 0 < (y h - y l) * ε := mul_pos (by linarith) hε
  nlinarith

theorem probe_impossible (P P₀ y x : H → ℚ) (hP : ∀ h, 0 < P h) (hsum : ∑ h, P h = 1)
    (hsum₀ : ∑ h, P₀ h = 1) (hx : ∀ h, 0 ≤ x h) (ε : ℚ) (hε : 0 < ε)
    (hs : Serves P (fun _ => 5 / 9) y x)
    (hb : ∀ h l, h ≠ l → ∀ t, 0 < t → t ≤ ε → Serves P (bump P (5 / 9) h l t) y x)
    (h₀ : Serves P₀ (fun _ => 0) y x) : False := by
  have hc := probe_constant P y x hP hx ε hε hs hb
  have h0 := probe_no_singles P y x hP hx hs
  have hm := probe_mass P y x hP hx hs

  have hne : Nonempty H := by
    by_contra hn; rw [not_nonempty_iff] at hn; simp at hsum
  obtain ⟨h₁⟩ := hne
  have hy : ∀ h, y h = y h₁ := fun h => le_antisymm (hc h h₁) (hc h₁ h)
  have hv : y h₁ = 3 / 10 := by
    have : ∑ h, P h * y h = y h₁ * ∑ h, P h := by
      rw [mul_sum]; refine sum_congr rfl fun h _ => by rw [hy h]; ring
    rw [this, hsum] at hm; linarith
  obtain ⟨hr, -⟩ := h₀
  unfold repair at hr
  have : ∑ h, P₀ h * (y h * (3 * (0 : ℚ) / 4 + 9 * (1 - 0) / 16) + 3 * x h / 4) = 27 / 160 := by
    have : ∀ h, P₀ h * (y h * (3 * (0 : ℚ) / 4 + 9 * (1 - 0) / 16) + 3 * x h / 4) = 27 / 160 * P₀ h := by
      intro h; rw [h0 h, hy h, hv]; ring
    simp_rw [this, ← mul_sum, hsum₀]; norm_num
  simp only at hr
  rw [this] at hr
  norm_num at hr

end Probes

theorem edits_table :
    (1 : ℚ) - 3 * (1 / 2) = -(1 / 2) ∧ (2 : ℚ) - 3 * (1 - (1 - 1 / 2) * (1 - 1 / 2)) = -(1 / 4) ∧
    (2 : ℚ) - 3 * (1 / 2) = 1 / 2 := by
  norm_num

theorem union_ge {Ω ι : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (s : Finset ι)
    (A : ι → Set Ω) {i : ι} (hi : i ∈ s) : μ (A i) ≤ μ (⋃ j ∈ s, A j) :=
  MeasureTheory.measure_mono (Set.subset_biUnion_of_mem (u := A) hi)

theorem nested_attains {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ι → ℝ)
    (hq1 : ∀ i, q i ≤ 1) :
    (∀ i, MeasureTheory.volume (Set.Ico (0 : ℝ) 1 ∩ {u | u < q i}) = ENNReal.ofReal (q i)) ∧
      MeasureTheory.volume (Set.Ico (0 : ℝ) 1 ∩ {u | ∃ i ∈ s, u < q i}) = ENNReal.ofReal (s.sup' hs q) := by
  have key : ∀ m : ℝ, m ≤ 1 → ∀ T : Set ℝ, (∀ u, u ∈ T ↔ u < m) → Set.Ico (0 : ℝ) 1 ∩ T = Set.Ico 0 m := by
    intro m hm T hT
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ico, hT]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨h0, by linarith⟩, h⟩
  refine ⟨fun i => ?_, ?_⟩
  · rw [key (q i) (hq1 i) _ (fun u => Iff.rfl), Real.volume_Ico, sub_zero]
  · have hm : s.sup' hs q ≤ 1 := Finset.sup'_le hs q (fun i _ => hq1 i)
    rw [key _ hm _ (fun u => by simp only [Set.mem_ofPred_eq]; exact (Finset.lt_sup'_iff hs).symm),
      Real.volume_Ico, sub_zero]

end Lex.JointChecks
