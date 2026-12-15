import Lex.TwoLawDominance

namespace Lex.UnionJoinTable

open TwoLawDominance

variable {κ : Type*} [Fintype κ]

theorem bool_cases {a b : Bool} (hab : a ≠ b) (l : Bool) : l = a ∨ l = b := by
  cases a <;> cases b <;> cases l <;> simp_all

theorem alone_of {P1 F2 Fl : Bool → Prop} {a b : Bool} (hab : a ≠ b) (hb : P1 b) (ha : ¬ P1 a)
    (h2 : F2 a → F2 b) (hfl : Fl a → Fl b) : undom [P1, F2, Fl] Set.univ = {b} := by
  have hdom : Dom [P1, F2, Fl] a b := by
    refine ⟨fun P hP hPa => ?_, P1, by simp, hb, ha⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact absurd hPa ha
    · exact h2 hPa
    · exact hfl hPa
  ext l
  constructor
  · rintro ⟨_, hnd⟩
    rcases bool_cases hab l with rfl | rfl
    · exact absurd hdom (hnd b (Set.mem_univ _))
    · rfl
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    refine ⟨Set.mem_univ _, fun c _ hD => ?_⟩
    obtain ⟨h1, P, _, hPc, hPb⟩ := hD
    have hc := h1 P1 (by simp) hb
    rcases bool_cases hab c with rfl | rfl
    · exact ha hc
    · exact hPb hPc

theorem step1_both_of_sval_eq {p : κ → ℝ} {W s : Bool → κ → ℝ} {cons : Bool → κ → Prop}
    (h : ∀ u, sval p u s true = sval p u s false) (l : Bool) : Step1 p W s cons l := by
  intro l' hv
  obtain ⟨_, u, _, hu⟩ := hv
  have e : sval p u s l = sval p u s l' := by
    cases l <;> cases l' <;> first | rfl | exact h u | exact (h u).symm
  exact absurd hu (by rw [e]; exact lt_irrefl _)

theorem keeps_both_of_sval_eq {p : κ → ℝ} {W s : Bool → κ → ℝ} {cons : Bool → κ → Prop}
    (h : ∀ u, sval p u s true = sval p u s false) (F2 : Bool → Prop) (h2 : F2 true ↔ F2 false) (t : ℝ)
    (hfl : Floor W t true ↔ Floor W t false) :
    undom [Step1 p W s cons, F2, Floor W t] Set.univ = Set.univ := by
  have hF : ∀ a b, (F2 a ↔ F2 b) := by
    intro a b
    cases a <;> cases b <;> first | exact Iff.rfl | exact h2 | exact h2.symm
  have hL : ∀ a b, (Floor W t a ↔ Floor W t b) := by
    intro a b
    cases a <;> cases b <;> first | exact Iff.rfl | exact hfl | exact hfl.symm
  ext l
  refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨Set.mem_univ _, fun b _ hD => ?_⟩⟩
  obtain ⟨_, P, hP, hPb, hPa⟩ := hD
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hPa (step1_both_of_sval_eq h l)
  · exact hPa ((hF l b).2 hPb)
  · exact hPa ((hL l b).2 hPb)

theorem floor_alone {p : κ → ℝ} {W s : Bool → κ → ℝ} {cons : Bool → κ → Prop}
    (hs : ∀ k, s true k = s false k) (F2 : Bool → Prop) (h2 : F2 true ↔ F2 false) (t : ℝ)
    (ht : Floor W t true) (hf : ¬ Floor W t false) :
    undom [Step1 p W s cons, F2, Floor W t] Set.univ = {true} := by
  have hsv : ∀ u, sval p u s true = sval p u s false := fun u => by
    unfold sval; exact Finset.sum_congr rfl fun k _ => by rw [hs k]
  have hS : ∀ l, Step1 p W s cons l := step1_both_of_sval_eq hsv

  have hdom : Dom [Step1 p W s cons, F2, Floor W t] false true := by
    refine ⟨fun P hP hPa => ?_, Floor W t, by simp, ht, hf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact hS true
    · exact h2.2 hPa
    · exact absurd hPa hf
  ext l
  constructor
  · rintro ⟨_, hnd⟩
    cases l
    · exact absurd hdom (hnd true (Set.mem_univ _))
    · rfl
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    refine ⟨Set.mem_univ _, fun c _ hD => ?_⟩
    obtain ⟨h1, P, hP, hPc, hPt⟩ := hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact hPt (hS true)
    · cases c
      · exact hPt (h2.2 hPc)
      · exact hPt hPc
    · cases c
      · exact hf hPc
      · exact hPt hPc

theorem row_consent {p : κ → ℝ} {W s : Bool → κ → ℝ} {cons : Bool → κ → Prop}
    (hc : ∀ k, s true k < s false k → cons false k) : Step1 p W s cons false := by
  intro l' hv
  cases l'
  · exact absurd hv (vsuperior_irrefl false)
  · exact Or.inl hc

theorem row_suffer {o x i n g θ t : ℝ} (hx : 0 < x) (hox : o - x < θ) (hi : θ ≤ i) (hn : θ ≤ n) (hg : 0 ≤ g)
    (hti : t ≤ i) (htn : t ≤ n) :
    undom [Step1 third (joinW o x i n g) (depr θ (joinW o x i n g)) (fun _ _ => False), fun _ => True,
      Floor (joinW o x i n g) t] Set.univ = {true} := by
  have hveil : ∃ u, Chooser u ∧ value third u (joinW o x i n g) false < value third u (joinW o x i n g) true := by
    refine ⟨fun y => min y θ, chooser_min θ, ?_⟩
    have e1 : min i θ = θ := min_eq_right hi
    have e2 : min (i + g) θ = θ := min_eq_right (by linarith)
    have e3 : min n θ = θ := min_eq_right hn
    have e4 : min (n + g) θ = θ := min_eq_right (by linarith)
    have e5 : min (o - x) θ = o - x := min_eq_left hox.le
    have hlt : o - x < min o θ := lt_min (by linarith) hox
    simp only [value, Fin.sum_univ_three, joinW, third, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rw [e1, e2, e3, e4, e5]
    linarith
  refine protect_alone third_nonneg (k₀ := 0) ?_ (by norm_num [third]) ?_ (by simp) hveil (fun _ => True)
    (fun _ => trivial) t ?_
  · intro k
    fin_cases k
    · show max (θ - o) 0 ≤ max (θ - (o - x)) 0
      exact max_le_max (by linarith) le_rfl
    · show max (θ - i) 0 ≤ max (θ - (i + g)) 0
      rw [max_eq_right (by linarith : θ - i ≤ 0)]
      exact le_max_right _ _
    · show max (θ - n) 0 ≤ max (θ - (n + g)) 0
      rw [max_eq_right (by linarith : θ - n ≤ 0)]
      exact le_max_right _ _
  · simp only [depr, joinW, Matrix.cons_val_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ θ - (o - x))]
    exact max_lt (by linarith) (by linarith)
  · intro h k
    have h0 := h 0
    simp only [joinW, Matrix.cons_val_zero] at h0
    fin_cases k
    · show t ≤ o; linarith
    · show t ≤ i; exact hti
    · show t ≤ n; exact htn

theorem row_floor {o x i n g θ t : ℝ} (hox : θ ≤ o - x) (hg : 0 ≤ g)
    (hto : t ≤ o) (hti : t ≤ i) (htn : t ≤ n) (hmiss : o - x < t) :
    undom [Step1 third (joinW o x i n g) (depr θ (joinW o x i n g)) (fun _ _ => False), fun _ => True,
      Floor (joinW o x i n g) t] Set.univ = {true} := by
  refine floor_alone ?_ (fun _ => True) Iff.rfl t ?_ ?_
  · intro k
    fin_cases k
    · show max (θ - o) 0 = max (θ - (o - x)) 0
      rw [max_eq_right (by linarith : θ - o ≤ 0), max_eq_right (by linarith : θ - (o - x) ≤ 0)]
    · show max (θ - i) 0 = max (θ - (i + g)) 0
      rw [max_eq_right (by linarith : θ - i ≤ 0), max_eq_right (by linarith : θ - (i + g) ≤ 0)]
    · show max (θ - n) 0 = max (θ - (n + g)) 0
      rw [max_eq_right (by linarith : θ - n ≤ 0), max_eq_right (by linarith : θ - (n + g) ≤ 0)]
  · intro k
    fin_cases k
    · show t ≤ o; exact hto
    · show t ≤ i; exact hti
    · show t ≤ n; exact htn
  · intro h
    have := h 0
    simp only [joinW, Matrix.cons_val_zero] at this
    linarith

theorem row_no_separation {o x i n g θ t : ℝ} (hox : θ ≤ o - x) (hx : 0 ≤ x) (hi : θ ≤ i) (hn : θ ≤ n)
    (hg : 0 ≤ g) (hfl : Floor (joinW o x i n g) t true ↔ Floor (joinW o x i n g) t false) :
    undom [Step1 third (joinW o x i n g) (depr θ (joinW o x i n g)) (fun _ _ => False), fun _ => True,
      Floor (joinW o x i n g) t] Set.univ = Set.univ := by
  refine tests_constant ?_ (fun _ => True) Iff.rfl t hfl
  intro k
  fin_cases k
  · show max (θ - o) 0 = max (θ - (o - x)) 0
    rw [max_eq_right (by linarith : θ - o ≤ 0), max_eq_right (by linarith : θ - (o - x) ≤ 0)]
  · show max (θ - i) 0 = max (θ - (i + g)) 0
    rw [max_eq_right (by linarith : θ - i ≤ 0), max_eq_right (by linarith : θ - (i + g) ≤ 0)]
  · show max (θ - n) 0 = max (θ - (n + g)) 0
    rw [max_eq_right (by linarith : θ - n ≤ 0), max_eq_right (by linarith : θ - (n + g) ≤ 0)]

theorem relief_both :
    undom [Step1 third (joinW 1 2 1 (-1) 2) (depr 0 (joinW 1 2 1 (-1) 2)) (fun _ _ => False), fun _ => True,
      Floor (joinW 1 2 1 (-1) 2) 0] Set.univ = Set.univ := by
  refine keeps_both_of_sval_eq ?_ (fun _ => True) Iff.rfl 0 ⟨fun h => ?_, fun h => ?_⟩
  · intro u
    simp only [sval, Fin.sum_univ_three, depr, joinW, third, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num [max_def]
    ring
  · have := h 2; norm_num [joinW] at this
  · have := h 0; norm_num [joinW] at this

theorem relief_join_alone :
    undom [Step1 third (joinW 1 2 1 (-2) 2) (depr 0 (joinW 1 2 1 (-2) 2)) (fun _ _ => False), fun _ => True,
      Floor (joinW 1 2 1 (-2) 2) 0] Set.univ = {false} := by
  have hs : ∀ u, sval third u (depr 0 (joinW 1 2 1 (-2) 2)) true = (u 0 + u 0 + u (-2)) / 3 ∧
      sval third u (depr 0 (joinW 1 2 1 (-2) 2)) false = (u (-1) + u 0 + u 0) / 3 := by
    intro u
    simp only [sval, Fin.sum_univ_three, depr, joinW, third, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    constructor <;> norm_num [max_def] <;> ring
  have hv : VSuperior third (depr 0 (joinW 1 2 1 (-2) 2)) false true := by
    refine ⟨fun u hu => ?_, id, chooser_id, ?_⟩
    · rw [(hs u).1, (hs u).2]
      have := hu.1 (show (-2 : ℝ) ≤ -1 by norm_num)
      linarith
    · rw [(hs id).1, (hs id).2]; norm_num
  have hnv : ¬ VSuperior third (depr 0 (joinW 1 2 1 (-2) 2)) true false := by
    rintro ⟨h, -⟩
    have := h id chooser_id
    rw [(hs id).1, (hs id).2] at this
    norm_num at this
  refine alone_of (a := true) (b := false) (by decide) ?_ ?_ (fun _ => trivial) ?_
  · intro l' h
    cases l'
    · exact absurd h (vsuperior_irrefl false)
    · exact absurd h hnv
  · intro h
    rcases h false hv with hc | hw
    · exact hc 2 (by norm_num [depr, joinW, max_def])
    · have := hw id chooser_id
      simp [value, Fin.sum_univ_three, joinW, third] at this
      norm_num at this
  · intro h
    have := h 2
    norm_num [joinW] at this

theorem relief_consent_alone :
    undom [Step1 third (joinW 1 3 1 (-1) 1) (depr 0 (joinW 1 3 1 (-1) 1)) (fun _ _ => False), fun _ => True,
      Floor (joinW 1 3 1 (-1) 1) 0] Set.univ = {true} := by
  have hs : ∀ u, sval third u (depr 0 (joinW 1 3 1 (-1) 1)) true = (u 0 + u 0 + u (-1)) / 3 ∧
      sval third u (depr 0 (joinW 1 3 1 (-1) 1)) false = (u (-2) + u 0 + u 0) / 3 := by
    intro u
    simp only [sval, Fin.sum_univ_three, depr, joinW, third, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    constructor <;> norm_num [max_def] <;> ring
  have hv : VSuperior third (depr 0 (joinW 1 3 1 (-1) 1)) true false := by
    refine ⟨fun u hu => ?_, id, chooser_id, ?_⟩
    · rw [(hs u).1, (hs u).2]
      have := hu.1 (show (-2 : ℝ) ≤ -1 by norm_num)
      linarith
    · rw [(hs id).1, (hs id).2]; norm_num
  have hnv : ¬ VSuperior third (depr 0 (joinW 1 3 1 (-1) 1)) false true := by
    rintro ⟨h, -⟩
    have := h id chooser_id
    rw [(hs id).1, (hs id).2] at this
    norm_num at this
  refine alone_of (a := false) (b := true) (by decide) ?_ ?_ (fun _ => trivial) ?_
  · intro l' h
    cases l'
    · exact absurd h hnv
    · exact absurd h (vsuperior_irrefl true)
  · intro h
    rcases h true hv with hc | hw
    · exact hc 0 (by norm_num [depr, joinW, max_def])
    · have := hw id chooser_id
      simp [value, Fin.sum_univ_three, joinW, third] at this
      norm_num at this
  · intro h
    have := h 0
    norm_num [joinW] at this

end Lex.UnionJoinTable
