import Mathlib
import Lex.Identify
import Lex.JointFeas

set_option linter.unusedSectionVars false

namespace Lex.NamedRival

open Set Lex.Identify

section General

variable {Ω α γ F V : Type*} (Ωk : Set Ω) (beats : Ω → α → γ → Prop) (x : γ)

def rivals (ω : Ω) : Set α := {y | beats ω y x}

def DefeatedEach : Prop := ∀ ω ∈ Ωk, ∃ y, beats ω y x

def Named : Prop := ∃ y, ∀ ω ∈ Ωk, beats ω y x

def Actionable (obs : F → Ω → V) (T : Set F) : Prop := Implements Ωk obs (rivals beats x) T

variable {Ωk beats x}

theorem named_iff_guaranteed : Named Ωk beats x ↔ (guaranteed Ωk (rivals beats x)).Nonempty :=
  ⟨fun ⟨y, hy⟩ => ⟨y, fun ω hω => hy ω hω⟩, fun ⟨y, hy⟩ => ⟨y, fun ω hω => hy ω hω⟩⟩

theorem each_iff_nonempty : DefeatedEach Ωk beats x ↔ ∀ ω ∈ Ωk, (rivals beats x ω).Nonempty := Iff.rfl

theorem actionable_iff_cells [Nonempty α] {obs : F → Ω → V} {T : Set F} :
    Actionable Ωk beats x obs T ↔
      ∀ ω₀ ∈ Ωk, ∃ y, ∀ ω ∈ Ωk, (∀ f ∈ T, obs f ω = obs f ω₀) → beats ω y x := by
  classical
  constructor
  · rintro ⟨g, hg, hr⟩ ω₀ h₀
    exact ⟨g ω₀, fun ω hω hag => (hr ω hω ω₀ h₀ hag) ▸ hg ω hω⟩
  · intro h
    let key : Ω → (T → V) := fun ω f => obs f ω
    let pick : (T → V) → α := fun v =>
      if hv : ∃ ω₀ ∈ Ωk, key ω₀ = v then (h hv.choose hv.choose_spec.1).choose else Classical.arbitrary α
    refine ⟨fun ω => pick (key ω), fun ω hω => ?_, fun ω₁ _ ω₂ _ hag => ?_⟩
    · have hv : ∃ ω₀ ∈ Ωk, key ω₀ = key ω := ⟨ω, hω, rfl⟩
      simp only [pick, hv, ↓reduceDIte]
      refine (h hv.choose hv.choose_spec.1).choose_spec ω hω fun f hf => ?_
      have := congrFun hv.choose_spec.2 ⟨f, hf⟩
      exact this.symm
    · have : key ω₁ = key ω₂ := funext fun f => hag f f.2
      simp only [this]

theorem named_actionable {obs : F → Ω → V} {T : Set F} (h : Named Ωk beats x) : Actionable Ωk beats x obs T := by
  obtain ⟨y, hy⟩ := h
  exact ⟨fun _ => y, fun ω hω => hy ω hω, fun _ _ _ _ _ => rfl⟩

theorem actionable_each {obs : F → Ω → V} {T : Set F} (h : Actionable Ωk beats x obs T) :
    DefeatedEach Ωk beats x := by
  obtain ⟨g, hg, -⟩ := h
  exact fun ω hω => ⟨g ω, hg ω hω⟩

theorem actionable_empty_iff {obs : F → Ω → V} (hne : Ωk.Nonempty) :
    Actionable Ωk beats x obs ∅ ↔ Named Ωk beats x := by
  rw [Actionable, implements_empty_iff hne, named_iff_guaranteed]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, fun ω hω => mem_iInter₂.1 hy ω hω⟩
  · rintro ⟨y, hy⟩; exact ⟨y, mem_iInter₂.2 fun ω hω => hy ω hω⟩

theorem actionable_of_separating [Nonempty α] {obs : F → Ω → V} {T : Set F}
    (hsep : ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, (∀ f ∈ T, obs f ω₁ = obs f ω₂) → ω₁ = ω₂) (h : DefeatedEach Ωk beats x) :
    Actionable Ωk beats x obs T := by
  classical
  let g : Ω → α := fun ω => if hω : ω ∈ Ωk then (h ω hω).choose else Classical.arbitrary α
  refine ⟨g, fun ω hω => ?_, fun ω₁ h₁ ω₂ h₂ hag => ?_⟩
  · simp only [g, hω, ↓reduceDIte]; exact (h ω hω).choose_spec
  · rw [hsep ω₁ h₁ ω₂ h₂ hag]

theorem actionable_iff_separates [Nonempty α] {obs : F → Ω → V} {T : Set F} :
    Actionable Ωk beats x obs T ↔ ∀ C, Obstruction Ωk (rivals beats x) C → Separates obs T C :=
  implements_iff

theorem not_named_small [Fintype α] (hn : ¬ Named Ωk beats x) :
    ∃ D : Finset Ω, ↑D ⊆ Ωk ∧ D.card ≤ Fintype.card α ∧ (⋂ ω ∈ (D : Set Ω), rivals beats x ω) = ∅ := by
  have hE : (⋂ ω ∈ Ωk, rivals beats x ω) = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_contra hc
    push Not at hc
    exact hn ⟨y, fun ω hω => hc ω hω⟩
  exact small_obstruction hE

theorem named_of_contingent {obs : F → Ω → V} {T : Set F} {law : (Ω → α) → α}
    (hlaw : ∀ g, ReadsOnly Ωk obs T g → ∀ ω ∈ Ωk, beats ω (g ω) x → beats ω (law g) x)
    (h : Actionable Ωk beats x obs T) : Named Ωk beats x := by
  obtain ⟨g, hg, hr⟩ := h
  exact ⟨law g, fun ω hω => hlaw g hr ω hω (hg ω hω)⟩

theorem actionable_iff_named_of_contingent {obs : F → Ω → V} {T : Set F} {law : (Ω → α) → α}
    (hlaw : ∀ g, ReadsOnly Ωk obs T g → ∀ ω ∈ Ωk, beats ω (g ω) x → beats ω (law g) x) :
    Actionable Ωk beats x obs T ↔ Named Ωk beats x :=
  ⟨named_of_contingent hlaw, named_actionable⟩

theorem feas_iff_actionable [Nonempty α] {O : Type*} (o : Ω → O) :
    JointFeas.Feas o (fun ω y => beats ω y x) ↔ Actionable univ beats x (fun (_ : Unit) ω => o ω) univ := by
  rw [actionable_iff_cells, JointFeas.feas_iff_cells]
  constructor
  · intro h ω₀ _
    obtain ⟨a, ha⟩ := h (o ω₀)
    exact ⟨a, fun ω _ hag => ha ω (hag () trivial)⟩
  · intro h v
    by_cases hv : ∃ ω₀, o ω₀ = v
    · obtain ⟨ω₀, rfl⟩ := hv
      obtain ⟨y, hy⟩ := h ω₀ trivial
      exact ⟨y, fun ω hω => hy ω trivial fun _ _ => hω⟩
    · push Not at hv
      exact ⟨Classical.arbitrary α, fun ω hω => absurd hω (hv ω)⟩

theorem feasEach_iff_each : JointFeas.FeasEach (fun ω y => beats ω y x) ↔ DefeatedEach univ beats x :=
  ⟨fun h ω _ => h ω, fun h ω => h ω trivial⟩

end General

section Quantifiers

def AcrossRule {Ω α : Type*} (Ωk : Set Ω) (weak strict : Ω → α → α → Prop) (x : α) : Prop :=
  ∃ y, (∀ ω ∈ Ωk, weak ω y x) ∧ ∃ ω ∈ Ωk, strict ω y x

def scoreA : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![0, 0]]

def scoreB : Fin 2 → Fin 3 → ℕ := ![![1, 2, 0], ![1, 0, 2]]

theorem across_not_each :
    AcrossRule univ (fun ω y x => scoreA ω x ≤ scoreA ω y) (fun ω y x => scoreA ω x < scoreA ω y) 0 ∧
      ¬ DefeatedEach univ (fun ω y x => scoreA ω x < scoreA ω y) 0 := by
  refine ⟨⟨1, fun ω _ => by fin_cases ω <;> decide, 0, trivial, by decide⟩, fun h => ?_⟩
  obtain ⟨y, hy⟩ := h 1 trivial
  fin_cases y <;> simp [scoreA] at hy

theorem each_not_across :
    DefeatedEach univ (fun ω y x => scoreB ω x < scoreB ω y) 0 ∧
      ¬ Named univ (fun ω y x => scoreB ω x < scoreB ω y) 0 ∧
      ¬ AcrossRule univ (fun ω y x => scoreB ω x ≤ scoreB ω y) (fun ω y x => scoreB ω x < scoreB ω y) 0 := by
  refine ⟨fun ω _ => ?_, ?_, ?_⟩
  · fin_cases ω
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · rintro ⟨y, hy⟩
    have h0 := hy 0 trivial
    have h1 := hy 1 trivial
    fin_cases y <;> simp [scoreB] at h0 h1
  · rintro ⟨y, hw, ω, -, hs⟩
    have h0 := hw 0 trivial
    have h1 := hw 1 trivial
    fin_cases y <;> fin_cases ω <;> simp [scoreB] at h0 h1 hs

theorem each_not_named :
    ∃ (beats : Fin 2 → Fin 3 → Fin 3 → Prop), DefeatedEach univ beats 0 ∧ ¬ Named univ beats 0 :=
  ⟨_, each_not_across.1, each_not_across.2.1⟩

end Quantifiers

namespace Segments

def dev (q : Fin 3 → ℚ) (i : Fin 3) : ℚ := |q i - 3 / 8|

def Weak (q p : Fin 3 → ℚ) : Prop := ∀ i, dev q i ≤ dev p i

def Strict (q p : Fin 3 → ℚ) : Prop := Weak q p ∧ ∃ i, dev q i < dev p i

def seg (s : Fin 3) (t : ℚ) : Fin 3 → ℚ :=
  (![![3 / 8, t, 5 / 8 - t], ![5 / 8 - t, 3 / 8, t], ![t, 5 / 8 - t, 3 / 8]] : Fin 3 → Fin 3 → ℚ) s

def Simplex (q : Fin 3 → ℚ) : Prop := (∀ i, 0 ≤ q i) ∧ q 0 + q 1 + q 2 = 1

def Ωk : Set (Fin 3 × ℚ) := {ω | 0 ≤ ω.2 ∧ ω.2 ≤ 1 / 16}

def beats (ω : Fin 3 × ℚ) (q : Fin 3 → ℚ) (_ : Unit) : Prop := Simplex q ∧ Strict q (seg ω.1 ω.2)

def pairRival (s : Fin 3) : Fin 3 → ℚ :=
  (![![1 / 4, 3 / 8, 3 / 8], ![3 / 8, 1 / 4, 3 / 8], ![3 / 8, 3 / 8, 1 / 4]] : Fin 3 → Fin 3 → ℚ) s

theorem pairRival_simplex (s : Fin 3) : Simplex (pairRival s) := by
  fin_cases s <;> refine ⟨fun i => ?_, ?_⟩ <;> (try fin_cases i) <;> norm_num [pairRival]

theorem dev_pair (s i : Fin 3) : dev (pairRival s) i = if i = s then 1 / 8 else 0 := by
  fin_cases s <;> fin_cases i <;> norm_num [dev, pairRival, abs_eq_max_neg, max_def]

theorem dev_seg_ge {s' i : Fin 3} {t : ℚ} (h1 : t ≤ 1 / 16) (hi : i ≠ s') :
    3 / 16 ≤ dev (seg s' t) i := by
  fin_cases s' <;> fin_cases i <;> simp at hi <;> simp only [dev, seg] <;> norm_num <;> rw [le_abs] <;>
    first | (left; linarith) | (right; linarith)

theorem dev_seg_self (s : Fin 3) (t : ℚ) : dev (seg s t) s = 0 := by
  fin_cases s <;> simp [dev, seg]

theorem pairs (s : Fin 3) : ∀ ω ∈ Ωk, ω.1 ≠ s → beats ω (pairRival s) () := by
  rintro ⟨s', t⟩ ⟨-, h1⟩ hs
  simp only at hs h1
  refine ⟨pairRival_simplex s, fun i => ?_, s, ?_⟩
  · rw [dev_pair]
    split_ifs with h
    · subst h; exact le_trans (by norm_num) (dev_seg_ge h1 (Ne.symm hs))
    · exact abs_nonneg _
  · rw [dev_pair]; simp only [↓reduceIte]
    exact lt_of_lt_of_le (by norm_num) (dev_seg_ge h1 (Ne.symm hs))

theorem each : DefeatedEach Ωk beats () := by
  rintro ⟨s', t⟩ hω
  exact ⟨pairRival (s' + 1), pairs (s' + 1) _ hω (show s' ≠ s' + 1 by fin_cases s' <;> decide)⟩

theorem not_named : ¬ Named Ωk beats () := by
  rintro ⟨q, hq⟩
  have key : ∀ s : Fin 3, q s = 3 / 8 := by
    intro s
    have h := (hq (s, 0) ⟨le_refl _, by norm_num⟩).2.1 s
    rw [dev_seg_self] at h
    simp only [dev] at h
    have := abs_nonpos_iff.1 h
    linarith
  have hsum := (hq (0, 0) ⟨le_refl _, by norm_num⟩).1.2
  rw [key 0, key 1, key 2] at hsum
  norm_num at hsum

theorem one_fact : Actionable Ωk beats () (fun (_ : Unit) (ω : Fin 3 × ℚ) => decide (ω.1 = 2)) univ := by
  refine ⟨fun ω => if ω.1 = 2 then pairRival 0 else pairRival 2, fun ω hω => ?_, fun ω₁ _ ω₂ _ hag => ?_⟩
  · by_cases h : ω.1 = 2
    · simp only [h, ↓reduceIte]; exact pairs 0 ω hω (by rw [h]; decide)
    · simp only [h, ↓reduceIte]; exact pairs 2 ω hω h
  · have := hag () trivial
    simp only [decide_eq_decide] at this
    by_cases h : ω₁.1 = 2
    · simp [h, this.1 h]
    · have h' : ¬ ω₂.1 = 2 := fun h2 => h (this.2 h2)
      simp [h, h']

end Segments

namespace Hundred

def d : ℚ := 98 / 99

def Answers (q p : Fin 100 → ℚ) : Prop := ∀ i, p i - d ≤ q i

def vertex (j : Fin 100) : Fin 100 → ℚ := fun i => if i = j then 1 else 0

theorem no_constant : ¬ ∃ q : Fin 100 → ℚ, ∑ i, q i = 1 ∧ ∀ j, Answers q (vertex j) := by
  rintro ⟨q, hs, hq⟩
  have hj : ∀ j, 1 / 99 ≤ q j := fun j => by
    have := hq j j; simp [vertex, d] at this; linarith
  have : ∑ _i : Fin 100, (1 / 99 : ℚ) ≤ ∑ i, q i := Finset.sum_le_sum fun j _ => hj j
  rw [hs] at this
  norm_num at this

def high : Fin 100 → ℚ := fun i => if i = 99 then 1 else 0

def low : Fin 100 → ℚ := fun i => if i = 99 then 0 else 1 / 99

theorem high_sum : ∑ i, high i = 1 := by simp [high]

theorem low_sum : ∑ i, low i = 1 := by
  simp only [low]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun i : Fin 100 => ¬ i = 99).card = 99 := by decide
  rw [this]; norm_num

theorem one_bit (p : Fin 100 → ℚ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    Answers (if d < p 99 then high else low) p := by
  have hd : d = 98 / 99 := rfl
  have hle : ∀ i, p i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    rwa [hs] at this
  have hpair : ∀ i, i ≠ 99 → p i + p 99 ≤ 1 := by
    intro i hi
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, 99}) (t := Finset.univ) (f := p)
      (Finset.subset_univ _) (fun j _ _ => hp j)
    rw [Finset.sum_pair hi, hs] at this
    exact this
  unfold Answers
  intro i
  split_ifs with h
  · by_cases hi : i = 99
    · subst hi; simp only [high, ↓reduceIte]; linarith [hle 99]
    · simp only [high, hi, ↓reduceIte]; have := hpair i hi; linarith
  · push Not at h
    by_cases hi : i = 99
    · subst hi; simp only [low, ↓reduceIte]; linarith
    · simp only [low, hi, ↓reduceIte]; have := hle i; linarith

end Hundred

theorem disclosure_tau {κ τ : ℝ} (hτ : 0 < τ) (hκ : 1 ≤ κ) :
    κ * (1 / τ) / (1 + (κ - 1) * (1 / τ)) = κ / (κ + τ - 1) := by
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  have h1 : κ + τ - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : τ + (κ - 1) ≠ 0 := ne_of_gt (by linarith)
  rw [eq_div_iff h1]
  field_simp
  ring

end Lex.NamedRival
