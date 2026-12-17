import Lex.CoreOD
import Lex.X29Cycle

set_option linter.unusedSectionVars false

namespace Lex.InfoGuarantee

open Finset Filter Lex.Contract
open Worlds.Space4 (B4 sw upto_sw)

def Sup2 (d v d' v' : ℝ) : Prop :=
  (∀ φ, Chooser φ → φ d + φ v ≤ φ d' + φ v') ∧ ∃ φ, Chooser φ ∧ φ d + φ v < φ d' + φ v'

theorem phi_minmax (φ : ℝ → ℝ) (d v : ℝ) : φ d + φ v = φ (min d v) + φ (max d v) := by
  rcases le_total d v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; ring

theorem weak2_iff {d v d' v' : ℝ} :
    (∀ φ, Chooser φ → φ d + φ v ≤ φ d' + φ v') ↔ min d v ≤ min d' v' ∧ d + v ≤ d' + v' := by
  constructor
  · intro hw
    have hs : d + v ≤ d' + v' := by simpa using hw id chooser_id
    refine ⟨?_, hs⟩
    set m := min d v
    have h := hw (fun x => min x m) (chooser_min m)
    beta_reduce at h
    rw [min_eq_right (min_le_left d v), min_eq_right (min_le_right d v)] at h
    have h1 : m ≤ d' := by
      by_contra hc
      push Not at hc
      have := min_le_right v' m
      rw [min_eq_left hc.le] at h
      linarith
    have h2 : m ≤ v' := by
      by_contra hc
      push Not at hc
      have := min_le_right d' m
      rw [min_eq_left hc.le] at h
      linarith
    exact le_min h1 h2
  · rintro ⟨hm, hs⟩ φ hφ
    rw [phi_minmax φ d v]
    have h3 : min d v + max d v ≤ d' + v' := by rw [min_add_max]; exact hs
    exact hφ.two_point_spread (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _)) h3

theorem sup2_iff {d v d' v' : ℝ} :
    Sup2 d v d' v' ↔ min d v ≤ min d' v' ∧ d + v ≤ d' + v' ∧ (min d v < min d' v' ∨ d + v < d' + v') := by
  constructor
  · rintro ⟨hw, φ, hφ, hlt⟩
    obtain ⟨hm, hs⟩ := weak2_iff.1 hw
    refine ⟨hm, hs, ?_⟩
    by_contra hns
    push Not at hns
    have em : min d v = min d' v' := le_antisymm hm hns.1
    have es : d + v = d' + v' := le_antisymm hs hns.2
    have eM : max d v = max d' v' := by
      have := min_add_max d v; have := min_add_max d' v'; linarith
    rw [phi_minmax φ d v, phi_minmax φ d' v', em, eM] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hm, hs, hstrict⟩
    refine ⟨weak2_iff.2 ⟨hm, hs⟩, ?_⟩
    rcases hstrict with h | h
    · refine ⟨fun x => min x (min d' v'), chooser_min _, ?_⟩
      beta_reduce
      rw [min_eq_right (min_le_left d' v'), min_eq_right (min_le_right d' v')]
      rcases le_total d v with hdv | hdv
      · rw [min_eq_left hdv] at h
        have := min_le_right v (min d' v')
        rw [min_eq_left h.le]
        linarith
      · rw [min_eq_right hdv] at h
        have := min_le_right d (min d' v')
        rw [min_eq_left h.le (a := v)]
        linarith
    · exact ⟨id, chooser_id, by simpa using h⟩

theorem sup2_of_raise {d v v' : ℝ} (h : v < v') : Sup2 d v d v' :=
  sup2_iff.2 ⟨min_le_min le_rfl h.le, by linarith, Or.inr (by linarith)⟩

section Nat

variable (Ω : Type) [Fintype Ω] [Nonempty Ω] (q : Ω → ℝ) (hq : ∀ ω, 0 < q ω)

noncomputable abbrev natC (L : Type) (F : Set L) (w : L → Ω → B4 → ℝ) : Contract sw :=
  Assemble.assemble L F
    { State := Fin 4 × Ω, states := Finset.univ, prob := fun s => q s.2, prob_pos := fun s => hq s.2
      bad := fun s => Worlds.oneBad 4 s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => (Worlds.oneBad_some_good (by norm_num) s.1).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => by
        obtain ⟨ω⟩ := ‹Nonempty Ω›
        obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := Worlds.oneBad_possible (n := 4) (by norm_num) b
        exact ⟨⟨(s, ω), hs⟩, ⟨(s', ω), hs'⟩⟩
      standing_split := fun L => by simp, animal_lower := fun _ _ h _ => by cases h }
    (.table (fun l s b => w l s.2 b) fun _ _ _ h => absurd trivial h)

noncomputable def mean (f : Ω → ℝ) : ℝ := (∑ ω, q ω * f ω) / ∑ ω, q ω

variable {Ω q}

theorem sumq_pos (hq' : ∀ ω, 0 < q ω) : 0 < ∑ ω, q ω := Finset.sum_pos (fun ω _ => hq' ω) Finset.univ_nonempty

variable {L : Type} {F : Set L} {w : L → Ω → B4 → ℝ}

theorem conduct_eq_iff (s s' : Fin 4 × Ω) :
    (natC Ω q hq L F w).conduct s' = (natC Ω q hq L F w).conduct s ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact (decide_eq_decide.mp (congrFun h s'.1)).1 rfl
  · intro h
    funext a
    unfold Contract.conduct
    exact decide_eq_decide.mpr (by show a = s'.1 ↔ a = s.1; rw [h])

omit [Nonempty Ω] in
theorem sum_class (s1 : Fin 4) (f : Ω → ℝ) :
    ∑ s' ∈ (Finset.univ : Finset (Fin 4 × Ω)).filter (fun s' => s'.1 = s1), f s'.2 = ∑ ω, f ω := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s1]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem apg_eq (l : L) (s : Fin 4 × Ω) (b : B4) :
    (natC Ω q hq L F w).apgProfile (fun _ => True) ((natC Ω q hq L F w).welfare l) s b =
      mean Ω q (fun ω => w l ω b) := by
  simp only [Contract.apgProfile, ite_true, Contract.conductPart]
  have hf : (natC Ω q hq L F w).states.filter
      (fun s' => (natC Ω q hq L F w).conduct s' = (natC Ω q hq L F w).conduct s) =
      (Finset.univ : Finset (Fin 4 × Ω)).filter (fun s' => s'.1 = s.1) :=
    Finset.filter_congr fun s' _ => conduct_eq_iff hq s s'
  rw [hf]
  unfold mean
  congr 1
  · exact sum_class s.1 (fun ω => q ω * w l ω b)
  · exact sum_class s.1 q

noncomputable def vals (w : L → Ω → B4 → ℝ) (l : L) (φ : ℝ → ℝ) : ℝ := ∑ b : B4, φ (mean Ω q (fun ω => w l ω b))

theorem valueAPG_eq {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (natC Ω q hq L F w).valueAPG (fun _ => True) T φ l = (∑ s : Fin 4 × Ω, q s.2) * vals (q := q) w l φ := by
  unfold Contract.valueAPG Contract.valueP vals
  rw [upto_sw hT, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [apg_eq hq]
  show q s.2 * 1 * _ = _
  ring

theorem sumS_pos (hq' : ∀ ω, 0 < q ω) : 0 < ∑ s : Fin 4 × Ω, q s.2 :=
  Finset.sum_pos (fun s _ => hq' s.2) Finset.univ_nonempty

theorem superiorAPG_iff (l l' : L) :
    (natC Ω q hq L F w).SuperiorAPG (fun _ => True) l' l ↔
      (∀ φ, Chooser φ → vals (q := q) w l φ ≤ vals (q := q) w l' φ) ∧
        ∃ φ, Chooser φ ∧ vals (q := q) w l φ < vals (q := q) w l' φ := by
  have hK := sumS_pos hq
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · obtain ⟨T, hT1, hT⟩ := ((eventually_ge_atTop 1).and hp).exists
      have := hT ψ hψ
      rw [valueAPG_eq hq hT1, valueAPG_eq hq hT1] at this
      exact le_of_mul_le_mul_left this hK
    · obtain ⟨T, hT1, hT⟩ := ((eventually_ge_atTop 1).and hs).exists
      rw [valueAPG_eq hq hT1, valueAPG_eq hq hT1] at hT
      exact lt_of_mul_lt_mul_left hT hK.le
  · rintro ⟨hw, φ, hφ, hs⟩
    refine ⟨eventually_atTop.2 ⟨1, fun T hT ψ hψ => ?_⟩, φ, hφ, eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [valueAPG_eq hq hT, valueAPG_eq hq hT]
      exact mul_le_mul_of_nonneg_left (hw ψ hψ) hK.le
    · rw [valueAPG_eq hq hT, valueAPG_eq hq hT]
      exact mul_lt_mul_of_pos_left hs hK

noncomputable def dm (w : L → Ω → B4 → ℝ) (l : L) : ℝ := mean Ω q (fun ω => w l ω 0)
noncomputable def vm (w : L → Ω → B4 → ℝ) (l : L) : ℝ := mean Ω q (fun ω => w l ω 3)

theorem mean_const (hq' : ∀ ω, 0 < q ω) (c : ℝ) : mean Ω q (fun _ => c) = c := by
  unfold mean
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ c (sumq_pos hq').ne'

theorem superiorAPG_iff_sup2 {c : ℝ} (hc : ∀ k ω, w k ω 1 = c ∧ w k ω 2 = c) (l l' : L) :
    (natC Ω q hq L F w).SuperiorAPG (fun _ => True) l' l ↔
      Sup2 (dm (q := q) w l) (vm (q := q) w l) (dm (q := q) w l') (vm (q := q) w l') := by
  have e : ∀ k φ, vals (q := q) w k φ = φ (dm (q := q) w k) + φ (vm (q := q) w k) + 2 * φ c := by
    intro k φ
    unfold vals dm vm
    rw [Fin.sum_univ_four]
    have h1 : (fun ω => w k ω 1) = fun _ => c := funext fun ω => (hc k ω).1
    have h2 : (fun ω => w k ω 2) = fun _ => c := funext fun ω => (hc k ω).2
    rw [h1, h2, mean_const hq]
    ring
  rw [superiorAPG_iff hq]
  unfold Sup2
  simp only [e]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by linarith [h1 ψ hψ], φ, hφ, by linarith⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => by linarith [h1 ψ hψ], φ, hφ, by linarith⟩

theorem justifiedAPG_iff {c : ℝ} (hc : ∀ k ω, w k ω 1 = c ∧ w k ω 2 = c) (l : L) :
    (natC Ω q hq L F w).JustifiedAPG (fun _ => True) l ↔
      l ∈ F ∧ ∀ l' ∈ F, ¬ Sup2 (dm (q := q) w l) (vm (q := q) w l) (dm (q := q) w l') (vm (q := q) w l') := by
  unfold Contract.JustifiedAPG
  exact and_congr Iff.rfl (forall₂_congr fun l' _ => not_congr (superiorAPG_iff_sup2 hq hc l l'))

theorem floor_iff (t : ℝ) (l : L) :
    Floor (natC Ω q hq L F w) t l ↔ ∀ ω b, t ≤ w l ω b := by
  constructor
  · intro h ω b; exact h (0, ω) b
  · intro h s b; exact h s.2 b

end Nat

section Transfer

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {q : Ω → ℝ} (hq : ∀ ω, 0 < q ω)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Ω → ι) (r : Ω → ℝ) (D c s B : ℝ)

abbrev TLaw (ι : Type) := ℝ × (ι → ℝ)

def tF : Set (TLaw ι) := {l | 0 ≤ l.1 ∧ l.1 ≤ B ∧ ∀ i, 0 ≤ l.2 i ∧ l.1 + l.2 i ≤ D}

noncomputable def tw (l : TLaw ι) (ω : Ω) (b : B4) : ℝ :=
  if b = 0 then D - l.1 - l.2 (σ ω) else if b = 3 then s * l.1 + r ω * l.2 (σ ω) else c

noncomputable abbrev tC : Contract sw := natC Ω q hq (TLaw ι) (tF D B) (tw σ r D c s)

noncomputable def Pw (k : ι) : ℝ := ∑ ω, if σ ω = k then q ω else 0

noncomputable def Rw (k : ι) : ℝ := ∑ ω, if σ ω = k then q ω * r ω else 0

omit [Nonempty Ω] [Fintype ι] in
theorem tw_others (l : TLaw ι) (ω : Ω) : tw σ r D c s l ω 1 = c ∧ tw σ r D c s l ω 2 = c := by
  simp [tw, show (1 : B4) ≠ 0 by decide, show (1 : B4) ≠ 3 by decide, show (2 : B4) ≠ 0 by decide,
    show (2 : B4) ≠ 3 by decide]

omit [Nonempty Ω] [Fintype Ω] [Fintype ι] in
theorem tw_zero (l : TLaw ι) (ω : Ω) : tw σ r D c s l ω 0 = D - l.1 - l.2 (σ ω) := by simp [tw]

omit [Nonempty Ω] [Fintype Ω] [Fintype ι] in
theorem tw_three (l : TLaw ι) (ω : Ω) : tw σ r D c s l ω 3 = s * l.1 + r ω * l.2 (σ ω) := by
  simp [tw, show (3 : B4) ≠ 0 by decide]

include hq in
theorem dm_eq (l : TLaw ι) :
    dm (q := q) (tw σ r D c s) l = D - l.1 - (∑ ω, q ω * l.2 (σ ω)) / ∑ ω, q ω := by
  have hQ := (sumq_pos hq).ne'
  unfold dm mean
  simp only [tw_zero]
  rw [show ∑ ω, q ω * (D - l.1 - l.2 (σ ω)) = (D - l.1) * ∑ ω, q ω - ∑ ω, q ω * l.2 (σ ω) by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring]
  field_simp

include hq in
theorem vm_eq (l : TLaw ι) :
    vm (q := q) (tw σ r D c s) l = s * l.1 + (∑ ω, q ω * (r ω * l.2 (σ ω))) / ∑ ω, q ω := by
  have hQ := (sumq_pos hq).ne'
  unfold vm mean
  simp only [tw_three]
  rw [show ∑ ω, q ω * (s * l.1 + r ω * l.2 (σ ω)) = s * l.1 * ∑ ω, q ω + ∑ ω, q ω * (r ω * l.2 (σ ω)) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring]
  field_simp

def JS (C : Contract sw) : Set C.Law := {l | C.JustifiedAPG (fun _ => True) l}

omit [Fintype ι] in
theorem tjust_iff (l : TLaw ι) :
    l ∈ JS (tC hq σ r D c s B) ↔ l ∈ tF D B ∧ ∀ l' ∈ tF D B,
      ¬ Sup2 (dm (q := q) (tw σ r D c s) l) (vm (q := q) (tw σ r D c s) l) (dm (q := q) (tw σ r D c s) l')
        (vm (q := q) (tw σ r D c s) l') :=
  justifiedAPG_iff hq (fun k ω => tw_others σ r D c s k ω) l

omit [Fintype ι] in
theorem tfloor_iff (t : ℝ) (l : TLaw ι) :
    Floor (tC hq σ r D c s B) t l ↔
      (∀ ω, t ≤ D - l.1 - l.2 (σ ω) ∧ t ≤ s * l.1 + r ω * l.2 (σ ω)) ∧ t ≤ c := by
  rw [floor_iff]
  constructor
  · intro h
    refine ⟨fun ω => ⟨by simpa [tw] using h ω 0, by simpa [tw] using h ω 3⟩, by
      simpa [tw, show (1 : B4) ≠ 0 by decide, show (1 : B4) ≠ 3 by decide] using h (Classical.arbitrary Ω) 1⟩
  · rintro ⟨h, hc⟩ ω b
    unfold tw
    split_ifs
    · exact (h ω).1
    · exact (h ω).2
    · exact hc

def bump (x : ι → ℝ) (k : ι) (t : ℝ) : ι → ℝ := fun i => x i + if i = k then t else 0

omit [Nonempty Ω] [Fintype ι] in
theorem sum_bump (f : Ω → ℝ) (x : ι → ℝ) (k : ι) (t : ℝ) :
    ∑ ω, f ω * bump x k t (σ ω) = ∑ ω, f ω * x (σ ω) + t * ∑ ω, if σ ω = k then f ω else 0 := by
  unfold bump
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

omit [Nonempty Ω] in
theorem exists_of_Pw {k : ι} (h : 0 < Pw (q := q) σ k) : ∃ ω, σ ω = k := by
  by_contra hn
  push Not at hn
  have : Pw (q := q) σ k = 0 := Finset.sum_eq_zero fun ω _ => by simp [hn ω]
  linarith

theorem exchange_defeats {k j : ι} (hPk : 0 < Pw (q := q) σ k) (hPj : 0 < Pw (q := q) σ j)
    (hmean : Rw (q := q) σ r k * Pw (q := q) σ j < Rw (q := q) σ r j * Pw (q := q) σ k) {l : TLaw ι}
    (hJ : l ∈ JS (tC hq σ r D c s B)) {t : ℝ} (ht : 0 < t) (hF : Floor (tC hq σ r D c s B) t l) : l.2 k = 0 := by
  obtain ⟨hlF, hnot⟩ := (tjust_iff hq σ r D c s B l).1 hJ
  obtain ⟨hy0, hyB, hx⟩ := hlF
  obtain ⟨hfl, -⟩ := (tfloor_iff hq σ r D c s B t l).1 hF
  obtain ⟨ωj, hωj⟩ := exists_of_Pw σ hPj
  have hslack : 0 < D - l.1 - l.2 j := by have := (hfl ωj).1; rw [hωj] at this; linarith
  by_contra hk0
  have hxk : 0 < l.2 k := lt_of_le_of_ne (hx k).1 (Ne.symm hk0)
  have hkj : k ≠ j := by rintro rfl; exact lt_irrefl _ hmean
  set Pk := Pw (q := q) σ k
  set Pj := Pw (q := q) σ j
  set ε := min (l.2 k * Pk) ((D - l.1 - l.2 j) * Pj) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; exact half_pos (lt_min (mul_pos hxk hPk) (mul_pos hslack hPj))
  have hεk : ε / Pk ≤ l.2 k / 2 := by
    rw [div_le_iff₀ hPk, hε]
    have := min_le_left (l.2 k * Pk) ((D - l.1 - l.2 j) * Pj); linarith
  have hεj : ε / Pj ≤ (D - l.1 - l.2 j) / 2 := by
    rw [div_le_iff₀ hPj, hε]
    have := min_le_right (l.2 k * Pk) ((D - l.1 - l.2 j) * Pj); linarith
  have hεk0 : 0 < ε / Pk := div_pos hε0 hPk
  have hεj0 : 0 < ε / Pj := div_pos hε0 hPj
  set x' := bump (bump l.2 k (-(ε / Pk))) j (ε / Pj)
  have hx'k : x' k = l.2 k - ε / Pk := by simp [x', bump, hkj]; ring
  have hx'j : x' j = l.2 j + ε / Pj := by simp [x', bump, Ne.symm hkj]
  have hx'o : ∀ i, i ≠ k → i ≠ j → x' i = l.2 i := by intro i hik hij; simp [x', bump, hik, hij]
  have hfeas : (l.1, x') ∈ tF D B := by
    refine ⟨hy0, hyB, fun i => ?_⟩
    show 0 ≤ x' i ∧ l.1 + x' i ≤ D
    by_cases hik : i = k
    · rw [hik, hx'k]; constructor <;> linarith [(hx k).2]
    · by_cases hij : i = j
      · rw [hij, hx'j]; constructor <;> linarith [(hx j).1]
      · rw [hx'o i hik hij]; exact hx i
  have hE : ∑ ω, q ω * x' (σ ω) = ∑ ω, q ω * l.2 (σ ω) := by
    simp only [x']
    rw [sum_bump, sum_bump]
    change _ + -(ε / Pk) * Pk + ε / Pj * Pj = _
    rw [neg_mul, div_mul_cancel₀ _ hPk.ne', div_mul_cancel₀ _ hPj.ne']; ring
  have hR : ∑ ω, q ω * (r ω * x' (σ ω)) = ∑ ω, q ω * (r ω * l.2 (σ ω)) +
      ε * (Rw (q := q) σ r j / Pj - Rw (q := q) σ r k / Pk) := by
    have e : ∀ y : ι → ℝ, ∑ ω, q ω * (r ω * y (σ ω)) = ∑ ω, (q ω * r ω) * y (σ ω) :=
      fun y => Finset.sum_congr rfl fun ω _ => by ring
    simp only [x']
    rw [e, e, sum_bump, sum_bump]
    change _ + -(ε / Pk) * Rw (q := q) σ r k + ε / Pj * Rw (q := q) σ r j = _
    ring
  have hgain : 0 < Rw (q := q) σ r j / Pj - Rw (q := q) σ r k / Pk := by
    rw [sub_pos, div_lt_div_iff₀ hPk hPj]; linarith
  refine hnot (l.1, x') hfeas ?_
  rw [dm_eq hq, dm_eq hq, vm_eq hq, vm_eq hq]
  simp only
  rw [hE, hR]
  have hQ := sumq_pos hq
  refine sup2_of_raise ?_
  have : 0 < ε * (Rw (q := q) σ r j / Pj - Rw (q := q) σ r k / Pk) / ∑ ω, q ω :=
    div_pos (mul_pos hε0 hgain) hQ
  rw [add_div]; linarith

theorem signal_no_guarantee (hB : B = 0) {k j : ι} (hPk : 0 < Pw (q := q) σ k)
    (hPj : 0 < Pw (q := q) σ j)
    (hmean : Rw (q := q) σ r k * Pw (q := q) σ j < Rw (q := q) σ r j * Pw (q := q) σ k) {l : TLaw ι}
    (hJ : l ∈ JS (tC hq σ r D c s B)) {t : ℝ} (ht : 0 < t) : ¬ Floor (tC hq σ r D c s B) t l := by
  intro hF
  have hk := exchange_defeats hq σ r D c s B hPk hPj hmean hJ ht hF
  have hy : l.1 = 0 := by
    have := ((tjust_iff hq σ r D c s B l).1 hJ).1; obtain ⟨h0, hB', -⟩ := this; rw [hB] at hB'; linarith
  obtain ⟨ωk, hωk⟩ := exists_of_Pw σ hPk
  have := (((tfloor_iff hq σ r D c s B t l).1 hF).1 ωk).2
  rw [hωk, hk, hy] at this
  simp at this
  linarith

omit [Nonempty Ω] in
theorem sum_regroup (f : Ω → ℝ) (x : ι → ℝ) :
    ∑ ω, f ω * x (σ ω) = ∑ k, x k * ∑ ω, if σ ω = k then f ω else 0 := by
  have : ∀ ω, f ω * x (σ ω) = ∑ k, if σ ω = k then x k * f ω else 0 := by
    intro ω; rw [Finset.sum_ite_eq]; simp [mul_comm]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp

theorem channel_necessary (hs0 : 0 ≤ s) {b : ℝ} {i j : ι} (hPi : 0 < Pw (q := q) σ i)
    (hPj : 0 < Pw (q := q) σ j) (hRj : Rw (q := q) σ r j = b * Pw (q := q) σ j)
    (hRi : Rw (q := q) σ r i < b * Pw (q := q) σ i) {l : TLaw ι} (hJ : l ∈ JS (tC hq σ r D c s B)) {t : ℝ}
    (ht : 0 < t) (hF : Floor (tC hq σ r D c s B) t l) :
    b ≤ s ∧ t ≤ c ∧ t ≤ s * B ∧ t * (1 + s) ≤ D * s := by
  have hmean : Rw (q := q) σ r i * Pw (q := q) σ j < Rw (q := q) σ r j * Pw (q := q) σ i := by
    rw [hRj]; nlinarith
  have hi := exchange_defeats hq σ r D c s B hPi hPj hmean hJ ht hF
  obtain ⟨hlF, hnot⟩ := (tjust_iff hq σ r D c s B l).1 hJ
  obtain ⟨hy0, hyB, hx⟩ := hlF
  obtain ⟨hfl, hc⟩ := (tfloor_iff hq σ r D c s B t l).1 hF
  obtain ⟨ωi, hωi⟩ := exists_of_Pw σ hPi
  obtain ⟨ωj, hωj⟩ := exists_of_Pw σ hPj
  have hrec : t ≤ s * l.1 := by have := (hfl ωi).2; rw [hωi, hi] at this; simpa using this
  have hdon : t ≤ D - l.1 := by have := (hfl ωi).1; rw [hωi, hi] at this; simpa using this
  have hslack : 0 < D - l.1 - l.2 j := by have := (hfl ωj).1; rw [hωj] at this; linarith
  have hy : 0 < l.1 := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h] at hrec; simp at hrec; linarith
    · exact h
  refine ⟨?_, hc, hrec.trans (mul_le_mul_of_nonneg_left hyB hs0), by nlinarith⟩

  by_contra hsb
  push Not at hsb
  set Pj := Pw (q := q) σ j
  set Q := ∑ ω, q ω
  have hQ : 0 < Q := sumq_pos hq
  set δ := min l.1 ((D - l.1 - l.2 j) * Pj / Q) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min hy (div_pos (mul_pos hslack hPj) hQ))
  have hδy : δ ≤ l.1 / 2 := by have := min_le_left l.1 ((D - l.1 - l.2 j) * Pj / Q); rw [hδ]; linarith
  have hδj : δ * Q / Pj ≤ (D - l.1 - l.2 j) / 2 := by
    have := min_le_right l.1 ((D - l.1 - l.2 j) * Pj / Q)
    rw [div_le_iff₀ hPj]
    have h2 : δ ≤ (D - l.1 - l.2 j) * Pj / Q / 2 := by rw [hδ]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hQ.le
    rw [show (D - l.1 - l.2 j) * Pj / Q / 2 * Q = (D - l.1 - l.2 j) * Pj / 2 by field_simp] at h3
    linarith
  have hδj0 : 0 < δ * Q / Pj := div_pos (mul_pos hδ0 hQ) hPj
  set x' := bump l.2 j (δ * Q / Pj)
  have hfeas : (l.1 - δ, x') ∈ tF D B := by
    refine ⟨by linarith, by linarith, fun k => ?_⟩
    by_cases hkj : k = j
    · subst hkj; simp only [x', bump, ite_true]; constructor <;> linarith [(hx k).1]
    · simp only [x', bump, hkj, ite_false, add_zero]; constructor <;> linarith [(hx k).1, (hx k).2]
  refine hnot (l.1 - δ, x') hfeas ?_
  rw [dm_eq hq, dm_eq hq, vm_eq hq, vm_eq hq]
  simp only [x']
  have e : ∀ y : ι → ℝ, ∑ ω, q ω * (r ω * y (σ ω)) = ∑ ω, (q ω * r ω) * y (σ ω) :=
    fun y => Finset.sum_congr rfl fun ω _ => by ring
  rw [e, e, sum_bump, sum_bump]
  change Sup2 _ _ (D - (l.1 - δ) - (_ + δ * Q / Pj * Pj) / Q) (s * (l.1 - δ) + (_ + δ * Q / Pj * Rw (q := q) σ r j) / Q)
  rw [div_mul_cancel₀ _ hPj.ne', hRj]
  have e1 : D - (l.1 - δ) - (∑ ω, q ω * l.2 (σ ω) + δ * Q) / Q = D - l.1 - (∑ ω, q ω * l.2 (σ ω)) / Q := by
    field_simp; ring
  have e2 : s * (l.1 - δ) + (∑ ω, q ω * r ω * l.2 (σ ω) + δ * Q / Pj * (b * Pj)) / Q =
      s * l.1 + (∑ ω, q ω * r ω * l.2 (σ ω)) / Q + δ * (b - s) := by
    field_simp; ring
  rw [e1, e2]
  exact sup2_of_raise (by nlinarith)

theorem channel_sufficient (hs : 0 < s) (hs1 : s < 1)
    (hR : ∀ k, Rw (q := q) σ r k ≤ s * Pw (q := q) σ k) {h : ℝ} (hh : 0 ≤ h) (hc : h ≤ c) (hB : h ≤ s * B)
    (hD : h * (1 + s) ≤ D * s) :
    ((h / s, fun _ => 0) : TLaw ι) ∈ JS (tC hq σ r D c s B) ∧ Floor (tC hq σ r D c s B) h (h / s, fun _ => 0) := by
  have hy : h / s ≤ D - h := by rw [div_le_iff₀ hs]; nlinarith
  have hyB : h / s ≤ B := by rw [div_le_iff₀ hs]; linarith
  have hsy : s * (h / s) = h := mul_div_cancel₀ h hs.ne'
  have hQ := sumq_pos hq
  have hfeas : ((h / s, fun _ => 0) : TLaw ι) ∈ tF D B :=
    ⟨div_nonneg hh hs.le, hyB, fun _ => ⟨le_rfl, by simp; linarith⟩⟩
  refine ⟨(tjust_iff hq σ r D c s B _).2 ⟨hfeas, fun l' hl' hsup => ?_⟩, ?_⟩
  · obtain ⟨hy0', hyB', hx'⟩ := hl'
    rw [dm_eq hq, dm_eq hq, vm_eq hq, vm_eq hq] at hsup
    simp only [mul_zero, Finset.sum_const_zero, zero_div, sub_zero, add_zero] at hsup
    rw [hsy] at hsup
    obtain ⟨hm, hsum, hstr⟩ := sup2_iff.1 hsup
    set E := (∑ ω, q ω * l'.2 (σ ω)) / ∑ ω, q ω
    set V := (∑ ω, q ω * (r ω * l'.2 (σ ω))) / ∑ ω, q ω
    have hVE : V ≤ s * E := by
      have e : ∀ ω, q ω * (r ω * l'.2 (σ ω)) = (q ω * r ω) * l'.2 (σ ω) := fun ω => by ring
      have h1 : ∑ ω, q ω * (r ω * l'.2 (σ ω)) ≤ s * ∑ ω, q ω * l'.2 (σ ω) := by
        have e1 := sum_regroup σ (fun ω => q ω * r ω) l'.2
        have e2 := sum_regroup σ q l'.2
        simp only [e]
        rw [e1, e2, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have := mul_le_mul_of_nonneg_left (hR k) (hx' k).1
        unfold Rw Pw at this
        linarith
      simp only [V, E]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 hQ.le
    have hmin0 : min (D - h / s) h = h := min_eq_right (by linarith)
    rw [hmin0] at hm hstr
    have hv : h ≤ s * l'.1 + V := hm.trans (min_le_right _ _)
    have hT : h / s ≤ l'.1 + E := by
      rw [div_le_iff₀ hs]; nlinarith

    have hsum' : D - l'.1 - E + (s * l'.1 + V) ≤ D - h / s + h := by
      have : (1 - s) * (h / s) ≤ (1 - s) * (l'.1 + E) := mul_le_mul_of_nonneg_left hT (by linarith)
      have e3 : h = s * (h / s) := hsy.symm
      nlinarith
    rcases hstr with h1 | h1
    ·
      have hv' : h < s * l'.1 + V := lt_of_lt_of_le h1 (min_le_right _ _)
      have hT' : h / s < l'.1 + E := by rw [div_lt_iff₀ hs]; nlinarith
      have : (1 - s) * (h / s) < (1 - s) * (l'.1 + E) := mul_lt_mul_of_pos_left hT' (by linarith)
      have e3 : h = s * (h / s) := hsy.symm
      nlinarith
    · linarith
  · refine (tfloor_iff hq σ r D c s B h _).2 ⟨fun ω => ⟨by simp; linarith, by simp [hsy]⟩, hc⟩

end Transfer

section Levels

def OtherTestsTie (C : Contract sw) (A : (C.State → sw.Being → ℝ) → C.State → sw.Being → ℝ) (S : Set C.Law)
    (compt : C.State → sw.Being → Prop) (lift : C.Law → sw.Being → sw.Liberty → C.Law) : Prop :=
  ∀ P ∈ [SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C], ∀ a ∈ S, ∀ b ∈ S, P a → P b

theorem undom_append_none {α : Type*} {Ps : List (α → Prop)} {Fl : α → Prop} {S : Set α}
    (hc : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, P a → P b) (hno : ∀ b ∈ S, ¬ Fl b) :
    MinCascade.undom (Ps ++ [Fl]) S = S := by
  ext a
  refine ⟨fun h => h.1, fun ha => ⟨ha, fun b hb ⟨_, P, hP, hPb, hPa⟩ => ?_⟩⟩
  rcases List.mem_append.1 hP with hP | hP
  · exact hPa (hc P hP b hb a ha hPb)
  · rw [List.mem_singleton] at hP; subst hP; exact hno b hb hPb

variable {C : Contract sw} {A : (C.State → sw.Being → ℝ) → C.State → sw.Being → ℝ} {S : Set C.Law}
  {compt : C.State → sw.Being → Prop} {lift : C.Law → sw.Being → sw.Liberty → C.Law}

theorem od_met (htie : OtherTestsTie C A S compt lift) {t : ℝ} (hne : ∃ b ∈ S, Floor C t b) :
    C.OrderOfDecision A S compt lift t = {a | a ∈ S ∧ Floor C t a} :=
  X29Cycle.undom_append_tied (Ps := [SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C]) htie hne

theorem od_none (htie : OtherTestsTie C A S compt lift) {t : ℝ} (hno : ∀ b ∈ S, ¬ Floor C t b) :
    C.OrderOfDecision A S compt lift t = S :=
  undom_append_none (Ps := [SufferingTest C A S, WeighedFreedomStrict C compt lift, RightsTest C]) htie hno

def Greatest (C : Contract sw) (S : Set C.Law) (h : ℝ) : Prop :=
  (∃ l ∈ S, Floor C h l) ∧ ∀ l ∈ S, ∀ t, Floor C t l → t ≤ h

def Least (C : Contract sw) (S : Set C.Law) (w : ℝ) : Prop :=
  (∀ l ∈ S, Floor C w l) ∧ ∃ l ∈ S, ∀ t, Floor C t l → t ≤ w

theorem otherTestsTie_of_plain (C : Contract sw) (A : (C.State → sw.Being → ℝ) → C.State → sw.Being → ℝ)
    (S : Set C.Law) (compt : C.State → sw.Being → Prop) (lift : C.Law → sw.Being → sw.Liberty → C.Law)
    (hs : ∀ l ∈ S, ∀ st b, C.suffering l st b = 0) (hf : ∀ l b x, C.free l b x) (hh : ∀ l b r, C.holds l b r) :
    OtherTestsTie C A S compt lift := by
  intro P hP a _ b hb _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · intro l' hl' hsup
    exfalso
    have e : negS C l' = negS C b := funext fun st => funext fun x => by simp [negS, hs l' hl', hs b hb]
    rw [e] at hsup
    obtain ⟨-, φ, -, h⟩ := hsup
    obtain ⟨T, hT⟩ := h.exists
    exact lt_irrefl _ hT
  · exact weighedFreedomStrict_of_free fun x y => hf b x y
  · exact fun r x y _ _ _ => iff_of_true (hh b x r) (hh b y r)

theorem x29_otherTestsTie {ρ : ℝ} (h0 : 0 < ρ) (A : ((X29Cycle.xC ρ).State → sw.Being → ℝ) →
    (X29Cycle.xC ρ).State → sw.Being → ℝ) (compt : (X29Cycle.xC ρ).State → sw.Being → Prop)
    (lift : (X29Cycle.xC ρ).Law → sw.Being → sw.Liberty → (X29Cycle.xC ρ).Law) :
    X29Cycle.OtherTestsTie ρ A compt lift := by
  refine otherTestsTie_of_plain (X29Cycle.xC ρ) A (X29Cycle.Jset ρ) compt lift ?_ (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
  intro l hl st b
  obtain ⟨h4l, h4r⟩ := hl.1
  show max (-(X29Cycle.wX ρ l st b)) 0 = 0
  have : 0 ≤ X29Cycle.wX ρ l st b := by
    unfold X29Cycle.wX
    split_ifs
    · linarith
    · positivity
    · norm_num
  exact max_eq_right (by linarith)

theorem x29_record_instance (A : ((X29Cycle.xC (1 / 2)).State → sw.Being → ℝ) →
    (X29Cycle.xC (1 / 2)).State → sw.Being → ℝ) (compt : (X29Cycle.xC (1 / 2)).State → sw.Being → Prop)
    (lift : (X29Cycle.xC (1 / 2)).Law → sw.Being → sw.Liberty → (X29Cycle.xC (1 / 2)).Law) (x : ℝ) :
    x ∈ (X29Cycle.xC (1 / 2)).OrderOfDecision A (X29Cycle.Jset (1 / 2)) compt lift (X29Cycle.hX (1 / 2)) ↔
      2 ≤ x ∧ x ≤ 8 / 3 :=
  (X29Cycle.record_instance (x29_otherTestsTie (by norm_num) A compt lift) x).2

end Levels

section Transfer2

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {q : Ω → ℝ} (hq : ∀ ω, 0 < q ω)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Ω → ι) (r : Ω → ℝ) (D c s B : ℝ)

theorem floor_le_c {l : TLaw ι} {t : ℝ} (h : Floor (tC hq σ r D c s B) t l) : t ≤ c :=
  ((tfloor_iff hq σ r D c s B t l).1 h).2

theorem floor_zero (hr : ∀ ω, 0 ≤ r ω) (hs : 0 ≤ s) (hc : 0 ≤ c) {l : TLaw ι} (hl : l ∈ tF D B) :
    Floor (tC hq σ r D c s B) 0 l := by
  obtain ⟨hy, -, hx⟩ := hl
  refine (tfloor_iff hq σ r D c s B 0 l).2 ⟨fun ω => ⟨by linarith [(hx (σ ω)).2], ?_⟩, hc⟩
  exact add_nonneg (mul_nonneg hs hy) (mul_nonneg (hr ω) (hx (σ ω)).1)

theorem justified_of_max {l : TLaw ι} (hl : l ∈ tF D B)
    (hmax : ∀ l' ∈ tF D B,
      min (dm (q := q) (tw σ r D c s) l') (vm (q := q) (tw σ r D c s) l') + dm (q := q) (tw σ r D c s) l' +
          vm (q := q) (tw σ r D c s) l' ≤
        min (dm (q := q) (tw σ r D c s) l) (vm (q := q) (tw σ r D c s) l) + dm (q := q) (tw σ r D c s) l +
          vm (q := q) (tw σ r D c s) l) :
    l ∈ JS (tC hq σ r D c s B) := by
  refine (tjust_iff hq σ r D c s B l).2 ⟨hl, fun l' hl' h => ?_⟩
  obtain ⟨hm, hs', hstr⟩ := sup2_iff.1 h
  have := hmax l' hl'
  rcases hstr with h1 | h1 <;> linarith

end Transfer2

section Example

noncomputable def r2 : Fin 2 → ℝ := ![2 / 5, 4 / 5]

theorem one_pos2 : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ => one_pos

theorem r2_nonneg : ∀ ω, 0 ≤ r2 ω := by intro ω; fin_cases ω <;> norm_num [r2]

noncomputable abbrev CA : Contract sw := tC (q := fun _ : Fin 2 => (1 : ℝ)) one_pos2 (fun _ => ()) r2 4 1 0 0

noncomputable abbrev CB : Contract sw := tC (q := fun _ : Fin 2 => (1 : ℝ)) one_pos2 id r2 4 1 0 0

noncomputable abbrev CH (s B : ℝ) : Contract sw := tC (q := fun _ : Fin 2 => (1 : ℝ)) one_pos2 id r2 4 1 s B

theorem caseA_dm (l : TLaw Unit) : dm (q := fun _ : Fin 2 => (1 : ℝ)) (tw (fun _ => ()) r2 4 1 0) l = 4 - l.1 - l.2 () := by
  rw [dm_eq one_pos2]; simp only [Fin.sum_univ_two, one_mul]; ring

theorem caseA_vm (l : TLaw Unit) : vm (q := fun _ : Fin 2 => (1 : ℝ)) (tw (fun _ => ()) r2 4 1 0) l = 3 / 5 * l.2 () := by
  rw [vm_eq one_pos2]; simp only [Fin.sum_univ_two, one_mul, r2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem caseB_dm (l : TLaw (Fin 2)) :
    dm (q := fun _ : Fin 2 => (1 : ℝ)) (tw id r2 4 1 s) l = 4 - l.1 - (l.2 0 + l.2 1) / 2 := by
  rw [dm_eq one_pos2]; simp only [Fin.sum_univ_two, one_mul, id]; ring

theorem caseB_vm (l : TLaw (Fin 2)) :
    vm (q := fun _ : Fin 2 => (1 : ℝ)) (tw id r2 4 1 s) l = s * l.1 + (2 / 5 * l.2 0 + 4 / 5 * l.2 1) / 2 := by
  rw [vm_eq one_pos2]; simp only [Fin.sum_univ_two, one_mul, id, r2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem caseA_floor (t : ℝ) (l : TLaw Unit) :
    Floor CA t l ↔ t ≤ 4 - l.1 - l.2 () ∧ t ≤ 2 / 5 * l.2 () ∧ t ≤ 4 / 5 * l.2 () ∧ t ≤ 1 := by
  rw [tfloor_iff]
  simp only [Fin.forall_fin_two, r2, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    zero_add]
  tauto

theorem caseB_floor (s B t : ℝ) (l : TLaw (Fin 2)) :
    Floor (CH s B) t l ↔ (t ≤ 4 - l.1 - l.2 0 ∧ t ≤ s * l.1 + 2 / 5 * l.2 0) ∧
      (t ≤ 4 - l.1 - l.2 1 ∧ t ≤ s * l.1 + 4 / 5 * l.2 1) ∧ t ≤ 1 := by
  rw [tfloor_iff]
  simp only [Fin.forall_fin_two, r2, Matrix.cons_val_zero, Matrix.cons_val_one, id]
  tauto

theorem caseA_J (l : TLaw Unit) : l ∈ JS CA ↔ l.1 = 0 ∧ 0 ≤ l.2 () ∧ l.2 () ≤ 5 / 2 := by
  rw [tjust_iff]
  simp only [caseA_dm, caseA_vm]
  constructor
  · rintro ⟨⟨h0, hB, hx⟩, hn⟩
    have hy : l.1 = 0 := le_antisymm hB h0
    refine ⟨hy, (hx ()).1, ?_⟩
    by_contra hgt
    push Not at hgt
    refine hn (0, fun _ => 5 / 2) ⟨le_rfl, le_rfl, fun _ => ⟨by norm_num, by norm_num⟩⟩ (sup2_iff.2 ?_)
    simp only [hy]
    have hm : min (4 - 0 - l.2 ()) (3 / 5 * l.2 ()) ≤ 4 - l.2 () := by simp
    have e : min (4 - 0 - (5 / 2 : ℝ)) (3 / 5 * (5 / 2)) = 3 / 2 := by norm_num
    rw [e]
    refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · rintro ⟨hy, h0, h52⟩
    refine ⟨⟨by rw [hy], by rw [hy], fun _ => ⟨h0, by rw [hy]; linarith⟩⟩, fun l' hl' h => ?_⟩
    obtain ⟨h0', hB', hx'⟩ := hl'
    have hy' : l'.1 = 0 := le_antisymm hB' h0'
    obtain ⟨hm, hs, hstr⟩ := sup2_iff.1 h
    rw [hy, hy'] at hm hs hstr
    rw [min_eq_right (by linarith : 3 / 5 * l.2 () ≤ 4 - 0 - l.2 ())] at hm hstr
    have h1 : l.2 () ≤ l'.2 () := by have := min_le_right (4 - 0 - l'.2 ()) (3 / 5 * l'.2 ()); linarith
    have h2 : l'.2 () ≤ l.2 () := by linarith
    have e : l'.2 () = l.2 () := le_antisymm h2 h1
    rw [e] at hstr
    rcases hstr with h3 | h3
    · have := min_le_right (4 - 0 - l.2 ()) (3 / 5 * l.2 ()); linarith
    · linarith

noncomputable def lA : TLaw Unit := (0, fun _ => 5 / 2)

theorem lA_floor : Floor CA 1 lA := by rw [caseA_floor]; norm_num [lA]

theorem caseA_H : Greatest CA (tF 4 0) 1 :=
  ⟨⟨lA, ⟨le_rfl, le_rfl, fun _ => ⟨by norm_num [lA], by norm_num [lA]⟩⟩, lA_floor⟩,
    fun _ _ _ h => floor_le_c one_pos2 _ r2 4 1 0 0 h⟩

theorem caseA_G : Greatest CA (JS CA) 1 :=
  ⟨⟨lA, (caseA_J lA).2 ⟨rfl, by norm_num [lA], by norm_num [lA]⟩, lA_floor⟩,
    fun _ _ _ h => floor_le_c one_pos2 _ r2 4 1 0 0 h⟩

theorem caseA_P {compt lift} (htie : OtherTestsTie CA (CA.apgProfile fun _ => True) (JS CA) compt lift) :
    CA.OrderOfDecision (CA.apgProfile fun _ => True) (JS CA) compt lift 1 = {l | l.1 = 0 ∧ l.2 () = 5 / 2} := by
  rw [od_met htie caseA_G.1]
  ext l
  constructor
  · rintro ⟨hJ, hF⟩
    obtain ⟨hy, -, h52⟩ := (caseA_J l).1 hJ
    obtain ⟨-, h2, -⟩ := (caseA_floor 1 l).1 hF
    exact ⟨hy, le_antisymm h52 (by linarith)⟩
  · rintro ⟨hy, hx⟩
    refine ⟨(caseA_J l).2 ⟨hy, by rw [hx]; norm_num, by rw [hx]⟩, (caseA_floor 1 l).2 ?_⟩
    rw [hx, hy]; norm_num

theorem caseA_W {compt lift} (htie : OtherTestsTie CA (CA.apgProfile fun _ => True) (JS CA) compt lift) :
    Least CA (CA.OrderOfDecision (CA.apgProfile fun _ => True) (JS CA) compt lift 1) 1 := by
  rw [caseA_P htie]
  refine ⟨fun l ⟨hy, hx⟩ => ?_, lA, ⟨rfl, rfl⟩, fun _ h => floor_le_c one_pos2 _ r2 4 1 0 0 h⟩
  rw [caseA_floor, hy, hx]; norm_num

theorem Pw_id (k : Fin 2) : Pw (q := fun _ : Fin 2 => (1 : ℝ)) id k = 1 := by
  fin_cases k <;> simp [Pw]

theorem Rw_id (k : Fin 2) : Rw (q := fun _ : Fin 2 => (1 : ℝ)) id r2 k = r2 k := by
  fin_cases k <;> simp [Rw]

theorem caseB_noPos {l : TLaw (Fin 2)} (hJ : l ∈ JS CB) {t : ℝ} (ht : 0 < t) : ¬ Floor CB t l :=
  signal_no_guarantee one_pos2 id r2 4 1 0 0 rfl (k := 0) (j := 1) (by rw [Pw_id]; norm_num)
    (by rw [Pw_id]; norm_num) (by rw [Pw_id, Pw_id, Rw_id, Rw_id]; norm_num [r2]) hJ ht

noncomputable def lB : TLaw (Fin 2) := (0, ![4 / 7, 4])

theorem lB_just : lB ∈ JS CB := by
  rw [tjust_iff]
  simp only [caseB_dm, caseB_vm]
  refine ⟨⟨le_rfl, le_rfl, fun i => ?_⟩, fun l' hl' h => ?_⟩
  · fin_cases i <;> norm_num [lB]
  · obtain ⟨h0', hB', hx'⟩ := hl'
    have hy' : l'.1 = 0 := le_antisymm hB' h0'
    obtain ⟨hm, hs, hstr⟩ := sup2_iff.1 h
    simp only [lB, Matrix.cons_val_zero, Matrix.cons_val_one, hy'] at hm hs hstr
    have e : min (4 - 0 - (4 / 7 + 4) / 2 : ℝ) (0 * 0 + (2 / 5 * (4 / 7) + 4 / 5 * 4) / 2) = 12 / 7 := by norm_num
    rw [e] at hm hstr
    have hd := hm.trans (min_le_left _ _)
    have hv := hm.trans (min_le_right _ _)
    have h1 := (hx' 1).2
    rw [hy'] at h1
    have hv' : 0 * 0 + (2 / 5 * l'.2 0 + 4 / 5 * l'.2 1) / 2 = 12 / 7 := by linarith
    have hd' : 4 - 0 - (l'.2 0 + l'.2 1) / 2 = 12 / 7 := by linarith
    rw [hv', hd', min_self] at hstr
    norm_num at hstr

theorem lB_floor0 : Floor CB 0 lB := by
  rw [caseB_floor]; norm_num [lB]

theorem caseB_G : Greatest CB (JS CB) 0 :=
  ⟨⟨lB, lB_just, lB_floor0⟩, fun _ hl t ht => by by_contra h; push Not at h; exact caseB_noPos hl h ht⟩

noncomputable def lF : TLaw (Fin 2) := (0, fun _ => 5 / 2)

theorem caseB_H : Greatest CB (tF 4 0) 1 :=
  ⟨⟨lF, ⟨le_rfl, le_rfl, fun _ => ⟨by norm_num [lF], by norm_num [lF]⟩⟩, by rw [caseB_floor]; norm_num [lF]⟩,
    fun _ _ _ h => floor_le_c one_pos2 _ r2 4 1 0 0 h⟩

theorem caseB_P {compt lift} (htie : OtherTestsTie CB (CB.apgProfile fun _ => True) (JS CB) compt lift) {t : ℝ}
    (ht : 0 < t) : CB.OrderOfDecision (CB.apgProfile fun _ => True) (JS CB) compt lift t = JS CB :=
  od_none htie fun _ hb => caseB_noPos hb ht

theorem caseB_W {compt lift} (htie : OtherTestsTie CB (CB.apgProfile fun _ => True) (JS CB) compt lift) :
    Least CB (CB.OrderOfDecision (CB.apgProfile fun _ => True) (JS CB) compt lift 1) 0 := by
  rw [caseB_P htie one_pos]
  exact ⟨fun l hl => floor_zero one_pos2 _ r2 4 1 0 0 r2_nonneg le_rfl zero_le_one ((tjust_iff _ _ _ _ _ _ _ l).1 hl).1,
    caseB_G.1.choose, caseB_G.1.choose_spec.1, caseB_G.2 _ caseB_G.1.choose_spec.1⟩

theorem caseB_rows :
    CB.SuperiorAPG (fun _ => True) ((0 : ℝ), ![2, 3]) lF ∧ CB.SuperiorAPG (fun _ => True) lB ((0 : ℝ), ![2, 3]) := by
  constructor <;> rw [superiorAPG_iff_sup2 one_pos2 (fun k ω => tw_others id r2 4 1 0 k ω), caseB_dm, caseB_dm,
    caseB_vm, caseB_vm] <;> refine sup2_iff.2 ?_ <;> norm_num [lF, lB]

theorem CH_floor_one {s B : ℝ} (hB : 0 ≤ B) : Greatest (CH s B) (tF 4 B) 1 :=
  ⟨⟨lF, ⟨le_rfl, hB, fun _ => ⟨by norm_num [lF], by norm_num [lF]⟩⟩, by rw [caseB_floor]; norm_num [lF]⟩,
    fun _ _ _ h => floor_le_c one_pos2 _ r2 4 1 _ _ h⟩

theorem channel_nec_ex {s B : ℝ} (hs : 0 ≤ s) {l : TLaw (Fin 2)} (hJ : l ∈ JS (CH s B)) {t : ℝ} (ht : 0 < t)
    (hF : Floor (CH s B) t l) : 4 / 5 ≤ s ∧ t ≤ s * B :=
  have h := channel_necessary one_pos2 id r2 4 1 s B hs (b := 4 / 5) (i := 0) (j := 1) (by rw [Pw_id]; norm_num)
    (by rw [Pw_id]; norm_num) (by rw [Pw_id, Rw_id]; norm_num [r2]) (by rw [Pw_id, Rw_id]; norm_num [r2]) hJ ht hF
  ⟨h.1, h.2.2.1⟩

theorem channel_suf_ex {s B h : ℝ} (hs45 : 4 / 5 ≤ s) (hs1 : s < 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hB : h ≤ s * B) :
    ((h / s, fun _ => 0) : TLaw (Fin 2)) ∈ JS (CH s B) ∧ Floor (CH s B) h (h / s, fun _ => 0) :=
  channel_sufficient one_pos2 id r2 4 1 s B (by linarith) hs1
    (fun k => by rw [Rw_id, Pw_id]; fin_cases k <;> simp [r2] <;> linarith) hh hh1 hB (by nlinarith)

theorem channel_threshold {s B : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (∃ l ∈ JS (CH s B), Floor (CH s B) 1 l) ↔ 4 / 5 ≤ s ∧ 1 ≤ s * B := by
  constructor
  · rintro ⟨l, hJ, hF⟩; exact channel_nec_ex hs.le hJ one_pos hF
  · rintro ⟨h45, hB⟩
    obtain ⟨hJ, hF⟩ := channel_suf_ex h45 hs1 zero_le_one le_rfl hB
    exact ⟨_, hJ, hF⟩

theorem channel_rows :
    (∀ l ∈ JS (CH (79 / 100) 2), ∀ t, 0 < t → ¬ Floor (CH (79 / 100) 2) t l) ∧
      Greatest (CH (4 / 5) 1) (JS (CH (4 / 5) 1)) (4 / 5) ∧ Greatest (CH (4 / 5) (5 / 4)) (JS (CH (4 / 5) (5 / 4))) 1 := by
  refine ⟨fun l hJ t ht hF => ?_, ⟨?_, fun l hJ t hF => ?_⟩, ⟨?_, fun l hJ t hF => ?_⟩⟩
  · have := (channel_nec_ex (by norm_num) hJ ht hF).1; norm_num at this
  · obtain ⟨hJ, hF⟩ := channel_suf_ex (s := 4 / 5) (B := 1) (h := 4 / 5) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨_, hJ, hF⟩
  · by_contra h; push Not at h
    have := (channel_nec_ex (by norm_num) hJ (by linarith) hF).2; linarith
  · obtain ⟨hJ, hF⟩ := channel_suf_ex (s := 4 / 5) (B := 5 / 4) (h := 1) le_rfl (by norm_num) (by norm_num)
      le_rfl (by norm_num)
    exact ⟨_, hJ, hF⟩
  · exact floor_le_c one_pos2 _ r2 4 1 _ _ hF

noncomputable def lR : TLaw (Fin 2) := (5 / 4, fun _ => 0)

noncomputable def lH : TLaw (Fin 2) := (0, ![0, 5 / 2])

theorem tie_same_profile :
    (CH (4 / 5) (5 / 4)).apgProfile (fun _ => True) ((CH (4 / 5) (5 / 4)).welfare lR) =
      (CH (4 / 5) (5 / 4)).apgProfile (fun _ => True) ((CH (4 / 5) (5 / 4)).welfare lH) := by
  funext st b
  have h1 := apg_eq (Ω := Fin 2) (q := fun _ => (1 : ℝ)) one_pos2 (L := TLaw (Fin 2)) (F := tF 4 (5 / 4))
    (w := tw id r2 4 1 (4 / 5)) lR st b
  have h2 := apg_eq (Ω := Fin 2) (q := fun _ => (1 : ℝ)) one_pos2 (L := TLaw (Fin 2)) (F := tF 4 (5 / 4))
    (w := tw id r2 4 1 (4 / 5)) lH st b
  refine h1.trans (Eq.trans ?_ h2.symm)
  fin_cases b <;> simp [mean, tw, lR, lH, r2, Fin.sum_univ_two] <;> norm_num

theorem tie_dm : dm (q := fun _ : Fin 2 => (1 : ℝ)) (tw id r2 4 1 (4 / 5)) lH =
    dm (q := fun _ : Fin 2 => (1 : ℝ)) (tw id r2 4 1 (4 / 5)) lR := by
  rw [caseB_dm, caseB_dm]; norm_num [lR, lH]

theorem tie_vm : vm (q := fun _ : Fin 2 => (1 : ℝ)) (tw id r2 4 1 (4 / 5)) lH =
    vm (q := fun _ : Fin 2 => (1 : ℝ)) (tw id r2 4 1 (4 / 5)) lR := by
  rw [caseB_vm, caseB_vm]; norm_num [lR, lH]

theorem lR_eq : ((1 / (4 / 5) : ℝ), (fun _ => 0 : Fin 2 → ℝ)) = lR := by norm_num [lR]

theorem tie_just_floor :
    lR ∈ JS (CH (4 / 5) (5 / 4)) ∧ lH ∈ JS (CH (4 / 5) (5 / 4)) ∧ Floor (CH (4 / 5) (5 / 4)) 1 lR ∧
      ∀ t, 0 < t → ¬ Floor (CH (4 / 5) (5 / 4)) t lH := by
  obtain ⟨hJ, hF⟩ := channel_suf_ex (s := 4 / 5) (B := 5 / 4) (h := 1) le_rfl (by norm_num) (by norm_num) le_rfl
    (by norm_num)
  rw [lR_eq] at hJ hF
  refine ⟨hJ, ?_, hF, fun t ht h => ?_⟩
  · rw [tjust_iff, tie_dm, tie_vm]
    refine ⟨⟨by norm_num [lH], by norm_num [lH], fun i => ?_⟩, ((tjust_iff _ _ _ _ _ _ _ _).1 hJ).2⟩
    fin_cases i <;> norm_num [lH]
  · rw [caseB_floor] at h; norm_num [lH] at h; linarith [h.1.2]

theorem tie_permission {compt lift}
    (htie : OtherTestsTie (CH (4 / 5) (5 / 4)) ((CH (4 / 5) (5 / 4)).apgProfile fun _ => True) (JS (CH (4 / 5) (5 / 4)))
      compt lift) :
    lR ∈ (CH (4 / 5) (5 / 4)).OrderOfDecision ((CH (4 / 5) (5 / 4)).apgProfile fun _ => True)
        (JS (CH (4 / 5) (5 / 4))) compt lift 1 ∧
      lH ∉ (CH (4 / 5) (5 / 4)).OrderOfDecision ((CH (4 / 5) (5 / 4)).apgProfile fun _ => True)
        (JS (CH (4 / 5) (5 / 4))) compt lift 1 := by
  obtain ⟨hR, -, hF, hH⟩ := tie_just_floor
  rw [od_met htie ⟨lR, hR, hF⟩]
  exact ⟨⟨hR, hF⟩, fun h => hH 1 one_pos h.2⟩

end Example

section Price

variable {κ : Type} [Fintype κ]

theorem excess_le (p μ x : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (μb D f : ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ D - f) :
    ∑ i, p i * μ i * x i - μb * (f + ∑ i, p i * x i) ≤ (D - f) * ∑ i, p i * max 0 (μ i - μb) - μb * f := by
  have e : ∑ i, p i * μ i * x i - μb * (f + ∑ i, p i * x i) = ∑ i, p i * (μ i - μb) * x i - μb * f := by
    rw [mul_add, Finset.mul_sum]
    have : ∑ i, p i * (μ i - μb) * x i = ∑ i, p i * μ i * x i - ∑ i, μb * (p i * x i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  rw [e, Finset.mul_sum]
  have : ∑ i, p i * (μ i - μb) * x i ≤ ∑ i, (D - f) * (p i * max 0 (μ i - μb)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : p i * (μ i - μb) * x i ≤ p i * max 0 (μ i - μb) * x i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i)) (hx i).1
    have h2 : p i * max 0 (μ i - μb) * x i ≤ p i * max 0 (μ i - μb) * (D - f) :=
      mul_le_mul_of_nonneg_left (hx i).2 (mul_nonneg (hp i) (le_max_left _ _))
    linarith
  linarith

theorem excess_attained (p μ : κ → ℝ) (μb D f : ℝ) :
    let x := fun i => if μb < μ i then D - f else 0
    ∑ i, p i * μ i * x i - μb * (f + ∑ i, p i * x i) = (D - f) * ∑ i, p i * max 0 (μ i - μb) - μb * f := by
  intro x
  have e : ∑ i, p i * μ i * x i - μb * (f + ∑ i, p i * x i) = ∑ i, p i * (μ i - μb) * x i - μb * f := by
    rw [mul_add, Finset.mul_sum]
    have : ∑ i, p i * (μ i - μb) * x i = ∑ i, p i * μ i * x i - ∑ i, μb * (p i * x i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  rw [e, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [x]
  split_ifs with h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

theorem price_threshold_iff {μb Δ D f : ℝ} (h : 0 < μb + Δ) :
    0 < (D - f) * Δ - μb * f ↔ f < D * Δ / (μb + Δ) := by
  rw [lt_div_iff₀ h]; constructor <;> intro h' <;> nlinarith

theorem mix_beats_fixed {μ T V D x : ℝ} (hV : μ * T < V) (hx0 : 0 < x) (hxD : x < D) :
    ∃ lam e : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ (e = 0 ∨ e = D) ∧ lam * T + (1 - lam) * e = x ∧
      μ * x < lam * V + (1 - lam) * (μ * e) := by
  rcases le_or_gt x T with h | h
  · have hT : 0 < T := lt_of_lt_of_le hx0 h
    refine ⟨x / T, 0, div_nonneg hx0.le hT.le, (div_le_one hT).2 h, Or.inl rfl, ?_, ?_⟩
    · field_simp; ring
    · have : x / T * V > x / T * (μ * T) := mul_lt_mul_of_pos_left hV (div_pos hx0 hT)
      have e : x / T * (μ * T) = μ * x := by field_simp
      simp; linarith
  · have hD : 0 < D - T := by linarith
    refine ⟨(D - x) / (D - T), D, div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith), Or.inr rfl, ?_, ?_⟩
    · field_simp; ring
    · have hl : 0 < (D - x) / (D - T) := div_pos (by linarith) hD
      have h1 : (D - x) / (D - T) * (μ * T) < (D - x) / (D - T) * V := mul_lt_mul_of_pos_left hV hl
      have e : (D - x) / (D - T) * (μ * T) + (1 - (D - x) / (D - T)) * (μ * D) = μ * x := by
        field_simp; ring
      linarith

theorem price_instance :
    (∑ i, (1 / 2 : ℝ) * r2 i = 3 / 5) ∧ (∑ i, (1 / 2 : ℝ) * max 0 (r2 i - 3 / 5) = 1 / 10) ∧
      (4 * (1 / 10) / (3 / 5 + 1 / 10) : ℝ) = 4 / 7 ∧
      (∀ xl xh : ℝ, 0 ≤ xl → 0 ≤ xh → xh ≤ 4 - 11 / 20 → 11 / 20 + (xl + xh) / 2 ≤ 5 / 2 →
        (2 / 5 * xl + 4 / 5 * xh) / 2 ≤ 147 / 100) ∧
      (2 / 5 * (9 / 20) + 4 / 5 * (69 / 20) : ℝ) / 2 = 147 / 100 := by
  refine ⟨?_, ?_, by norm_num, fun xl xh h1 h2 h3 h4 => by linarith, by norm_num⟩
  · simp [Fin.sum_univ_two, r2]; norm_num
  · simp [Fin.sum_univ_two, r2]; norm_num

noncomputable def xi : Fin 2 → ℝ := ![0, 69 / 20]

noncomputable def wD (l : Bool) (ω : Fin 2 × Fin 2) (b : B4) : ℝ :=
  if b = 0 then (if l then (if ω.2 = 0 then 4 - 109 / 40 else 4 - 11 / 20 - xi ω.1) else 4 - 5 / 2)
  else if b = 3 then (if l then (if ω.2 = 0 then r2 ω.1 * (109 / 40) else r2 ω.1 * xi ω.1) else r2 ω.1 * (5 / 2))
  else 1

theorem one_pos4 : ∀ _ : Fin 2 × Fin 2, (0 : ℝ) < 1 := fun _ => one_pos

noncomputable abbrev CD : Contract sw := natC (Fin 2 × Fin 2) (fun _ => 1) one_pos4 Bool Set.univ wD

theorem witness_superior :
    CD.SuperiorAPG (fun _ => True) true false ∧ ∀ t, 0 < t → ¬ Floor CD t true := by
  have hc : ∀ k ω, wD k ω 1 = 1 ∧ wD k ω 2 = 1 := fun k ω => by
    simp [wD, show (1 : B4) ≠ 0 by decide, show (1 : B4) ≠ 3 by decide, show (2 : B4) ≠ 0 by decide,
      show (2 : B4) ≠ 3 by decide]
  refine ⟨(superiorAPG_iff_sup2 one_pos4 hc false true).2 ?_, fun t ht h => ?_⟩
  · unfold dm vm mean
    simp [wD, Fintype.sum_prod_type, Fin.sum_univ_two, r2, xi, show (3 : B4) ≠ 0 by decide]
    refine sup2_iff.2 ?_
    norm_num
  · have := (floor_iff one_pos4 t true).1 h (1, 1) 0
    simp [wD, xi] at this
    norm_num at this
    linarith

end Price

section Reversal

noncomputable def rate (ε : ℝ) (θ i : Fin 2) : ℝ := if θ = 0 then ![2 / 5, 4 / 5] i else ![2 / 5 + ε, 2 / 5] i

noncomputable def dR (x : Fin 2 → ℝ) : ℝ := 4 - (x 0 + x 1) / 2

noncomputable def vR (ε : ℝ) (θ : Fin 2) (x : Fin 2 → ℝ) : ℝ := (rate ε θ 0 * x 0 + rate ε θ 1 * x 1) / 2

theorem vR0 (ε : ℝ) (x : Fin 2 → ℝ) : vR ε 0 x = (2 / 5 * x 0 + 4 / 5 * x 1) / 2 := by simp [vR, rate]

theorem vR1 (ε : ℝ) (x : Fin 2 → ℝ) : vR ε 1 x = ((2 / 5 + ε) * x 0 + 2 / 5 * x 1) / 2 := by simp [vR, rate]

noncomputable def uR (ε : ℝ) (x : Fin 2 → ℝ) (θ : Fin 2) (φ : ℝ → ℝ) : ℝ := φ (dR x) + φ (vR ε θ x)

def JR (ε : ℝ) (x : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 4) ∧ ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 4) → ¬ Admission.Beats Set.univ (uR ε y) (uR ε x)

def FloorR (ε t : ℝ) (x : Fin 2 → ℝ) : Prop := t ≤ 1 ∧ ∀ i, t ≤ 4 - x i ∧ ∀ θ, t ≤ rate ε θ i * x i

theorem reversal_zero {x : Fin 2 → ℝ} (hJ : JR 0 x) {t : ℝ} (ht : 0 < t) : ¬ FloorR 0 t x := by
  rintro ⟨-, hF⟩
  obtain ⟨hx, hn⟩ := hJ
  have h0 : 0 < x 0 := by
    have := (hF 0).2 0; simp [rate] at this; nlinarith
  have h1 : x 1 < 4 := by have := (hF 1).1; linarith
  set δ := min (x 0) (4 - x 1) / 2
  have hδ : 0 < δ := half_pos (lt_min h0 (by linarith))
  have hδ0 : δ ≤ x 0 / 2 := by have := min_le_left (x 0) (4 - x 1); simp only [δ]; linarith
  have hδ1 : δ ≤ (4 - x 1) / 2 := by have := min_le_right (x 0) (4 - x 1); simp only [δ]; linarith
  set y : Fin 2 → ℝ := ![x 0 - δ, x 1 + δ]
  have hy0 : y 0 = x 0 - δ := rfl
  have hy1 : y 1 = x 1 + δ := rfl
  have hd : dR y = dR x := by simp only [dR, hy0, hy1]; ring
  have hv : ∀ θ, vR 0 θ x ≤ vR 0 θ y := by
    intro θ; fin_cases θ
    · simp only [Fin.zero_eta]; rw [vR0, vR0, hy0, hy1]; linarith
    · simp only [Fin.mk_one]; rw [vR1, vR1, hy0, hy1]; linarith
  have hv0 : vR 0 0 x < vR 0 0 y := by rw [vR0, vR0, hy0, hy1]; linarith
  refine hn y (fun i => ?_) ⟨fun θ _ φ hφ => ?_, 0, Set.mem_univ _, id, chooser_id, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta]; rw [hy0]; constructor <;> linarith [(hx 0).2]
    · simp only [Fin.mk_one]; rw [hy1]; constructor <;> linarith [(hx 1).1]
  · simp only [uR, hd]; linarith [hφ.1 (hv θ)]
  · simp only [uR, hd, id]; linarith

theorem reversal_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2 / 5) : JR ε (fun _ => 5 / 2) ∧ FloorR ε 1 (fun _ => 5 / 2) := by
  refine ⟨⟨fun _ => ⟨by norm_num, by norm_num⟩, fun y _ hbeat => ?_⟩, ?_⟩
  · obtain ⟨hw, θ, -, φ, hφ, hlt⟩ := hbeat
    have hA := (weak2_iff.1 (fun φ hφ => hw 0 (Set.mem_univ _) φ hφ)).1
    have hB := (weak2_iff.1 (fun φ hφ => hw 1 (Set.mem_univ _) φ hφ)).1
    rw [vR0, vR0] at hA
    rw [vR1, vR1] at hB
    simp only [dR] at hA hB
    have eA : min (4 - (5 / 2 + 5 / 2) / 2 : ℝ) ((2 / 5 * (5 / 2) + 4 / 5 * (5 / 2)) / 2) = 3 / 2 := by norm_num
    have eB : min (4 - (5 / 2 + 5 / 2) / 2 : ℝ) (((2 / 5 + ε) * (5 / 2) + 2 / 5 * (5 / 2)) / 2) = 1 + 5 * ε / 4 := by
      rw [min_eq_right (by nlinarith)]; ring
    rw [eA] at hA
    rw [eB] at hB
    have hd : 3 / 2 ≤ 4 - (y 0 + y 1) / 2 := hA.trans (min_le_left _ _)
    have hvA : 3 / 2 ≤ (2 / 5 * y 0 + 4 / 5 * y 1) / 2 := hA.trans (min_le_right _ _)
    have hvB : 1 + 5 * ε / 4 ≤ ((2 / 5 + ε) * y 0 + 2 / 5 * y 1) / 2 := hB.trans (min_le_right _ _)
    have key : ε * ((2 / 5 * y 0 + 4 / 5 * y 1) / 2 - 3 / 2) +
        2 / 5 * (((2 / 5 + ε) * y 0 + 2 / 5 * y 1) / 2 - (1 + 5 * ε / 4)) =
        (2 * ε / 5 + 2 / 25) * (y 0 + y 1 - 5) := by ring
    have k1 : 0 ≤ ε * ((2 / 5 * y 0 + 4 / 5 * y 1) / 2 - 3 / 2) := mul_nonneg hε.le (by linarith)
    have k2 : 0 ≤ 2 / 5 * (((2 / 5 + ε) * y 0 + 2 / 5 * y 1) / 2 - (1 + 5 * ε / 4)) := by linarith
    have hS : y 0 + y 1 - 5 = 0 := by
      have hpos : 0 < 2 * ε / 5 + 2 / 25 := by positivity
      have hle : y 0 + y 1 - 5 ≤ 0 := by linarith
      have : 0 ≤ (2 * ε / 5 + 2 / 25) * (y 0 + y 1 - 5) := by linarith
      nlinarith
    rw [hS, mul_zero] at key
    have z1 : ε * ((2 / 5 * y 0 + 4 / 5 * y 1) / 2 - 3 / 2) = 0 := by linarith
    have vA : (2 / 5 * y 0 + 4 / 5 * y 1) / 2 = 3 / 2 := by
      rcases mul_eq_zero.1 z1 with h | h
      · linarith
      · linarith
    have vB : ((2 / 5 + ε) * y 0 + 2 / 5 * y 1) / 2 = 1 + 5 * ε / 4 := by linarith
    have ed : dR y = dR (fun _ => 5 / 2) := by simp only [dR]; linarith
    have ev : vR ε θ y = vR ε θ (fun _ => 5 / 2) := by
      fin_cases θ
      · simp only [Fin.zero_eta]; rw [vR0, vR0, vA]; norm_num
      · simp only [Fin.mk_one]; rw [vR1, vR1, vB]; ring
    simp only [uR, ed, ev] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨le_rfl, fun i => ⟨by norm_num, fun θ => ?_⟩⟩
    fin_cases θ <;> fin_cases i <;> simp [rate] <;> nlinarith

end Reversal

section Sequential

theorem safe_iff {a b u w z c : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    (∀ r ∈ Set.Icc a b, w + r * z ≤ u - z - c) ↔ z ≤ (u - w - c) / (1 + b) := by
  rw [le_div_iff₀ (by linarith)]
  constructor
  · intro h; have := h b ⟨hab, le_rfl⟩; linarith
  · intro h r hr; have : r * z ≤ b * z := mul_le_mul_of_nonneg_right hr.2 hz; linarith

theorem greedy_two {c r1 r2' : ℝ} (hc8 : c ≤ 8 / 11) (h1 : r1 ∈ Set.Icc (2 / 5 : ℝ) (4 / 5))
    (h2 : r2' ∈ Set.Icc (2 / 5 : ℝ) (4 / 5)) :
    let z1 := (4 - c) / (1 + 4 / 5)
    let z2 := max 0 ((4 - c - z1 - r1 * z1 - c) / (1 + 4 / 5))
    (88 - 40 * c) / 81 ≤ r1 * z1 + r2' * z2 := by
  intro z1 z2
  have hz1 : z1 = 5 * (4 - c) / 9 := by simp only [z1]; ring
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  rcases le_total ((4 - c - z1 - r1 * z1 - c) / (1 + 4 / 5)) 0 with h | h
  · have : z2 = 0 := max_eq_left h
    rw [this, mul_zero, add_zero, hz1]
    rw [hz1] at h
    have h' : 4 - c - 5 * (4 - c) / 9 - r1 * (5 * (4 - c) / 9) - c ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 + 4 / 5) h
      rwa [mul_div_cancel₀ _ (by norm_num : (1 + 4 / 5 : ℝ) ≠ 0)] at this
    nlinarith
  · have : z2 = (4 - c - z1 - r1 * z1 - c) / (1 + 4 / 5) := max_eq_right h
    rw [this, hz1]
    rw [hz1] at h
    have hz2 : 0 ≤ 4 - c - 5 * (4 - c) / 9 - r1 * (5 * (4 - c) / 9) - c := by
      have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 4 / 5) h
      rwa [mul_div_cancel₀ _ (by norm_num : (1 + 4 / 5 : ℝ) ≠ 0)] at this
    have k : 2 / 5 * ((4 - c - 5 * (4 - c) / 9 - r1 * (5 * (4 - c) / 9) - c) / (1 + 4 / 5)) ≤
        r2' * ((4 - c - 5 * (4 - c) / 9 - r1 * (5 * (4 - c) / 9) - c) / (1 + 4 / 5)) :=
      mul_le_mul_of_nonneg_right a2 (div_nonneg hz2 (by norm_num))
    have k3 : 2 / 5 * (4 - c) ≤ r1 * (4 - c) := mul_le_mul_of_nonneg_right a1 (by linarith)
    have e : r1 * (5 * (4 - c) / 9) + 2 / 5 * ((4 - c - 5 * (4 - c) / 9 - r1 * (5 * (4 - c) / 9) - c) / (1 + 4 / 5)) =
        35 / 81 * (r1 * (4 - c)) + (32 - 26 * c) / 81 := by ring
    linarith

theorem greedy_values :
    ((4 - 0) / (1 + 4 / 5) : ℝ) = 20 / 9 ∧ (2 / 5 * (20 / 9) : ℝ) = 8 / 9 ∧
      ((4 - 0 - 20 / 9 - 2 / 5 * (20 / 9) - 0) / (1 + 4 / 5) : ℝ) = 40 / 81 ∧
      (2 / 5 * (20 / 9) + 2 / 5 * (40 / 81) : ℝ) = 88 / 81 ∧
      (4 - 20 / 9 : ℝ) = 16 / 9 ∧ (4 / 5 * (20 / 9) : ℝ) = 16 / 9 ∧
      ((4 - 7 / 40) / (1 + 4 / 5) : ℝ) = 17 / 8 ∧
      ((4 - 7 / 40 - 17 / 8 - 2 / 5 * (17 / 8) - 7 / 40) / (1 + 4 / 5) : ℝ) = 3 / 8 ∧
      (2 / 5 * (17 / 8) + 2 / 5 * (3 / 8) : ℝ) = 1 ∧
      ((4 - 1 / 5) / (1 + 4 / 5) : ℝ) = 19 / 9 ∧
      ((4 - 1 / 5 - 19 / 9 - 2 / 5 * (19 / 9) - 1 / 5) / (1 + 4 / 5) : ℝ) = 29 / 81 ∧
      (2 / 5 * (19 / 9) + 2 / 5 * (29 / 81) : ℝ) = 80 / 81 := by
  norm_num

noncomputable def Bnd (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 / 9 * Bnd c n + 5 * (4 - (n + 1) * c) / 9

def SafeSeq (c : ℝ) : ℕ → ℝ → List ℝ → Prop
  | _, _, [] => True
  | i, T, z :: zs => 0 < z ∧ z ≤ 5 / 9 * (4 - i * c - 7 / 5 * T - c) ∧ SafeSeq c (i + 1) (T + z) zs

theorem safeSeq_bound (c : ℝ) : ∀ (zs : List ℝ) (i : ℕ) (T : ℝ), SafeSeq c i T zs → T ≤ Bnd c i →
    T + zs.sum ≤ Bnd c (i + zs.length)
  | [], i, T, _, h => by simpa using h
  | z :: zs, i, T, ⟨_, hz, hs⟩, h => by
    have h1 : T + z ≤ Bnd c (i + 1) := by
      simp only [Bnd]; nlinarith
    have := safeSeq_bound c zs (i + 1) (T + z) hs h1
    simp only [List.sum_cons, List.length_cons] at this ⊢
    rw [show i + (zs.length + 1) = i + 1 + zs.length by ring]
    linarith

theorem Bnd_step (c : ℝ) (n : ℕ) :
    Bnd c (n + 2) - Bnd c (n + 1) = 2 / 9 * (Bnd c (n + 1) - Bnd c n) - 5 * c / 9 := by
  simp only [Bnd]; push_cast; ring

theorem Bnd_dec {c : ℝ} (hc : 16 / 103 ≤ c) : ∀ n, Bnd c (n + 3) ≤ Bnd c (n + 2)
  | 0 => by
    have e : Bnd c 3 - Bnd c 2 = (80 - 515 * c) / 729 := by simp only [Bnd]; push_cast; ring
    have : Bnd c 3 - Bnd c 2 ≤ 0 := by rw [e]; linarith
    linarith
  | n + 1 => by
    have ih := Bnd_dec hc n
    have := Bnd_step c (n + 2)
    linarith

theorem Bnd_le {c : ℝ} (hc : 16 / 103 ≤ c) : ∀ n, Bnd c n ≤ max 0 (max (Bnd c 1) (Bnd c 2))
  | 0 => by simp [Bnd]
  | 1 => le_trans (le_max_left _ _) (le_max_right _ _)
  | 2 => le_trans (le_max_right _ _) (le_max_right _ _)
  | n + 3 => (Bnd_dec hc n).trans (Bnd_le hc (n + 2))

theorem low_path_bound {c : ℝ} (hc : 16 / 103 ≤ c) (hc8 : c ≤ 8 / 11) (zs : List ℝ) (h : SafeSeq c 0 0 zs) :
    2 / 5 * zs.sum ≤ (88 - 40 * c) / 81 := by
  have := safeSeq_bound c zs 0 0 h (by simp [Bnd])
  have hb := Bnd_le hc (0 + zs.length)
  have e1 : Bnd c 1 = 5 * (4 - c) / 9 := by simp only [Bnd, Nat.cast_zero]; ring
  have e2 : Bnd c 2 = (220 - 100 * c) / 81 := by simp only [Bnd, Nat.cast_zero]; ring
  rw [e1, e2] at hb
  have m1 : max (5 * (4 - c) / 9) ((220 - 100 * c) / 81) = (220 - 100 * c) / 81 := max_eq_right (by linarith)
  have m0 : max 0 ((220 - 100 * c) / 81) = (220 - 100 * c) / 81 := max_eq_right (by linarith)
  rw [m1, m0] at hb
  linarith

theorem fee_ceiling {c : ℝ} (hc : 7 / 40 < c) (zs : List ℝ) (h : SafeSeq c 0 0 zs) : 2 / 5 * zs.sum < 1 := by
  have hc' : 16 / 103 ≤ c := by linarith
  have := safeSeq_bound c zs 0 0 h (by simp [Bnd])
  have hb := Bnd_le hc' (0 + zs.length)
  have e1 : Bnd c 1 = 5 * (4 - c) / 9 := by simp only [Bnd, Nat.cast_zero]; ring
  have e2 : Bnd c 2 = (220 - 100 * c) / 81 := by simp only [Bnd, Nat.cast_zero]; ring
  rw [e1, e2] at hb
  have k : max 0 (max (5 * (4 - c) / 9) ((220 - 100 * c) / 81)) < 5 / 2 := by
    refine max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  simp only [zero_add] at this hb
  linarith

theorem unrestricted {c r : ℝ} (hr : r ∈ Set.Icc (2 / 5 : ℝ) (4 / 5)) (hc4 : c ≤ 4) :
    2 * (4 - c) / 7 ≤ min (4 - c - (4 - c) / (1 + 2 / 5)) (r * ((4 - c) / (1 + 2 / 5))) := by
  have hz : 0 ≤ (4 - c) / (1 + 2 / 5) := div_nonneg (by linarith) (by norm_num)
  refine le_min (by field_simp; ring_nf; linarith) ?_
  have := mul_le_mul_of_nonneg_right hr.1 hz
  have e : 2 / 5 * ((4 - c) / (1 + 2 / 5)) = 2 * (4 - c) / 7 := by field_simp; ring
  linarith

theorem unrestricted_values : (2 * (4 - 0) / 7 : ℝ) = 8 / 7 ∧ (2 * (4 - 1 / 5) / 7 : ℝ) = 38 / 35 ∧
    (1 : ℝ) ≤ 38 / 35 := by norm_num

theorem low_path_min_le {c T : ℝ} (k : ℕ) (hc : 0 ≤ c) :
    min (4 - k * c - T) (2 / 5 * T) ≤ 8 / 7 := by
  have h1 := min_le_left (4 - k * c - T) (2 / 5 * T)
  have h2 := min_le_right (4 - k * c - T) (2 / 5 * T)
  have : 0 ≤ (k : ℝ) * c := mul_nonneg (Nat.cast_nonneg k) hc
  linarith

end Sequential

end Lex.InfoGuarantee
