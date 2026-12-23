import Lex.UniformHorizon
import Lex.ResiduesBar
import Lex.CaseLotTests
import Lex.PublicCoinLaw
import Lex.Step1VeiledVerdicts
import Lex.Worlds
import Lex.ReviewGuarantee
import Lex.TermsEmergencies

namespace Lex.DrawAudit

open Finset Filter

section Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem indep_min (c : ℝ) (d : ι → ℝ) :
    (∀ L : Finset ι, c + ∑ i, min 0 (d i) ≤ c + ∑ i ∈ L, d i) ∧
      c + ∑ i ∈ univ.filter (fun i => d i < 0), d i = c + ∑ i, min 0 (d i) := by
  refine ⟨fun L => ?_, ?_⟩
  · have h1 : ∑ i ∈ L, min 0 (d i) ≤ ∑ i ∈ L, d i := sum_le_sum fun i _ => min_le_right _ _
    have h2 : ∑ i ∈ univ \ L, min 0 (d i) ≤ 0 := sum_nonpos fun i _ => min_le_left _ _
    have h3 := sum_sdiff (f := fun i => min 0 (d i)) (subset_univ L)
    linarith
  · rw [sum_filter]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact (min_eq_right h.le).symm
    · exact (min_eq_left (not_lt.1 h)).symm

omit [DecidableEq ι] in

theorem common_eq_indep_iff (c : ℝ) (d : ι → ℝ) :
    min c (c + ∑ i, d i) = c + ∑ i, min 0 (d i) ↔ (∀ i, 0 ≤ d i) ∨ (∀ i, d i ≤ 0) := by
  have hS : ∑ i, d i = ∑ i, max (d i) 0 - ∑ i, max (-d i) 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (d i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -d i)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -d i ≤ 0)]; ring
  have hM : ∑ i, min 0 (d i) = - ∑ i, max (-d i) 0 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (d i) 0 with h | h
    · rw [min_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -d i)]; ring
    · rw [min_eq_left h, max_eq_right (by linarith : -d i ≤ 0)]; ring
  have P0 : 0 ≤ ∑ i, max (d i) 0 := sum_nonneg fun i _ => le_max_right _ _
  have N0 : 0 ≤ ∑ i, max (-d i) 0 := sum_nonneg fun i _ => le_max_right _ _
  have zP : ∑ i, max (d i) 0 = 0 ↔ ∀ i, d i ≤ 0 := by
    rw [sum_eq_zero_iff_of_nonneg fun i _ => le_max_right _ _]
    exact ⟨fun h i => (max_le_iff.1 (h i (mem_univ i)).le).1, fun h i _ => max_eq_right (h i)⟩
  have zN : ∑ i, max (-d i) 0 = 0 ↔ ∀ i, 0 ≤ d i := by
    rw [sum_eq_zero_iff_of_nonneg fun i _ => le_max_right _ _]
    exact ⟨fun h i => by have := (max_le_iff.1 (h i (mem_univ i)).le).1; linarith,
      fun h i _ => max_eq_right (by linarith [h i])⟩
  rw [hS, hM]
  constructor
  · intro h
    rcases le_total (∑ i, max (d i) 0) (∑ i, max (-d i) 0) with hle | hle
    · rw [min_eq_right (by linarith)] at h
      exact Or.inr (zP.1 (by linarith))
    · rw [min_eq_left (by linarith)] at h
      exact Or.inl (zN.1 (by linarith))
  · rintro (h | h)
    · rw [zN.2 h, min_eq_left (by linarith)]; ring
    · rw [zP.2 h, min_eq_right (by linarith)]; ring

end Support

theorem review14 :
    (min (10 : ℝ) (10 + (6 + -4)) = 10 ∧ (10 : ℝ) + (min 0 6 + min 0 (-4)) = 6) ∧
      (min (9 : ℝ) (9 + (-3 + 2)) = 8 ∧ (9 : ℝ) + (min 0 (-3) + min 0 2) = 6) ∧
      (∀ t : ℝ, 10 + 6 * t - 4 * t = 10 + 2 * t ∧ 9 - 3 * t + 2 * t = 9 - t) ∧
      (∀ s t : ℝ, s < t → (10 + 2 * s) + (9 - s) + 8 < (10 + 2 * t) + (9 - t) + 8 ∧
        (9 - t) + 8 < (9 - s) + 8) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun t => ⟨by ring, by ring⟩,
    fun s t h => ⟨by linarith, by linarith⟩⟩

theorem half_superior {t : ℝ} (ht : t ≠ 1 / 2) :
    (∀ φ, Chooser φ → φ (-t) + φ (-(1 - t)) ≤ 2 * φ (-(1 / 2))) ∧
      ∃ φ, Chooser φ ∧ φ (-t) + φ (-(1 - t)) < 2 * φ (-(1 / 2)) := by
  refine ⟨fun φ hφ => ?_, fun x => min x (-(1 / 2)), chooser_min _, ?_⟩
  · have h := hφ.2.2 (Set.mem_univ (-t)) (Set.mem_univ (-(1 - t))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : 1 / 2 * -t + 1 / 2 * -(1 - t) = -(1 / 2 : ℝ) := by ring
    rw [e] at h
    linarith
  · show min (-t) (-(1 / 2)) + min (-(1 - t)) (-(1 / 2)) < 2 * min (-(1 / 2)) (-(1 / 2))
    rcases lt_or_gt_of_ne ht with h | h
    · rw [min_eq_right (by linarith : -(1 / 2 : ℝ) ≤ -t), min_eq_left (by linarith : -(1 - t) ≤ -(1 / 2 : ℝ)),
        min_self]
      linarith
    · rw [min_eq_left (by linarith : -t ≤ -(1 / 2 : ℝ)), min_eq_right (by linarith : -(1 / 2 : ℝ) ≤ -(1 - t)),
        min_self]
      linarith

theorem threshold_laws_beaten :
    (∃ φ, Chooser φ ∧ φ (-0) + φ (-(1 - 0)) < 2 * φ (-(1 / 2))) ∧
      (∃ φ, Chooser φ ∧ φ (-1) + φ (-(1 - 1)) < 2 * φ (-(1 / 2))) :=
  ⟨(half_superior (by norm_num)).2, (half_superior (by norm_num)).2⟩

theorem equality_neither {p D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    ¬ ((∀ φ, Chooser φ → p * φ 0 + p * φ (-D) ≤ p * φ (-D) + p * φ 0) ∧
        ∃ φ, Chooser φ ∧ p * φ 0 + p * φ (-D) < p * φ (-D) + p * φ 0) := by
  rw [Step1VeiledVerdicts.two_point_iff hp hp hD hD]
  rintro ⟨-, -, h | h⟩ <;> exact lt_irrefl _ h

theorem weak_conditions_both :
    let h : ℝ := 1; let A : ℝ := 1; let q : ℝ := 1 / 2
    (h ≤ A ∧ (1 - q) * h ≤ q * A) ∧ (A ≤ h ∧ q * A ≤ (1 - q) * h) := by
  norm_num

section Absent

open Worlds Gen3 PublicCoinLaw

noncomputable abbrev instAbs (jump : Bool) :
    Assemble.Institutions world (Fin 3) (Fin 3) ({0, 1} : Set (Fin 3)) where
  free l _ _ := l ≠ 2
  inForce _ _ := False
  without l _ := if jump = true ∧ l = 1 then 2 else l
  without_feasible _ _ _ h := h.elim

noncomputable abbrev cAbs (jump : Bool) : Contract world :=
  Assemble.assemble (Fin 3) ({0, 1} : Set (Fin 3))
    { State := Fin 3, states := Finset.univ, bad := Worlds.oneBad 3, some_bad := Worlds.oneBad_some_bad
      some_good := fun s => (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
      bad_possible := fun b _ => Worlds.oneBad_possible (by norm_num) b
      standing_split := fun L => by
        have h : (world.finite_lineage L).toFinset = {L} := by
          ext x
          simp
        rw [h, Finset.sum_singleton]
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.table (fun _ _ _ => 0) fun _ _ _ h => absurd trivial h) (N := instAbs jump)

theorem completions_agree :
    (cAbs false).feasible = (cAbs true).feasible ∧
      (∀ (l : Fin 3) s b, (cAbs false).welfare l s b = (cAbs true).welfare l s b) ∧
      (∀ l : Fin 3, (cAbs false).free l = (cAbs true).free l) ∧
      (∀ (l : Fin 3) m, (cAbs false).inForce l m ↔ (cAbs true).inForce l m) ∧
      (∀ (l : Fin 3) m, (cAbs false).inForce l m → (cAbs false).without l m = (cAbs true).without l m) :=
  ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ h => h.elim⟩

theorem strip_first (x : Fin 3) (ms : List Unit) : strip (cAbs false) x ms = x := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => exact ih x

theorem provEq_first : ProvEq (cAbs false) 0 1 := by
  intro ms
  rw [strip_first, strip_first]
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  funext b x
  show ((0 : Fin 3) ≠ 2) = ((1 : Fin 3) ≠ 2)
  simp

theorem not_provEq_second : ¬ ProvEq (cAbs true) 0 1 := by
  intro h
  have e := congrFun (congrFun (h [()]).free (0 : Fin 3)) ()
  change ((if true = true ∧ (0 : Fin 3) = 1 then 2 else 0) ≠ (2 : Fin 3)) =
    ((if true = true ∧ (1 : Fin 3) = 1 then 2 else 1) ≠ (2 : Fin 3)) at e
  simp at e

theorem coin_first : ∃ f : (coinExt (cAbs false) (ProvEq _) (provEq_sameProv _)).Law, f.1 0 = 0 ∧ f.1 1 = 1 :=
  ((draw_iff_provEq (cAbs false) (ProvEq _) (provEq_sameProv _) (provEq_fixes _)).2 provEq_first)

theorem no_coin_second :
    ¬ ∃ f : (coinExt (cAbs true) (ProvEq _) (provEq_sameProv _)).Law, f.1 0 = 0 ∧ f.1 1 = 1 := fun h =>
  not_provEq_second ((draw_iff_provEq (cAbs true) (ProvEq _) (provEq_sameProv _) (provEq_fixes _)).1 h)

end Absent

section Enabled

open Classical PublicCoinLaw

variable {W : World}

noncomputable def stripE (C : Contract W) : C.Law → List C.Measure → C.Law
  | x, [] => x
  | x, m :: ms => stripE C (if C.inForce x m then C.without x m else x) ms

def ProvEqE (C : Contract W) (x y : C.Law) : Prop :=
  ∀ ms : List C.Measure, ProvAgree C (stripE C x ms) (stripE C y ms)

theorem stripE_eq_strip (C : Contract W) (hid : ∀ x m, ¬ C.inForce x m → C.without x m = x) (x : C.Law)
    (ms : List C.Measure) : stripE C x ms = strip C x ms := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [stripE, strip]
    split_ifs with h
    · exact ih _
    · rw [hid x m h]; exact ih _

theorem provEqE_iff (C : Contract W) (hid : ∀ x m, ¬ C.inForce x m → C.without x m = x) (x y : C.Law) :
    ProvEqE C x y ↔ ProvEq C x y := by
  simp only [ProvEqE, ProvEq, stripE_eq_strip C hid]

theorem stripE_noForce (C : Contract W) (h : ∀ x m, ¬ C.inForce x m) (x : C.Law) (ms : List C.Measure) :
    stripE C x ms = x := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [stripE]
    split_ifs with hh
    · exact absurd hh (h x m)
    · exact ih x

theorem provEqE_both : ProvEqE (cAbs false) 0 1 ∧ ProvEqE (cAbs true) 0 1 := by
  refine ⟨fun ms => ?_, fun ms => ?_⟩
  · rw [stripE_noForce (cAbs false) (fun _ _ h => h) 0 ms, stripE_noForce (cAbs false) (fun _ _ h => h) 1 ms]
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    funext b x
    show ((0 : Fin 3) ≠ 2) = ((1 : Fin 3) ≠ 2)
    simp
  · rw [stripE_noForce (cAbs true) (fun _ _ h => h) 0 ms, stripE_noForce (cAbs true) (fun _ _ h => h) 1 ms]
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    funext b x
    show ((0 : Fin 3) ≠ 2) = ((1 : Fin 3) ≠ 2)
    simp

end Enabled

section States

open Classical

variable {W : World} {C : Contract W}

theorem not_one_state (s₀ : C.State) : C.states ≠ {s₀} := by
  intro h
  obtain ⟨b, hb⟩ := C.some_bad s₀
  obtain ⟨-, s, hs⟩ := C.bad_possible b (C.bad_actor s₀ b hb)
  have hs0 : s = s₀ := by
    have := C.mem_states s
    rw [h] at this
    exact Finset.mem_singleton.1 this
  exact hs (hs0 ▸ hb)

theorem realises_impossible {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} :
    ¬ UniformHorizon.Realises C l l' s₀ e := fun R => not_one_state s₀ R.hst

theorem heavy_not_G3 (s₀ : C.State) (hheavy : ∑ s ∈ C.states, C.prob s ≤ 2 * C.prob s₀) : ¬ BadMinority C := by
  intro hG
  obtain ⟨b, hb⟩ := C.some_bad s₀
  have hlt := hG.lt_half b (C.bad_actor s₀ b hb)
  have hp : C.prob s₀ ≤ C.pBad b := by
    unfold Contract.pBad
    exact Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le)
      (Finset.mem_filter.2 ⟨C.mem_states s₀, hb⟩)
  linarith

theorem two_states_not_G3 {s₀ s₁ : C.State} (hs : s₀ ≠ s₁) (h : C.states = {s₀, s₁}) : ¬ BadMinority C := by
  have hsum : ∑ s ∈ C.states, C.prob s = C.prob s₀ + C.prob s₁ := by rw [h, Finset.sum_pair hs]
  rcases le_total (C.prob s₁) (C.prob s₀) with hle | hle
  · exact heavy_not_G3 s₀ (by linarith)
  · exact heavy_not_G3 s₁ (by linarith)

theorem vpost_not_G3 {lA lN : C.Law} {a v : W.Being} {s₀ s₁ : C.State} {D H : ℝ}
    (P : Step1VeiledVerdicts.VPost C lA lN a v s₀ s₁ D H) : ¬ BadMinority C :=
  two_states_not_G3 P.hs P.states

end States

section Stream

open Worlds.Gens UniformHorizon

noncomputable def streamW (l : Bool) (_s : Fin 3) (b : ℕ × Fin 3) : ℝ :=
  if b.2 = 0 then (if l then wl b.1 else wl' b.1) else 0

noncomputable abbrev cStream : Contract worldG := mkG Bool Set.univ streamW

theorem stream_G3 : BadMinority cStream := mkG_badMinority

theorem upto_eq (T : ℕ) : worldG.upto T = (Finset.range (T + 1)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
  ext ⟨n, i⟩
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, Nat.lt_succ_iff]
  exact World.mem_upto worldG

theorem value_sub (T : ℕ) (φ : ℝ → ℝ) :
    cStream.value T φ true - cStream.value T φ false = 3 * gap φ T := by
  have inner : ∀ l : Bool, ∑ b ∈ worldG.upto T, (1 : ℝ) * 1 * φ (streamW l 0 b) =
      ∑ n ∈ Finset.range (T + 1), (φ (if l then wl n else wl' n) + 2 * φ 0) := by
    intro l
    rw [upto_eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Fin.sum_univ_three, streamW]
    ring
  have hv : ∀ l : Bool, cStream.value T φ l = 3 * ∑ n ∈ Finset.range (T + 1),
      (φ (if l then wl n else wl' n) + 2 * φ 0) := by
    intro l
    rw [← inner l]
    simp only [Contract.value]
    rw [Fin.sum_univ_three]
    simp only [streamW]
    ring
  have ht : cStream.value T φ true = 3 * ∑ n ∈ Finset.range (T + 1), (φ (wl n) + 2 * φ 0) := by
    rw [hv]; simp
  have hf : cStream.value T φ false = 3 * ∑ n ∈ Finset.range (T + 1), (φ (wl' n) + 2 * φ 0) := by
    rw [hv]; simp
  rw [ht, hf]
  unfold gap
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem gap_capped (T : ℕ) : gap (fun x => min x (wl' T)) T = - wl' T := by
  have hc : 0 < wl' T := by unfold wl'; positivity
  have hc1 : wl' T ≤ 1 := wl'_mem.2
  unfold gap
  rw [Finset.sum_range_succ']
  have : ∀ t ∈ Finset.range T, min (wl (t + 1)) (wl' T) - min (wl' (t + 1)) (wl' T) = 0 := by
    intro t ht
    have htT : t + 1 ≤ T := Finset.mem_range.1 ht
    have h1 : wl' T ≤ wl' (t + 1) := by
      unfold wl'
      apply one_div_le_one_div_of_le (by positivity)
      have : ((t + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast htT
      push_cast at this ⊢; linarith
    simp [wl, min_eq_right hc1, min_eq_right h1]
  rw [Finset.sum_congr rfl this, Finset.sum_const_zero, zero_add]
  have h0 : wl' 0 = 1 := by simp [wl']
  simp [wl, h0, min_eq_left hc.le, min_eq_right hc1]

theorem stream_not_prefers_AB : ¬ cStream.Prefers true false := by
  intro h
  obtain ⟨T, hT⟩ := h.exists
  have h1 := hT _ (chooser_min (wl' T))
  have h2 := value_sub T (fun x => min x (wl' T))
  rw [gap_capped] at h2
  have hc : 0 < wl' T := by unfold wl'; positivity
  linarith

theorem stream_not_prefers_BA : ¬ cStream.Prefers false true := by
  intro h
  have hs := (gap_eventually chooser_id).2 (by norm_num)
  obtain ⟨T, hT, hg⟩ := (h.and hs).exists
  have h1 := hT id chooser_id
  have h2 := value_sub T id
  linarith

theorem stream_no_fixed_witness (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∀ᶠ T in atTop, cStream.value T φ false ≤ cStream.value T φ true :=
  (gap_eventually hφ).1.mono fun T hT => by have := value_sub T φ; linarith

theorem stream_both_justified : cStream.Justified true ∧ cStream.Justified false := by
  refine ⟨⟨Set.mem_univ _, fun x _ => ?_⟩, ⟨Set.mem_univ _, fun x _ => ?_⟩⟩
  · cases x
    · exact fun h => stream_not_prefers_BA h.1
    · exact cStream.superior_irrefl _
  · cases x
    · exact cStream.superior_irrefl _
    · exact fun h => stream_not_prefers_AB h.1

end Stream

section Finite

variable {W : World} {C : Contract W}

theorem finiteDiff_symm {l l' : C.Law} (h : ResiduesBar.FiniteDiff C l l') : ResiduesBar.FiniteDiff C l' l := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun s b hb => (hS s b hb).symm⟩

theorem witness_of_not_prefers {l l' : C.Law} (h : ResiduesBar.FiniteDiff C l l') (hn : ¬ C.Prefers l l') :
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l < C.value T φ l' := by
  obtain ⟨N, hN⟩ := ResiduesBar.diff_eventually_const h
  have hex : ∃ φ, Chooser φ ∧ C.value N φ l < C.value N φ l' := by
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    exact hn (Contract.Prefers.of_ge N fun T hT φ hφ => by
      have e := hN T hT φ
      have := hc φ hφ
      linarith)
  obtain ⟨φ, hφ, hlt⟩ := hex
  exact ⟨φ, hφ, eventually_atTop.2 ⟨N, fun T hT => by have := hN T hT φ; linarith⟩⟩

theorem not_prefers_of_witness {l l' : C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ᶠ T in atTop, C.value T φ l < C.value T φ l') : ¬ C.Prefers l l' := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((h.apply φ hφ).and hw).exists
  linarith

theorem split_iff_witnesses {a b : C.Law} (h : ResiduesBar.FiniteDiff C a b) :
    (¬ C.Prefers a b ∧ ¬ C.Prefers b a) ↔
      (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ a < C.value T φ b) ∧
        ∃ ψ, Chooser ψ ∧ ∀ᶠ T in atTop, C.value T ψ b < C.value T ψ a := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨witness_of_not_prefers h h1, witness_of_not_prefers (finiteDiff_symm h) h2⟩
  · rintro ⟨⟨φ, hφ, hw⟩, ψ, hψ, hw'⟩
    exact ⟨not_prefers_of_witness hφ hw, not_prefers_of_witness hψ hw'⟩

end Finite

theorem consent_more_iff {b δ L g : ℝ} (hL : 0 < L) (hg : 0 < g) :
    b + min (δ - L) g < b + min δ 0 ↔ δ < L := by
  rcases lt_or_ge δ L with h | h
  · rw [min_eq_left (by linarith : δ - L ≤ g)]
    exact ⟨fun _ => h, fun _ => by have := lt_min (by linarith : δ - L < δ) (by linarith : δ - L < 0); linarith⟩
  · rw [min_eq_right (by linarith : (0 : ℝ) ≤ δ)]
    have := le_min (by linarith : (0 : ℝ) ≤ δ - L) hg.le
    exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩

theorem join_more_iff {b δ L g : ℝ} (hL : 0 < L) (hg : 0 < g) :
    b + min δ 0 < b + min (δ - L) g ↔ L < δ := by
  rcases lt_or_ge L δ with h | h
  · rw [min_eq_right (by linarith : (0 : ℝ) ≤ δ)]
    exact ⟨fun _ => h, fun _ => by have := lt_min (by linarith : (0 : ℝ) < δ - L) hg; linarith⟩
  · rw [min_eq_left (by linarith : δ - L ≤ g)]
    have := le_min (by linarith : δ - L ≤ δ) (by linarith : δ - L ≤ 0)
    exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩

theorem join_guarantees :
    min (min (3 : ℝ) 2) 2 = 2 ∧ min (min (29 / 10 : ℝ) (201 / 100)) (201 / 100) = 201 / 100 ∧
      min (2 : ℝ) (201 / 100) = 2 ∧ (2 : ℝ) < 201 / 100 ∧ min (min (1 : ℝ) 4) 4 = 1 ∧ (1 : ℝ) < 2 := by
  norm_num

theorem terms_numbers :
    2 - TermsEmergencies.eBad 1 2 = 3 / 2 ∧ 2 - (1 : ℝ) / 2 = 3 / 2 ∧
      2 - TermsEmergencies.eBad 1 3 = 4 / 3 ∧ 2 - (1 : ℝ) / 3 = 5 / 3 ∧
      (1 / 3 : ℝ) * (4 / 3) + (2 / 3) * (5 / 3) = 14 / 9 ∧ (3 / 2 : ℝ) < 14 / 9 ∧ (4 / 3 : ℝ) < 3 / 2 := by
  refine ⟨?_, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
    norm_num [TermsEmergencies.eBad]

section Terms

def tFree (l : Fin 3) : Prop := l ≠ 0
def tFloor (l : Fin 3) : Prop := l ≠ 2

theorem od_act_ban : MinCascade.undom [tFree, tFloor] ({0, 2} : Set (Fin 3)) = {0, 2} := by
  ext l
  fin_cases l <;> simp (config := { decide := true }) [MinCascade.undom, MinCascade.Dom, tFree, tFloor]

theorem od_eligibility : MinCascade.undom [tFree, tFloor] ({1, 2} : Set (Fin 3)) = {1} := by
  ext l
  fin_cases l <;> simp (config := { decide := true }) [MinCascade.undom, MinCascade.Dom, tFree, tFloor]

theorem od_both_forms : MinCascade.undom [tFree, tFloor] ({0, 1, 2} : Set (Fin 3)) = {1} := by
  ext l
  fin_cases l <;> simp (config := { decide := true }) [MinCascade.undom, MinCascade.Dom, tFree, tFloor]

end Terms

theorem ten_files :
    let sc := ReviewGuarantee.score (2 / 5)
    (sc 1 0 0 = 18 ∧ sc 3 0 0 = 14) ∧ (sc 2 0 1 = 15 ∧ sc 0 0 1 = 19) ∧
      (sc 0 2 0 = 96 / 5 ∧ sc 1 2 0 = 86 / 5) ∧
      (sc 1 0 0 < sc 0 2 0 ∧ sc 3 0 0 < sc 1 2 0) ∧
      (sc 2 0 1 < sc 1 0 0 ∧ sc 3 0 0 < sc 0 0 1) ∧ min (sc 3 0 0) (sc 1 0 0) < min (sc 2 0 1) (sc 0 0 1) := by
  norm_num [ReviewGuarantee.score]

end Lex.DrawAudit
