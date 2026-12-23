import Lex.AlikeReading
import Lex.BodilyIntegrity
import Lex.Sustainable
import Lex.GroupLift

open Finset

namespace Lex

namespace MenuRemoval

open Contract AlikeReading

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

def keep (C : Contract W) (K : Set C.Law) (hK : ∀ l m, l ∈ K → C.without l m ∈ K) : Contract W :=
  { C with
    feasible := {l | l ∈ C.feasible ∧ l ∈ K}
    without_feasible := fun l m hl hm => ⟨C.without_feasible l m hl.1 hm, hK l m hl.2⟩ }

theorem limitBI_eq_keep (τ : BodilyIntegrity.TakingMap C) : BodilyIntegrity.limitBI τ =
    keep C {l | BodilyIntegrity.Respects τ l} fun _ m h => BodilyIntegrity.respects_without τ h m := rfl

variable {K : Set C.Law} {hK : ∀ l m, l ∈ K → C.without l m ∈ K}

abbrev left (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : Set C.Law :=
  {l | JustifiedA C A l}

abbrev leftK (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (K : Set C.Law)
    (hK : ∀ l m, l ∈ K → C.without l m ∈ K) : Set C.Law := {l | JustifiedA (keep C K hK) A l}

theorem justifiedA_kept {l : C.Law} (h : JustifiedA C A l) (hl : l ∈ K) : JustifiedA (keep C K hK) A l :=
  ⟨⟨h.1, hl⟩, fun k hk => h.2 k hk.1⟩

def NoRevival (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (K : Set C.Law)
    (hK : ∀ l m, l ∈ K → C.without l m ∈ K) : Prop := ∀ l, JustifiedA (keep C K hK) A l → JustifiedA C A l

theorem leftK_eq (h : NoRevival C A K hK) : leftK C A K hK = left C A ∩ K :=
  Set.ext fun l => ⟨fun hl => ⟨h l hl, hl.1.2⟩, fun hl => justifiedA_kept hl.1 hl.2⟩

theorem noRevival_of_beaten (h : ∀ l ∈ C.feasible, l ∈ K → ¬ JustifiedA C A l →
    ∃ k ∈ C.feasible, k ∈ K ∧ SuperiorP C (A (C.welfare k)) (A (C.welfare l))) : NoRevival C A K hK := fun l hl => by
  by_contra hn
  obtain ⟨k, hk, hkK, hs⟩ := h l hl.1.1 hl.1.2 hn
  exact hl.2 k ⟨hk, hkK⟩ hs

theorem suffering_kept (h : NoRevival C A K hK) {l : C.Law} (hl : SufferingTest C A (left C A) l) :
    SufferingTest C A (leftK C A K hK) l := fun k hk => hl k (h k hk)

theorem freedom_kept {compt : C.State → W.Being → Prop} {l : C.Law} (hl : FreedomTest C compt l) :
    FreedomTest (keep C K hK) compt l :=
  fun b x hx k hk hL => hl b x hx k hk.1 ⟨hL.1, hL.2, hL.3, hL.4, hL.5, hL.6, hL.7⟩

theorem rights_kept {l : C.Law} (hl : RightsTestR C A l) : RightsTestR (keep C K hK) A l :=
  fun r b b' hb hb' ⟨h1, h2, k, hk, m, hm⟩ =>
    hl r b b' hb hb' ⟨h1, h2, k, hk.1, ⟨m.γ, m.nonneg, m.left, m.right⟩, hm.holds, hm.obs⟩

theorem level_le {t t' : ℝ} (h : Sustainable.SustainableOn C C.feasible t)
    (h' : Sustainable.SustainableOn C (keep C K hK).feasible t') : t' ≤ t := by
  obtain ⟨l, hl, hf⟩ := h'.1
  exact h.2 l hl.1 t' hf

theorem floor_kept {t t' : ℝ} (h : Sustainable.SustainableOn C C.feasible t)
    (h' : Sustainable.SustainableOn C (keep C K hK).feasible t') {l : C.Law} (hl : Floor C t l) : Floor C t' l :=
  Sustainable.floor_mono hl (level_le h h')

abbrev tests (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (R : C.Law → W.Being → W.Being → Prop) (t : ℝ) : List (C.Law → Prop) :=
  [SufferingTest C A S, FreedomTest C compt, fun l => EqualRightsAmong C (R l) l, Floor C t]

abbrev testsK (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (K : Set C.Law)
    (hK : ∀ l m, l ∈ K → C.without l m ∈ K)
    (compt : C.State → W.Being → Prop) (R : C.Law → W.Being → W.Being → Prop) (t : ℝ) : List (C.Law → Prop) :=
  [SufferingTest C A (leftK C A K hK), FreedomTest (keep C K hK) compt, fun l => EqualRightsAmong C (R l) l, Floor C t]

theorem orderK_eq {compt : C.State → W.Being → Prop} {t : ℝ} : OrderR (keep C K hK) A compt t =
    MinCascade.undom (testsK C A K hK compt (AlikeAt (keep C K hK) A) t) (leftK C A K hK) := rfl

section General

variable {α : Type*} {P P' : Fin 4 → α → Prop} {S S' : Set α}

theorem mem_undom4 {l : α} : l ∈ MinCascade.undom [P 0, P 1, P 2, P 3] S ↔
    l ∈ S ∧ ∀ k ∈ S, ¬ ((∀ i, P i l → P i k) ∧ ∃ i, P i k ∧ ¬ P i l) := by
  simp only [MinCascade.undom, MinCascade.Dom, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Fin.forall_fin_succ, Fin.exists_fin_succ]
  simp

theorem lost_only_if {l : α} (h : l ∈ MinCascade.undom [P 0, P 1, P 2, P 3] S)
    (h' : l ∉ MinCascade.undom [P' 0, P' 1, P' 2, P' 3] S') (hl : l ∈ S') :
    ∃ k ∈ S', k ∉ S ∨ (∃ i, P' i k ∧ ¬ P i k) ∨ ∃ i, P i l ∧ ¬ P' i l := by
  rw [mem_undom4] at h h'
  push Not at h'
  obtain ⟨k, hk, hd, i, hi, hi'⟩ := h' hl
  refine ⟨k, hk, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨hkS, hg, hloss⟩ := hn
  exact h.2 k hkS ⟨fun j hj => hg j (hd j (hloss j hj)), i, hg i hi, fun hj => hi' (hloss i hj)⟩

theorem permitted_kept {l : α} (hS : ∀ k ∈ S', k ∈ S) (hP : ∀ k ∈ S', ∀ i, P' i k ↔ P i k)
    (h : l ∈ MinCascade.undom [P 0, P 1, P 2, P 3] S) (hl : l ∈ S') :
    l ∈ MinCascade.undom [P' 0, P' 1, P' 2, P' 3] S' := by
  by_contra h'
  obtain ⟨k, hk, h1 | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩⟩ := lost_only_if h h' hl
  · exact h1 (hS k hk)
  · exact h2 ((hP k hk i).1 h1)
  · exact h2 ((hP l hl i).2 h1)

end General

theorem permitted_of_all_tests {compt : C.State → W.Being → Prop} {t t' : ℝ} (h : NoRevival C A K hK) {l : C.Law}
    (hj : JustifiedA C A l) (hl : l ∈ K) (h1 : SufferingTest C A (left C A) l) (h2 : FreedomTest C compt l)
    (h3 : RightsTestR C A l) (h4 : Floor C t l) (ht : t' ≤ t) : l ∈ OrderR (keep C K hK) A compt t' := by
  rw [orderK_eq]
  refine ⟨justifiedA_kept hj hl, fun k _ hd => ?_⟩
  obtain ⟨-, P, hP, -, hn⟩ := hd
  have key : ∀ Q ∈ testsK C A K hK compt (AlikeAt (keep C K hK) A) t', Q l :=
    List.forall_mem_cons.2 ⟨suffering_kept h h1, List.forall_mem_cons.2 ⟨freedom_kept h2,
      List.forall_mem_cons.2 ⟨rights_kept h3, List.forall_mem_cons.2 ⟨Sustainable.floor_mono h4 ht, fun _ h => by cases h⟩⟩⟩⟩
  exact hn (key P hP)

theorem exists_left_above (hfin : C.feasible.Finite) {l₀ : C.Law} (h₀ : l₀ ∈ C.feasible) :
    ∃ l, JustifiedA C A l ∧ (l = l₀ ∨ SuperiorP C (A (C.welfare l)) (A (C.welfare l₀))) := by
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above (fun a b : C.Law => SuperiorP C (A (C.welfare a)) (A (C.welfare b)))
    (fun _ => CoreOD.superiorP_irrefl _) (fun _ _ _ => CoreOD.superiorP_trans) hfin h₀
  exact ⟨m, ⟨hm, hmax⟩, hm0⟩

theorem justifiedA_iff_of_rejected (hfin : C.feasible.Finite) (hrej : ∀ l, JustifiedA C A l → l ∈ K) (l : C.Law) :
    JustifiedA (keep C K hK) A l ↔ JustifiedA C A l := by
  refine ⟨fun h => ?_, fun h => justifiedA_kept h (hrej l h)⟩
  obtain ⟨k, hk, rfl | hs⟩ := exists_left_above (A := A) hfin h.1.1
  · exact hk
  · exact absurd hs (h.2 k ⟨hk.1, hrej k hk⟩)

theorem suffering_iff_of_rejected (hfin : C.feasible.Finite) (hrej : ∀ l, JustifiedA C A l → l ∈ K) (l : C.Law) :
    SufferingTest C A (leftK C A K hK) l ↔ SufferingTest C A (left C A) l := by
  rw [show leftK C A K hK = left C A from Set.ext (justifiedA_iff_of_rejected hfin hrej)]

namespace Example

open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

noncomputable abbrev mk {L : Type} (w p : L → Fin 5 → ℝ) (hp : ∀ l b, 0 ≤ p l b) (hw : ∀ l b, 0 ≤ w l b) :
    Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l _ b => w l b, suffering := fun l _ b => p l b, share := fun l _ b => w l b + p l b
      good := fun _ x _ => x, env := fun l _ _ _ => ∑ c : Fin 5, (w l c + p l c)
      use := fun l _ _ _ => ∑ c : Fin 5, (w l c + p l c), regen := fun _ x => 2 * x
      suffering_nonneg := fun l _ b => hp l b
      welfare_eq := fun _ _ _ => by ring
      good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l _ _ _ => Finset.sum_nonneg fun b _ => add_nonneg (hw l b) (hp l b)
      env_nonneg := fun l _ _ _ => Finset.sum_nonneg fun b _ => add_nonneg (hw l b) (hp l b)
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := fun l _ b => add_nonneg (hw l b) (hp l b)
      budget := fun l _ _ _ g _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun b _ _ =>
        add_nonneg (hw l b) (hp l b) }

inductive L3 | X | Y | Z
  deriving DecidableEq

noncomputable def w : L3 → Fin 5 → ℝ
  | .X => ![0, 4, 5, 3, 3]
  | .Y => ![2, 2, 3, 3, 3]
  | .Z => ![1, 1, 6, 3, 3]

noncomputable def p : L3 → Fin 5 → ℝ
  | .X => ![3 / 2, 0, 0, 0, 0]
  | .Y => ![1, 1, 1, 0, 0]
  | .Z => ![1, 1, 0, 0, 0]

theorem hp (l : L3) (b : Fin 5) : 0 ≤ p l b := by cases l <;> fin_cases b <;> norm_num [p]
theorem hw (l : L3) (b : Fin 5) : 0 ≤ w l b := by cases l <;> fin_cases b <;> simp [w]

noncomputable abbrev C₃ : Contract world := mk w p hp hw

def τ : BodilyIntegrity.TakingMap C₃ where
  takes l b := match (l : L3) with
    | .Z => {k | (b : Fin 5) = 4 ∧ k = ⟨true, false, .organ .kidney false, .transplant, .statute⟩}
    | _ => ∅
  takes_without _ _ _ _ h := h

theorem respects_iff (l : L3) : BodilyIntegrity.Respects τ l ↔ l ≠ .Z := by
  cases l
  · exact iff_of_true (fun _ _ h => absurd h (Set.notMem_empty _)) (by decide)
  · exact iff_of_true (fun _ _ h => absurd h (Set.notMem_empty _)) (by decide)
  · refine iff_of_false (fun h => ?_) (by decide)
    exact absurd (h (4 : Fin 5) _ ⟨rfl, rfl⟩) (by decide)

def LeavesSure (A : (C₃.State → world.Being → ℝ) → C₃.State → world.Being → ℝ) : Prop :=
  ∀ v : Fin 5 → ℝ, A (fun _ b => v b) = fun _ b => v b

theorem leavesSure_id : LeavesSure id := fun _ => rfl

theorem leavesSure_apg (cap : world.Being → Prop) : LeavesSure (C₃.apgProfile cap) := fun v => by
  funext s b
  unfold Contract.apgProfile
  split_ifs
  · exact Contract.conductPart_of_const (w := fun (_ : C₃.State) (b : world.Being) => v b) (fun _ _ _ => rfl) s
  · rfl

theorem valueP_sure (T : ℕ) (φ : ℝ → ℝ) (v : Fin 5 → ℝ) :
    valueP C₃ T φ (fun _ b => v b) = 3 * ∑ b : Fin 5, φ (v b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  have : ∀ s : Fin 3, ∑ b : Fin 5, C₃.prob s * C₃.chance b * φ (v b) = ∑ b : Fin 5, φ (v b) := fun s =>
    Finset.sum_congr rfl fun b _ => by show (1 : ℝ) * 1 * φ _ = _; rw [one_mul, one_mul]
  exact (Finset.sum_congr rfl fun s _ => this s).trans (by rw [Finset.sum_const]; simp)

theorem not_sup {v v' : Fin 5 → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∑ b, φ (v b) < ∑ b, φ (v' b)) :
    ¬ SuperiorP C₃ (fun _ b => v b) (fun _ b => v' b) := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  have := hT φ hφ
  rw [valueP_sure, valueP_sure] at this
  linarith

variable {A : (C₃.State → world.Being → ℝ) → C₃.State → world.Being → ℝ}

theorem A_w (hA : LeavesSure A) (l : L3) : A (C₃.welfare l) = fun _ b => w l b := hA (w l)
theorem A_p (hA : LeavesSure A) (l : L3) : A (negS C₃ l) = fun _ b => -p l b := hA fun b => -p l b

theorem left_all (hA : LeavesSure A) (l : L3) : JustifiedA C₃ A l := by
  refine ⟨Set.mem_univ _, fun k _ => ?_⟩
  rw [A_w hA, A_w hA]
  change L3 at k
  cases l <;> cases k
  · exact CoreOD.superiorP_irrefl _
  · exact not_sup chooser_id (by norm_num [w, Fin.sum_univ_succ])
  · exact not_sup chooser_id (by norm_num [w, Fin.sum_univ_succ])
  · exact not_sup (chooser_min 2) (by norm_num [w, Fin.sum_univ_succ])
  · exact CoreOD.superiorP_irrefl _
  · exact not_sup (chooser_min 2) (by norm_num [w, Fin.sum_univ_succ])
  · exact not_sup (chooser_min 1) (by norm_num [w, Fin.sum_univ_succ])
  · exact not_sup chooser_id (by norm_num [w, Fin.sum_univ_succ])
  · exact CoreOD.superiorP_irrefl _

theorem no_suffering {k l : L3} (h : ¬ (k = .Z ∧ l = .Y)) :
    ¬ SuperiorP C₃ (fun _ b => -p k b) (fun _ b => -p l b) := by
  cases l <;> cases k
  · exact CoreOD.superiorP_irrefl _
  · exact not_sup chooser_id (by norm_num [p, Fin.sum_univ_succ])
  · exact not_sup chooser_id (by norm_num [p, Fin.sum_univ_succ])
  · exact not_sup (chooser_min (-1)) (by norm_num [p, Fin.sum_univ_succ])
  · exact CoreOD.superiorP_irrefl _
  · exact absurd ⟨rfl, rfl⟩ h
  · exact not_sup (chooser_min (-1)) (by norm_num [p, Fin.sum_univ_succ])
  · exact not_sup chooser_id (by norm_num [p, Fin.sum_univ_succ])
  · exact CoreOD.superiorP_irrefl _

theorem Z_spares_Y : SuperiorP C₃ (fun _ b => -p .Z b) (fun _ b => -p .Y b) := by
  refine ⟨PrefersP.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [valueP_sure, valueP_sure]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hφ.1 ?_) (by norm_num)
    fin_cases b <;> simp [p]
  · rw [valueP_sure, valueP_sure]
    norm_num [p, Fin.sum_univ_succ]

theorem not_excused (hA : LeavesSure A) : ¬ ExcusedV C₃ A L3.Y L3.Z := by
  intro h
  obtain ⟨T, hT⟩ := (show PrefersP C₃ (A (C₃.welfare L3.Y)) (A (C₃.welfare L3.Z)) from h).exists
  have := hT id chooser_id
  rw [A_w hA, A_w hA, valueP_sure, valueP_sure] at this
  norm_num [w, Fin.sum_univ_succ] at this

theorem suffering_iff (hA : LeavesSure A) (S : Set C₃.Law) (l : L3) :
    SufferingTest C₃ A S l ↔ ¬ (l = .Y ∧ (L3.Z : C₃.Law) ∈ S) := by
  constructor
  · rintro h ⟨rfl, hZ⟩
    exact not_excused hA (h L3.Z hZ (by rw [A_p hA, A_p hA]; exact Z_spares_Y))
  · intro h k hk hs
    rw [A_p hA, A_p hA] at hs
    by_cases hkl : k = L3.Z ∧ l = .Y
    · obtain ⟨rfl, rfl⟩ := hkl; exact absurd ⟨rfl, hk⟩ h
    · exact absurd hs (no_suffering hkl)

theorem free (compt : C₃.State → world.Being → Prop) (l : L3) : FreedomTest C₃ compt l :=
  freedomTest_of_free C₃ fun _ _ => trivial

theorem rights (l : L3) : RightsTestR C₃ A l := fun _ _ _ _ _ _ => Iff.rfl

theorem floor_iff (l : L3) : Floor C₃ 2 l ↔ l = .Y := by
  constructor
  · intro h
    have h0 : (2 : ℝ) ≤ w l 0 := h (0 : Fin 3) (0 : Fin 5)
    cases l
    · norm_num [w] at h0
    · rfl
    · norm_num [w] at h0
  · rintro rfl _ b
    show (2 : ℝ) ≤ w .Y b
    fin_cases b <;> norm_num [w]

theorem level (K : Set C₃.Law) (hK : (L3.Y : C₃.Law) ∈ K) : Sustainable.SustainableOn C₃ K 2 := by
  refine ⟨⟨L3.Y, hK, (floor_iff _).2 rfl⟩, fun l _ t' h => ?_⟩
  have h0 : t' ≤ w l 0 := h (0 : Fin 3) (0 : Fin 5)
  have h1 : w l 0 ≤ 2 := by change L3 at l; cases l <;> norm_num [w]
  exact h0.trans h1

theorem permitted_all (hA : LeavesSure A) (compt : C₃.State → world.Being → Prop) (l : L3) :
    l ∈ OrderR C₃ A compt 2 := by
  refine ⟨left_all hA l, fun k _ hd => ?_⟩
  obtain ⟨hall, P, hP, hk, hn⟩ := hd
  have hZ : (L3.Z : C₃.Law) ∈ ({l | JustifiedA C₃ A l} : Set C₃.Law) := left_all hA _
  have e1 := hall _ (List.mem_cons_self ..)
  have e4 := hall (Floor C₃ 2) (by simp)
  simp only [suffering_iff hA, floor_iff] at e1 e4
  have key : k = l := by
    change L3 at k
    by_cases hl : l = .Y
    · rw [e4 hl, hl]
    · have h1 : ¬ (k = .Y) := fun h => e1 (fun h' => hl h'.1) ⟨h, hZ⟩

      exfalso
      have a1 : SufferingTest C₃ A {l | JustifiedA C₃ A l} l := (suffering_iff hA _ _).2 fun h => hl h.1
      have a4 : ¬ Floor C₃ 2 k := fun h => h1 ((floor_iff k).1 h)
      have : ∀ Q ∈ [SufferingTest C₃ A {l | JustifiedA C₃ A l}, FreedomTest C₃ compt, RightsTestR C₃ A, Floor C₃ 2],
          Q k → Q l := List.forall_mem_cons.2 ⟨fun _ => a1, List.forall_mem_cons.2 ⟨fun _ => free compt l,
            List.forall_mem_cons.2 ⟨fun _ => rights l, List.forall_mem_cons.2 ⟨fun h => absurd h a4,
              fun _ h => by cases h⟩⟩⟩⟩
      exact hn (this P hP hk)
  exact hn (key ▸ hk)

theorem permission_lost (hA : LeavesSure A) (compt : C₃.State → world.Being → Prop) :
    BodilyIntegrity.Respects τ (L3.X : C₃.Law) ∧
    ((L3.X : C₃.Law) ∈ OrderR C₃ A compt 2 ∧ Sustainable.SustainableOn C₃ C₃.feasible 2) ∧
    JustifiedA (BodilyIntegrity.limitBI τ) A (L3.X : C₃.Law) ∧
    ((L3.X : C₃.Law) ∉ OrderR (BodilyIntegrity.limitBI τ) A compt 2 ∧
      Sustainable.SustainableOn C₃ (BodilyIntegrity.limitBI τ).feasible 2) ∧
    (L3.Y : C₃.Law) ∈ OrderR (BodilyIntegrity.limitBI τ) A compt 2 := by
  have hX : BodilyIntegrity.Respects τ (L3.X : C₃.Law) := (respects_iff .X).2 (by decide)
  have hY : BodilyIntegrity.Respects τ (L3.Y : C₃.Law) := (respects_iff .Y).2 (by decide)
  have jX : JustifiedA (BodilyIntegrity.limitBI τ) A (L3.X : C₃.Law) :=
    justifiedA_kept (C := C₃) (K := {l | BodilyIntegrity.Respects τ l})
      (hK := fun _ m h => BodilyIntegrity.respects_without τ h m) (left_all hA .X) hX
  have jY : JustifiedA (BodilyIntegrity.limitBI τ) A (L3.Y : C₃.Law) :=
    justifiedA_kept (C := C₃) (K := {l | BodilyIntegrity.Respects τ l})
      (hK := fun _ m h => BodilyIntegrity.respects_without τ h m) (left_all hA .Y) hY
  have hZ : (L3.Z : C₃.Law) ∉ ({l | JustifiedA (BodilyIntegrity.limitBI τ) A l} : Set C₃.Law) := fun h =>
    absurd h.1.2 fun h => (respects_iff .Z).1 h rfl
  have sY : SufferingTest C₃ A {l | JustifiedA (BodilyIntegrity.limitBI τ) A l} (L3.Y : C₃.Law) :=
    (suffering_iff hA _ _).2 fun h => hZ h.2
  have all : ∀ Q ∈ [SufferingTest (BodilyIntegrity.limitBI τ) A {l | JustifiedA (BodilyIntegrity.limitBI τ) A l},
      FreedomTest (BodilyIntegrity.limitBI τ) compt, RightsTestR (BodilyIntegrity.limitBI τ) A,
      Floor (BodilyIntegrity.limitBI τ) 2], Q (L3.Y : C₃.Law) :=
    List.forall_mem_cons.2 ⟨sY, List.forall_mem_cons.2 ⟨freedomTest_of_free _ fun _ _ => trivial,
      List.forall_mem_cons.2 ⟨fun _ _ _ _ _ _ => Iff.rfl, List.forall_mem_cons.2 ⟨(floor_iff .Y).2 rfl,
        fun _ h => by cases h⟩⟩⟩⟩
  refine ⟨hX, ⟨permitted_all hA compt .X, level _ (Set.mem_univ _)⟩, jX, ⟨fun h => ?_, level _ ⟨Set.mem_univ _, hY⟩⟩,
    ⟨jY, fun k _ hd => ?_⟩⟩
  · refine h.2 _ jY ⟨fun Q hQ _ => all Q hQ, Floor (BodilyIntegrity.limitBI τ) 2, by simp, (floor_iff .Y).2 rfl, fun hf => ?_⟩
    exact absurd ((floor_iff .X).1 hf) (by decide)
  · obtain ⟨-, P, hP, -, hn⟩ := hd
    exact hn (all P hP)

end Example

end MenuRemoval

end Lex

#print axioms Lex.MenuRemoval.Example.permission_lost
