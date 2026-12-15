import Lex.StepOrder

open Finset Filter

namespace Lex.CascadeOrder

open Contract StepOrder

variable {W : World} {C : Contract W}

def run (C : Contract W) (S : Set C.Law) : List (C.Law → Prop) → Set C.Law
  | [] => S
  | P :: Ps => run C (filterOr C S P) Ps

theorem run_append (S : Set C.Law) (pre post : List (C.Law → Prop)) :
    run C S (pre ++ post) = run C (run C S pre) post := by
  induction pre generalizing S with
  | nil => rfl
  | cons P Ps ih => exact ih _

def Tail (F : Set C.Law → Set C.Law) : Prop :=
  ∀ X, F X ⊆ X ∧ (X.Nonempty → (F X).Nonempty)

theorem tail_run (Ps : List (C.Law → Prop)) : Tail (C := C) fun X => run C X Ps := by
  induction Ps with
  | nil => exact fun X => ⟨subset_rfl, id⟩
  | cons P Ps ih =>
    intro X
    exact ⟨(ih _).1.trans (filterOr_subset _ _), fun h => (ih _).2 (filterOr_nonempty P h)⟩

noncomputable def six (C : Contract W) (V : Finset W.Being) (X : Set C.Law) : Set C.Law :=
  filterOr C X (Unbeaten C V X)

theorem tail_six (V : Finset W.Being) : Tail (C := C) (six C V) :=
  fun _ => ⟨filterOr_subset _ _, filterOr_nonempty _⟩

theorem tail_comp {F G : Set C.Law → Set C.Law} (hF : Tail F) (hG : Tail G) : Tail (G ∘ F) :=
  fun X => ⟨((hG _).1).trans (hF X).1, fun h => (hG _).2 ((hF X).2 h)⟩

theorem conflict_symm {S : Set C.Law} {P Q : C.Law → Prop} (h : Conflict S P Q) : Conflict S Q P :=
  ⟨h.2.1, h.1, fun ⟨l, hl, hq, hp⟩ => h.2.2 ⟨l, hl, hp, hq⟩⟩

theorem conflict_first {S : Set C.Law} {P Q : C.Law → Prop} (h : Conflict S P Q) :
    filterOr C (filterOr C S P) Q = {l | l ∈ S ∧ P l} := by
  have hnQ : ¬ ∃ k ∈ filterOr C S P, Q k :=
    fun ⟨k, hk, hq⟩ => h.2.2 ⟨k, hk.1, filterOr_of_exists h.1 hk, hq⟩
  rw [filterOr_eq_of_not hnQ]
  ext l
  exact ⟨fun hl => ⟨hl.1, filterOr_of_exists h.1 hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩

theorem tail_swap_iff {F : Set C.Law → Set C.Law} (hF : Tail F) {S : Set C.Law} {P Q : C.Law → Prop} :
    F (filterOr C (filterOr C S P) Q) = F (filterOr C (filterOr C S Q) P) ↔ ¬ Conflict S P Q := by
  refine ⟨fun he hc => ?_, fun h => by rw [filterOr_comm_of_not_conflict h]⟩
  have e1 := conflict_first hc
  have e2 := conflict_first (conflict_symm hc)
  obtain ⟨l₀, hl₀, hp₀⟩ := hc.1
  have hne : (filterOr C (filterOr C S P) Q).Nonempty := by rw [e1]; exact ⟨l₀, hl₀, hp₀⟩
  obtain ⟨l, hl⟩ := (hF _).2 hne
  have hl1 : l ∈ filterOr C (filterOr C S P) Q := (hF _).1 hl
  have hl2 : l ∈ filterOr C (filterOr C S Q) P := (hF _).1 (he ▸ hl)
  rw [e1] at hl1
  rw [e2] at hl2
  exact hc.2.2 ⟨l, hl1.1, hl1.2, hl2.2⟩

theorem run_swap_iff (S : Set C.Law) (pre post : List (C.Law → Prop)) (P Q : C.Law → Prop) :
    run C S (pre ++ P :: Q :: post) = run C S (pre ++ Q :: P :: post) ↔ ¬ Conflict (run C S pre) P Q := by
  rw [run_append, run_append]
  exact tail_swap_iff (F := fun X => run C X post) (tail_run post)

theorem run_six_swap_iff (V : Finset W.Being) (S : Set C.Law) (pre post : List (C.Law → Prop))
    (P Q : C.Law → Prop) :
    six C V (run C S (pre ++ P :: Q :: post)) = six C V (run C S (pre ++ Q :: P :: post)) ↔
      ¬ Conflict (run C S pre) P Q := by
  rw [run_append, run_append]
  exact tail_swap_iff (F := six C V ∘ fun X => run C X post) (tail_comp (tail_run post) (tail_six V))

theorem not_conflict_of_all {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, P l) (Q : C.Law → Prop) :
    ¬ Conflict S P Q ∧ ¬ Conflict S Q P :=
  ⟨fun hc => let ⟨l, hl, hq⟩ := hc.2.1; hc.2.2 ⟨l, hl, h l hl, hq⟩,
    fun hc => let ⟨l, hl, hq⟩ := hc.1; hc.2.2 ⟨l, hl, hq, h l hl⟩⟩

theorem not_conflict_of_none {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, ¬ P l) (Q : C.Law → Prop) :
    ¬ Conflict S P Q ∧ ¬ Conflict S Q P :=
  ⟨fun hc => let ⟨l, hl, hp⟩ := hc.1; h l hl hp, fun hc => let ⟨l, hl, hp⟩ := hc.2.1; h l hl hp⟩

theorem not_conflict_of_both {S : Set C.Law} {P Q : C.Law → Prop} (h : ∃ l ∈ S, P l ∧ Q l) : ¬ Conflict S P Q :=
  fun hc => hc.2.2 h

def tests (C : Contract W) (I : Institutions C) (t : ℝ) : List (C.Law → Prop) :=
  [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, CheckedC C I.holder I.toControl,
    fun l => EqualRightsAmong C (Alike C l) l, Floor C t]

theorem stepFloor_eq_run (I : Institutions C) (t : ℝ) (S : Set C.Law) : stepFloor C I t S = run C S (tests C I t) :=
  rfl

theorem swap12_iff (I : Institutions C) (t : ℝ) (V : Finset W.Being) (S : Set C.Law) :
    six C V (run C S [WeighedFreedomStrict C I.competent I.lift, VeiledProtects C, CheckedC C I.holder I.toControl,
        fun l => EqualRightsAmong C (Alike C l) l, Floor C t]) = six C V (stepFloor C I t S) ↔
      ¬ Conflict S (WeighedFreedomStrict C I.competent I.lift) (VeiledProtects C) :=
  run_six_swap_iff V S [] [CheckedC C I.holder I.toControl, fun l => EqualRightsAmong C (Alike C l) l, Floor C t]
    (WeighedFreedomStrict C I.competent I.lift) (VeiledProtects C)

theorem swap23_iff (I : Institutions C) (t : ℝ) (V : Finset W.Being) (S : Set C.Law) :
    six C V (stepFloor C I t S) = six C V (run C S [VeiledProtects C, CheckedC C I.holder I.toControl,
        WeighedFreedomStrict C I.competent I.lift, fun l => EqualRightsAmong C (Alike C l) l, Floor C t]) ↔
      ¬ Conflict (stepSuffering C S) (WeighedFreedomStrict C I.competent I.lift) (CheckedC C I.holder I.toControl) :=
  run_six_swap_iff V S [VeiledProtects C] [fun l => EqualRightsAmong C (Alike C l) l, Floor C t]
    (WeighedFreedomStrict C I.competent I.lift) (CheckedC C I.holder I.toControl)

theorem swap34_iff (I : Institutions C) (t : ℝ) (V : Finset W.Being) (S : Set C.Law) :
    six C V (stepFloor C I t S) = six C V (run C S [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift,
        fun l => EqualRightsAmong C (Alike C l) l, CheckedC C I.holder I.toControl, Floor C t]) ↔
      ¬ Conflict (stepFreedom C I S) (CheckedC C I.holder I.toControl) (fun l => EqualRightsAmong C (Alike C l) l) :=
  run_six_swap_iff V S [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift] [Floor C t]
    (CheckedC C I.holder I.toControl) (fun l => EqualRightsAmong C (Alike C l) l)

theorem swap45_iff (I : Institutions C) (t : ℝ) (V : Finset W.Being) (S : Set C.Law) :
    six C V (stepFloor C I t S) = six C V (run C S [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift,
        CheckedC C I.holder I.toControl, Floor C t, fun l => EqualRightsAmong C (Alike C l) l]) ↔
      ¬ Conflict (stepChecks C I S) (fun l => EqualRightsAmong C (Alike C l) l) (Floor C t) :=
  run_six_swap_iff V S [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift,
    CheckedC C I.holder I.toControl] [] (fun l => EqualRightsAmong C (Alike C l) l) (Floor C t)

theorem swap23_of_checkPremise (I : Institutions C) (P : Checks.CheckPremiseC C I.holder I.toControl) (t : ℝ)
    (V : Finset W.Being) {S : Set C.Law} (hS : S ⊆ J C) :
    six C V (stepFloor C I t S) = six C V (run C S [VeiledProtects C, CheckedC C I.holder I.toControl,
        WeighedFreedomStrict C I.competent I.lift, fun l => EqualRightsAmong C (Alike C l) l, Floor C t]) :=
  (swap23_iff I t V S).2 ((not_conflict_of_all (fun _ hl => Checks.justified_checkedC
    (hS ((filterOr_subset _ _) hl)) P) _).2)

theorem swap34_of_checkPremise (I : Institutions C) (P : Checks.CheckPremiseC C I.holder I.toControl) (t : ℝ)
    (V : Finset W.Being) {S : Set C.Law} (hS : S ⊆ J C) :
    six C V (stepFloor C I t S) = six C V (run C S [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift,
        fun l => EqualRightsAmong C (Alike C l) l, CheckedC C I.holder I.toControl, Floor C t]) :=
  (swap34_iff I t V S).2 ((not_conflict_of_all (fun _ hl => Checks.justified_checkedC
    (hS ((filterOr_subset _ _) ((filterOr_subset _ _) hl))) P) _).1)

theorem step1_free_of_neg (h : ∀ l s b, C.welfare l s b = - C.suffering l s b) {S : Set C.Law} (hS : S ⊆ J C)
    (Q : C.Law → Prop) : ¬ Conflict S (VeiledProtects C) Q ∧ ¬ Conflict S Q (VeiledProtects C) :=
  not_conflict_of_all (fun _ hl => veiledProtects_of_justified_of_neg h (hS hl)) Q

theorem swap12_W4 :
    Conflict (J W4.soc) (WeighedFreedomStrict W4.soc W4.inst.competent W4.inst.lift) (VeiledProtects W4.soc) ∧
      stepFreedom W4.soc W4.inst (J W4.soc) = {true} ∧
      filterOr W4.soc (filterOr W4.soc (J W4.soc) (WeighedFreedomStrict W4.soc W4.inst.competent W4.inst.lift))
        (VeiledProtects W4.soc) = {false} := by
  refine ⟨conflict_symm W4.conflict, ?_, W4.freedom_first⟩
  have h1 : stepSuffering W4.soc (J W4.soc) = {true} := by
    rw [W4.J_eq]
    refine General.filterOr_eq_singleton trivial W4.conf_passes_veiled fun l' _ hp => ?_
    cases l'
    · exact absurd hp W4.fines_fail_veiled
    · rfl
  show filterOr W4.soc (stepSuffering W4.soc (J W4.soc)) _ = _
  rw [h1]
  exact General.filterOr_singleton _ _

section Generic

variable {α : Type*}

def fo (S : Set α) (P : α → Prop) : Set α := {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

def unb (beats : α → α → Prop) (S : Set α) (l : α) : Prop := ∀ l' ∈ S, ¬ beats l' l

def maj (beats : α → α → Prop) (S : Set α) : Set α := fo S (unb beats S)

theorem filterOr_eq_fo (S : Set C.Law) (P : C.Law → Prop) : filterOr C S P = fo S P := rfl

theorem six_eq_maj (V : Finset W.Being) (S : Set C.Law) :
    six C V S = maj (fun a b => 0 < margin C V a b) S := rfl

theorem swap56_of_idle (beats : α → α → Prop) {S : Set α} {F : α → Prop}
    (h : (∀ l ∈ S, F l) ∨ ∀ l ∈ S, ¬ F l) : maj beats (fo S F) = fo (maj beats S) F := by
  have hm : maj beats S ⊆ S := fun _ hl => hl.1
  rcases h with h | h
  · have e1 : fo S F = S := Set.ext fun l => ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inl (h l hl)⟩⟩
    have e2 : fo (maj beats S) F = maj beats S :=
      Set.ext fun l => ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inl (h l (hm hl))⟩⟩
    rw [e1, e2]
  · have e1 : fo S F = S := Set.ext fun l => ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inr h⟩⟩
    have e2 : fo (maj beats S) F = maj beats S :=
      Set.ext fun l => ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inr fun l' hl' => h l' (hm hl')⟩⟩
    rw [e1, e2]

theorem swap56_of_winner (beats : α → α → Prop) {S : Set α} {F : α → Prop} {w : α} (hw : w ∈ S) (hF : F w)
    (hwin : ∀ l ∈ S, l ≠ w → beats w l) (hun : ∀ l ∈ S, ¬ beats l w) :
    maj beats (fo S F) = {w} ∧ fo (maj beats S) F = {w} := by
  have hwfo : w ∈ fo S F := ⟨hw, Or.inl hF⟩
  have key : ∀ X : Set α, w ∈ X → X ⊆ S → maj beats X = {w} := by
    intro X hwX hXS
    ext l
    constructor
    · intro hl
      by_contra hne
      have hU : unb beats X w := fun l' hl' => hun l' (hXS hl')
      have hlU : unb beats X l := hl.2.resolve_right fun hn => hn w hwX hU
      exact hlU w hwX (hwin l (hXS hl.1) hne)
    · intro hl
      rw [Set.mem_singleton_iff] at hl
      subst hl
      exact ⟨hwX, Or.inl fun l' hl' => hun l' (hXS hl')⟩
  refine ⟨key _ hwfo fun _ hl => hl.1, ?_⟩
  rw [key S hw subset_rfl]
  ext l
  constructor
  · exact fun hl => hl.1
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨rfl, Or.inl hF⟩

end Generic

namespace M3

def beats (a b : Fin 3) : Prop := a = 2 ∧ b = 1

def floor (l : Fin 3) : Prop := l ≠ 2

theorem swap56_changes :
    maj beats (fo Set.univ floor) = {0, 1} ∧ fo (maj beats Set.univ) floor = {0} ∧
      floor 0 ∧ unb beats Set.univ 0 := by
  have hfo : fo Set.univ floor = {0, 1} := by
    ext l
    fin_cases l <;> simp [fo, floor]
    exact ⟨0, by decide⟩
  have hmaj : maj beats Set.univ = {0, 2} := by
    ext l
    fin_cases l <;> simp [maj, fo, unb, beats]
    exact ⟨0, by decide⟩
  refine ⟨?_, ?_, by simp [floor], by simp [unb, beats]⟩
  · rw [hfo]
    ext l
    fin_cases l <;> simp [maj, fo, unb, beats]
  · rw [hmaj]
    ext l
    fin_cases l <;> simp [fo, floor]

def wv : Fin 2 → Fin 3 → ℕ := ![![2, 1, 1], ![1, 2, 3]]

def gm (a b : Fin 3) : ℤ :=
  ((Finset.univ.filter fun v => wv v b < wv v a).card : ℤ) - (Finset.univ.filter fun v => wv v a < wv v b).card

theorem realized : ∀ a b : Fin 3, (0 < gm a b ↔ beats a b) := by
  unfold gm beats
  decide

end M3

namespace M2

def beats (a b : Fin 2) : Prop := a = 1 ∧ b = 0

def floor (l : Fin 2) : Prop := l = 0

theorem majority_overrides_floor :
    maj beats (fo Set.univ floor) = {0} ∧ fo (maj beats Set.univ) floor = {1} ∧ ¬ floor 1 := by
  refine ⟨?_, ?_, by simp [floor]⟩
  · have : fo Set.univ floor = {0} := by
      ext l
      fin_cases l <;> simp [fo, floor]
    rw [this]
    ext l
    fin_cases l <;> simp [maj, fo, unb, beats]
  · have : maj beats Set.univ = {1} := by
      ext l
      fin_cases l <;> simp [maj, fo, unb, beats]
    rw [this]
    ext l
    fin_cases l <;> simp [fo, floor]

end M2

namespace W4order

open StepOrder.W4

theorem neither_superior : ¬ soc.Superior true false ∧ ¬ soc.Superior false true := by
  have hj : ∀ l, soc.Justified l := fun l => by
    have : l ∈ J soc := by rw [J_eq]; trivial
    exact this
  exact ⟨(hj false).2 true (hj true).1, (hj true).2 false (hj false).1⟩

theorem split (t : ℝ) :
    soc.Cascade inst t = {true} ∧ Cautious soc (J soc) = {true} ∧
      filterOr soc (filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift)) (VeiledProtects soc) =
        {false} ∧ UtilEnd soc (J soc) = {false} :=
  ⟨cascade_suffering_first t, cautious_eq, freedom_first, utilEnd_eq⟩

theorem self_ratifying :
    filterOr soc (filterOr soc (J soc) (VeiledProtects soc)) (WeighedFreedomStrict soc inst.competent inst.lift) =
        {true} ∧
      filterOr soc (filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift)) (VeiledProtects soc) =
        {false} :=
  ⟨(swap12_W4).2.1, freedom_first⟩

end W4order

namespace W2order

open StepOrder.W2 Suffering

theorem step1_is_util :
    stepSuffering (contract spec) (J (contract spec)) = {true} ∧
      UtilEnd (contract spec) (J (contract spec)) = {true} ∧ Cautious (contract spec) (J (contract spec)) = {false} :=
  ⟨step1_eq, utilEnd_eq, cautious_eq⟩

end W2order

end Lex.CascadeOrder
