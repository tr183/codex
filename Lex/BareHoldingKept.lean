import Lex.BarePregnancy
import Lex.BareHolding
import Lex.CoreOD
import Lex.GroupLift
import Lex.StruckLift

namespace Lex.BareHoldingKept

open Finset Contract Filter NoProperty
open Lex.Checks.TwoOffices (world)
open SmallTable (mk)

section Drop

variable {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {fr : Law → Fin 5 → Prop}

theorem dropped {hold wage : Law} (hh : ¬ fr hold 2) (ho : ∀ b, b ≠ 2 → fr hold b) (hw : ∀ b, fr wage b)
    (hpos : ∀ l s b, 0 ≤ w l s b) (htot : ∀ l, l ≠ wage → ∑ s, ∑ b, w l s b < ∑ s, ∑ b, w wage s b)
    (hfl : ∀ t, (∀ s b, t ≤ w hold s b) → ∀ s b, t ≤ w wage s b) (compt : (mk w fr).State → world.Being → Prop) (t : ℝ) :
    (hold : (mk w fr).Law) ∉ OrderOfDecision (mk w fr) id {l | (mk w fr).Justified l} compt t := by
  have hne : hold ≠ wage := fun e => hh (e ▸ hw 2)
  have hj : (mk w fr).Justified wage := by
    refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
    by_cases e : (k : Law) = wage
    · exact superior_irrefl _ (e ▸ hs)
    · obtain ⟨T, hT⟩ := hs.1.exists
      have := hT id chooser_id
      rw [SmallTable.value_eq, SmallTable.value_eq] at this
      exact absurd this (not_le.2 (htot k e))
  have hF : FreedomTest (mk w fr) compt wage := freedomTest_of_free _ fun b _ => hw b
  have he : ExactLift (mk w fr) hold (2 : Fin 5) () wage :=
    ⟨hw 2, fun c z hn => iff_of_true (hw c) (ho c fun e => hn ⟨e, rfl⟩), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl,
      fun _ => rfl, fun _ => Iff.rfl⟩
  have hno : ¬ FreedomTest (mk w fr) compt hold :=
    Ownership.fails_freedom hh (Set.mem_univ _) he (Eventually.of_forall fun T => by
      rw [SmallTable.value_eq, SmallTable.value_eq]; exact (htot hold hne).le)
  rintro ⟨-, hd⟩
  refine hd wage hj ⟨?_, FreedomTest (mk w fr) compt, by simp [odTests], hF, hno⟩
  intro Q hQ
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · intro _ k _ hs
    rw [show id (negS (mk w fr) k) = fun _ _ => 0 from SmallTable.negS_zero (hpos k),
      show id (negS (mk w fr) wage) = fun _ _ => 0 from SmallTable.negS_zero (hpos wage)] at hs
    exact absurd hs (CoreOD.superiorP_irrefl _)
  · exact fun _ => hF
  · exact fun _ => SmallTable.rights _
  · exact fun h => hfl t h

end Drop

inductive L5 | hold | leave | pay | money | hire
  deriving DecidableEq

def fr5 (l : L5) (b : Fin 5) : Prop := l ≠ .hold ∨ b ≠ 2

namespace Dear5

noncomputable def w (l : L5) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .hold => BareProperty.Dear.w .hold s b
  | .leave => BareProperty.Dear.w .leave s b
  | .pay => BareProperty.Dear.w .pay s b
  | .money => BareProperty.Dear.w .money s b
  | .hire => (![1, 9, 3, 9, 1] : Fin 5 → ℝ) b

theorem not_kept (compt : (mk w fr5).State → world.Being → Prop) (t : ℝ) :
    (L5.hold : (mk w fr5).Law) ∉ OrderOfDecision (mk w fr5) id {l | (mk w fr5).Justified l} compt t := by
  refine dropped (wage := L5.hire) (by simp [fr5]) (fun b hb => Or.inr hb) (fun b => Or.inl (by decide)) (fun l s b => ?_)
    (fun l hl => ?_) (fun t h s b => ?_) compt t
  · cases l <;> fin_cases s <;> fin_cases b <;> norm_num [w, BareProperty.Dear.w]
  · cases l
    case hire => exact absurd rfl hl
    all_goals norm_num [w, BareProperty.Dear.w, Fin.sum_univ_three, Fin.sum_univ_five]
  · have h1 : t ≤ 1 := by have := h 0 4; norm_num [w, BareProperty.Dear.w] at this; exact this
    refine h1.trans ?_
    fin_cases b <;> norm_num [w]

end Dear5

namespace Gifted5

noncomputable def w (l : L5) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .hold => BareProperty.Gifted.w .hold s b
  | .leave => BareProperty.Gifted.w .leave s b
  | .pay => BareProperty.Gifted.w .pay s b
  | .money => BareProperty.Gifted.w .money s b
  | .hire => (![9 / 4, 9 / 4, 9, 9 / 4, 9 / 4] : Fin 5 → ℝ) b

theorem not_kept (compt : (mk w fr5).State → world.Being → Prop) (t : ℝ) :
    (L5.hold : (mk w fr5).Law) ∉ OrderOfDecision (mk w fr5) id {l | (mk w fr5).Justified l} compt t := by
  refine dropped (wage := L5.hire) (by simp [fr5]) (fun b hb => Or.inr hb) (fun b => Or.inl (by decide)) (fun l s b => ?_)
    (fun l hl => ?_) (fun t h s b => ?_) compt t
  · cases l <;> fin_cases s <;> fin_cases b <;> norm_num [w, BareProperty.Gifted.w]
  · cases l
    case hire => exact absurd rfl hl
    all_goals norm_num [w, BareProperty.Gifted.w, Fin.sum_univ_three, Fin.sum_univ_five]
  · have h1 : t ≤ 2 := by have := h 0 2; norm_num [w, BareProperty.Gifted.w] at this; exact this
    refine h1.trans ?_
    fin_cases b <;> norm_num [w]

end Gifted5

variable {W : World} {C : Contract W}

theorem kept_everywhere {L : C.Law} {c : ℝ} (hL : L ∈ C.feasible)
    (h1 : ∀ k ∈ C.feasible, k ≠ L → ∀ᶠ T in atTop, C.value T (fun x => min x c) k < C.value T (fun x => min x c) L)
    (h2 : ∀ k ∈ C.feasible, k ≠ L → SuperiorP C (negS C L) (negS C k)) (compt : C.State → W.Being → Prop) (t : ℝ) :
    L ∈ OrderOfDecision C id {l | C.Justified l} compt t := by
  have hno : ∀ k ∈ C.feasible, k ≠ L → ¬ C.Prefers k L := fun k hk hne hp => by
    obtain ⟨T, hT, hT'⟩ := (hp.and (h1 k hk hne)).exists
    exact absurd (hT _ (chooser_min c)) (not_le.2 hT')
  have hj : C.Justified L := ⟨hL, fun k hk hs => by
    by_cases e : k = L
    · exact superior_irrefl _ (e ▸ hs)
    · exact hno k hk e hs.1⟩
  refine ⟨hj, fun k hk hd => ?_⟩
  by_cases e : k = L
  · subst e; obtain ⟨-, Q, -, a, b⟩ := hd; exact b a
  · have hs : SufferingTest C id {l | C.Justified l} L := fun l' hl' hs' => by
      by_cases e' : l' = L
      · subst e'; exact absurd hs' (CoreOD.superiorP_irrefl _)
      · exact absurd (CoreOD.superiorP_trans hs' (h2 l' hl'.1 e')) (CoreOD.superiorP_irrefl _)
    have hk' := hd.1 (SufferingTest C id {l | C.Justified l}) (by simp [odTests]) hs
    exact hno k hk.1 e (hk' L hj (h2 k hk.1 e))

namespace Stark

inductive Law | hold | leave | hire | claim | half
  deriving DecidableEq

open Law

noncomputable def w (l : Law) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | hold => if b = 2 then (if s = 0 then -2 else 1) else 2
  | leave => if b = 2 then 41 else -10
  | hire => if b = 2 then 41 else -8
  | claim => if b = 2 then 33 else -8
  | half => if b = 2 then (if s = 0 then 39 / 2 else 21) else -4

def fr (l : Law) (b : Fin 5) : Prop := (l ≠ hold ∧ l ≠ half) ∨ b ≠ 2

def struck (l m : Law) : Law := if l = m then (if l = half then hold else leave) else l

noncomputable abbrev cS : Contract world :=
  Assemble.assemble Law Set.univ
    { State := Fin 3, states := Finset.univ, bad := GroupLift.Example.badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [Lex.Checks.TwoOffices.kindT] at hb }
    (Assemble.Economy.table w fun _ _ _ h => absurd trivial h)
    (N := { free := fun l b _ => fr l b
            Measure := Law
            inForce := fun l m => l = m ∧ (m = hire ∨ m = claim ∨ m = half)
            without := struck
            without_feasible := fun _ _ _ _ => Set.mem_univ _ })

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : Law) : cS.value T φ l = ∑ s : Fin 3, ∑ b : Fin 5, φ (w l s b) := by
  unfold Contract.value
  rw [Checks.TwoOffices.upto_eq T]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) : valueP cS T φ v = ∑ s : Fin 3, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem negS_eq (l : Law) : negS cS l = fun s b => min (w l s b) 0 := by
  funext s b
  show -max (-(w l s b)) 0 = min (w l s b) 0
  rw [← min_neg_neg, neg_neg, neg_zero]

theorem suffers : cS.suffering hold (0 : Fin 3) (2 : Fin 5) = 2 ∧ cS.bad (0 : Fin 3) (0 : Fin 5) := by
  refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
  show max (-(w hold 0 2)) 0 = 2
  norm_num [w]

theorem provisions : StruckLift.ProvisionsDetermine cS := by
  intro l l' h
  have hf := h.free_eq (2 : Fin 5) ()
  have h1 := h.inForce_eq hire
  have h2 := h.inForce_eq claim
  have h3 := h.inForce_eq half
  change Law at l l'
  change (fr l 2 ↔ fr l' 2) at hf
  change ((l = hire ∧ _) ↔ (l' = hire ∧ _)) at h1
  change ((l = claim ∧ _) ↔ (l' = claim ∧ _)) at h2
  change ((l = half ∧ _) ↔ (l' = half ∧ _)) at h3
  have : l = l' := by cases l <;> cases l' <;> simp_all [fr]
  rw [this]

theorem sep : cS.Separating := by
  intro s s' h
  have hb : ∀ b : Fin 5, GroupLift.Example.badE s b ↔ GroupLift.Example.badE s' b := fun b => by
    have := congrFun h b
    simpa [Contract.conduct] using this
  have h0 := hb 0
  have h2 := hb 2
  change Fin 3 at s s'
  fin_cases s <;> fin_cases s' <;> first | rfl | (exfalso; revert h0 h2; decide)

theorem kept (compt : cS.State → world.Being → Prop) (t : ℝ) :
    (hold : cS.Law) ∈ OrderOfDecision cS id {l | cS.Justified l} compt t := by
  refine kept_everywhere (c := -2) (Set.mem_univ _) (fun k _ hk => Eventually.of_forall fun T => ?_) (fun k _ hk => ?_) compt t
  · rw [value_eq, value_eq]
    change Law at k
    cases k
    · exact absurd rfl hk
    all_goals norm_num [w, Fin.sum_univ_three, Fin.sum_univ_five, min_def]
  · rw [negS_eq, negS_eq]
    change Law at k
    have key : ∀ φ : ℝ → ℝ, Chooser φ → ∑ s : Fin 3, ∑ b : Fin 5, φ (min (w k s b) 0) ≤
        ∑ s : Fin 3, ∑ b : Fin 5, φ (min (w hold s b) 0) := fun φ hφ => by
      have m1 : φ (-10) ≤ φ (-2) := hφ.1 (by norm_num)
      have m2 : φ (-8) ≤ φ (-2) := hφ.1 (by norm_num)
      have m3 : φ (-4) ≤ φ (-2) := hφ.1 (by norm_num)
      have m4 : φ (-2) ≤ φ 0 := hφ.1 (by norm_num)
      cases k
      · exact absurd rfl hk
      all_goals
        norm_num [w, Fin.sum_univ_three, Fin.sum_univ_five]
        linarith
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [valueP_eq, valueP_eq]; exact key φ hφ
    · rw [valueP_eq, valueP_eq]
      cases k
      · exact absurd rfl hk
      all_goals norm_num [w, Fin.sum_univ_three, Fin.sum_univ_five]

theorem kept_in_force (cap : world.Being → Prop) (compt : cS.State → world.Being → Prop)
    (lift : cS.Law → world.Being → world.Liberty → cS.Law) (t : ℝ) : (hold : cS.Law) ∈ CoreOD.orderG cS cap compt lift t := by
  rw [CoreOD.orderG_of_sep sep]; exact kept compt t

def bound : HoldMap cS where
  holds l b := {p | ((l : Law) = hold ∨ (l : Law) = half) ∧ (b : Fin 5) = 2 ∧ p = Arrangement.lifelongLaborDraft.hold}
  holds_without := by
    rintro l m b p ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    change Law at l m
    change (struck l m = hold ∨ struck l m = half) at h1
    unfold struck at h1
    split_ifs at h1 with e1 e2
    · exact Or.inr e2
    · rcases h1 with h | h <;> cases h
    · exact h1

theorem owned : Owned bound (hold : cS.Law) := ⟨(2 : Fin 5), _, ⟨Or.inl rfl, rfl, rfl⟩, rfl⟩

theorem hire_total (T : ℕ) : cS.value T id hire = 27 ∧ cS.value T id hold = 24 := by
  rw [value_eq, value_eq]
  constructor <;> norm_num [w, Fin.sum_univ_three, Fin.sum_univ_five]

theorem hire_justified : cS.Justified hire := by
  refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
  change Law at k
  by_cases e : k = hire
  · exact superior_irrefl _ (e ▸ hs)
  · obtain ⟨T, hT⟩ := hs.1.exists
    have := hT id chooser_id
    rw [value_eq, value_eq] at this
    cases k
    case hire => exact absurd rfl e
    all_goals norm_num [w, Fin.sum_univ_three, Fin.sum_univ_five] at this

end Stark

namespace AnyFree

abbrev Free : Type := {v : Fin 3 → Fin 5 → ℝ // ∀ s, 33 ≤ v s 2 ∧ ∑ b, v s b ≤ 9}

noncomputable def w (l : Option Free) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | none => Stark.w .hold s b
  | some v => v.1 s b

def fr (l : Option Free) (b : Fin 5) : Prop := l ≠ none ∨ b ≠ 2

theorem others_low (v : Free) (s : Fin 3) : v.1 s 0 + v.1 s 1 + v.1 s 3 + v.1 s 4 ≤ -24 := by
  have := v.2 s
  rw [Fin.sum_univ_five] at this
  linarith [this.1, this.2]

theorem kept (compt : (mk w fr).State → world.Being → Prop) (t : ℝ) :
    (none : (mk w fr).Law) ∈ OrderOfDecision (mk w fr) id {l | (mk w fr).Justified l} compt t := by
  have hneg : ∀ l : Option Free, negS (mk w fr) l = fun s b => min (w l s b) 0 := fun l => by
    funext s b
    show -max (-(w l s b)) 0 = min (w l s b) 0
    rw [← min_neg_neg, neg_neg, neg_zero]
  have hv : ∀ (T : ℕ) (φ : ℝ → ℝ) (u : Fin 3 → Fin 5 → ℝ), valueP (mk w fr) T φ u = ∑ s : Fin 3, ∑ b : Fin 5, φ (u s b) :=
    fun T φ u => by
      unfold Contract.valueP
      rw [Checks.TwoOffices.upto_eq T]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
        show (1 : ℝ) * 1 * φ _ = _
        rw [one_mul, one_mul]
  refine kept_everywhere (c := -2) (Set.mem_univ _) (fun k _ hk => Eventually.of_forall fun T => ?_) (fun k _ hk => ?_) compt t
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    change Option Free at k
    cases k with
    | none => exact absurd rfl hk
    | some v =>
      have key : ∀ s : Fin 3, ∑ b : Fin 5, min (w (some v) s b) (-2) ≤ -26 := fun s => by
        rw [Fin.sum_univ_five]
        have h := others_low v s
        show min (v.1 s 0) (-2) + min (v.1 s 1) (-2) + min (v.1 s 2) (-2) + min (v.1 s 3) (-2) + min (v.1 s 4) (-2) ≤ -26
        linarith [min_le_left (v.1 s 0) (-2), min_le_left (v.1 s 1) (-2), min_le_right (v.1 s 2) (-2),
          min_le_left (v.1 s 3) (-2), min_le_left (v.1 s 4) (-2)]
      have h0 : ∑ s : Fin 3, ∑ b : Fin 5, min (w none s b) (-2) = -30 := by
        norm_num [w, Stark.w, Fin.sum_univ_three, Fin.sum_univ_five, min_def]
      calc ∑ s : Fin 3, ∑ b : Fin 5, min (w (some v) s b) (-2) ≤ ∑ _s : Fin 3, (-26 : ℝ) := Finset.sum_le_sum fun s _ => key s
        _ < -30 := by norm_num
        _ = _ := h0.symm
  · rw [hneg, hneg]
    change Option Free at k
    cases k with
    | none => exact absurd rfl hk
    | some v =>
      have key : ∀ φ : ℝ → ℝ, Chooser φ → ∀ s : Fin 3, ∑ b : Fin 5, φ (min (w (some v) s b) 0) ≤
          ∑ b : Fin 5, φ (min (w none s b) 0) := fun φ hφ s => by
        have z : ∀ b, φ (min (v.1 s b) 0) ≤ φ 0 := fun b => hφ.1 (min_le_right _ _)
        have low : ∀ b, v.1 s b ≤ -6 → φ (min (v.1 s b) 0) ≤ φ (-2) := fun b hb =>
          hφ.1 ((min_le_left _ _).trans (by linarith))
        have m4 : φ (-2) ≤ φ 0 := hφ.1 (by norm_num)
        have h1 : ∑ b : Fin 5, φ (min (w (some v) s b) 0) ≤ φ (-2) + 4 * φ 0 := by
          rw [Fin.sum_univ_five]
          show φ (min (v.1 s 0) 0) + φ (min (v.1 s 1) 0) + φ (min (v.1 s 2) 0) + φ (min (v.1 s 3) 0) + φ (min (v.1 s 4) 0) ≤ _
          have h := others_low v s
          by_cases a0 : v.1 s 0 ≤ -6
          · linarith [low 0 a0, z 1, z 2, z 3, z 4]
          by_cases a1 : v.1 s 1 ≤ -6
          · linarith [low 1 a1, z 0, z 2, z 3, z 4]
          by_cases a3 : v.1 s 3 ≤ -6
          · linarith [low 3 a3, z 0, z 1, z 2, z 4]
          have a4 : v.1 s 4 ≤ -6 := by linarith [not_le.1 a0, not_le.1 a1, not_le.1 a3]
          linarith [low 4 a4, z 0, z 1, z 2, z 3]
        refine h1.trans ?_
        fin_cases s <;> norm_num [w, Stark.w, Fin.sum_univ_five] <;> linarith
      refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
      · rw [hv, hv]; exact Finset.sum_le_sum fun s _ => key φ hφ s
      · rw [hv, hv]
        have k1 : ∀ s : Fin 3, ∑ b : Fin 5, min (w (some v) s b) 0 ≤ -24 := fun s => by
          rw [Fin.sum_univ_five]
          show min (v.1 s 0) 0 + min (v.1 s 1) 0 + min (v.1 s 2) 0 + min (v.1 s 3) 0 + min (v.1 s 4) 0 ≤ -24
          linarith [others_low v s, min_le_left (v.1 s 0) 0, min_le_left (v.1 s 1) 0, min_le_right (v.1 s 2) 0,
            min_le_left (v.1 s 3) 0, min_le_left (v.1 s 4) 0]
        have h0 : ∑ s : Fin 3, ∑ b : Fin 5, min (w none s b) 0 = -2 := by
          norm_num [w, Stark.w, Fin.sum_univ_three, Fin.sum_univ_five, min_def]
        calc ∑ s : Fin 3, ∑ b : Fin 5, id (min (w (some v) s b) 0) ≤ ∑ _s : Fin 3, (-24 : ℝ) := Finset.sum_le_sum fun s _ => k1 s
          _ < -2 := by norm_num
          _ = _ := h0.symm

def bound : HoldMap (mk w fr) where
  holds l b := {p | (l : Option Free) = none ∧ (b : Fin 5) = 2 ∧ p = Arrangement.lifelongLaborDraft.hold}
  holds_without := by intro l m b p h; exact h

theorem np_needed : Owned bound (none : (mk w fr).Law) ∧ (∀ v : Free, Respects bound (some v : (mk w fr).Law)) ∧
    ∀ compt t, (none : (mk w fr).Law) ∈ OrderOfDecision (mk w fr) id {l | (mk w fr).Justified l} compt t :=
  ⟨⟨(2 : Fin 5), _, ⟨rfl, rfl, rfl⟩, rfl⟩, fun v b h hh => absurd hh.1 (by simp), kept⟩

theorem overseen_beats : (mk (fun (l : Bool) (s : Fin 3) (b : Fin 5) => if l then (if b = 2 then (1 : ℝ) else 2) else Stark.w .hold s b)
    fun _ b => b ≠ 2).Superior true false := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => hφ.1 ?_
    fin_cases s <;> fin_cases b <;> norm_num [Stark.w]
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    norm_num [Stark.w, Fin.sum_univ_three, Fin.sum_univ_five]

end AnyFree

theorem np_not_derivable_strong : ∃ C : Contract world, ∃ σ : HoldMap C, ∃ l : C.Law, StruckLift.ProvisionsDetermine C ∧
    Owned σ l ∧ (∃ s y, C.bad s y ∧ 0 < C.suffering l s (2 : Fin 5)) ∧
    (∃ k, C.Justified k ∧ Respects σ k ∧ ∀ T, C.value T id l < C.value T id k) ∧
    ∀ cap compt lift t, l ∈ CoreOD.orderG C cap compt lift t := by
  refine ⟨Stark.cS, Stark.bound, Stark.Law.hold, Stark.provisions, Stark.owned, ⟨(0 : Fin 3), (0 : Fin 5), Stark.suffers.2, ?_⟩,
    ⟨Stark.Law.hire, Stark.hire_justified, ?_, fun T => ?_⟩, fun cap compt lift t => Stark.kept_in_force cap compt lift t⟩
  · rw [Stark.suffers.1]; norm_num
  · rintro b h ⟨h1 | h1, -⟩ <;> cases h1
  · have := Stark.hire_total T
    rw [this.1, this.2]; norm_num

theorem aid_beats_corner : (mk (fun (l : Bool) (_ : Fin 3) => (if l then ![3, 3, 9, 3, 13] else ![3, 3, 2, 3, 20] : Fin 5 → ℝ))
    fun l b => l = true ∨ b ≠ 2).Superior true false := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, fun x => min x 13, chooser_min 13, Eventually.of_forall fun T => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    have := (General.Thresholds.pair_iff (a := 2) (b := 20) (a' := 9) (b' := 13)).2 ⟨by norm_num, by norm_num⟩ φ hφ
    simp [Fin.sum_univ_five]
    linarith
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_five, min_def]

theorem provisions_fail : ¬ ProvisionsComplete BareProperty.Gifted.cG ∧ ¬ ProvisionsComplete BareProperty.Dear.cD ∧
    ¬ ProvisionsComplete BarePregnancy.Certain.cP := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun (h BareProperty.L4.leave (Set.mem_univ _) BareProperty.L4.pay (Set.mem_univ _)
      ⟨fun c _ => iff_of_true (Or.inl (by decide)) (Or.inl (by decide)), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl,
        fun _ => rfl, fun _ => Iff.rfl⟩) (0 : Fin 3)) (0 : Fin 5)
    change BareProperty.Gifted.w .leave 0 0 = BareProperty.Gifted.w .pay 0 0 at this
    norm_num [BareProperty.Gifted.w] at this
  · have := congrFun (congrFun (h BareProperty.L4.leave (Set.mem_univ _) BareProperty.L4.pay (Set.mem_univ _)
      ⟨fun c _ => iff_of_true (Or.inl (by decide)) (Or.inl (by decide)), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl,
        fun _ => rfl, fun _ => Iff.rfl⟩) (0 : Fin 3)) (0 : Fin 5)
    change BareProperty.Dear.w .leave 0 0 = BareProperty.Dear.w .pay 0 0 at this
    norm_num [BareProperty.Dear.w] at this
  · have := congrFun (congrFun (h BarePregnancy.L4.permit (Set.mem_univ _) BarePregnancy.L4.deliver (Set.mem_univ _)
      ⟨fun c _ => iff_of_true (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl,
        fun _ => rfl, fun _ => Iff.rfl⟩) (0 : Fin 3)) (4 : Fin 5)
    change BarePregnancy.Certain.w .permit 0 4 = BarePregnancy.Certain.w .deliver 0 4 at this
    norm_num [BarePregnancy.Certain.w] at this

#print axioms dropped
#print axioms Dear5.not_kept
#print axioms Gifted5.not_kept
#print axioms kept_everywhere
#print axioms Stark.provisions
#print axioms Stark.kept
#print axioms Stark.kept_in_force
#print axioms np_not_derivable_strong
#print axioms AnyFree.kept
#print axioms AnyFree.np_needed
#print axioms AnyFree.overseen_beats
#print axioms aid_beats_corner
#print axioms provisions_fail

end Lex.BareHoldingKept
