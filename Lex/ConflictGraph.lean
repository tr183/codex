import Lex.Division
import Lex.Basic

open Finset

namespace Lex
namespace ConflictGraph

open Division

variable {ι α κ : Type*}

def Ext (P : Set (ι → α)) (S : Finset ι) (x : ι → α) : Prop := ∃ y ∈ P, ∀ i ∈ S, y i = x i

def MinConflict [DecidableEq ι] (P : Set (ι → α)) (S : Finset ι) (x : ι → α) : Prop :=
  ¬ Ext P S x ∧ ∀ i ∈ S, Ext P (S.erase i) x

def Adj [DecidableEq ι] (P : Set (ι → α)) (i j : ι) : Prop :=
  ∃ S x, MinConflict P S x ∧ i ∈ S ∧ j ∈ S

def comp [DecidableEq ι] (P : Set (ι → α)) (i : ι) : Set ι := {j | Relation.EqvGen (Adj P) i j}

variable [DecidableEq ι]

set_option linter.unusedSectionVars false

theorem ext_mono {P : Set (ι → α)} {S T : Finset ι} {x : ι → α} (hST : S ⊆ T) (h : Ext P T x) : Ext P S x :=
  let ⟨y, hy, hyx⟩ := h
  ⟨y, hy, fun i hi => hyx i (hST hi)⟩

theorem exists_minConflict {P : Set (ι → α)} {x : ι → α} :
    ∀ S : Finset ι, ¬ Ext P S x → ∃ T ⊆ S, MinConflict P T x := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases h : ∀ i ∈ S, Ext P (S.erase i) x
    · exact ⟨S, subset_rfl, hS, h⟩
    · push Not at h
      obtain ⟨i, hi, hni⟩ := h
      obtain ⟨T, hT, hm⟩ := ih (S.erase i) (Finset.erase_ssubset hi) hni
      exact ⟨T, hT.trans (Finset.erase_subset i S), hm⟩

theorem comp_eq_of_eqvGen {P : Set (ι → α)} {i j : ι} (h : Relation.EqvGen (Adj P) i j) : comp P j = comp P i := by
  ext n
  constructor
  · intro hn; exact Relation.EqvGen.trans _ _ _ h hn
  · intro hn; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hn

theorem components_valid [Fintype ι] {P : Set (ι → α)} (hP : P.Nonempty) : Valid P (comp P) := by
  intro x hx
  by_contra hxP
  have hnot : ¬ Ext P Finset.univ x := by
    rintro ⟨y, hy, hyx⟩
    exact hxP ((funext fun i => hyx i (Finset.mem_univ i)) ▸ hy)
  obtain ⟨T, -, hTn, hTm⟩ := exists_minConflict Finset.univ hnot

  obtain ⟨i₀, hi₀⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨p, hp⟩ := hP
    exact hTn ⟨p, hp, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  obtain ⟨y, hy, hyx⟩ := hx (comp P i₀)
  refine hTn ⟨y, hy, fun j hj => hyx j ?_⟩
  exact comp_eq_of_eqvGen (Relation.EqvGen.rel _ _ ⟨T, x, ⟨hTn, hTm⟩, hi₀, hj⟩)

theorem valid_adj {P : Set (ι → α)} {blk : ι → κ} (hv : Valid P blk) {i j : ι} (h : Adj P i j) :
    blk i = blk j := by
  classical
  obtain ⟨S, x, ⟨hn, hm⟩, hi, hj⟩ := h
  by_contra hij

  let m : κ → ι := fun k => if blk i = k then j else i
  have hm_out : ∀ k, blk (m k) ≠ k := by
    intro k
    by_cases hk : blk i = k
    · simp only [m, hk, ↓reduceIte]; intro e; exact hij (hk.trans e.symm)
    · simp only [m, hk, ↓reduceIte]; exact hk
  have hmS : ∀ k, m k ∈ S := by
    intro k; by_cases hk : blk i = k <;> simp [m, hk, hi, hj]
  choose y hyP hyx using fun k => hm (m k) (hmS k)
  let z : ι → α := fun n => y (blk n) n
  have hz : z ∈ P := hv z fun k => ⟨y k, hyP k, fun n hn => by simp only [z, hn]⟩
  refine hn ⟨z, hz, fun s hs => ?_⟩
  have hs' : s ∈ S.erase (m (blk s)) := Finset.mem_erase.2 ⟨fun e => hm_out (blk s) (e ▸ rfl), hs⟩
  exact hyx (blk s) s hs'

theorem valid_refines_components {P : Set (ι → α)} {blk : ι → κ} (hv : Valid P blk) {i j : ι}
    (h : Relation.EqvGen (Adj P) i j) : blk i = blk j := by
  induction h with
  | rel a b hab => exact valid_adj hv hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem finest_exists [Fintype ι] {P : Set (ι → α)} (hP : P.Nonempty) :
    Valid P (comp P) ∧ ∀ {β : Type*} (c : ι → β), Valid P c → ∀ i j, comp P i = comp P j → c i = c j :=
  ⟨components_valid hP, fun _ hc i j h =>
    valid_refines_components hc (show j ∈ comp P i from h ▸ Relation.EqvGen.refl j)⟩

theorem valid_iff_adj [Fintype ι] {P : Set (ι → α)} (hP : P.Nonempty) (blk : ι → κ) :
    Valid P blk ↔ ∀ i j, Adj P i j → blk i = blk j := by
  refine ⟨fun hv i j h => valid_adj hv h, fun hadj x hx => ?_⟩
  have hcomp : ∀ i j, Relation.EqvGen (Adj P) i j → blk i = blk j := by
    intro i j h
    induction h with
    | rel a b hab => exact hadj a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine components_valid hP x fun K => ?_
  by_cases hK : ∃ i, comp P i = K
  · obtain ⟨i, rfl⟩ := hK
    obtain ⟨y, hy, hyx⟩ := hx (blk i)
    refine ⟨y, hy, fun n hn => hyx n ?_⟩
    have : Relation.EqvGen (Adj P) i n := by
      have : n ∈ comp P n := Relation.EqvGen.refl n
      rw [hn] at this
      exact this
    exact (hcomp i n this).symm
  · obtain ⟨p, hp⟩ := hP
    exact ⟨p, hp, fun n hn => absurd ⟨n, hn⟩ hK⟩

theorem valid_of_subsingleton {P : Set (ι → α)} {p : ι → α} (hP : P = {p}) (blk : ι → κ) : Valid P blk := by
  intro x hx
  subst hP
  have : x = p := funext fun i => by
    obtain ⟨y, hy, hyx⟩ := hx (blk i)
    rw [Set.mem_singleton_iff] at hy
    rw [← hyx i rfl, hy]
  exact this ▸ rfl

end ConflictGraph

namespace TaskTies

variable {Φ : Type*} (ok : Φ → Prop)

def Pos (f : Φ → ℝ) : Prop := (∀ φ, ok φ → 0 ≤ f φ) ∧ ∃ φ, ok φ ∧ 0 < f φ

def Tie (d : Φ → ℝ) : Prop := ¬ Pos ok d ∧ ¬ Pos ok (fun φ => - d φ)

variable {ok}

theorem Pos.add {f g : Φ → ℝ} (hf : Pos ok f) (hg : Pos ok g) : Pos ok (fun φ => f φ + g φ) := by
  obtain ⟨hf0, φ, hφ, hfφ⟩ := hf
  exact ⟨fun ψ hψ => add_nonneg (hf0 ψ hψ) (hg.1 ψ hψ), φ, hφ, by linarith [hg.1 φ hφ]⟩

theorem Pos.half {f : Φ → ℝ} (hf : Pos ok (fun φ => f φ + f φ)) : Pos ok f := by
  obtain ⟨h0, φ, hφ, h1⟩ := hf
  exact ⟨fun ψ hψ => by linarith [h0 ψ hψ], φ, hφ, by linarith⟩

theorem not_pos_zero : ¬ Pos ok (fun _ : Φ => (0 : ℝ)) := fun ⟨_, _, _, h⟩ => lt_irrefl 0 h

theorem Pos.congr {f g : Φ → ℝ} (h : ∀ φ, f φ = g φ) (hf : Pos ok f) : Pos ok g := by
  have : f = g := funext h
  exact this ▸ hf

variable (ok) (d₁ d₂ : Φ → ℝ)

def val (x : Fin 2 → Bool) (φ : Φ) : ℝ := (if x 0 then d₁ φ else 0) + (if x 1 then d₂ φ else 0)

def Beats (y x : Fin 2 → Bool) : Prop := Pos ok (fun φ => val d₁ d₂ y φ - val d₁ d₂ x φ)

def Perm : Set (Fin 2 → Bool) := {x | ∀ y, ¬ Beats ok d₁ d₂ y x}

def flipGain (b : Bool) (d : Φ → ℝ) (φ : Φ) : ℝ := if b then - d φ else d φ

theorem eta (x : Fin 2 → Bool) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

variable {ok d₁ d₂}

theorem val_sub (x y : Fin 2 → Bool) (φ : Φ) :
    val d₁ d₂ y φ - val d₁ d₂ x φ =
      (if y 0 = x 0 then 0 else flipGain (x 0) d₁ φ) + (if y 1 = x 1 then 0 else flipGain (x 1) d₂ φ) := by
  unfold val flipGain
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp <;> ring

theorem pos_flip_of_tie {d : Φ → ℝ} (h : Tie ok d) (b : Bool) : ¬ Pos ok (flipGain b d) := by
  cases b
  · exact h.1
  · exact h.2

theorem mem_perm_iff (h₁ : Tie ok d₁) (h₂ : Tie ok d₂) (x : Fin 2 → Bool) :
    x ∈ Perm ok d₁ d₂ ↔ ¬ Pos ok (fun φ => flipGain (x 0) d₁ φ + flipGain (x 1) d₂ φ) := by
  constructor
  · intro hx hp
    refine hx (fun i => !(x i)) (Pos.congr (fun φ => ?_) hp)
    rw [val_sub]; cases x 0 <;> cases x 1 <;> simp
  · intro hn y hy
    unfold Beats at hy
    have hy' := Pos.congr (fun φ => val_sub x y φ) hy
    by_cases e0 : y 0 = x 0 <;> by_cases e1 : y 1 = x 1 <;> simp only [e0, e1, ite_true, ite_false] at hy'
    · exact not_pos_zero (Pos.congr (fun φ => by ring) hy')
    · exact pos_flip_of_tie h₂ (x 1) (Pos.congr (fun φ => by ring) hy')
    · exact pos_flip_of_tie h₁ (x 0) (Pos.congr (fun φ => by ring) hy')
    · exact hn hy'

theorem tied_projections (h₁ : Tie ok d₁) (h₂ : Tie ok d₂) (i : Fin 2) (b : Bool) :
    ∃ x ∈ Perm ok d₁ d₂, x i = b := by

  by_contra hno
  push Not at hno
  fin_cases i
  · have hA := (not_not.1 ((mem_perm_iff h₁ h₂ ![b, true]).not.1 fun h => hno _ h rfl))
    have hB := (not_not.1 ((mem_perm_iff h₁ h₂ ![b, false]).not.1 fun h => hno _ h rfl))
    refine pos_flip_of_tie h₁ b (Pos.half (f := flipGain b d₁) (Pos.congr (fun φ => ?_) (Pos.add hA hB)))
    cases b <;> simp [flipGain] <;> ring
  · have hA := (not_not.1 ((mem_perm_iff h₁ h₂ ![true, b]).not.1 fun h => hno _ h rfl))
    have hB := (not_not.1 ((mem_perm_iff h₁ h₂ ![false, b]).not.1 fun h => hno _ h rfl))
    refine pos_flip_of_tie h₂ b (Pos.half (f := flipGain b d₂) (Pos.congr (fun φ => ?_) (Pos.add hA hB)))
    cases b <;> simp [flipGain] <;> ring

theorem separate_valid_iff (h₁ : Tie ok d₁) (h₂ : Tie ok d₂) :
    Division.Valid (Perm ok d₁ d₂) (id : Fin 2 → Fin 2) ↔
      ∀ x : Fin 2 → Bool, ¬ Pos ok (fun φ => flipGain (x 0) d₁ φ + flipGain (x 1) d₂ φ) := by
  constructor
  · intro hv x
    refine (mem_perm_iff h₁ h₂ x).1 (hv x fun k => ?_)
    obtain ⟨y, hy, hyk⟩ := tied_projections h₁ h₂ k (x k)
    exact ⟨y, hy, fun i hi => by simp only [id] at hi; subst hi; exact hyk⟩
  · intro h x _
    exact (mem_perm_iff h₁ h₂ x).2 (h x)

namespace Witness

def u (x : Fin 2 → Bool) : Fin 4 → ℝ :=
  ![if x 0 then 4 else 1, if x 0 then 0 else 1, if x 1 then 3 else 1, if x 1 then 0 else 1]

def e₁ (φ : ℝ → ℝ) : ℝ := φ 4 + φ 0 - 2 * φ 1

def e₂ (φ : ℝ → ℝ) : ℝ := φ 3 + φ 0 - 2 * φ 1

theorem worth_eq (φ : ℝ → ℝ) (x : Fin 2 → Bool) :
    ∑ b : Fin 4, φ (u x b) = 4 * φ 1 + val e₁ e₂ x φ := by
  rw [Fin.sum_univ_four]
  unfold u val e₁ e₂
  cases x 0 <;> cases x 1 <;> simp <;> ring

theorem tie₁ : Tie Chooser e₁ := by
  refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
  · have := h (fun t => min t 1) (chooser_min 1); norm_num [e₁] at this
  · have := h id chooser_id; norm_num [e₁] at this

theorem tie₂ : Tie Chooser e₂ := by
  refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
  · have := h (fun t => min t 1) (chooser_min 1); norm_num [e₂] at this
  · have := h id chooser_id; norm_num [e₂] at this

theorem cross_settled : Beats Chooser e₁ e₂ ![true, false] ![false, true] := by
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have : φ 3 ≤ φ 4 := hφ.1 (by norm_num)
    simp [val, e₁, e₂]; linarith
  · simp [val, e₁, e₂]; norm_num

theorem not_separate : ¬ Division.Valid (Perm Chooser e₁ e₂) (id : Fin 2 → Fin 2) := by
  intro hv
  have h := (separate_valid_iff tie₁ tie₂).1 hv ![false, true]
  apply h
  refine Pos.congr (fun φ => ?_) cross_settled
  simp [val, flipGain]; ring

theorem perm_witness (x : Fin 2 → Bool) : x ∈ Perm Chooser e₁ e₂ ↔ x ≠ ![false, true] := by
  rw [mem_perm_iff tie₁ tie₂]
  rw [eta x]
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, flipGain, ne_eq, Bool.false_eq_true, ↓reduceIte]
  ·
    refine ⟨fun _ => by decide, fun _ ⟨h, _⟩ => ?_⟩
    have := h (fun t => min t 1) (chooser_min 1); norm_num [e₁, e₂] at this
  · refine ⟨fun h => absurd ?_ h, fun h => absurd trivial h⟩
    refine ⟨fun φ hφ => ?_, id, chooser_id, by norm_num [e₁, e₂]⟩
    have : φ 3 ≤ φ 4 := hφ.1 (by norm_num)
    simp only [e₁, e₂]; linarith
  · refine ⟨fun _ => by decide, fun _ ⟨h, _⟩ => ?_⟩
    have := h id chooser_id; norm_num [e₁, e₂] at this
  · refine ⟨fun _ => by decide, fun _ ⟨h, _⟩ => ?_⟩
    have := h id chooser_id; norm_num [e₁, e₂] at this

end Witness

end TaskTies
end Lex
