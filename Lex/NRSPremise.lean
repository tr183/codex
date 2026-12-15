import Lex.ChooserFacts

open Finset

namespace Lex.NRSPremise

def val (φ : ℝ → ℝ) {ι : Type*} (S : Finset ι) (w X : ι → ℝ) : ℝ := ∑ i ∈ S, w i * φ (X i)

def UnanF (F : (ℝ → ℝ) → Prop) {ι : Type*} (S : Finset ι) (w X Y : ι → ℝ) : Prop :=
  ∀ φ, F φ → val φ S w Y ≤ val φ S w X

def SupF (F : (ℝ → ℝ) → Prop) {ι : Type*} (S : Finset ι) (w X Y : ι → ℝ) : Prop :=
  UnanF F S w X Y ∧ ∃ φ, F φ ∧ val φ S w Y < val φ S w X

section Link

variable {B : Type*} (Tenable : (B → ℝ → ℝ) → Prop)

def Admitted (φ : ℝ → ℝ) : Prop := ∃ m, Tenable m ∧ ∃ b, m b = φ

def PremiseF : Prop := ∀ m, Tenable m → ∀ b, Chooser (m b)

theorem premiseF_iff : PremiseF Tenable ↔ ∀ φ, Admitted Tenable φ → Chooser φ := by
  constructor
  · rintro hF φ ⟨m, hm, b, rfl⟩
    exact hF m hm b
  · intro h m hm b
    exact h _ ⟨m, hm, b, rfl⟩

theorem unan_of_premiseF (hF : PremiseF Tenable) {ι : Type*} {S : Finset ι} {w X Y : ι → ℝ}
    (h : UnanF Chooser S w X Y) : UnanF (Admitted Tenable) S w X Y :=
  fun φ hφ => h φ ((premiseF_iff Tenable).1 hF φ hφ)

theorem sup_iff_of_full (hF : PremiseF Tenable) (hfull : ∀ φ, Chooser φ → Admitted Tenable φ) {ι : Type*}
    {S : Finset ι} {w X Y : ι → ℝ} : SupF (Admitted Tenable) S w X Y ↔ SupF Chooser S w X Y := by
  have e : ∀ φ, Admitted Tenable φ ↔ Chooser φ := fun φ => ⟨(premiseF_iff Tenable).1 hF φ, hfull φ⟩
  simp only [SupF, UnanF, e]

theorem not_premiseF_of_seeker {m : B → ℝ → ℝ} (hm : Tenable m) {b : B} (hb : ¬ Chooser (m b)) :
    ¬ PremiseF Tenable :=
  fun hF => hb (hF m hm b)

end Link

noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

def sure : Fin 2 → ℝ := fun _ => 0

def spread : Fin 2 → ℝ := ![-1, 1]

theorem val_sure (φ : ℝ → ℝ) : val φ univ half sure = φ 0 := by
  simp only [val, half, sure, Fin.sum_univ_two]; ring

theorem val_spread (φ : ℝ → ℝ) : val φ univ half spread = (φ (-1) + φ 1) / 2 := by
  simp only [val, half, spread, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem sup_chooser_spread : SupF Chooser univ half sure spread := by
  refine ⟨fun φ hφ => ?_, fun x => min x 0, chooser_min 0, ?_⟩
  · rw [val_sure, val_spread]
    have := Chooser.jensen2 hφ (p := 1 / 2) (a := -1) (b := 1) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  · rw [val_sure, val_spread]; norm_num

theorem strict_not_of_premiseF :
    let T : (Unit → ℝ → ℝ) → Prop := fun m => m = fun _ => id
    PremiseF T ∧ SupF Chooser univ half sure spread ∧ ¬ SupF (Admitted T) univ half sure spread := by
  intro T
  refine ⟨?_, sup_chooser_spread, ?_⟩
  · rintro m rfl b; exact chooser_id
  · rintro ⟨-, φ, ⟨m, hm, b, rfl⟩, hlt⟩
    simp only [T] at hm
    subst hm
    rw [val_sure, val_spread] at hlt
    norm_num at hlt

theorem spread_unan_fails {B : Type*} {Tenable : (B → ℝ → ℝ) → Prop} {m : B → ℝ → ℝ} (hm : Tenable m) {b : B}
    (hb : m b = fun x => max x 0) : ¬ UnanF (Admitted Tenable) univ half sure spread := by
  intro h
  have := h _ ⟨m, hm, b, hb⟩
  rw [val_sure, val_spread] at this
  norm_num at this

theorem max_not_chooser : ¬ Chooser fun x : ℝ => max x 0 := by
  intro h
  have := Chooser.jensen2 h (p := 1 / 2) (a := -1) (b := 1) (by norm_num) (by norm_num)
  norm_num at this

noncomputable def surv (R x : ℝ) : ℝ := if R ≤ x then 1 else 0

theorem budget_rule {R μ d : ℝ} (hμ : μ < R) (hd : R ≤ μ + d) :
    surv R μ < (surv R (μ - d) + surv R (μ + d)) / 2 := by
  have h1 : ¬ R ≤ μ := not_le.2 hμ
  have h3 : R ≤ μ + d := hd
  simp only [surv, h1, h3, ite_false, ite_true]
  split_ifs <;> norm_num

theorem budget_rule_neutral {R μ d : ℝ} (hμ : μ < R) (hd : R ≤ μ + d) :
    Chooser id ∧ id (surv R μ) < (id (surv R (μ - d)) + id (surv R (μ + d))) / 2 :=
  ⟨chooser_id, budget_rule hμ hd⟩

end Lex.NRSPremise
