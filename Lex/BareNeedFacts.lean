import Lex.BareStepOneMore

namespace Lex.BareNeedFacts

open Finset Contract BareStepOne BareStepOneMore
open Lex.Checks.TwoOffices (world)

variable {W : World} {C : Contract W} {a b : C.Law} {H : Type} [Preorder H]

structure OwnNeed (need : W.Being → ℝ) (F : W.Being → H → ℝ → ℝ) : Prop where
  goods : ∀ c h, Antitone (F c h)
  hurt : ∀ c y, Monotone fun h => F c h y
  enough : ∀ c h x y, need c ≤ x → need c ≤ y → F c h x = F c h y

variable {need : W.Being → ℝ} {F : W.Being → H → ℝ → ℝ} {g : C.Law → C.State → W.Being → ℝ}
  {harm : C.Law → C.State → W.Being → H}

theorem own_of_deprivation {d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ} (hD : Step1Goods.Deprivation C g d σ θ) :
    OwnNeed (W := W) (H := ℝ) (fun _ => θ) (fun _ h y => h + σ y) ∧
      ∀ l s x, C.suffering l s x = d l s x + σ (g l s x) :=
  ⟨⟨fun _ _ _ _ h => add_le_add le_rfl (hD.anti h), fun _ _ _ _ h => add_le_add h le_rfl,
    fun _ _ _ _ hx hy => by rw [hD.zero _ hx, hD.zero _ hy]⟩, hD.split⟩

theorem nobody_more (hN : OwnNeed need F) (ha : ∀ s x, C.suffering a s x = F x (harm a s x) (g a s x))
    (hb : ∀ s x, C.suffering b s x = F x (harm b s x) (g b s x))
    (hh : ∀ s x, harm a s x ≤ harm b s x) (hg : ∀ s x, g a s x < g b s x → need x ≤ g a s x) (s : C.State) (x : W.Being) :
    C.suffering a s x ≤ C.suffering b s x := by
  rw [ha, hb]
  refine le_trans ?_ (hN.hurt x (g b s x) (hh s x))
  rcases lt_or_ge (g a s x) (g b s x) with h | h
  · exact (hN.enough x _ _ _ (hg s x h) ((hg s x h).trans h.le)).le
  · exact hN.goods x _ h

theorem spares_of_facts (hN : OwnNeed need F) (ha : ∀ s x, C.suffering a s x = F x (harm a s x) (g a s x))
    (hb : ∀ s x, C.suffering b s x = F x (harm b s x) (g b s x))
    (hh : ∀ s x, harm a s x ≤ harm b s x) (hg : ∀ s x, g a s x < g b s x → need x ≤ g a s x)
    (hone : ∃ s x, C.suffering a s x < C.suffering b s x) : Spares C a b :=
  ⟨nobody_more hN ha hb hh hg, hone⟩

theorem alike_of_facts (hN : OwnNeed need F) (ha : ∀ s x, C.suffering a s x = F x (harm a s x) (g a s x))
    (hb : ∀ s x, C.suffering b s x = F x (harm b s x) (g b s x))
    (hh : ∀ s x, harm a s x = harm b s x)
    (hg : ∀ s x, g a s x = g b s x ∨ need x ≤ g a s x ∧ need x ≤ g b s x) : Alike C a b := fun s x => by
  rw [ha, hb, hh]
  rcases hg s x with h | ⟨h1, h2⟩
  · rw [h]
  · exact hN.enough x _ _ _ h1 h2

theorem levels_no_lower (h : ∀ s x, C.welfare a s x < C.welfare b s x → ∃ s' x', C.welfare b s' x' ≤ C.welfare a s x)
    (t : ℝ) (hf : Floor C t b) : Floor C t a := fun s x => by
  rcases lt_or_ge (C.welfare a s x) (C.welfare b s x) with hl | hl
  · obtain ⟨s', x', h'⟩ := h s x hl
    exact (hf s' x').trans h'
  · exact (hf s x).trans hl

def gn (l : Bool) : Fin 3 → Fin 5 → ℝ := if l then row 5 8 8 else row 8 5 8

def un (l : Bool) : Fin 3 → Fin 5 → ℝ := if l then row 0 0 0 else row 0 3 0

theorem gn_nonneg (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ gn l s b := by
  unfold gn; split_ifs <;> exact row_nonneg (by norm_num) (by norm_num) (by norm_num) s b

theorem un_nonneg (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ un l s b := by
  unfold un; split_ifs <;> exact row_nonneg (by norm_num) (by norm_num) (by norm_num) s b

noncomputable abbrev cn : Contract world := gs gn un gn_nonneg un_nonneg fun _ _ => True

def nd (b : Fin 5) : ℝ := if b = 1 then 8 else 5

noncomputable def Fn (b : Fin 5) (_ : Unit) (y : ℝ) : ℝ := max (nd b - y) 0

theorem own : OwnNeed (W := world) (H := Unit) nd Fn where
  goods c _ x y hxy := by unfold Fn; exact max_le_max (by linarith) le_rfl
  hurt _ _ _ _ _ := le_rfl
  enough c _ x y hx hy := by
    unfold Fn; rw [max_eq_right (by linarith), max_eq_right (by linarith)]

theorem two_needs (compt : Fin 3 → Fin 5 → Prop) :
    (¬ ∃ d σ θ, Step1Goods.Deprivation cn gn d σ θ ∧ ∀ s x, d true s x = d false s x) ∧
      (∀ l s x, cn.suffering l s x = Fn x () (gn l s x)) ∧ Spares cn true false ∧
      OrderOfDecision cn id {true, false} compt 5 = {true} := by
  have hF : ∀ l s x, cn.suffering l s x = Fn x () (gn l s x) := fun l s x => by
    show un l s x = Fn x () (gn l s x)
    cases l <;> fin_cases x <;> norm_num [un, Fn, nd, gn, row]
  have hs : Spares cn true false := spares_of_facts (harm := fun _ _ _ => ()) own (hF true) (hF false)
    (fun _ _ => le_rfl) (fun s x _ => by
      show nd x ≤ gn true s x
      fin_cases x <;> norm_num [nd, gn, row]) ⟨(0 : Fin 3), (1 : Fin 5), by
        show un true 0 1 < un false 0 1
        norm_num [un, row]⟩
  refine ⟨?_, hF, hs, ?_⟩
  · rintro ⟨d, σ, θ, hD, hd⟩
    have e1 := hD.split true (0 : Fin 3) (0 : Fin 5)
    have e2 := hD.split false (0 : Fin 3) (0 : Fin 5)
    have e3 := hD.split true (0 : Fin 3) (1 : Fin 5)
    have e4 := hD.split false (0 : Fin 3) (1 : Fin 5)
    have h0 := hd (0 : Fin 3) (0 : Fin 5)
    have h1 := hd (0 : Fin 3) (1 : Fin 5)
    change un true 0 0 = _ + σ (gn true 0 0) at e1
    change un false 0 0 = _ + σ (gn false 0 0) at e2
    change un true 0 1 = _ + σ (gn true 0 1) at e3
    change un false 0 1 = _ + σ (gn false 0 1) at e4
    norm_num [un, gn, row] at e1 e2 e3 e4
    linarith
  · have h1 : Floor cn 5 true := fun s x => by
      show (5 : ℝ) ≤ gn true s x - un true s x
      fin_cases x <;> norm_num [gn, un, row]
    refine (plain_spares hs (fun _ _ => trivial) (iff_of_true (gs_rights _) (gs_rights _))
      (gs_not_prefers (chooser_min 5) ?_)).1 (Or.inl h1)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [gn, un, row, Fin.ext_iff, min_def]

end Lex.BareNeedFacts
