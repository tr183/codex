import Lex.AttackersLoss
import Lex.LimitExchanged
import Lex.Worlds

namespace Lex.AxiomsApart

open Contract Finset FiniteLots AlikeReading LimitExchanged AttackersLoss Worlds

section Pair

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

def Alone (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (a : C.Law) : Prop :=
  (∀ l, JustifiedA C A l ↔ l = a) ∧ ∀ (compt : C.State → W.Being → Prop) (t : ℝ), OrderOfDecision C A {l | JustifiedA C A l} compt t = {a}

theorem alone_of (h : ∀ l, JustifiedA C A l ↔ l = a) : Alone C A a := ⟨h, fun compt t => by
  have : {l | JustifiedA C A l} = {a} := Set.ext h
  rw [this, od_singleton]⟩

theorem alone_of_superior {a b : C.Law} (two : ∀ l, l = a ∨ l = b) (ha : a ∈ C.feasible)
    (hs : SuperiorP C (A (C.welfare a)) (A (C.welfare b))) : Alone C A a := alone_of fun l => by
  constructor
  · intro h
    rcases two l with e | e
    · exact e
    · exact absurd (e ▸ hs) (h.2 a ha)
  · rintro rfl
    refine ⟨ha, fun k _ hk => ?_⟩
    rcases two k with e | e
    · exact CoreOD.superiorP_irrefl _ (e ▸ hk)
    · exact CoreOD.superiorP_irrefl _ (CoreOD.superiorP_trans hs (e ▸ hk))

theorem bar_idle {Act : Type*} (α : Acts C Act) (N : Bar W Act) (h : ∀ l b, α.does l b = ∅) (l : C.Law) :
    JustifiedA (under α N) A l ↔ JustifiedA C A l := by
  have all : ∀ k, k ∈ Within α N := fun k b a ha => by rw [h k b] at ha; exact ha.elim
  exact ⟨fun h' => ⟨h'.1.1, fun k hk => h'.2 k ⟨hk, all k⟩⟩, fun h' => ⟨⟨h'.1, all l⟩, fun k hk => h'.2 k hk.1⟩⟩

end Pair

noncomputable abbrev three (σ mal : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (hm : ∀ l s b, 0 ≤ mal l s b)
    (hg : ∀ l s b, ¬ oneBad 3 s b → mal l s b = 0) : Contract (humans 3) :=
  buildOneBad (n := 3) (by norm_num) Bool Unit σ hσ (fun _ _ _ => ()) (fun l s b _ => -σ l s b + mal l s b) mal hm hg
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

section Three

variable {σ mal : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {hm : ∀ l s b, 0 ≤ mal l s b}
  {hg : ∀ l s b, ¬ oneBad 3 s b → mal l s b = 0}

theorem minority : BadMinority (three σ mal hσ hm hg) := oneBad_badMinority (by norm_num) le_rfl

theorem separating : (three σ mal hσ hm hg).Separating := fun s s' h => by
  have h1 := congrFun h s
  have h2 : (oneBad 3 s s) ↔ (oneBad 3 s' s) := by simpa [Contract.conduct, decide_eq_decide] using h1
  exact h2.1 rfl

theorem superior_of {u v : Fin 3 → Fin 3 → ℝ} (caps : ∀ k, ∑ s, ∑ b, min (v s b) k ≤ ∑ s, ∑ b, min (u s b) k)
    (more : ∑ s, ∑ b, v s b < ∑ s, ∑ b, u s b) (cap : Fin 3 → Prop) :
    SuperiorP (three σ mal hσ hm hg) ((three σ mal hσ hm hg).apgProfile cap u) ((three σ mal hσ hm hg).apgProfile cap v) := by
  classical
  rw [CoreOD.apgProfile_of_sep separating, CoreOD.apgProfile_of_sep separating]
  have L := OnLots.of_cells (C := three σ mal hσ hm hg) (u := u) (v := v) (G := univ) (ι := Fin 3 × Fin 3)
    (x := fun q => u q.1 q.2) (y := fun q => v q.1 q.2) (fun s b => (s, b)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ b hb => absurd (mem_univ b) hb)
  have w1 : ∀ i : Fin 3 × Fin 3, (∑ q ∈ (three σ mal hσ hm hg).states ×ˢ (univ : Finset (Fin 3)),
      if (q.1, q.2) = i then (three σ mal hσ hm hg).prob q.1 * (three σ mal hσ hm hg).chance q.2 else 0) = 1 := fun i => by
    have e : (three σ mal hσ hm hg).states ×ˢ (univ : Finset (Fin 3)) = (univ : Finset (Fin 3 × Fin 3)) := univ_product_univ
    rw [e, sum_ite_eq' univ i]
    simp
  rw [show (fun i : Fin 3 × Fin 3 => _) = fun _ => (1 : ℝ) from funext w1] at L
  rw [FiniteLots.superiorP_iff L, sup_iff_caps]
  simp only [one_mul, Fintype.sum_prod_type]
  refine ⟨caps, ?_⟩
  by_contra hn
  push Not at hn

  obtain ⟨K, hK⟩ : ∃ K, ∀ s b, u s b ≤ K ∧ v s b ≤ K := by
    refine ⟨∑ s, ∑ b, (|u s b| + |v s b|), fun s b => ?_⟩
    have h1 : |u s b| + |v s b| ≤ ∑ b, (|u s b| + |v s b|) :=
      single_le_sum (f := fun b => |u s b| + |v s b|) (fun _ _ => by positivity) (mem_univ b)
    have h2 : ∑ b, (|u s b| + |v s b|) ≤ ∑ s, ∑ b, (|u s b| + |v s b|) :=
      single_le_sum (f := fun s => ∑ b, (|u s b| + |v s b|)) (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ s)
    constructor <;> linarith [le_abs_self (u s b), le_abs_self (v s b), abs_nonneg (u s b), abs_nonneg (v s b)]
  have := hn K
  simp only [min_eq_left (hK _ _).1, min_eq_left (hK _ _).2] at this
  linarith

theorem alone_three {a b : Bool} (two : ∀ l, l = a ∨ l = b) (caps : ∀ k, ∑ s, ∑ c, min (-σ b s c) k ≤ ∑ s, ∑ c, min (-σ a s c) k)
    (more : ∑ s, ∑ c, -σ b s c < ∑ s, ∑ c, -σ a s c) (cap : Fin 3 → Prop) :
    Alone (three σ mal hσ hm hg) ((three σ mal hσ hm hg).apgProfile cap) a :=
  alone_of_superior (b := b) two (Set.mem_univ _) (superior_of (u := fun s c => -σ a s c) (v := fun s c => -σ b s c) caps more cap)

theorem all_true (l : Bool) : l = true ∨ l = false := by cases l <;> decide

theorem all_false (l : Bool) : l = false ∨ l = true := by cases l <;> decide

end Three

def bodyLoss (l : Bool) (_ b : Fin 3) : ℝ := if l then (if b = 0 then 5 else 0) else if b = 0 then 0 else 10

noncomputable def bodyC : Contract (humans 3) :=
  three bodyLoss (fun _ _ _ => 0) (fun l s b => by unfold bodyLoss; split_ifs <;> norm_num) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)

def bodyUse : Acts bodyC Unit where
  does := fun l b => {_u | l = true ∧ b = (0 : Fin 3)}
  does_without := fun _ _ _ => subset_rfl

theorem body : BadMinority bodyC ∧ (∀ l s b, bodyC.malice l s b = 0) ∧ ∀ cap : Fin 3 → Prop,
    Alone bodyC (bodyC.apgProfile cap) true ∧ Alone (under bodyUse fun _ _ => True) (bodyC.apgProfile cap) false := by
  refine ⟨minority, fun _ _ _ => rfl, fun cap => ⟨?_, ?_⟩⟩
  · refine alone_three all_true (fun k => ?_) ?_ cap
    · norm_num [Fin.sum_univ_three, bodyLoss]
      simp only [min_def]
      split_ifs <;> linarith
    · norm_num [Fin.sum_univ_three, bodyLoss]
  · have hin : ∀ l : Bool, l ∈ Within bodyUse (fun _ _ => True) ↔ l = false := fun l => by
      constructor
      · intro h
        cases l
        · rfl
        · exact (h (0 : Fin 3) () ⟨rfl, rfl⟩ trivial).elim
      · rintro rfl b a ⟨h, -⟩ _
        exact Bool.false_ne_true h
    refine alone_of fun l => ⟨fun h => (hin l).1 h.1.2, ?_⟩
    rintro rfl
    refine ⟨⟨Set.mem_univ _, (hin _).2 rfl⟩, fun k hk hs => ?_⟩
    rw [(hin k).1 hk.2] at hs
    exact CoreOD.superiorP_irrefl _ hs

def takeLoss (l : Bool) (s b : Fin 3) : ℝ := if b = s then 10 else if l then 2 else 0

def takeGain (l : Bool) (s b : Fin 3) : ℝ := if l = true ∧ b = s then 5 else 0

noncomputable def takeC : Contract (humans 3) :=
  three takeLoss takeGain (fun l s b => by unfold takeLoss; split_ifs <;> norm_num) (fun l s b => by unfold takeGain; split_ifs <;> norm_num)
    (fun l s b h => by unfold takeGain; exact ite_eq_right fun h' => h h'.2)

noncomputable def takeC' : Contract (humans 3) :=
  three (fun l s b => takeLoss l s b - takeGain l s b) (fun _ _ _ => 0)
    (fun l s b => by unfold takeLoss takeGain; cases l <;> simp <;> split_ifs <;> norm_num) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)

theorem gain_from_harm : (BadMinority takeC ∧ BadMinority takeC') ∧
    (∀ l s b, takeC'.welfare l s b = takeC.welfare l s b + takeC.malice l s b) ∧
    (∀ l s b a, takeC'.payoffIf l s b a = takeC.payoffIf l s b a) ∧ ∀ cap : Fin 3 → Prop,
    Alone takeC (takeC.apgProfile cap) false ∧ Alone takeC' (takeC'.apgProfile cap) true := by
  refine ⟨⟨minority, minority⟩, fun l s b => ?_, fun l s b a => ?_, fun cap => ⟨?_, ?_⟩⟩
  · show -(takeLoss l s b - takeGain l s b) = -takeLoss l s b + takeGain l s b
    ring
  · show -(takeLoss l s b - takeGain l s b) + 0 = -takeLoss l s b + takeGain l s b
    ring
  · refine alone_three all_false (fun k => ?_) ?_ cap
    · norm_num [Fin.sum_univ_three, takeLoss, Fin.ext_iff]
      simp only [min_def]
      split_ifs <;> linarith
    · norm_num [Fin.sum_univ_three, takeLoss, Fin.ext_iff]
  · refine alone_three all_true (fun k => ?_) ?_ cap
    · norm_num [Fin.sum_univ_three, takeLoss, takeGain, Fin.ext_iff]
      simp only [min_def]
      split_ifs <;> linarith
    · norm_num [Fin.sum_univ_three, takeLoss, takeGain, Fin.ext_iff]

def attackLoss (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ b = s + 1 then 5 else 0

def forceLoss (l : Bool) (s b : Fin 3) : ℝ := if l = true ∧ b = s then 10 else 0

noncomputable def forceC : Contract (humans 3) :=
  three attackLoss (fun _ _ _ => 0) (fun l s b => by unfold attackLoss; split_ifs <;> norm_num) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)

def force : NeededForce forceC where
  attacks := fun _ s b => b = s
  loss := forceLoss
  pain := forceLoss
  pain_nonneg := fun l s b => by unfold forceLoss; split_ifs <;> norm_num
  pain_le := fun _ _ _ => le_rfl
  loss_only := fun l s b h => by unfold forceLoss; exact ite_eq_right fun h' => h h'.2

noncomputable def forceC' : Contract (humans 3) :=
  three (fun l s b => attackLoss l s b + forceLoss l s b) (fun _ _ _ => 0)
    (fun l s b => by unfold attackLoss forceLoss; split_ifs <;> norm_num) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)

theorem loss_to_force : (BadMinority forceC ∧ BadMinority forceC') ∧ forceC'.welfare = force.full ∧
    (∀ l s b, forceC.malice l s b = 0 ∧ forceC'.malice l s b = 0) ∧ ∀ cap : Fin 3 → Prop,
    Alone forceC (forceC.apgProfile cap) true ∧ Alone forceC' (forceC'.apgProfile cap) false := by
  refine ⟨⟨minority, minority⟩, ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun cap => ⟨?_, ?_⟩⟩
  · funext l s b
    show -(attackLoss l s b + forceLoss l s b) = -attackLoss l s b - forceLoss l s b
    ring
  · refine alone_three all_true (fun k => ?_) ?_ cap
    · norm_num [Fin.sum_univ_three, attackLoss, Fin.ext_iff]
      simp only [min_def]
      split_ifs <;> linarith
    · norm_num [Fin.sum_univ_three, attackLoss, Fin.ext_iff]
  · refine alone_three all_false (fun k => ?_) ?_ cap
    · norm_num [Fin.sum_univ_three, attackLoss, forceLoss, Fin.ext_iff]
      simp only [min_def]
      split_ifs <;> linarith
    · norm_num [Fin.sum_univ_three, attackLoss, forceLoss, Fin.ext_iff]

end Lex.AxiomsApart
