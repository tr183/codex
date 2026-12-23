import Lex.Assemble
import Lex.Axioms
import Lex.Worlds

open Finset Filter

namespace Lex.Proportionality

open Contract (Suitable NotRejected ProportionateV superior_irrefl not_superior_of_lt)

variable {W : World} {C : Contract W}

def Idle (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ∀ s b, C.welfare (C.without l m) s b = C.welfare l s b

def Appropriate (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  C.Prefers l (C.without l m)

structure MeasuresMatter (C : Contract W) : Prop where
  not_idle : ∀ l m, C.inForce l m → ¬ Idle C l m

structure MeasuresBurden (C : Contract W) : Prop where
  burdens : ∀ l m, C.inForce l m → ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b

theorem MeasuresBurden.measuresMatter (h : MeasuresBurden C) : MeasuresMatter C :=
  ⟨fun l m hm hi => by
    obtain ⟨s, b, hlt⟩ := h.burdens l m hm
    rw [hi s b] at hlt
    exact lt_irrefl _ hlt⟩

def Settled (C : Contract W) (l l' : C.Law) : Prop :=
  C.Prefers l l' ∨ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l < C.value T φ l'

structure ChoosersAgree (C : Contract W) : Prop where
  agree : ∀ l m, C.inForce l m → C.Prefers l (C.without l m) ∨ C.Prefers (C.without l m) l
  settled : ∀ l m, C.inForce l m → Settled C l (C.without l m)

def FiniteHorizon (W : World) : Prop := ∃ T₀, ∀ b, W.gen b ≤ T₀

theorem not_prefers_of_lt {l l' : C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ T, C.value T φ l < C.value T φ l') : ¬ C.Prefers l l' := fun hp => by
  obtain ⟨T, hT⟩ := (hp.apply φ hφ).exists
  exact absurd hT (not_le.2 (h T))

theorem not_superior_of_eq {l l' : C.Law} (h : ∀ T φ, C.value T φ l' = C.value T φ l) : ¬ C.Superior l' l := by
  rintro ⟨-, φ, -, hlt⟩
  obtain ⟨T, hT⟩ := hlt.exists
  rw [h] at hT
  exact lt_irrefl _ hT

theorem upto_eq_of_le {T₀ T : ℕ} (h : ∀ b, W.gen b ≤ T₀) (hT : T₀ ≤ T) : W.upto T = W.upto T₀ := by
  ext b
  simp only [World.mem_upto]
  exact ⟨fun _ => h b, fun _ => (h b).trans hT⟩

theorem settled_of_finiteHorizon (hW : FiniteHorizon W) (l l' : C.Law) : Settled C l l' := by
  obtain ⟨T₀, h⟩ := hW
  have hv : ∀ φ, ∀ l'' : C.Law, ∀ T, T₀ ≤ T → C.value T φ l'' = C.value T₀ φ l'' := fun φ l'' T hT => by
    unfold Contract.value; rw [upto_eq_of_le h hT]
  by_cases hall : ∀ φ, Chooser φ → C.value T₀ φ l' ≤ C.value T₀ φ l
  · left
    exact Contract.Prefers.of_ge T₀ fun T hT φ hφ => by rw [hv φ l T hT, hv φ l' T hT]; exact hall φ hφ
  · right
    push Not at hall
    obtain ⟨φ, hφ, h1⟩ := hall
    exact ⟨φ, hφ, eventually_atTop.2 ⟨T₀, fun T hT => by rw [hv φ l T hT, hv φ l' T hT]; exact h1⟩⟩

theorem ChoosersAgree.of_finiteHorizon (hW : FiniteHorizon W)
    (h : ∀ l m, C.inForce l m → C.Prefers l (C.without l m) ∨ C.Prefers (C.without l m) l) : ChoosersAgree C :=
  ⟨h, fun l m _ => settled_of_finiteHorizon hW l (C.without l m)⟩

theorem suitable_or_idle {l : C.Law} (h : C.Justified l) {m : C.Measure} (hm : C.inForce l m) :
    Suitable C l m ∨ Idle C l m := by
  rcases em (Suitable C l m) with hs | hs
  · exact Or.inl hs
  · right
    have hle : ∀ s b, C.welfare l s b ≤ C.welfare (C.without l m) s b :=
      fun s b => not_lt.1 fun hlt => hs ⟨s, b, hlt⟩
    by_contra hi
    have hst : ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b := by
      by_contra hn
      exact hi fun s b => le_antisymm (not_lt.1 fun hlt => hn ⟨s, b, hlt⟩) (hle s b)
    exact h.2 _ (C.without_feasible l m h.1 hm) (Contract.superior_of_paretoBetter ⟨hle, hst⟩)

theorem suitable_of_justified {l : C.Law} (h : C.Justified l) (hp : MeasuresMatter C) {m : C.Measure}
    (hm : C.inForce l m) : Suitable C l m :=
  (suitable_or_idle h hm).resolve_right (hp.not_idle l m hm)

theorem notRejected_of_justified {l : C.Law} (h : C.Justified l) {m : C.Measure} (hm : C.inForce l m) :
    NotRejected C l m :=
  h.2 _ (C.without_feasible l m h.1 hm)

theorem proportionateV_of_justified {l : C.Law} (h : C.Justified l) (hp : MeasuresMatter C) :
    ProportionateV C l :=
  fun _ hm => ⟨suitable_of_justified h hp hm, h.necessary, notRejected_of_justified h hm⟩

theorem notRejected_of_appropriate {l : C.Law} {m : C.Measure} (h : Appropriate C l m) : NotRejected C l m := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := ((Contract.Prefers.apply h φ hφ).and hlt).exists
  exact absurd h1 (not_le.2 h2)

theorem proportionateV_of_proportionate {l : C.Law} (h : C.Proportionate l) : ProportionateV C l :=
  fun m hm => let ⟨h1, h2, h3⟩ := h m hm; ⟨h1, h2, notRejected_of_appropriate h3⟩

theorem appropriate_of_justified {l : C.Law} (h : C.Justified l) (hp : ChoosersAgree C) {m : C.Measure}
    (hm : C.inForce l m) : Appropriate C l m := by
  rcases hp.agree l m hm with ha | ha
  · exact ha
  · rcases hp.settled l m hm with h1 | ⟨φ, hφ, h1⟩
    · exact h1
    · exact absurd ⟨ha, φ, hφ, h1⟩ (notRejected_of_justified h hm)

theorem proportionate_of_justified {l : C.Law} (h : C.Justified l) (hM : MeasuresMatter C)
    (hU : ChoosersAgree C) : C.Proportionate l :=
  fun _ hm => ⟨suitable_of_justified h hM hm, h.necessary, appropriate_of_justified h hU hm⟩

abbrev duo : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := Set.univ_nonempty
  animal_sentient _ _ := trivial
  animal_not_party _ h := by simp at h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

theorem duo_upto (T : ℕ) : duo.upto T = univ := by
  ext b
  simp only [mem_univ, iff_true]
  exact duo.mem_upto.2 (Nat.zero_le T)

theorem duo_finiteHorizon : FiniteHorizon duo := ⟨0, fun _ => le_rfl⟩

theorem fin2_add_one_ne (b : Fin 2) : b + 1 ≠ b := by
  fin_cases b <;> decide

noncomputable abbrev duoContract (L : Type) (feas : Set L) (w : L → Fin 2 → ℝ) (M : Type) (inF : L → M → Prop)
    (wo : L → M → L) (hwo : ∀ l m, l ∈ feas → inF l m → wo l m ∈ feas) : Contract duo :=
  Assemble.assemble L feas
    { State := Fin 2, states := univ, bad := fun s b => b = s, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨s + 1, trivial, fin2_add_one_ne s⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, b + 1, fun h => fin2_add_one_ne b h.symm⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; simp at h }
    (.table (fun l _ b => w l b) fun _ _ _ h => absurd trivial h)
    (N := { Measure := M, inForce := inF, without := wo, without_feasible := hwo, checks := fun _ _ _ => False
            needs := fun _ _ => ∅, affected := fun _ => ∅ })

section DuoFacts

variable {L : Type} {feas : Set L} {w : L → Fin 2 → ℝ} {M : Type} {inF : L → M → Prop} {wo : L → M → L}
  {hwo : ∀ l m, l ∈ feas → inF l m → wo l m ∈ feas}

theorem duo_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (duoContract L feas w M inF wo hwo).value T φ l = 2 * (φ (w l 0) + φ (w l 1)) := by
  simp [Contract.value, duo_upto, Fin.sum_univ_two]
  ring

end DuoFacts

def wSplit : Bool → Fin 2 → ℝ := fun l => if l then ![4, 0] else ![1, 1]

noncomputable abbrev split : Contract duo :=
  duoContract Bool Set.univ wSplit Unit (fun l _ => l = true) (fun _ _ => false) (fun _ _ _ _ => Set.mem_univ _)

theorem split_utilitarian (T : ℕ) : split.value T id false < split.value T id true := by
  rw [duo_value, duo_value]
  norm_num [wSplit]

theorem split_maximin (T : ℕ) : split.value T (fun x => min x 1) true < split.value T (fun x => min x 1) false := by
  rw [duo_value, duo_value]
  norm_num [wSplit]

theorem split_justified_true : split.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall split_utilitarian)
    · exact superior_irrefl _⟩

theorem split_justified_false : split.Justified false :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact superior_irrefl _
    · exact not_superior_of_lt (chooser_min 1) (.of_forall split_maximin)⟩

theorem split_burden : MeasuresBurden split :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wSplit]⟩⟩

theorem split_not_proportionate : ¬ split.Proportionate true :=
  fun h => not_prefers_of_lt (chooser_min 1) split_maximin (h () rfl).2.2

theorem split_proportionateV : ProportionateV split true :=
  proportionateV_of_justified split_justified_true split_burden.measuresMatter

theorem split_not_agree : ¬ ChoosersAgree split :=
  fun hU => split_not_proportionate
    (proportionate_of_justified split_justified_true split_burden.measuresMatter hU)

theorem appropriate_stricter_than_veil :
    ∃ (C : Contract duo) (l l' : C.Law), C.Justified l ∧ C.Justified l' ∧ MeasuresBurden C ∧
      (∀ m, C.inForce l m → C.without l m = l') ∧
      (∀ T, C.value T id l' < C.value T id l) ∧
      (∀ T, C.value T (fun x => min x 1) l < C.value T (fun x => min x 1) l') ∧
      ¬ C.Proportionate l ∧ ProportionateV C l :=
  ⟨split, true, false, split_justified_true, split_justified_false, split_burden, fun _ _ => rfl,
    split_utilitarian, split_maximin, split_not_proportionate, split_proportionateV⟩

noncomputable abbrev idleW : Contract duo :=
  duoContract Unit Set.univ (fun _ _ => 0) Unit (fun _ _ => True) (fun l _ => l) (fun _ _ _ _ => Set.mem_univ _)

theorem idle_justified : idleW.Justified () :=
  ⟨Set.mem_univ _, fun l' _ => by cases l'; exact superior_irrefl _⟩

theorem idle_agree : ChoosersAgree idleW :=
  ⟨fun _ _ _ => Or.inl (Contract.prefers_of_le fun _ _ => le_rfl),
    fun _ _ _ => settled_of_finiteHorizon duo_finiteHorizon _ _⟩

theorem idle_not_proportionateV : ¬ ProportionateV idleW () := by
  intro h
  obtain ⟨s, b, hlt⟩ := (h () trivial).1
  exact lt_irrefl _ hlt

theorem idle_not_proportionate : ¬ idleW.Proportionate () :=
  fun h => idle_not_proportionateV (proportionateV_of_proportionate h)

def wGood : Bool → Fin 2 → ℝ := fun l => if l then ![3, 1] else ![1, 2]

noncomputable abbrev goodW : Contract duo :=
  duoContract Bool Set.univ wGood Unit (fun l _ => l = true) (fun _ _ => false) (fun _ _ _ _ => Set.mem_univ _)

theorem good_prefers : goodW.Prefers true false := Filter.Eventually.of_forall fun T φ hφ => by
  rw [duo_value, duo_value]
  have h23 := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
  simp only [wGood]
  norm_num
  linarith

theorem good_justified : goodW.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [duo_value, duo_value]; norm_num [wGood])
    · exact superior_irrefl _⟩

theorem good_burden : MeasuresBurden goodW :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wGood]⟩⟩

theorem good_agree : ChoosersAgree goodW :=
  ⟨fun l _ hm => by subst hm; exact Or.inl good_prefers,
    fun _ _ _ => settled_of_finiteHorizon duo_finiteHorizon _ _⟩

theorem good_proportionate : goodW.Proportionate true :=
  proportionate_of_justified good_justified good_burden.measuresMatter good_agree

def wConf : Bool × Bool → Fin 2 → ℝ
  | (false, false) => ![10, 10]
  | (true, false) => ![40, 0]
  | (false, true) => ![0, 40]
  | (true, true) => ![25, 12]

def confIn (l : Bool × Bool) (m : Bool) : Prop := (if m then l.2 else l.1) = true

def confWithout (l : Bool × Bool) (m : Bool) : Bool × Bool := if m then (l.1, false) else (false, l.2)

noncomputable abbrev conf : Contract duo :=
  duoContract (Bool × Bool) Set.univ wConf Bool confIn confWithout (fun _ _ _ _ => Set.mem_univ _)

theorem conf_value (T : ℕ) (φ : ℝ → ℝ) (l : Bool × Bool) :
    conf.value T φ l = 2 * (φ (wConf l 0) + φ (wConf l 1)) := duo_value T φ l

theorem conf_tt_justified : conf.Justified (true, true) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact not_superior_of_lt (chooser_min 10) (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact not_superior_of_lt (chooser_min 10) (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact superior_irrefl _

theorem conf_tf_justified : conf.Justified (true, false) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])
  · exact not_superior_of_eq fun T φ => by
      rw [conf_value, conf_value]
      simp only [wConf, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · exact superior_irrefl _
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf_value, conf_value]; norm_num [wConf])

theorem conf_ff_not_efficient : ¬ conf.Efficient (false, false) := fun h =>
  h ⟨(true, true), Set.mem_univ _, fun _ b => by fin_cases b <;> norm_num [wConf], 0, 0, by norm_num [wConf]⟩

theorem conf_tf_not_proportionate : ¬ conf.Proportionate (true, false) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf_value, conf_value]; norm_num [wConf, confWithout])
    (h false (by simp [confIn])).2.2

theorem conf_ft_not_proportionate : ¬ conf.Proportionate (false, true) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf_value, conf_value]; norm_num [wConf, confWithout])
    (h true (by simp [confIn])).2.2

theorem conf_tt_not_proportionate : ¬ conf.Proportionate (true, true) := fun h =>
  not_prefers_of_lt chooser_id (fun T => by rw [conf_value, conf_value]; norm_num [wConf, confWithout])
    (h false (by simp [confIn])).2.2

theorem conf_ff_proportionate : conf.Proportionate (false, false) := fun m hm => by
  cases m <;> simp [confIn] at hm

theorem conf_not_both (l : Bool × Bool) : ¬ (conf.Proportionate l ∧ conf.Efficient l) := by
  rintro ⟨hp, he⟩
  rcases l with ⟨_ | _, _ | _⟩
  · exact conf_ff_not_efficient he
  · exact conf_ft_not_proportionate hp
  · exact conf_tf_not_proportionate hp
  · exact conf_tt_not_proportionate hp

theorem conf_justified_not_proportionate :
    conf.Justified (true, true) ∧ ∀ l, conf.Justified l → ¬ conf.Proportionate l :=
  ⟨conf_tt_justified, fun l h hp => conf_not_both l ⟨hp, h.efficient⟩⟩

theorem conf_no_principles (l : Bool × Bool) : ¬ Principles conf l :=
  fun h => conf_not_both l ⟨h.proportionality, h.efficiency⟩

theorem conf_rule_above_selects_waste :
    conf.JustifiedWithin {l | conf.Proportionate l} (false, false) ∧ ¬ conf.Efficient (false, false) := by
  refine ⟨⟨Set.mem_univ _, conf_ff_proportionate, fun l' _ hl' => ?_⟩, conf_ff_not_efficient⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact superior_irrefl _
  · exact absurd hl' conf_ft_not_proportionate
  · exact absurd hl' conf_tf_not_proportionate
  · exact absurd hl' conf_tt_not_proportionate

theorem conf_measuresMatter : MeasuresMatter conf :=
  ⟨fun l m hm hi => by
    have h00 := hi 0 0
    rcases l with ⟨_ | _, _ | _⟩ <;> cases m <;> simp [confIn] at hm <;>
      norm_num [confWithout, wConf] at h00⟩

theorem conf_proportionateV (l : Bool × Bool) (h : conf.Justified l) : ProportionateV conf l :=
  proportionateV_of_justified h conf_measuresMatter

section Stigler

variable {A : Type*}

def net (g L : A → ℝ) (a : A) : ℝ := g a - L a

def IncreasingInHarm (h L : A → ℝ) : Prop := ∀ a a', h a < h a' → L a < L a'

def MarginalDeterrence (h L : A → ℝ) : Prop :=
  ∀ a a', h a < h a' → ∃ g : A → ℝ, g a < g a' ∧ net g L a' < net g L a

theorem escalates {g L : A → ℝ} {a a' : A} (hL : L a' ≤ L a) (hg : g a < g a') : net g L a < net g L a' := by
  unfold net
  linarith

theorem keeps_iff (g L : A → ℝ) (a a' : A) : net g L a' < net g L a ↔ g a' - g a < L a' - L a := by
  unfold net
  constructor <;> intro h <;> linarith

theorem marginal_step_iff (L : A → ℝ) (a a' : A) :
    (∃ g : A → ℝ, g a < g a' ∧ net g L a' < net g L a) ↔ L a < L a' := by
  constructor
  · rintro ⟨g, hg, hn⟩
    unfold net at hn
    linarith
  · intro hL
    refine ⟨fun x => (L x - L a) / 2, by dsimp only; linarith, ?_⟩
    unfold net
    dsimp only
    linarith

theorem marginalDeterrence_iff (h L : A → ℝ) : MarginalDeterrence h L ↔ IncreasingInHarm h L :=
  forall₂_congr fun a a' => imp_congr_right fun _ => marginal_step_iff L a a'

theorem escalation_of_not_increasing {h L : A → ℝ} (hn : ¬ IncreasingInHarm h L) :
    ∃ a a', h a < h a' ∧ ∀ g : A → ℝ, g a < g a' → net g L a < net g L a' := by
  unfold IncreasingInHarm at hn
  push Not at hn
  obtain ⟨a, a', hh, hL⟩ := hn
  exact ⟨a, a', hh, fun g hg => escalates hL hg⟩

def Uniform (a₀ : A) (S : ℝ) (L : A → ℝ) : Prop := ∀ a, a ≠ a₀ → L a = S

theorem uniform_not_marginal {h L : A → ℝ} {a₀ : A} {S : ℝ} (hu : Uniform a₀ S L) {a a' : A} (ha : a ≠ a₀)
    (ha' : a' ≠ a₀) (hh : h a < h a') : ¬ MarginalDeterrence h L := by
  rw [marginalDeterrence_iff]
  intro hi
  have := hi a a' hh
  rw [hu a ha, hu a' ha'] at this
  exact lt_irrefl _ this

theorem uniform_worst {h L g : A → ℝ} {a₀ : A} {S : ℝ} (hu : Uniform a₀ S L)
    (hg : ∀ a a', h a < h a' → g a < g a') {a : A} (hbest : ∀ a', net g L a' ≤ net g L a) (ha : a ≠ a₀) :
    ∀ a', a' ≠ a₀ → h a' ≤ h a := by
  intro a' ha'
  by_contra hlt
  push Not at hlt
  have := escalates (g := g) (L := L) (le_of_eq (by rw [hu a ha, hu a' ha'])) (hg a a' hlt)
  exact absurd (hbest a') (not_le.2 this)

end Stigler

structure Setting (n : ℕ) where
  harm : Fin (n + 1) → ℝ
  gain : Fin (n + 1) → ℝ
  σ : ℝ
  ρ : Fin (n + 1) → ℝ
  harm_zero : harm 0 = 0
  harm_mono : StrictMono harm
  gain_zero : gain 0 = 0
  gain_nonneg : ∀ i, 0 ≤ gain i
  σ_pos : 0 < σ
  ρ_pos : ∀ i, 0 < ρ i

abbrev Sched (n : ℕ) : Type := {L : Fin (n + 1) → ℝ // L 0 = 0 ∧ ∀ i, 0 ≤ L i}

abbrev St (n : ℕ) : Type := Fin 2 × Option (Fin (n + 1))

def worstOnly {n : ℕ} (S : ℝ) (hS : 0 ≤ S) (hn : n ≠ 0) : Sched n :=
  ⟨fun i => if i = Fin.last n then S else 0,
    by
      dsimp only
      rw [ite_eq_right]
      intro h
      apply hn
      have := congrArg Fin.val h
      simpa using this.symm,
    fun i => by dsimp only; split_ifs <;> linarith⟩

namespace Setting

variable {n : ℕ} (P : Setting n)

open Classical in

noncomputable def bestSet (L : Fin (n + 1) → ℝ) : Finset (Fin (n + 1)) :=
  univ.filter fun i => ∀ k, P.gain k - L k ≤ P.gain i - L i

theorem mem_bestSet {L : Fin (n + 1) → ℝ} {i : Fin (n + 1)} :
    i ∈ P.bestSet L ↔ ∀ k, P.gain k - L k ≤ P.gain i - L i := by
  simp [bestSet]

theorem bestSet_nonempty (L : Fin (n + 1) → ℝ) : (P.bestSet L).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => P.gain i - L i) univ_nonempty
  exact ⟨i, P.mem_bestSet.2 fun k => hi k (mem_univ k)⟩

noncomputable def br (L : Fin (n + 1) → ℝ) : Fin (n + 1) := (P.bestSet L).min' (P.bestSet_nonempty L)

theorem br_best (L : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : P.gain k - L k ≤ P.gain (P.br L) - L (P.br L) :=
  P.mem_bestSet.1 ((P.bestSet L).min'_mem _) k

theorem br_le (L : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi : ∀ k, P.gain k - L k ≤ P.gain i - L i) :
    P.br L ≤ i :=
  (P.bestSet L).min'_le i (P.mem_bestSet.2 hi)

theorem br_eq_of_forall_lt (L : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (h : ∀ k, k ≠ i → P.gain k - L k < P.gain i - L i) : P.br L = i := by
  by_contra hne
  exact absurd (P.br_best L i) (not_le.2 (h _ hne))

def Deters (L : Fin (n + 1) → ℝ) : Prop := ∀ i, P.gain i ≤ L i

theorem br_eq_zero_iff {L : Fin (n + 1) → ℝ} (hL : L 0 = 0) : P.br L = 0 ↔ P.Deters L := by
  constructor
  · intro h i
    have := P.br_best L i
    rw [h, P.gain_zero, hL] at this
    linarith
  · intro h
    refine Fin.le_zero_iff.1 (P.br_le L fun k => ?_)
    rw [P.gain_zero, hL]
    linarith [h k]

noncomputable def prob (s : St n) : ℝ := s.2.elim P.σ P.ρ

noncomputable def offense (L : Fin (n + 1) → ℝ) (s : St n) : Fin (n + 1) := s.2.elim (P.br L) id

noncomputable def wel (L : Fin (n + 1) → ℝ) (s : St n) (b : Fin 2) : ℝ :=
  if b = s.1 then -L (P.offense L s) else -P.harm (P.offense L s)

noncomputable abbrev contract : Contract duo :=
  Assemble.assemble (Sched n) Set.univ
    { State := St n, states := univ, prob := P.prob
      prob_pos := fun s => by
        rcases s with ⟨j, _ | i⟩
        · exact P.σ_pos
        · exact P.ρ_pos i
      bad := fun s b => b = s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, fin2_add_one_ne s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, none), rfl⟩, (b + 1, none), fun h => fin2_add_one_ne b h.symm⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; simp at h }
    (.table (fun L s b => P.wel L.1 s b) fun _ _ _ h => absurd trivial h)
    { Action := Fin (n + 1)
      act := fun L s b => if b = s.1 then P.offense L.1 s else 0
      payoffIf := fun L s b a => if b = s.1 then P.gain a - L.1 a else -L.1 a - P.harm (P.offense L.1 s)
      malice := fun L s b => if b = s.1 then P.gain (P.offense L.1 s) else 0
      malice_nonneg := fun L s b => by
        dsimp only
        split_ifs
        exacts [P.gain_nonneg _, le_rfl]
      malice_good := fun _ _ _ hb => ite_eq_right hb
      payoff_act := fun L s b => by
        dsimp only
        unfold wel
        split_ifs with h
        · ring
        · rw [L.2.1]
          ring
      selfish := fun s b => b ≠ s.1 ∨ s.2 = none
      self_interest := fun L s b _ hs a => by
        dsimp only
        split_ifs with h
        · have h2 : s.2 = none := hs.resolve_left (not_not.2 h)
          have h3 : P.offense L.1 s = P.br L.1 := by simp [offense, h2]
          rw [h3]
          exact P.br_best L.1 a
        · rw [L.2.1]
          linarith [L.2.2 a]
      mostly_selfish := fun b _ => by
        rw [Finset.sum_filter]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_option, prob] <;>
          linarith [P.σ_pos] }
    (.basic (chk := False) (nd := ∅) (aff := ∅))

theorem sum_wel (L : Fin (n + 1) → ℝ) (s : St n) (f : ℝ → ℝ) :
    ∑ b : Fin 2, f (P.wel L s b) = f (-L (P.offense L s)) + f (-P.harm (P.offense L s)) := by
  rcases s with ⟨j, o⟩
  fin_cases j <;> simp [wel, Fin.sum_univ_two, add_comm]

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (L : Sched n) :
    P.contract.value T φ L = 2 * (P.σ * (φ (-L.1 (P.br L.1)) + φ (-P.harm (P.br L.1))) +
      ∑ i, P.ρ i * (φ (-L.1 i) + φ (-P.harm i))) := by
  show ∑ s : St n, ∑ b ∈ duo.upto T, P.prob s * 1 * φ (P.wel L.1 s b) = _
  have h1 : ∀ s : St n, ∑ b ∈ duo.upto T, P.prob s * 1 * φ (P.wel L.1 s b) =
      P.prob s * (φ (-L.1 (P.offense L.1 s)) + φ (-P.harm (P.offense L.1 s))) := by
    intro s
    rw [duo_upto, ← P.sum_wel L.1 s φ, Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl fun s _ => h1 s, Fintype.sum_prod_type]
  simp [Fintype.sum_option, prob, offense]
  ring

def least : Sched n := ⟨P.gain, P.gain_zero, P.gain_nonneg⟩

@[simp] theorem least_val : P.least.1 = P.gain := rfl

theorem deters_iff_least_le (L : Fin (n + 1) → ℝ) : P.Deters L ↔ ∀ i, P.least.1 i ≤ L i := Iff.rfl

theorem least_deters : P.Deters P.least.1 := fun _ => le_rfl

theorem br_gain : P.br P.gain = 0 := (P.br_eq_zero_iff P.gain_zero).2 P.least_deters

theorem least_paretoBetter {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    P.contract.ParetoBetter P.least L := by
  have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hL
  have hle : ∀ s b, P.wel L.1 s b ≤ P.wel P.least.1 s b := by
    rintro ⟨j, _ | i⟩ b
    · simp [wel, offense, hbr, P.br_gain, L.2.1, P.harm_zero, P.gain_zero]
    · by_cases hb : b = j
      · simp [wel, offense, hb]
        exact hL i
      · simp [wel, offense, hb]
  obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
    by_contra hc
    push Not at hc
    exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hL i)))
  exact ⟨hle, (0, some i), 0, by simp [wel, offense]; exact hi⟩

theorem not_justified_of_excess {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    ¬ P.contract.Justified L :=
  fun h => h.efficient ⟨P.least, Set.mem_univ _, P.least_paretoBetter hL hne⟩

theorem eq_least_of_justified {L : Sched n} (h : P.contract.Justified L) (hL : P.Deters L.1) : L = P.least := by
  by_contra hne
  exact P.not_justified_of_excess hL hne h

def DeterrencePays : Prop := ∀ k : Fin (n + 1), k ≠ 0 → ∑ i, P.ρ i * P.gain i < P.σ * P.harm k

theorem util_lt (hD : P.DeterrencePays) {L : Sched n} (hne : L ≠ P.least) (T : ℕ) :
    P.contract.value T id L < P.contract.value T id P.least := by
  rw [P.value_eq, P.value_eq, least_val, P.br_gain, P.gain_zero, P.harm_zero]
  simp only [id, neg_zero, add_zero, mul_zero, zero_add]
  have hρ := P.ρ_pos
  by_cases hd : P.Deters L.1
  · have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hd
    rw [hbr, L.2.1, P.harm_zero, neg_zero, add_zero, mul_zero, zero_add]
    obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
      by_contra hc
      push Not at hc
      exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hd i)))
    have : ∑ i, P.ρ i * (-L.1 i + -P.harm i) < ∑ i, P.ρ i * (-P.gain i + -P.harm i) :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hd j]) (hρ j).le)
        ⟨i, mem_univ _, mul_lt_mul_of_pos_left (by linarith) (hρ i)⟩
    linarith
  · have hk : P.br L.1 ≠ 0 := fun h => hd ((P.br_eq_zero_iff L.2.1).1 h)
    have hD' := hD _ hk
    have h1 : ∑ i, P.ρ i * (-L.1 i + -P.harm i) ≤ ∑ i, P.ρ i * (-P.harm i) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [L.2.2 j]) (hρ j).le
    have h2 : ∑ i, P.ρ i * (-P.gain i + -P.harm i) = -(∑ i, P.ρ i * P.gain i) + ∑ i, P.ρ i * (-P.harm i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := L.2.2 (P.br L.1)
    have h4 := P.σ_pos
    nlinarith

theorem least_justified (hD : P.DeterrencePays) : P.contract.Justified P.least := by
  refine ⟨Set.mem_univ _, fun L _ => ?_⟩
  by_cases hne : L = P.least
  · subst hne
    exact superior_irrefl _
  · exact not_superior_of_lt chooser_id (.of_forall (P.util_lt hD hne))

theorem veil_chooses_least (hD : P.DeterrencePays) :
    P.contract.Justified P.least ∧
    (∀ L : Sched n, P.contract.Justified L → P.Deters L.1 → L = P.least) ∧
    (∀ L : Sched n, L ≠ P.least → ∀ T, P.contract.value T id L < P.contract.value T id P.least) :=
  ⟨P.least_justified hD, fun _ h hL => P.eq_least_of_justified h hL, fun _ hne T => P.util_lt hD hne T⟩

theorem least_increasing (hg : StrictMono P.gain) : IncreasingInHarm P.harm P.least.1 :=
  fun _ _ hh => hg (P.harm_mono.lt_iff_lt.1 hh)

theorem least_marginal (hg : StrictMono P.gain) : MarginalDeterrence P.harm P.least.1 :=
  (marginalDeterrence_iff _ _).2 (P.least_increasing hg)

theorem least_proportional {c : ℝ} (hc : ∀ i, P.gain i = c * P.harm i) (i : Fin (n + 1)) :
    P.least.1 i = c * P.harm i :=
  hc i

theorem uniform_not_justified (hg : StrictMono P.gain) (hn : 2 ≤ n) {L : Sched n} {S : ℝ} (hS : 0 < S)
    (hu : Uniform 0 S L.1) : ¬ P.contract.Justified L := by
  intro hJ
  set i1 : Fin (n + 1) := ⟨1, by omega⟩ with hi1
  have h10 : i1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [i1] at this
  have hl0 : Fin.last n ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h1l : i1 < Fin.last n := by
    rw [Fin.lt_def, Fin.val_last]
    show 1 < n
    omega
  by_cases hd : P.Deters L.1
  · refine P.not_justified_of_excess hd (fun he => ?_) hJ
    have e1 : L.1 i1 = P.gain i1 := by rw [he]; rfl
    rw [hu i1 h10] at e1
    have e2 := hd (Fin.last n)
    rw [hu _ hl0] at e2
    linarith [hg h1l]
  · obtain ⟨i, hi⟩ : ∃ i, L.1 i < P.gain i := by
      by_contra hc
      push Not at hc
      exact hd hc
    have hi0 : i ≠ 0 := fun h => by
      rw [h, L.2.1, P.gain_zero] at hi
      exact lt_irrefl _ hi
    have hSl : S < P.gain (Fin.last n) := by
      rw [hu i hi0] at hi
      exact lt_of_lt_of_le hi (hg.monotone (Fin.le_last i))
    have hbr : P.br L.1 = Fin.last n := by
      refine P.br_eq_of_forall_lt L.1 fun k hk => ?_
      rw [hu _ hl0]
      by_cases hk0 : k = 0
      · rw [hk0, L.2.1, P.gain_zero]
        linarith
      · rw [hu k hk0]
        have := hg (lt_of_le_of_ne (Fin.le_last k) hk)
        linarith
    apply hJ.efficient
    refine ⟨worstOnly S hS.le (by omega), Set.mem_univ _, fun s b => ?_, (0, some i1), 0, ?_⟩
    · rcases s with ⟨j, _ | k⟩
      · by_cases hb : b = j
        · show P.wel L.1 (j, none) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, none) b
          simp only [wel, offense, hb, ite_true, Option.elim, hbr, hu _ hl0]
          simp only [worstOnly]
          split_ifs <;> linarith
        · show P.wel L.1 (j, none) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, none) b
          simp only [wel, offense, hb, ite_false, Option.elim, hbr]
          exact neg_le_neg (P.harm_mono.monotone (Fin.le_last _))
      · by_cases hb : b = j
        · show P.wel L.1 (j, some k) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, some k) b
          simp only [wel, offense, hb, ite_true, Option.elim, id, worstOnly]
          by_cases hkl : k = Fin.last n
          · rw [ite_eq_left hkl, hkl, hu _ hl0]
          · rw [ite_eq_right hkl]
            linarith [L.2.2 k]
        · show P.wel L.1 (j, some k) b ≤ P.wel (worstOnly S hS.le (by omega)).1 (j, some k) b
          simp only [wel, offense, hb, ite_false]
          exact le_rfl
    · show P.wel L.1 (0, some i1) 0 < P.wel (worstOnly S hS.le (by omega)).1 (0, some i1) 0
      simp only [wel, offense, ite_true, Option.elim, id, worstOnly, ite_eq_right (ne_of_lt h1l), hu i1 h10]
      linarith

theorem least_le_harm (hgh : ∀ i, P.gain i ≤ P.harm i) (i : Fin (n + 1)) : P.least.1 i ≤ P.harm i := hgh i

theorem not_justified_of_above_harm (hgh : ∀ i, P.gain i ≤ P.harm i) {L : Sched n} (hL : P.Deters L.1)
    {i : Fin (n + 1)} (hi : P.harm i < L.1 i) : ¬ P.contract.Justified L := by
  refine P.not_justified_of_excess hL fun he => ?_
  have : L.1 i = P.gain i := by rw [he]; rfl
  linarith [hgh i]

theorem least_increasing_iff : IncreasingInHarm P.harm P.least.1 ↔ IncreasingInHarm P.harm P.gain := Iff.rfl

end Setting

def noSanction (n : ℕ) : Sched n := ⟨fun _ => 0, rfl, fun _ => le_rfl⟩

noncomputable def exNoD : Setting 1 where
  harm := ![0, 1]
  gain := ![0, 1]
  σ := 1
  ρ := ![1, 2]
  harm_zero := by simp
  harm_mono := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num
  gain_zero := by simp
  gain_nonneg := fun i => by fin_cases i <;> norm_num
  σ_pos := one_pos
  ρ_pos := fun i => by fin_cases i <;> norm_num

theorem exNoD_not_D : ¬ exNoD.DeterrencePays := fun hD => by
  have := hD 1 (by decide)
  norm_num [exNoD, Fin.sum_univ_succ] at this

theorem exNoD_br : exNoD.br (noSanction 1).1 = 1 :=
  exNoD.br_eq_of_forall_lt _ fun k hk => by
    fin_cases k
    · norm_num [exNoD, noSanction]
    · exact absurd rfl hk

theorem exNoD_noSanction_superior : exNoD.contract.Superior (noSanction 1) exNoD.least := by
  have key : ∀ T φ, exNoD.contract.value T φ (noSanction 1) - exNoD.contract.value T φ exNoD.least =
      2 * (φ 0 - φ (-1)) := by
    intro T φ
    rw [exNoD.value_eq, exNoD.value_eq, exNoD_br, Setting.least_val, exNoD.br_gain]
    simp [exNoD, noSanction, Fin.sum_univ_two]
    ring
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · have h1 := key T φ
    have h2 := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  · have h1 := key T id
    simp only [id] at h1
    linarith

theorem exNoD_no_deterrence :
    ¬ exNoD.DeterrencePays ∧ ∀ L : Sched 1, exNoD.Deters L.1 → ¬ exNoD.contract.Justified L := by
  refine ⟨exNoD_not_D, fun L hL hJ => ?_⟩
  by_cases hne : L = exNoD.least
  · subst hne
    exact hJ.2 _ (Set.mem_univ _) exNoD_noSanction_superior
  · exact exNoD.not_justified_of_excess hL hne hJ

noncomputable def exD : Setting 2 where
  harm := ![0, 1, 10]
  gain := ![0, 1, 9]
  σ := 2
  ρ := fun _ => 1 / 10
  harm_zero := by simp
  harm_mono := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num
  gain_zero := by simp
  gain_nonneg := fun i => by fin_cases i <;> norm_num
  σ_pos := two_pos
  ρ_pos := fun _ => by norm_num

theorem exD_D : exD.DeterrencePays := fun k hk => by
  fin_cases k
  · exact absurd rfl hk
  · norm_num [exD, Fin.sum_univ_succ]
  · norm_num [exD, Fin.sum_univ_succ]

theorem exD_gain : StrictMono exD.gain ∧ ∀ i, exD.gain i ≤ exD.harm i := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [exD]
  · fin_cases i <;> norm_num [exD]

theorem exD_veil :
    exD.contract.Justified exD.least ∧
    (∀ L : Sched 2, exD.contract.Justified L → exD.Deters L.1 → L = exD.least) ∧
    IncreasingInHarm exD.harm exD.least.1 ∧ MarginalDeterrence exD.harm exD.least.1 :=
  ⟨(exD.veil_chooses_least exD_D).1, (exD.veil_chooses_least exD_D).2.1, exD.least_increasing exD_gain.1,
    exD.least_marginal exD_gain.1⟩

def exDL : Sched 2 := ⟨![0, 0, 8], by simp, fun i => by fin_cases i <;> norm_num⟩

theorem exDL_br : exD.br exDL.1 = 1 := by
  have h1 : exD.br exDL.1 ≤ 1 := exD.br_le _ fun k => by fin_cases k <;> norm_num [exD, exDL]
  have h2 : exD.br exDL.1 ≠ 0 := fun h => by
    have := ((exD.br_eq_zero_iff exDL.2.1).1 h) 1
    norm_num [exD, exDL] at this
  revert h1 h2
  generalize exD.br exDL.1 = k
  intro h1 h2
  fin_cases k
  · exact absurd rfl h2
  · rfl
  · exact absurd h1 (by decide)

theorem exD_split :
    exD.DeterrencePays ∧ ¬ exD.Deters exDL.1 ∧
    (∀ T, exD.contract.value T id exDL < exD.contract.value T id exD.least) ∧
    (∀ T, exD.contract.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract.value T (fun x => min x (-17 / 2)) exDL) ∧
    ¬ exD.contract.Superior exD.least exDL := by
  have hmin : ∀ T, exD.contract.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract.value T (fun x => min x (-17 / 2)) exDL := fun T => by
    rw [exD.value_eq, exD.value_eq, exDL_br, Setting.least_val, exD.br_gain]
    norm_num [exD, exDL, Fin.sum_univ_succ, min_def]
  refine ⟨exD_D, fun h => ?_, fun T => exD.util_lt exD_D (fun h => ?_) T, hmin,
    not_superior_of_lt (chooser_min _) (.of_forall hmin)⟩
  · have := h 1
    norm_num [exD, exDL] at this
  · have := congrArg (fun L : Sched 2 => L.1 1) h
    norm_num [exD, exDL] at this

namespace Three

theorem human_not_animal : ∀ b : Fin 3, (fun _ : Fin 3 => Kind.human) b ≠ .animal := fun _ h => Kind.noConfusion h

abbrev trio : World := Worlds.pers 3 (fun _ => .human) human_not_animal

theorem trio_finiteHorizon : FiniteHorizon trio := ⟨0, fun _ => le_rfl⟩

noncomputable abbrev trioContract (L : Type) (w : L → Fin 3 → ℝ) (M : Type) (inF : L → M → Prop)
    (wo : L → M → L) : Contract trio :=
  { Worlds.mkPersOneBad (kd := fun _ => .human) (hna := human_not_animal) (by norm_num) L Unit
      (fun l _ b => w l b) (fun _ _ _ => ()) (fun _ _ => True) with
    Measure := M
    inForce := inF
    without := wo
    without_feasible := fun _ _ _ _ => Set.mem_univ _ }

section TrioFacts

variable {L : Type} {w : L → Fin 3 → ℝ} {M : Type} {inF : L → M → Prop} {wo : L → M → L}

theorem trio_value (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (trioContract L w M inF wo).value T φ l = 3 * (φ (w l 0) + φ (w l 1) + φ (w l 2)) := by
  simp [Contract.value, Worlds.upto_pers, Fin.sum_univ_three]
  ring

theorem trio_badMinority : BadMinority (trioContract L w M inF wo) :=
  BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

end TrioFacts

def wSplit3 : Bool → Fin 3 → ℝ := fun l => if l then ![4, 0, 0] else ![1, 1, 0]

noncomputable abbrev split3 : Contract trio :=
  trioContract Bool wSplit3 Unit (fun l _ => l = true) (fun _ _ => false)

theorem split3_utilitarian (T : ℕ) : split3.value T id false < split3.value T id true := by
  rw [trio_value, trio_value]
  norm_num [wSplit3]

theorem split3_maximin (T : ℕ) :
    split3.value T (fun x => min x 1) true < split3.value T (fun x => min x 1) false := by
  rw [trio_value, trio_value]
  norm_num [wSplit3]

theorem split3_justified_true : split3.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall split3_utilitarian)
    · exact superior_irrefl _⟩

theorem split3_justified_false : split3.Justified false :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact superior_irrefl _
    · exact not_superior_of_lt (chooser_min 1) (.of_forall split3_maximin)⟩

theorem split3_burden : MeasuresBurden split3 :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wSplit3]⟩⟩

theorem split3_not_proportionate : ¬ split3.Proportionate true :=
  fun h => not_prefers_of_lt (chooser_min 1) split3_maximin (h () rfl).2.2

theorem split3_proportionateV : ProportionateV split3 true :=
  proportionateV_of_justified split3_justified_true split3_burden.measuresMatter

theorem appropriate_stricter_than_veil3 :
    ∃ (C : Contract trio) (l l' : C.Law), BadMinority C ∧ C.Justified l ∧ C.Justified l' ∧ MeasuresBurden C ∧
      (∀ m, C.inForce l m → C.without l m = l') ∧
      (∀ T, C.value T id l' < C.value T id l) ∧
      (∀ T, C.value T (fun x => min x 1) l < C.value T (fun x => min x 1) l') ∧
      ¬ C.Proportionate l ∧ ProportionateV C l :=
  ⟨split3, true, false, trio_badMinority, split3_justified_true, split3_justified_false, split3_burden,
    fun _ _ => rfl, split3_utilitarian, split3_maximin, split3_not_proportionate, split3_proportionateV⟩

noncomputable abbrev idle3 : Contract trio :=
  trioContract Unit (fun _ _ => 0) Unit (fun _ _ => True) (fun l _ => l)

theorem idle3_justified : idle3.Justified () :=
  ⟨Set.mem_univ _, fun l' _ => by cases l'; exact superior_irrefl _⟩

theorem idle3_agree : ChoosersAgree idle3 :=
  ⟨fun _ _ _ => Or.inl (Contract.prefers_of_le fun _ _ => le_rfl),
    fun _ _ _ => settled_of_finiteHorizon trio_finiteHorizon _ _⟩

theorem idle3_not_proportionateV : ¬ ProportionateV idle3 () := by
  intro h
  obtain ⟨s, b, hlt⟩ := (h () trivial).1
  exact lt_irrefl _ hlt

theorem idle3_not_proportionate : ¬ idle3.Proportionate () :=
  fun h => idle3_not_proportionateV (proportionateV_of_proportionate h)

theorem idle_needed3 : BadMinority idle3 ∧ ChoosersAgree idle3 ∧ idle3.Justified () ∧
    ¬ ProportionateV idle3 () ∧ ¬ idle3.Proportionate () :=
  ⟨trio_badMinority, idle3_agree, idle3_justified, idle3_not_proportionateV, idle3_not_proportionate⟩

def wGood3 : Bool → Fin 3 → ℝ := fun l => if l then ![3, 1, 0] else ![1, 2, 0]

noncomputable abbrev good3 : Contract trio :=
  trioContract Bool wGood3 Unit (fun l _ => l = true) (fun _ _ => false)

theorem good3_prefers : good3.Prefers true false := Filter.Eventually.of_forall fun T φ hφ => by
  rw [trio_value, trio_value]
  have h23 := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
  simp only [wGood3]
  norm_num
  linarith

theorem good3_justified : good3.Justified true :=
  ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [trio_value, trio_value]; norm_num [wGood3])
    · exact superior_irrefl _⟩

theorem good3_burden : MeasuresBurden good3 :=
  ⟨fun l m hm => by
    subst hm
    exact ⟨0, 1, by norm_num [wGood3]⟩⟩

theorem good3_agree : ChoosersAgree good3 :=
  ⟨fun l _ hm => by subst hm; exact Or.inl good3_prefers,
    fun _ _ _ => settled_of_finiteHorizon trio_finiteHorizon _ _⟩

theorem good_proportionate3 : BadMinority good3 ∧ good3.Proportionate true :=
  ⟨trio_badMinority, proportionate_of_justified good3_justified good3_burden.measuresMatter good3_agree⟩

def wConf3 : Bool × Bool → Fin 3 → ℝ
  | (false, false) => ![10, 10, 0]
  | (true, false) => ![40, 0, 0]
  | (false, true) => ![0, 40, 0]
  | (true, true) => ![25, 12, 0]

noncomputable abbrev conf3 : Contract trio := trioContract (Bool × Bool) wConf3 Bool confIn confWithout

theorem conf3_value (T : ℕ) (φ : ℝ → ℝ) (l : Bool × Bool) :
    conf3.value T φ l = 3 * (φ (wConf3 l 0) + φ (wConf3 l 1) + φ (wConf3 l 2)) := trio_value T φ l

theorem conf3_tt_justified : conf3.Justified (true, true) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact not_superior_of_lt chooser_id (.of_forall fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3])
  · exact not_superior_of_lt (chooser_min 10)
      (.of_forall fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3])
  · exact not_superior_of_lt (chooser_min 10)
      (.of_forall fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3])
  · exact superior_irrefl _

theorem conf3_ff_not_efficient : ¬ conf3.Efficient (false, false) := fun h =>
  h ⟨(true, true), Set.mem_univ _, fun _ b => by fin_cases b <;> norm_num [wConf3], 0, 0, by norm_num [wConf3]⟩

theorem conf3_tf_not_proportionate : ¬ conf3.Proportionate (true, false) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3, confWithout])
    (h false (by simp [confIn])).2.2

theorem conf3_ft_not_proportionate : ¬ conf3.Proportionate (false, true) := fun h =>
  not_prefers_of_lt (chooser_min 10) (fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3, confWithout])
    (h true (by simp [confIn])).2.2

theorem conf3_tt_not_proportionate : ¬ conf3.Proportionate (true, true) := fun h =>
  not_prefers_of_lt chooser_id (fun T => by rw [conf3_value, conf3_value]; norm_num [wConf3, confWithout])
    (h false (by simp [confIn])).2.2

theorem conf3_ff_proportionate : conf3.Proportionate (false, false) := fun m hm => by
  cases m <;> simp [confIn] at hm

theorem conf3_not_both (l : Bool × Bool) : ¬ (conf3.Proportionate l ∧ conf3.Efficient l) := by
  rintro ⟨hp, he⟩
  rcases l with ⟨_ | _, _ | _⟩
  · exact conf3_ff_not_efficient he
  · exact conf3_ft_not_proportionate hp
  · exact conf3_tf_not_proportionate hp
  · exact conf3_tt_not_proportionate hp

theorem conf3_justified_not_proportionate :
    conf3.Justified (true, true) ∧ ∀ l, conf3.Justified l → ¬ conf3.Proportionate l :=
  ⟨conf3_tt_justified, fun l h hp => conf3_not_both l ⟨hp, h.efficient⟩⟩

theorem conf3_no_principles (l : Bool × Bool) : ¬ Principles conf3 l :=
  fun h => conf3_not_both l ⟨h.proportionality, h.efficiency⟩

theorem conf3_rule_above_selects_waste :
    conf3.JustifiedWithin {l | conf3.Proportionate l} (false, false) ∧ ¬ conf3.Efficient (false, false) := by
  refine ⟨⟨Set.mem_univ _, conf3_ff_proportionate, fun l' _ hl' => ?_⟩, conf3_ff_not_efficient⟩
  rcases l' with ⟨_ | _, _ | _⟩
  · exact superior_irrefl _
  · exact absurd hl' conf3_ft_not_proportionate
  · exact absurd hl' conf3_tf_not_proportionate
  · exact absurd hl' conf3_tt_not_proportionate

theorem conf3_measuresMatter : MeasuresMatter conf3 :=
  ⟨fun l m hm hi => by
    have h00 := hi 0 0
    rcases l with ⟨_ | _, _ | _⟩ <;> cases m <;> simp [confIn] at hm <;>
      norm_num [confWithout, wConf3] at h00⟩

theorem conf3_proportionateV (l : Bool × Bool) (h : conf3.Justified l) : ProportionateV conf3 l :=
  proportionateV_of_justified h conf3_measuresMatter

theorem toys_badMinority : BadMinority split3 ∧ BadMinority idle3 ∧ BadMinority good3 ∧ BadMinority conf3 :=
  ⟨trio_badMinority, trio_badMinority, trio_badMinority, trio_badMinority⟩

end Three

abbrev St3 (n : ℕ) : Type := Fin 3 × Option (Fin (n + 1))

namespace Setting

variable {n : ℕ} (P : Setting n)

noncomputable def prob3 (s : St3 n) : ℝ := s.2.elim P.σ P.ρ

noncomputable def offense3 (L : Fin (n + 1) → ℝ) (s : St3 n) : Fin (n + 1) := s.2.elim (P.br L) id

noncomputable def wel3 (L : Fin (n + 1) → ℝ) (s : St3 n) (b : Fin 3) : ℝ :=
  if b = s.1 then -L (P.offense3 L s) else if b = s.1 + 1 then -P.harm (P.offense3 L s) else 0

theorem prob3_pos (s : St3 n) : 0 < P.prob3 s := by
  rcases s with ⟨j, _ | i⟩
  · exact P.σ_pos
  · exact P.ρ_pos i

open Classical in

noncomputable abbrev contract3 : Contract Three.trio :=
  Worlds.mkPers (kd := fun _ => .human) (hna := Three.human_not_animal) (Sched n) (St3 n) (Fin (n + 1)) P.prob3
    P.prob3_pos (fun s b => b = s.1) (fun s => ⟨s.1, rfl⟩) (fun s => ⟨s.1 + 1, Worlds.fin3_succ_ne s.1⟩)
    (fun b => ⟨⟨(b, none), rfl⟩, (b + 1, none), fun h => Worlds.fin3_succ_ne b h.symm⟩)
    (fun b b' => by
      rw [Finset.sum_filter, Finset.sum_filter]
      fin_cases b <;> fin_cases b' <;> simp [Fintype.sum_prod_type, prob3])
    (fun L s b => P.wel3 L.1 s b)
    (fun L s b => if b = s.1 then P.offense3 L.1 s else 0)
    (fun L s b a => if b = s.1 then P.gain a - L.1 a else -L.1 a + P.wel3 L.1 s b)
    (fun L s b => if b = s.1 then P.gain (P.offense3 L.1 s) else 0)
    (fun s b => b ≠ s.1 ∨ s.2 = none)
    (fun L s b => by
      split_ifs
      exacts [P.gain_nonneg _, le_rfl])
    (fun _ _ _ hb => ite_eq_right hb)
    (fun L s b => by
      split_ifs with h
      · simp only [wel3, h, ite_true]
        ring
      · rw [L.2.1]
        ring)
    (fun L s b hs a => by
      split_ifs with h
      · have h2 : s.2 = none := hs.resolve_left (not_not.2 h)
        have h3 : P.offense3 L.1 s = P.br L.1 := by simp [offense3, h2]
        rw [h3]
        exact P.br_best L.1 a
      · rw [L.2.1]
        linarith [L.2.2 a])
    (fun b => by
      have hρ : 0 ≤ ∑ i, P.ρ i := Finset.sum_nonneg fun i _ => (P.ρ_pos i).le
      rw [Finset.sum_filter]
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_option, prob3] <;>
        linarith [P.σ_pos])
    (fun _ _ => True)

theorem badMinority3 : BadMinority P.contract3 :=
  BadMinority.of_unique Worlds.mkPers_equalBadChance (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

theorem sum_wel3 (L : Fin (n + 1) → ℝ) (s : St3 n) (f : ℝ → ℝ) :
    ∑ b : Fin 3, f (P.wel3 L s b) = f (-L (P.offense3 L s)) + f (-P.harm (P.offense3 L s)) + f 0 := by
  rcases s with ⟨j, o⟩
  fin_cases j <;> simp [wel3, Fin.sum_univ_three] <;> ring

theorem value_eq3 (T : ℕ) (φ : ℝ → ℝ) (L : Sched n) :
    P.contract3.value T φ L = 3 * (P.σ * (φ (-L.1 (P.br L.1)) + φ (-P.harm (P.br L.1)) + φ 0) +
      ∑ i, P.ρ i * (φ (-L.1 i) + φ (-P.harm i) + φ 0)) := by
  show ∑ s : St3 n, ∑ b ∈ Three.trio.upto T, P.prob3 s * 1 * φ (P.wel3 L.1 s b) = _
  have h1 : ∀ s : St3 n, ∑ b ∈ Three.trio.upto T, P.prob3 s * 1 * φ (P.wel3 L.1 s b) =
      P.prob3 s * (φ (-L.1 (P.offense3 L.1 s)) + φ (-P.harm (P.offense3 L.1 s)) + φ 0) := by
    intro s
    rw [Worlds.upto_pers, ← P.sum_wel3 L.1 s φ, Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl fun s _ => h1 s, Fintype.sum_prod_type]
  simp [Fintype.sum_option, prob3, offense3]
  ring

theorem least_paretoBetter3 {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    P.contract3.ParetoBetter P.least L := by
  have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hL
  have hle : ∀ s b, P.wel3 L.1 s b ≤ P.wel3 P.least.1 s b := by
    rintro ⟨j, _ | i⟩ b
    · simp [wel3, offense3, hbr, P.br_gain, L.2.1, P.harm_zero, P.gain_zero]
    · by_cases hb : b = j
      · simp [wel3, offense3, hb]
        exact hL i
      · simp [wel3, offense3, hb]
  obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
    by_contra hc
    push Not at hc
    exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hL i)))
  exact ⟨hle, (0, some i), 0, by simp [wel3, offense3]; exact hi⟩

theorem not_justified_of_excess3 {L : Sched n} (hL : P.Deters L.1) (hne : L ≠ P.least) :
    ¬ P.contract3.Justified L :=
  fun h => h.efficient ⟨P.least, Set.mem_univ _, P.least_paretoBetter3 hL hne⟩

theorem eq_least_of_justified3 {L : Sched n} (h : P.contract3.Justified L) (hL : P.Deters L.1) :
    L = P.least := by
  by_contra hne
  exact P.not_justified_of_excess3 hL hne h

theorem util_lt3 (hD : P.DeterrencePays) {L : Sched n} (hne : L ≠ P.least) (T : ℕ) :
    P.contract3.value T id L < P.contract3.value T id P.least := by
  rw [P.value_eq3, P.value_eq3, least_val, P.br_gain, P.gain_zero, P.harm_zero]
  simp only [id, neg_zero, add_zero, mul_zero, zero_add]
  have hρ := P.ρ_pos
  by_cases hd : P.Deters L.1
  · have hbr : P.br L.1 = 0 := (P.br_eq_zero_iff L.2.1).2 hd
    rw [hbr, L.2.1, P.harm_zero, neg_zero, add_zero, mul_zero, zero_add]
    obtain ⟨i, hi⟩ : ∃ i, P.gain i < L.1 i := by
      by_contra hc
      push Not at hc
      exact hne (Subtype.ext (funext fun i => le_antisymm (hc i) (hd i)))
    have : ∑ i, P.ρ i * (-L.1 i + -P.harm i) < ∑ i, P.ρ i * (-P.gain i + -P.harm i) :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hd j]) (hρ j).le)
        ⟨i, mem_univ _, mul_lt_mul_of_pos_left (by linarith) (hρ i)⟩
    linarith
  · have hk : P.br L.1 ≠ 0 := fun h => hd ((P.br_eq_zero_iff L.2.1).1 h)
    have hD' := hD _ hk
    have h1 : ∑ i, P.ρ i * (-L.1 i + -P.harm i) ≤ ∑ i, P.ρ i * (-P.harm i) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [L.2.2 j]) (hρ j).le
    have h2 : ∑ i, P.ρ i * (-P.gain i + -P.harm i) = -(∑ i, P.ρ i * P.gain i) + ∑ i, P.ρ i * (-P.harm i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := L.2.2 (P.br L.1)
    have h4 := P.σ_pos
    nlinarith

theorem least_justified3 (hD : P.DeterrencePays) : P.contract3.Justified P.least := by
  refine ⟨Set.mem_univ _, fun L _ => ?_⟩
  by_cases hne : L = P.least
  · subst hne
    exact superior_irrefl _
  · exact not_superior_of_lt chooser_id (.of_forall (P.util_lt3 hD hne))

theorem veil_chooses_least3 (hD : P.DeterrencePays) :
    BadMinority P.contract3 ∧ P.contract3.Justified P.least ∧
    (∀ L : Sched n, P.contract3.Justified L → P.Deters L.1 → L = P.least) ∧
    (∀ L : Sched n, L ≠ P.least → ∀ T, P.contract3.value T id L < P.contract3.value T id P.least) :=
  ⟨P.badMinority3, P.least_justified3 hD, fun _ h hL => P.eq_least_of_justified3 h hL,
    fun _ hne T => P.util_lt3 hD hne T⟩

theorem uniform_not_justified3 (hg : StrictMono P.gain) (hn : 2 ≤ n) {L : Sched n} {S : ℝ} (hS : 0 < S)
    (hu : Uniform 0 S L.1) : ¬ P.contract3.Justified L := by
  intro hJ
  set i1 : Fin (n + 1) := ⟨1, by omega⟩ with hi1
  have h10 : i1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [i1] at this
  have hl0 : Fin.last n ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h1l : i1 < Fin.last n := by
    rw [Fin.lt_def, Fin.val_last]
    show 1 < n
    omega
  by_cases hd : P.Deters L.1
  · refine P.not_justified_of_excess3 hd (fun he => ?_) hJ
    have e1 : L.1 i1 = P.gain i1 := by rw [he]; rfl
    rw [hu i1 h10] at e1
    have e2 := hd (Fin.last n)
    rw [hu _ hl0] at e2
    linarith [hg h1l]
  · obtain ⟨i, hi⟩ : ∃ i, L.1 i < P.gain i := by
      by_contra hc
      push Not at hc
      exact hd hc
    have hi0 : i ≠ 0 := fun h => by
      rw [h, L.2.1, P.gain_zero] at hi
      exact lt_irrefl _ hi
    have hSl : S < P.gain (Fin.last n) := by
      rw [hu i hi0] at hi
      exact lt_of_lt_of_le hi (hg.monotone (Fin.le_last i))
    have hbr : P.br L.1 = Fin.last n := by
      refine P.br_eq_of_forall_lt L.1 fun k hk => ?_
      rw [hu _ hl0]
      by_cases hk0 : k = 0
      · rw [hk0, L.2.1, P.gain_zero]
        linarith
      · rw [hu k hk0]
        have := hg (lt_of_le_of_ne (Fin.le_last k) hk)
        linarith
    apply hJ.efficient
    refine ⟨worstOnly S hS.le (by omega), Set.mem_univ _, fun s b => ?_, (0, some i1), 0, ?_⟩
    · show P.wel3 L.1 s b ≤ P.wel3 (worstOnly S hS.le (by omega)).1 s b
      rcases s with ⟨j, _ | k⟩
      · by_cases hb : b = j
        · simp only [wel3, offense3, hb, ite_true, Option.elim, hbr, hu _ hl0]
          simp only [worstOnly]
          split_ifs <;> linarith
        · by_cases hb' : b = j + 1
          · subst hb'
            simp only [wel3, offense3, Worlds.fin3_succ_ne j, ite_false, ite_true, Option.elim, hbr]
            exact neg_le_neg (P.harm_mono.monotone (Fin.le_last _))
          · simp only [wel3, hb, hb', ite_false, le_refl]
      · by_cases hb : b = j
        · simp only [wel3, offense3, hb, ite_true, Option.elim, id, worstOnly]
          by_cases hkl : k = Fin.last n
          · rw [ite_eq_left hkl, hkl, hu _ hl0]
          · rw [ite_eq_right hkl]
            linarith [L.2.2 k]
        · simp only [wel3, offense3, hb, ite_false]
          exact le_rfl
    · show P.wel3 L.1 (0, some i1) 0 < P.wel3 (worstOnly S hS.le (by omega)).1 (0, some i1) 0
      simp only [wel3, offense3, ite_true, Option.elim, id, worstOnly, ite_eq_right (ne_of_lt h1l), hu i1 h10]
      linarith

theorem not_justified_of_above_harm3 (hgh : ∀ i, P.gain i ≤ P.harm i) {L : Sched n} (hL : P.Deters L.1)
    {i : Fin (n + 1)} (hi : P.harm i < L.1 i) : ¬ P.contract3.Justified L := by
  refine P.not_justified_of_excess3 hL fun he => ?_
  have : L.1 i = P.gain i := by rw [he]; rfl
  linarith [hgh i]

end Setting

theorem exNoD_noSanction_superior3 : exNoD.contract3.Superior (noSanction 1) exNoD.least := by
  have key : ∀ T φ, exNoD.contract3.value T φ (noSanction 1) - exNoD.contract3.value T φ exNoD.least =
      3 * (φ 0 - φ (-1)) := by
    intro T φ
    rw [exNoD.value_eq3, exNoD.value_eq3, exNoD_br, Setting.least_val, exNoD.br_gain]
    simp [exNoD, noSanction, Fin.sum_univ_two]
    ring
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · have h1 := key T φ
    have h2 := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  · have h1 := key T id
    simp only [id] at h1
    linarith

theorem exNoD_no_deterrence3 : BadMinority exNoD.contract3 ∧
    ¬ exNoD.DeterrencePays ∧ ∀ L : Sched 1, exNoD.Deters L.1 → ¬ exNoD.contract3.Justified L := by
  refine ⟨exNoD.badMinority3, exNoD_not_D, fun L hL hJ => ?_⟩
  by_cases hne : L = exNoD.least
  · subst hne
    exact hJ.2 _ (Set.mem_univ _) exNoD_noSanction_superior3
  · exact exNoD.not_justified_of_excess3 hL hne hJ

theorem exD_veil3 :
    BadMinority exD.contract3 ∧ exD.contract3.Justified exD.least ∧
    (∀ L : Sched 2, exD.contract3.Justified L → exD.Deters L.1 → L = exD.least) ∧
    IncreasingInHarm exD.harm exD.least.1 ∧ MarginalDeterrence exD.harm exD.least.1 :=
  ⟨exD.badMinority3, (exD.veil_chooses_least3 exD_D).2.1, (exD.veil_chooses_least3 exD_D).2.2.1,
    exD.least_increasing exD_gain.1, exD.least_marginal exD_gain.1⟩

theorem exD_split3 :
    BadMinority exD.contract3 ∧ exD.DeterrencePays ∧ ¬ exD.Deters exDL.1 ∧
    (∀ T, exD.contract3.value T id exDL < exD.contract3.value T id exD.least) ∧
    (∀ T, exD.contract3.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract3.value T (fun x => min x (-17 / 2)) exDL) ∧
    ¬ exD.contract3.Superior exD.least exDL := by
  have hmin : ∀ T, exD.contract3.value T (fun x => min x (-17 / 2)) exD.least <
      exD.contract3.value T (fun x => min x (-17 / 2)) exDL := fun T => by
    rw [exD.value_eq3, exD.value_eq3, exDL_br, Setting.least_val, exD.br_gain]
    norm_num [exD, exDL, Fin.sum_univ_succ, min_def]
  refine ⟨exD.badMinority3, exD_D, fun h => ?_, fun T => exD.util_lt3 exD_D (fun h => ?_) T, hmin,
    not_superior_of_lt (chooser_min _) (.of_forall hmin)⟩
  · have := h 1
    norm_num [exD, exDL] at this
  · have := congrArg (fun L : Sched 2 => L.1 1) h
    norm_num [exD, exDL] at this

theorem grade2_iff (eh L : Bool → ℝ) (hlt : eh false < eh true) :
    MarginalDeterrence eh L ↔ L false < L true := by
  rw [marginalDeterrence_iff]
  constructor
  · intro H
    exact H false true hlt
  · intro H a a' haa
    cases a <;> cases a'
    · exact absurd haa (lt_irrefl _)
    · exact H
    · exact absurd haa (not_lt.2 hlt.le)
    · exact absurd haa (lt_irrefl _)

end Lex.Proportionality
