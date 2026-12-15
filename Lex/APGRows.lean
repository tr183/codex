import Lex.APCommonFactor

open Finset Filter

namespace Lex
namespace APGRows

open Classical HybridRisk APBridge APBridgeII APCommonFactor

variable {W : World} {C : Contract W}

def CO (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ b, cap b → ConductOnly C (C.welfare l) b

def COAll (C : Contract W) (cap : W.Being → Prop) : Prop :=
  ∀ l ∈ C.feasible, CO C cap l

def Sep (C : Contract W) : Prop :=
  ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → s = s'

theorem co_of_sep (hs : Sep C) (cap : W.Being → Prop) (l : C.Law) : CO C cap l :=
  fun b _ => conductOnly_of_sep hs _ b

theorem coAll_of_sep (hs : Sep C) (cap : W.Being → Prop) : COAll C cap :=
  fun l _ => co_of_sep hs cap l

theorem co_of_sure {cap : W.Being → Prop} {l : C.Law} (h : ∀ b, cap b → ∀ s s', C.welfare l s b = C.welfare l s' b) :
    CO C cap l :=
  fun b hb s s' _ => h b hb s s'

section
variable {cap : W.Being → Prop}

theorem valueG_of_co {l : C.Law} (h : CO C cap l) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap (kG C) T φ (C.welfare l) = C.value T φ l :=
  valueF_of_onFactor (fun b hb => onFactorG_of_conduct (h b hb)) T φ

theorem value_le_valueG {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (l : C.Law) :
    C.value T φ l ≤ valueF C cap (kG C) T φ (C.welfare l) :=
  post_le_valueF hφ T (C.welfare l)

theorem superiorG_of_co_aux {l l' : C.Law} (h : C.Superior l l') (h' : CO C cap l') :
    SuperiorFL C cap (kG C) l l' :=
  superiorF_of_superiorP_onFactor (fun b hb => onFactorG_of_conduct (h' b hb)) h

theorem prefersG_of_co_aux {l l' : C.Law} (h : C.Prefers l l') (h' : CO C cap l') :
    PrefersFL C cap (kG C) l l' :=
  prefersF_of_prefersP_onFactor (fun b hb => onFactorG_of_conduct (h' b hb)) h

theorem prefers_of_prefersG {l l' : C.Law} (hl : CO C cap l) (h : PrefersFL C cap (kG C) l l') : C.Prefers l l' :=
  h.mono fun T hT φ hφ => by
    have e := valueG_of_co hl T φ
    have := hT φ hφ
    have := value_le_valueG (cap := cap) hφ T l'
    show C.value T φ l' ≤ C.value T φ l
    linarith

theorem superior_of_superiorG {l l' : C.Law} (hl : CO C cap l) (h : SuperiorFL C cap (kG C) l l') :
    C.Superior l l' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨prefers_of_prefersG hl h1, φ, hφ, h2.mono fun T hT => ?_⟩
  have e := valueG_of_co hl T φ
  have := value_le_valueG (cap := cap) hφ T l'
  show C.value T φ l' < C.value T φ l
  linarith

theorem justified_of_justifiedG {l : C.Law} (hl : CO C cap l) (h : JustifiedF C cap (kG C) l) : C.Justified l :=
  ⟨h.1, fun l' hl' hs => h.2 l' hl' (superiorG_of_co_aux hs hl)⟩

end

theorem superiorG_of_co (cap : W.Being → Prop) {l l' : C.Law} (h : C.Superior l l') :
    CO C cap l' → SuperiorFL C cap (kG C) l l' :=
  superiorG_of_co_aux h

theorem prefersG_of_co (cap : W.Being → Prop) {l l' : C.Law} (h : C.Prefers l l') :
    CO C cap l' → PrefersFL C cap (kG C) l l' :=
  prefersG_of_co_aux h

theorem not_superiorG_of_co (cap : W.Being → Prop) {l l' : C.Law} (h : ¬ C.Superior l l') :
    CO C cap l → ¬ SuperiorFL C cap (kG C) l l' :=
  fun hl hs => h (superior_of_superiorG hl hs)

theorem not_prefersG_of_co (cap : W.Being → Prop) {l l' : C.Law} (h : ¬ C.Prefers l l') :
    CO C cap l → ¬ PrefersFL C cap (kG C) l l' :=
  fun hl hs => h (prefers_of_prefersG hl hs)

theorem not_justifiedG_of_co (cap : W.Being → Prop) {l : C.Law} (h : ¬ C.Justified l) :
    CO C cap l → ¬ JustifiedF C cap (kG C) l :=
  fun hl hj => h (justified_of_justifiedG hl hj)

theorem justifiedG_of_co (cap : W.Being → Prop) {l : C.Law} (h : C.Justified l) :
    COAll C cap → JustifiedF C cap (kG C) l :=
  fun hall => ⟨h.1, fun l' hl' hs => h.2 l' hl' (superior_of_superiorG (hall l' hl') hs)⟩

theorem superiorG_iff_of_co (cap : W.Being → Prop) {l l' : C.Law} {P : Prop} (h : C.Superior l l' ↔ P) :
    CO C cap l → CO C cap l' → (SuperiorFL C cap (kG C) l l' ↔ P) :=
  fun hl hl' => Iff.trans ⟨superior_of_superiorG hl, fun hs => superiorG_of_co_aux hs hl'⟩ h

theorem prefersG_iff_of_co (cap : W.Being → Prop) {l l' : C.Law} {P : Prop} (h : C.Prefers l l' ↔ P) :
    CO C cap l → CO C cap l' → (PrefersFL C cap (kG C) l l' ↔ P) :=
  fun hl hl' => Iff.trans ⟨prefers_of_prefersG hl, fun hs => prefersG_of_co_aux hs hl'⟩ h

theorem justifiedG_iff_of_co (cap : W.Being → Prop) {l : C.Law} {P : Prop} (h : C.Justified l ↔ P) :
    CO C cap l → COAll C cap → (JustifiedF C cap (kG C) l ↔ P) :=
  fun hl hall => Iff.trans ⟨justified_of_justifiedG hl, fun hj => justifiedG_of_co cap hj hall⟩ h

theorem justifiedG_iff_iff_of_co (cap : W.Being → Prop) {l l' : C.Law} (h : C.Justified l ↔ C.Justified l') :
    CO C cap l → CO C cap l' → COAll C cap → (JustifiedF C cap (kG C) l ↔ JustifiedF C cap (kG C) l') :=
  fun hl hl' hall => (justifiedG_iff_of_co cap (h.trans (justifiedG_iff_of_co cap Iff.rfl hl' hall).symm) hl hall)

theorem superiorG_of_sep (cap : W.Being → Prop) (hs : Sep C) {l l' : C.Law} (h : C.Superior l l') :
    SuperiorFL C cap (kG C) l l' :=
  superiorG_of_co cap h (co_of_sep hs cap l')

theorem prefersG_of_sep (cap : W.Being → Prop) (hs : Sep C) {l l' : C.Law} (h : C.Prefers l l') :
    PrefersFL C cap (kG C) l l' :=
  prefersG_of_co cap h (co_of_sep hs cap l')

theorem not_superiorG_of_sep (cap : W.Being → Prop) (hs : Sep C) {l l' : C.Law} (h : ¬ C.Superior l l') :
    ¬ SuperiorFL C cap (kG C) l l' :=
  not_superiorG_of_co cap h (co_of_sep hs cap l)

theorem not_prefersG_of_sep (cap : W.Being → Prop) (hs : Sep C) {l l' : C.Law} (h : ¬ C.Prefers l l') :
    ¬ PrefersFL C cap (kG C) l l' :=
  not_prefersG_of_co cap h (co_of_sep hs cap l)

theorem not_justifiedG_of_sep (cap : W.Being → Prop) (hs : Sep C) {l : C.Law} (h : ¬ C.Justified l) :
    ¬ JustifiedF C cap (kG C) l :=
  not_justifiedG_of_co cap h (co_of_sep hs cap l)

theorem justifiedG_of_sep (cap : W.Being → Prop) (hs : Sep C) {l : C.Law} (h : C.Justified l) :
    JustifiedF C cap (kG C) l :=
  justifiedG_of_co cap h (coAll_of_sep hs cap)

theorem superiorG_iff_of_sep (cap : W.Being → Prop) (hs : Sep C) {l l' : C.Law} {P : Prop}
    (h : C.Superior l l' ↔ P) : SuperiorFL C cap (kG C) l l' ↔ P :=
  superiorG_iff_of_co cap h (co_of_sep hs cap l) (co_of_sep hs cap l')

theorem prefersG_iff_of_sep (cap : W.Being → Prop) (hs : Sep C) {l l' : C.Law} {P : Prop}
    (h : C.Prefers l l' ↔ P) : PrefersFL C cap (kG C) l l' ↔ P :=
  prefersG_iff_of_co cap h (co_of_sep hs cap l) (co_of_sep hs cap l')

theorem justifiedG_iff_of_sep (cap : W.Being → Prop) (hs : Sep C) {l : C.Law} {P : Prop}
    (h : C.Justified l ↔ P) : JustifiedF C cap (kG C) l ↔ P :=
  justifiedG_iff_of_co cap h (co_of_sep hs cap l) (coAll_of_sep hs cap)

theorem superiorG_of_le_lt (cap : W.Being → Prop) {l l' : C.Law} (hle : ∀ s b, C.welfare l' s b ≤ C.welfare l s b)
    (hlt : ∃ s b, C.welfare l' s b < C.welfare l s b) : SuperiorFL C cap (kG C) l l' :=
  superiorF_of_pareto hle hlt

theorem superiorG_of_paretoBetter (cap : W.Being → Prop) {l l' : C.Law} (h : C.ParetoBetter l l') :
    SuperiorFL C cap (kG C) l l' :=
  superiorF_of_pareto h.1 h.2

theorem not_justifiedG_of_le_lt (cap : W.Being → Prop) {l l' : C.Law}
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b)
    (hf : l' ∈ C.feasible) : ¬ JustifiedF C cap (kG C) l :=
  fun hj => hj.2 l' hf (superiorF_of_pareto hle hlt)

theorem not_justifiedG_of_paretoBetter (cap : W.Being → Prop) {l l' : C.Law} (h : C.ParetoBetter l' l)
    (hf : l' ∈ C.feasible) : ¬ JustifiedF C cap (kG C) l :=
  not_justifiedG_of_le_lt cap h.1 h.2 hf

theorem superiorG_of_harm (cap : W.Being → Prop) {l l' : C.Law} {k t : W.Being}
    (h : Contract.HarmInBadHands C l l' k t) : SuperiorFL C cap (kG C) l' l :=
  superiorFL_of_bad_harm h.actor h.victim_le h.victim_lt h.others_le

theorem not_justifiedG_of_harm (cap : W.Being → Prop) {l l' : C.Law} {k t : W.Being}
    (h : Contract.HarmInBadHands C l l' k t) (hf : l' ∈ C.feasible) : ¬ JustifiedF C cap (kG C) l :=
  fun hj => hj.2 l' hf (superiorG_of_harm cap h)

theorem prefersG_of_le (cap : W.Being → Prop) {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) :
    PrefersFL C cap (kG C) l l' :=
  Filter.Eventually.of_forall fun _ _ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (posF_mono hφ fun s => h s b) (C.chance_pos b).le

theorem not_superiorG_of_le (cap : W.Being → Prop) {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) :
    ¬ SuperiorFL C cap (kG C) l' l := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  have : valueF C cap (kG C) T φ (C.welfare l') ≤ valueF C cap (kG C) T φ (C.welfare l) :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (posF_mono hφ fun s => h s b) (C.chance_pos b).le
  linarith

theorem not_justifiedG_of_superiorG (cap : W.Being → Prop) {l l' : C.Law} (hf : l' ∈ C.feasible)
    (h : SuperiorFL C cap (kG C) l' l) : ¬ JustifiedF C cap (kG C) l :=
  fun hj => hj.2 l' hf h

theorem hyp_superior (cap : W.Being → Prop) {l l' : C.Law} (hco : CO C cap l) (hG : SuperiorFL C cap (kG C) l l') :
    C.Superior l l' :=
  superior_of_superiorG hco hG

theorem hyp_prefers (cap : W.Being → Prop) {l l' : C.Law} (hco : CO C cap l) (hG : PrefersFL C cap (kG C) l l') :
    C.Prefers l l' :=
  prefers_of_prefersG hco hG

theorem hyp_justified (cap : W.Being → Prop) {l : C.Law} (hco : CO C cap l) (hG : JustifiedF C cap (kG C) l) :
    C.Justified l :=
  justified_of_justifiedG hco hG

theorem hyp_not_superior (cap : W.Being → Prop) {l l' : C.Law} (hco : CO C cap l')
    (hG : ¬ SuperiorFL C cap (kG C) l l') : ¬ C.Superior l l' :=
  fun h => hG (superiorG_of_co cap h hco)

theorem hyp_not_prefers (cap : W.Being → Prop) {l l' : C.Law} (hco : CO C cap l')
    (hG : ¬ PrefersFL C cap (kG C) l l') : ¬ C.Prefers l l' :=
  fun h => hG (prefersG_of_co cap h hco)

theorem hyp_not_justified (cap : W.Being → Prop) {l : C.Law} (hco : COAll C cap)
    (hG : ¬ JustifiedF C cap (kG C) l) : ¬ C.Justified l :=
  fun h => hG (justifiedG_of_co cap h hco)

theorem justifiedG_congr (cap : W.Being → Prop) {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) :
    JustifiedF C cap (kG C) l ↔ JustifiedF C cap (kG C) l' := by
  have e : C.welfare l' = C.welfare l := funext fun s => funext fun b => h s b
  unfold JustifiedF SuperiorFL
  rw [e]
  exact ⟨fun h => ⟨hf', h.2⟩, fun h => ⟨hf, h.2⟩⟩

section Nature
variable {cap : W.Being → Prop}

theorem valueG_eq_of_indep (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (hi : ∀ b, cap b → ∀ s, cmean C (kG C) (C.welfare l) s b = ex C (C.welfare l) b)
    (hi' : ∀ b, cap b → ∀ s, cmean C (kG C) (C.welfare l') s b = ex C (C.welfare l') b)
    (hm : ∀ b, cap b → ex C (C.welfare l) b = ex C (C.welfare l') b)
    (hnc : ∀ b, ¬ cap b → ∀ s, C.welfare l s b = C.welfare l' s b) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap (kG C) T φ (C.welfare l) = valueF C cap (kG C) T φ (C.welfare l') := by
  unfold valueF
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : cap b
  · rw [posF_of_indep hP hb (hi b hb), posF_of_indep hP hb (hi' b hb)]
    simp only [pos, hb, ite_true, hm b hb]
  · simp only [posF, hb, ite_false, hnc b hb]

theorem tieG_of_indep (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (hi : ∀ b, cap b → ∀ s, cmean C (kG C) (C.welfare l) s b = ex C (C.welfare l) b)
    (hi' : ∀ b, cap b → ∀ s, cmean C (kG C) (C.welfare l') s b = ex C (C.welfare l') b)
    (hm : ∀ b, cap b → ex C (C.welfare l) b = ex C (C.welfare l') b)
    (hnc : ∀ b, ¬ cap b → ∀ s, C.welfare l s b = C.welfare l' s b) :
    PrefersFL C cap (kG C) l l' ∧ PrefersFL C cap (kG C) l' l ∧
      ¬ SuperiorFL C cap (kG C) l l' ∧ ¬ SuperiorFL C cap (kG C) l' l := by
  have e := valueG_eq_of_indep hP hi hi' hm hnc
  refine ⟨Filter.Eventually.of_forall fun T φ _ => (e T φ).ge, Filter.Eventually.of_forall fun T φ _ => (e T φ).le,
    ?_, ?_⟩
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [e T φ] at hT; exact lt_irrefl _ hT
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [e T φ] at hT; exact lt_irrefl _ hT

theorem superior_of_fullInsurance_nature (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / Contract.mass C)
    (hi : ∀ b, cap b → ∀ s, cmean C (kG C) (C.welfare l) s b = ex C (C.welfare l) b)
    (hnc : ∀ b, ¬ cap b → ∀ s, C.welfare l s b = C.welfare l' s b) :
    ¬ SuperiorFL C cap (kG C) l' l ∧ ¬ SuperiorFL C cap (kG C) l l' := by
  have hm1 : Contract.mass C = 1 := hP
  have hsure : ∀ b s, C.welfare l' s b = ex C (C.welfare l) b := fun b s => by
    rw [h s b, hm1, div_one]; rfl
  have hex : ∀ b, ex C (C.welfare l') b = ex C (C.welfare l) b := fun b => by
    unfold ex; simp only [hsure b]; rw [← Finset.sum_mul, hP, one_mul]; rfl
  have hi' : ∀ b, cap b → ∀ s, cmean C (kG C) (C.welfare l') s b = ex C (C.welfare l') b :=
    fun b _ s => indep_of_sure hP (fun s s' => by rw [hsure b s, hsure b s']) s
  obtain ⟨-, -, h1, h2⟩ := tieG_of_indep (cap := cap) hP hi hi' (fun b _ => (hex b).symm) hnc
  exact ⟨h2, h1⟩

end Nature

syntax "apg_sep_core" : tactic
macro_rules
  | `(tactic| apg_sep_core) => `(tactic| first
      | (intro s s' h; obtain ⟨a, ha⟩ := Contract.some_bad _ s; have ha' := (h a).1 ha;
         first
          | (simp_all; done)
          | (subst_vars; rfl)
          | omega
          | (simp_all [Worlds.oneBad]; done)
          | (revert s s' a; decide))
      | decide)

syntax "apg_pareto" : tactic
macro_rules
  | `(tactic| apg_pareto) => `(tactic| first
      | exact superiorG_of_le_lt _ (by assumption) (by assumption)
      | exact superiorG_of_paretoBetter _ (by assumption)
      | exact superiorG_of_harm _ (by assumption)
      | exact prefersG_of_le _ (by assumption)
      | exact not_superiorG_of_le _ (by assumption)
      | (apply not_justifiedG_of_le_lt <;> assumption)
      | (apply not_justifiedG_of_paretoBetter <;> assumption)
      | (apply not_justifiedG_of_harm <;> assumption))

syntax "apg_co" : tactic
macro_rules
  | `(tactic| apg_co) => `(tactic| first
      | (intro b _ s s' _; rfl)
      | (intro b _ s s' _; simp only [*]; done)
      | (intro l _ b _ s s' _; rfl))

namespace Meta
open Lean Meta Elab Term Tactic Command

inductive Kind | sup | nsup | pref | npref | just | njust
  deriving Inhabited, BEq, Repr

def isVerdict (e : Expr) : Bool :=
  e.isAppOfArity ``Lex.Contract.Superior 4 || e.isAppOfArity ``Lex.Contract.Prefers 4 ||
    e.isAppOfArity ``Lex.Contract.Justified 3

def hasVerdict (e : Expr) : Bool := (e.find? isVerdict).isSome

def kindOf (P : Expr) : Option (Kind × Expr) :=
  let P := P.consumeMData
  if P.isAppOfArity ``Lex.Contract.Superior 4 then some (.sup, P.getArg! 1)
  else if P.isAppOfArity ``Lex.Contract.Prefers 4 then some (.pref, P.getArg! 1)
  else if P.isAppOfArity ``Lex.Contract.Justified 3 then some (.just, P.getArg! 1)
  else if P.isAppOfArity ``Not 1 then
    let Q := (P.getArg! 0).consumeMData
    if Q.isAppOfArity ``Lex.Contract.Superior 4 then some (.nsup, Q.getArg! 1)
    else if Q.isAppOfArity ``Lex.Contract.Prefers 4 then some (.npref, Q.getArg! 1)
    else if Q.isAppOfArity ``Lex.Contract.Justified 3 then some (.njust, Q.getArg! 1)
    else none
  else none

def sepLemma : Kind → Name
  | .sup => ``superiorG_of_sep | .nsup => ``not_superiorG_of_sep | .pref => ``prefersG_of_sep
  | .npref => ``not_prefersG_of_sep | .just => ``justifiedG_of_sep | .njust => ``not_justifiedG_of_sep

def coLemma : Kind → Name
  | .sup => ``superiorG_of_co | .nsup => ``not_superiorG_of_co | .pref => ``prefersG_of_co
  | .npref => ``not_prefersG_of_co | .just => ``justifiedG_of_co | .njust => ``not_justifiedG_of_co

def tryTac (ty : Expr) (tac : TSyntax `tactic) : TermElabM (Option Expr) := do
  let s ← saveState
  try
    let nErr := (← Core.getMessageLog).toList.length
    let mv ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← Term.withoutErrToSorry <| Tactic.run mv.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
    let errs := (← Core.getMessageLog).toList.drop nErr |>.filter (·.severity == .error)
    if gs.isEmpty && errs.isEmpty then
      let pf ← instantiateMVars mv
      if pf.hasMVar || pf.hasSorry then s.restore; return none
      return some pf
    else s.restore; return none
  catch _ => s.restore; return none

def sepTac (C : Expr) : TermElabM (TSyntax `tactic) := do
  match C.getAppFn.constName? with
  | some c =>
    let id := mkIdent c
    `(tactic| first
        | apg_sep_core
        | (intro s s' h; obtain ⟨a, ha⟩ := Contract.some_bad _ s; have ha' := (h a).1 ha;
           simp only [$id:ident] at ha ha';
           (first | (simp_all; done) | (subst_vars; rfl) | omega | (simp_all [Worlds.oneBad]; done))))
  | none => `(tactic| apg_sep_core)

def proveSep (C : Expr) : TermElabM (Option Expr) := do
  if C.hasFVar then return none
  let ty ← mkAppM ``Sep #[C]
  tryTac ty (← sepTac C)

def unfoldProof (e : Expr) : MetaM (Option Expr) := do
  let f := e.getAppFn
  let some n := f.constName? | return none
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | return none
  return some ((v.instantiateLevelParams ci.levelParams f.constLevels!).beta e.getAppArgs)

partial def subApps (e : Expr) : StateM (Array Expr × Nat) Unit := do
  let (_, n) ← get
  if n > 20000 then return
  modify fun (a, n) => (a, n + 1)
  match e with
  | .app .. =>
    if e.isAppOfArity ``letFun 4 then
      subApps ((e.getArg! 3).beta #[e.getArg! 2]); return
    if !e.hasLooseBVars && e.getAppFn.isConst then modify fun (a, n) => (a.push e, n)
    let f := e.getAppFn
    unless f.isConst do subApps f
    for a in e.getAppArgs do subApps a
  | .lam _ _ b _ => subApps b
  | .letE _ _ v b _ => do subApps v; subApps (b.instantiate1 v)
  | .mdata _ b => subApps b
  | .proj _ _ b => subApps b
  | _ => pure ()

def isLexThm (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i.toNat]!
  return (`Lex).isPrefixOf m && (← getConstInfo n).isThm

mutual

partial def uncondG (k : Kind) (C P : Expr) (val? : Option Expr) (cap : Expr) (depth : Nat) :
    TermElabM (Option (Expr × String)) := do
  let kGC ← mkAppM ``kG #[C]
  let G ← match k with
    | .sup => mkAppM ``SuperiorFL #[C, cap, kGC, P.getArg! 2, P.getArg! 3]
    | .pref => mkAppM ``PrefersFL #[C, cap, kGC, P.getArg! 2, P.getArg! 3]
    | .just => mkAppM ``JustifiedF #[C, cap, kGC, P.getArg! 2]
    | .nsup => mkAppM ``Not #[← mkAppM ``SuperiorFL #[C, cap, kGC, (P.getArg! 0).getArg! 2, (P.getArg! 0).getArg! 3]]
    | .npref => mkAppM ``Not #[← mkAppM ``PrefersFL #[C, cap, kGC, (P.getArg! 0).getArg! 2, (P.getArg! 0).getArg! 3]]
    | .njust => mkAppM ``Not #[← mkAppM ``JustifiedF #[C, cap, kGC, (P.getArg! 0).getArg! 2]]
  if let some p ← tryTac G (← `(tactic| apg_pareto)) then return some (p, "pareto")
  let some val := val? | return none
  let (_, (cands, _)) := Id.run ((subApps val).run (#[], 0))
  let mut tried := 0
  for e in cands.reverse do
    if tried > 40 then break
    let some h := e.getAppFn.constName? | continue
    let leaf := h == ``Lex.Contract.superior_of_paretoBetter || h == ``Lex.Contract.HarmInBadHands.superior ||
      h == ``Lex.Contract.not_justified_of_better || h == ``Lex.Contract.HarmInBadHands.not_justified ||
      h == ``Lex.Contract.prefers_of_le || h == ``Lex.Contract.not_superior_of_le
    unless leaf || (← isLexThm h) do continue
    let s ← saveState
    try
      let t ← instantiateMVars (← inferType e)
      let some (k', C') := kindOf t | s.restore; continue
      unless k' == k || (k == .njust && k' == .sup) do s.restore; continue
      unless ← withReducible (isDefEq C' C) do s.restore; continue
      tried := tried + 1

      let g? : Option Expr ← do
        let args := e.getAppArgs
        if h == ``Lex.Contract.superior_of_paretoBetter then
          some <$> mkAppM ``superiorG_of_paretoBetter #[cap, args.back!]
        else if h == ``Lex.Contract.HarmInBadHands.superior then
          some <$> mkAppM ``superiorG_of_harm #[cap, args.back!]
        else if h == ``Lex.Contract.not_justified_of_better then
          some <$> mkAppM ``not_justifiedG_of_le_lt #[cap, args[args.size - 2]!, args[args.size - 1]!,
            args[args.size - 3]!]
        else if h == ``Lex.Contract.prefers_of_le then
          some <$> mkAppM ``prefersG_of_le #[cap, args.back!]
        else if h == ``Lex.Contract.not_superior_of_le then
          some <$> mkAppM ``not_superiorG_of_le #[cap, args.back!]
        else if h == ``Lex.Contract.HarmInBadHands.not_justified then
          some <$> mkAppM ``not_justifiedG_of_harm #[cap, args[args.size - 2]!, args[args.size - 1]!]
        else if depth > 0 && (← deriveUncond h (depth - 1)) then
          let hu := h.appendAfter "_Gu"
          pure (some (mkApp (mkAppN (mkConst hu e.getAppFn.constLevels!) args) cap))
        else pure none
      let some g := g? | s.restore; continue
      let tg ← inferType g
      if ← isDefEq tg G then return some (g, "mined")

      if k == .njust && k' == .sup then
        let l := (P.getArg! 0).getArg! 2
        if ← isDefEq (t.getArg! 3) l then
          let hf ← mkFreshExprMVar (← mkAppM ``Membership.mem #[← mkAppM ``Lex.Contract.feasible #[C], t.getArg! 2])
          let fs ← tryTac (← inferType hf) (← `(tactic| assumption))
          if let some f := fs then
            return some (← mkAppM ``not_justifiedG_of_superiorG #[cap, f, g], "mined")
      s.restore
    catch _ => s.restore

  let s ← saveState
  try
    if ← isDefEq (← inferType val) P then
      let inner := match k with
        | .nsup | .npref | .njust => (P.consumeMData.getArg! 0).consumeMData
        | _ => P.consumeMData
      let innerG := match k with
        | .nsup | .npref | .njust => G.getArg! 0
        | _ => G
      let val' ← Meta.transform val (post := fun (e : Expr) => show TermElabM TransformStep from do
        if e == inner then return .done innerG
        let some h := e.getAppFn.constName? | return .continue
        let args := e.getAppArgs
        let lv := e.getAppFn.constLevels!
        let at3 (n : Name) (extra : Array Expr) : Expr :=
          mkAppN (mkConst n lv) (#[args[0]!, args[1]!, cap] ++ extra)
        if h == ``Lex.Contract.superior_of_paretoBetter && args.size == 5 then
          return .done (at3 ``superiorG_of_paretoBetter #[args[2]!, args[3]!, args[4]!])
        if h == ``Lex.Contract.prefers_of_le && args.size == 5 then
          return .done (at3 ``prefersG_of_le #[args[2]!, args[3]!, args[4]!])
        if h == ``Lex.Contract.not_superior_of_le && args.size == 5 then
          return .done (at3 ``not_superiorG_of_le #[args[2]!, args[3]!, args[4]!])
        if h == ``Lex.Contract.HarmInBadHands.superior && args.size == 7 then
          return .done (at3 ``superiorG_of_harm #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!])
        if h == ``Lex.Contract.not_justified_of_better && args.size == 7 then
          return .done (at3 ``not_justifiedG_of_le_lt #[args[2]!, args[3]!, args[5]!, args[6]!, args[4]!])
        if h == ``Lex.Contract.HarmInBadHands.not_justified && args.size == 8 then
          return .done (at3 ``not_justifiedG_of_harm #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!])
        if depth > 0 && (← isLexThm h) then
          let ci ← getConstInfo h
          let n ← forallTelescope ci.type fun xs P' => return (xs.size, (kindOf P').isSome)
          if n.2 && args.size == n.1 && (← deriveUncond h (depth - 1)) then
            return .done (mkApp (mkAppN (mkConst (h.appendAfter "_Gu") lv) args) cap)
        return .continue)
      let val' ← instantiateMVars val'
      Meta.check val'
      if ← isDefEq (← inferType val') G then return some (val', "ported")
    s.restore
  catch _ => s.restore
  return none

partial def deriveUncond (T : Name) (depth : Nat) : TermElabM Bool := do
  let nu := T.appendAfter "_Gu"
  if (← getEnv).contains nu then return true
  let ci ← getConstInfo T
  let lvls := ci.levelParams.map mkLevelParam
  let r ← forallTelescope ci.type fun xs P => do
    let some (k, C) := kindOf P | return none
    let core := mkAppN (mkConst T lvls) xs
    let val? ← unfoldProof core
    let W := (← inferType C).getArg! 0
    let capTy ← mkArrow (mkApp (mkConst ``Lex.World.Being) W) (mkSort Level.zero)
    withLocalDeclD `cap capTy fun cap => do
      match ← uncondG k C P val? cap depth with
      | some (p, _) => return some (← instantiateMVars (← mkLambdaFVars (xs.push cap) p))
      | none => return none
  match r with
  | none => return false
  | some pf =>
    if pf.hasMVar then return false
    let ty ← instantiateMVars (← inferType pf)
    try
      addDecl (Declaration.thmDecl { name := nu, levelParams := ci.levelParams, type := ty, value := pf })
      return true
    catch _ => return false

end

def verdictG (k : Kind) (C P pf : Expr) (val? : Option Expr) : TermElabM (Option (Expr × String)) := do
  let W := (← inferType C).getArg! 0
  let capTy ← mkArrow (mkApp (mkConst ``Lex.World.Being) W) (mkSort Level.zero)
  withLocalDeclD `cap capTy fun cap => do

    if let some hs ← proveSep C then
      let p ← mkAppM (sepLemma k) #[cap, hs, pf]
      return some (← mkLambdaFVars #[cap] p, "sep")

    let co ← mkAppM (coLemma k) #[cap, pf]
    let coTy ← whnfR (← inferType co)
    let dom := coTy.bindingDomain!

    if let some (p, r) ← uncondG k C P val? cap 3 then
      return some (← mkLambdaFVars #[cap] p, r)

    if let some h ← tryTac dom (← `(tactic| apg_co)) then
      return some (← mkLambdaFVars #[cap] (mkApp co h), "co-proved")

    return some (← mkLambdaFVars #[cap] co, if C.hasFVar then "co" else "co*")

def iffLemma (sep : Bool) : Kind → Option Name
  | .sup => some (if sep then ``superiorG_iff_of_sep else ``superiorG_iff_of_co)
  | .pref => some (if sep then ``prefersG_iff_of_sep else ``prefersG_iff_of_co)
  | .just => some (if sep then ``justifiedG_iff_of_sep else ``justifiedG_iff_of_co)
  | _ => none

partial def tr (P pf : Expr) (val? : Option Expr := none) : StateT (Array String) TermElabM (Option Expr) := do
  let P ← instantiateMVars P
  if !hasVerdict P then return some pf
  if let some (k, C) := kindOf P then
    match ← verdictG k C P pf val? with
    | some (p, r) => modify (·.push r); return some p
    | none => return none
  let P' := P.consumeMData
  if P'.isAppOfArity ``And 2 then
    let a := P'.getArg! 0; let b := P'.getArg! 1
    let (va, vb) := match val? with
      | some v => if v.isAppOfArity ``And.intro 4 then (some (v.getArg! 2), some (v.getArg! 3)) else (val?, val?)
      | none => (none, none)
    let some pa ← tr a (← mkAppM ``And.left #[pf]) va | return none
    let some pb ← tr b (← mkAppM ``And.right #[pf]) vb | return none
    return some (← mkAppM ``And.intro #[pa, pb])
  if P'.isAppOfArity ``Or 2 then
    let a := P'.getArg! 0; let b := P'.getArg! 1
    let r ← withLocalDeclD `ha a fun ha => do
      let some pa ← tr a ha | return none
      let ta ← inferType pa
      withLocalDeclD `hb b fun hb => do
        let some pb ← tr b hb | return none
        let tb ← inferType pb
        let inl ← mkLambdaFVars #[ha] (← mkAppOptM ``Or.inl #[ta, tb, pa])
        let inr ← mkLambdaFVars #[hb] (← mkAppOptM ``Or.inr #[ta, tb, pb])
        return some (← mkAppOptM ``Or.elim #[a, b, ← mkAppM ``Or #[ta, tb], pf, inl, inr])
    return r
  if P'.isAppOfArity ``Exists 2 then
    let α := P'.getArg! 0; let p := P'.getArg! 1
    let r ← withLocalDeclD `x α fun x => do
      let body := (mkApp p x).headBeta
      withLocalDeclD `hx body fun hx => do
        let some pb ← tr body hx | return none
        let tb ← inferType pb
        let p' ← mkLambdaFVars #[x] tb
        let intro ← mkAppOptM ``Exists.intro #[α, p', x, pb]
        let f ← mkLambdaFVars #[x, hx] intro
        let goal ← mkAppOptM ``Exists #[α, p']
        return some (← mkAppOptM ``Exists.elim #[α, p, goal, pf, f])
    return r
  if P'.isAppOfArity ``Iff 2 then
    let a := P'.getArg! 0; let b := P'.getArg! 1
    if hasVerdict b then

      let some (.just, C) := kindOf a | return none
      let some (.just, _) := kindOf b | return none
      let W := (← inferType C).getArg! 0
      let capTy ← mkArrow (mkApp (mkConst ``Lex.World.Being) W) (mkSort Level.zero)
      let r ← withLocalDeclD `cap capTy fun cap => do
        let ja ← mkAppM ``JustifiedF #[C, cap, ← mkAppM ``kG #[C], a.getArg! 2]
        let jb ← mkAppM ``JustifiedF #[C, cap, ← mkAppM ``kG #[C], b.getArg! 2]
        let G ← mkAppM ``Iff #[ja, jb]
        let some p ← tryTac G (← `(tactic| first
            | exact justifiedG_congr _ (by assumption) (by assumption) (by assumption)
            | exact justifiedG_congr _ (by assumption) (by assumption) (fun s b => (by assumption : ∀ s b, _ = _) s b |>.symm))) | return none
        return some (← mkLambdaFVars #[cap] p)
      match r with
      | some p => modify (·.push "congr"); return some p
      | none =>
        let r2 ← withLocalDeclD `cap capTy fun cap => do
          return some (← mkLambdaFVars #[cap] (← mkAppM ``justifiedG_iff_iff_of_co #[cap, pf]))
        match r2 with
        | some p => modify (·.push "co-iff"); return some p
        | none => return none
    let some (k, C) := kindOf a | return none
    if k == .nsup || k == .npref || k == .njust then return none
    let W := (← inferType C).getArg! 0
    let capTy ← mkArrow (mkApp (mkConst ``Lex.World.Being) W) (mkSort Level.zero)
    let r ← withLocalDeclD `cap capTy fun cap => do
      if let some hs ← proveSep C then
        let some n := iffLemma true k | return none
        return some (← mkLambdaFVars #[cap] (← mkAppM n #[cap, hs, pf]), "sep-iff")
      let some n := iffLemma false k | return none
      return some (← mkLambdaFVars #[cap] (← mkAppM n #[cap, pf]), "co-iff")
    match r with
    | some (p, s) => modify (·.push s); return some p
    | none => return none
  if P'.isForall then
    let r ← forallBoundedTelescope P' (some 1) fun xs body => do
      let some pb ← tr body (mkAppN pf xs) | return none
      return some (← mkLambdaFVars xs pb)
    return r
  return none

def hypLemma : Kind → Name
  | .sup => ``hyp_superior | .nsup => ``hyp_not_superior | .pref => ``hyp_prefers
  | .npref => ``hyp_not_prefers | .just => ``hyp_justified | .njust => ``hyp_not_justified

partial def hypTr (xs : Array Expr) (i : Nat) (bs args : Array Expr) (k : Array Expr → Array Expr → TermElabM α) :
    TermElabM α := do
  if h : i < xs.size then
    let x := xs[i]
    let t ← instantiateMVars (← inferType x)
    match kindOf t with
    | some (kd, C) =>
      let W := (← inferType C).getArg! 0
      let capTy ← mkArrow (mkApp (mkConst ``Lex.World.Being) W) (mkSort Level.zero)
      withLocalDeclD `cap capTy fun cap => do
        let lem ← mkConstWithFreshMVarLevels (hypLemma kd)
        let (mvs, _, ty) ← forallMetaTelescopeReducing (← inferType lem)
        unless ← isDefEq ty t do throwError "hyp"
        unless ← isDefEq mvs[2]! cap do throwError "hyp cap"
        let tco ← instantiateMVars (← inferType mvs[mvs.size - 2]!)
        let tG ← instantiateMVars (← inferType mvs[mvs.size - 1]!)
        withLocalDeclD `hco tco fun hco => withLocalDeclD `hG tG fun hG => do
          let a ← instantiateMVars (mkAppN lem (mvs.pop.pop.push hco |>.push hG))
          hypTr xs (i + 1) (bs ++ #[cap, hco, hG]) (args.push a) k
    | none => hypTr xs (i + 1) (bs.push x) (args.push x) k
  else k bs args

def deriveOne (n : Name) : TermElabM Unit := do
  let ci ← getConstInfo n
  let lvls := ci.levelParams.map mkLevelParam
  let res ← forallTelescope ci.type fun xs P => do
    let nh := (← xs.filterM fun x => return (kindOf (← inferType x)).isSome).size
    if !hasVerdict P && nh == 0 then return (none, #["skip"])
    hypTr xs 0 #[] #[] fun bs args => do
      let core := mkAppN (mkConst n lvls) args
      let val? ← unfoldProof core
      let (r, routes) ← (tr P core val?).run #[]
      let routes := if nh > 0 then routes.push s!"hyp{nh}" else routes
      match r with
      | none => return (none, #["fail"])
      | some pf =>
        let pf ← instantiateMVars (← mkLambdaFVars bs pf)
        return (some pf, routes)
  match res with
  | (none, rs) =>
    if rs == #["skip"] then logInfo m!"APG-SKIP {n}" else logInfo m!"APG-FAIL {n}"
  | (some pf, routes) =>
    let ty ← instantiateMVars (← inferType pf)
    let nG := n.appendAfter "_G"
    if pf.hasMVar || ty.hasMVar then logInfo m!"APG-FAIL {n} (metavariables)"; return
    try
      addDecl (Declaration.thmDecl { name := nG, levelParams := ci.levelParams, type := ty, value := pf })
      logInfo m!"APG {n} : {String.intercalate " " routes.toList}"
    catch e =>
      logInfo m!"APG-FAIL {n} (kernel: {← e.toMessageData.toString})"

elab "apg_derive " ids:ident* : command => liftTermElabM do
  for id in ids do
    let n? ← try some <$> realizeGlobalConstNoOverloadWithInfo id catch _ => pure none
    match n? with
    | none => logInfo m!"APG-FAIL {id.getId} (unknown)"
    | some n =>
      try deriveOne n catch e => logInfo m!"APG-FAIL {n} ({← e.toMessageData.toString})"

end Meta

end APGRows
end Lex
