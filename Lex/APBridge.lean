import Lex.HybridRisk
import Lex.General.Cascade

open Finset Filter

namespace Lex
namespace APBridge

open Classical Contract HybridRisk

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

def NoOwnRisk (C : Contract W) (cap : W.Being → Prop) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ b, cap b → (∀ s, w s b = w' s b) ∨ ((∀ s s', w s b = w s' b) ∧ (∀ s s', w' s b = w' s' b))

theorem NoOwnRisk.symm {w w' : C.State → W.Being → ℝ} (h : NoOwnRisk C cap w w') : NoOwnRisk C cap w' w :=
  fun b hb => (h b hb).imp (fun e s => (e s).symm) And.symm

theorem noOwnRisk_of_sure {w w' : C.State → W.Being → ℝ} (hw : SureAt C cap w) (hw' : SureAt C cap w') :
    NoOwnRisk C cap w w' :=
  fun b hb => Or.inr ⟨hw b hb, hw' b hb⟩

theorem noOwnRisk_of_same {w w' : C.State → W.Being → ℝ} (h : ∀ b, cap b → ∀ s, w s b = w' s b) :
    NoOwnRisk C cap w w' :=
  fun b hb => Or.inl (h b hb)

theorem noOwnRisk_refl (w : C.State → W.Being → ℝ) : NoOwnRisk C cap w w := fun _ _ => Or.inl fun _ => rfl

theorem noOwnRisk_none (w w' : C.State → W.Being → ℝ) : NoOwnRisk C (fun _ => False) w w' := fun _ hb => hb.elim

theorem pos_sub (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ} (h : NoOwnRisk C cap w w')
    (φ : ℝ → ℝ) (b : W.Being) :
    pos C cap φ w b - pos C cap φ w' b =
      ∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b) := by
  by_cases hb : cap b
  · rcases h b hb with e | ⟨h1, h2⟩
    · simp only [pos, hb, ite_true, ex, e, sub_self]
    · rw [pos_of_sure hP (fun _ => h1), pos_of_sure hP (fun _ => h2)]
  · simp only [pos, hb, ite_false]

theorem valueH_sub (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ} (h : NoOwnRisk C cap w w')
    (T : ℕ) (φ : ℝ → ℝ) :
    valueH C cap T φ w - valueH C cap T φ w' = Contract.valueP C T φ w - Contract.valueP C T φ w' := by
  rw [VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings]
  unfold valueH
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub, pos_sub hP h]

theorem prefersH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (h : NoOwnRisk C cap w w') : PrefersH C cap w w' ↔ Contract.PrefersP C w w' := by
  unfold PrefersH Contract.PrefersP
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have e := valueH_sub hP h T φ
  constructor <;> intro hle <;> linarith

theorem superiorH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (h : NoOwnRisk C cap w w') : SuperiorH C cap w w' ↔ Contract.SuperiorP C w w' := by
  unfold SuperiorH Contract.SuperiorP
  refine and_congr (prefersH_iff hP h) (exists_congr fun φ => and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)))
  have e := valueH_sub hP h T φ
  constructor <;> intro hlt <;> linarith

theorem valueH_id (T : ℕ) (w : C.State → W.Being → ℝ) : valueH C cap T id w = Contract.valueP C T id w := by
  rw [VeilRobust.valueP_eq_beings]
  unfold valueH
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pos ex
  split_ifs <;> rfl

theorem prefersP_of_prefersH_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (hw : SureAt C cap w) (h : PrefersH C cap w w') : Contract.PrefersP C w w' :=
  h.mono fun T hT φ hφ => by
    have := post_le_hybrid (cap := cap) hP hφ T w'
    rw [← valueH_sure hP hw T φ]; exact this.trans (hT φ hφ)

theorem superiorP_of_superiorH_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {w w' : C.State → W.Being → ℝ}
    (hw : SureAt C cap w) (h : SuperiorH C cap w w') : Contract.SuperiorP C w w' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨prefersP_of_prefersH_sure hP hw h1, φ, hφ, h2.mono fun T hT => ?_⟩
  have := post_le_hybrid (cap := cap) hP hφ T w'
  rw [← valueH_sure hP hw T φ]; exact lt_of_le_of_lt this hT

theorem prefersH_of_le {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w' s b ≤ w s b) : PrefersH C cap w w' := by
  refine Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold pos ex
  split_ifs
  · exact hφ.1 (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s b) (C.prob_pos s).le)
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (C.prob_pos s).le

theorem prefersH_of_lottery {w w' : C.State → W.Being → ℝ}
    (h : ∀ φ, Chooser φ → ∀ b, ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b)) :
    PrefersH C cap w w' := by
  refine Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold pos
  split_ifs
  · exact hφ.1 (h id chooser_id b)
  · exact h φ hφ b

theorem pos_id (w : C.State → W.Being → ℝ) (b : W.Being) : pos C cap id w b = ex C w b := by
  unfold pos ex
  split_ifs <;> rfl

theorem superiorH_of_lottery {w w' : C.State → W.Being → ℝ}
    (h : ∀ φ, Chooser φ → ∀ b, ∑ s ∈ C.states, C.prob s * φ (w' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w s b))
    (hs : ∃ b, ex C w' b < ex C w b) : SuperiorH C cap w w' := by
  refine ⟨prefersH_of_lottery h, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  unfold valueH
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
  · rw [pos_id, pos_id]; exact h id chooser_id b
  · rw [pos_id, pos_id]; exact hb₀

theorem valueH_eq_of_means {w w' : C.State → W.Being → ℝ} (h1 : ∀ b, cap b → ex C w b = ex C w' b)
    (h2 : ∀ b, ¬ cap b → ∀ s, w s b = w' s b) (T : ℕ) (φ : ℝ → ℝ) : valueH C cap T φ w = valueH C cap T φ w' := by
  unfold valueH
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : cap b
  · simp only [pos, hb, ite_true, h1 b hb]
  · simp only [pos, hb, ite_false, h2 b hb]

theorem tieH_of_means {w w' : C.State → W.Being → ℝ} (h1 : ∀ b, cap b → ex C w b = ex C w' b)
    (h2 : ∀ b, ¬ cap b → ∀ s, w s b = w' s b) :
    PrefersH C cap w w' ∧ PrefersH C cap w' w ∧ ¬ SuperiorH C cap w w' ∧ ¬ SuperiorH C cap w' w := by
  have e := valueH_eq_of_means h1 h2
  refine ⟨Filter.Eventually.of_forall fun T φ _ => (e T φ).ge, Filter.Eventually.of_forall fun T φ _ => (e T φ).le,
    ?_, ?_⟩
  · rintro ⟨-, φ, -, hs⟩
    obtain ⟨T, hT⟩ := hs.exists
    rw [e T φ] at hT; exact lt_irrefl _ hT
  · rintro ⟨-, φ, -, hs⟩
    obtain ⟨T, hT⟩ := hs.exists
    rw [e T φ] at hT; exact lt_irrefl _ hT

def PrefersHL (C : Contract W) (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  PrefersH C cap (C.welfare l) (C.welfare l')

def SuperiorHL (C : Contract W) (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  SuperiorH C cap (C.welfare l) (C.welfare l')

def JustifiedH (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorHL C cap l' l

def SureL (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop := SureAt C cap (C.welfare l)

def LawNoOwnRisk (C : Contract W) (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  NoOwnRisk C cap (C.welfare l) (C.welfare l')

theorem prefers_iff_prefersP {l l' : C.Law} : C.Prefers l l' ↔ Contract.PrefersP C (C.welfare l) (C.welfare l') :=
  Iff.rfl

theorem superior_iff_superiorP {l l' : C.Law} :
    C.Superior l l' ↔ Contract.SuperiorP C (C.welfare l) (C.welfare l') :=
  Iff.rfl

theorem prefers_iff_prefersHL (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law} (h : LawNoOwnRisk C cap l l') :
    C.Prefers l l' ↔ PrefersHL C cap l l' :=
  (prefersH_iff hP h).symm

theorem superior_iff_superiorHL (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law} (h : LawNoOwnRisk C cap l l') :
    C.Superior l l' ↔ SuperiorHL C cap l l' :=
  (superiorH_iff hP h).symm

theorem justified_iff_justifiedH (hP : ∑ s ∈ C.states, C.prob s = 1) {l : C.Law}
    (h : ∀ l' ∈ C.feasible, LawNoOwnRisk C cap l' l) : C.Justified l ↔ JustifiedH C cap l :=
  and_congr Iff.rfl (forall₂_congr fun l' hl' => not_congr (superior_iff_superiorHL hP (h l' hl')))

theorem justified_iff_of_all_sure (hP : ∑ s ∈ C.states, C.prob s = 1) (h : ∀ l ∈ C.feasible, SureL C cap l)
    (l : C.Law) : C.Justified l ↔ JustifiedH C cap l := by
  by_cases hl : l ∈ C.feasible
  · exact justified_iff_justifiedH hP fun l' hl' => noOwnRisk_of_sure (h l' hl') (h l hl)
  · exact ⟨fun hj => (hl hj.1).elim, fun hj => (hl hj.1).elim⟩

theorem superiorHL_of_paretoBetter {l l' : C.Law} (h : C.ParetoBetter l l') : SuperiorHL C cap l l' :=
  superiorH_of_pareto h.1 h.2

theorem prefersHL_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) : PrefersHL C cap l l' :=
  prefersH_of_le h

theorem superiorHL_of_superior_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law} (hl' : SureL C cap l')
    (h : C.Superior l l') : SuperiorHL C cap l l' :=
  superiorH_of_superiorP_sure hP hl' h

theorem prefersHL_of_prefers_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law} (hl' : SureL C cap l')
    (h : C.Prefers l l') : PrefersHL C cap l l' :=
  prefersH_of_prefersP_sure hP hl' h

theorem superior_of_superiorHL_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law} (hl : SureL C cap l)
    (h : SuperiorHL C cap l l') : C.Superior l l' :=
  superiorP_of_superiorH_sure hP hl h

theorem prefersHL_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b) :
    PrefersHL C cap l l' :=
  prefersH_of_lottery h

theorem superiorHL_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b)
    (hs : ∃ b, C.expect id l' b < C.expect id l b) : SuperiorHL C cap l l' :=
  superiorH_of_lottery h hs

theorem not_justifiedH_of_superiorHL {l l' : C.Law} (hl : l ∈ C.feasible) (h : SuperiorHL C cap l l') :
    ¬ JustifiedH C cap l' :=
  fun hj => hj.2 l hl h

theorem not_justifiedH_of_not_justified_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {l : C.Law}
    (hl : SureL C cap l) (h : ¬ C.Justified l) : ¬ JustifiedH C cap l := by
  rintro ⟨hf, hj⟩
  apply h
  refine ⟨hf, fun l' hl' hs => hj l' hl' (superiorHL_of_superior_sure hP hl hs)⟩

theorem justifiedH_of_justified (hP : ∑ s ∈ C.states, C.prob s = 1) {l : C.Law} (hJ : C.Justified l)
    (h : ∀ l' ∈ C.feasible, SureL C cap l' ∨ LawNoOwnRisk C cap l' l) : JustifiedH C cap l := by
  refine ⟨hJ.1, fun l' hl' hs => ?_⟩
  rcases h l' hl' with hsure | hb
  · exact hJ.2 l' hl' (superior_of_superiorHL_sure hP hsure hs)
  · exact hJ.2 l' hl' ((superior_iff_superiorHL hP hb).2 hs)

theorem not_justifiedH_of_paretoBetter {l l' : C.Law} (hl : l ∈ C.feasible) (h : C.ParetoBetter l l') :
    ¬ JustifiedH C cap l' :=
  not_justifiedH_of_superiorHL hl (superiorHL_of_paretoBetter h)

section Rows

variable {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ}

theorem Cut.prefersH (h : Contract.Cut C D lN lF t) : PrefersHL C cap lF lN :=
  prefersHL_of_expect fun _ hφ b => h.expect_le hφ b

theorem Cut.superiorH_util (h : Contract.Cut C D lN lF t) {b₀ : W.Being}
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare lN s b₀ < ∑ s ∈ C.states, C.prob s * C.welfare lF s b₀) :
    SuperiorHL C cap lF lN :=
  superiorHL_of_expect (fun _ hφ b => h.expect_le hφ b) ⟨b₀, hlt⟩

theorem Cut.tieH (h : Contract.Cut C D lN lF t) (hcap : ∀ b ∈ D, cap b)
    (hmean : ∀ b ∈ D, ∑ s ∈ C.states, C.prob s * C.welfare lN s b = ∑ s ∈ C.states, C.prob s * C.welfare lF s b) :
    PrefersHL C cap lN lF ∧ PrefersHL C cap lF lN ∧ ¬ SuperiorHL C cap lF lN := by
  have h2 : ∀ b, ¬ cap b → ∀ s, C.welfare lN s b = C.welfare lF s b := fun b hb s =>
    (h.others s b fun hD => hb (hcap b hD)).symm
  have h1 : ∀ b, cap b → ex C (C.welfare lN) b = ex C (C.welfare lF) b := by
    intro b _
    by_cases hD : b ∈ D
    · exact hmean b hD
    · unfold ex; exact Finset.sum_congr rfl fun s _ => by rw [h.others s b hD]
  obtain ⟨a, b, -, d⟩ := tieH_of_means h1 h2
  exact ⟨a, b, d⟩

theorem superiorHL_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare l s b < C.welfare l' s b) : SuperiorHL C cap l' l := by
  refine superiorHL_of_expect (expect_le_of_certain ho hrest) ?_
  obtain ⟨s, b, hb, hlt⟩ := hgain
  refine ⟨b, ?_⟩
  unfold Contract.expect
  exact Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (hrest s' b hb) (C.prob_pos s').le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩

theorem mass_eq_one (hP : ∑ s ∈ C.states, C.prob s = 1) : mass C = 1 := hP

theorem fullInsurance_tieH (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C)
    (hcap : ∀ b, ¬ cap b → ∀ s s', C.welfare l s b = C.welfare l s' b) :
    PrefersHL C cap l l' ∧ PrefersHL C cap l' l ∧ ¬ SuperiorHL C cap l' l := by
  have hm : ∀ s b, C.welfare l' s b = ex C (C.welfare l) b := fun s b => by
    rw [h s b, mass_eq_one hP, div_one]; rfl
  have h1 : ∀ b, cap b → ex C (C.welfare l) b = ex C (C.welfare l') b := fun b _ =>
    (ex_const hP _ fun s => hm s b).symm
  have h2 : ∀ b, ¬ cap b → ∀ s, C.welfare l s b = C.welfare l' s b := fun b hb s => by
    rw [hm s b]; exact col_eq_ex hP (hcap b hb) s
  obtain ⟨a, b, -, d⟩ := tieH_of_means h1 h2
  exact ⟨a, b, d⟩

theorem certain_risk_tieH (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law} {o : W.Being} (hco : cap o)
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hsame : ∀ s b, b ≠ o → C.welfare l s b = C.welfare l' s b) :
    PrefersHL C cap l l' ∧ PrefersHL C cap l' l ∧ ¬ SuperiorHL C cap l' l := by
  have h1 : ∀ b, cap b → ex C (C.welfare l) b = ex C (C.welfare l') b := by
    intro b _
    by_cases hb : b = o
    · subst hb
      refine (ex_const hP _ fun s => ?_).symm
      rw [ho s, mass_eq_one hP, div_one]; rfl
    · unfold ex; exact Finset.sum_congr rfl fun s _ => by rw [hsame s b hb]
  have h2 : ∀ b, ¬ cap b → ∀ s, C.welfare l s b = C.welfare l' s b := fun b hb s =>
    hsame s b fun e => hb (e ▸ hco)
  obtain ⟨a, b, -, d⟩ := tieH_of_means h1 h2
  exact ⟨a, b, d⟩

end Rows

section Cascade

alias filterOr_congr := General.Cascade.filterOr_congr

def VeiledProtectsH (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, SuperiorH C cap (Contract.negS C l') (Contract.negS C l) → ConsentExcused C l l'

def WeighedFreedomStrictH (C : Contract W) (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, valueH C cap T id (judged C compt l (lift l b x) b) < valueH C cap T id (C.welfare l)

def CheckedCH (C : Contract W) (cap : W.Being → Prop) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) :
    Prop :=
  (∀ o, ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ SuperiorHL C cap l' l) ∧
  (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ C.feasible, LessConcentratedC C K H d l' l ∧ SuperiorHL C cap l' l)

def stepsAfterH (C : Contract W) (cap : W.Being → Prop) (I : Institutions C) (t : ℝ) (S1 : Set C.Law) : Set C.Law :=
  filterOr C (filterOr C (filterOr C (filterOr C S1 (WeighedFreedomStrictH C cap I.competent I.lift))
    (CheckedCH C cap I.holder I.toControl)) (fun l => EqualRightsAmong C (Alike C l) l)) (Floor C t)

def CascadeV (C : Contract W) (cap : W.Being → Prop) (I : Institutions C) (t : ℝ) : Set C.Law :=
  stepsAfterH C cap I t (filterOr C {l | JustifiedH C cap l} (VeiledProtectsH C cap))

def ExAnteFreedomStrictH (C : Contract W) (cap : W.Being → Prop) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ¬ PrefersH C cap (judged C compt l (lift l b x) b) (C.welfare l)

def PaternalismRulesH (C : Contract W) (cap : W.Being → Prop) (L : Liberties C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Set C.Law :=
  {l | ExAnteFreedomStrictH C cap L.competent L.lift l ∧ NoSurrenderEnforced C bySurrender irreversible l}

def JustifiedWithinH (C : Contract W) (cap : W.Being → Prop) (S : Set C.Law) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ l ∈ S ∧ ∀ l' ∈ C.feasible, l' ∈ S → ¬ SuperiorHL C cap l' l

def JustifiedFallbackH (C : Contract W) (cap : W.Being → Prop) (S : Set C.Law) (l : C.Law) : Prop :=
  ((S ∩ C.feasible).Nonempty → JustifiedWithinH C cap S l) ∧ (¬ (S ∩ C.feasible).Nonempty → JustifiedH C cap l)

def OrderV (C : Contract W) (cap : W.Being → Prop) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Set C.Law :=
  stepsAfterH C cap I t (filterOr C {l | JustifiedFallbackH C cap (PaternalismRulesH C cap I.toLiberties
    bySurrender irreversible) l} (VeiledProtectsH C cap))

noncomputable def DecisionV (C : Contract W) (cap : W.Being → Prop) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) : Set C.Law :=
  filterOr C (OrderV C cap I t bySurrender irreversible)
    (Unbeaten C (electorate C task j E) (OrderV C cap I t bySurrender irreversible))

theorem expWelfare_eq_ex (l : C.Law) (b : W.Being) : C.expWelfare l b = ex C (C.welfare l) b := rfl

theorem valueH_id_law (T : ℕ) (l : C.Law) : valueH C cap T id (C.welfare l) = C.value T id l :=
  valueH_id T (C.welfare l)

theorem weighedFreedomStrictH_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) : WeighedFreedomStrictH C cap compt lift l ↔ WeighedFreedomStrict C compt lift l := by
  unfold WeighedFreedomStrictH WeighedFreedomStrict
  simp only [valueH_id_law]
  simp only [valueH_id]

structure Bridge (C : Contract W) (cap : W.Being → Prop) : Prop where
  welfare : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, LawNoOwnRisk C cap l l'
  suffering : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, NoOwnRisk C cap (Contract.negS C l) (Contract.negS C l')

theorem Bridge.of_sure (h : ∀ l ∈ C.feasible, SureL C cap l ∧ SureAt C cap (Contract.negS C l)) : Bridge C cap :=
  ⟨fun l hl l' hl' => noOwnRisk_of_sure (h l hl).1 (h l' hl').1,
    fun l hl l' hl' => noOwnRisk_of_sure (h l hl).2 (h l' hl').2⟩

theorem Bridge.of_none : Bridge C (fun _ => False) :=
  ⟨fun _ _ _ _ => noOwnRisk_none _ _, fun _ _ _ _ => noOwnRisk_none _ _⟩

theorem justifiedH_iff_of_bridge (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) (l : C.Law) :
    JustifiedH C cap l ↔ C.Justified l := by
  by_cases hl : l ∈ C.feasible
  · exact (justified_iff_justifiedH hP fun l' hl' => B.welfare l' hl' l hl).symm
  · exact ⟨fun hj => (hl hj.1).elim, fun hj => (hl hj.1).elim⟩

theorem veiledProtectsH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) {l : C.Law}
    (hl : l ∈ C.feasible) : VeiledProtectsH C cap l ↔ Contract.VeiledProtects C l :=
  forall₂_congr fun l' hl' => imp_congr_left (superiorH_iff hP (B.suffering l' hl' l hl))

theorem checkedCH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) (holder : C.Office → W.Being)
    (K : Control C) {l : C.Law} (hl : l ∈ C.feasible) : CheckedCH C cap holder K l ↔ CheckedC C holder K l := by
  have e : ∀ l' ∈ C.feasible, SuperiorHL C cap l' l ↔ C.Superior l' l := fun l' hl' =>
    (superior_iff_superiorHL hP (B.welfare l' hl' l hl)).symm
  unfold CheckedCH CheckedC
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine forall_congr' fun d => not_congr ⟨?_, ?_⟩
    · rintro ⟨l', hl', h1, h2⟩; exact ⟨l', hl', h1, (e l' hl').1 h2⟩
    · rintro ⟨l', hl', h1, h2⟩; exact ⟨l', hl', h1, (e l' hl').2 h2⟩
  · refine forall_congr' fun d => forall_congr' fun H => not_congr ⟨?_, ?_⟩
    · rintro ⟨l', hl', h1, h2⟩; exact ⟨l', hl', h1, (e l' hl').1 h2⟩
    · rintro ⟨l', hl', h1, h2⟩; exact ⟨l', hl', h1, (e l' hl').2 h2⟩

def stepsAfterP (C : Contract W) (I : Institutions C) (t : ℝ) (S1 : Set C.Law) : Set C.Law :=
  filterOr C (filterOr C (filterOr C (filterOr C S1 (WeighedFreedomStrict C I.competent I.lift))
    (CheckedC C I.holder I.toControl)) (fun l => EqualRightsAmong C (Alike C l) l)) (Floor C t)

theorem stepFloor_eq (I : Institutions C) (t : ℝ) (S : Set C.Law) :
    stepFloor C I t S = stepsAfterP C I t (filterOr C S (Contract.VeiledProtects C)) := rfl

theorem stepsAfterH_eq (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) (I : Institutions C) (t : ℝ)
    {S1 : Set C.Law} (hS : S1 ⊆ C.feasible) :
    stepsAfterH C cap I t S1 = stepsAfterP C I t S1 := by
  unfold stepsAfterH stepsAfterP
  rw [filterOr_congr (S := S1) fun l _ => weighedFreedomStrictH_iff (cap := cap) I.competent I.lift l]
  rw [filterOr_congr (S := filterOr C S1 (WeighedFreedomStrict C I.competent I.lift)) fun l hl =>
    checkedCH_iff hP B I.holder I.toControl (hS (filterOr_subset _ _ hl))]

theorem cascadeV_eq (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) (I : Institutions C) (t : ℝ) :
    CascadeV C cap I t = C.Cascade I t := by
  have hJ : {l | JustifiedH C cap l} = {l | C.Justified l} := Set.ext fun l => justifiedH_iff_of_bridge hP B l
  have h1 : filterOr C {l | JustifiedH C cap l} (VeiledProtectsH C cap) =
      filterOr C {l | C.Justified l} (Contract.VeiledProtects C) := by
    rw [hJ]; exact filterOr_congr fun l hl => veiledProtectsH_iff hP B hl.1
  unfold CascadeV
  rw [h1, stepsAfterH_eq hP B I t fun l hl => (show C.Justified l from filterOr_subset _ _ hl).1]
  rfl

def ProtectsOrH (C : Contract W) (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, SuperiorH C cap (Contract.negS C l') (Contract.negS C l) →
    ConsentExcused C l l' ∨ PrefersHL C cap l l'

theorem protectsOrH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) {l : C.Law} (hl : l ∈ C.feasible) :
    ProtectsOrH C cap l ↔
      ∀ l' ∈ C.feasible, Contract.VSuperior C l' l → ConsentExcused C l l' ∨ C.Prefers l l' :=
  forall₂_congr fun l' hl' => imp_congr (superiorH_iff hP (B.suffering l' hl' l hl))
    (or_congr Iff.rfl (prefers_iff_prefersHL hP (B.welfare l hl l' hl')).symm)

theorem protectsOrH_of_valid {lL : C.Law}
    (h : ∀ l' ∈ C.feasible, SuperiorH C cap (Contract.negS C l') (Contract.negS C lL) →
      ∃ b, cap b ∧ Nonempty (ValidChoice C l' lL b)) : ProtectsOrH C cap lL := by
  intro l' hl' hs
  obtain ⟨b, hb, ⟨D⟩⟩ := h l' hl' hs
  exact Or.inr (consent_excused hb D)

def BridgeRules (C : Contract W) (cap : W.Being → Prop) (L : Liberties C) : Prop :=
  ∀ l ∈ C.feasible, ∀ b x, L.lift l b x ∈ C.feasible →
    NoOwnRisk C cap (judged C L.competent l (L.lift l b x) b) (C.welfare l)

theorem paternalismRulesH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) {L : Liberties C} (BR : BridgeRules C cap L)
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} (hl : l ∈ C.feasible) :
    l ∈ PaternalismRulesH C cap L bySurrender irreversible ↔ l ∈ PaternalismRules C L bySurrender irreversible := by
  show (ExAnteFreedomStrictH C cap L.competent L.lift l ∧ _) ↔ (ExAnteFreedomStrict C L.competent L.lift l ∧ _)
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun b => forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun hf =>
    not_congr (prefersH_iff hP (BR l hl b x hf))

theorem justifiedFallbackH_iff (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) {S S' : Set C.Law}
    (hS : ∀ l ∈ C.feasible, l ∈ S' ↔ l ∈ S) (l : C.Law) :
    JustifiedFallbackH C cap S' l ↔ JustifiedFallback C S l := by
  have hne : (S' ∩ C.feasible).Nonempty ↔ (S ∩ C.feasible).Nonempty :=
    ⟨fun ⟨x, h1, h2⟩ => ⟨x, (hS x h2).1 h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, (hS x h2).2 h1, h2⟩⟩
  have hw : JustifiedWithinH C cap S' l ↔ C.JustifiedWithin S l := by
    unfold JustifiedWithinH Contract.JustifiedWithin
    constructor
    · rintro ⟨hf, hs, hn⟩
      exact ⟨hf, (hS l hf).1 hs, fun l' hl' hs' hsup =>
        hn l' hl' ((hS l' hl').2 hs') ((superior_iff_superiorHL hP (B.welfare l' hl' l hf)).1 hsup)⟩
    · rintro ⟨hf, hs, hn⟩
      exact ⟨hf, (hS l hf).2 hs, fun l' hl' hs' hsup =>
        hn l' hl' ((hS l' hl').1 hs') ((superior_iff_superiorHL hP (B.welfare l' hl' l hf)).2 hsup)⟩
  unfold JustifiedFallbackH JustifiedFallback
  rw [hne, hw, justifiedH_iff_of_bridge hP B]

theorem justifiedFallback_feasible {S : Set C.Law} {l : C.Law}
    (h : JustifiedFallback C S l) : l ∈ C.feasible := by
  by_cases hs : (S ∩ C.feasible).Nonempty
  · exact (h.1 hs).1
  · exact (h.2 hs).1

theorem orderV_eq (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) (I : Institutions C)
    (BR : BridgeRules C cap I.toLiberties) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    OrderV C cap I t bySurrender irreversible = Order C I t bySurrender irreversible := by
  have hJ : {l | JustifiedFallbackH C cap (PaternalismRulesH C cap I.toLiberties bySurrender irreversible) l} =
      {l | C.JustifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible) l} :=
    Set.ext fun l => justifiedFallbackH_iff hP B (fun l hl => paternalismRulesH_iff hP BR hl) l
  have hsub : {l | C.JustifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible) l} ⊆ C.feasible :=
    fun l hl => justifiedFallback_feasible hl
  unfold OrderV Order
  rw [hJ, filterOr_congr fun l hl => veiledProtectsH_iff hP B (hsub hl),
    stepsAfterH_eq hP B I t fun l hl => hsub (filterOr_subset _ _ hl)]
  rfl

theorem decisionV_eq (hP : ∑ s ∈ C.states, C.prob s = 1) (B : Bridge C cap) (I : Institutions C)
    (BR : BridgeRules C cap I.toLiberties) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) :
    DecisionV C cap I t bySurrender irreversible task j E = Decision C I t bySurrender irreversible task j E := by
  unfold DecisionV Decision
  rw [orderV_eq hP B I BR t]

end Cascade

end APBridge
end Lex
