import Lex.Axioms

open Finset Filter

namespace Lex
namespace Contract

open Classical

variable {W : World} (C : Contract W)

noncomputable def conduct (s : C.State) : W.Being → Bool := fun a => decide (C.bad s a)

noncomputable def conductClass (s : C.State) : Finset C.State :=
  C.states.filter (fun s' => C.conduct s' = C.conduct s)

noncomputable def classWeight (s : C.State) : ℝ := ∑ s' ∈ C.conductClass s, C.prob s'

noncomputable def classSum (f : C.State → ℝ) (s : C.State) : ℝ := ∑ s' ∈ C.conductClass s, C.prob s' * f s'

noncomputable def conductPart (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  (∑ s' ∈ C.states.filter (fun s' => C.conduct s' = C.conduct s), C.prob s' * w s' b) /
    ∑ s' ∈ C.states.filter (fun s' => C.conduct s' = C.conduct s), C.prob s'

noncomputable def naturePart (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  w s b - C.conductPart w s b

variable {C}

theorem conductPart_eq (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    C.conductPart w s b = C.classSum (fun x => w x b) s / C.classWeight s := rfl

theorem mem_conductClass_self (s : C.State) : s ∈ C.conductClass s :=
  Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩

theorem classWeight_pos (s : C.State) : 0 < C.classWeight s :=
  Finset.sum_pos (fun i _ => C.prob_pos i) ⟨s, mem_conductClass_self s⟩

theorem conductClass_congr {s s' : C.State} (h : C.conduct s' = C.conduct s) :
    C.conductClass s' = C.conductClass s := by
  ext x; simp only [conductClass, Finset.mem_filter, h]

theorem classWeight_congr {s s' : C.State} (h : C.conduct s' = C.conduct s) : C.classWeight s' = C.classWeight s := by
  unfold classWeight; rw [conductClass_congr h]

theorem classSum_congr {f : C.State → ℝ} {s s' : C.State} (h : C.conduct s' = C.conduct s) :
    C.classSum f s' = C.classSum f s := by
  unfold classSum; rw [conductClass_congr h]

theorem conductPart_congr {w : C.State → W.Being → ℝ} {b : W.Being} {s s' : C.State}
    (h : C.conduct s' = C.conduct s) : C.conductPart w s' b = C.conductPart w s b := by
  rw [conductPart_eq, conductPart_eq, classSum_congr h, classWeight_congr h]

theorem mem_conductClass {s x : C.State} : x ∈ C.conductClass s ↔ C.conduct x = C.conduct s := by
  simp [conductClass, C.mem_states]

theorem bad_iff_of_conduct {s s' : C.State} (h : C.conduct s = C.conduct s') (a : W.Being) :
    C.bad s a ↔ C.bad s' a := by
  have := congrFun h a
  simp only [conduct] at this
  exact decide_eq_decide.1 this

theorem conduct_eq_of_bad {s s' : C.State} (h : ∀ a, C.bad s a ↔ C.bad s' a) : C.conduct s = C.conduct s' := by
  funext a; simp only [conduct]; exact decide_eq_decide.2 (h a)

theorem classSum_const {f : C.State → ℝ} {s : C.State} (hf : ∀ x, C.conduct x = C.conduct s → f x = f s) :
    C.classSum f s = f s * C.classWeight s := by
  unfold classSum classWeight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [hf x (mem_conductClass.1 hx)]; ring

theorem classSum_add (f g : C.State → ℝ) (s : C.State) :
    C.classSum (fun x => f x + g x) s = C.classSum f s + C.classSum g s := by
  unfold classSum; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

theorem classSum_le {f g : C.State → ℝ} {s : C.State} (h : ∀ x, C.conduct x = C.conduct s → f x ≤ g x) :
    C.classSum f s ≤ C.classSum g s :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (mem_conductClass.1 hx)) (C.prob_pos x).le

theorem conductPart_of_const {w : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s s', C.conduct s = C.conduct s' → w s b = w s' b) (s : C.State) : C.conductPart w s b = w s b := by
  rw [conductPart_eq, classSum_const (f := fun x => w x b) fun x hx => h x s hx,
    mul_div_cancel_right₀ _ (classWeight_pos s).ne']

theorem welfare_split (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    w s b = C.conductPart w s b + C.naturePart w s b := by
  unfold naturePart; ring

theorem naturePart_classSum (w : C.State → W.Being → ℝ) (b : W.Being) (s : C.State) :
    C.classSum (fun x => C.naturePart w x b) s = 0 := by
  have hD := (classWeight_pos (C := C) s).ne'
  have e : C.classSum (fun x => C.naturePart w x b) s =
      C.classSum (fun x => w x b) s - C.conductPart w s b * C.classWeight s := by
    unfold classSum classWeight naturePart
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x hx => by
      dsimp only; rw [conductPart_congr (b := b) (w := w) (mem_conductClass.1 hx)]; ring
  rw [e, conductPart_eq, div_mul_cancel₀ _ hD, sub_self]

theorem split_unique {w : C.State → W.Being → ℝ} {b : W.Being} {c r : C.State → ℝ}
    (hw : ∀ x, w x b = c x + r x) (hc : ∀ x x', C.conduct x = C.conduct x' → c x = c x')
    (hr : ∀ x, C.classSum r x = 0) (s : C.State) : C.conductPart w s b = c s := by
  have hD := (classWeight_pos (C := C) s).ne'
  have e : C.classSum (fun x => w x b) s = C.classSum (fun x => c x + r x) s := by
    unfold classSum; exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [hw x]
  rw [conductPart_eq, e, classSum_add, classSum_const (fun x hx => hc x s hx), hr, add_zero,
    mul_div_cancel_right₀ _ hD]

theorem naturePart_unique {w : C.State → W.Being → ℝ} {b : W.Being} {c r : C.State → ℝ}
    (hw : ∀ x, w x b = c x + r x) (hc : ∀ x x', C.conduct x = C.conduct x' → c x = c x')
    (hr : ∀ x, C.classSum r x = 0) (s : C.State) : C.naturePart w s b = r s := by
  unfold naturePart; rw [split_unique hw hc hr s, hw s]; ring

theorem conductPart_col {w v : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w s b = v s b) (s : C.State) :
    C.conductPart w s b = C.conductPart v s b := by
  unfold conductPart; simp only [h]

theorem conductPart_add_nature {w v : C.State → W.Being → ℝ} {b : W.Being} {r : C.State → ℝ}
    (h : ∀ s, v s b = w s b + r s) (hr : ∀ x, C.classSum r x = 0) (s : C.State) :
    C.conductPart v s b = C.conductPart w s b := by
  have hD := (classWeight_pos (C := C) s).ne'
  rw [conductPart_eq, conductPart_eq]
  congr 1
  have e : C.classSum (fun x => v x b) s = C.classSum (fun x => w x b + r x) s := by
    unfold classSum; exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [h x]
  rw [e, classSum_add, hr, add_zero]

theorem conductPart_le {w w' : C.State → W.Being → ℝ} {a a' : W.Being} {s : C.State}
    (h : ∀ x, C.conduct x = C.conduct s → w x a ≤ w' x a') : C.conductPart w s a ≤ C.conductPart w' s a' := by
  rw [conductPart_eq, conductPart_eq]
  exact div_le_div_of_nonneg_right (classSum_le h) (classWeight_pos s).le

theorem conductPart_add_le {w w' : C.State → W.Being → ℝ} {a b a' b' : W.Being} {s : C.State}
    (h : ∀ x, C.conduct x = C.conduct s → w x a + w x b ≤ w' x a' + w' x b') :
    C.conductPart w s a + C.conductPart w s b ≤ C.conductPart w' s a' + C.conductPart w' s b' := by
  rw [conductPart_eq, conductPart_eq, conductPart_eq, conductPart_eq, ← add_div, ← add_div, ← classSum_add,
    ← classSum_add]
  exact div_le_div_of_nonneg_right (classSum_le h) (classWeight_pos s).le

theorem tower (f : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * (C.classSum f s / C.classWeight s) = ∑ s ∈ C.states, C.prob s * f s := by
  calc ∑ s ∈ C.states, C.prob s * (C.classSum f s / C.classWeight s)
      = ∑ s ∈ C.states, ∑ s' ∈ C.states,
          (if C.conduct s' = C.conduct s then C.prob s * (C.prob s' * f s') / C.classWeight s' else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold classSum conductClass
        rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        split_ifs with h
        · rw [classWeight_congr h]; ring
        · simp
    _ = ∑ s' ∈ C.states, ∑ s ∈ C.states,
          (if C.conduct s' = C.conduct s then C.prob s * (C.prob s' * f s') / C.classWeight s' else 0) :=
        Finset.sum_comm
    _ = ∑ s' ∈ C.states, (∑ s ∈ C.states, if C.conduct s = C.conduct s' then C.prob s else 0) *
          (C.prob s' * f s' / C.classWeight s') := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h : C.conduct s' = C.conduct s
        · simp only [h, ite_true]; ring
        · have h' : ¬ C.conduct s = C.conduct s' := fun e => h e.symm
          simp only [h, h', ite_false]; ring
    _ = ∑ s' ∈ C.states, C.prob s' * f s' := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.sum_filter]
        change C.classWeight s' * _ = _
        have := (classWeight_pos (C := C) s').ne'
        field_simp

theorem jensen_class {φ : ℝ → ℝ} (hφ : Chooser φ) (f : C.State → ℝ) (s : C.State) :
    C.classSum (fun x => φ (f x)) s / C.classWeight s ≤ φ (C.classSum f s / C.classWeight s) := by
  have hD := classWeight_pos (C := C) s
  have hw1 : ∑ i ∈ C.conductClass s, C.prob i / C.classWeight s = 1 := by
    rw [← Finset.sum_div]; exact div_self hD.ne'
  have key := hφ.2.le_map_sum (t := C.conductClass s) (w := fun i => C.prob i / C.classWeight s) (p := f)
    (fun i _ => div_nonneg (C.prob_pos i).le hD.le) hw1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at key
  have e1 : ∑ i ∈ C.conductClass s, C.prob i / C.classWeight s * φ (f i) =
      C.classSum (fun x => φ (f x)) s / C.classWeight s := by
    unfold classSum; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ C.conductClass s, C.prob i / C.classWeight s * f i = C.classSum f s / C.classWeight s := by
    unfold classSum; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [← e1, ← e2]; exact key

variable (C)

noncomputable def apgProfile (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) : C.State → W.Being → ℝ :=
  fun s b => if cap b then C.conductPart w s b else w s b

noncomputable def valueAPG (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  C.valueP T φ (C.apgProfile cap (C.welfare l))

def PrefersAPG (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.valueAPG cap T φ l' ≤ C.valueAPG cap T φ l

def SuperiorAPG (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  C.PrefersAPG cap l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.valueAPG cap T φ l' < C.valueAPG cap T φ l

def JustifiedAPG (cap : W.Being → Prop) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ C.SuperiorAPG cap l' l

def NatureFree (cap : W.Being → Prop) (l : C.Law) : Prop :=
  ∀ b, cap b → ∀ s s', C.conduct s = C.conduct s' → C.welfare l s b = C.welfare l s' b

def Separating : Prop := ∀ s s', C.conduct s = C.conduct s' → s = s'

variable {C}

theorem prefersAPG_iff {cap : W.Being → Prop} {l l' : C.Law} :
    C.PrefersAPG cap l l' ↔ PrefersP C (C.apgProfile cap (C.welfare l)) (C.apgProfile cap (C.welfare l')) :=
  Iff.rfl

theorem superiorAPG_iff {cap : W.Being → Prop} {l l' : C.Law} :
    C.SuperiorAPG cap l l' ↔ SuperiorP C (C.apgProfile cap (C.welfare l)) (C.apgProfile cap (C.welfare l')) :=
  Iff.rfl

theorem value_eq_valueP (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : C.value T φ l = C.valueP T φ (C.welfare l) := rfl

theorem valueP_eq_beings (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    C.valueP T φ w = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (w s b) := by
  unfold valueP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem valueAPG_congr_nature {cap : W.Being → Prop} {l l' : C.Law} (r : W.Being → C.State → ℝ)
    (hcap : ∀ b, cap b → ∀ s, C.welfare l' s b = C.welfare l s b + r b s)
    (hr : ∀ b, cap b → ∀ x, C.classSum (r b) x = 0)
    (hother : ∀ b, ¬ cap b → ∀ s, C.welfare l' s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.valueAPG cap T φ l' = C.valueAPG cap T φ l := by
  unfold valueAPG valueP
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true, conductPart_add_nature (hcap b hb) (hr b hb)]
  · simp only [hb, ite_false, hother b hb]

theorem sum_le_sum_conductPart {φ : ℝ → ℝ} (hφ : Chooser φ) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (w s b) ≤ ∑ s ∈ C.states, C.prob s * φ (C.conductPart w s b) := by
  rw [← tower (fun x => φ (w x b))]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  rw [conductPart_eq]
  exact jensen_class hφ (fun x => w x b) s

theorem value_le_valueAPG {φ : ℝ → ℝ} (hφ : Chooser φ) (cap : W.Being → Prop) (T : ℕ) (l : C.Law) :
    C.value T φ l ≤ C.valueAPG cap T φ l := by
  rw [value_eq_valueP, valueAPG, valueP_eq_beings, valueP_eq_beings]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true]; exact sum_le_sum_conductPart hφ _ b
  · simp only [hb, ite_false]; exact le_rfl

theorem valueAPG_id (cap : W.Being → Prop) (T : ℕ) (l : C.Law) : C.valueAPG cap T id l = C.value T id l := by
  rw [value_eq_valueP, valueAPG, valueP_eq_beings, valueP_eq_beings]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true, id, conductPart_eq]
    exact tower (fun x => C.welfare l x b)
  · simp only [hb, ite_false]

theorem apgProfile_of_natureFree {cap : W.Being → Prop} {l : C.Law} (h : C.NatureFree cap l) :
    C.apgProfile cap (C.welfare l) = C.welfare l := by
  funext s b
  unfold apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true]; exact conductPart_of_const (h b hb) s
  · simp only [hb, ite_false]

theorem valueAPG_of_natureFree {cap : W.Being → Prop} {l : C.Law} (h : C.NatureFree cap l) (T : ℕ) (φ : ℝ → ℝ) :
    C.valueAPG cap T φ l = C.value T φ l := by
  rw [valueAPG, apgProfile_of_natureFree h]; rfl

theorem natureFree_iff {cap : W.Being → Prop} {l : C.Law} :
    C.NatureFree cap l ↔ ∀ b, cap b → ∀ s, C.naturePart (C.welfare l) s b = 0 := by
  constructor
  · intro h b hb s
    unfold naturePart; rw [conductPart_of_const (h b hb) s, sub_self]
  · intro h b hb s s' hs
    have e1 := welfare_split (C.welfare l) s b
    have e2 := welfare_split (C.welfare l) s' b
    rw [h b hb s, add_zero] at e1
    rw [h b hb s', add_zero] at e2
    rw [e1, e2]
    exact conductPart_congr hs

theorem valueAPG_bot (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : C.valueAPG (fun _ => False) T φ l = C.value T φ l :=
  valueAPG_of_natureFree (fun _ hb => hb.elim) T φ

theorem justifiedAPG_bot_iff {l : C.Law} : C.JustifiedAPG (fun _ => False) l ↔ C.Justified l := by
  unfold JustifiedAPG Justified SuperiorAPG PrefersAPG Superior Prefers
  simp only [valueAPG_bot]

theorem natureFree_of_sep (hs : C.Separating) (cap : W.Being → Prop) (l : C.Law) : C.NatureFree cap l :=
  fun _ _ s s' h => by rw [hs s s' h]

theorem prefersAPG_iff_of_natureFree {cap : W.Being → Prop} {l l' : C.Law} (hl : C.NatureFree cap l)
    (hl' : C.NatureFree cap l') : C.PrefersAPG cap l l' ↔ C.Prefers l l' := by
  unfold PrefersAPG Prefers
  simp only [valueAPG_of_natureFree hl, valueAPG_of_natureFree hl']

theorem superiorAPG_iff_of_natureFree {cap : W.Being → Prop} {l l' : C.Law} (hl : C.NatureFree cap l)
    (hl' : C.NatureFree cap l') : C.SuperiorAPG cap l l' ↔ C.Superior l l' := by
  unfold SuperiorAPG Superior
  rw [prefersAPG_iff_of_natureFree hl hl']
  simp only [valueAPG_of_natureFree hl, valueAPG_of_natureFree hl']

theorem justifiedAPG_iff_of_natureFree {cap : W.Being → Prop} (h : ∀ l ∈ C.feasible, C.NatureFree cap l)
    {l : C.Law} : C.JustifiedAPG cap l ↔ C.Justified l := by
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨hl, fun l' hl' hs => hn l' hl' ((superiorAPG_iff_of_natureFree (h l' hl') (h l hl)).2 hs)⟩
  · rintro ⟨hl, hn⟩
    exact ⟨hl, fun l' hl' hs => hn l' hl' ((superiorAPG_iff_of_natureFree (h l' hl') (h l hl)).1 hs)⟩

theorem justifiedAPG_iff_of_sep (hs : C.Separating) (cap : W.Being → Prop) {l : C.Law} :
    C.JustifiedAPG cap l ↔ C.Justified l :=
  justifiedAPG_iff_of_natureFree fun l _ => natureFree_of_sep hs cap l

variable (C) in

noncomputable def natureGap (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  C.valueAPG cap T φ l - C.value T φ l

theorem natureGap_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (cap : W.Being → Prop) (T : ℕ) (l : C.Law) :
    0 ≤ C.natureGap cap T φ l :=
  sub_nonneg.2 (value_le_valueAPG hφ cap T l)

theorem natureGap_of_natureFree {cap : W.Being → Prop} {l : C.Law} (h : C.NatureFree cap l) (T : ℕ) (φ : ℝ → ℝ) :
    C.natureGap cap T φ l = 0 := by
  rw [natureGap, valueAPG_of_natureFree h, sub_self]

variable (C) in

def NoMoreNature (cap : W.Being → Prop) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.natureGap cap T φ l' ≤ C.natureGap cap T φ l

theorem noMoreNature_of_natureFree {cap : W.Being → Prop} {l l' : C.Law} (h : C.NatureFree cap l') :
    C.NoMoreNature cap l l' :=
  Filter.Eventually.of_forall fun T φ hφ => by
    rw [natureGap_of_natureFree h]; exact natureGap_nonneg hφ cap T l

theorem superiorAPG_of_superior_gap {cap : W.Being → Prop} {l l' : C.Law} (h : C.Superior l l')
    (hg : C.NoMoreNature cap l l') : C.SuperiorAPG cap l l' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨(h1.and hg).mono fun T hT ψ hψ => ?_, φ, hφ, (h2.and hg).mono fun T hT => ?_⟩
  · have := hT.1 ψ hψ; have := hT.2 ψ hψ; unfold natureGap at *; linarith
  · have := hT.2 φ hφ; have := hT.1; unfold natureGap at *; linarith

theorem superior_of_superiorAPG_gap {cap : W.Being → Prop} {l l' : C.Law} (h : C.SuperiorAPG cap l l')
    (hg : C.NoMoreNature cap l' l) : C.Superior l l' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨(h1.and hg).mono fun T hT ψ hψ => ?_, φ, hφ, (h2.and hg).mono fun T hT => ?_⟩
  · have := hT.1 ψ hψ; have := hT.2 ψ hψ; unfold natureGap at *; linarith
  · have := hT.2 φ hφ; have := hT.1; unfold natureGap at *; linarith

theorem superiorAPG_of_superior_of_natureFree {cap : W.Being → Prop} {l l' : C.Law} (h : C.Superior l l')
    (hl' : C.NatureFree cap l') : C.SuperiorAPG cap l l' :=
  superiorAPG_of_superior_gap h (noMoreNature_of_natureFree hl')

theorem superior_of_superiorAPG_of_natureFree {cap : W.Being → Prop} {l l' : C.Law} (h : C.SuperiorAPG cap l l')
    (hl : C.NatureFree cap l) : C.Superior l l' :=
  superior_of_superiorAPG_gap h (noMoreNature_of_natureFree hl)

theorem not_justifiedAPG_of_superior_gap {cap : W.Being → Prop} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (h : C.Superior l' l) (hg : C.NoMoreNature cap l' l) : ¬ C.JustifiedAPG cap l :=
  fun hj => hj.2 l' hl' (superiorAPG_of_superior_gap h hg)

theorem justifiedAPG_of_justified_gap {cap : W.Being → Prop} {l : C.Law} (h : C.Justified l)
    (hg : ∀ l' ∈ C.feasible, C.NoMoreNature cap l l') : C.JustifiedAPG cap l :=
  ⟨h.1, fun l' hl' hs => h.2 l' hl' (superior_of_superiorAPG_gap hs (hg l' hl'))⟩

theorem justifiedAPG_of_justified_of_natureFree {cap : W.Being → Prop} {l : C.Law} (h : C.Justified l)
    (hall : ∀ l' ∈ C.feasible, C.NatureFree cap l') : C.JustifiedAPG cap l :=
  ⟨h.1, fun l' hl' hs => h.2 l' hl' (superior_of_superiorAPG_of_natureFree hs (hall l' hl'))⟩

theorem justified_of_justifiedAPG_of_natureFree {cap : W.Being → Prop} {l : C.Law} (h : C.JustifiedAPG cap l)
    (hl : C.NatureFree cap l) : C.Justified l :=
  ⟨h.1, fun l' hl' hs => h.2 l' hl' (superiorAPG_of_superior_of_natureFree hs hl)⟩

theorem natureRisky_of_justifiedAPG_not_justified {cap : W.Being → Prop} {l : C.Law} (h : C.JustifiedAPG cap l)
    (hn : ¬ C.Justified l) : ¬ C.NatureFree cap l :=
  fun hl => hn (justified_of_justifiedAPG_of_natureFree h hl)

theorem exists_natureRisky_challenger {cap : W.Being → Prop} {l : C.Law} (h : C.Justified l)
    (hn : ¬ C.JustifiedAPG cap l) : ∃ l' ∈ C.feasible, C.SuperiorAPG cap l' l ∧ ¬ C.NatureFree cap l' := by
  by_contra hc
  push Not at hc
  exact hn ⟨h.1, fun l' hl' hs => h.2 l' hl' (superior_of_superiorAPG_of_natureFree hs (hc l' hl' hs))⟩

variable (C) in

noncomputable def beingGap (cap : W.Being → Prop) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (b : W.Being) : ℝ :=
  if cap b then ∑ s ∈ C.states, C.prob s * φ (C.conductPart w s b) - ∑ s ∈ C.states, C.prob s * φ (w s b) else 0

theorem natureGap_eq (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.natureGap cap T φ l = ∑ b ∈ W.upto T, C.chance b * C.beingGap cap φ (C.welfare l) b := by
  rw [natureGap, valueAPG, value_eq_valueP, valueP_eq_beings, valueP_eq_beings, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub]
  congr 1
  unfold beingGap apgProfile
  by_cases hb : cap b
  · simp only [hb, ite_true]
  · simp only [hb, ite_false, sub_self]

theorem noMoreNature_of_beings {cap : W.Being → Prop} {l l' : C.Law}
    (h : ∀ b, cap b → ∀ φ, Chooser φ → C.beingGap cap φ (C.welfare l') b ≤ C.beingGap cap φ (C.welfare l) b) :
    C.NoMoreNature cap l l' :=
  Filter.Eventually.of_forall fun T φ hφ => by
    rw [natureGap_eq, natureGap_eq]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    by_cases hb : cap b
    · exact h b hb φ hφ
    · simp only [beingGap, hb, ite_false, le_refl]

theorem beingGap_le_of_same {cap : W.Being → Prop} {φ : ℝ → ℝ} {w w' : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s, w' s b = w s b) : C.beingGap cap φ w' b ≤ C.beingGap cap φ w b := by
  unfold beingGap
  simp only [conductPart_col h, h, le_refl]

theorem beingGap_le_of_natureFree {cap : W.Being → Prop} {φ : ℝ → ℝ} (hφ : Chooser φ)
    {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ∀ s s', C.conduct s = C.conduct s' → w' s b = w' s' b) :
    C.beingGap cap φ w' b ≤ C.beingGap cap φ w b := by
  unfold beingGap
  split_ifs
  · simp only [conductPart_of_const h, sub_self]
    exact sub_nonneg.2 (sum_le_sum_conductPart hφ w b)
  · exact le_rfl

theorem beingGap_le_of_conduct_eq {cap : W.Being → Prop} {φ : ℝ → ℝ} {w w' : C.State → W.Being → ℝ} {b : W.Being}
    (hc : ∀ s, C.conductPart w' s b = C.conductPart w s b)
    (hcore : ∑ s ∈ C.states, C.prob s * φ (w s b) ≤ ∑ s ∈ C.states, C.prob s * φ (w' s b)) :
    C.beingGap cap φ w' b ≤ C.beingGap cap φ w b := by
  unfold beingGap
  split_ifs
  · simp only [hc]; linarith
  · exact le_rfl

theorem superiorAPG_of_prefersAPG_of_id {cap : W.Being → Prop} {l l' : C.Law} (h : C.PrefersAPG cap l l')
    (hid : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) : C.SuperiorAPG cap l l' :=
  ⟨h, id, chooser_id, hid.mono fun T hT => by rw [valueAPG_id, valueAPG_id]; exact hT⟩

theorem prefersAPG_of_le {cap : W.Being → Prop} {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) :
    C.PrefersAPG cap l l' :=
  Filter.Eventually.of_forall fun T φ hφ => by
    unfold valueAPG valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.weight_pos s b).le
    unfold apgProfile
    split_ifs
    · exact conductPart_le fun x _ => h x b
    · exact h s b

variable (C) in

structure PairNoBetterG (cap : W.Being → Prop) (l l' : C.Law) (x y : W.Being) (Vy Vx : C.State → Prop) :
    Prop where
  alike : cap x ↔ cap y
  my : ∀ s s', C.conduct s = C.conduct s' → (Vy s ↔ Vy s')
  mx : ∀ s s', C.conduct s = C.conduct s' → (Vx s ↔ Vx s')
  victim_y : ∀ s, Vy s → C.welfare l s y ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y ∧
    C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y
  victim_x : ∀ s, ¬ Vy s → Vx s → C.welfare l s x ≤ C.welfare l' s x ∧ C.welfare l s x ≤ C.welfare l' s y ∧
    C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y
  else_le : ∀ s, ¬ Vy s → ¬ Vx s → C.welfare l s x ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y

def PairCond (a b a' b' : ℝ) : Prop :=
  (a ≤ a' ∧ b ≤ b') ∨ ((b ≤ a' ∧ b ≤ b' ∨ a ≤ a' ∧ a ≤ b') ∧ a + b ≤ a' + b')

theorem pair_phi {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (h : PairCond a b a' b') :
    φ a + φ b ≤ φ a' + φ b' := by
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
  · linarith [hφ.1 h1, hφ.1 h2]
  · have := spread_le hφ (a := a') (b := b') (a' := b) (b' := a) h1 h2 (by linarith)
    linarith
  · exact spread_le hφ h1 h2 h3

theorem PairNoBetterG.apg {cap : W.Being → Prop} {l l' : C.Law} {x y : W.Being} {Vy Vx : C.State → Prop}
    (h : C.PairNoBetterG cap l l' x y Vy Vx) (s : C.State) :
    PairCond (C.apgProfile cap (C.welfare l) s x) (C.apgProfile cap (C.welfare l) s y)
      (C.apgProfile cap (C.welfare l') s x) (C.apgProfile cap (C.welfare l') s y) := by
  unfold PairCond
  by_cases hx : cap x
  · have hy : cap y := h.alike.1 hx
    simp only [apgProfile, hx, hy, ite_true]
    by_cases hv : Vy s
    · have hv' : ∀ z, C.conduct z = C.conduct s → Vy z := fun z hz => (h.my z s hz).2 hv
      refine Or.inr ⟨Or.inl ⟨conductPart_le fun z hz => (h.victim_y z (hv' z hz)).1,
        conductPart_le fun z hz => (h.victim_y z (hv' z hz)).2.1⟩,
        conductPart_add_le fun z hz => (h.victim_y z (hv' z hz)).2.2⟩
    · have hn' : ∀ z, C.conduct z = C.conduct s → ¬ Vy z := fun z hz hz' => hv ((h.my z s hz).1 hz')
      by_cases hw : Vx s
      · have hw' : ∀ z, C.conduct z = C.conduct s → Vx z := fun z hz => (h.mx z s hz).2 hw
        refine Or.inr ⟨Or.inr ⟨conductPart_le fun z hz => (h.victim_x z (hn' z hz) (hw' z hz)).1,
          conductPart_le fun z hz => (h.victim_x z (hn' z hz) (hw' z hz)).2.1⟩,
          conductPart_add_le fun z hz => (h.victim_x z (hn' z hz) (hw' z hz)).2.2⟩
      · have hm' : ∀ z, C.conduct z = C.conduct s → ¬ Vx z := fun z hz hz' => hw ((h.mx z s hz).1 hz')
        exact Or.inl ⟨conductPart_le fun z hz => (h.else_le z (hn' z hz) (hm' z hz)).1,
          conductPart_le fun z hz => (h.else_le z (hn' z hz) (hm' z hz)).2⟩
  · have hy : ¬ cap y := fun hy => hx (h.alike.2 hy)
    simp only [apgProfile, hx, hy, ite_false]
    by_cases hv : Vy s
    · obtain ⟨h1, h2, h3⟩ := h.victim_y s hv
      exact Or.inr ⟨Or.inl ⟨h1, h2⟩, h3⟩
    · by_cases hw : Vx s
      · obtain ⟨h1, h2, h3⟩ := h.victim_x s hv hw
        exact Or.inr ⟨Or.inr ⟨h1, h2⟩, h3⟩
      · exact Or.inl (h.else_le s hv hw)

theorem prefersAPG_of_pairG {cap : W.Being → Prop} {l l' : C.Law} {x y : W.Being} {Vy Vx : C.State → Prop}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h : C.PairNoBetterG cap l l' x y Vy Vx)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) : C.PrefersAPG cap l' l := by
  refine (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ φ hφ => ?_
  unfold valueAPG valueP
  refine Finset.sum_le_sum fun s _ => ?_
  exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b)
    (fun b => φ (C.apgProfile cap (C.welfare l) s b)) (fun b => φ (C.apgProfile cap (C.welfare l') s b))
    (fun b => (C.weight_pos s b).le) (by simp only [hch]) (pair_phi hφ (h.apg s))
    (fun b _ hbx hby => hφ.1 (by
      unfold apgProfile
      split_ifs
      · exact conductPart_le fun z _ => hrest z b hbx hby
      · exact hrest s b hbx hby))

theorem superiorAPG_of_pairG {cap : W.Being → Prop} {l l' : C.Law} {x y : W.Being} {Vy Vx : C.State → Prop}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h : C.PairNoBetterG cap l l' x y Vy Vx)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    C.SuperiorAPG cap l' l := by
  have htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y := fun s => by
    by_cases hv : Vy s
    · exact (h.victim_y s hv).2.2
    · by_cases hw : Vx s
      · exact (h.victim_x s hv hw).2.2
      · have := h.else_le s hv hw; linarith
  exact superiorAPG_of_prefersAPG_of_id (prefersAPG_of_pairG hxy hch h hrest)
    (value_id_lt_of_total hxy hch htot hlt hrest)

end Contract
end Lex
