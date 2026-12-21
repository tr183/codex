import Lex.CascadePlain
import Lex.PermitOD
import Lex.OrderOnSplits
import Lex.ChoicesSettled
import Lex.Step1Goods

namespace Lex.PairModels

open Contract MinCascade

variable {W : World} (C : Contract W)

theorem mem_odTests {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {P : C.Law → Prop} :
    P ∈ odTests C A S compt t ↔
      P = SufferingTest C A S ∨ P = FreedomTest C compt ∨ P = RightsTest C ∨ P = Floor C t := by
  simp [odTests]

variable {C}

theorem od_tie {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
    {t : ℝ} {a b : C.Law}
    (h : ∀ P ∈ odTests C A {a, b} compt t, (P a ↔ P b)) :
    OrderOfDecision C A {a, b} compt t = {a, b} :=
  undom_of_const _ fun P hP => CascadePlain.pair_iff (h P hP)

theorem od_left {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
    {t : ℝ} {a b : C.Law}
    (hd : Dom (odTests C A {a, b} compt t) b a) :
    OrderOfDecision C A {a, b} compt t = {a} := by
  unfold OrderOfDecision
  ext l
  constructor
  · rintro ⟨rfl | rfl, hnd⟩
    · rfl
    · exact absurd hd (hnd _ (Or.inl rfl))
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro c (rfl | rfl)
    · rintro ⟨-, P, -, hP, hn⟩; exact hn hP
    · rintro ⟨-, P, hP, hPb, hPa⟩; exact hPa (hd.1 P hP hPb)

theorem od_conflict {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
    {t : ℝ} {a b : C.Law} {P Q : C.Law → Prop}
    (hP : P ∈ odTests C A {a, b} compt t) (hQ : Q ∈ odTests C A {a, b} compt t)
    (ha : P a) (hb : ¬ P b) (hb' : Q b) (ha' : ¬ Q a) :
    OrderOfDecision C A {a, b} compt t = {a, b} :=
  undom_conflict _ hP hQ ha hb hb' ha'

theorem suff_eq (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {a b : C.Law} (h : negS C a = negS C b) :
    SufferingTest C A {a, b} a ∧ SufferingTest C A {a, b} b := by
  constructor
  · refine OrderOnSplits.sufferingTest_of_negS_eq C A fun l' hl' => ?_
    rcases hl' with rfl | hl'
    · rfl
    · rw [Set.mem_singleton_iff.1 hl', h]
  · refine OrderOnSplits.sufferingTest_of_negS_eq C A fun l' hl' => ?_
    rcases hl' with rfl | hl'
    · exact h
    · rw [Set.mem_singleton_iff.1 hl']

theorem suff_pass {S : Set C.Law} {lo : C.Law} (h : ∀ l' ∈ S, ∀ s x, C.suffering lo s x ≤ C.suffering l' s x) :
    SufferingTest C id S lo := by
  intro l' hl' hsup
  obtain ⟨φ, hφ, hlt⟩ := hsup.2
  obtain ⟨T, hT⟩ := hlt.exists
  have := valueP_le_of_le (C := C) (w := negS C lo) (w' := negS C l')
    (fun s x => neg_le_neg (h l' hl' s x)) hφ T
  simp only [id] at hT
  linarith

theorem suff_fail {S : Set C.Law} {lo hi : C.Law} (hlo : lo ∈ S)
    (hle : ∀ s x, C.suffering lo s x ≤ C.suffering hi s x) (hlt : ∃ s x, C.suffering lo s x < C.suffering hi s x)
    (hx : ¬ PrefersP C (C.welfare hi) (C.welfare lo)) : ¬ SufferingTest C id S hi := by
  intro h
  have hs : SuperiorP C (negS C lo) (negS C hi) :=
    superiorP_of_le (fun s x => neg_le_neg (hle s x))
      (let ⟨s, x, h⟩ := hlt; ⟨s, x, neg_lt_neg h⟩)
  exact hx (h lo hlo hs)

theorem value_eq_valueP (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : C.value T φ l = valueP C T φ (C.welfare l) := rfl

theorem not_excused_of_util {hi lo : C.Law} (hu : ∀ᶠ T in Filter.atTop, C.value T id hi < C.value T id lo) :
    ¬ PrefersP C (C.welfare hi) (C.welfare lo) :=
  not_prefersP_of_util hu

theorem not_excused_of_split {hi lo : C.Law} (hlo : C.Justified lo) (hhi : hi ∈ C.feasible)
    (hs : ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, C.value T φ lo < C.value T φ hi) :
    ¬ PrefersP C (C.welfare hi) (C.welfare lo) :=
  fun hp => hlo.2 hi hhi ⟨hp, hs⟩

theorem freedom_free (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) {b : C.Law}
    (h : ∀ x y, C.free b x y) : FreedomTest C compt b :=
  freedomTest_of_free C h

theorem freedom_fail {compt : C.State → W.Being → Prop}
    {a b : C.Law} {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) : ¬ FreedomTest C compt a := by
  intro h
  have hge : ∀ T, C.value T id b ≤ valueP C T id (judged C compt a b p) := fun T =>
    valueP_le_of_le (fun s c => by
      unfold judged
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl) chooser_id T
  obtain ⟨T, h1, h2⟩ := ((h p x hx b hf hl).and hu).exists
  have := hge T
  linarith

theorem freedom_pass {compt : C.State → W.Being → Prop}
    {a b : C.Law} (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b) (hf : b ∈ C.feasible)
    (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) : FreedomTest C compt a := by
  intro p x hx l' hl' he
  rw [judged_congr C (ExactLift.welfare_eq C hP hl' hf he (hl p x hx))]
  have e : judged C compt a b p = C.welfare b := by
    funext s c
    unfold judged
    split_ifs with h
    · rw [h.1]; exact max_eq_left (hh p x hx s)
    · rfl
  rw [e]
  exact hu

theorem rights_all {l : C.Law} (h : ∀ x r, C.holds l x r) : RightsTest C l :=
  CascadePlain.equalRights_of_holds h _

theorem rights_iff_of_same {a b : C.Law} (hh : ∀ x r, C.holds a x r ↔ C.holds b x r) :
    RightsTest C a ↔ RightsTest C b := by
  constructor
  · intro h r x y cx cy hxy; rw [← hh, ← hh]; exact h r x y cx cy hxy
  · intro h r x y cx cy hxy; rw [hh, hh]; exact h r x y cx cy hxy

theorem rights_iff_of_all {a b : C.Law} (ha : ∀ x r, C.holds a x r) (hb : ∀ x r, C.holds b x r) :
    RightsTest C a ↔ RightsTest C b :=
  iff_of_true (rights_all ha) (rights_all hb)

section Shapes

variable {compt : C.State → W.Being → Prop} {t : ℝ} {a b : C.Law}

theorem plain_eq (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hs : negS C a = negS C b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) := by
  obtain ⟨sa, sb⟩ := suff_eq (C := C) id hs
  have fa := freedom_free compt (fun l _ _ => l) hfa
  have fb := freedom_free compt (fun l _ _ => l) hfb
  refine ⟨fun hfl => od_tie fun P hP => ?_, fun h1 h2 => od_left ⟨fun P hP hPb => ?_, Floor C t,
    (mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩⟩
  · rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1

theorem plain_less (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass fun l' hl' s x => by
    rcases hl' with rfl | hl'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hl']; exact hle s x
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail (Or.inl rfl) hle hlt hx
  have fa := freedom_free compt (fun l _ _ => l) hfa
  refine ⟨fun hfl => od_left ⟨fun P hP hPb => ?_, _, (mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
    fun h1 h2 => od_conflict ((mem_odTests C).2 (Or.inl rfl)) ((mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      sa sb h1 h2⟩
  rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact fa
  · exact hR.2 hPb
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

theorem curb_eq_free {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hs : negS C a = negS C b) (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  obtain ⟨sa, sb⟩ := suff_eq (C := C) id hs
  have fa : ¬ FreedomTest C compt a := freedom_fail hx hl hf hu
  have fb := freedom_free compt (fun l _ _ => l) hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => ?_, fun h1 h2 => od_conflict ((mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((mem_odTests C).2 (Or.inr (Or.inl rfl))) h1 h2 fb fa⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
    intro P hP hPa
    rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact absurd hPa fa
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  rw [hS] at key ⊢
  exact od_left ⟨key, _, (mem_odTests C).2 (Or.inr (Or.inl rfl)), fb, fa⟩

theorem curb_eq_util (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hP : ProvisionsComplete C) (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hs : negS C a = negS C b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {b}) := by
  obtain ⟨sa, sb⟩ := suff_eq (C := C) id hs
  have fa : FreedomTest C compt a := freedom_pass hl hf hP hh hu
  have fb := freedom_free compt (fun l _ _ => l) hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => od_tie fun P hP => ?_, fun h1 h2 => od_left ⟨fun P hP hPb => ?_, Floor C t,
    (mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun h1 h2 => ?_⟩
  · rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1
  · have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
      intro P hP hPa
      rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact sb
      · exact fb
      · exact hR.1 hPa
      · exact absurd hPa h2
    rw [hS] at key ⊢
    exact od_left ⟨key, Floor C t, (mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

theorem curb_protect_conflict {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x)
    (hlt : ∃ s x, C.suffering a s x < C.suffering b s x) (hnx : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    OrderOfDecision C id {a, b} compt t = {a, b} := by
  have sa : SufferingTest C id {a, b} a := suff_pass fun l' hl' s y => by
    rcases hl' with rfl | hl'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hl']; exact hle s y
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail (Or.inl rfl) hle hlt hnx
  exact od_conflict ((mem_odTests C).2 (Or.inl rfl)) ((mem_odTests C).2 (Or.inr (Or.inl rfl))) sa sb
    (freedom_free compt (fun l _ _ => l) hfb) (freedom_fail hx hl hf hu)

theorem curb_protect_util (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hP : ProvisionsComplete C) (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hR : RightsTest C a ↔ RightsTest C b)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass fun l' hl' s y => by
    rcases hl' with rfl | hl'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hl']; exact hle s y
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail (Or.inl rfl) hle hlt (not_excused_of_util hu)
  have fa : FreedomTest C compt a := freedom_pass hl hf hP hh hu
  refine ⟨fun hfl => od_left ⟨fun P hP hPb => ?_, _, (mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
    fun h1 h2 => od_conflict ((mem_odTests C).2 (Or.inl rfl)) ((mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      sa sb h1 h2⟩
  rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact fa
  · exact hR.2 hPb
  · rcases hfl with h | h
    · exact h
    · exact absurd hPb h

theorem curb_harm (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hle : ∀ s x, C.suffering b s x ≤ C.suffering a s x) (hlt : ∃ s x, C.suffering b s x < C.suffering a s x)
    (hnx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sb : SufferingTest C id {a, b} b := suff_pass fun l' hl' s y => by
    rcases hl' with rfl | hl'
    · exact hle s y
    · rw [Set.mem_singleton_iff.1 hl']
  have sa : ¬ SufferingTest C id {a, b} a := suff_fail (Or.inr rfl) hle hlt hnx
  have fb := freedom_free compt (fun l _ _ => l) hfb
  have hS : ({a, b} : Set C.Law) = {b, a} := Set.pair_comm a b
  refine ⟨fun hfl => ?_, fun h1 h2 => od_conflict ((mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))
      ((mem_odTests C).2 (Or.inl rfl)) h1 h2 sb sa⟩
  have key : ∀ P ∈ odTests C id ({a, b} : Set C.Law) compt t, P a → P b := by
    intro P hP hPa
    rcases (mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact absurd hPa sa
    · exact fb
    · exact hR.1 hPa
    · rcases hfl with h | h
      · exact h
      · exact absurd hPa h
  have sb' : SufferingTest C id ({b, a} : Set C.Law) b := hS ▸ sb
  have sa' : ¬ SufferingTest C id ({b, a} : Set C.Law) a := hS ▸ sa
  rw [hS] at key ⊢
  exact od_left ⟨key, _, (mem_odTests C).2 (Or.inl rfl), sb', sa'⟩

end Shapes

section Money

variable {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}

theorem dep_negS_eq (hD : Step1Goods.Deprivation C g d σ θ) {a b : C.Law} (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) : negS C a = negS C b := by
  funext s x
  simp only [negS, hD.suffering_eq_of_above hd hg s x]

theorem dep_le (hD : Step1Goods.Deprivation C g d σ θ) {a b : C.Law} (hd : ∀ s x, d a s x = d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) : ∀ s x, C.suffering a s x ≤ C.suffering b s x :=
  hD.suffering_le (l := b) (l' := a) (fun s x => (hd s x).le) hsafe

theorem dep_lt (hD : Step1Goods.Deprivation C g d σ θ) {a b : C.Law} (hd : ∀ s x, d a s x = d b s x)
    (h : ∃ s x, σ (g a s x) < σ (g b s x)) : ∃ s x, C.suffering a s x < C.suffering b s x := by
  obtain ⟨s, x, h⟩ := h
  exact ⟨s, x, by rw [hD.split, hD.split, hd s x]; linarith⟩

variable {compt : C.State → W.Being → Prop} {t : ℝ} {a b : C.Law}

theorem money_plain_above (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) (hfa : ∀ x y, C.free a x y)
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) :=
  plain_eq hfa hfb hR (dep_negS_eq hD hd hg)

theorem money_plain_below (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) (hdep : ∃ s x, σ (g a s x) < σ (g b s x))
    (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) :=
  plain_less hfa hR (dep_le hD hd hsafe) (dep_lt hD hd hdep) hx

theorem money_curb_above (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b)
    (hf : b ∈ C.feasible) {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) :
    ((∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) →
      ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b})) ∧
    (ProvisionsComplete C → (∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p) →
      (∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) →
      ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {b})) :=
  ⟨fun hu => curb_eq_free hx (hl p x hx) hf hfb hR (dep_negS_eq hD hd hg) hu,
    fun hP hh hu => curb_eq_util hl hf hP hh hu hfb hR (dep_negS_eq hD hd hg)⟩

theorem money_curb_below (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) (hdep : ∃ s x, σ (g a s x) < σ (g b s x))
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b) (hf : b ∈ C.feasible)
    {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hnx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) →
      OrderOfDecision C id {a, b} compt t = {a, b}) ∧
    (ProvisionsComplete C → (∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p) →
      (∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) →
      ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
        (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b})) :=
  ⟨fun hu => curb_protect_conflict hx (hl p x hx) hf hfb (dep_le hD hd hsafe) (dep_lt hD hd hdep) hnx hu,
    fun hP hh hu => curb_protect_util hl hf hP hh hu hR (dep_le hD hd hsafe) (dep_lt hD hd hdep)⟩

theorem money_curb_harm (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hsafe : ∀ s x, g b s x < g a s x → θ ≤ g b s x) (hdep : ∃ s x, σ (g b s x) < σ (g a s x))
    (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hnx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    ((Floor C t b ∨ ¬ Floor C t a) → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) :=
  curb_harm hfb hR (dep_le hD (fun s x => (hd s x).symm) hsafe) (dep_lt hD (fun s x => (hd s x).symm) hdep) hnx

theorem dep_floor_mono (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s x, C.welfare l s x = g l s x - C.suffering l s x) {a b : C.Law}
    (hda : ∀ s x, d a s x = 0) (hdb : ∀ s x, d b s x = 0)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) (hdep : ∃ s x, σ (g a s x) < σ (g b s x)) (t : ℝ) :
    Floor C t b → Floor C t a := by
  intro hb s x
  obtain ⟨s0, x0, h0⟩ := hdep
  have n0 := hD.nonneg (g a s0 x0)
  have below : g b s0 x0 < θ := by
    by_contra hc; rw [hD.zero _ (le_of_not_gt hc)] at h0; linarith
  have tb : t < θ := by
    have := hb s0 x0
    rw [hw, hD.split, hdb] at this
    linarith [hD.nonneg (g b s0 x0)]
  rcases lt_or_ge (g a s x) (g b s x) with h | h
  · have ha := hsafe s x h
    rw [hw, hD.split, hda, hD.zero _ ha]; linarith
  · have := hb s x
    rw [hw, hD.split, hdb] at this
    rw [hw, hD.split, hda]
    linarith [hD.anti h]

theorem money_plain_below_all (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s x, C.welfare l s x = g l s x - C.suffering l s x) (hda : ∀ s x, d a s x = 0)
    (hdb : ∀ s x, d b s x = 0) (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x)
    (hdep : ∃ s x, σ (g a s x) < σ (g b s x)) (hfa : ∀ x y, C.free a x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    OrderOfDecision C id {a, b} compt t = {a} := by
  refine (money_plain_below hD (fun s x => by rw [hda, hdb]) hsafe hdep hfa hR hx).1 ?_
  by_cases h : Floor C t b
  · exact Or.inl (dep_floor_mono hD hw hda hdb hsafe hdep t h)
  · exact Or.inr h

theorem money_curb_below_all (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s x, C.welfare l s x = g l s x - C.suffering l s x) (hda : ∀ s x, d a s x = 0)
    (hdb : ∀ s x, d b s x = 0) (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x)
    (hdep : ∃ s x, σ (g a s x) < σ (g b s x)) (hR : RightsTest C a ↔ RightsTest C b)
    (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b) (hf : b ∈ C.feasible) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) :
    OrderOfDecision C id {a, b} compt t = {a} := by
  have hd : ∀ s x, d a s x = d b s x := fun s x => by rw [hda, hdb]
  refine (curb_protect_util hl hf hP hh hu hR (dep_le hD hd hsafe) (dep_lt hD hd hdep)).1 ?_
  by_cases h : Floor C t b
  · exact Or.inl (dep_floor_mono hD hw hda hdb hsafe hdep t h)
  · exact Or.inr h

theorem money_curb_harm_all (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s x, C.welfare l s x = g l s x - C.suffering l s x) (hda : ∀ s x, d a s x = 0)
    (hdb : ∀ s x, d b s x = 0) (hsafe : ∀ s x, g b s x < g a s x → θ ≤ g b s x)
    (hdep : ∃ s x, σ (g b s x) < σ (g a s x)) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hnx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    OrderOfDecision C id {a, b} compt t = {b} := by
  refine (money_curb_harm hD (fun s x => by rw [hda, hdb]) hsafe hdep hfb hR hnx).1 ?_
  by_cases h : Floor C t a
  · exact Or.inl (dep_floor_mono hD hw hdb hda hsafe hdep t h)
  · exact Or.inr h

end Money

theorem many_alike (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ)
    (hfree : ∀ l b x, C.free l b x) (hholds : ∀ l b r, C.holds l b r)
    (hw : ∀ l ∈ S, ∀ l' ∈ S, C.welfare l = C.welfare l') (hs : ∀ l ∈ S, ∀ l' ∈ S, negS C l = negS C l') :
    OrderOfDecision C A S compt t = S := by
  refine undom_of_const _ fun P hP a ha b hb => ?_
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · unfold SufferingTest ExcusedV
    rw [hs a ha b hb, hw a ha b hb]
  · exact iff_of_true (freedomTest_of_free C fun _ _ => hfree _ _ _) (freedomTest_of_free C fun _ _ => hfree _ _ _)
  · exact iff_of_true (fun _ _ _ _ _ _ => iff_of_true (hholds _ _ _) (hholds _ _ _))
      (fun _ _ _ _ _ _ => iff_of_true (hholds _ _ _) (hholds _ _ _))
  · unfold Floor
    rw [hw a ha b hb]

end Lex.PairModels
