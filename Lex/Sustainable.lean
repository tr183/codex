import Lex.CascadePlain

namespace Lex.Sustainable

open Contract MinCascade

section Dominance

variable {α : Type*}

theorem dom_irrefl (Ps : List (α → Prop)) (a : α) : ¬ Dom Ps a a :=
  fun ⟨_, _, _, h, hn⟩ => hn h

theorem dom_trans {Ps : List (α → Prop)} {a b c : α} (hab : Dom Ps a b) (hbc : Dom Ps b c) : Dom Ps a c := by
  obtain ⟨h1, P, hP, hPb, hPa⟩ := hab
  exact ⟨fun Q hQ hQa => hbc.1 Q hQ (h1 Q hQ hQa), P, hP, hbc.1 P hP hPb, hPa⟩

theorem exists_undom_of_test {Ps : List (α → Prop)} {P : α → Prop} (hP : P ∈ Ps) {S : Set α} (hS : S.Finite)
    (h : ∃ a ∈ S, P a) : ∃ a ∈ undom Ps S, P a := by
  obtain ⟨a₀, ha₀, hPa₀⟩ := h
  obtain ⟨m, ⟨hmS, hPm⟩, -, hmax⟩ := exists_maximal_above (fun x m => Dom Ps m x) (dom_irrefl Ps)
    (fun _ _ _ hxy hyz => dom_trans hyz hxy) (hS.subset (fun _ hx => hx.1) : {x | x ∈ S ∧ P x}.Finite)
    (show a₀ ∈ {x | x ∈ S ∧ P x} from ⟨ha₀, hPa₀⟩)
  refine ⟨m, ⟨hmS, fun b hb hd => hmax b ⟨hb, hd.1 P hP hPm⟩ hd⟩, hPm⟩

theorem pair_band_at_sustainable {Ps : List (α → Prop)} {P : α → Prop} (hP : P ∈ Ps) {a b : α} (hb : P b)
    (ha : ¬ P a) :
    b ∈ undom Ps {a, b} ∧ (a ∈ undom Ps {a, b} ↔ ∃ Q ∈ Ps, Q a ∧ ¬ Q b) := by
  refine ⟨⟨Or.inr rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro c (rfl | rfl)
    · exact fun hd => ha (hd.1 P hP hb)
    · exact dom_irrefl Ps _
  · rintro ⟨-, hnd⟩
    by_contra hno
    push Not at hno
    exact hnd b (Or.inr rfl) ⟨fun Q hQ hQa => hno Q hQ hQa, P, hP, hb, ha⟩
  · rintro ⟨Q, hQ, hQa, hQb⟩
    refine ⟨Or.inl rfl, ?_⟩
    rintro c (rfl | rfl)
    · exact dom_irrefl Ps _
    · exact fun hd => hQb (hd.1 Q hQ hQa)

end Dominance

section Level

variable {W : World} (C : Contract W)

def SustainableOn (M : Set C.Law) (t : ℝ) : Prop :=
  (∃ l ∈ M, Floor C t l) ∧ ∀ l ∈ M, ∀ t', Floor C t' l → t' ≤ t

def SustainableLevel (t : ℝ) : Prop := SustainableOn C C.feasible t

variable {C}

theorem floor_mono {t t' : ℝ} {l : C.Law} (h : Floor C t l) (ht : t' ≤ t) : Floor C t' l :=
  fun s b => ht.trans (h s b)

theorem SustainableOn.unique {M : Set C.Law} {t t' : ℝ} (h : SustainableOn C M t) (h' : SustainableOn C M t') :
    t = t' := by
  obtain ⟨l, hl, hf⟩ := h.1
  obtain ⟨l', hl', hf'⟩ := h'.1
  exact le_antisymm (h'.2 l hl t hf) (h.2 l' hl' t' hf')

theorem SustainableOn.highest {M : Set C.Law} {t : ℝ} (h : SustainableOn C M t) {l : C.Law} (hl : Floor C t l) :
    ∀ l' ∈ M, ∀ t', Floor C t' l' → Floor C t' l :=
  fun l' hl' t' hf' => floor_mono hl (h.2 l' hl' t' hf')

theorem SustainableOn.not_above {M : Set C.Law} {t t' : ℝ} (h : SustainableOn C M t) (ht : t < t') :
    ∀ l ∈ M, ¬ Floor C t' l :=
  fun l hl hf => absurd (h.2 l hl t' hf) (not_le.2 ht)

theorem sustainableOn_pair {a b : C.Law} {ma mb : ℝ} (hfa : ∀ t, Floor C t a ↔ t ≤ ma)
    (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hlt : ma ≤ mb) : SustainableOn C {a, b} mb := by
  refine ⟨⟨b, Or.inr rfl, (hfb mb).2 le_rfl⟩, ?_⟩
  rintro l (rfl | rfl) t' hf
  · exact ((hfa t').1 hf).trans hlt
  · exact (hfb t').1 hf

end Level

section OD

variable {W : World} {C : Contract W}

theorem exists_justified_floor (hfin : C.feasible.Finite) {t : ℝ} (h : ∃ l ∈ C.feasible, Floor C t l) :
    ∃ l, C.Justified l ∧ Floor C t l := by
  obtain ⟨l₀, hl₀, hf₀⟩ := h
  obtain ⟨l, hl⟩ := Contract.exists_justifiedWithin_of_finite (C := C) {l | ∀ s b, t ≤ C.welfare l s b} hfin
    ⟨l₀, hf₀, hl₀⟩
  exact ⟨l, Contract.justified_of_floor (C := C) hl, hl.2.1⟩

theorem od_floor_mem (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {S : Set C.Law} (hS : S.Finite)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) {t : ℝ}
    (h : ∃ l ∈ S, Floor C t l) : ∃ l ∈ C.OrderOfDecision A S compt lift t, Floor C t l :=
  exists_undom_of_test (P := Floor C t) (by simp [odTests]) hS h

theorem od_permits_highest_guarantee (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (hfin : C.feasible.Finite)
    {t : ℝ} (ht : SustainableLevel C t) :
    ∃ l ∈ C.OrderOfDecision A {k | C.Justified k} compt lift t,
      Floor C t l ∧ ∀ l' ∈ C.feasible, ∀ t', Floor C t' l' → Floor C t' l := by
  obtain ⟨l₀, hj₀, hf₀⟩ := exists_justified_floor hfin ht.1
  have hJfin : {k | C.Justified k}.Finite := hfin.subset fun k hk => hk.1
  obtain ⟨l, hl, hfl⟩ := od_floor_mem A hJfin compt lift ⟨l₀, hj₀, hf₀⟩
  exact ⟨l, hl, hfl, ht.highest hfl⟩

theorem od_pair_at_sustainable (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) {t : ℝ} {a b : C.Law}
    (hb : Floor C t b) (ha : ¬ Floor C t a) :
    b ∈ C.OrderOfDecision A {a, b} compt lift t ∧
      (a ∈ C.OrderOfDecision A {a, b} compt lift t ↔
        ∃ Q ∈ C.odTests A {a, b} compt lift t, Q a ∧ ¬ Q b) :=
  pair_band_at_sustainable (P := Floor C t) (by simp [odTests]) hb ha

theorem cascade_pair_band_at_sustainable (hP : CascadePlain.Plain C) (I : Institutions C) {a b : C.Law}
    (hJ : {k | C.Justified k} = {a, b}) (h0 : VeiledProtects C a ↔ VeiledProtects C b) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hlt : ma < mb) :
    SustainableOn C {a, b} mb ∧ C.Cascade I mb = {b} ∧
      undom (TieBreaks.tests C I mb) {a, b} = {b} ∧ ∀ t, mb < t → ∀ l ∈ ({a, b} : Set C.Law), ¬ Floor C t l := by
  have ja : C.Justified a := by rw [Set.ext_iff] at hJ; exact (hJ a).2 (Or.inl rfl)
  have jb : C.Justified b := by rw [Set.ext_iff] at hJ; exact (hJ b).2 (Or.inr rfl)
  have hS := sustainableOn_pair hfa hfb hlt.le
  have hna : ¬ Floor C mb a := fun h => absurd ((hfa mb).1 h) (not_le.2 hlt)
  refine ⟨hS, (hP.cascade_pair_band I hJ h0 hfa hfb hlt).2.2 mb hlt le_rfl,
    hP.undom_pair_floor I mb ja jb h0 hna ((hfb mb).2 le_rfl), fun t ht => hS.not_above ht⟩

theorem sustainable_of_pair {a b : C.Law} (hF : C.feasible = {a, b}) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hlt : ma ≤ mb) : SustainableLevel C mb := by
  unfold SustainableLevel; rw [hF]; exact sustainableOn_pair hfa hfb hlt

end OD

end Lex.Sustainable
