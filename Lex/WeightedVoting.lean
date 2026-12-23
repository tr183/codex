import Lex.Arrow
import Lex.Assemble
import Lex.General.Shared

open Finset

namespace Lex.WeightedVoting

open Contract (turnout sfor wcost felt felt_id felt_ratio)

universe u v

abbrev Pref (α : Type v) := Lex.Arrow.Pref α

namespace Pref

variable {α : Type v}

theorem asymm (p : Pref α) {a b : α} (h : p.rel a b) : ¬ p.rel b a := Lex.Arrow.Pref.asymm p h
theorem ne (p : Pref α) {a b : α} (h : p.rel a b) : a ≠ b := Lex.Arrow.Pref.ne p h
theorem rel_swap (p : Pref α) {a b : α} (hab : a ≠ b) : p.rel b a ↔ ¬ p.rel a b :=
  Lex.Arrow.Pref.rel_swap p hab

abbrev lex (f : α → ℕ) (p : Pref α) : Pref α := Lex.Arrow.Pref.lex f p
theorem lex_of_lt {f : α → ℕ} {p : Pref α} {a b : α} (h : f a < f b) : (lex f p).rel a b := Or.inl h
theorem lex_iff_of_eq {f : α → ℕ} {p : Pref α} {a b : α} (h : f a = f b) : (lex f p).rel a b ↔ p.rel a b :=
  Lex.Arrow.Pref.lex_iff_of_eq h

abbrev ofEmb {β : Type*} [LinearOrder β] (e : α ↪ β) : Pref α := Lex.Arrow.Pref.ofEmb e

noncomputable abbrev base (α : Type v) : Pref α := Lex.Arrow.Pref.base α

abbrev First (p : Pref α) (b : α) : Prop := Lex.Arrow.Pref.First p b

abbrev Last (p : Pref α) (b : α) : Prop := Lex.Arrow.Pref.Last p b

variable [DecidableEq α]

abbrev toFirst (p : Pref α) (b : α) : Pref α := Lex.Arrow.Pref.toFirst p b

abbrev toLast (p : Pref α) (b : α) : Pref α := Lex.Arrow.Pref.toLast p b
theorem toFirst_first (p : Pref α) (b : α) : (p.toFirst b).First b := Lex.Arrow.Pref.toFirst_first p b
theorem toLast_last (p : Pref α) (b : α) : (p.toLast b).Last b := Lex.Arrow.Pref.toLast_last p b
theorem toFirst_rel (p : Pref α) {b x y : α} (hx : x ≠ b) (hy : y ≠ b) : (p.toFirst b).rel x y ↔ p.rel x y :=
  Lex.Arrow.Pref.toFirst_rel p hx hy

end Pref

open Pref

abbrev Profile (ι : Type u) (α : Type v) := ι → Pref α

abbrev SWF (ι : Type u) (α : Type v) := Lex.Arrow.SWF ι α

namespace SWF

variable {ι : Type u} {α : Type v} (F : SWF ι α)

abbrev WeakPareto : Prop := Lex.Arrow.SWF.WeakPareto F

abbrev IIA : Prop := Lex.Arrow.SWF.IIA F

abbrev Dictator (d : ι) : Prop := Lex.Arrow.SWF.Dictator F d

abbrev Dictatorial : Prop := Lex.Arrow.SWF.Dictatorial F

def Decisive (S : Finset ι) : Prop := ∀ (P : Profile ι α) a b, (∀ i ∈ S, (P i).rel a b) → ¬ F.R P b a

end SWF

open SWF

section Tally

variable {ι : Type u} {α : Type v} [Fintype ι] (w : ι → ℝ)

noncomputable def standing (S : Finset ι) : ℝ := ∑ i ∈ S, w i

noncomputable def total : ℝ := ∑ i, w i

open Classical in

noncomputable def wfor (P : Profile ι α) (a b : α) : ℝ := ∑ i ∈ univ.filter (fun i => (P i).rel a b), w i

def WMaj (P : Profile ι α) (a b : α) : Prop := wfor w P b a < wfor w P a b

def Generic : Prop := ∀ S : Finset ι, 2 * standing w S ≠ total w

variable {w}

theorem standing_univ : standing w univ = total w := rfl

omit [Fintype ι] in

theorem standing_nonneg (hw : ∀ i, 0 ≤ w i) (S : Finset ι) : 0 ≤ standing w S :=
  sum_nonneg fun i _ => hw i

theorem total_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ total w :=
  sum_nonneg fun i _ => hw i

theorem standing_add_compl [DecidableEq ι] (S : Finset ι) : standing w S + standing w Sᶜ = total w :=
  sum_add_sum_compl S w

omit [Fintype ι] in

theorem standing_mono (hw : ∀ i, 0 ≤ w i) {S T : Finset ι} (h : S ⊆ T) : standing w S ≤ standing w T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i

omit [Fintype ι] in

theorem le_standing (hw : ∀ i, 0 ≤ w i) {S : Finset ι} {i : ι} (hi : i ∈ S) : w i ≤ standing w S :=
  single_le_sum (fun j _ => hw j) hi

theorem wfor_add (P : Profile ι α) {a b : α} (hab : a ≠ b) : wfor w P a b + wfor w P b a = total w := by
  classical
  have h := sum_filter_add_sum_filter_not (univ : Finset ι) (fun i => (P i).rel a b) w
  have e : (univ.filter fun i => ¬ (P i).rel a b) = univ.filter fun i => (P i).rel b a :=
    filter_congr fun i _ => ((P i).rel_swap hab).symm
  rw [e] at h
  exact h

theorem wfor_mono (hw : ∀ i, 0 ≤ w i) {P Q : Profile ι α} {a b c d : α} (h : ∀ i, (P i).rel a b → (Q i).rel c d) :
    wfor w P a b ≤ wfor w Q c d := by
  classical
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.2 ⟨mem_univ _, h i (mem_filter.1 hi).2⟩) fun i _ _ => hw i

theorem standing_le_wfor (hw : ∀ i, 0 ≤ w i) (P : Profile ι α) {a b : α} (S : Finset ι)
    (h : ∀ i ∈ S, (P i).rel a b) : standing w S ≤ wfor w P a b := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.2 ⟨mem_univ _, h i hi⟩) fun i _ _ => hw i

theorem wfor_eq_standing {P : Profile ι α} {a b : α} {S : Finset ι} (h : ∀ i, (P i).rel a b ↔ i ∈ S) :
    wfor w P a b = standing w S := by
  classical
  unfold wfor standing
  congr 1
  ext i
  simp [h i]

theorem wfor_congr {P Q : Profile ι α} {a b : α} (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) :
    wfor w P a b = wfor w Q a b := by
  classical
  unfold wfor
  congr 1
  ext i
  simp [h i]

theorem WMaj.asymm {P : Profile ι α} {a b : α} (h : WMaj w P a b) : ¬ WMaj w P b a :=
  fun h' => lt_asymm h h'

theorem WMaj.ne {P : Profile ι α} {a b : α} (h : WMaj w P a b) : a ≠ b := by
  rintro rfl
  exact lt_irrefl _ h

theorem wmaj_iia {P Q : Profile ι α} {a b : α} (hab : a ≠ b) (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) :
    WMaj w P a b ↔ WMaj w Q a b := by
  have h' : ∀ i, (P i).rel b a ↔ (Q i).rel b a := fun i => by
    rw [(P i).rel_swap hab, (Q i).rel_swap hab, h i]
  unfold WMaj
  rw [wfor_congr h, wfor_congr h']

theorem wmaj_pareto (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {a b : α} (h : ∀ i, 0 < w i → (P i).rel a b)
    (hpos : ∃ i, 0 < w i) : WMaj w P a b := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpos
  have hab : a ≠ b := (P i₀).ne (h i₀ hi₀)
  have hz : wfor w P b a = 0 := by
    unfold wfor
    refine sum_eq_zero fun i hi => ?_
    rcases (hw i).lt_or_eq with hp | hp
    · exact absurd (mem_filter.1 hi).2 ((P i).asymm (h i hp))
    · exact hp.symm
  have hp : w i₀ ≤ wfor w P a b :=
    single_le_sum (f := w) (fun j _ => hw j) (mem_filter.2 ⟨mem_univ _, h i₀ hi₀⟩)
  unfold WMaj
  linarith

open Classical in

noncomputable def rank3 (a b c : α) (t : α) : ℕ :=
  if t = a then 0 else if t = b then 1 else if t = c then 2 else 3

open Classical in

noncomputable def cycleProfile (g : ι → Fin 3) (x y z : α) : Profile ι α := fun i =>
  (base α).lex (if g i = 0 then rank3 x y z else if g i = 1 then rank3 y z x else rank3 z x y)

theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

omit [Fintype ι] in
set_option linter.unusedSimpArgs false in

theorem cycleProfile_rel {g : ι → Fin 3} {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (i : ι) :
    ((cycleProfile g x y z i).rel y x ↔ g i = 1) ∧ ((cycleProfile g x y z i).rel z y ↔ g i = 2) ∧
      ((cycleProfile g x y z i).rel x z ↔ g i = 0) := by
  have r : ∀ {a b : α} {f : α → ℕ}, f a < f b → ((base α).lex f).rel a b := fun h => lex_of_lt h
  rcases fin3_cases (g i) with h | h | h
  · have h1 : (cycleProfile g x y z i).rel x y := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h2 : (cycleProfile g x y z i).rel y z := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h3 : (cycleProfile g x y z i).rel x z := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    exact ⟨iff_of_false (Pref.asymm _ h1) (by rw [h]; decide), iff_of_false (Pref.asymm _ h2) (by rw [h]; decide),
      iff_of_true h3 h⟩
  · have h1 : (cycleProfile g x y z i).rel y x := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h2 : (cycleProfile g x y z i).rel y z := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h3 : (cycleProfile g x y z i).rel z x := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    exact ⟨iff_of_true h1 h, iff_of_false (Pref.asymm _ h2) (by rw [h]; decide),
      iff_of_false (Pref.asymm _ h3) (by rw [h]; decide)⟩
  · have h1 : (cycleProfile g x y z i).rel x y := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h2 : (cycleProfile g x y z i).rel z y := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    have h3 : (cycleProfile g x y z i).rel z x := r (by simp [h, rank3, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hyz,
      Ne.symm hxz])
    exact ⟨iff_of_false (Pref.asymm _ h1) (by rw [h]; decide), iff_of_true h2 h,
      iff_of_false (Pref.asymm _ h3) (by rw [h]; decide)⟩

theorem wcycle {g : ι → Fin 3} (hg : ∀ k, 2 * standing w (univ.filter fun i => g i = k) < total w) {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    WMaj w (cycleProfile g x y z) x y ∧ WMaj w (cycleProfile g x y z) y z ∧ WMaj w (cycleProfile g x y z) z x := by
  have e1 : wfor w (cycleProfile g x y z) y x = standing w (univ.filter fun i => g i = 1) :=
    wfor_eq_standing fun i => by simp [(cycleProfile_rel hxy hyz hxz i).1]
  have e2 : wfor w (cycleProfile g x y z) z y = standing w (univ.filter fun i => g i = 2) :=
    wfor_eq_standing fun i => by simp [(cycleProfile_rel hxy hyz hxz i).2.1]
  have e0 : wfor w (cycleProfile g x y z) x z = standing w (univ.filter fun i => g i = 0) :=
    wfor_eq_standing fun i => by simp [(cycleProfile_rel hxy hyz hxz i).2.2]
  have a1 := wfor_add (w := w) (cycleProfile g x y z) hxy
  have a2 := wfor_add (w := w) (cycleProfile g x y z) hyz
  have a3 := wfor_add (w := w) (cycleProfile g x y z) hxz
  have g0 := hg 0
  have g1 := hg 1
  have g2 := hg 2
  refine ⟨?_, ?_, ?_⟩ <;> unfold WMaj <;> linarith

theorem wmaj_follows_bloc (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {p : Pref α} {S : Finset ι}
    (hS : ∀ i ∈ S, P i = p) (hh : total w ≤ 2 * standing w S) {a b : α} (h : WMaj w P a b) : p.rel a b := by
  have hab := h.ne
  by_contra hn
  have hba : p.rel b a := (p.total hab).resolve_left hn
  have h1 := standing_le_wfor hw P S fun i hi => by rw [hS i hi]; exact hba
  have h2 := wfor_add (w := w) P hab
  unfold WMaj at h
  linarith

theorem no_wcycle_of_bloc (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {p : Pref α} {S : Finset ι}
    (hS : ∀ i ∈ S, P i = p) (hh : total w ≤ 2 * standing w S) {x y z : α} (h1 : WMaj w P x y)
    (h2 : WMaj w P y z) : ¬ WMaj w P z x := fun h3 =>
  p.asymm (p.trans (wmaj_follows_bloc hw hS hh h1) (wmaj_follows_bloc hw hS hh h2))
    (wmaj_follows_bloc hw hS hh h3)

end Tally

section TWeights

variable {ι : Type u} {α : Type v} {Λ : Type*} [Fintype ι] [DecidableEq Λ]

noncomputable def tweight (ℓ : ι → Λ) (σ : Λ → ℝ) (v : ι) : ℝ :=
  σ (ℓ v) / ((univ.filter fun u => ℓ u = ℓ v).card : ℝ)

theorem tweight_nonneg {ℓ : ι → Λ} {σ : Λ → ℝ} (hσ : ∀ L, 0 ≤ σ L) (v : ι) : 0 ≤ tweight ℓ σ v :=
  div_nonneg (hσ _) (Nat.cast_nonneg _)

theorem lineage_sum (ℓ : ι → Λ) (σ : Λ → ℝ) (v : ι) :
    standing (tweight ℓ σ) (univ.filter fun u => ℓ u = ℓ v) = σ (ℓ v) := by
  have hpos : (0 : ℝ) < (univ.filter fun u => ℓ u = ℓ v).card := by
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp⟩
  have : ∀ u ∈ univ.filter (fun u => ℓ u = ℓ v),
      tweight ℓ σ u = σ (ℓ v) / ((univ.filter fun u' => ℓ u' = ℓ v).card : ℝ) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    unfold tweight
    rw [hu]
  unfold standing
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem standing_lineage (ℓ : ι → Λ) (σ : Λ → ℝ) {L : Λ} (hL : L ∈ univ.image ℓ) :
    standing (tweight ℓ σ) (univ.filter fun u => ℓ u = L) = σ L := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 hL
  exact lineage_sum ℓ σ v

theorem total_tweight (ℓ : ι → Λ) (σ : Λ → ℝ) : total (tweight ℓ σ) = ∑ L ∈ univ.image ℓ, σ L := by
  unfold total
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image ℓ) (g := ℓ)
    (fun i _ => mem_image_of_mem ℓ (mem_univ i))]
  exact sum_congr rfl fun L hL => standing_lineage ℓ σ hL

theorem cycle_three_lineages {ℓ : ι → Fin 3} (hℓ : Function.Surjective ℓ) {σ : Fin 3 → ℝ}
    (hσ : ∀ k, 2 * σ k < σ 0 + σ 1 + σ 2) {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    WMaj (tweight ℓ σ) (cycleProfile ℓ x y z) x y ∧ WMaj (tweight ℓ σ) (cycleProfile ℓ x y z) y z ∧
      WMaj (tweight ℓ σ) (cycleProfile ℓ x y z) z x := by
  have himg : univ.image ℓ = univ := image_univ_of_surjective hℓ
  have ht : total (tweight ℓ σ) = σ 0 + σ 1 + σ 2 := by
    rw [total_tweight, himg, Fin.sum_univ_three]
  refine wcycle (fun k => ?_) hxy hyz hxz
  rw [standing_lineage ℓ σ (by rw [himg]; exact mem_univ k), ht]
  exact hσ k

theorem cycle_three_persons {ℓ : ι → Fin 3} (hℓ : Function.Surjective ℓ) {x y z : α} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    WMaj (tweight ℓ fun _ => 1) (cycleProfile ℓ x y z) x y ∧ WMaj (tweight ℓ fun _ => 1) (cycleProfile ℓ x y z) y z ∧
      WMaj (tweight ℓ fun _ => 1) (cycleProfile ℓ x y z) z x :=
  cycle_three_lineages hℓ (fun _ => by norm_num) hxy hyz hxz

end TWeights

section WArrow

variable {ι : Type u} {α : Type v} [Fintype ι] {w : ι → ℝ}

omit [Fintype ι] in

theorem dictator_iff_decisive {F : SWF ι α} {d : ι} : F.Dictator d ↔ F.Decisive {d} :=
  ⟨fun h P a b hS => h P a b (hS d (mem_singleton_self d)),
    fun h P a b hd => h P a b fun i hi => by rw [mem_singleton.1 hi]; exact hd⟩

theorem wmaj_decisive_iff (hw : ∀ i, 0 ≤ w i) (hα : ∃ a b : α, a ≠ b) (S : Finset ι) :
    (∀ (P : Profile ι α) a b, (∀ i ∈ S, (P i).rel a b) → WMaj w P a b) ↔ total w < 2 * standing w S := by
  classical
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := hα
    let P : Profile ι α := fun i => if i ∈ S then (base α).toFirst a else (base α).toFirst b
    have hPa : ∀ i ∈ S, (P i).rel a b := fun i hi => by
      simp only [P, ite_eq_left hi]; exact toFirst_first _ a b (Ne.symm hab)
    have hPb : ∀ i, i ∉ S → (P i).rel b a := fun i hi => by
      simp only [P, ite_eq_right hi]; exact toFirst_first _ b a hab
    have e : wfor w P a b = standing w S := wfor_eq_standing fun i =>
      ⟨fun h' => by_contra fun hi => (P i).asymm h' (hPb i hi), fun hi => hPa i hi⟩
    have hm := h P a b hPa
    have h2 := wfor_add (w := w) P hab
    unfold WMaj at hm
    linarith
  · intro h P a b hS
    have hne : S.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne] at h
      simp only [standing, sum_empty, mul_zero] at h
      linarith [total_nonneg hw]
    obtain ⟨i, hi⟩ := hne
    have hab : a ≠ b := (P i).ne (hS i hi)
    have h1 := standing_le_wfor hw P S hS
    have h2 := wfor_add (w := w) P hab
    unfold WMaj
    linarith

def Respecting (w : ι → ℝ) (F : SWF ι α) : Prop := ∀ S, F.Decisive S → total w < 2 * standing w S

def WPareto (w : ι → ℝ) (F : SWF ι α) : Prop :=
  ∀ (P : Profile ι α) a b, (∀ i, 0 < w i → (P i).rel a b) → ¬ F.R P b a

omit [Fintype ι] in

theorem WPareto.weakPareto {F : SWF ι α} (h : WPareto w F) : F.WeakPareto :=
  fun P a b hab => h P a b fun i _ => hab i

def ArrowHolds (ι : Type u) (α : Type v) : Prop := ∀ F : SWF ι α, F.WeakPareto → F.IIA → F.Dictatorial

omit [Fintype ι] in

theorem weighted_arrow (hA : ArrowHolds ι α) {F : SWF ι α} (hP : WPareto w F) (hI : F.IIA)
    (hα : ∃ a b : α, a ≠ b) : ∃ d, 0 < w d ∧ F.Dictator d := by
  classical
  obtain ⟨d, hd⟩ := hA F hP.weakPareto hI
  refine ⟨d, ?_, hd⟩
  by_contra hpos
  obtain ⟨a, b, hab⟩ := hα
  let P : Profile ι α := fun i => if i = d then (base α).toFirst b else (base α).toFirst a
  have h1 : ¬ F.R P b a := hP P a b fun i hi => by
    have : i ≠ d := fun h => hpos (h ▸ hi)
    simp only [P, ite_eq_right this]
    exact toFirst_first _ a b (Ne.symm hab)
  have h2 : ¬ F.R P a b := hd P b a (by simp only [P, ite_eq_left rfl]; exact toFirst_first _ b a hab)
  rcases F.total P a b with h | h
  · exact h2 h
  · exact h1 h

theorem not_dictator_of_respecting {F : SWF ι α} (hR : Respecting w F) {d : ι} (hd : 2 * w d ≤ total w) :
    ¬ F.Dictator d := fun h => by
  have := hR {d} (dictator_iff_decisive.1 h)
  rw [standing, sum_singleton] at this
  linarith

variable {Λ : Type*} [DecidableEq Λ]

def NoLineageMajority (w : ι → ℝ) (ℓ : ι → Λ) : Prop :=
  ∀ L, 2 * standing w (univ.filter fun i => ℓ i = L) ≤ total w

theorem NoLineageMajority.voter_le_half (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ} (h : NoLineageMajority w ℓ) (d : ι) :
    2 * w d ≤ total w := by
  have h1 := le_standing hw (mem_filter.2 ⟨mem_univ d, rfl⟩ : d ∈ univ.filter fun i => ℓ i = ℓ d)
  have h2 := h (ℓ d)
  linarith

theorem not_dictatorial (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) {F : SWF ι α}
    (hR : Respecting w F) : ¬ F.Dictatorial :=
  fun ⟨d, hd⟩ => not_dictator_of_respecting hR (hL.voter_le_half hw d) hd

theorem weighted_impossibility (hA : ArrowHolds ι α) (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ}
    (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ Respecting w F) :=
  fun ⟨hP, hI, hR⟩ => not_dictatorial hw hL hR (hA F hP hI)

theorem weighted_impossibility' (hA : ArrowHolds ι α) (hw : ∀ i, 0 ≤ w i) {ℓ : ι → Λ}
    (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (WPareto w F ∧ F.IIA ∧ Respecting w F) :=
  fun ⟨hP, hI, hR⟩ => weighted_impossibility hA hw hL F ⟨hP.weakPareto, hI, hR⟩

theorem arrowHolds (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) : ArrowHolds ι α :=
  fun F hP hI => Lex.Arrow.arrow h3 F hP hI

theorem weighted_arrow_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) {F : SWF ι α} (hP : WPareto w F)
    (hI : F.IIA) : ∃ d, 0 < w d ∧ F.Dictator d :=
  let ⟨a, b, _, hab, _, _⟩ := h3
  weighted_arrow (arrowHolds h3) hP hI ⟨a, b, hab⟩

theorem weighted_impossibility_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hw : ∀ i, 0 ≤ w i)
    {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ Respecting w F) :=
  weighted_impossibility (arrowHolds h3) hw hL F

theorem weighted_impossibility'_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hw : ∀ i, 0 ≤ w i)
    {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) (F : SWF ι α) : ¬ (WPareto w F ∧ F.IIA ∧ Respecting w F) :=
  weighted_impossibility' (arrowHolds h3) hw hL F

def dictatorship (d : ι) : SWF ι α where
  R P a b := ¬ (P d).rel b a
  total P a b := by
    by_cases h : (P d).rel b a
    · exact Or.inr ((P d).asymm h)
    · exact Or.inl h
  trans P {a b c} h1 h2 := by
    intro hca
    by_cases hab : a = b
    · subst hab; exact h2 hca
    · have h' : (P d).rel a b := ((P d).total hab).resolve_right h1
      exact h2 ((P d).trans hca h')

omit [Fintype ι] in

theorem dictatorship_pareto (d : ι) : (dictatorship d : SWF ι α).WeakPareto :=
  fun _ _ _ h hn => hn (h d)

omit [Fintype ι] in

theorem dictatorship_iia (d : ι) : (dictatorship d : SWF ι α).IIA :=
  fun _ _ _ _ h => not_congr (h d).2

omit [Fintype ι] in

theorem dictatorship_dictator (d : ι) : (dictatorship d : SWF ι α).Dictator d :=
  fun _ _ _ h hn => hn h

theorem dictatorship_respecting_iff (hw : ∀ i, 0 ≤ w i) (hα : ∃ a b : α, a ≠ b) (d : ι) :
    Respecting w (dictatorship d : SWF ι α) ↔ total w < 2 * w d := by
  classical
  constructor
  · intro h
    have := h {d} (dictator_iff_decisive.1 (dictatorship_dictator d))
    rwa [standing, sum_singleton] at this
  · intro h S hS
    have hd : d ∈ S := by
      by_contra hdS
      obtain ⟨a, b, hab⟩ := hα
      let P : Profile ι α := fun i => if i = d then (base α).toFirst b else (base α).toFirst a
      have h1 := hS P a b fun i hi => by
        have : i ≠ d := fun e => hdS (e ▸ hi)
        simp only [P, ite_eq_right this]
        exact toFirst_first _ a b (Ne.symm hab)
      have h2 : (P d).rel b a := by simp only [P, ite_eq_left rfl]; exact toFirst_first _ b a hab
      exact h1 fun h3 => (P d).asymm h3 h2
    linarith [le_standing hw hd]

theorem lineage_majority_needed (hα : ∃ a b : α, a ≠ b) :
    ∃ F : SWF (Fin 2) α, F.WeakPareto ∧ F.IIA ∧ Respecting (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1) F ∧
      ¬ NoLineageMajority (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1) id := by
  have hw : ∀ i : Fin 2, (0 : ℝ) ≤ if i = 0 then 2 else 1 := fun i => by split_ifs <;> norm_num
  have ht : total (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1) = 3 := by
    simp [total, Fin.sum_univ_two]; norm_num
  refine ⟨dictatorship 0, dictatorship_pareto 0, dictatorship_iia 0,
    (dictatorship_respecting_iff hw hα 0).2 (by rw [ht]; norm_num), fun h => ?_⟩
  have h0 := h 0
  have e : (univ.filter fun i : Fin 2 => id i = 0) = {0} := by decide
  rw [e, standing, sum_singleton, ht] at h0
  norm_num at h0

def tieRule : SWF ι α where
  R _ _ _ := True
  total _ _ _ := Or.inl trivial
  trans _ {_ _ _} _ _ := trivial

theorem tie_iia_respecting_not_pareto (hα : ∃ a b : α, a ≠ b) :
    (tieRule : SWF ι α).IIA ∧ Respecting w (tieRule : SWF ι α) ∧ ¬ (tieRule : SWF ι α).WeakPareto := by
  obtain ⟨a, b, hab⟩ := hα
  have key : ∃ a' b' : α, (base α).rel a' b' := by
    rcases (base α).total hab with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  obtain ⟨a', b', h'⟩ := key
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun S hS => ?_, fun hP => hP (fun _ => base α) a' b' (fun _ => h') trivial⟩
  exact absurd trivial (hS (fun _ => base α) a' b' fun _ _ => h')

end WArrow

section Borda

variable {ι : Type u} {α : Type v} [Fintype ι] [Fintype α] {w : ι → ℝ}

open Classical in

noncomputable def points (p : Pref α) (a : α) : ℕ := (univ.filter fun x => p.rel a x).card

noncomputable def wborda (w : ι → ℝ) : SWF ι α where
  R P a b := ∑ i, w i * (points (P i) b : ℝ) ≤ ∑ i, w i * (points (P i) a : ℝ)
  total _ _ _ := le_total _ _
  trans _ {_ _ _} h1 h2 := h2.trans h1

theorem points_lt (p : Pref α) {a b : α} (h : p.rel a b) : points p b < points p a :=
  Arrow.bordaPoints_lt p h

theorem points_le (p : Pref α) (a : α) : points p a ≤ Fintype.card α - 1 := by
  classical
  unfold points
  have : (univ.filter fun x => p.rel a x) ⊆ univ.erase a := fun x hx =>
    mem_erase.2 ⟨fun e => p.irrefl a (e ▸ (mem_filter.1 hx).2), mem_univ x⟩
  have h := card_le_card this
  rwa [card_erase_of_mem (mem_univ a), card_univ] at h

theorem points_first {p : Pref α} {a : α} (h : p.First a) : points p a = Fintype.card α - 1 := by
  classical
  unfold points
  have : (univ.filter fun x => p.rel a x) = univ.erase a := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun h' e => p.irrefl a (e ▸ h'), fun hx => h x hx⟩
  rw [this, card_erase_of_mem (mem_univ a), card_univ]

theorem points_last {p : Pref α} {a : α} (h : p.Last a) : points p a = 0 := by
  classical
  unfold points
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  by_cases e : x = a
  · exact p.irrefl a (e ▸ hx)
  · exact p.asymm hx (h x e)

theorem wborda_wpareto (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) : WPareto w (wborda w : SWF ι α) := by
  intro P a b h
  show ¬ ∑ i, w i * (points (P i) a : ℝ) ≤ ∑ i, w i * (points (P i) b : ℝ)
  refine not_le.2 (sum_lt_sum (fun i _ => ?_) ?_)
  · rcases (hw i).lt_or_eq with hp | hp
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (points_lt _ (h i hp)).le) (hw i)
    · rw [← hp]; simp
  · obtain ⟨i, hi⟩ := hpos
    exact ⟨i, mem_univ i, mul_lt_mul_of_pos_left (by exact_mod_cast points_lt _ (h i hi)) hi⟩

theorem wborda_respecting (hw : ∀ i, 0 ≤ w i) (hα : ∃ a b : α, a ≠ b) : Respecting w (wborda w : SWF ι α) := by
  classical
  intro S hS
  by_contra hle
  push Not at hle
  obtain ⟨a, b, hab⟩ := hα
  let P : Profile ι α := fun i => if i ∈ S then (base α).toFirst a else ((base α).toLast a).toFirst b
  have hPS : ∀ i ∈ S, (P i).rel a b := fun i hi => by
    simp only [P, ite_eq_left hi]; exact toFirst_first _ a b (Ne.symm hab)
  have hfirst : ∀ i, i ∉ S → (P i).First b := fun i hi => by
    simp only [P, ite_eq_right hi]; exact toFirst_first _ b
  have hlast : ∀ i, i ∉ S → (P i).Last a := fun i hi x hx => by
    simp only [P, ite_eq_right hi]
    by_cases hxb : x = b
    · rw [hxb]; exact toFirst_first _ b a hab
    · exact (toFirst_rel _ hxb hab).2 (toLast_last _ a x hx)
  apply hS P a b hPS
  show ∑ i, w i * (points (P i) a : ℝ) ≤ ∑ i, w i * (points (P i) b : ℝ)
  set k : ℝ := ((Fintype.card α - 1 : ℕ) : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (fun i => w i * (points (P i) b : ℝ))]
  have e1 : ∑ i ∈ Sᶜ, w i * (points (P i) a : ℝ) = 0 :=
    sum_eq_zero fun i hi => by rw [points_last (hlast i (mem_compl.1 hi))]; simp
  have e2 : ∑ i ∈ Sᶜ, w i * (points (P i) b : ℝ) = standing w Sᶜ * k := by
    rw [standing, sum_mul]
    exact sum_congr rfl fun i hi => by rw [points_first (hfirst i (mem_compl.1 hi))]
  have l1 : ∑ i ∈ S, w i * (points (P i) a : ℝ) ≤ standing w S * k := by
    rw [standing, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by rw [hkdef]; exact_mod_cast points_le _ a) (hw i)
  have l2 : 0 ≤ ∑ i ∈ S, w i * (points (P i) b : ℝ) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  have hc := standing_add_compl (w := w) S
  have : standing w S * k ≤ standing w Sᶜ * k := mul_le_mul_of_nonneg_right (by linarith) hk
  linarith

theorem wborda_not_iia (hA : ArrowHolds ι α) (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) {Λ : Type*} [DecidableEq Λ]
    {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) (hα : ∃ a b : α, a ≠ b) : ¬ (wborda w : SWF ι α).IIA :=
  fun hI => weighted_impossibility' hA hw hL _ ⟨wborda_wpareto hw hpos, hI, wborda_respecting hw hα⟩

theorem wborda_not_iia_three (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    {Λ : Type*} [DecidableEq Λ] {ℓ : ι → Λ} (hL : NoLineageMajority w ℓ) : ¬ (wborda w : SWF ι α).IIA :=
  let ⟨a, b, _, hab, _, _⟩ := h3
  wborda_not_iia (arrowHolds h3) hw hpos hL ⟨a, b, hab⟩

end Borda

section Anonymity

variable {ι : Type u} {α : Type v} [Fintype ι] {w : ι → ℝ}

def RelAnonymous (Rel : Profile ι α → α → α → Prop) : Prop :=
  ∀ (σ : Equiv.Perm ι) (P : Profile ι α) a b, Rel (fun i => P (σ i)) a b ↔ Rel P a b

theorem wmaj_not_anonymous [DecidableEq ι] (hw : ∀ i, 0 ≤ w i) {u v : ι} {S : Finset ι}
    (hu : u ∈ S) (hv : v ∉ S) (h1 : total w < 2 * standing w S) (h2 : 2 * (standing w S - w u + w v) ≤ total w)
    (hα : ∃ a b : α, a ≠ b) : ¬ RelAnonymous (WMaj w : Profile ι α → α → α → Prop) := by
  classical
  intro hA
  obtain ⟨a, b, hab⟩ := hα
  let P : Profile ι α := fun i => if i ∈ S then (base α).toFirst a else (base α).toFirst b
  have hPa : ∀ i, i ∈ S → (P i).rel a b := fun i hi => by
    simp only [P, ite_eq_left hi]; exact toFirst_first _ a b (Ne.symm hab)
  have hPb : ∀ i, i ∉ S → (P i).rel b a := fun i hi => by
    simp only [P, ite_eq_right hi]; exact toFirst_first _ b a hab
  have hwin : WMaj w P a b := (wmaj_decisive_iff hw ⟨a, b, hab⟩ S).2 h1 P a b hPa
  have hlose : ¬ WMaj w (fun i => P (Equiv.swap u v i)) a b := by
    have e : wfor w (fun i => P (Equiv.swap u v i)) a b = ∑ i, if Equiv.swap u v i ∈ S then w i else 0 := by
      unfold wfor
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : Equiv.swap u v i ∈ S
      · rw [ite_eq_left (hPa _ hi), ite_eq_left hi]
      · rw [ite_eq_right (fun h => (P (Equiv.swap u v i)).asymm h (hPb _ hi)), ite_eq_right hi]
    have e2 : (∑ i, if Equiv.swap u v i ∈ S then w i else 0) = ∑ j ∈ S, w (Equiv.swap u v j) := by
      have := Equiv.sum_comp (Equiv.swap u v) (fun j => if j ∈ S then w (Equiv.swap u v j) else 0)
      simp only [Equiv.swap_apply_self] at this
      rw [this, sum_ite_mem, univ_inter]
    have e3 : ∑ j ∈ S, w (Equiv.swap u v j) = standing w S - w u + w v := by
      rw [← add_sum_erase S _ hu, standing, ← add_sum_erase S w hu]
      have : ∑ j ∈ S.erase u, w (Equiv.swap u v j) = ∑ j ∈ S.erase u, w j := sum_congr rfl fun j hj => by
        have hju : j ≠ u := ne_of_mem_erase hj
        have hjv : j ≠ v := fun e => hv (e ▸ mem_of_mem_erase hj)
        rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
      rw [this, Equiv.swap_apply_left]
      ring
    have h3 := wfor_add (w := w) (fun i => P (Equiv.swap u v i)) hab
    unfold WMaj
    linarith
  exact hlose ((hA (Equiv.swap u v) P a b).2 hwin)

end Anonymity

def lin3 : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1

theorem tweight_lin3 : tweight lin3 (fun _ => (1 : ℝ)) = fun i => if i = 0 then 1 else 1 / 2 := by
  have hc : ∀ v : Fin 3, (univ.filter fun u => lin3 u = lin3 v).card = if v = 0 then 1 else 2 := by decide
  funext v
  rw [tweight, hc]
  split_ifs <;> norm_num

theorem total_lin3 : total (tweight lin3 fun _ => (1 : ℝ)) = 2 := by
  rw [tweight_lin3]
  simp [total, Fin.sum_univ_three]
  norm_num

theorem lin3_not_anonymous {α : Type v} (hα : ∃ a b : α, a ≠ b) :
    ¬ RelAnonymous (WMaj (tweight lin3 fun _ => (1 : ℝ)) : Profile (Fin 3) α → α → α → Prop) := by
  have hw : ∀ i, 0 ≤ tweight lin3 (fun _ => (1 : ℝ)) i := tweight_nonneg fun _ => zero_le_one
  have hS : standing (tweight lin3 fun _ => (1 : ℝ)) {0, 2} = 3 / 2 := by
    rw [tweight_lin3, standing, sum_pair (by decide)]
    norm_num
  refine wmaj_not_anonymous (u := 0) (v := 1) (S := {0, 2}) hw (by decide) (by decide) ?_ ?_ hα
  · rw [total_lin3, hS]; norm_num
  · rw [total_lin3, hS, tweight_lin3]; norm_num

section Ties

variable {ι : Type u} {α : Type v} [Fintype ι] {w : ι → ℝ}

theorem no_strict_winner_of_half (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {S : Finset ι}
    (hS : 2 * standing w S = total w) {a b : α} (hab : a ≠ b) (ha : ∀ i ∈ S, (P i).First a)
    (hb : ∀ i ∉ S, (P i).First b) : ¬ ∃ m, ∀ x, x ≠ m → WMaj w P m x := by
  classical
  rintro ⟨m, hm⟩
  have hc := standing_add_compl (w := w) S
  by_cases hma : m = a
  · subst hma
    have h := hm b (Ne.symm hab)
    have h1 := standing_le_wfor hw P Sᶜ fun i hi => hb i (mem_compl.1 hi) m hab
    have h2 := wfor_add (w := w) P hab
    unfold WMaj at h
    linarith
  · have h := hm a (Ne.symm hma)
    have h1 := standing_le_wfor hw P S fun i hi => ha i hi m hma
    have h2 := wfor_add (w := w) P hma
    unfold WMaj at h
    linarith

end Ties

section SinglePeaked

variable {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder α] {w : ι → ℝ}

abbrev SinglePeaked (p : Pref α) (t : α) : Prop := Lex.Arrow.SinglePeaked p t

theorem SinglePeaked.top {p : Pref α} {t : α} (h : SinglePeaked p t) {x : α} (hx : x ≠ t) : p.rel t x :=
  Lex.Arrow.SinglePeaked.top h hx

theorem SinglePeaked.first {p : Pref α} {t : α} (h : SinglePeaked p t) : p.First t := fun _ hx => h.top hx

abbrev Btw (u m w : α) : Prop := Lex.Arrow.Btw u m w

theorem SinglePeaked.never_last {p : Pref α} {t : α} (h : SinglePeaked p t) {u m w : α} (hb : Btw u m w) :
    ¬ (p.rel u m ∧ p.rel w m) :=
  Lex.Arrow.SinglePeaked.never_last h hb
theorem btw3 {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Btw a b c ∨ Btw b c a ∨ Btw c a b :=
  Lex.Arrow.btw3 hab hbc hac

theorem wmaj_trans_sp (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {pk : ι → α} (hsp : ∀ i, SinglePeaked (P i) (pk i))
    {a b c : α} (h1 : WMaj w P a b) (h2 : WMaj w P b c) : WMaj w P a c := by
  have hab := h1.ne
  have hbc := h2.ne
  have hac : a ≠ c := by
    rintro rfl
    exact h1.asymm h2
  unfold WMaj at h1 h2 ⊢
  rcases btw3 hab hbc hac with hm | hm | hm
  ·
    have nl : ∀ i, ¬ ((P i).rel a b ∧ (P i).rel c b) := fun i => (hsp i).never_last hm
    have m1 : wfor w P a b ≤ wfor w P a c := wfor_mono hw fun i h =>
      (P i).trans h (((P i).total hbc).resolve_right fun h' => nl i ⟨h, h'⟩)
    have m2 : wfor w P c a ≤ wfor w P b a := wfor_mono hw fun i h => by
      rcases (P i).total hab with h' | h'
      · exact absurd ⟨h', (P i).trans h h'⟩ (nl i)
      · exact h'
    linarith
  ·
    have nl : ∀ i, ¬ ((P i).rel b c ∧ (P i).rel a c) := fun i => (hsp i).never_last hm
    have m1 : wfor w P a b ≤ wfor w P c b := wfor_mono hw fun i h => by
      rcases (P i).total hbc with h' | h'
      · exact absurd ⟨h', (P i).trans h h'⟩ (nl i)
      · exact h'
    have m2 : wfor w P b c ≤ wfor w P b a := wfor_mono hw fun i h => by
      rcases (P i).total hab with h' | h'
      · exact absurd ⟨h, (P i).trans h' h⟩ (nl i)
      · exact h'
    linarith
  ·
    have nl : ∀ i, ¬ ((P i).rel c a ∧ (P i).rel b a) := fun i => (hsp i).never_last hm
    have m1 : wfor w P b c ≤ wfor w P a c := wfor_mono hw fun i h => by
      rcases (P i).total hac with h' | h'
      · exact h'
      · exact absurd ⟨h', (P i).trans h h'⟩ (nl i)
    have m2 : wfor w P c a ≤ wfor w P c b := wfor_mono hw fun i h => by
      rcases (P i).total hab with h' | h'
      · exact (P i).trans h h'
      · exact absurd ⟨h, h'⟩ (nl i)
    linarith

omit [LinearOrder α] in

theorem wmaj_or_of_generic (hg : Generic w) (P : Profile ι α) {a b : α} (hab : a ≠ b) :
    WMaj w P a b ∨ WMaj w P b a := by
  classical
  have h1 := hg (univ.filter fun i => (P i).rel a b)
  have e : standing w (univ.filter fun i => (P i).rel a b) = wfor w P a b := rfl
  rw [e] at h1
  have h2 := wfor_add (w := w) P hab
  rcases lt_or_gt_of_ne (show wfor w P a b ≠ wfor w P b a by intro h; apply h1; linarith) with h | h
  · exact Or.inr h
  · exact Or.inl h

def wmajPref (hw : ∀ i, 0 ≤ w i) (hg : Generic w) (P : Profile ι α) (pk : ι → α)
    (hsp : ∀ i, SinglePeaked (P i) (pk i)) : Pref α where
  rel := WMaj w P
  irrefl _ h := lt_irrefl _ h
  trans h1 h2 := wmaj_trans_sp hw hsp h1 h2
  total hab := wmaj_or_of_generic hg P hab

theorem generic_one_of_odd (hodd : Odd (Fintype.card ι)) : Generic (fun _ : ι => (1 : ℝ)) := by
  intro S h
  simp only [standing, total, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  obtain ⟨k, hk⟩ := hodd
  have h' : ((2 * S.card : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by rw [← hk]; push_cast; linarith
  have h2 : 2 * S.card = 2 * k + 1 := by exact_mod_cast h'
  omega

def IsWMedian (w : ι → ℝ) (pk : ι → α) (m : α) : Prop :=
  total w ≤ 2 * standing w (univ.filter fun i => pk i ≤ m) ∧
    total w ≤ 2 * standing w (univ.filter fun i => m ≤ pk i)

def IsStrictWMedian (w : ι → ℝ) (pk : ι → α) (m : α) : Prop :=
  total w < 2 * standing w (univ.filter fun i => pk i ≤ m) ∧
    total w < 2 * standing w (univ.filter fun i => m ≤ pk i)

theorem exists_wmedian (hw : ∀ i, 0 ≤ w i) [Nonempty ι] (pk : ι → α) : ∃ m, IsWMedian w pk m := by
  let A := (univ.image pk).filter fun t => total w ≤ 2 * standing w (univ.filter fun i => pk i ≤ t)
  have hA : A.Nonempty := by
    obtain ⟨i0, -, hmax⟩ := univ.exists_max_image pk univ_nonempty
    refine ⟨pk i0, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩⟩
    rw [filter_true_of_mem fun i _ => hmax i (mem_univ _), standing_univ]
    linarith [total_nonneg hw]
  obtain ⟨m, hmA, hmin⟩ := A.exists_min_image id hA
  have hm1 : total w ≤ 2 * standing w (univ.filter fun i => pk i ≤ m) := (mem_filter.1 hmA).2
  refine ⟨m, hm1, ?_⟩
  have hlt : 2 * standing w (univ.filter fun i => pk i < m) ≤ total w := by
    by_contra hcon
    push Not at hcon
    have hne : (univ.filter fun i => pk i < m).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, standing, sum_empty] at hcon
      linarith [total_nonneg hw]
    obtain ⟨j, hj, hjmax⟩ := (univ.filter fun i => pk i < m).exists_max_image pk hne
    have hjm : pk j < m := (mem_filter.1 hj).2
    have hsub : (univ.filter fun i => pk i < m) ⊆ univ.filter fun i => pk i ≤ pk j :=
      fun i hi => mem_filter.2 ⟨mem_univ _, hjmax i hi⟩
    have hjA : pk j ∈ A :=
      mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), by linarith [standing_mono hw hsub]⟩
    exact absurd (hmin _ hjA) (not_le.2 hjm)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset ι) (fun i => pk i < m) w
  have e : (univ.filter fun i => ¬ pk i < m) = univ.filter fun i => m ≤ pk i := filter_congr fun i _ => not_lt
  rw [e] at hsplit
  have : standing w (univ.filter fun i => pk i < m) + standing w (univ.filter fun i => m ≤ pk i) = total w :=
    hsplit
  linarith

theorem IsWMedian.strict_of_generic {pk : ι → α} {m : α} (h : IsWMedian w pk m) (hg : Generic w) :
    IsStrictWMedian w pk m :=
  ⟨lt_of_le_of_ne h.1 (Ne.symm (hg _)), lt_of_le_of_ne h.2 (Ne.symm (hg _))⟩

theorem wmedian_unbeaten (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {pk : ι → α}
    (hsp : ∀ i, SinglePeaked (P i) (pk i)) {m : α} (hm : IsWMedian w pk m) (x : α) : ¬ WMaj w P x m := by
  intro h
  have hxm : x ≠ m := h.ne
  have hc := wfor_add (w := w) P hxm
  unfold WMaj at h
  rcases hxm.lt_or_gt with hlt | hgt
  · have := standing_le_wfor hw P (univ.filter fun i => m ≤ pk i) fun i hi =>
      (hsp i).1 m x hlt (mem_filter.1 hi).2
    have := hm.2
    linarith
  · have := standing_le_wfor hw P (univ.filter fun i => pk i ≤ m) fun i hi =>
      (hsp i).2 m x hgt (mem_filter.1 hi).2
    have := hm.1
    linarith

theorem wmedian_beats (hw : ∀ i, 0 ≤ w i) {P : Profile ι α} {pk : ι → α} (hsp : ∀ i, SinglePeaked (P i) (pk i))
    {m : α} (hm : IsStrictWMedian w pk m) {x : α} (hx : x ≠ m) : WMaj w P m x := by
  have hc := wfor_add (w := w) P (Ne.symm hx)
  unfold WMaj
  rcases hx.lt_or_gt with hlt | hgt
  · have := standing_le_wfor hw P (univ.filter fun i => m ≤ pk i) fun i hi =>
      (hsp i).1 m x hlt (mem_filter.1 hi).2
    have := hm.2
    linarith
  · have := standing_le_wfor hw P (univ.filter fun i => pk i ≤ m) fun i hi =>
      (hsp i).2 m x hgt (mem_filter.1 hi).2
    have := hm.1
    linarith

omit [LinearOrder α] in

theorem wwinner_unique {P : Profile ι α} {m m' : α} (hm : ∀ x, x ≠ m → WMaj w P m x)
    (hm' : ∀ x, x ≠ m' → WMaj w P m' x) : m = m' := by
  by_contra h
  exact (hm m' (Ne.symm h)).asymm (hm' m h)

theorem weighted_black (hw : ∀ i, 0 ≤ w i) (hg : Generic w) [Nonempty ι] (P : Profile ι α) (pk : ι → α)
    (hsp : ∀ i, SinglePeaked (P i) (pk i)) :
    (∃ m, IsWMedian w pk m ∧ (∀ x, x ≠ m → WMaj w P m x) ∧ ∀ m', (∀ x, x ≠ m' → WMaj w P m' x) → m' = m) ∧
      (∀ a b c, WMaj w P a b → WMaj w P b c → WMaj w P a c) ∧ (∀ a b, a ≠ b → WMaj w P a b ∨ WMaj w P b a) := by
  obtain ⟨m, hm⟩ := exists_wmedian hw pk
  have hwin := fun x (hx : x ≠ m) => wmedian_beats hw hsp (hm.strict_of_generic hg) hx
  exact ⟨⟨m, hm, hwin, fun m' hm' => wwinner_unique hm' hwin⟩, fun a b c => wmaj_trans_sp hw hsp,
    fun a b => wmaj_or_of_generic hg P⟩

end SinglePeaked

def ofRank {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) : Pref (Fin n) := ofEmb ⟨f, hf⟩

theorem ofRank_rel {n : ℕ} {f : Fin n → ℕ} {hf : Function.Injective f} {x y : Fin n} :
    (ofRank f hf).rel x y ↔ f x < f y := Iff.rfl

def rk0 : Fin 3 → ℕ := fun x => x.val

def rk1 : Fin 3 → ℕ := fun x => if x = 0 then 2 else x.val - 1

theorem rk0_inj : Function.Injective rk0 := by decide

theorem rk1_inj : Function.Injective rk1 := by decide

theorem rk_sp : SinglePeaked (ofRank rk0 rk0_inj) 0 ∧ SinglePeaked (ofRank rk1 rk1_inj) 1 := by
  simp only [SinglePeaked, Lex.Arrow.SinglePeaked, ofRank_rel]
  decide

def twoVoters : Profile (Fin 2) (Fin 3) := fun i => if i = 0 then ofRank rk0 rk0_inj else ofRank rk1 rk1_inj

def WR {ι : Type u} {α : Type v} [Fintype ι] (w : ι → ℝ) (P : Profile ι α) (a b : α) : Prop :=
  wfor w P b a ≤ wfor w P a b

theorem weak_not_transitive :
    (∀ i, SinglePeaked (twoVoters i) (if i = 0 then 0 else 1)) ∧
      WR (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 0 ∧ WR (fun _ : Fin 2 => (1 : ℝ)) twoVoters 0 1 ∧
        ¬ WR (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 1 := by
  have e20 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 0 = standing (fun _ : Fin 2 => (1 : ℝ)) {1} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e02 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 0 2 = standing (fun _ : Fin 2 => (1 : ℝ)) {0} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e01 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 0 1 = standing (fun _ : Fin 2 => (1 : ℝ)) {0} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e10 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 1 0 = standing (fun _ : Fin 2 => (1 : ℝ)) {1} :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e12 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 1 2 = standing (fun _ : Fin 2 => (1 : ℝ)) univ :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  have e21 : wfor (fun _ : Fin 2 => (1 : ℝ)) twoVoters 2 1 = standing (fun _ : Fin 2 => (1 : ℝ)) ∅ :=
    wfor_eq_standing (w := fun _ : Fin 2 => (1 : ℝ)) (P := twoVoters) fun i => by fin_cases i <;> simp [twoVoters, ofRank_rel, rk0, rk1]
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · simpa [twoVoters] using rk_sp.1
    · simpa [twoVoters] using rk_sp.2
  · unfold WR; rw [e20, e02]; simp [standing]
  · unfold WR; rw [e01, e10]; simp [standing]
  · unfold WR; rw [e12, e21]; simp [standing]

def lin3Voters : Profile (Fin 3) (Fin 3) := fun i => if i = 0 then ofRank rk0 rk0_inj else ofRank rk1 rk1_inj

theorem lin3_no_strict_winner :
    (∀ i, SinglePeaked (lin3Voters i) (if i = 0 then 0 else 1)) ∧
      ¬ ∃ m, ∀ x, x ≠ m → WMaj (tweight lin3 fun _ => (1 : ℝ)) lin3Voters m x := by
  have hsp : ∀ i, SinglePeaked (lin3Voters i) (if i = 0 then 0 else 1) := fun i => by
    by_cases h : i = 0
    · simpa [lin3Voters, h] using rk_sp.1
    · simpa [lin3Voters, h] using rk_sp.2
  refine ⟨hsp, no_strict_winner_of_half (S := {0}) (tweight_nonneg fun _ => zero_le_one) ?_ (a := 0) (b := 1)
    (by decide) (fun i hi => ?_) (fun i hi => ?_)⟩
  · rw [total_lin3, standing, sum_singleton, tweight_lin3]; norm_num
  · rw [mem_singleton.1 hi]; simpa using (hsp 0).first
  · have h : i ≠ 0 := fun e => hi (mem_singleton.2 e)
    simpa [h] using (hsp i).first

section Quota

variable {ι : Type u} {σ : Type*} (w : ι → ℝ) (E : Finset ι) (S : Finset σ) (pr : σ → ℝ) (fav : σ → ι → Prop)

def thresholdRule (a b e : ℝ) : σ → Prop := fun s => a * turnout w E + e ≤ (a + b) * sfor w E fav s

def quotaRule (θ : ℝ) : σ → Prop := fun s => θ * turnout w E ≤ sfor w E fav s

variable {w E S pr fav}

theorem step_le {a b e W f : ℝ} (p : Prop) [Decidable p] [Decidable (a * W + e ≤ (a + b) * f)] :
    (if a * W + e ≤ (a + b) * f then a * (W - f) + e else b * f) ≤ (if p then a * (W - f) + e else b * f) := by
  by_cases h : a * W + e ≤ (a + b) * f <;> by_cases hp : p <;> simp only [h, hp, ite_true, ite_false] <;> linarith

theorem wcost_threshold_le (hpr : ∀ s ∈ S, 0 ≤ pr s) (a b e : ℝ) (pass : σ → Prop) :
    wcost w E S pr fav a b e (thresholdRule w E fav a b e) ≤ wcost w E S pr fav a b e pass := by
  classical
  unfold wcost thresholdRule
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (step_le (pass s)) (hpr s hs)

theorem wcost_congr {a b e : ℝ} {p q : σ → Prop} (h : ∀ s, p s ↔ q s) :
    wcost w E S pr fav a b e p = wcost w E S pr fav a b e q := by
  classical
  unfold wcost
  exact sum_congr rfl fun s _ => by simp only [h s]

theorem threshold_iff_quota {a b : ℝ} (hab : 0 < a + b) (s : σ) :
    thresholdRule w E fav a b 0 s ↔ quotaRule w E fav (a / (a + b)) s := by
  unfold thresholdRule quotaRule
  rw [add_zero, div_mul_eq_mul_div, div_le_iff₀ hab, mul_comm (sfor w E fav s)]

theorem optimal_fraction (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b : ℝ} (hab : 0 < a + b) (pass : σ → Prop) :
    wcost w E S pr fav a b 0 (quotaRule w E fav (a / (a + b))) ≤ wcost w E S pr fav a b 0 pass := by
  rw [← wcost_congr fun s => threshold_iff_quota hab s]
  exact wcost_threshold_le hpr a b 0 pass

theorem wcost_lt (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b e : ℝ} {pass : σ → Prop} {s₀ : σ} (hs₀ : s₀ ∈ S)
    (hp₀ : 0 < pr s₀) (hne : a * turnout w E + e ≠ (a + b) * sfor w E fav s₀)
    (hd : ¬ (pass s₀ ↔ thresholdRule w E fav a b e s₀)) :
    wcost w E S pr fav a b e (thresholdRule w E fav a b e) < wcost w E S pr fav a b e pass := by
  classical
  unfold wcost
  refine sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (step_le (pass s)) (hpr s hs)) ⟨s₀, hs₀, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ hp₀
  unfold thresholdRule at hd ⊢
  by_cases h : a * turnout w E + e ≤ (a + b) * sfor w E fav s₀
  · have hp : ¬ pass s₀ := fun hp => hd ⟨fun _ => h, fun _ => hp⟩
    have h' := lt_of_le_of_ne h hne
    simp only [h, hp, ite_true, ite_false]
    linarith
  · have hp : pass s₀ := by
      by_contra hp
      exact hd ⟨fun h' => absurd h' hp, fun h' => absurd h' h⟩
    simp only [h, hp, ite_true, ite_false]
    push Not at h
    linarith

theorem optimal_iff (hpr : ∀ s ∈ S, 0 ≤ pr s) {a b e : ℝ} (pass : σ → Prop) :
    (∀ q, wcost w E S pr fav a b e pass ≤ wcost w E S pr fav a b e q) ↔
      ∀ s ∈ S, 0 < pr s → a * turnout w E + e ≠ (a + b) * sfor w E fav s →
        (pass s ↔ thresholdRule w E fav a b e s) := by
  classical
  constructor
  · intro hopt s hs hp hne
    by_contra hd
    exact absurd (hopt (thresholdRule w E fav a b e)) (not_le.2 (wcost_lt hpr hs hp hne hd))
  · intro h q
    refine le_trans (le_of_eq ?_) (wcost_threshold_le hpr a b e q)
    unfold wcost
    refine sum_congr rfl fun s hs => ?_
    rcases (hpr s hs).lt_or_eq with hp | hp
    · by_cases hne : a * turnout w E + e = (a + b) * sfor w E fav s
      · have : a * (turnout w E - sfor w E fav s) + e = b * sfor w E fav s := by linarith
        split_ifs <;> simp only [this]
      · simp only [h s hs hp hne]
    · rw [← hp]; simp

theorem optimal_indep_prior {pr' : σ → ℝ} (hpr : ∀ s ∈ S, 0 < pr s) (hpr' : ∀ s ∈ S, 0 < pr' s) {a b e : ℝ}
    (pass : σ → Prop) :
    (∀ q, wcost w E S pr fav a b e pass ≤ wcost w E S pr fav a b e q) ↔
      (∀ q, wcost w E S pr' fav a b e pass ≤ wcost w E S pr' fav a b e q) := by
  rw [optimal_iff (fun s hs => (hpr s hs).le), optimal_iff (fun s hs => (hpr' s hs).le)]
  exact ⟨fun h s hs _ => h s hs (hpr s hs), fun h s hs _ => h s hs (hpr' s hs)⟩

noncomputable def quotaStar (n : ℕ) (a b e : ℝ) : ℕ := min ⌈(a * n + e) / (a + b)⌉₊ (n + 1)

open Classical in

theorem unit_threshold_iff {a b e : ℝ} (hab : 0 < a + b) (s : σ) :
    thresholdRule (fun _ => (1 : ℝ)) E fav a b e s ↔ quotaStar E.card a b e ≤ (E.filter (fav s)).card := by
  have hc : (E.filter (fav s)).card ≤ E.card := card_filter_le _ _
  have hs : sfor (fun _ => (1 : ℝ)) E fav s = (E.filter (fav s)).card := by simp [sfor]
  have ht : turnout (fun _ => (1 : ℝ)) E = E.card := by simp [turnout]
  unfold thresholdRule quotaStar
  rw [hs, ht, min_le_iff, Nat.ceil_le, div_le_iff₀ hab, mul_comm _ (a + b)]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · omega

open Classical in

noncomputable def outcome (fav : σ → ι → Prop) (a b : ℝ) (pass : σ → Prop) (s : σ) (i : ι) : ℝ :=
  if pass s then (if fav s i then 0 else -a) else (if fav s i then -b else 0)

variable (w E S pr fav) in

noncomputable def wvalue (φ : ℝ → ℝ) (a b : ℝ) (pass : σ → Prop) : ℝ :=
  ∑ s ∈ S, pr s * ∑ i ∈ E, w i * φ (outcome fav a b pass s i)

theorem wvalue_eq (φ : ℝ → ℝ) (a b : ℝ) (pass : σ → Prop) :
    wvalue w E S pr fav φ a b pass =
      (∑ s ∈ S, pr s) * turnout w E * φ 0 - wcost w E S pr fav (felt φ a) (felt φ b) 0 pass := by
  classical
  unfold wvalue wcost
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hsplit := sum_filter_add_sum_filter_not E (fav s) fun i => w i * φ (outcome fav a b pass s i)
  have hW := sum_filter_add_sum_filter_not E (fav s) w
  have hf : sfor w E fav s = ∑ i ∈ E.filter (fav s), w i := rfl
  have ht : turnout w E = ∑ i ∈ E, w i := rfl
  by_cases hp : pass s
  · have e1 : ∑ i ∈ E.filter (fav s), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fav s), w i) * φ 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    have e2 : ∑ i ∈ E.filter (fun i => ¬ fav s i), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fun i => ¬ fav s i), w i) * φ (-a) := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    rw [← hsplit, e1, e2, ite_eq_left hp, hf, ht, ← hW, felt]
    ring
  · have e1 : ∑ i ∈ E.filter (fav s), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fav s), w i) * φ (-b) := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    have e2 : ∑ i ∈ E.filter (fun i => ¬ fav s i), w i * φ (outcome fav a b pass s i) =
        (∑ i ∈ E.filter (fun i => ¬ fav s i), w i) * φ 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [outcome, hp, (mem_filter.1 hi).2]
    rw [← hsplit, e1, e2, ite_eq_right hp, hf, ht, ← hW, felt]
    ring

theorem chooser_best (hpr : ∀ s ∈ S, 0 ≤ pr s) (φ : ℝ → ℝ) (a b : ℝ) (pass : σ → Prop) :
    wvalue w E S pr fav φ a b pass ≤
      wvalue w E S pr fav φ a b (thresholdRule w E fav (felt φ a) (felt φ b) 0) := by
  rw [wvalue_eq, wvalue_eq]
  linarith [wcost_threshold_le (w := w) (E := E) (fav := fav) hpr (felt φ a) (felt φ b) 0 pass]

theorem chooser_prefers_threshold {φ : ℝ → ℝ} (hφ : Chooser φ) (hpr : ∀ s ∈ S, 0 ≤ pr s)
    (hw : ∀ i ∈ E, 0 ≤ w i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) {θ : ℝ} (hθ : θ ≤ a / (a + b)) :
    wvalue w E S pr fav φ a b (quotaRule w E fav θ) ≤ wvalue w E S pr fav φ a b (quotaRule w E fav (a / (a + b))) := by
  classical
  rw [wvalue_eq, wvalue_eq]
  have hab : 0 < a + b := by linarith
  have hW : 0 ≤ turnout w E := sum_nonneg hw
  have hfa : 0 ≤ felt φ a := sub_nonneg.2 (hφ.1 (by linarith))
  have hfb : 0 ≤ felt φ b := sub_nonneg.2 (hφ.1 (by linarith))
  have hch := felt_ratio hφ hb hba
  suffices h : wcost w E S pr fav (felt φ a) (felt φ b) 0 (quotaRule w E fav (a / (a + b))) ≤
      wcost w E S pr fav (felt φ a) (felt φ b) 0 (quotaRule w E fav θ) by linarith
  unfold wcost
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hpr s hs)
  have hf0 : 0 ≤ sfor w E fav s := sum_nonneg fun i hi => hw i (mem_filter.1 hi).1
  have hfW : sfor w E fav s ≤ turnout w E :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hw i hi
  unfold quotaRule
  by_cases h1 : a / (a + b) * turnout w E ≤ sfor w E fav s
  · have h2 : θ * turnout w E ≤ sfor w E fav s := le_trans (mul_le_mul_of_nonneg_right hθ hW) h1
    simp only [h1, h2, ite_true, le_refl]
  · by_cases h2 : θ * turnout w E ≤ sfor w E fav s
    · simp only [h1, h2, ite_true, ite_false, add_zero]
      push Not at h1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hab] at h1

      have k1 : b * sfor w E fav s ≤ a * (turnout w E - sfor w E fav s) := by nlinarith
      have k2 : a * (sfor w E fav s * felt φ b) ≤ a * ((turnout w E - sfor w E fav s) * felt φ a) := by
        nlinarith [mul_le_mul_of_nonneg_left hch hf0, mul_le_mul_of_nonneg_right k1 hfa]
      have k3 := le_of_mul_le_mul_left k2 ha
      linarith
    · simp only [h1, h2, ite_false, le_refl]

end Quota

section Copies

variable {Λ : Type*} [DecidableEq Λ] (σ : Λ → ℝ)

theorem tally_by_lineage {ι : Type u} [Fintype ι] (ℓ : ι → Λ) (q : Λ → Prop) [DecidablePred q] :
    standing (tweight ℓ σ) (univ.filter fun v => q (ℓ v)) = ∑ L ∈ (univ.image ℓ).filter q, σ L := by
  unfold standing
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun v => q (ℓ v)) (t := (univ.image ℓ).filter q) (g := ℓ)
    (fun v hv => mem_filter.2 ⟨mem_image_of_mem ℓ (mem_univ v), (mem_filter.1 hv).2⟩)]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨hLi, hq⟩ := mem_filter.1 hL
  have e : ((univ.filter fun v => q (ℓ v)).filter fun v => ℓ v = L) = univ.filter fun v => ℓ v = L := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hq, h⟩⟩
  rw [e]
  exact standing_lineage ℓ σ hLi

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {ℓ₁ : ι₁ → Λ} {ℓ₂ : ι₂ → Λ}

theorem copies_tally (h : univ.image ℓ₁ = univ.image ℓ₂) (q : Λ → Prop) [DecidablePred q] :
    standing (tweight ℓ₁ σ) (univ.filter fun v => q (ℓ₁ v)) =
      standing (tweight ℓ₂ σ) (univ.filter fun v => q (ℓ₂ v)) := by
  rw [tally_by_lineage, tally_by_lineage, h]

theorem copies_total (h : univ.image ℓ₁ = univ.image ℓ₂) : total (tweight ℓ₁ σ) = total (tweight ℓ₂ σ) := by
  rw [total_tweight, total_tweight, h]

theorem copies_wmaj {α : Type v} (h : univ.image ℓ₁ = univ.image ℓ₂) (P' : Λ → Pref α) (a b : α) :
    WMaj (tweight ℓ₁ σ) (fun v => P' (ℓ₁ v)) a b ↔ WMaj (tweight ℓ₂ σ) (fun v => P' (ℓ₂ v)) a b := by
  classical
  have e : ∀ x y : α, wfor (tweight ℓ₁ σ) (fun v => P' (ℓ₁ v)) x y = wfor (tweight ℓ₂ σ) (fun v => P' (ℓ₂ v)) x y :=
    fun x y => copies_tally σ h fun L => (P' L).rel x y
  unfold WMaj
  rw [e, e]

theorem copies_median {α : Type v} [LinearOrder α] (h : univ.image ℓ₁ = univ.image ℓ₂) (pk' : Λ → α) (m : α) :
    IsWMedian (tweight ℓ₁ σ) (fun v => pk' (ℓ₁ v)) m ↔ IsWMedian (tweight ℓ₂ σ) (fun v => pk' (ℓ₂ v)) m := by
  unfold IsWMedian
  rw [copies_total σ h, copies_tally σ h fun L => pk' L ≤ m, copies_tally σ h fun L => m ≤ pk' L]

theorem copies_quota {τ : Type*} (h : univ.image ℓ₁ = univ.image ℓ₂) (fav' : τ → Λ → Prop) (θ : ℝ) (s : τ) :
    quotaRule (tweight ℓ₁ σ) univ (fun s v => fav' s (ℓ₁ v)) θ s ↔
      quotaRule (tweight ℓ₂ σ) univ (fun s v => fav' s (ℓ₂ v)) θ s := by
  classical
  unfold quotaRule turnout sfor
  have e := copies_tally σ h (fav' s)
  have t := copies_total σ h
  unfold standing at e
  unfold total at t
  rw [t, e]

noncomputable def ballotAB {α : Type v} [DecidableEq α] (a b : α) : Fin 2 → Pref α :=
  fun L => if L = 0 then (base α).toFirst a else (base α).toFirst b

theorem headcount_copying_changes {α : Type v} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ¬ WMaj (fun _ : Fin 2 => (1 : ℝ)) (fun v => ballotAB a b v) b a ∧
      WMaj (fun _ : Fin 3 => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a ∧
        ¬ WMaj (tweight lin3 fun _ => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a := by
  have hA : ¬ ((base α).toFirst a).rel b a := Pref.asymm _ (toFirst_first _ a b (Ne.symm hab))
  have hB : ((base α).toFirst b).rel b a := toFirst_first _ b a hab
  have hA' : ((base α).toFirst a).rel a b := toFirst_first _ a b (Ne.symm hab)
  have hB' : ¬ ((base α).toFirst b).rel a b := Pref.asymm _ hB
  have e1 : wfor (fun _ : Fin 2 => (1 : ℝ)) (fun v => ballotAB a b v) b a = standing (fun _ : Fin 2 => (1 : ℝ)) {1} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, hA, hB]
  have e2 : wfor (fun _ : Fin 2 => (1 : ℝ)) (fun v => ballotAB a b v) a b = standing (fun _ : Fin 2 => (1 : ℝ)) {0} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, hA', hB']
  have e3 : wfor (fun _ : Fin 3 => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a =
      standing (fun _ : Fin 3 => (1 : ℝ)) {1, 2} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA, hB]
  have e4 : wfor (fun _ : Fin 3 => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) a b =
      standing (fun _ : Fin 3 => (1 : ℝ)) {0} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA', hB']
  have e5 : wfor (tweight lin3 fun _ => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) b a =
      standing (tweight lin3 fun _ => (1 : ℝ)) {1, 2} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA, hB]
  have e6 : wfor (tweight lin3 fun _ => (1 : ℝ)) (fun v => ballotAB a b (lin3 v)) a b =
      standing (tweight lin3 fun _ => (1 : ℝ)) {0} :=
    wfor_eq_standing fun v => by fin_cases v <;> simp [ballotAB, lin3, hA', hB']
  refine ⟨?_, ?_, ?_⟩ <;> unfold WMaj
  · rw [e1, e2]; simp [standing]
  · rw [e3, e4]; simp [standing, sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
  · rw [e5, e6, tweight_lin3]; simp [standing, sum_pair (show (1 : Fin 3) ≠ 2 by decide)]; norm_num

end Copies

section Veil

variable {W : World} {C : Contract W}

theorem chance_tally (C : Contract W) [DecidableEq W.Lineage] (E : Finset W.Being)
    (hE : ∀ b ∈ E, ∀ b', W.lineage b' = W.lineage b → b' ∈ E) (q : W.Lineage → Prop) [DecidablePred q] :
    ∑ b ∈ E.filter (fun b => q (W.lineage b)), C.chance b = ∑ L ∈ (E.image W.lineage).filter q, C.standing L := by
  rw [← sum_fiberwise_of_maps_to (s := E.filter fun b => q (W.lineage b)) (t := (E.image W.lineage).filter q)
    (g := W.lineage) (fun b hb => mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩)]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨hLi, hq⟩ := mem_filter.1 hL
  obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hLi
  rw [← C.standing_split]
  congr 1
  ext b
  simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨hE b₀ hb₀ b h, by rw [h]; exact hq⟩, h⟩⟩

theorem chooser_shift {φ : ℝ → ℝ} (hφ : Chooser φ) (c : ℝ) : Chooser fun x => φ (c + x) := by
  have e : (fun x => φ (c + x)) = fun y => φ (y + c) := funext fun x => congrArg φ (by ring)
  rw [e]
  exact Chooser.comp_shift hφ c

structure WQuotaVote (C : Contract W) where
  voters : Finset W.Being
  favours : C.State → W.Being → Prop
  a : ℝ
  b : ℝ
  base : ℝ
  law : ℝ → C.Law
  welfare_voter : ∀ θ s v, v ∈ voters →
    C.welfare (law θ) s v = base + outcome favours a b (quotaRule C.chance voters favours θ) s v
  welfare_other : ∀ θ θ' s v, v ∉ voters → C.welfare (law θ) s v = C.welfare (law θ') s v

namespace WQuotaVote

variable (Q : WQuotaVote C)

theorem eventually_covers : ∀ᶠ T in Filter.atTop, Q.voters ⊆ W.upto T :=
  General.Shared.eventually_subset_upto Q.voters

open Classical in

theorem value_split {T : ℕ} (hT : Q.voters ⊆ W.upto T) (φ : ℝ → ℝ) (θ : ℝ) :
    C.value T φ (Q.law θ) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ Q.voters, C.prob s * C.chance b * φ (C.welfare (Q.law 0) s b) +
        wvalue C.chance Q.voters C.states C.prob Q.favours (fun x => φ (Q.base + x)) Q.a Q.b
          (quotaRule C.chance Q.voters Q.favours θ) := by
  classical
  unfold Contract.value wvalue
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sdiff hT, mul_sum]
  congr 1
  · exact sum_congr rfl fun b hb => by rw [Q.welfare_other θ 0 s b (mem_sdiff.1 hb).2]
  · exact sum_congr rfl fun b hb => by rw [Q.welfare_voter θ s b hb]; simp only [mul_assoc]

theorem prefers_threshold (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (hba : Q.b ≤ Q.a) {θ : ℝ} (hθ : θ ≤ Q.a / (Q.a + Q.b)) :
    C.Prefers (Q.law (Q.a / (Q.a + Q.b))) (Q.law θ) := by
  refine Q.eventually_covers.mono fun T hT φ hφ => ?_
  rw [Q.value_split hT, Q.value_split hT]
  have := chooser_prefers_threshold (w := C.chance) (E := Q.voters) (S := C.states) (pr := C.prob)
    (fav := Q.favours) (chooser_shift hφ Q.base) (fun s _ => (C.prob_pos s).le) (fun i _ => (C.chance_pos i).le)
    ha hb hba hθ
  linarith

theorem superior_threshold (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (hba : Q.b ≤ Q.a) {θ : ℝ} (hθ : θ ≤ Q.a / (Q.a + Q.b))
    {s₀ : C.State} (hpass : quotaRule C.chance Q.voters Q.favours θ s₀)
    (hlow : (Q.a + Q.b) * sfor C.chance Q.voters Q.favours s₀ < Q.a * turnout C.chance Q.voters) :
    C.Superior (Q.law (Q.a / (Q.a + Q.b))) (Q.law θ) := by
  have hab : 0 < Q.a + Q.b := by linarith
  refine ⟨Q.prefers_threshold ha hb hba hθ, id, chooser_id, Q.eventually_covers.mono fun T hT => ?_⟩
  rw [Q.value_split hT, Q.value_split hT, wvalue_eq, wvalue_eq]
  have hfa : felt (fun x => id (Q.base + x)) Q.a = Q.a := by simp [felt]
  have hfb : felt (fun x => id (Q.base + x)) Q.b = Q.b := by simp [felt]
  rw [hfa, hfb]
  have hlt := wcost_lt (w := C.chance) (E := Q.voters) (S := C.states) (pr := C.prob) (fav := Q.favours)
    (a := Q.a) (b := Q.b) (e := 0) (pass := quotaRule C.chance Q.voters Q.favours θ)
    (fun s _ => (C.prob_pos s).le) (C.mem_states s₀) (C.prob_pos s₀) (ne_of_gt (by linarith))
    (fun h => by have := h.1 hpass; unfold thresholdRule at this; linarith)
  rw [wcost_congr fun s => threshold_iff_quota hab s] at hlt
  linarith

theorem justified_passes_above (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (hba : Q.b ≤ Q.a) {θ : ℝ}
    (hJ : C.Justified (Q.law θ)) (hf : Q.law (Q.a / (Q.a + Q.b)) ∈ C.feasible) {s : C.State}
    (hpass : quotaRule C.chance Q.voters Q.favours θ s) :
    Q.a * turnout C.chance Q.voters ≤ (Q.a + Q.b) * sfor C.chance Q.voters Q.favours s := by
  have hab : 0 < Q.a + Q.b := by linarith
  by_contra hlow
  push Not at hlow
  rcases le_or_gt θ (Q.a / (Q.a + Q.b)) with hθ | hθ
  · exact hJ.2 _ hf (Q.superior_threshold ha hb hba hθ hpass hlow)
  · have hW : 0 ≤ turnout C.chance Q.voters := sum_nonneg fun i _ => (C.chance_pos i).le
    have h1 : Q.a / (Q.a + Q.b) * turnout C.chance Q.voters ≤ sfor C.chance Q.voters Q.favours s :=
      le_trans (mul_le_mul_of_nonneg_right hθ.le hW) hpass
    have := (threshold_iff_quota hab s).2 h1
    unfold thresholdRule at this
    linarith

end WQuotaVote

end Veil

namespace Models

abbrev wqWorld : World where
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
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, trivial⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun _ h => by simp at h
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

def favM (s : Fin 2) (v : Fin 2) : Prop := v = s

noncomputable def outM (θ : ℝ) (s : Fin 2) (v : Fin 2) : ℝ :=
  outcome favM 1 (1 / 2) (quotaRule (fun _ : Fin 2 => (1 : ℝ)) univ favM θ) s v

theorem outM_le (θ : ℝ) (s v : Fin 2) : outM θ s v ≤ 0 := by
  unfold outM outcome; split_ifs <;> norm_num

theorem outM_ge (θ : ℝ) (s v : Fin 2) : -1 ≤ outM θ s v := by
  unfold outM outcome; split_ifs <;> norm_num

noncomputable abbrev wqContract : Contract wqWorld :=
  Assemble.assemble ℝ Set.univ
    { State := Fin 2, states := univ, bad := fun s b => b = s, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => by
        fin_cases s
        · exact ⟨(1 : Fin 2), trivial, by decide⟩
        · exact ⟨(0 : Fin 2), trivial, by decide⟩
      bad_possible := fun b _ => by
        fin_cases b
        · exact ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩
        · exact ⟨⟨1, rfl⟩, ⟨0, by decide⟩⟩
      standing_split := fun L => by
        have : (Set.toFinite {b : Fin 2 | b = L}).toFinset = {L} := by ext; simp
        simp
      animal_lower := fun _ _ h _ => by apply le_of_lt; simp at h }
    { welfare := fun θ s v => (1 + outM θ s v) - 1 - 0, suffering := fun _ _ _ => 0
      share := fun θ s v => 1 + outM θ s v, good := fun _ sh _ => sh - 1, env := fun _ _ _ _ => 0
      use := fun _ _ _ _ => 2, regen := fun _ x => x + 2, welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => by simpa using h, env_step := fun _ _ _ _ => by norm_num
      regen_mono := fun _ _ _ h => by simpa using h, share_nonneg := fun θ s v => by linarith [outM_ge θ s v]
      budget := fun θ s _ _ g _ => by
        calc ∑ v ∈ g, (1 + outM θ s v) ≤ ∑ _v ∈ g, (1 : ℝ) := sum_le_sum fun v _ => by linarith [outM_le θ s v]
          _ = g.card := by simp
          _ ≤ 2 := by exact_mod_cast (card_le_univ g).trans (by simp) }
    (N := { Measure := Empty, inForce := fun _ m => m.elim, without := fun _ m => m.elim
            without_feasible := fun _ m => m.elim, needs := fun _ _ => ∅, affected := fun _ => ∅ })

noncomputable def wqVote : WQuotaVote wqContract where
  voters := univ
  favours := favM
  a := 1
  b := 1 / 2
  base := 0
  law θ := θ
  welfare_voter := fun θ s v _ => by simp [outM]
  welfare_other := fun _ _ _ v hv => absurd (mem_univ v) hv

theorem wq_sfor (s : Fin 2) : sfor wqContract.chance wqVote.voters wqVote.favours s = 1 := by
  unfold sfor
  rw [sum_filter]
  fin_cases s <;> simp [wqVote, favM]

theorem wq_turnout : turnout wqContract.chance wqVote.voters = 2 := by
  simp [turnout, wqVote]

theorem wq_half_rejected : ¬ wqContract.Justified (1 / 2 : ℝ) := by
  intro hJ
  have h := wqVote.justified_passes_above (by norm_num [wqVote]) (by norm_num [wqVote]) (by norm_num [wqVote])
    (θ := 1 / 2) hJ (Set.mem_univ _) (s := 0)
    (by unfold quotaRule; rw [wq_sfor, wq_turnout]; norm_num)
  rw [wq_sfor, wq_turnout] at h
  norm_num [wqVote] at h

end Models

end Lex.WeightedVoting
