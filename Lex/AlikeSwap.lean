import Lex.FoundationAxioms2
import Lex.ScaleRanges

open Finset

set_option linter.unusedSectionVars false

namespace Lex.AlikeSwap

open Classical Contract FoundationAxioms2

section ExtPref

variable {W : World} {C : Contract W}

noncomputable def swapP (b b' : W.Being) (w : C.State → W.Being → ℝ) : C.State → W.Being → ℝ :=
  fun s c => w s (Equiv.swap b b' c)

variable (C) in

def ExtAlike (b b' : W.Being) : Prop :=
  ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → ∀ w w' : C.State → W.Being → ℝ,
    (valueP C T φ w ≤ valueP C T φ w' ↔ valueP C T φ (swapP b b' w) ≤ valueP C T φ (swapP b b' w'))

theorem valueP_swapP {b b' : W.Being} (hc : C.chance b = C.chance b') {T : ℕ} (hb : W.gen b ≤ T)
    (hb' : W.gen b' ≤ T) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueP C T φ (swapP b b' w) = valueP C T φ w := by
  unfold valueP swapP
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_equiv (Equiv.swap b b') (fun c => EqualRights.swap_mem_upto hb hb' c) (fun c _ => ?_)
  rw [EqualRights.chance_swap (C := C) hc]

noncomputable def ind (b : W.Being) : C.State → W.Being → ℝ := fun _ c => if c = b then 1 else 0

theorem swapP_ind (b b' : W.Being) :
    swapP (C := C) b b' (ind b) = ind b' ∧ swapP (C := C) b b' (ind b') = ind b := by
  constructor <;> funext s c <;> simp only [swapP, ind, Equiv.swap_apply_def] <;> split_ifs <;> simp_all

theorem valueP_id_ind {b : W.Being} {T : ℕ} (hb : W.gen b ≤ T) :
    valueP C T id (ind b) = (∑ s ∈ C.states, C.prob s) * C.chance b := by
  unfold valueP ind
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (W.mem_upto.2 hb) h

theorem total_prob_pos [Nonempty C.State] : 0 < ∑ s ∈ C.states, C.prob s := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩

theorem extAlike_iff [Nonempty C.State] {b b' : W.Being} : ExtAlike C b b' ↔ C.chance b = C.chance b' := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    set T := max N (max (W.gen b) (W.gen b'))
    have hT := hN T (le_max_left _ _)
    have hb : W.gen b ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
    have hb' : W.gen b' ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
    have key := hT id chooser_id (ind b) (ind b')
    rw [(swapP_ind (C := C) b b').1, (swapP_ind (C := C) b b').2] at key
    rw [valueP_id_ind hb, valueP_id_ind hb'] at key
    have hP := total_prob_pos (C := C)
    rcases le_total (C.chance b) (C.chance b') with h1 | h1
    · have h2 := key.1 (mul_le_mul_of_nonneg_left h1 hP.le)
      exact le_antisymm h1 (le_of_mul_le_mul_left h2 hP)
    · have h2 := key.2 (mul_le_mul_of_nonneg_left h1 hP.le)
      exact le_antisymm (le_of_mul_le_mul_left h2 hP) h1
  · intro hc
    refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT φ _ w w' => ?_⟩
    have hb : W.gen b ≤ T := le_trans (le_max_left _ _) hT
    have hb' : W.gen b' ≤ T := le_trans (le_max_right _ _) hT
    rw [valueP_swapP hc hb hb', valueP_swapP hc hb hb']

theorem extAlike_of_chance {b b' : W.Being} (hc : C.chance b = C.chance b') : ExtAlike C b b' := by
  refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT φ _ w w' => ?_⟩
  have hb : W.gen b ≤ T := le_trans (le_max_left _ _) hT
  have hb' : W.gen b' ≤ T := le_trans (le_max_right _ _) hT
  rw [valueP_swapP hc hb hb', valueP_swapP hc hb hb']

theorem extAlike_of_alike {l : C.Law} {b b' : W.Being} (h : Contract.Alike C l b b') : ExtAlike C b b' :=
  extAlike_of_chance h.1

theorem alike_iff_extAlike [Nonempty C.State] (l : C.Law) (b b' : W.Being) :
    Contract.Alike C l b b' ↔
      ExtAlike C b b' ∧ ∀ s d, C.power l s d (.inl b) = C.power l s d (.inl b') := by
  rw [extAlike_iff]; rfl

theorem chance_swap_of_extAlike [Nonempty C.State] {b b' : W.Being} (h : ExtAlike C b b') (c : W.Being) :
    C.chance (Equiv.swap b b' c) = C.chance c :=
  EqualRights.chance_swap (C := C) (extAlike_iff.1 h) c

end ExtPref

section Positions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem samePref_involution_eq {U : ι → ℝ} {e : ι → ι} (he : ∀ i, e (e i) = i)
    (h : ScaleRanges.SamePrefOn Finset.univ U (U ∘ e)) : ∀ i, U (e i) = U i := by
  obtain ⟨a, c, ha, hv⟩ := ScaleRanges.samePref_iff_affine.1 h
  have hv' : ∀ i, U (e i) = a * U i + c := fun i => hv i
  have h2 : ∀ i, U i = a * (a * U i + c) + c := fun i => by
    have := hv' (e i); rw [he i, hv' i] at this; exact this
  by_cases hconst : ∃ i j, U i ≠ U j
  · obtain ⟨i, j, hij⟩ := hconst
    have hi := h2 i
    have hj := h2 j
    have hsq : (1 - a * a) * (U i - U j) = 0 := by linarith
    have ha1 : a * a = 1 := by
      rcases mul_eq_zero.1 hsq with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.1 h0) hij
    have ha2 : a = 1 := by nlinarith
    subst ha2
    have hc : c = 0 := by have := h2 i; linarith
    intro k; rw [hv' k, hc]; ring
  · push Not at hconst
    intro k; exact hconst (e k) k

end Positions

section Relabelling

variable {W : World} {C : Contract W}

structure RelabelI (C : Contract W) (I : Institutions C) extends Relabel C where
  gen_ev : ∀ᶠ T in Filter.atTop, ∀ b, W.gen (σ b) ≤ T ↔ W.gen b ≤ T
  feasible_act : ∀ l, act l ∈ C.feasible ↔ l ∈ C.feasible
  consents_act : ∀ l s b, C.consents (act l) s b ↔ C.consents l s (σ b)
  free_act : ∀ l b x, C.free (act l) b x ↔ C.free l (σ b) x
  lift_act : ∀ l b x, I.lift (act l) b x = act (I.lift l (σ b) x)
  competent_σ : ∀ s b, I.competent s (σ b) ↔ I.competent s b
  ε : Equiv.Perm W.Entity
  power_ent : ∀ l s d e, C.power (act l) s d (.inr e) = C.power l s d (.inr (ε e))
  owner_σ : ∀ h, I.owner (Equiv.sumCongr σ ε h) = σ (I.owner h)
  lineage_σ : ∀ b b', W.lineage (σ b) = W.lineage (σ b') ↔ W.lineage b = W.lineage b'
  τ : Equiv.Perm C.Office
  holder_τ : ∀ o, I.holder (τ o) = σ (I.holder o)
  checks_act : ∀ l o' o, C.checks (act l) o' o ↔ C.checks l (τ o') (τ o)
  needs_act : ∀ l a o, o ∈ C.needs (act l) a ↔ τ o ∈ C.needs l a

variable {I : Institutions C} (ρ : RelabelI C I)

namespace RelabelI

def σh : Equiv.Perm (W.Being ⊕ W.Entity) := Equiv.sumCongr ρ.σ ρ.ε

theorem power_act' (l : C.Law) (s : C.State) (d : Domain) (h : W.Being ⊕ W.Entity) :
    C.power (ρ.act l) s d h = C.power l s d (ρ.σh h) := by
  cases h with
  | inl b => exact ρ.power_act l s d b
  | inr e => exact ρ.power_ent l s d e

theorem valueP_comp : ∀ᶠ T in Filter.atTop, ∀ (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ),
    valueP C T φ (fun s c => w s (ρ.σ c)) = valueP C T φ w := by
  refine ρ.gen_ev.mono fun T hT φ w => ?_
  unfold valueP
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_equiv ρ.σ (fun c => ?_) (fun c _ => ?_)
  · simp only [World.mem_upto]; exact (hT c).symm
  · rw [ρ.chance_σ]

theorem value_act : ∀ᶠ T in Filter.atTop, ∀ (φ : ℝ → ℝ) (l : C.Law), C.value T φ (ρ.act l) = C.value T φ l := by
  refine ρ.valueP_comp.mono fun T hT φ l => ?_
  have := hT φ (C.welfare l)
  unfold valueP at this
  unfold Contract.value
  simp only [ρ.welfare_act]
  exact this

theorem prefers_act (l l' : C.Law) : C.Prefers (ρ.act l) (ρ.act l') ↔ C.Prefers l l' := by
  unfold Contract.Prefers
  constructor
  · intro h; refine (h.and ρ.value_act).mono fun T ⟨h1, h2⟩ φ hφ => ?_
    have := h1 φ hφ; rwa [h2, h2] at this
  · intro h; refine (h.and ρ.value_act).mono fun T ⟨h1, h2⟩ φ hφ => ?_
    rw [h2, h2]; exact h1 φ hφ

theorem superior_act (l l' : C.Law) : C.Superior (ρ.act l) (ρ.act l') ↔ C.Superior l l' := by
  unfold Contract.Superior
  rw [prefers_act]
  refine and_congr Iff.rfl (exists_congr fun φ => and_congr Iff.rfl ?_)
  constructor
  · intro h; refine (h.and ρ.value_act).mono fun T ⟨h1, h2⟩ => ?_
    rwa [h2, h2] at h1
  · intro h; refine (h.and ρ.value_act).mono fun T ⟨h1, h2⟩ => ?_
    rw [h2, h2]; exact h1

theorem justified_act (l : C.Law) : C.Justified (ρ.act l) ↔ C.Justified l := by
  unfold Contract.Justified
  rw [ρ.feasible_act]
  refine and_congr Iff.rfl ⟨fun h l' hl' hs => ?_, fun h l' hl' hs => ?_⟩
  · exact h (ρ.act l') ((ρ.feasible_act l').2 hl') ((ρ.superior_act l' l).2 hs)
  · obtain ⟨l'', rfl⟩ := ρ.act.surjective l'
    exact h l'' ((ρ.feasible_act l'').1 hl') ((ρ.superior_act l'' l).1 hs)

theorem not_superior_act (l : C.Law) : ¬ C.Superior (ρ.act l) l := by
  rintro ⟨-, φ, -, hev⟩
  obtain ⟨T, hT, hv⟩ := (hev.and ρ.value_act).exists
  rw [hv φ l] at hT
  exact lt_irrefl _ hT

theorem negS_act (l : C.Law) : negS C (ρ.act l) = fun s c => negS C l s (ρ.σ c) := by
  funext s c; simp only [negS, ρ.suffering_act]

theorem superiorP_comp (w w' : C.State → W.Being → ℝ) :
    SuperiorP C (fun s c => w s (ρ.σ c)) (fun s c => w' s (ρ.σ c)) ↔ SuperiorP C w w' := by
  unfold SuperiorP PrefersP
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨(h1.and ρ.valueP_comp).mono fun T ⟨h, he⟩ ψ hψ => ?_, φ, hφ,
      (h2.and ρ.valueP_comp).mono fun T ⟨h, he⟩ => ?_⟩
    · have := h ψ hψ; rwa [he, he] at this
    · rwa [he, he] at h
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨(h1.and ρ.valueP_comp).mono fun T ⟨h, he⟩ ψ hψ => ?_, φ, hφ,
      (h2.and ρ.valueP_comp).mono fun T ⟨h, he⟩ => ?_⟩
    · rw [he, he]; exact h ψ hψ
    · rw [he, he]; exact h

theorem vSuperior_act (l l' : C.Law) : VSuperior C (ρ.act l) (ρ.act l') ↔ VSuperior C l l' := by
  unfold VSuperior
  rw [negS_act, negS_act]
  exact ρ.superiorP_comp _ _

theorem consentExcused_act (l l' : C.Law) :
    ConsentExcused C (ρ.act l) (ρ.act l') ↔ ConsentExcused C l l' := by
  unfold ConsentExcused
  simp only [ρ.suffering_act, ρ.consents_act]
  refine forall_congr' fun s => ?_
  exact ρ.σ.forall_congr (fun {b} => Iff.rfl)

theorem veiledProtects_act (l : C.Law) : VeiledProtects C (ρ.act l) ↔ VeiledProtects C l := by
  unfold VeiledProtects
  constructor
  · intro h l' hl' hs
    have := h (ρ.act l') ((ρ.feasible_act l').2 hl') ((ρ.vSuperior_act l' l).2 hs)
    exact (ρ.consentExcused_act l l').1 this
  · intro h l' hl' hs
    obtain ⟨l'', rfl⟩ := ρ.act.surjective l'
    exact (ρ.consentExcused_act l l'').2 (h l'' ((ρ.feasible_act l'').1 hl') ((ρ.vSuperior_act l'' l).1 hs))

theorem judged_act (l L : C.Law) (b : W.Being) :
    judged C I.competent (ρ.act l) (ρ.act L) b =
      fun s c => judged C I.competent l L (ρ.σ b) s (ρ.σ c) := by
  funext s c
  have hiff : (ρ.σ c = ρ.σ b ∧ I.competent s (ρ.σ b)) ↔ (c = b ∧ I.competent s b) := by
    rw [ρ.σ.injective.eq_iff, ρ.competent_σ]
  unfold judged
  simp only [ρ.welfare_act, hiff]

theorem weighedFreedomStrict_act (l : C.Law) :
    WeighedFreedomStrict C I.competent I.lift (ρ.act l) ↔ WeighedFreedomStrict C I.competent I.lift l := by
  unfold WeighedFreedomStrict
  simp only [ρ.free_act, ρ.lift_act, ρ.feasible_act, ρ.judged_act]
  constructor
  · intro h b x hx hf
    have := h (ρ.σ.symm b) x (by simpa using hx) (by simpa using hf)
    simp only [Equiv.apply_symm_apply] at this
    refine ((this.and ρ.valueP_comp).and ρ.value_act).mono fun T ⟨⟨h1, h2⟩, h3⟩ => ?_
    rw [h2, h3] at h1; exact h1
  · intro h b x hx hf
    refine (((h (ρ.σ b) x hx hf).and ρ.valueP_comp).and ρ.value_act).mono fun T ⟨⟨h1, h2⟩, h3⟩ => ?_
    rw [h2, h3]; exact h1

theorem same_σ (b b' : W.Being) : I.toControl.Same (ρ.σ b) (ρ.σ b') ↔ I.toControl.Same b b' := by
  unfold Control.Same
  have e : ∀ x, I.owner (.inl (ρ.σ x)) = ρ.σ (I.owner (.inl x)) := fun x => ρ.owner_σ (.inl x)
  rw [e, e, ρ.σ.injective.eq_iff, ρ.lineage_σ]

theorem same_holder (o o' : C.Office) :
    I.toControl.Same (I.holder (ρ.τ o)) (I.holder (ρ.τ o')) ↔ I.toControl.Same (I.holder o) (I.holder o') := by
  rw [ρ.holder_τ, ρ.holder_τ]; exact ρ.same_σ _ _

theorem lessConcentrated_act (d : Domain) (l' l : C.Law) :
    C.LessConcentrated d (ρ.act l') (ρ.act l) ↔ C.LessConcentrated d l' l := by
  unfold Contract.LessConcentrated
  simp only [ρ.power_act']
  refine and_congr (forall_congr' fun s => (ρ.σh).forall_congr fun {h} => Iff.rfl)
    (exists_congr fun s => (ρ.σh).exists_congr fun {h} => Iff.rfl)

open Classical in
theorem ctrlPower_act (H : Finset (W.Being ⊕ W.Entity)) (L : C.Law) (s : C.State) (d : Domain) (c : W.Being) :
    ctrlPower C I.owner H (ρ.act L) s d c = ctrlPower C I.owner (H.map ρ.σh.toEmbedding) L s d (ρ.σ c) := by
  unfold ctrlPower
  rw [Finset.filter_map, Finset.sum_map]
  refine Finset.sum_congr ?_ fun h _ => ?_
  · congr 1
    funext h
    simp only [Function.comp, Equiv.coe_toEmbedding, σh]
    rw [ρ.owner_σ h, ρ.σ.injective.eq_iff]
  · simp only [Equiv.coe_toEmbedding]; exact ρ.power_act' L s d h

open Classical in
theorem lessConcentratedC_act (d : Domain) (H : Finset (W.Being ⊕ W.Entity)) (l' l : C.Law) :
    LessConcentratedC C I.toControl H d (ρ.act l') (ρ.act l) ↔
      LessConcentratedC C I.toControl (H.map ρ.σh.toEmbedding) d l' l := by
  unfold LessConcentratedC
  simp only [ρ.ctrlPower_act]
  refine and_congr (forall_congr' fun s => ρ.σ.forall_congr fun {c} => Iff.rfl)
    (exists_congr fun s => ρ.σ.exists_congr fun {c} => Iff.rfl)

theorem map_symm (H : Finset (W.Being ⊕ W.Entity)) :
    (H.map ρ.σh.symm.toEmbedding).map ρ.σh.toEmbedding = H := by
  ext h; simp

theorem checkedC_act (l : C.Law) :
    CheckedC C I.holder I.toControl (ρ.act l) ↔ CheckedC C I.holder I.toControl l := by
  unfold CheckedC
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [ρ.checks_act]
    constructor
    · intro h o
      obtain ⟨o', h1, h2⟩ := h (ρ.τ.symm o)
      refine ⟨ρ.τ o', ?_, by simpa using h2⟩
      rw [← ρ.same_holder o' (ρ.τ.symm o)] at h1; simpa using h1
    · intro h o
      obtain ⟨o', h1, h2⟩ := h (ρ.τ o)
      refine ⟨ρ.τ.symm o', ?_, by simpa using h2⟩
      rw [← ρ.same_holder (ρ.τ.symm o') o]; simpa using h1
  · simp only [ρ.needs_act]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨o, o', h1, h2, h3⟩
      exact ⟨ρ.τ o, ρ.τ o', fun h => h1 ((ρ.same_holder o o').1 h), h2, h3⟩
    · rintro ⟨o, o', h1, h2, h3⟩
      refine ⟨ρ.τ.symm o, ρ.τ.symm o', ?_, by simpa using h2, by simpa using h3⟩
      rw [← ρ.same_holder]; simpa using h1
  · refine forall_congr' fun d => not_congr ?_
    constructor
    · rintro ⟨l', hl', h1, h2⟩
      obtain ⟨l'', rfl⟩ := ρ.act.surjective l'
      exact ⟨l'', (ρ.feasible_act l'').1 hl', (ρ.lessConcentrated_act d l'' l).1 h1, (ρ.superior_act l'' l).1 h2⟩
    · rintro ⟨l', hl', h1, h2⟩
      exact ⟨ρ.act l', (ρ.feasible_act l').2 hl', (ρ.lessConcentrated_act d l' l).2 h1, (ρ.superior_act l' l).2 h2⟩
  · constructor
    · rintro h d H ⟨l', hl', h1, h2⟩
      refine h d (H.map ρ.σh.symm.toEmbedding) ⟨ρ.act l', (ρ.feasible_act l').2 hl', ?_, (ρ.superior_act l' l).2 h2⟩
      rw [ρ.lessConcentratedC_act, ρ.map_symm]; exact h1
    · rintro h d H ⟨l', hl', h1, h2⟩
      obtain ⟨l'', rfl⟩ := ρ.act.surjective l'
      exact h d (H.map ρ.σh.toEmbedding)
        ⟨l'', (ρ.feasible_act l'').1 hl', (ρ.lessConcentratedC_act d H l'' l).1 h1, (ρ.superior_act l'' l).1 h2⟩

theorem floor_act (t : ℝ) (l : C.Law) : Floor C t (ρ.act l) ↔ Floor C t l := by
  unfold Floor
  simp only [ρ.welfare_act]
  exact forall_congr' fun s => ρ.σ.forall_congr fun {b} => Iff.rfl

theorem expWelfare_act (l : C.Law) (b : W.Being) : C.expWelfare (ρ.act l) b = C.expWelfare l (ρ.σ b) :=
  FoundationAxioms2.expWelfare_relabel ρ.toRelabel l b

theorem margin_act {V : Finset W.Being} (hV : ∀ b, ρ.σ b ∈ V ↔ b ∈ V) (l l' : C.Law) :
    margin C V (ρ.act l) (ρ.act l') = margin C V l l' := by
  unfold margin
  simp only [ρ.expWelfare_act]
  congr 1
  · refine Finset.sum_equiv ρ.σ (fun b => by simp [hV]) (fun b _ => (ρ.chance_σ b).symm)
  · refine Finset.sum_equiv ρ.σ (fun b => by simp [hV]) (fun b _ => (ρ.chance_σ b).symm)

theorem unbeaten_act {V : Finset W.Being} (hV : ∀ b, ρ.σ b ∈ V ↔ b ∈ V) {S : Set C.Law}
    (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S) (l : C.Law) : Unbeaten C V S (ρ.act l) ↔ Unbeaten C V S l := by
  unfold Unbeaten
  constructor
  · intro h l' hl' hm
    exact h (ρ.act l') ((hS l').2 hl') (by rwa [ρ.margin_act hV])
  · intro h l' hl' hm
    obtain ⟨l'', rfl⟩ := ρ.act.surjective l'
    exact h l'' ((hS l'').1 hl') (by rwa [ρ.margin_act hV] at hm)

end RelabelI

variable {S : Set C.Law}

theorem stepSuffering_relabel (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S) (l : C.Law) :
    ρ.act l ∈ stepSuffering C S ↔ l ∈ stepSuffering C S :=
  mem_filterOr_relabel ρ.toRelabel hS ρ.veiledProtects_act l

theorem stepFreedom_relabel (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S) (l : C.Law) :
    ρ.act l ∈ stepFreedom C I S ↔ l ∈ stepFreedom C I S :=
  mem_filterOr_relabel ρ.toRelabel (stepSuffering_relabel ρ hS) ρ.weighedFreedomStrict_act l

theorem stepChecks_relabel (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S) (l : C.Law) :
    ρ.act l ∈ stepChecks C I S ↔ l ∈ stepChecks C I S :=
  mem_filterOr_relabel ρ.toRelabel (stepFreedom_relabel ρ hS) ρ.checkedC_act l

theorem stepRights_relabelI (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S) (l : C.Law) :
    ρ.act l ∈ stepRights C I S ↔ l ∈ stepRights C I S :=
  FoundationAxioms2.stepRights_relabel ρ.toRelabel ρ.feasible_act I S (stepChecks_relabel ρ hS) l

theorem stepFloor_relabel (t : ℝ) (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S) (l : C.Law) :
    ρ.act l ∈ stepFloor C I t S ↔ l ∈ stepFloor C I t S :=
  mem_filterOr_relabel ρ.toRelabel (stepRights_relabelI ρ hS) (ρ.floor_act t) l

theorem justified_closed (l : C.Law) : ρ.act l ∈ {l | C.Justified l} ↔ l ∈ {l | C.Justified l} :=
  ρ.justified_act l

theorem cascade_relabel (t : ℝ) (l : C.Law) : ρ.act l ∈ Cascade C I t ↔ l ∈ Cascade C I t :=
  stepFloor_relabel ρ t (justified_closed ρ) l

theorem step6_relabel {V : Finset W.Being} (hV : ∀ b, ρ.σ b ∈ V ↔ b ∈ V) (hS : ∀ l, ρ.act l ∈ S ↔ l ∈ S)
    (l : C.Law) : ρ.act l ∈ filterOr C S (Unbeaten C V S) ↔ l ∈ filterOr C S (Unbeaten C V S) :=
  mem_filterOr_relabel ρ.toRelabel hS (ρ.unbeaten_act hV hS) l

theorem image_cascade (t : ℝ) : ρ.act '' Cascade C I t = Cascade C I t := by
  ext l
  constructor
  · rintro ⟨l', hl', rfl⟩; exact (cascade_relabel ρ t l').2 hl'
  · intro hl
    obtain ⟨l', rfl⟩ := ρ.act.surjective l
    exact ⟨l', (cascade_relabel ρ t l').1 hl, rfl⟩

end Relabelling

section Art8

variable {W : World} {C : Contract W} {I : Institutions C}

structure SwapLaw (C : Contract W) (I : Institutions C) (b b' : W.Being) where
  act : C.Law ≃ C.Law
  capable_σ : ∀ c r, W.capable (Equiv.swap b b' c) r ↔ W.capable c r
  welfare_act : ∀ l s c, C.welfare (act l) s c = C.welfare l s (Equiv.swap b b' c)
  suffering_act : ∀ l s c, C.suffering (act l) s c = C.suffering l s (Equiv.swap b b' c)
  holds_act : ∀ l c r, C.holds (act l) c r ↔ C.holds l (Equiv.swap b b' c) r
  power_act : ∀ l s d c, C.power (act l) s d (.inl c) = C.power l s d (.inl (Equiv.swap b b' c))
  feasible_act : ∀ l, act l ∈ C.feasible ↔ l ∈ C.feasible
  consents_act : ∀ l s c, C.consents (act l) s c ↔ C.consents l s (Equiv.swap b b' c)
  free_act : ∀ l c x, C.free (act l) c x ↔ C.free l (Equiv.swap b b' c) x
  lift_act : ∀ l c x, I.lift (act l) c x = act (I.lift l (Equiv.swap b b' c) x)
  competent_σ : ∀ s c, I.competent s (Equiv.swap b b' c) ↔ I.competent s c
  ε : Equiv.Perm W.Entity
  power_ent : ∀ l s d e, C.power (act l) s d (.inr e) = C.power l s d (.inr (ε e))
  owner_σ : ∀ h, I.owner (Equiv.sumCongr (Equiv.swap b b') ε h) = Equiv.swap b b' (I.owner h)
  lineage_σ : ∀ c c', W.lineage (Equiv.swap b b' c) = W.lineage (Equiv.swap b b' c') ↔ W.lineage c = W.lineage c'
  τ : Equiv.Perm C.Office
  holder_τ : ∀ o, I.holder (τ o) = Equiv.swap b b' (I.holder o)
  checks_act : ∀ l o' o, C.checks (act l) o' o ↔ C.checks l (τ o') (τ o)
  needs_act : ∀ l a o, o ∈ C.needs (act l) a ↔ τ o ∈ C.needs l a

theorem gen_ev_swap (b b' : W.Being) :
    ∀ᶠ T in Filter.atTop, ∀ c, W.gen (Equiv.swap b b' c) ≤ T ↔ W.gen c ≤ T := by
  refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT c => ?_⟩
  have hb : W.gen b ≤ T := le_trans (le_max_left _ _) hT
  have hb' : W.gen b' ≤ T := le_trans (le_max_right _ _) hT
  have := EqualRights.swap_mem_upto hb hb' c
  simp only [World.mem_upto] at this
  exact this.symm

noncomputable def SwapLaw.toRelabelI [Nonempty C.State] {b b' : W.Being} (sw : SwapLaw C I b b') (h : ExtAlike C b b') :
    RelabelI C I where
  σ := Equiv.swap b b'
  act := sw.act
  chance_σ := chance_swap_of_extAlike h
  capable_σ := sw.capable_σ
  welfare_act := sw.welfare_act
  suffering_act := sw.suffering_act
  holds_act := sw.holds_act
  power_act := sw.power_act
  gen_ev := gen_ev_swap b b'
  feasible_act := sw.feasible_act
  consents_act := sw.consents_act
  free_act := sw.free_act
  lift_act := sw.lift_act
  competent_σ := sw.competent_σ
  ε := sw.ε
  power_ent := sw.power_ent
  owner_σ := sw.owner_σ
  lineage_σ := sw.lineage_σ
  τ := sw.τ
  holder_τ := sw.holder_τ
  checks_act := sw.checks_act
  needs_act := sw.needs_act

theorem art8_4_fair_draw [Nonempty C.State] {b b' : W.Being} (h : ExtAlike C b b') (sw : SwapLaw C I b b') (t : ℝ)
    (μ : Set C.Law → C.Law → ℝ) (hμ : ∀ (T : Set C.Law) (l : C.Law), μ (sw.act '' T) (sw.act l) = μ T l)
    (l : C.Law) :
    (sw.act l ∈ Cascade C I t ↔ l ∈ Cascade C I t) ∧
      (∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ (sw.act l) = C.value T φ l) ∧
      μ (Cascade C I t) (sw.act l) = μ (Cascade C I t) l := by
  set ρ := sw.toRelabelI h
  refine ⟨cascade_relabel ρ t l, ρ.value_act.mono fun T hT φ => hT φ l, ?_⟩
  have himg : sw.act '' Cascade C I t = Cascade C I t := image_cascade ρ t
  rw [← hμ (Cascade C I t) l, himg]

theorem art8_4_no_pick [Nonempty C.State] {b b' : W.Being} (h : ExtAlike C b b') (sw : SwapLaw C I b b') (t : ℝ)
    (f : Set C.Law → C.Law) (hf : ∀ T : Set C.Law, f (sw.act '' T) = sw.act (f T)) :
    sw.act (f (Cascade C I t)) = f (Cascade C I t) := by
  have himg : sw.act '' Cascade C I t = Cascade C I t := image_cascade (sw.toRelabelI h) t
  rw [← hf, himg]

end Art8

end Lex.AlikeSwap
