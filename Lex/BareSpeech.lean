import Lex.Speech
import Lex.PairModels
import Lex.BareTwoLaws

open Finset Filter

namespace Lex.BareSpeech

open Contract BareTwoLaws Speech

variable {W : World} {C : Contract W}

theorem directHarmOnly_iff {l l' : C.Law} {t : W.Being} {D : Set W.Being} :
    DirectHarmOnly C l l' t D ↔ ∀ c, Gains C l' l c → c = t ∨ c ∈ D := by
  constructor
  · rintro h c ⟨φ, hφ, hlt⟩
    by_contra hc
    push Not at hc
    exact absurd (h φ hφ c hc.1 hc.2) (not_le.2 hlt)
  · intro h φ hφ c hct hcD
    by_contra hlt
    rcases h c ⟨φ, hφ, not_le.1 hlt⟩ with e | e
    · exact hct e
    · exact hcD e

theorem exists_least (l l' : C.Law) (t : W.Being) :
    ∃ D : Set W.Being, DirectHarmOnly C l l' t D ∧ ∀ D' : Set W.Being, DirectHarmOnly C l l' t D' → D \ {t} ⊆ D' :=
  ⟨{c | Gains C l' l c}, directHarmOnly_iff.2 fun _ hc => Or.inr hc, fun _ hD' _ hc =>
    (directHarmOnly_iff.1 hD' _ hc.1).resolve_left hc.2⟩

theorem boundary {l l' : C.Law} (h : C.Justified l) (hf : l' ∈ C.feasible) {t : W.Being}
    (hle : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hlt : ∃ s, C.welfare l s t < C.welfare l' s t) :
    ∃ c, c ≠ t ∧ Gains C l' l c ∧ ∀ D : Set W.Being, DirectHarmOnly C l l' t D → c ∈ D := by
  obtain ⟨c, hc, hg⟩ := justified_protects_another h hf hle hlt
  exact ⟨c, hc, hg, fun D hD => (directHarmOnly_iff.1 hD c hg).resolve_left hc⟩

theorem not_justified_of_loss {l l' : C.Law} (hf : l' ∈ C.feasible) {t : W.Being}
    (hle : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hlt : ∃ s, C.welfare l s t < C.welfare l' s t)
    (hno : ∀ c, c ≠ t → ¬ Gains C l' l c) : ¬ C.Justified l := fun h =>
  let ⟨c, hc, hg⟩ := justified_protects_another h hf hle hlt
  hno c hc hg

theorem exposure_iff {l l' : C.Law} {a b : W.Being} : Exposure C l l' a b ↔ InterestedCensor C l l' a b :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem loses_of_interested {l l' : C.Law} {k t : W.Being} (h : InterestedCensor C l l' k t) :
    (∀ s, C.welfare l s t ≤ C.welfare l' s t) ∧ ∃ s, C.welfare l s t < C.welfare l' s t := by
  obtain ⟨s, hs⟩ := (C.bad_possible k h.censor_actor).1
  exact ⟨h.never_worse, s, h.bad_suppresses s hs⟩

theorem loses_of_holderCost {l l' : C.Law} {b k : W.Being} {err : C.State → Prop} {v : ℝ}
    (h : HolderCost C l l' b k err v) (hv : 0 < v) :
    (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s b < C.welfare l' s b := by
  obtain ⟨s, hs⟩ := (C.bad_possible k h.holder_actor).1
  exact ⟨h.never_gains, s, by linarith [h.bad_cost s hs]⟩

theorem bar_expected {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {x : W.Liberty}
    (h : C.FreedomTest compt l) (hx : ¬ C.free l b x) (hf : l' ∈ C.feasible) (hL : ExactLift C l b x l') :
    ∀ᶠ T in atTop, C.chance b * (C.expWelfare l' b - C.expWelfare l b) < protection C l l' b T := by
  filter_upwards [freedomTest_bar h hx hf hL] with T hT
  have h1 := mul_le_mul_of_nonneg_left (holderValue_ge (C := C) compt l l' b).1 (C.chance_pos b).le
  have h2 : 0 ≤ othersValue C l l' b T :=
    Finset.sum_nonneg fun c _ => mul_nonneg (C.chance_pos c).le (le_max_right _ _)
  linarith

section Examples

open Freedom.Small Speech.Models

example : ∃ c, c ≠ (0 : Fin 3) ∧ Gains (privM 1 1) true false c :=
  have hl := loses_of_interested (exposure_iff.1 (priv_exposure one_pos 1))
  (justified_protects_another privacy_exception.1 (Set.mem_univ _) hl.1 hl.2)

example : ∃ c, c ≠ (0 : Fin 3) ∧ Gains (privM 1 1) true false c ∧
    ∀ D, DirectHarmOnly (privM 1 1) false true 0 D → c ∈ D :=
  have hl := loses_of_interested (exposure_iff.1 (priv_exposure one_pos 1))
  boundary privacy_exception.1 (Set.mem_univ _) hl.1 hl.2

example : ¬ (privM 1 0).Justified false :=
  have hl := loses_of_interested (exposure_iff.1 (priv_exposure one_pos 0))
  not_justified_of_loss (Set.mem_univ _) hl.1 hl.2 fun c hc hg => by
    have := directHarmOnly_iff.1 (privacy_consistent one_pos).2.1 c hg
    exact this.elim hc (Set.notMem_empty c)

theorem priv_natureFree (H D : ℝ) (l : Bool) : (privM H D).NatureFree (fun _ => True) l := by
  intro b _ s s' h
  have h1 : (bad3 s 1) ↔ (bad3 s' 1) := by
    have := congrFun h (1 : Fin 3)
    unfold Contract.conduct at this
    simpa using this
  have e : (s.1 = 1) ↔ (s'.1 = 1) := by simpa [bad3] using h1
  show privW H D l s b = privW H D l s' b
  cases l
  · simp only [privW, e]
  · rfl

example : ∃ c, c ≠ (0 : Fin 3) ∧ GainsP (privM 1 1) ((privM 1 1).apgProfile (fun _ => True) ((privM 1 1).welfare true))
    ((privM 1 1).apgProfile (fun _ => True) ((privM 1 1).welfare false)) c :=
  have hl := loses_of_interested (exposure_iff.1 (priv_exposure one_pos 1))
  justifiedAPG_protects_another
    ((justifiedAPG_iff_of_natureFree fun l _ => priv_natureFree 1 1 l).2 privacy_exception.1) (Set.mem_univ _) hl.1 hl.2

theorem priv_lift (H D : ℝ) : ExactLift (privM H D) false (0 : Fin 3) () true := by
  refine ⟨Or.inl rfl, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl⟩
  exact iff_of_true (Or.inl rfl) (Or.inr fun e => hn ⟨e, rfl⟩)

theorem priv_provisions (H D : ℝ) : ProvisionsComplete (privM H D) := by
  intro a _ b _ h
  have h0 := h.free_eq (0 : Fin 3) ()
  have : a = b := by
    have h1 : (a = true) ↔ (b = true) := by simpa [freeR] using h0
    cases a <;> cases b <;> simp_all
  rw [this]

theorem priv_passes : (privM 1 3).FreedomTest capAll false := by
  refine PairModels.freedom_pass (b := true) (fun p x h => ?_) (Set.mem_univ _) (priv_provisions 1 3) (fun p x h s => ?_)
    (Filter.Eventually.of_forall fun T => ?_)
  · obtain ⟨-, rfl⟩ := freeR_not (x := x) h
    exact priv_lift 1 3
  · obtain ⟨-, rfl⟩ := freeR_not (x := x) h
    exact (priv_exposure one_pos 3).subject_never_worse s
  · rw [value_mk, value_mk, V3_control, V3_exposure]
    norm_num [id]

example : ∃ c, c ≠ (0 : Fin 3) ∧ (privM 1 3).expWelfare true c < (privM 1 3).expWelfare false c :=
  freedomTest_protects priv_passes (freeR_false 0) (Set.mem_univ _) (priv_lift 1 3) (Or.inl fun _ => trivial)

example : ∀ᶠ T in atTop, (privM 1 3).chance (0 : Fin 3) * ((privM 1 3).expWelfare true 0 -
    (privM 1 3).expWelfare false 0) < protection (privM 1 3) false true 0 T :=
  bar_expected priv_passes (freeR_false 0) (Set.mem_univ _) (priv_lift 1 3)

noncomputable def leakW : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then 1 else if b = 1 then 0 else -2
  | false, s, b => if b = 0 then (if s.2 = 1 then 0 else 1) else 0

noncomputable abbrev leakM : Contract world3 := mk Bool Set.univ leakW (freeR 0)

theorem loss_without_a_bad_actor :
    (∀ a, ¬ InterestedCensor leakM false true a 0) ∧ leakM.Justified false ∧
      ∃ c, c ≠ (0 : Fin 3) ∧ Gains leakM true false c := by
  have hle : ∀ s, leakW false s 0 ≤ leakW true s 0 := fun s => by
    simp only [leakW]
    split_ifs <;> norm_num
  have hj : leakM.Justified false := by
    refine justified_bool false (not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩)
    simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, leakW]
  refine ⟨fun a ha => ?_, hj, justified_protects_another hj (Set.mem_univ _) hle ⟨((0 : Fin 2), (1 : Fin 2)), ?_⟩⟩
  · have hb := ha.bad_suppresses
    have hac := ha.censor_actor
    have key : ∀ s : S4, bad3 s a → s.2 = 1 := fun s hs => by
      by_contra h2
      have h3 : leakW false s 0 < leakW true s 0 := hb s hs
      simp [leakW, h2] at h3
    have hac' : a ≠ 2 := hac
    fin_cases a
    · exact absurd (key ((0 : Fin 2), (0 : Fin 2)) (Or.inl ⟨rfl, rfl⟩)) (by decide)
    · exact absurd (key ((1 : Fin 2), (0 : Fin 2)) (Or.inr ⟨rfl, rfl⟩)) (by decide)
    · exact hac' rfl
  · show leakW false ((0 : Fin 2), (1 : Fin 2)) 0 < leakW true ((0 : Fin 2), (1 : Fin 2)) 0
    simp [leakW]

end Examples

end Lex.BareSpeech
