import Lex.GeneralTheorems

open Filter

namespace Lex
namespace GeneralII

variable {W : World} {C : Contract W}

inductive Withstands (C : Contract W) (l : C.Law) : C.Law → Prop
  | self : Withstands C l l
  | dom {l' : C.Law} : (∀ s b, C.welfare l' s b ≤ C.welfare l s b) → Withstands C l l'
  | floor {l' : C.Law} (t : ℝ) : (∀ s b, t ≤ C.welfare l s b) → (∃ s b, C.welfare l' s b < t) → Withstands C l l'
  | chooser {l' : C.Law} (φ : ℝ → ℝ) : Chooser φ → (∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) →
      Withstands C l l'

theorem not_superior_of_withstands {l l' : C.Law} (h : Withstands C l l') : ¬ C.Superior l' l := by
  cases h with
  | self => exact Contract.superior_irrefl _
  | dom h => exact Contract.not_superior_of_le h
  | floor t h1 h2 => exact Contract.not_superior_of_floor h1 h2
  | chooser φ hφ h => exact Contract.not_superior_of_lt hφ h

theorem justified_of_withstands {l : C.Law} (hl : l ∈ C.feasible) (h : ∀ l' ∈ C.feasible, Withstands C l l') :
    C.Justified l :=
  ⟨hl, fun l' hl' => not_superior_of_withstands (h l' hl')⟩

theorem justified_of_menu {l : C.Law} (ls : List C.Law) (hl : l ∈ C.feasible) (hmenu : ∀ l' ∈ C.feasible, l' ∈ ls)
    (h : ∀ l' ∈ ls, Withstands C l l') : C.Justified l :=
  justified_of_withstands hl fun l' hl' => h l' (hmenu l' hl')

theorem not_superior_of_justified {l l' : C.Law} (hj : C.Justified l) (hl' : l' ∈ C.feasible) :
    ¬ C.Superior l' l :=
  hj.2 l' hl'

theorem withstands_of_mean {l l' : C.Law} (h : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) :
    Withstands C l l' :=
  .chooser id chooser_id h

theorem value_id_lt_of_expWelfare {l l' : C.Law} (hle : ∀ b, C.expWelfare l' b ≤ C.expWelfare l b)
    {b₀ : W.Being} (hlt : C.expWelfare l' b₀ < C.expWelfare l b₀) :
    ∀ᶠ T in atTop, C.value T id l' < C.value T id l := by
  refine eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩
  rw [Contract.value_id_eq, Contract.value_id_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (C.chance_pos b₀)⟩

theorem withstands_of_expWelfare {l l' : C.Law} (hle : ∀ b, C.expWelfare l' b ≤ C.expWelfare l b)
    {b₀ : W.Being} (hlt : C.expWelfare l' b₀ < C.expWelfare l b₀) : Withstands C l l' :=
  withstands_of_mean (value_id_lt_of_expWelfare hle hlt)

theorem withstands_of_floor {l l' : C.Law} (t : ℝ) (hfl : ∀ s b, t ≤ C.welfare l s b) {s₀ : C.State}
    {b₀ : W.Being} (hlow : C.welfare l' s₀ b₀ < t) : Withstands C l l' :=
  .floor t hfl ⟨s₀, b₀, hlow⟩

theorem withstands_of_min {l l' : C.Law} {s₀ : C.State} {b₀ : W.Being}
    (hlow : ∀ s b, C.welfare l' s₀ b₀ < C.welfare l s b)
    (hmin : ∃ s₁ b₁, ∀ s b, C.welfare l s₁ b₁ ≤ C.welfare l s b) : Withstands C l l' := by
  obtain ⟨s₁, b₁, h₁⟩ := hmin
  exact .floor (C.welfare l s₁ b₁) h₁ ⟨s₀, b₀, hlow s₁ b₁⟩

theorem withstands_of_dom {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) : Withstands C l l' :=
  .dom h

theorem both_justified_of_withstands {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (hmenu : ∀ m ∈ C.feasible, m = a ∨ m = b) (hab : Withstands C a b) (hba : Withstands C b a) :
    C.Justified a ∧ C.Justified b := by
  refine ⟨justified_of_withstands ha fun m hm => ?_, justified_of_withstands hb fun m hm => ?_⟩
  · rcases hmenu m hm with rfl | rfl
    · exact .self
    · exact hab
  · rcases hmenu m hm with rfl | rfl
    · exact hba
    · exact .self

theorem split_of_mean_floor {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (hmenu : ∀ m ∈ C.feasible, m = a ∨ m = b) (hmean : ∀ᶠ T in atTop, C.value T id b < C.value T id a) (t : ℝ)
    (hfl : ∀ s x, t ≤ C.welfare b s x) (hlow : ∃ s x, C.welfare a s x < t) : C.Justified a ∧ C.Justified b :=
  both_justified_of_withstands ha hb hmenu (withstands_of_mean hmean) (.floor t hfl hlow)

theorem split_of_mean_cap {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (hmenu : ∀ m ∈ C.feasible, m = a ∨ m = b) (hmean : ∀ᶠ T in atTop, C.value T id b < C.value T id a) (c : ℝ)
    (hcap : ∀ᶠ T in atTop, C.value T (fun x => min x c) a < C.value T (fun x => min x c) b) :
    C.Justified a ∧ C.Justified b :=
  both_justified_of_withstands ha hb hmenu (withstands_of_mean hmean) (.chooser _ (chooser_min c) hcap)

theorem split_of_expWelfare_floor {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible)
    (hmenu : ∀ m ∈ C.feasible, m = a ∨ m = b) (hle : ∀ x, C.expWelfare b x ≤ C.expWelfare a x) {x₀ : W.Being}
    (hlt : C.expWelfare b x₀ < C.expWelfare a x₀) (t : ℝ) (hfl : ∀ s x, t ≤ C.welfare b s x)
    (hlow : ∃ s x, C.welfare a s x < t) : C.Justified a ∧ C.Justified b :=
  split_of_mean_floor ha hb hmenu (value_id_lt_of_expWelfare hle hlt) t hfl hlow

theorem neither_superior_of_split {a b : C.Law} (hmean : ∀ᶠ T in atTop, C.value T id b < C.value T id a) (t : ℝ)
    (hfl : ∀ s x, t ≤ C.welfare b s x) (hlow : ∃ s x, C.welfare a s x < t) :
    ¬ C.Superior a b ∧ ¬ C.Superior b a :=
  ⟨not_superior_of_withstands (.floor t hfl hlow), not_superior_of_withstands (withstands_of_mean hmean)⟩

theorem justified_iff_eq_of_tests {l : C.Law} (hl : l ∈ C.feasible) (h : ∀ l' ∈ C.feasible, Withstands C l l')
    (hbeat : ∀ m ∈ C.feasible, m ≠ l → ∃ r ∈ C.feasible, C.Superior r m) (m : C.Law) :
    C.Justified m ↔ m = l := by
  constructor
  · intro hm
    by_contra hne
    obtain ⟨r, hr, hs⟩ := hbeat m hm.1 hne
    exact hm.2 r hr hs
  · rintro rfl
    exact justified_of_withstands hl h

theorem justified_iff_eq_of_pareto {l : C.Law} (hl : l ∈ C.feasible) (h : ∀ l' ∈ C.feasible, Withstands C l l')
    (hbeat : ∀ m ∈ C.feasible, m ≠ l → ∃ r ∈ C.feasible, C.ParetoBetter r m) (m : C.Law) :
    C.Justified m ↔ m = l :=
  justified_iff_eq_of_tests hl h (fun m hm hne => by
    obtain ⟨r, hr, hp⟩ := hbeat m hm hne
    exact ⟨r, hr, Contract.superior_of_paretoBetter hp⟩) m

theorem superior_of_dominated {l l' : C.Law} (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State}
    {b₀ : W.Being} (hlt : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) : C.Superior l' l :=
  Contract.superior_of_paretoBetter ⟨hle, s₀, b₀, hlt⟩

theorem not_justified_of_dominated {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State} {b₀ : W.Being}
    (hlt : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) : ¬ C.Justified l :=
  Contract.not_justified_of_superior hl' (superior_of_dominated hle hlt)

theorem not_justified_of_beaten {l l' : C.Law} (hl' : l' ∈ C.feasible) (h : C.Superior l' l) : ¬ C.Justified l :=
  Contract.not_justified_of_superior hl' h

theorem rejected_and_not_superior {l l' : C.Law} (hl' : l' ∈ C.feasible) (h : C.Superior l' l) :
    ¬ C.Justified l ∧ ¬ C.Superior l l' :=
  ⟨Contract.not_justified_of_superior hl' h, Contract.superior_asymm h⟩

end GeneralII
end Lex
