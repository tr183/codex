import Lex.PublicCoinLaw

namespace Lex.CongruenceTests

open Contract

variable {W : World} {C : Contract W}

theorem floor_of_uses {A : Set C.Law} {l : C.Law} {u : C.State → C.Law} (hu : ∀ s, u s ∈ A)
    (hw : ∀ s b, C.welfare l s b = C.welfare (u s) s b) {t : ℝ} (hA : ∀ a ∈ A, Floor C t a) : Floor C t l :=
  fun s b => by rw [hw]; exact hA _ (hu s) s b

theorem not_floor_of_uses {A : Set C.Law} {l : C.Law} {u : C.State → C.Law} (hu : ∀ s, u s ∈ A)
    (hw : ∀ s b, C.welfare l s b = C.welfare (u s) s b) {t : ℝ}
    (hA : ∀ a ∈ A, ∀ s, ∃ b, C.welfare a s b < t) (s0 : C.State) : ¬ Floor C t l := by
  intro h
  obtain ⟨b, hb⟩ := hA _ (hu s0) s0
  have := h s0 b
  rw [hw] at this
  linarith

theorem rights_of_uses {l a : C.Law} (hh : ∀ b r, C.holds l b r ↔ C.holds a b r)
    (_hp : ∀ s d x, C.power l s d x = C.power a s d x) (hT : AlikeReading.TiedAlike C id l a) :
    RightsTest C l ↔ RightsTest C a :=
  AlikeReading.rightsTestR_congr hh hT

theorem floor_publicCoin_common (P : C.Law → C.Law → Prop) (hP : PublicCoinLaw.SameProv C P)
    (f : (PublicCoinLaw.coinExt C P hP).Law) (t : ℝ) :
    (Floor C t (f.1 0) → Floor C t (f.1 1) → Floor (PublicCoinLaw.coinExt C P hP) t f) ∧
      (¬ Floor C t (f.1 0) → ¬ Floor C t (f.1 1) → ¬ Floor (PublicCoinLaw.coinExt C P hP) t f) := by
  have h := PublicCoinLaw.floor_publicCoin C P hP f t
  exact ⟨fun h0 h1 => h.2 ⟨h0, h1⟩, fun h0 _ hf => h0 (h.1 hf).1⟩

end Lex.CongruenceTests
