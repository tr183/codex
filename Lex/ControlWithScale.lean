import Lex.Corporations

namespace Lex.ControlWithScale

open Contract Corporations

variable {W : World} {C : Contract W} {K : Type*} [DecidableEq K] {ctrl : W.Being ⊕ W.Entity → K} {badK : C.State → K → Prop} {H : Finset (W.Being ⊕ W.Entity)}
  {G : C.State → W.Being → (Domain → ℝ) → (Domain → K → ℝ) → ℝ}

open Classical in

structure BadHandsScale (C : Contract W) (ctrl : W.Being ⊕ W.Entity → K) (badK : C.State → K → Prop) (H : Finset (W.Being ⊕ W.Entity))
    (G : C.State → W.Being → (Domain → ℝ) → (Domain → K → ℝ) → ℝ) : Prop where
  welfare : ∀ l s b, C.welfare l s b = G s b (fun d => ∑ h ∈ H with badK s (ctrl h), C.power l s d h) fun d c => ctrlPower C ctrl H l s d c

theorem welfare_eq (hB : BadHandsScale C ctrl badK H G) {l l' : C.Law} (h : ∀ s d c, ctrlPower C ctrl H l' s d c = ctrlPower C ctrl H l s d c) (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b := by
  classical
  rw [hB.welfare, hB.welfare]
  congr 1
  · funext d
    rw [badPower_eq ctrl H (badK s) l' s d, badPower_eq ctrl H (badK s) l s d]
    exact Finset.sum_congr rfl fun c _ => h s d c
  · funext d c; exact h s d c

theorem justified_iff (hB : BadHandsScale C ctrl badK H G) {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) (h : ∀ s d c, ctrlPower C ctrl H l' s d c = ctrlPower C ctrl H l s d c) :
    C.Justified l ↔ C.Justified l' := General.justified_iff_congr hf hf' (welfare_eq hB h)

open Classical in

theorem of_badHands {owner : W.Being ⊕ W.Entity → W.Being} {F : C.State → W.Being → (Domain → ℝ) → ℝ} (h : BadHands C owner H F) :
    BadHandsScale C owner (fun s c => C.bad s c) H fun s b x _ => F s b x := ⟨fun l s b => h.welfare l s b⟩

theorem no_gain_under_B {owner : W.Being ⊕ W.Entity → W.Being} {F : C.State → W.Being → (Domain → ℝ) → ℝ} (hB : BadHands C owner H F) {l l' : C.Law} {s : C.State}
    (h : ∀ x ∈ H, C.bad s (owner x) → ∀ d, C.power l s d x = 0 ∧ C.power l' s d x = 0) (b : W.Being) : C.welfare l' s b = C.welfare l s b := by
  classical
  rw [hB.welfare, hB.welfare]
  congr 1
  funext d
  rw [Finset.sum_eq_zero fun x hx => ?_, Finset.sum_eq_zero fun x hx => ?_]
  · obtain ⟨hx, hb⟩ := Finset.mem_filter.1 hx; exact (h x hx hb d).1
  · obtain ⟨hx, hb⟩ := Finset.mem_filter.1 hx; exact (h x hx hb d).2

end Lex.ControlWithScale
