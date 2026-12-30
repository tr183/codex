import Lex.BareAnnounced
import Lex.APCommonFactor

namespace Lex.BareAnnouncedMean

open Finset Contract Filter BareAnnounced APCommonFactor HybridRisk APBridge APBridgeII

variable {W : World} {C : Contract W} {l l' : C.Law} {ι : Type*} [DecidableEq ι] {K : Type*}
variable {D : W.Being → C.State → Prop} {cell : W.Being → C.State → ι} {w : W.Being → ι → ℝ} {y : C.State → W.Being → ℝ} {κ : W.Being → C.State → K}

open Classical in

theorem mean_le (H : Announces C l l' D cell w y) (hκ : ∀ b s s', cell b s = cell b s' → κ b s = κ b s') (s : C.State) (b : W.Being) :
    cmean C κ (C.welfare l) s b ≤ cmean C κ (C.welfare l') s b := by
  rw [cmean_eq_cls, cmean_eq_cls]
  refine div_le_div_of_nonneg_right ?_ (clsW_pos (C := C) κ b s).le
  unfold clsS
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  set F := C.states.filter fun s' => κ b s' = κ b s with hF
  have h1 : ∀ t ∈ F, (if D b t then C.prob t * (w b (cell b t) - y t b) else 0) ≤ C.prob t * C.welfare l' t b - C.prob t * C.welfare l t b := fun t _ => by
    have hp := (C.prob_pos t).le
    rw [← mul_sub]
    split_ifs with hD
    · exact mul_le_mul_of_nonneg_left (by linarith [H.sure t b hD, H.other_acts t b hD]) hp
    · exact mul_nonneg hp (sub_nonneg.2 (H.same t b hD))
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image (cell b)) (g := cell b) fun t ht => Finset.mem_image_of_mem _ ht]
  refine Finset.sum_nonneg fun i hi => ?_
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 hi
  have e : F.filter (fun t => cell b t = cell b t₀) = C.states.filter fun t => cell b t = cell b t₀ := by
    ext t
    simp only [hF, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hκ b t t₀ h.2).trans (Finset.mem_filter.1 ht₀).2⟩, h.2⟩⟩
  rw [e, Finset.sum_filter]
  refine (H.own_choice b (cell b t₀)).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  by_cases h2 : cell b t = cell b t₀ <;> by_cases h3 : D b t <;> simp [h2, h3]

theorem announced_mean {cap : W.Being → Prop} (H : Announces C l l' D cell w y) (hκ : ∀ b s s', cell b s = cell b s' → κ b s = κ b s')
    (hs : ∃ b, 0 < ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b)) :
    SuperiorFL C cap κ l' l ∧ (l' ∈ C.feasible → ¬ JustifiedF C cap κ l) := by
  have hle : ∀ φ, Chooser φ → ∀ b, posF C cap κ φ (C.welfare l) b ≤ posF C cap κ φ (C.welfare l') b := fun φ hφ b => by
    unfold posF
    split_ifs
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (mean_le H hκ s b)) (C.prob_pos s).le
    · have := H.each hφ b
      rw [Finset.sum_congr rfl fun s _ => mul_sub _ _ _, Finset.sum_sub_distrib] at this
      linarith
  have hid : ∀ (v : C.State → W.Being → ℝ) b, posF C cap κ id v b = ∑ s ∈ C.states, C.prob s * v s b := fun v b => by
    unfold posF
    split_ifs
    · rw [← tower κ b fun x => v x b]
      exact Finset.sum_congr rfl fun s _ => by rw [cmean_eq_cls]; rfl
    · rfl
  have hS : SuperiorFL C cap κ l' l := by
    refine ⟨Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hle φ hφ b) (C.chance_pos b).le, id, chooser_id, ?_⟩
    obtain ⟨b₀, hb₀⟩ := hs
    refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle id chooser_id b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
    rw [hid, hid, ← sub_pos, ← Finset.sum_sub_distrib]
    exact hb₀.trans_eq (Finset.sum_congr rfl fun s _ => mul_sub _ _ _)
  exact ⟨hS, fun hf hj => hj.2 l' hf hS⟩

example : ¬ JustifiedF (SmallTable.mk secret) (fun _ => True) (fun _ _ => ()) false :=
  (announced_mean secret_announces (fun _ _ _ _ => rfl) ⟨(3 : Fin 5), by
    show 0 < ∑ s : Fin 3, (1 : ℝ) * (secret true s 3 - secret false s 3)
    rw [Fin.sum_univ_three]; norm_num [secret]⟩).2 trivial

end Lex.BareAnnouncedMean

#print axioms Lex.BareAnnouncedMean.mean_le
#print axioms Lex.BareAnnouncedMean.announced_mean
