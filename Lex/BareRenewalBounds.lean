import Lex.BareRenewal
import Lex.BareAtLeast
import Lex.BareShapes

namespace Lex.BareRenewalBounds

open Finset Contract Classical BareAtLeast ExportRenewal ExportRenewal.RenewalCost

variable {W : World} {C : Contract W}

noncomputable def caught (C : Contract W) (exec leg : W.Being) : ℝ := ∑ s ∈ C.states, if C.bad s exec ∧ ¬ C.bad s leg then C.prob s else 0

noncomputable def hindered (C : Contract W) (exec leg : W.Being) : ℝ := ∑ s ∈ C.states, if ¬ C.bad s exec ∧ C.bad s leg then C.prob s else 0

noncomputable def alone (C : Contract W) (exec : W.Being) (G H x y : ℝ) (s : C.State) : ℝ := x + y * (if C.bad s exec then -H else G)

noncomputable def joint (C : Contract W) (exec leg : W.Being) (G H θ x y : ℝ) (s : C.State) : ℝ :=
  x + y * (if C.bad s exec then (if C.bad s leg then -H else -(θ * H)) else (if C.bad s leg then θ * G else G))

noncomputable def rows (C : Contract W) (exec leg : W.Being) (S : Finset W.Being) (solo : C.Law) (base scale cost : W.Being → ℝ) (G H θ : ℝ) (i : Fin 3)
    (s : C.State) (b : W.Being) : ℝ :=
  if b ∈ S then (![alone C exec G H (base b) (scale b) s, joint C exec leg G H θ (base b) (scale b) s,
    joint C exec leg G H θ (base b) (scale b) s - cost b] : Fin 3 → ℝ) i else C.welfare solo s b

noncomputable def described {exec leg : W.Being} (he : W.actor exec) (hl : W.actor leg) (hsplit : ∃ s, C.bad s exec ∧ ¬ C.bad s leg) {S : Finset W.Being}
    (hS : S.Nonempty) (solo concur : C.Law) {base scale cost : W.Being → ℝ} (hsc : ∀ b ∈ S, 0 < scale b) (hc0 : ∀ b ∈ S, 0 ≤ cost b) {G H θ : ℝ} (hG : 0 ≤ G)
    (hH : 0 < H) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    RenewalCost (drawn C (![solo, concur, concur] : Fin 3 → C.Law) (rows C exec leg S solo base scale cost G H θ)) where
  exec := exec
  leg := leg
  exec_actor := he
  leg_actor := hl
  split := hsplit
  S := S
  nonempty := hS
  solo := (0 : Fin 3)
  renewed := (1 : Fin 3)
  base := base
  scale := scale
  scale_pos := hsc
  G := G
  H := H
  θ := θ
  hG := hG
  hH := hH
  hθ0 := hθ0
  hθ1 := hθ1
  welfare_solo s b hb := by show rows C exec leg S solo base scale cost G H θ 0 s b = _; unfold rows; rw [ite_eq_left hb]; rfl
  welfare_renewed s b hb := by show rows C exec leg S solo base scale cost G H θ 1 s b = _; unfold rows; rw [ite_eq_left hb]; rfl
  welfare_out s b hb := by
    show rows C exec leg S solo base scale cost G H θ 1 s b = rows C exec leg S solo base scale cost G H θ 0 s b
    unfold rows; rw [ite_eq_right hb, ite_eq_right hb]
  concur := (2 : Fin 3)
  cost := cost
  cost_nonneg := hc0
  welfare_concur s b hb := by
    show rows C exec leg S solo base scale cost G H θ 2 s b = rows C exec leg S solo base scale cost G H θ 1 s b - cost b
    unfold rows; rw [ite_eq_left hb, ite_eq_left hb]; rfl
  concur_out s b hb := by
    show rows C exec leg S solo base scale cost G H θ 2 s b = rows C exec leg S solo base scale cost G H θ 0 s b
    unfold rows; rw [ite_eq_right hb, ite_eq_right hb]

section Bounds

variable {exec leg : W.Being} {S : Finset W.Being} {solo concur : C.Law} {base scale cost : W.Being → ℝ} {G H θ : ℝ}

theorem consent_superior (he : W.actor exec) (hl : W.actor leg) (hsplit : ∃ s, C.bad s exec ∧ ¬ C.bad s leg) (hS : S.Nonempty)
    (hsc : ∀ b ∈ S, 0 < scale b) (hc0 : ∀ b ∈ S, 0 ≤ cost b) (hG : 0 ≤ G) (hH : 0 < H) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsolo : ∀ s, ∀ b ∈ S, C.welfare solo s b ≤ alone C exec G H (base b) (scale b) s)
    (hcon : ∀ s, ∀ b ∈ S, joint C exec leg G H θ (base b) (scale b) s - cost b ≤ C.welfare concur s b)
    (hout : ∀ s b, b ∉ S → C.welfare solo s b ≤ C.welfare concur s b) (hnj : ∀ s, C.bad s exec → ¬ C.bad s leg)
    (hc : ∀ b ∈ S, totalW C * cost b ≤ scale b * (1 - θ) * (caught C exec leg * H - hindered C exec leg * G)) :
    C.Superior concur solo ∧ (concur ∈ C.feasible → ¬ C.Justified solo) := by
  have h : SuperiorP C (rows C exec leg S solo base scale cost G H θ 2) (rows C exec leg S solo base scale cost G H θ 0) :=
    BareRenewal.superior_of_no_joint (described he hl hsplit hS solo concur hsc hc0 hG hH hθ0 hθ1) hnj hc
  have hs : C.Superior concur solo := superiorP_mono h
    (fun s b => by
      by_cases hb : b ∈ S
      · unfold rows; rw [ite_eq_left hb]; exact hcon s b hb
      · unfold rows; rw [ite_eq_right hb]; exact hout s b hb)
    (fun s b => by
      by_cases hb : b ∈ S
      · unfold rows; rw [ite_eq_left hb]; exact hsolo s b hb
      · unfold rows; rw [ite_eq_right hb])
  exact ⟨hs, fun hf => not_justified_of_superior hf hs⟩

theorem consent_superior_free (he : W.actor exec) (hl : W.actor leg) (hsplit : ∃ s, C.bad s exec ∧ ¬ C.bad s leg) (hS : S.Nonempty)
    (hsc : ∀ b ∈ S, 0 < scale b) (hG : 0 ≤ G) (hH : 0 < H) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsolo : ∀ s, ∀ b ∈ S, C.welfare solo s b ≤ alone C exec G H (base b) (scale b) s)
    (hcon : ∀ s, ∀ b ∈ S, joint C exec leg G H θ (base b) (scale b) s ≤ C.welfare concur s b)
    (hout : ∀ s b, b ∉ S → C.welfare solo s b ≤ C.welfare concur s b) (hj : ∃ s, C.bad s exec ∧ C.bad s leg)
    (hc : hindered C exec leg * G ≤ caught C exec leg * H) : C.Superior concur solo ∧ (concur ∈ C.feasible → ¬ C.Justified solo) := by
  have h : SuperiorP C (rows C exec leg S solo base scale (fun _ => 0) G H θ 2) (rows C exec leg S solo base scale (fun _ => 0) G H θ 0) :=
    (BareRenewal.superior_iff_of_joint (described he hl hsplit hS solo concur hsc (fun _ _ => le_rfl) hG hH hθ0 hθ1 (base := base)) hj (κ := 0) le_rfl
      (fun b _ => by show (0 : ℝ) = 0 * _; ring)).2 ⟨rfl, hc⟩
  have hs : C.Superior concur solo := superiorP_mono h
    (fun s b => by
      by_cases hb : b ∈ S
      · unfold rows; rw [ite_eq_left hb]; show joint C exec leg G H θ (base b) (scale b) s - 0 ≤ _; rw [sub_zero]; exact hcon s b hb
      · unfold rows; rw [ite_eq_right hb]; exact hout s b hb)
    (fun s b => by
      by_cases hb : b ∈ S
      · unfold rows; rw [ite_eq_left hb]; exact hsolo s b hb
      · unfold rows; rw [ite_eq_right hb])
  exact ⟨hs, fun hf => not_justified_of_superior hf hs⟩

noncomputable def worth (C : Contract W) (exec leg : W.Being) (S : Finset W.Being) (scale cost : W.Being → ℝ) (G H θ : ℝ) : ℝ :=
  ∑ b ∈ S, C.chance b * (scale b * (1 - θ) * (caught C exec leg * H - hindered C exec leg * G) - totalW C * cost b)

theorem consent_blocked (he : W.actor exec) (hl : W.actor leg) (hsplit : ∃ s, C.bad s exec ∧ ¬ C.bad s leg) (hS : S.Nonempty)
    (hsc : ∀ b ∈ S, 0 < scale b) (hc0 : ∀ b ∈ S, 0 ≤ cost b) (hG : 0 ≤ G) (hH : 0 < H) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsolo : ∀ s, ∀ b ∈ S, alone C exec G H (base b) (scale b) s ≤ C.welfare solo s b)
    (hcon : ∀ s, ∀ b ∈ S, C.welfare concur s b ≤ joint C exec leg G H θ (base b) (scale b) s - cost b)
    (hout : ∀ s b, b ∉ S → C.welfare concur s b ≤ C.welfare solo s b) (h : worth C exec leg S scale cost G H θ < 0) : ¬ C.Superior concur solo := fun hs =>
  BareRenewal.not_superior_of_net_neg (described he hl hsplit hS solo concur hsc hc0 hG hH hθ0 hθ1 (base := base)) h
    (show SuperiorP C (rows C exec leg S solo base scale cost G H θ 2) (rows C exec leg S solo base scale cost G H θ 0) from superiorP_mono (C := C) hs
      (fun s b => by
        by_cases hb : b ∈ S
        · unfold rows; rw [ite_eq_left hb]; exact hcon s b hb
        · unfold rows; rw [ite_eq_right hb]; exact hout s b hb)
      (fun s b => by
        by_cases hb : b ∈ S
        · unfold rows; rw [ite_eq_left hb]; exact hsolo s b hb
        · unfold rows; rw [ite_eq_right hb]))

theorem consent_stands (he : W.actor exec) (hl : W.actor leg) (hsplit : ∃ s, C.bad s exec ∧ ¬ C.bad s leg) (hS : S.Nonempty)
    (hsc : ∀ b ∈ S, 0 < scale b) (hc0 : ∀ b ∈ S, 0 ≤ cost b) (hG : 0 ≤ G) (hH : 0 < H) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hsolo : ∀ s, ∀ b ∈ S, C.welfare solo s b ≤ alone C exec G H (base b) (scale b) s)
    (hcon : ∀ s, ∀ b ∈ S, joint C exec leg G H θ (base b) (scale b) s - cost b ≤ C.welfare concur s b)
    (hout : ∀ s b, b ∉ S → C.welfare solo s b ≤ C.welfare concur s b) (h : 0 < worth C exec leg S scale cost G H θ) : ¬ C.Superior solo concur := fun hs =>
  BareRenewal.concur_not_rejected (described he hl hsplit hS solo concur hsc hc0 hG hH hθ0 hθ1 (base := base)) h
    (show SuperiorP C (rows C exec leg S solo base scale cost G H θ 0) (rows C exec leg S solo base scale cost G H θ 2) from superiorP_mono (C := C) hs
      (fun s b => by
        by_cases hb : b ∈ S
        · unfold rows; rw [ite_eq_left hb]; exact hsolo s b hb
        · unfold rows; rw [ite_eq_right hb])
      (fun s b => by
        by_cases hb : b ∈ S
        · unfold rows; rw [ite_eq_left hb]; exact hcon s b hb
        · unfold rows; rw [ite_eq_right hb]; exact hout s b hb))

theorem consent_blocked_joint {s : C.State} {b : W.Being} {k : ℝ} (h1 : C.welfare concur s b < k) (h2 : ∀ s b, k ≤ C.welfare solo s b) :
    ¬ C.Superior concur solo :=
  BareShapes.not_superior_of_loser (h1.trans_le (h2 s b)) h1 fun s' b' _ => h2 s' b'

end Bounds

end Lex.BareRenewalBounds

#print axioms Lex.BareRenewalBounds.consent_superior
#print axioms Lex.BareRenewalBounds.consent_blocked
#print axioms Lex.BareRenewalBounds.consent_stands
#print axioms Lex.BareRenewalBounds.consent_blocked_joint
#print axioms Lex.BareRenewalBounds.consent_superior_free
