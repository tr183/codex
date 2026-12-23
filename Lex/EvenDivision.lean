import Lex.FiniteLots
import Lex.SmallTable
import Mathlib.GroupTheory.Perm.Basic

namespace Lex.EvenDivision

open Finset Contract FiniteLots

variable {k : ℕ} {P : Finset (Fin k) → ℝ} {σ : Fin k → ℝ} {H : ℝ → ℝ} {g g' : ℝ}

def Exchangeable (P : Finset (Fin k) → ℝ) : Prop := ∀ S T : Finset (Fin k), S.card = T.card → P S = P T

def bad (σ : Fin k → ℝ) (S : Finset (Fin k)) : ℝ := ∑ i ∈ S, σ i

def held (H : ℝ → ℝ) (g : ℝ) (σ : Fin k → ℝ) (S : Finset (Fin k)) : ℝ := g - H (bad σ S)

noncomputable def even (σ : Fin k → ℝ) : Fin k → ℝ := fun _ => (∑ i, σ i) / k

theorem bad_even (S : Finset (Fin k)) : bad (even σ) S = S.card * ((∑ i, σ i) / k) := by
  simp [bad, even]

theorem bad_nonneg (hσ : ∀ i, 0 ≤ σ i) (S : Finset (Fin k)) : 0 ≤ bad σ S := Finset.sum_nonneg fun i _ => hσ i

theorem even_nonneg (hσ : ∀ i, 0 ≤ σ i) (i : Fin k) : 0 ≤ even σ i :=
  div_nonneg (Finset.sum_nonneg fun i _ => hσ i) (Nat.cast_nonneg k)

theorem sum_perm_const (i j : Fin k) : ∑ e : Equiv.Perm (Fin k), σ (e i) = ∑ e : Equiv.Perm (Fin k), σ (e j) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun e : Equiv.Perm (Fin k) => σ (e i)]
  exact Finset.sum_congr rfl fun e _ => by simp

theorem sum_perm_bad (S : Finset (Fin k)) : ∑ e : Equiv.Perm (Fin k), bad σ (S.map e.toEmbedding) =
    Fintype.card (Equiv.Perm (Fin k)) * bad (even σ) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · simp [bad]
  have hk : (k : ℝ) ≠ 0 := by
    have : 0 < k := i₀.pos
    exact_mod_cast this.ne'
  have h1 : (k : ℝ) * ∑ e : Equiv.Perm (Fin k), σ (e i₀) = Fintype.card (Equiv.Perm (Fin k)) * ∑ i, σ i := by
    have a : ∑ i, ∑ e : Equiv.Perm (Fin k), σ (e i) = k * ∑ e : Equiv.Perm (Fin k), σ (e i₀) := by
      rw [Finset.sum_congr rfl fun i _ => sum_perm_const i i₀]; simp
    rw [← a, Finset.sum_comm, Finset.sum_congr rfl fun e _ => Equiv.sum_comp e σ]; simp
  have h2 : ∑ e : Equiv.Perm (Fin k), bad σ (S.map e.toEmbedding) = S.card * ∑ e : Equiv.Perm (Fin k), σ (e i₀) := by
    simp only [bad, Finset.sum_map, Equiv.coe_toEmbedding]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => sum_perm_const i i₀]; simp
  have h3 : (S.card : ℝ) * (k * ∑ e : Equiv.Perm (Fin k), σ (e i₀)) =
      S.card * (Fintype.card (Equiv.Perm (Fin k)) * ∑ i, σ i) := by rw [h1]
  rw [h2, bad_even]
  field_simp
  linarith

section Weak

variable (hP0 : ∀ S, 0 ≤ P S) (hP : Exchangeable P) (hσ : ∀ i, 0 ≤ σ i) (hc : ConvexOn ℝ (Set.Ici 0) H)
include hσ hc

omit hσ in
theorem concave_comp {φ : ℝ → ℝ} (hφ : Chooser φ) : ConcaveOn ℝ (Set.Ici 0) fun t => φ (g - H t) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hc.2 hx hy ha hb hab
  have h2 := hφ.2.2 (Set.mem_univ (g - H x)) (Set.mem_univ (g - H y)) ha hb hab
  refine h2.trans (hφ.1 ?_)
  simp only [smul_eq_mul] at h1 ⊢
  have : a * (g - H x) + b * (g - H y) = (a + b) * g - (a * H x + b * H y) := by ring
  rw [this, hab]; linarith

theorem sum_perm_le {φ : ℝ → ℝ} (hφ : Chooser φ) (S : Finset (Fin k)) :
    ∑ e : Equiv.Perm (Fin k), φ (held H g σ (S.map e.toEmbedding)) ≤
      Fintype.card (Equiv.Perm (Fin k)) * φ (held H g (even σ) S) := by
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin k)) := by exact_mod_cast Fintype.card_pos
  have := (concave_comp (g := g) hc hφ).le_map_sum (t := univ)
    (w := fun _ : Equiv.Perm (Fin k) => (1 : ℝ) / Fintype.card (Equiv.Perm (Fin k)))
    (p := fun e => bad σ (S.map e.toEmbedding)) (fun _ _ => by positivity)
    (by simp [hN.ne']) (fun e _ => Set.mem_Ici.2 (bad_nonneg hσ _))
  simp only [smul_eq_mul, ← Finset.mul_sum, sum_perm_bad] at this
  rw [one_div, inv_mul_le_iff₀ hN, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] at this
  exact this

omit hσ hc in
include hP in

theorem value_perm (φ : ℝ → ℝ) : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ∑ S, P S * φ (held H g σ S) =
    ∑ S, P S * ∑ e : Equiv.Perm (Fin k), φ (held H g σ (S.map e.toEmbedding)) := by
  have h : ∀ e : Equiv.Perm (Fin k), ∑ S, P S * φ (held H g σ S) =
      ∑ S, P S * φ (held H g σ (S.map e.toEmbedding)) := fun e => by
    rw [← Equiv.sum_comp e.finsetCongr]
    exact Finset.sum_congr rfl fun S _ => by
      rw [Equiv.finsetCongr_apply, hP _ S (Finset.card_map _)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.mul_sum, ← nsmul_eq_mul]
  rw [← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun e _ => h e

include hP0 hP

theorem even_weak : Weak univ P (held H g (even σ)) (held H g σ) := by
  intro φ hφ
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin k)) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  rw [value_perm hP, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  have := mul_le_mul_of_nonneg_left (sum_perm_le (g := g) hσ hc hφ S) (hP0 S)
  linarith

theorem even_weak_of_gain (hg : g ≤ g') : Weak univ P (held H g' (even σ)) (held H g σ) := fun φ hφ =>
  (even_weak hP0 hP hσ hc φ hφ).trans (Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (by unfold held; linarith)) (hP0 S))

theorem even_sup_iff : Sup univ P (held H g (even σ)) (held H g σ) ↔ ∃ S, 0 < P S ∧ H (bad σ S) ≠ H (bad (even σ) S) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact not_sup_of_same (fun S _ h0 => by
      unfold held; rw [hn S (lt_of_le_of_ne (hP0 S) h0.symm)]) h
  · rintro ⟨S, hS, hne⟩
    refine ⟨even_weak hP0 hP hσ hc, _, chooser_min (held H g (even σ) S), ?_⟩
    have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin k)) := by exact_mod_cast Fintype.card_pos
    refine lt_of_mul_lt_mul_left ?_ hN.le
    have hv := value_perm (H := H) (g := g) (σ := σ) hP fun x => min x (held H g (even σ) S)
    rw [hv, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun T _ => ?_) ⟨S, mem_univ _, ?_⟩
    · have := mul_le_mul_of_nonneg_left (sum_perm_le (g := g) hσ hc (chooser_min (held H g (even σ) S)) T) (hP0 T)
      linarith
    ·
      obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin k), held H g σ (S.map e.toEmbedding) < held H g (even σ) S := by
        by_contra hcon
        push Not at hcon
        have h1 := sum_perm_le (g := g) hσ hc chooser_id S
        simp only [id] at h1
        have h2 : ∑ e : Equiv.Perm (Fin k), held H g (even σ) S ≤
            ∑ e : Equiv.Perm (Fin k), held H g σ (S.map e.toEmbedding) := Finset.sum_le_sum fun e _ => hcon e
        have h3 : ∑ _e : Equiv.Perm (Fin k), held H g (even σ) S =
            Fintype.card (Equiv.Perm (Fin k)) * held H g (even σ) S := by simp
        have h4 := (Finset.sum_eq_sum_iff_of_le fun e _ => hcon e).1 (le_antisymm h2 (h3 ▸ h1)) 1 (mem_univ _)
        have h5 : S.map (1 : Equiv.Perm (Fin k)).toEmbedding = S := by
          ext x; rw [Finset.mem_map_equiv]; rfl
        rw [h5] at h4
        unfold held at h4
        exact hne (by linarith)
      have h1 : ∑ e : Equiv.Perm (Fin k), min (held H g σ (S.map e.toEmbedding)) (held H g (even σ) S) <
          ∑ _e : Equiv.Perm (Fin k), held H g (even σ) S :=
        Finset.sum_lt_sum (fun _ _ => min_le_right _ _) ⟨e, mem_univ _, (min_le_left _ _).trans_lt he⟩
      have h3 : ∑ _e : Equiv.Perm (Fin k), held H g (even σ) S =
          Fintype.card (Equiv.Perm (Fin k)) * held H g (even σ) S := by simp
      rw [h3] at h1
      have := mul_lt_mul_of_pos_left h1 hS
      rw [min_self]
      linarith

end Weak

theorem exchangeable_two_iff {P : Finset (Fin 2) → ℝ} :
    Exchangeable P ↔ P {0} + P {0, 1} = P {1} + P {0, 1} := by
  constructor
  · intro h; rw [h {0} {1} rfl]
  · intro h S T hST
    have h' : P {0} = P {1} := by linarith
    have key : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
    rcases key S with rfl | rfl | rfl | rfl <;> rcases key T with rfl | rfl | rfl | rfl <;>
      first | rfl | exact h' | exact h'.symm | (exact absurd hST (by decide))

section InContract

variable {W : World} {C : Contract W}

noncomputable def chanceOf (C : Contract W) (who : C.State → Finset (Fin k)) (S : Finset (Fin k)) : ℝ :=
  ∑ s ∈ C.states with who s = S, C.prob s

theorem chanceOf_nonneg (who : C.State → Finset (Fin k)) (S : Finset (Fin k)) : 0 ≤ chanceOf C who S :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

theorem lots {who : C.State → Finset (Fin k)} (b₀ : W.Being) {l l' : C.Law} {x y : Finset (Fin k) → ℝ}
    (h : ∀ s b, C.welfare l s b = x (who s)) (h' : ∀ s b, C.welfare l' s b = y (who s)) :
    OnLots C (C.welfare l) (C.welfare l') univ (chanceOf C who) x y := by
  obtain ⟨c, r, hh⟩ := OnLots.of_common (C := C) b₀ h h'
  have e : ∀ (z : Finset (Fin k) → ℝ) (φ : ℝ → ℝ), ∑ s ∈ C.states, C.prob s * φ (z (who s)) =
      ∑ S, chanceOf C who S * φ (z S) := fun z φ => by
    rw [← Finset.sum_fiberwise C.states who]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chanceOf
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
  exact ⟨c, r, hh.mono fun T hT => ⟨hT.1, fun φ => by rw [← e, ← e]; exact hT.2 φ⟩⟩

theorem even_superior_iff {who : C.State → Finset (Fin k)} (b₀ : W.Being) (hP : Exchangeable (chanceOf C who))
    (hσ : ∀ i, 0 ≤ σ i) (hc : ConvexOn ℝ (Set.Ici 0) H) {lE lU : C.Law}
    (h : ∀ s b, C.welfare lE s b = held H g (even σ) (who s)) (h' : ∀ s b, C.welfare lU s b = held H g σ (who s)) :
    C.Superior lE lU ↔ ∃ S, 0 < chanceOf C who S ∧ H (bad σ S) ≠ H (bad (even σ) S) :=
  (superior_iff (lots b₀ h h')).trans (even_sup_iff (chanceOf_nonneg who) hP hσ hc)

end InContract

namespace Example

open Checks.TwoOffices (world)

noncomputable def sh : Fin 3 → ℝ := ![1 / 2, 1 / 2, 2]

noncomputable def wE (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ := held (fun x => x ^ 2) 0 (if l then even sh else sh) {s}

noncomputable abbrev cE : Contract world := SmallTable.mk wE

def whoE (s : cE.State) : Finset (Fin 3) := {(s : Fin 3)}

theorem chance_eq (S : Finset (Fin 3)) : chanceOf cE whoE S = if S.card = 1 then 1 else 0 := by
  have h : ∀ S : Finset (Fin 3), ((Finset.univ : Finset (Fin 3)).filter fun s => ({s} : Finset (Fin 3)) = S).card =
      if S.card = 1 then 1 else 0 := by decide
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)) with ({s} : Finset (Fin 3)) = S, (1 : ℝ) = _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, h]
  split_ifs <;> simp

theorem even_superior : cE.Superior true false := by
  have hP : Exchangeable (chanceOf cE whoE) := fun S T h => by rw [chance_eq, chance_eq, h]
  have h1 : ∀ s b, cE.welfare true s b = held (fun x => x ^ 2) 0 (even sh) (whoE s) := fun _ _ => rfl
  have h2 : ∀ s b, cE.welfare false s b = held (fun x => x ^ 2) 0 sh (whoE s) := fun _ _ => rfl
  have h3 : ∀ i, 0 ≤ sh i := fun i => by fin_cases i <;> simp [sh]
  refine (even_superior_iff (0 : Fin 5) hP h3 (convexOn_pow 2) h1 h2).2 ⟨{0}, ?_, ?_⟩
  · rw [chance_eq]; simp
  · simp [bad, even, sh, Fin.sum_univ_three]; norm_num

noncomputable def Pc (S : Finset (Fin 3)) : ℝ := if S = {0, 1} then 1 / 2 else if S = {2} then 1 / 2 else 0

noncomputable def qh : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

theorem uneven_beats_even : ¬ Exchangeable Pc ∧
    Sup univ Pc (held (fun x => x ^ 2) 0 qh) (held (fun x => x ^ 2) 0 (even qh)) := by
  have hne : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have p1 : Pc {0, 1} = 1 / 2 := by simp [Pc]
  have p2 : Pc {2} = 1 / 2 := by simp [Pc, hne]
  have hs : ∀ f : Finset (Fin 3) → ℝ, ∑ S, Pc S * f S = 1 / 2 * f {0, 1} + 1 / 2 * f {2} := by
    intro f
    rw [← Finset.sum_subset (Finset.subset_univ {({0, 1} : Finset (Fin 3)), {2}}) fun S _ hS => by
      have a : S ≠ {0, 1} := fun e => hS (by rw [e]; simp)
      have b : S ≠ {2} := fun e => hS (by rw [e]; simp)
      simp [Pc, a, b], Finset.sum_pair hne.symm, p1, p2]
  have b1 : bad qh {0, 1} = 1 / 2 := by simp [bad, qh]; norm_num
  have b2 : bad qh {2} = 1 / 2 := by simp [bad, qh]
  have e0 : ∀ i, even qh i = 1 / 3 := fun i => by simp [even, qh, Fin.sum_univ_three]; norm_num
  have b3 : bad (even qh) {0, 1} = 2 / 3 := by simp [bad, e0]; norm_num
  have b4 : bad (even qh) {2} = 1 / 3 := by simp [bad, e0]
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h {0} {2} rfl
    have h2 : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have h3 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
    rw [p2] at h1; simp [Pc, h2, h3] at h1
  have key : ∀ φ : ℝ → ℝ, Chooser φ → 1 / 2 * φ (-(2 / 3) ^ 2) + 1 / 2 * φ (-(1 / 3) ^ 2) ≤ φ (-(5 / 18)) := fun φ hφ => by
    have := hφ.2.2 (Set.mem_univ (-(2 / 3 : ℝ) ^ 2)) (Set.mem_univ (-(1 / 3 : ℝ) ^ 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · intro φ hφ
    rw [hs fun S => φ (held (fun x => x ^ 2) 0 (even qh) S), hs fun S => φ (held (fun x => x ^ 2) 0 qh S)]
    simp only [held, b1, b2, b3, b4, zero_sub]
    have h1 := key φ hφ
    have h2 : φ (-(5 / 18)) ≤ φ (-(1 / 2) ^ 2) := hφ.1 (by norm_num)
    linarith
  · refine ⟨id, chooser_id, ?_⟩
    rw [hs fun S => id (held (fun x => x ^ 2) 0 (even qh) S), hs fun S => id (held (fun x => x ^ 2) 0 qh S)]
    simp only [held, b1, b2, b3, b4, zero_sub, id]
    norm_num

end Example

end Lex.EvenDivision
