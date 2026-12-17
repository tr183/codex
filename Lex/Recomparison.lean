import Mathlib

namespace Lex.Recomparison

open Finset

def Chooser (u : ℝ → ℝ) : Prop := Monotone u ∧ ConcaveOn ℝ Set.univ u

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_cap (c : ℝ) : Chooser (fun x => min x c) := by
  refine ⟨fun a b h => min_le_min h le_rfl, ?_⟩
  have h := (concaveOn_id (𝕜 := ℝ) convex_univ).inf (concaveOn_const (𝕜 := ℝ) c convex_univ)
  exact h

section General

variable {M P : Type*} [Fintype M] [Fintype P]

def val (s : P → ℝ) (u : ℝ → ℝ) (v : P → ℝ) : ℝ := ∑ p, s p * u (v p)

def Superior (s : P → ℝ) (v t : M → P → ℝ) : Prop :=
  (∀ m u, Chooser u → val s u (t m) ≤ val s u (v m)) ∧ ∃ m u, Chooser u ∧ val s u (t m) < val s u (v m)

def IsLot {α : Type*} [Fintype α] (w : α → ℝ) : Prop := (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

def mix {α : Type*} [Fintype α] (w : α → ℝ) (o : α → M → P → ℝ) : M → P → ℝ :=
  fun m p => ∑ a, w a * o a m p

theorem val_mono {s : P → ℝ} (hs : ∀ p, 0 ≤ s p) {u : ℝ → ℝ} (hu : Monotone u) {v w : P → ℝ}
    (h : ∀ p, v p ≤ w p) : val s u v ≤ val s u w :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hu (h p)) (hs p)

omit [Fintype M] in

theorem superior_mono {s : P → ℝ} (hs : ∀ p, 0 ≤ s p) {v v' t : M → P → ℝ}
    (h : ∀ m p, v m p ≤ v' m p) (hv : Superior s v t) : Superior s v' t := by
  obtain ⟨hw, m, u, hu, hlt⟩ := hv
  exact ⟨fun m u hu => (hw m u hu).trans (val_mono hs hu.1 (h m)),
    m, u, hu, hlt.trans_le (val_mono hs hu.1 (h m))⟩

omit [Fintype M] in

theorem omit_safe {β γ : Type*} [Fintype β] [Fintype γ] {s : P → ℝ} (hs : ∀ p, 0 ≤ s p)
    (X : M → P → ℝ) (Y : β → M → P → ℝ) (E : γ → M → P → ℝ) (lam : β → ℝ) (hlam : IsLot lam)
    (hcov : ∀ m p, X m p ≤ mix lam Y m p) (T : M → P → ℝ)
    (w : Option (β ⊕ γ) → ℝ) (hw : IsLot w)
    (hsup : Superior s (mix w (fun a => Option.elim a X (Sum.elim Y E))) T) :
    ∃ w' : β ⊕ γ → ℝ, IsLot w' ∧ Superior s (mix w' (Sum.elim Y E)) T := by
  refine ⟨fun a => Sum.elim (fun j => w (some (Sum.inl j)) + w none * lam j) (fun e => w (some (Sum.inr e))) a,
    ⟨?_, ?_⟩, superior_mono hs ?_ hsup⟩
  · rintro (j | e)
    · exact add_nonneg (hw.1 _) (mul_nonneg (hw.1 _) (hlam.1 j))
    · exact hw.1 _
  · have h1 := hw.2
    rw [Fintype.sum_option, Fintype.sum_sum_type] at h1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← Finset.mul_sum, hlam.2]
    linarith
  · intro m p
    simp only [mix, Fintype.sum_option, Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr]
    have hx := mul_le_mul_of_nonneg_left (hcov m p) (hw.1 none)
    simp only [mix, Finset.mul_sum] at hx
    have : ∑ j, (w (some (Sum.inl j)) + w none * lam j) * Y j m p
        = ∑ j, w (some (Sum.inl j)) * Y j m p + ∑ j, w none * (lam j * Y j m p) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    linarith

omit [Fintype M] in

theorem strict_cover_beats {β : Type*} [Fintype β] {s : P → ℝ} (hs : ∀ p, 0 < s p)
    (X : M → P → ℝ) (Y : β → M → P → ℝ) (lam : β → ℝ)
    (hcov : ∀ m p, X m p ≤ mix lam Y m p) (m0 : M) (p0 : P) (hstrict : X m0 p0 < mix lam Y m0 p0)
    (w : Option β → ℝ) (hpos : 0 < w none) :
    Superior s (mix (fun j => w (some j) + w none * lam j) Y) (mix w (fun a => Option.elim a X Y)) := by
  have key : ∀ m p, mix w (fun a => Option.elim a X Y) m p + w none * (mix lam Y m p - X m p)
      = mix (fun j => w (some j) + w none * lam j) Y m p := by
    intro m p
    simp only [mix, Fintype.sum_option, Option.elim, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum,
      mul_assoc]
    ring
  have hle : ∀ m p, mix w (fun a => Option.elim a X Y) m p ≤ mix (fun j => w (some j) + w none * lam j) Y m p := by
    intro m p; rw [← key]; nlinarith [hcov m p, hpos]
  refine ⟨fun m u hu => val_mono (fun p => (hs p).le) hu.1 (hle m), m0, id, chooser_id, ?_⟩
  apply Finset.sum_lt_sum
  · intro p _; exact mul_le_mul_of_nonneg_left (hle m0 p) (hs p).le
  · refine ⟨p0, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (hs p0)⟩
    simp only [id]
    rw [← key]
    have := mul_pos hpos (sub_pos.2 hstrict)
    linarith

theorem cap_forces {s : P → ℝ} (hs : ∀ p, 0 < s p) (τ : ℝ) (v : P → ℝ)
    (h : val s (fun x => min x τ) (fun _ => τ) ≤ val s (fun x => min x τ) v) : ∀ p, τ ≤ v p := by
  by_contra hne
  push Not at hne
  obtain ⟨p0, hp0⟩ := hne
  have : val s (fun x => min x τ) v < val s (fun x => min x τ) (fun _ => τ) := by
    apply Finset.sum_lt_sum
    · intro p _; exact mul_le_mul_of_nonneg_left (by simp) (hs p).le
    · exact ⟨p0, Finset.mem_univ _, mul_lt_mul_of_pos_left (by simp [hp0]) (hs p0)⟩
  linarith

omit [Fintype M] [Fintype P] in

theorem mix_single {β : Type*} [Fintype β] [DecidableEq β] (Y : β → M → P → ℝ) (j : β) :
    mix (fun a => if a = j then (1 : ℝ) else 0) Y = Y j := by
  funext m p; simp [mix]

theorem phi_mix {α : Type*} [Fintype α] (c : M → P → ℝ) (w : α → ℝ) (o : α → M → P → ℝ) :
    ∑ m, ∑ p, mix w o m p * c m p = ∑ a, w a * ∑ m, ∑ p, o a m p * c m p := by
  calc ∑ m, ∑ p, mix w o m p * c m p = ∑ m, ∑ p, ∑ a, w a * (o a m p * c m p) := by
        simp only [mix, Finset.sum_mul, mul_assoc]
    _ = ∑ m, ∑ a, ∑ p, w a * (o a m p * c m p) := Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ a, ∑ m, ∑ p, w a * (o a m p * c m p) := Finset.sum_comm
    _ = ∑ a, w a * ∑ m, ∑ p, o a m p * c m p := by simp only [Finset.mul_sum]

theorem omit_unsafe {β : Type*} [Fintype β] [Nonempty β] [Nonempty M] [Nonempty P] {s : P → ℝ}
    (hs : ∀ p, 0 < s p) (X : M → P → ℝ) (Y : β → M → P → ℝ)
    (hno : ¬ ∃ lam : β → ℝ, IsLot lam ∧ ∀ m p, X m p ≤ mix lam Y m p) :
    ∃ T Z : M → P → ℝ,
      Superior s (mix (fun a : Option (Option β) => Option.elim a (1 / 2 : ℝ) (fun b => Option.elim b (1 / 2 : ℝ) fun _ => 0))
        (fun a => Option.elim a X (fun b => Option.elim b Z Y))) T ∧
      ∀ w : Option β → ℝ, IsLot w → ¬ Superior s (mix w (fun a => Option.elim a Z Y)) T := by
  classical

  set S : Set (β → ℝ) := {l | (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1} with hS
  set K : Set (M → P → ℝ) := (fun l => mix l Y) '' S with hK
  set C : Set (M → P → ℝ) := {v | ∀ m p, X m p ≤ v m p} with hC
  have hScl : IsClosed S := by
    have h1 : IsClosed {l : β → ℝ | ∀ j, 0 ≤ l j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {l : β → ℝ | ∑ j, l j = 1} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  have hScpt : IsCompact S := by
    refine (isCompact_Icc (a := (0 : β → ℝ)) (b := 1)).of_isClosed_subset hScl ?_
    intro l hl
    refine ⟨fun j => hl.1 j, fun j => ?_⟩
    have := Finset.single_le_sum (f := l) (fun i _ => hl.1 i) (Finset.mem_univ j)
    simpa [hl.2] using this
  have hcont : Continuous (fun l : β → ℝ => mix l Y) :=
    continuous_pi fun m => continuous_pi fun p =>
      continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
  have hKcpt : IsCompact K := hScpt.image hcont
  have hKconv : Convex ℝ K := by
    have hSconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun j => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2,
          hy.2]
        linarith
    refine hSconv.is_linear_image ⟨fun x y => ?_, fun c x => ?_⟩
    · funext m p; simp [mix, add_mul, Finset.sum_add_distrib]
    · funext m p; simp [mix, Finset.mul_sum, mul_assoc]
  have hCconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab m p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx m p) ha
    have h2 := mul_le_mul_of_nonneg_left (hy m p) hb
    have h3 : X m p = a * X m p + b * X m p := by rw [← add_mul, hab, one_mul]
    linarith
  have hCcl : IsClosed C := by
    simp only [hC, Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun p =>
      isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply m))
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro v ⟨l, hl, rfl⟩ hv
    exact hno ⟨l, hl, hv⟩
  obtain ⟨f, u, u', hfK, huu, hfC⟩ := geometric_hahn_banach_compact_closed hKconv hKcpt hCconv hCcl hdisj

  let δ : M → P → M → P → ℝ := fun m p m' p' => if m' = m ∧ p' = p then 1 else 0
  let c : M → P → ℝ := fun m p => f (δ m p)
  have hrep : ∀ v : M → P → ℝ, f v = ∑ m, ∑ p, v m p * c m p := by
    intro v
    have hv : v = ∑ m, ∑ p, v m p • δ m p := by
      funext m' p'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, δ]
      rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single p']
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb
        apply Finset.sum_eq_zero; intro p _; simp [Ne.symm hb]
      · simp
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, c]
  have hXC : X ∈ C := fun m p => le_rfl
  have hc : ∀ m p, 0 ≤ c m p := by
    intro m p
    by_contra hneg
    push Not at hneg
    set t := (f X - u' + 1) / (-c m p) with ht
    have htpos : 0 ≤ t := div_nonneg (by linarith [hfC X hXC]) (by linarith)
    have hmem : X + t • δ m p ∈ C := by
      intro m' p'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]
      split_ifs <;> nlinarith
    have h1 := hfC _ hmem
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : t * (-c m p) = f X - u' + 1 := by
      rw [ht]; exact div_mul_cancel₀ _ (neg_pos.2 hneg).ne'
    have : t * c m p = -(f X - u' + 1) := by linarith [h2, show t * (-c m p) = -(t * c m p) by ring]
    change u' < f X + t * c m p at h1
    linarith

  have hY : ∀ j, f (Y j) < u := by
    intro j
    have hmem : Y j ∈ K := by
      refine ⟨fun a => if a = j then 1 else 0, ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩, ?_⟩
      exact mix_single Y j
    exact hfK _ hmem
  have hX : u' < f X := hfC X hXC
  set W : ℝ := ∑ m, ∑ p, c m p with hW
  have hWpos : 0 < W := by
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun p _ => hc m p
    rcases hW0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ m p, c m p = 0 := by
        intro m p
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg fun p _ => hc m p)).1
          h.symm m (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hc m p)).1 h1 p (Finset.mem_univ _)
      have hf0 : ∀ v, f v = 0 := fun v => by rw [hrep]; simp [hz]
      obtain ⟨j⟩ := ‹Nonempty β›
      have := hY j; rw [hf0] at this; have := hX; rw [hf0] at this; linarith
  set g : ℝ := f X - u with hg
  have hgpos : 0 < g := by linarith
  set d : ℝ := g / W with hd
  have hdpos : 0 < d := div_pos hgpos hWpos
  have hdW : d * W = g := by rw [hd]; field_simp
  set τ : ℝ := f X / W - d with hτ
  have hτW : τ * W = f X - g := by
    rw [hτ, sub_mul, hdW]; field_simp
  let T : M → P → ℝ := fun _ _ => τ
  let Z : M → P → ℝ := fun m p => 2 * τ + d / 2 - X m p
  have hfT : f T = u := by
    rw [hrep]; simp only [T, ← Finset.mul_sum]; rw [← hW, hτW, hg]; ring
  have hfZ : f Z = u - g / 2 := by
    rw [hrep]
    have : ∑ m, ∑ p, Z m p * c m p = (2 * τ + d / 2) * W - ∑ m, ∑ p, X m p * c m p := by
      simp only [Z, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hW]
    rw [this, ← hrep X, add_mul]
    have e1 : 2 * τ * W = 2 * (f X - g) := by rw [mul_assoc, hτW]
    have e2 : d / 2 * W = g / 2 := by rw [div_mul_eq_mul_div, hdW]
    rw [e1, e2, hg]; ring
  refine ⟨T, Z, ?_, ?_⟩
  ·
    have hval : ∀ m p, mix (fun a : Option (Option β) => Option.elim a (1 / 2 : ℝ) (fun b => Option.elim b (1 / 2 : ℝ) fun _ => 0))
        (fun a => Option.elim a X (fun b => Option.elim b Z Y)) m p = τ + d / 4 := by
      intro m p
      simp only [mix, Fintype.sum_option, Option.elim, Z]
      simp
      ring
    have hle : ∀ m p, T m p ≤ mix (fun a : Option (Option β) => Option.elim a (1 / 2 : ℝ) (fun b => Option.elim b (1 / 2 : ℝ) fun _ => 0))
        (fun a => Option.elim a X (fun b => Option.elim b Z Y)) m p := by
      intro m p; rw [hval]; simp only [T]; linarith
    obtain ⟨m0⟩ := ‹Nonempty M›
    refine ⟨fun m u hu => val_mono (fun p => (hs p).le) hu.1 (hle m), m0, id, chooser_id, ?_⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro p _
    refine mul_lt_mul_of_pos_left ?_ (hs p)
    simp only [id, hval, T]; linarith
  ·
    intro w hw hsup
    have hge : ∀ m p, τ ≤ mix w (fun a => Option.elim a Z Y) m p :=
      fun m => cap_forces hs τ _ (hsup.1 m _ (chooser_cap τ))
    have h1 : u ≤ f (mix w (fun a => Option.elim a Z Y)) := by
      rw [← hfT, hrep, hrep]
      exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (hge m p) (hc m p)
    have hlin : f (mix w (fun a => Option.elim a Z Y)) = ∑ a, w a * f (Option.elim a Z Y) := by
      rw [hrep, phi_mix]
      exact Finset.sum_congr rfl fun a _ => by rw [hrep]
    have hlt : ∀ a, f (Option.elim a Z Y) < u := by
      rintro (_ | j)
      · show f Z < u; rw [hfZ]; linarith
      · exact hY j
    have hpos : ∃ a, 0 < w a := by
      by_contra hne
      push Not at hne
      have : ∑ a, w a ≤ 0 := Finset.sum_nonpos fun a _ => hne a
      linarith [hw.2]
    obtain ⟨a0, ha0⟩ := hpos
    have h2 : ∑ a, w a * f (Option.elim a Z Y) < ∑ a, w a * u := by
      apply Finset.sum_lt_sum
      · intro a _; exact mul_le_mul_of_nonneg_left (hlt a).le (hw.1 a)
      · exact ⟨a0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt a0) ha0⟩
    rw [← Finset.sum_mul, hw.2, one_mul] at h2
    linarith

end General

def one2 : Fin 2 → ℝ := fun _ => 1

theorem val2 (u : ℝ → ℝ) (x y : ℝ) : val one2 u ![x, y] = u x + u y := by
  simp [val, one2, Fin.sum_univ_two]

section ThreeLaws

def R3 : Unit → Fin 2 → ℝ := fun _ => ![2, 4]

def lot3 (r a b : ℝ) : Unit → Fin 2 → ℝ := fun _ => ![2 * r + 4 * a + b, 4 * r + a + 7 * b]

theorem lot3_ref : lot3 1 0 0 = R3 := by funext _ i; fin_cases i <;> simp [lot3, R3]

theorem ref_beats_A : Superior one2 R3 (lot3 0 1 0) := by
  refine ⟨fun _ u hu => ?_, (), id, chooser_id, ?_⟩
  · simp only [lot3, R3, val2]
    have h1 := hu.1 (show (2 * 0 + 0 + 7 * 0 + 1 : ℝ) ≤ 2 by norm_num)
    norm_num at h1 ⊢; linarith
  · simp only [lot3, R3, val2, id]; norm_num

theorem B_not_beats : ¬ Superior one2 (lot3 0 0 1) R3 := by
  rintro ⟨hw, -⟩
  have h := hw () _ (chooser_cap 2)
  simp only [lot3, R3, val2] at h
  norm_num at h

theorem half_superior : Superior one2 (lot3 0 (1 / 2) (1 / 2)) R3 := by
  refine ⟨fun _ u hu => ?_, (), id, chooser_id, ?_⟩
  · simp only [lot3, R3, val2]
    have h1 := hu.1 (show (2 : ℝ) ≤ 2 * 0 + 4 * (1 / 2) + 1 / 2 by norm_num)
    have h2 : (4 : ℝ) = 4 * 0 + 1 / 2 + 7 * (1 / 2) := by norm_num
    rw [← h2]; linarith
  · simp only [lot3, R3, val2, id]; norm_num

theorem defeat_uses_both {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : r + a + b = 1)
    (h : Superior one2 (lot3 r a b) R3) : 0 < a ∧ 0 < b := by
  obtain ⟨hw, _, u, hu, hlt⟩ := h
  have k2 := hw () _ (chooser_cap 2)
  have k4 := hw () _ (chooser_cap 4)
  simp only [lot3, R3, val2] at k2 k4
  have e1 : min (2 : ℝ) 2 = 2 := min_self _
  have e2 : min (4 : ℝ) 2 = 2 := min_eq_right (by norm_num)
  have e3 : min (2 : ℝ) 4 = 2 := min_eq_left (by norm_num)
  have e4 : min (4 : ℝ) 4 = 4 := min_self _
  rw [e1, e2] at k2; rw [e3, e4] at k4
  have m1 := min_le_left (2 * r + 4 * a + b) 2
  have m2 := min_le_right (4 * r + a + 7 * b) 2
  have m3 := min_le_left (2 * r + 4 * a + b) 4
  have m4 := min_le_left (4 * r + a + 7 * b) 4
  have hsame : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    have : r = 1 := by linarith
    subst this
    rw [lot3_ref] at hlt
    exact lt_irrefl _ hlt
  constructor
  · rcases ha.lt_or_eq with ha' | ha'
    · exact ha'
    · subst ha'
      exfalso; apply hsame; refine ⟨rfl, ?_⟩; linarith
  · rcases hb.lt_or_eq with hb' | hb'
    · exact hb'
    · subst hb'
      exfalso; apply hsame; refine ⟨?_, rfl⟩; linarith

def meets3 (r a b ℓ : ℝ) : Prop := (0 < r → ℓ ≤ 2) ∧ (0 < a → ℓ ≤ 1) ∧ (0 < b → ℓ ≤ 1)

theorem sustainable_two {r a b ℓ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h1 : r + a + b = 1)
    (h : meets3 r a b ℓ) : ℓ ≤ 2 := by
  rcases hr.lt_or_eq with hr' | hr'
  · exact h.1 hr'
  rcases ha.lt_or_eq with ha' | ha'
  · linarith [h.2.1 ha']
  have hb' : 0 < b := by linarith
  linarith [h.2.2 hb']

theorem reference_meets : meets3 1 0 0 2 := ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

theorem floor_only_reference {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : meets3 r a b 2) : a = 0 ∧ b = 0 := by
  constructor
  · rcases ha.lt_or_eq with ha' | ha'
    · have := h.2.1 ha'; norm_num at this
    · exact ha'.symm
  · rcases hb.lt_or_eq with hb' | hb'
    · have := h.2.2 hb'; norm_num at this
    · exact hb'.symm

theorem no_unbeaten_floor {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : r + a + b = 1) (h : meets3 r a b 2) :
    Superior one2 (lot3 0 (1 / 2) (1 / 2)) (lot3 r a b) := by
  obtain ⟨rfl, rfl⟩ := floor_only_reference ha hb h
  have : r = 1 := by linarith
  subst this
  rw [lot3_ref]; exact half_superior

theorem ref_unbeaten_before {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h1 : r + a = 1) :
    ¬ Superior one2 (lot3 r a 0) R3 := fun h =>
  lt_irrefl _ (defeat_uses_both hr ha le_rfl (by linarith) h).2

end ThreeLaws

section TwoModels

noncomputable def lotI (r a b c : ℝ) : Fin 2 → ℝ :=
  ![2 * r + 5 / 2 * a + 3 / 2 * b, 4 * r + 5 / 2 * a + (13 / 2 - c) * b]

noncomputable def lotII (r a b c : ℝ) : Fin 2 → ℝ :=
  ![2 * r + 9 / 4 * a + 7 / 4 * b, 4 * r + 9 / 4 * a + (23 / 4 - c) * b]

noncomputable def lotM (r a b c : ℝ) : Fin 2 → Fin 2 → ℝ := ![lotI r a b c, lotII r a b c]

def RM : Fin 2 → Fin 2 → ℝ := fun _ => ![2, 4]

theorem lotM_ref (c : ℝ) : lotM 1 0 0 c = RM := by
  funext m i; fin_cases m <;> fin_cases i <;> simp [lotM, lotI, lotII, RM]

theorem half_superior_models : Superior one2 (lotM 0 (1 / 2) (1 / 2) 0) RM := by
  have eI : lotI 0 (1 / 2) (1 / 2) 0 = ![2, 9 / 2] := by
    funext i; fin_cases i <;> simp [lotI] <;> norm_num
  have eII : lotII 0 (1 / 2) (1 / 2) 0 = ![2, 4] := by
    funext i; fin_cases i <;> simp [lotII] <;> norm_num
  refine ⟨fun m => ?_, 0, id, chooser_id, ?_⟩
  · fin_cases m
    · intro u hu
      change val one2 u ![2, 4] ≤ val one2 u (lotI 0 (1 / 2) (1 / 2) 0)
      rw [eI, val2, val2]
      have := hu.1 (show (4 : ℝ) ≤ 9 / 2 by norm_num)
      linarith
    · intro u hu
      change val one2 u ![2, 4] ≤ val one2 u (lotII 0 (1 / 2) (1 / 2) 0)
      rw [eII]
  · change val one2 id ![2, 4] < val one2 id (lotI 0 (1 / 2) (1 / 2) 0)
    rw [eI, val2, val2]; simp only [id]; norm_num

theorem charged_unbeaten {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : r + a + b = 1) :
    ¬ Superior one2 (lotM r a b (1 / 2)) RM := by
  rintro ⟨hw, m, u, hu, hlt⟩
  have k2 := hw 1 _ (chooser_cap 2)
  have kid := hw 1 _ chooser_id
  change val one2 _ ![2, 4] ≤ val one2 _ (lotII r a b (1 / 2)) at k2 kid
  simp only [lotII, val2, id] at k2 kid
  have e1 : min (2 : ℝ) 2 = 2 := min_self _
  have e2 : min (4 : ℝ) 2 = 2 := min_eq_right (by norm_num)
  rw [e1, e2] at k2
  have m1 := min_le_left (2 * r + 9 / 4 * a + 7 / 4 * b) 2
  have m2 := min_le_right (4 * r + 9 / 4 * a + (23 / 4 - 1 / 2) * b) 2
  have hba : b ≤ a := by linarith
  have hab : 3 / 2 * a ≤ b := by linarith
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  subst ha0; subst hb0
  have : r = 1 := by linarith
  subst this
  rw [lotM_ref] at hlt
  exact lt_irrefl _ hlt

end TwoModels

section ExactCover

noncomputable def lot4 (y1 y2 x z : ℝ) : Unit → Fin 2 → ℝ :=
  fun _ => ![5 * y1 + y2 + 5 / 2 * x + 7 / 2 * z, y1 + 5 * y2 + 7 / 2 * x + 5 / 2 * z]

theorem cover_exact : lot4 (3 / 8) (5 / 8) 0 0 = lot4 0 0 1 0 := by
  funext _ i; fin_cases i <;> simp [lot4] <;> norm_num

theorem even_beats (v : Fin 2 → ℝ) (hsum : v 0 + v 1 = 6) (hne : ¬ (v 0 = 3 ∧ v 1 = 3)) :
    Superior one2 (fun _ : Unit => ![3, 3]) (fun _ => v) := by
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  refine ⟨fun _ u hu => ?_, (), _, chooser_cap 3, ?_⟩
  · rw [hv, val2, val2]
    have := hu.2.2 (Set.mem_univ (v 0)) (Set.mem_univ (v 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have h3 : 1 / 2 * v 0 + 1 / 2 * v 1 = 3 := by linarith
    rw [h3] at this; linarith
  · rw [hv, val2, val2]
    have e : min (3 : ℝ) 3 = 3 := min_self _
    rw [e]
    by_cases h0 : v 0 < 3
    · have := min_le_right (v 1) 3; rw [min_eq_left h0.le]; linarith
    · have h1 : v 1 < 3 := by
        rcases (not_lt.1 h0).lt_or_eq with h | h
        · linarith
        · exact absurd ⟨h.symm, by linarith⟩ hne
      have := min_le_right (v 0) 3; rw [min_eq_left h1.le]; linarith

theorem even_unbeaten (v : Fin 2 → ℝ) (hsum : v 0 + v 1 = 6) :
    ¬ Superior one2 (fun _ : Unit => v) (fun _ => ![3, 3]) := by
  rintro ⟨hw, _, u, hu, hlt⟩
  have hge := cap_forces (s := one2) (fun _ => one_pos) 3 v (by
    have := hw () _ (chooser_cap 3)
    have hv3 : (![3, 3] : Fin 2 → ℝ) = fun _ => 3 := by funext i; fin_cases i <;> rfl
    rwa [hv3] at this)
  have h0 : v 0 = 3 := by linarith [hge 0, hge 1]
  have h1 : v 1 = 3 := by linarith [hge 0, hge 1]
  have hv : v = ![3, 3] := by funext i; fin_cases i <;> simp [h0, h1]
  subst hv
  exact lt_irrefl _ hlt

def meets4 (y1 y2 x z ℓ : ℝ) : Prop :=
  (0 < y1 → ℓ ≤ 1) ∧ (0 < y2 → ℓ ≤ 1) ∧ (0 < x → ℓ ≤ 5 / 2) ∧ (0 < z → ℓ ≤ 5 / 2)

theorem exact_cover_floor :
    lot4 0 0 (1 / 2) (1 / 2) () = ![3, 3] ∧ meets4 0 0 (1 / 2) (1 / 2) (5 / 2) ∧
    (∀ y1 y2 x z : ℝ, 0 ≤ y1 → 0 ≤ y2 → 0 ≤ x → 0 ≤ z → y1 + y2 + x + z = 1 → ∀ ℓ, meets4 y1 y2 x z ℓ → ℓ ≤ 5 / 2) ∧
    (∀ y1 y2 z : ℝ, 0 ≤ y1 → 0 ≤ y2 → 0 ≤ z → y1 + y2 + z = 1 → lot4 y1 y2 0 z () = ![3, 3] →
      ¬ meets4 y1 y2 0 z (5 / 2)) := by
  refine ⟨?_, ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => le_rfl,
    fun _ => le_rfl⟩, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [lot4] <;> norm_num
  · intro y1 y2 x z h1 h2 h3 h4 hs ℓ hm
    rcases h1.lt_or_eq with h | h
    · linarith [hm.1 h]
    rcases h2.lt_or_eq with h' | h'
    · linarith [hm.2.1 h']
    rcases h3.lt_or_eq with h'' | h''
    · exact hm.2.2.1 h''
    · exact hm.2.2.2 (by linarith)
  · intro y1 y2 z h1 h2 h3 hs hv hm
    have e1 : y1 = 0 := by
      rcases h1.lt_or_eq with h | h
      · have := hm.1 h; norm_num at this
      · exact h.symm
    have e2 : y2 = 0 := by
      rcases h2.lt_or_eq with h | h
      · have := hm.2.1 h; norm_num at this
      · exact h.symm
    subst e1; subst e2
    have hz : z = 1 := by linarith
    subst hz
    have := congrFun hv 0
    simp [lot4] at this
    norm_num at this

theorem lot4_sum (y1 y2 x z : ℝ) (hs : y1 + y2 + x + z = 1) : lot4 y1 y2 x z () 0 + lot4 y1 y2 x z () 1 = 6 := by
  simp [lot4]; linarith

end ExactCover

section Concessions

theorem rival_holder : (6 / 43 : ℝ) * (67 / 12) + 6 / 43 * 4 + 31 / 43 * (587 / 124) = 19 / 4 := by norm_num

theorem rival_bills : (1 + 1 / 8 + 3 / 2 * (67 / 12) : ℝ) + (1 + 3 / 2 * 4) = 33 / 2 ∧
    2 * (1 + 3 / 2 * (587 / 124) : ℝ) ≤ 33 / 2 := by norm_num

theorem rival_indifferent :
    (1 / 4 + 19 / 4 / 2 : ℝ) =
      1 + 1 / 2 * (6 / 43 * (2 / 2 + 2 / 4 + 67 / 12 / 4) + 6 / 43 * (2 / 2 + 4 / 2) + 31 / 43 * (2 / 2 + 587 / 124 / 2)) := by
  norm_num

theorem rival_payer_low : (41 / 4 : ℝ) - 1 - 3 / 2 * (67 / 12) - 1 / 8 = 3 / 4 := by norm_num

theorem rival_gain :
    (1 / 16 - 2 / 11 / 16 : ℝ) = 9 / 176 ∧ (1 / 16 - 6 / 43 / 16 : ℝ) = 37 / 688 ∧
    (37 / 688 - 9 / 176 : ℝ) = 5 / 1892 ∧ (5 / 1892 : ℝ) / (1 / 2992) = 340 / 43 := by norm_num

theorem rate_reserved {h : ℝ} (hh : h < 5 / 31) : (20 - 72 * h) / 65 < (12 - 48 * h) / 33 := by
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith

theorem rate_reserved_end : (20 - 72 * (5 / 31) : ℝ) / 65 = 4 / 31 ∧ (12 - 48 * (5 / 31) : ℝ) / 33 = 4 / 31 := by
  norm_num

theorem rate_timely {p : ℝ} (hp : 0 < p) : (20 - 72 * (5 / 31) - 10 * p) / 65 < 4 / 31 := by
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith

theorem rate_threshold (p : ℝ) : (20 - 72 * (20 / 123) - 10 * p) / 65 ≤ 4 / 41 ↔ 8 / 41 ≤ p := by
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; constructor <;> intro h <;> linarith

theorem service_prices :
    ((45 / 2 : ℝ) - 89 / 4) / 4 = 1 / 16 ∧ (1 / 16 - 37 / 688 : ℝ) = 3 / 344 ∧
    (1 / 8 - (37 / 984 + 20 / 123 / 2) : ℝ) = 1 / 164 ∧ (1 / 16 - 1 / 128 - 37 / 688 : ℝ) = 5 / 5504 ∧
    ((1 / 8 + 1 / 4) / (20 / 123 + 1 / 4) : ℝ) = 369 / 406 ∧
    (369 / 406 * (37 / 984) + 37 / 406 * (1 / 4 - 1 / 128) - (1 / 16 - 1 / 128) : ℝ) = 81 / 51968 := by
  norm_num

end Concessions

end Lex.Recomparison
