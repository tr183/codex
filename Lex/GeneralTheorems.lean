import Lex.Axioms

open Finset Filter

namespace Lex
namespace General

open Contract

section Scaled

variable {W : World} {C : Contract W}

theorem eventually_le_iff_of_scaled {l l' : C.Law} {φ : ℝ → ℝ} {κ : ℕ → ℝ} {a b : ℝ}
    (hκ : ∀ᶠ T in atTop, 0 < κ T) (hD : ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = κ T * (a - b)) :
    (∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l) ↔ b ≤ a := by
  constructor
  · intro h
    obtain ⟨T, h1, h2, h3⟩ := (h.and (hκ.and hD)).exists
    by_contra hn
    have := mul_neg_of_pos_of_neg h2 (sub_neg.2 (not_le.1 hn))
    linarith
  · intro h
    filter_upwards [hκ, hD] with T h2 h3
    have := mul_nonneg h2.le (sub_nonneg.2 h)
    linarith

theorem eventually_lt_iff_of_scaled {l l' : C.Law} {φ : ℝ → ℝ} {κ : ℕ → ℝ} {a b : ℝ}
    (hκ : ∀ᶠ T in atTop, 0 < κ T) (hD : ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = κ T * (a - b)) :
    (∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ↔ b < a := by
  constructor
  · intro h
    obtain ⟨T, h1, h2, h3⟩ := (h.and (hκ.and hD)).exists
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos h2.le (sub_nonpos.2 (not_lt.1 hn))
    linarith
  · intro h
    filter_upwards [hκ, hD] with T h2 h3
    have := mul_pos h2 (sub_pos.2 h)
    linarith

theorem prefers_iff_of_scaled {l l' : C.Law} {κ : ℕ → ℝ} {A B : (ℝ → ℝ) → ℝ} (hκ : ∀ᶠ T in atTop, 0 < κ T)
    (hD : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l - C.value T φ l' = κ T * (A φ - B φ)) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → B φ ≤ A φ := by
  constructor
  · intro h φ hφ
    exact (eventually_le_iff_of_scaled hκ (hD.mono fun T hT => hT φ hφ)).1 (h.apply φ hφ)
  · intro h
    filter_upwards [hκ, hD] with T h2 h3 φ hφ
    have := mul_nonneg h2.le (sub_nonneg.2 (h φ hφ))
    linarith [h3 φ hφ]

theorem strict_iff_of_scaled {l l' : C.Law} {κ : ℕ → ℝ} {A B : (ℝ → ℝ) → ℝ} (hκ : ∀ᶠ T in atTop, 0 < κ T)
    (hD : ∀ φ, Chooser φ → ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = κ T * (A φ - B φ)) :
    (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ↔ ∃ φ, Chooser φ ∧ B φ < A φ :=
  exists_congr fun φ => and_congr_right fun hφ => eventually_lt_iff_of_scaled hκ (hD φ hφ)

theorem superior_iff_of_scaled {l l' : C.Law} {κ : ℕ → ℝ} {A B : (ℝ → ℝ) → ℝ} (hκ : ∀ᶠ T in atTop, 0 < κ T)
    (hD : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l - C.value T φ l' = κ T * (A φ - B φ)) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → B φ ≤ A φ) ∧ ∃ φ, Chooser φ ∧ B φ < A φ :=
  and_congr (prefers_iff_of_scaled hκ hD)
    (strict_iff_of_scaled hκ fun φ hφ => hD.mono fun _ hT => hT φ hφ)

theorem eventually_scaled_one {l l' : C.Law} {φ : ℝ → ℝ} {a b : ℝ}
    (hD : ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = a - b) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = (fun _ => (1 : ℝ)) T * (a - b) :=
  hD.mono fun T hT => by rw [hT, one_mul]

theorem eventually_le_iff_of_sub {l l' : C.Law} {φ : ℝ → ℝ} {a b : ℝ}
    (hD : ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = a - b) :
    (∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l) ↔ b ≤ a :=
  eventually_le_iff_of_scaled (Eventually.of_forall fun _ => one_pos) (eventually_scaled_one hD)

theorem eventually_lt_iff_of_sub {l l' : C.Law} {φ : ℝ → ℝ} {a b : ℝ}
    (hD : ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = a - b) :
    (∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ↔ b < a :=
  eventually_lt_iff_of_scaled (Eventually.of_forall fun _ => one_pos) (eventually_scaled_one hD)

theorem prefers_iff_of_sub {l l' : C.Law} {A B : (ℝ → ℝ) → ℝ}
    (hD : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l - C.value T φ l' = A φ - B φ) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → B φ ≤ A φ :=
  prefers_iff_of_scaled (κ := fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    (hD.mono fun T hT φ hφ => by rw [hT φ hφ, one_mul])

theorem superior_iff_of_sub {l l' : C.Law} {A B : (ℝ → ℝ) → ℝ}
    (hD : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l - C.value T φ l' = A φ - B φ) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → B φ ≤ A φ) ∧ ∃ φ, Chooser φ ∧ B φ < A φ :=
  superior_iff_of_scaled (κ := fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    (hD.mono fun T hT φ hφ => by rw [hT φ hφ, one_mul])

theorem prefers_iff_of_diff {l l' : C.Law} {D : (ℝ → ℝ) → ℝ}
    (hD : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l - C.value T φ l' = D φ) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ D φ :=
  prefers_iff_of_sub (B := fun _ => 0) (hD.mono fun T hT φ hφ => by rw [hT φ hφ, sub_zero])

theorem strict_iff_of_diff {l l' : C.Law} {D : (ℝ → ℝ) → ℝ}
    (hD : ∀ φ, Chooser φ → ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' = D φ) :
    (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) ↔ ∃ φ, Chooser φ ∧ 0 < D φ :=
  strict_iff_of_scaled (κ := fun _ => 1) (B := fun _ => 0) (Eventually.of_forall fun _ => one_pos)
    fun φ hφ => (hD φ hφ).mono fun T hT => by rw [hT, sub_zero, one_mul]

theorem superior_iff_of_diff {l l' : C.Law} {D : (ℝ → ℝ) → ℝ}
    (hD : ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l - C.value T φ l' = D φ) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → 0 ≤ D φ) ∧ ∃ φ, Chooser φ ∧ 0 < D φ :=
  and_congr (prefers_iff_of_diff hD) (strict_iff_of_diff fun φ hφ => hD.mono fun _ hT => hT φ hφ)

theorem eventually_value_sub_unif {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    ∀ᶠ T in atTop, ∀ φ, C.value T φ l - C.value T φ l' = Contract.delta C S φ l l' :=
  Filter.eventually_atTop.2 ⟨S.sup W.gen, fun _ hT φ =>
    Contract.value_sub_eq_delta S hS φ fun _ hb => (Finset.le_sup hb).trans hT⟩

theorem prefers_iff_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → 0 ≤ Contract.delta C S φ l l' :=
  prefers_iff_of_diff ((eventually_value_sub_unif S hS).mono fun _ hT φ _ => hT φ)

theorem superior_iff_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → 0 ≤ Contract.delta C S φ l l') ∧
      ∃ φ, Chooser φ ∧ 0 < Contract.delta C S φ l l' :=
  superior_iff_of_diff ((eventually_value_sub_unif S hS).mono fun _ hT φ _ => hT φ)

end Scaled

structure Lift {W W' : World} (C : Contract W) (C' : Contract W') where
  e : C.Law → C'.Law
  surj : Function.Surjective e
  feasible : ∀ l, e l ∈ C'.feasible ↔ l ∈ C.feasible
  k : ℕ → (ℝ → ℝ) → ℝ
  k_pos : ∀ T φ, 0 < k T φ
  c : ℕ → (ℝ → ℝ) → ℝ
  value : ∀ T φ l, C'.value T φ (e l) = k T φ * C.value T φ l + c T φ

namespace Lift

variable {W W' : World} {C : Contract W} {C' : Contract W'}

def ofAffine (e : C.Law → C'.Law) (surj : Function.Surjective e)
    (feasible : ∀ l, e l ∈ C'.feasible ↔ l ∈ C.feasible) (k : ℝ) (k_pos : 0 < k) (c : ℕ → (ℝ → ℝ) → ℝ)
    (value : ∀ T φ l, C'.value T φ (e l) = k * C.value T φ l + c T φ) : Lift C C' :=
  ⟨e, surj, feasible, fun _ _ => k, fun _ _ => k_pos, c, value⟩

def ofValueEq (e : C.Law → C'.Law) (surj : Function.Surjective e)
    (feasible : ∀ l, e l ∈ C'.feasible ↔ l ∈ C.feasible) (value : ∀ T φ l, C'.value T φ (e l) = C.value T φ l) :
    Lift C C' :=
  ⟨e, surj, feasible, fun _ _ => 1, fun _ _ => one_pos, fun _ _ => 0, fun T φ l => by rw [value, one_mul, add_zero]⟩

variable (h : Lift C C')

theorem le_iff (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    C'.value T φ (h.e l) ≤ C'.value T φ (h.e l') ↔ C.value T φ l ≤ C.value T φ l' := by
  rw [h.value, h.value, add_le_add_iff_right]
  exact mul_le_mul_iff_of_pos_left (h.k_pos T φ)

theorem lt_iff (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    C'.value T φ (h.e l) < C'.value T φ (h.e l') ↔ C.value T φ l < C.value T φ l' := by
  rw [h.value, h.value, add_lt_add_iff_right]
  exact mul_lt_mul_iff_of_pos_left (h.k_pos T φ)

theorem prefers_iff (l l' : C.Law) : C'.Prefers (h.e l) (h.e l') ↔ C.Prefers l l' := by
  unfold Contract.Prefers
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun T =>
    forall_congr' fun φ => forall_congr' fun _ => h.le_iff T φ l' l)

theorem superior_iff (l l' : C.Law) : C'.Superior (h.e l) (h.e l') ↔ C.Superior l l' := by
  unfold Contract.Superior
  rw [h.prefers_iff]
  exact and_congr_right fun _ => exists_congr fun φ => and_congr_right fun _ =>
    Filter.eventually_congr (Filter.Eventually.of_forall fun T => h.lt_iff T φ l' l)

end Lift

theorem justified_iff_of_superior_iff {W W' : World} {C : Contract W} {C' : Contract W'} (e : C.Law → C'.Law)
    (surj : Function.Surjective e) (hfeas : ∀ l, e l ∈ C'.feasible ↔ l ∈ C.feasible)
    (hsup : ∀ l l', C'.Superior (e l) (e l') ↔ C.Superior l l') (l : C.Law) :
    C'.Justified (e l) ↔ C.Justified l := by
  unfold Contract.Justified
  constructor
  · rintro ⟨hf, hn⟩
    exact ⟨(hfeas l).1 hf, fun l'' hl'' hs => hn (e l'') ((hfeas l'').2 hl'') ((hsup l'' l).2 hs)⟩
  · rintro ⟨hf, hn⟩
    refine ⟨(hfeas l).2 hf, fun m hm hs => ?_⟩
    obtain ⟨l'', rfl⟩ := surj m
    exact hn l'' ((hfeas l'').1 hm) ((hsup l'' l).1 hs)

theorem justifiedWithin_iff_of_superior_iff {W W' : World} {C : Contract W} {C' : Contract W'}
    (e : C.Law → C'.Law) (surj : Function.Surjective e) (hfeas : ∀ l, e l ∈ C'.feasible ↔ l ∈ C.feasible)
    (hsup : ∀ l l', C'.Superior (e l) (e l') ↔ C.Superior l l') (S : Set C.Law) (S' : Set C'.Law)
    (hS : ∀ l, e l ∈ S' ↔ l ∈ S) (l : C.Law) :
    C'.JustifiedWithin S' (e l) ↔ C.JustifiedWithin S l := by
  unfold Contract.JustifiedWithin
  constructor
  · rintro ⟨hf, hS', hn⟩
    exact ⟨(hfeas l).1 hf, (hS l).1 hS', fun l'' hl'' hl''S hs =>
      hn (e l'') ((hfeas l'').2 hl'') ((hS l'').2 hl''S) ((hsup l'' l).2 hs)⟩
  · rintro ⟨hf, hSl, hn⟩
    refine ⟨(hfeas l).2 hf, (hS l).2 hSl, fun m hm hmS hs => ?_⟩
    obtain ⟨l'', rfl⟩ := surj m
    exact hn l'' ((hfeas l'').1 hm) ((hS l'').1 hmS) ((hsup l'' l).1 hs)

namespace Lift

variable {W W' : World} {C : Contract W} {C' : Contract W'} (h : Lift C C')

theorem justified_iff (l : C.Law) : C'.Justified (h.e l) ↔ C.Justified l :=
  justified_iff_of_superior_iff h.e h.surj h.feasible h.superior_iff l

theorem justifiedWithin_iff (S : Set C.Law) (S' : Set C'.Law) (hS : ∀ l, h.e l ∈ S' ↔ l ∈ S) (l : C.Law) :
    C'.JustifiedWithin S' (h.e l) ↔ C.JustifiedWithin S l :=
  justifiedWithin_iff_of_superior_iff h.e h.surj h.feasible h.superior_iff S S' hS l

end Lift

section GroupOne

variable {W : World} {C : Contract W}

theorem regressive_of_group_one {G : Finset W.Being} {a : W.Being} {l l' : C.Law} {g m : ℝ} {ℓ : C.State → ℝ}
    (hg : 0 ≤ g) (hℓ : ∀ s, 0 ≤ ℓ s) (hgain : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + g)
    (hloss : ∀ s, C.welfare l s a = C.welfare l' s a - ℓ s)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare l s b = C.welfare l' s b)
    (habove : ∀ s, ∀ b ∈ G, m ≤ C.welfare l' s b) (hbelow : ∀ s, C.welfare l' s a ≤ m) :
    Contract.Regressive C l l' m := by
  intro s b
  by_cases hb : b ∈ G
  · rw [hgain s b hb]
    exact ⟨fun _ => habove s b hb, fun h => absurd h (by linarith)⟩
  · by_cases ha : b = a
    · subst ha
      rw [hloss s]
      exact ⟨fun h => absurd h (by linarith [hℓ s]), fun _ => hbelow s⟩
    · rw [hrest s b hb ha]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

theorem group_one_superior_iff_state {G : Finset W.Being} {a : W.Being} (haG : a ∉ G) {l l' : C.Law} {g m : ℝ}
    {ℓ : C.State → ℝ} (hloss : ∃ s, 0 < ℓ s) (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare l s b = C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + g)
    (hharm : ∀ s, C.welfare l s a = C.welfare l' s a - ℓ s) (hR : Contract.Regressive C l l' m) :
    C.Superior l' l ↔
      g * Contract.mass C * ∑ b ∈ G, C.chance b ≤ C.chance a * ∑ s ∈ C.states, C.prob s * ℓ s := by
  classical
  have hS : ∀ s b, b ∉ insert a G → C.welfare l s b = C.welfare l' s b := fun s b hb =>
    hrest s b (fun h => hb (Finset.mem_insert_of_mem h)) (fun h => hb (h ▸ Finset.mem_insert_self _ _))
  have hl : ∃ s b, C.welfare l s b < C.welfare l' s b := by
    obtain ⟨s, hs⟩ := hloss
    exact ⟨s, a, by rw [hharm s]; linarith⟩
  rw [Contract.superior_iff_ruleGain (insert a G) hS hR hl]
  have e : Contract.ruleGain C C.chance (insert a G) l l' =
      g * Contract.mass C * ∑ b ∈ G, C.chance b - C.chance a * ∑ s ∈ C.states, C.prob s * ℓ s := by
    unfold Contract.ruleGain Contract.mass
    have e1 : ∀ s, ∑ b ∈ insert a G, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) =
        g * (C.prob s * ∑ b ∈ G, C.chance b) - C.chance a * (C.prob s * ℓ s) := by
      intro s
      rw [Finset.sum_insert haG, hharm s, Finset.mul_sum]
      have : ∑ b ∈ G, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) =
          ∑ b ∈ G, g * (C.prob s * C.chance b) :=
        Finset.sum_congr rfl fun b hb => by rw [hgain s b hb]; ring
      rw [this, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [e]
  constructor <;> intro h <;> linarith

theorem group_one_superior_iff {G : Finset W.Being} {y : W.Being} (hyG : y ∉ G) {l l' : C.Law} {g L m : ℝ}
    (hL : 0 < L) (hout : ∀ s b, b ∉ G → b ≠ y → C.welfare l s b = C.welfare l' s b)
    (hG : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + g)
    (hyL : ∀ s, C.welfare l s y = C.welfare l' s y - L) (hR : Contract.Regressive C l l' m) (s₀ : C.State) :
    C.Superior l' l ↔ g * ∑ b ∈ G, C.chance b ≤ L * C.chance y := by
  rw [group_one_superior_iff_state (ℓ := fun _ => L) hyG ⟨s₀, hL⟩ hout hG hyL hR]
  have e : ∑ s ∈ C.states, C.prob s * (fun _ => L) s = Contract.mass C * L := by
    rw [Contract.mass, Finset.sum_mul]
  rw [e]
  have hm := Contract.mass_pos_of s₀
  constructor
  · intro h
    have h' : Contract.mass C * (g * ∑ b ∈ G, C.chance b) ≤ Contract.mass C * (L * C.chance y) := by linarith
    exact le_of_mul_le_mul_left h' hm
  · intro h
    have := mul_le_mul_of_nonneg_left h hm.le
    linarith

theorem group_one_superior_iff_of_levels [Nonempty C.State] {lK lS : C.Law} {a : W.Being} {G : Finset W.Being}
    (haG : a ∉ G) {g D m : ℝ} (hg : 0 ≤ g) (hD : 0 < D)
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b)
    (hmg : ∀ s b, b ∈ G → m ≤ C.welfare lS s b) (hma : ∀ s, C.welfare lS s a ≤ m) :
    C.Superior lS lK ↔ g * ∑ b ∈ G, C.chance b ≤ D * C.chance a :=
  group_one_superior_iff haG hD hrest hgain hloss
    (regressive_of_group_one (ℓ := fun _ => D) hg (fun _ => hD.le) hgain hloss hrest hmg hma)
    (Classical.arbitrary _)

end GroupOne

section Menus

variable {W : World} {C : Contract W}

theorem justified_iff_of_pair {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hall : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.Justified l ↔ ¬ C.Superior l' l := by
  refine ⟨fun h => h.2 l' hl', fun h => ⟨hl, fun m hm => ?_⟩⟩
  rcases hall m hm with rfl | rfl
  · exact Contract.superior_irrefl _
  · exact h

theorem justified_iff_of_eq_pair {l l' : C.Law} (hfeas : C.feasible = {l, l'}) :
    (C.Justified l ↔ ¬ C.Superior l' l) ∧ (C.Justified l' ↔ ¬ C.Superior l l') := by
  have mem1 : l ∈ C.feasible := by rw [hfeas]; exact Set.mem_insert _ _
  have mem2 : l' ∈ C.feasible := by rw [hfeas]; exact Set.mem_insert_of_mem _ rfl
  have hall : ∀ m ∈ C.feasible, m = l ∨ m = l' := fun m hm => by rw [hfeas] at hm; exact hm
  exact ⟨justified_iff_of_pair mem1 mem2 hall, justified_iff_of_pair mem2 mem1 fun m hm => (hall m hm).symm⟩

theorem justified_iff_of_family {F : Set C.Law} {l : C.Law} (h : C.JustifiedWithin F l) :
    C.Justified l ↔ ∀ l'' ∈ C.feasible, l'' ∉ F → ¬ C.Superior l'' l := by
  refine ⟨fun hj l'' hl'' _ => hj.2 l'' hl'', fun H => ⟨h.1, fun l'' hl'' => ?_⟩⟩
  by_cases hF : l'' ∈ F
  · exact h.2.2 l'' hl'' hF
  · exact H l'' hl'' hF

theorem justified_iff_congr {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  ⟨fun hj => Contract.justified_congr hj hl' h, fun hj => Contract.justified_congr hj hl fun s b => (h s b).symm⟩

end Menus

section Group

variable {W : World} {C : Contract W}

theorem paretoBetter_of_group {G : Finset W.Being} {l l' : C.Law}
    (hG : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · exact hG s b hb
    · exact hout s b hb
  · obtain ⟨s, b, -, h⟩ := hgain
    exact ⟨s, b, h⟩

theorem not_justified_of_group {G : Finset W.Being} {l l' : C.Law} (hf : l' ∈ C.feasible)
    (hG : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Contract.superior_of_paretoBetter (paretoBetter_of_group hG hout hgain))

theorem paretoBetter_of_group_const {G : Finset W.Being} {l l' : C.Law} {x y : ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = x) (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = y) (hxy : x < y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G) (s₀ : C.State) :
    C.ParetoBetter l' l :=
  paretoBetter_of_group (fun s b hb => by rw [hl s b hb, hl' s b hb]; exact hxy.le) hout
    ⟨s₀, b₀, hb₀, by rw [hl s₀ b₀ hb₀, hl' s₀ b₀ hb₀]; exact hxy⟩

theorem not_justified_of_group_const {G : Finset W.Being} {l l' : C.Law} {x y : ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = x) (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = y) (hxy : x < y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G) (s₀ : C.State)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Contract.superior_of_paretoBetter (paretoBetter_of_group_const hl hl' hxy hout hb₀ s₀))

end Group

section Cascade

variable {W : World} {C : Contract W}

theorem cascade_eq_singleton_of_mem {I : Institutions C} {t : ℝ} {l₀ : C.Law} (hl₀ : l₀ ∈ Contract.Cascade C I t)
    (h : ∀ l ∈ Contract.Cascade C I t, l = l₀) : Contract.Cascade C I t = {l₀} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨hl₀, h⟩

theorem cascade_eq_singleton_of_subset (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) {l₀ : C.Law} (h : ∀ l ∈ Contract.Cascade C I t, l = l₀) :
    Contract.Cascade C I t = {l₀} := by
  obtain ⟨l, hl⟩ := Contract.cascade_nonempty I t hfin hne
  exact cascade_eq_singleton_of_mem (h l hl ▸ hl) h

theorem cascade_eq_singleton_of_justified (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) {l₀ : C.Law} (h : ∀ l, C.Justified l → l = l₀) : Contract.Cascade C I t = {l₀} :=
  cascade_eq_singleton_of_subset I t hfin hne fun l hl => h l (Contract.cascade_justified hl)

theorem cascade_eq_other_of_pair {lV lP : C.Law} (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) (hout : lP ∉ Contract.Cascade C I t) :
    Contract.Cascade C I t = {lV} :=
  cascade_eq_singleton_of_subset I t hfin hne fun l hl => by
    rcases only l (Contract.cascade_justified hl).1 with rfl | rfl
    · exact absurd hl hout
    · rfl

theorem cascade_eq_singleton_of_protects (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) {l₀ : C.Law} (hj : C.Justified l₀) (hp : Contract.VeiledProtects C l₀)
    (hn : ∀ l, l ≠ l₀ → ¬ Contract.VeiledProtects C l) : Contract.Cascade C I t = {l₀} :=
  cascade_eq_singleton_of_subset I t hfin hne fun l hl => by
    by_contra hne'
    exact hn l hne' (Contract.cascade_suffering ⟨l₀, hj, hp⟩ hl)

theorem not_mem_cascade_of_not_weighed (I : Institutions C) (t : ℝ) {l : C.Law}
    (hfail : ¬ Contract.WeighedFreedomStrict C I.competent I.lift l)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    l ∉ Contract.Cascade C I t :=
  fun hl => hfail (Contract.cascade_freedom hpass hl)

theorem filterOr_pair {a b : C.Law} {P : C.Law → Prop} (ha : P a) (hb : ¬ P b) :
    Contract.filterOr C {a, b} P = {a} := by
  ext l
  constructor
  · rintro ⟨hl, h⟩
    rcases hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      rcases h with h | h
      · exact absurd h hb
      · exact absurd ha (h a (Or.inl rfl))
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact Contract.mem_filterOr (Or.inl rfl) ha

theorem filterOr_eq_singleton {S : Set C.Law} {a : C.Law} {P : C.Law → Prop} (haS : a ∈ S) (ha : P a)
    (hu : ∀ l ∈ S, P l → l = a) : Contract.filterOr C S P = {a} := by
  ext l
  constructor
  · rintro ⟨hl, h⟩
    rcases h with h | h
    · exact hu l hl h
    · exact absurd ha (h a haS)
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact Contract.mem_filterOr haS ha

theorem filterOr_singleton (a : C.Law) (P : C.Law → Prop) : Contract.filterOr C {a} P = {a} := by
  refine Set.Subset.antisymm (Contract.filterOr_subset _ _) fun l hl => ?_
  rw [Set.mem_singleton_iff] at hl
  subst hl
  by_cases h : P l
  · exact Contract.mem_filterOr (Set.mem_singleton l) h
  · exact ⟨Set.mem_singleton l, Or.inr fun l' hl' hP => h (by rw [Set.mem_singleton_iff] at hl'; exact hl' ▸ hP)⟩

theorem cascade_of_two_steps {I : Institutions C} {t : ℝ} {l : C.Law}
    (h : Contract.stepFreedom C I {l | C.Justified l} = {l}) : C.Cascade I t = {l} := by
  have hs : C.Cascade I t ⊆ {l} := h ▸ Contract.stepFloor_subset_freedom I t _
  have hj : C.Justified l := by
    have : l ∈ Contract.stepFreedom C I {l | C.Justified l} := h ▸ rfl
    exact Contract.filterOr_subset _ _ (Contract.filterOr_subset _ _ this)
  obtain ⟨k, hk⟩ := Contract.stepFloor_nonempty (C := C) I t (S := {l | C.Justified l}) ⟨l, hj⟩
  exact Set.eq_singleton_iff_unique_mem.2 ⟨(show k = l from hs hk) ▸ hk, fun k hk => hs hk⟩

theorem cascade_of_suffering {I : Institutions C} {t : ℝ} {l : C.Law}
    (h : Contract.stepSuffering C {l | C.Justified l} = {l}) : C.Cascade I t = {l} := by
  refine cascade_of_two_steps ?_
  show Contract.filterOr C (Contract.stepSuffering C {l | C.Justified l})
    (Contract.WeighedFreedomStrict C I.competent I.lift) = {l}
  rw [h, filterOr_singleton]

theorem step1_settles {I : Institutions C} {t : ℝ} {lA : C.Law} (hA : C.Justified lA)
    (hP : Contract.VeiledProtects C lA) (hN : ∀ l, C.Justified l → Contract.VeiledProtects C l → l = lA) :
    C.Cascade I t = {lA} :=
  cascade_of_suffering (filterOr_eq_singleton hA hP hN)

theorem step1_settles_pair {I : Institutions C} {t : ℝ} {lA lB : C.Law} (hJ : {l | C.Justified l} = {lA, lB})
    (hP : Contract.VeiledProtects C lA) (hN : ¬ Contract.VeiledProtects C lB) : C.Cascade I t = {lA} := by
  refine cascade_of_suffering ?_
  show Contract.filterOr C {l | C.Justified l} (Contract.VeiledProtects C) = {lA}
  rw [hJ]
  exact filterOr_pair hP hN

end Cascade

section Decay

theorem exists_mul_pow_lt {a δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ T : ℕ, ∀ t, T ≤ t → a * δ ^ t < c := by
  have h : Tendsto (fun t : ℕ => a * δ ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_mul a
  exact Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hc))

theorem exists_mul_pow_mul_lt {q₀ δ h c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ T : ℕ, ∀ t, T ≤ t → q₀ * δ ^ t * h < c := by
  obtain ⟨T, hT⟩ := exists_mul_pow_lt (a := q₀ * h) hδ0 hδ1 hc
  exact ⟨T, fun t ht => by have := hT t ht; rwa [mul_right_comm] at this⟩

theorem exists_mul_pow_lt_once {a δ c : ℝ} (hδ1 : δ < 1) (hc : 0 < c) : ∃ n : ℕ, a * δ ^ n < c := by
  by_cases ha : a ≤ 0
  · exact ⟨0, by rw [pow_zero, mul_one]; linarith⟩
  · have ha' : 0 < a := lt_of_not_ge ha
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hc ha') hδ1
    refine ⟨n, ?_⟩
    have := mul_lt_mul_of_pos_left hn ha'
    rwa [mul_div_cancel₀ c ha'.ne'] at this

theorem mul_pow_le_mul_pow {a δ : ℝ} (ha : 0 ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t t' : ℕ} (htt : t ≤ t') :
    a * δ ^ t' ≤ a * δ ^ t :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0 hδ1 htt) ha

theorem mul_pow_le_stays {s δ c : ℝ} (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t t' : ℕ} (htt : t ≤ t')
    (h : s * δ ^ t ≤ c) : s * δ ^ t' ≤ c :=
  (mul_pow_le_mul_pow hs hδ0 hδ1 htt).trans h

theorem mul_pow_lt_stays {s δ c : ℝ} (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t t' : ℕ} (htt : t ≤ t')
    (h : s * δ ^ t < c) : s * δ ^ t' < c :=
  (mul_pow_le_mul_pow hs hδ0 hδ1 htt).trans_lt h

theorem mul_pow_mul_lt_stays {q₀ δ h c : ℝ} (hq : 0 ≤ q₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) {t t' : ℕ}
    (htt : t ≤ t') (hlap : q₀ * δ ^ t * h < c) : q₀ * δ ^ t' * h < c :=
  (mul_le_mul_of_nonneg_right (mul_pow_le_mul_pow hq hδ0 hδ1 htt) hh).trans_lt hlap

theorem le_of_mem_Ico_min {T0 N t : ℕ} (ht : t ∈ Finset.Ico (min T0 N) N) : T0 ≤ t := by
  have ht' := Finset.mem_Ico.1 ht
  rcases le_total T0 N with h | h
  · rw [min_eq_left h] at ht'; exact ht'.1
  · rw [min_eq_right h] at ht'; omega

theorem sum_range_le_sum_range_min {f : ℕ → ℝ} {T0 : ℕ} (h : ∀ t, T0 ≤ t → f t ≤ 0) (N : ℕ) :
    ∑ t ∈ range N, f t ≤ ∑ t ∈ range (min T0 N), f t := by
  rw [← Finset.sum_range_add_sum_Ico _ (min_le_right T0 N)]
  have : ∑ t ∈ Finset.Ico (min T0 N) N, f t ≤ 0 :=
    Finset.sum_nonpos fun t ht => h t (le_of_mem_Ico_min ht)
  linarith

theorem sum_range_lt_sum_range_min {f : ℕ → ℝ} {T0 : ℕ} (h : ∀ t, T0 ≤ t → f t ≤ 0) {N t1 : ℕ} (h1 : T0 ≤ t1)
    (h1N : t1 < N) (hlt : f t1 < 0) : ∑ t ∈ range N, f t < ∑ t ∈ range (min T0 N), f t := by
  rw [← Finset.sum_range_add_sum_Ico _ (min_le_right T0 N)]
  have hmem : t1 ∈ Finset.Ico (min T0 N) N := Finset.mem_Ico.2 ⟨(min_le_left T0 N).trans h1, h1N⟩
  have : ∑ t ∈ Finset.Ico (min T0 N) N, f t < 0 :=
    Finset.sum_neg' (fun t ht => h t (le_of_mem_Ico_min ht)) ⟨t1, hmem, hlt⟩
  linarith

theorem sum_range_min_le_sum_range {f : ℕ → ℝ} {T0 : ℕ} (h : ∀ t, T0 ≤ t → 0 ≤ f t) (N : ℕ) :
    ∑ t ∈ range (min T0 N), f t ≤ ∑ t ∈ range N, f t := by
  rw [← Finset.sum_range_add_sum_Ico _ (min_le_right T0 N)]
  have : 0 ≤ ∑ t ∈ Finset.Ico (min T0 N) N, f t :=
    Finset.sum_nonneg fun t ht => h t (le_of_mem_Ico_min ht)
  linarith

def SinglePeaked (f : ℝ → ℝ) (p : ℝ) : Prop := MonotoneOn f (Set.Iic p) ∧ AntitoneOn f (Set.Ici p)

theorem default_level (d : ℝ) :
    (∀ (f : ℝ → ℝ) (p D : ℝ), SinglePeaked f p → d ≤ p → D ≤ d → f D ≤ f d) ∧
      ∀ D, d < D → ∃ (f : ℝ → ℝ) (p : ℝ), SinglePeaked f p ∧ d ≤ p ∧ f D < f d := by
  refine ⟨fun f p D hf hp hD => hf.1 (Set.mem_Iic.2 (hD.trans hp)) (Set.mem_Iic.2 hp) hD,
    fun D hD => ⟨fun x => -(x - d) ^ 2, d, ⟨?_, ?_⟩, le_rfl, ?_⟩⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith : (0 : ℝ) ≤ 2 * d - x - y)]
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith : (0 : ℝ) ≤ x + y - 2 * d)]
  · nlinarith [sq_pos_of_pos (sub_pos.2 hD)]

theorem singlePeaked_quadratic {A K : ℝ} (hK : 0 < K) : SinglePeaked (fun D => A * D - K * D ^ 2 / 2) (A / K) := by
  constructor
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    rw [le_div_iff₀ hK] at hx hy
    show A * x - K * x ^ 2 / 2 ≤ A * y - K * y ^ 2 / 2
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith : (0 : ℝ) ≤ 2 * A - K * x - K * y)]
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rw [div_le_iff₀ hK] at hx hy
    show A * y - K * y ^ 2 / 2 ≤ A * x - K * x ^ 2 / 2
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith : (0 : ℝ) ≤ K * x + K * y - 2 * A)]

end Decay

section Bool

variable {W : World} {C : Contract W}

theorem justified_iff_bool (f : Bool → C.Law) (hf : ∀ m, ∃ b, f b = m) (hfeas : ∀ m, m ∈ C.feasible) (l : Bool) :
    C.Justified (f l) ↔ ¬ C.Superior (f !l) (f l) :=
  justified_iff_of_pair (hfeas _) (hfeas _) fun m _ => by
    obtain ⟨b, rfl⟩ := hf m
    cases b <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

end Bool

section Cutoffs

variable {W : World} {C : Contract W}

theorem gsum_eq_product (G : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) :
    Contract.gsum C G φ l = ∑ x ∈ G ×ˢ C.states, C.chance x.1 * C.prob x.2 * φ (C.welfare l x.2 x.1) := by
  unfold Contract.gsum Contract.expect
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  ring

theorem prefers_iff_gsum {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) :
    C.Prefers lP lN ↔ ∀ φ, Chooser φ → Contract.gsum C G φ lN ≤ Contract.gsum C G φ lP := by
  refine ⟨fun h φ hφ => ?_, Contract.prefers_of_gsum G hout⟩
  obtain ⟨T, hT1, hT2⟩ := (h.and (eventually_ge_atTop (G.sup W.gen))).exists
  have e := Contract.value_sub_eq_gsum G hout hT2 φ
  have := hT1 φ hφ
  linarith

theorem prefers_iff_cutoffs {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) :
    C.Prefers lP lN ↔
      ∀ t : ℝ, Contract.gsum C G (fun x => min x t) lN ≤ Contract.gsum C G (fun x => min x t) lP := by
  rw [prefers_iff_gsum G hout]
  simp only [gsum_eq_product]
  exact Chooser.chooser_le_iff_stopLoss (G ×ˢ C.states) (fun x => C.chance x.1 * C.prob x.2)
    (fun x => C.welfare lP x.2 x.1) (fun x => C.welfare lN x.2 x.1)

theorem superior_of_cutoff {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b)
    (h : ∀ t : ℝ, Contract.gsum C G (fun x => min x t) lN ≤ Contract.gsum C G (fun x => min x t) lP) {t₀ : ℝ}
    (h₀ : Contract.gsum C G (fun x => min x t₀) lN < Contract.gsum C G (fun x => min x t₀) lP) :
    C.Superior lP lN :=
  Contract.superior_of_gsum G hout ((prefers_iff_gsum G hout).1 ((prefers_iff_cutoffs G hout).2 h))
    (chooser_min t₀) h₀

theorem prefers_iff_noCrossing {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b)
    (hnc : ∀ x ∈ G ×ˢ C.states, ∀ y ∈ G ×ˢ C.states, C.welfare lP x.2 x.1 < C.welfare lN x.2 x.1 →
      C.welfare lN y.2 y.1 < C.welfare lP y.2 y.1 → C.welfare lP y.2 y.1 ≤ C.welfare lP x.2 x.1) :
    C.Prefers lP lN ↔ Contract.gsum C G id lN ≤ Contract.gsum C G id lP := by
  rw [prefers_iff_gsum G hout]
  refine ⟨fun h => h id chooser_id, fun h φ hφ => ?_⟩
  simp only [gsum_eq_product, id] at h ⊢
  exact Chooser.sum_chooser_le_of_noCross (fun x _ => mul_nonneg (C.chance_pos _).le (C.prob_pos _).le) hnc h hφ

theorem superior_of_noCrossing {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b)
    (hnc : ∀ x ∈ G ×ˢ C.states, ∀ y ∈ G ×ˢ C.states, C.welfare lP x.2 x.1 < C.welfare lN x.2 x.1 →
      C.welfare lN y.2 y.1 < C.welfare lP y.2 y.1 → C.welfare lP y.2 y.1 ≤ C.welfare lP x.2 x.1)
    (hsum : Contract.gsum C G id lN ≤ Contract.gsum C G id lP) {g : W.Being} (hg : g ∈ G) {s : C.State}
    (hgain : C.welfare lN s g < C.welfare lP s g) : C.Superior lP lN := by
  refine superior_of_cutoff G hout ((prefers_iff_cutoffs G hout).1 ((prefers_iff_noCrossing G hout hnc).2 hsum))
    (t₀ := C.welfare lP s g) ?_
  simp only [gsum_eq_product]
  exact Chooser.sum_cautious_lt_of_noCross (fun x _ => mul_nonneg (C.chance_pos _).le (C.prob_pos _).le) hnc
    (j₀ := (g, s)) (Finset.mem_product.2 ⟨hg, C.mem_states s⟩) (mul_pos (C.chance_pos _) (C.prob_pos _)) hgain

end Cutoffs

section Horizon

variable {W : World} {C : Contract W}

theorem eventually_valueP_lt {φ : ℝ → ℝ} {w w' : C.State → W.Being → ℝ} (hle : ∀ s b, φ (w s b) ≤ φ (w' s b))
    {s₀ : C.State} {b₀ : W.Being} (hlt : φ (w s₀ b₀) < φ (w' s₀ b₀)) :
    ∀ᶠ T in atTop, Contract.valueP C T φ w < Contract.valueP C T φ w' :=
  (eventually_ge_atTop (W.gen b₀)).mono fun T hT => by
    unfold Contract.valueP
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hle s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s₀ b) (Contract.weight_pos s₀ b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (Contract.weight_pos s₀ b₀)⟩

end Horizon

section Edges

theorem edge_low {α Θ : Type*} [Preorder α] (V : Θ → α → ℝ) (r : Θ → α) (A : Set Θ)
    (hV : ∀ θ ∈ A, MonotoneOn (V θ) (Set.Iic (r θ))) {d : α} (hd : ∀ θ ∈ A, d ≤ r θ) :
    ∀ θ ∈ A, ∀ D ≤ d, V θ D ≤ V θ d :=
  fun θ hθ _ hD => hV θ hθ (Set.mem_Iic.2 (hD.trans (hd θ hθ))) (Set.mem_Iic.2 (hd θ hθ)) hD

theorem edge_high {α Θ : Type*} [Preorder α] (V : Θ → α → ℝ) (r : Θ → α) (A : Set Θ)
    (hV : ∀ θ ∈ A, AntitoneOn (V θ) (Set.Ici (r θ))) {d : α} (hd : ∀ θ ∈ A, r θ ≤ d) :
    ∀ θ ∈ A, ∀ D, d ≤ D → V θ D ≤ V θ d :=
  fun θ hθ _ hD => hV θ hθ (Set.mem_Ici.2 (hd θ hθ)) (Set.mem_Ici.2 ((hd θ hθ).trans hD)) hD

end Edges

end General
end Lex
