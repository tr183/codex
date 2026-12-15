import Lex.ScaleRobust
import Lex.General.Shared

open Finset Filter

namespace Lex
namespace ScaleKinds

alias le_zero_of_forall_pos := General.Shared.le_zero_of_forall_pos

theorem sum_add_eps {κ : Type*} (K : Finset κ) (w f z : κ → ℝ) (ε : ℝ) :
    ∑ k ∈ K, w k * (f k + ε * z k) = ∑ k ∈ K, w k * f k + ε * ∑ k ∈ K, w k * z k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

section Abstract

variable {κ β : Type*} [DecidableEq β]

def fib (K : Finset κ) (who : κ → β) (b : β) : Finset κ := K.filter fun k => who k = b

def PerBeing (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ) : Prop :=
  ∀ b, ∀ φ, Chooser φ → ∑ k ∈ fib K who b, w k * φ (y k) ≤ ∑ k ∈ fib K who b, w k * φ (x k)

theorem exists_bound (K : Finset κ) (x y : κ → ℝ) : ∃ B, ∀ k ∈ K, |x k| ≤ B ∧ |y k| ≤ B := by
  refine ⟨∑ k ∈ K, (|x k| + |y k|), fun k hk => ?_⟩
  have := Finset.single_le_sum (f := fun k => |x k| + |y k|) (fun i _ => by positivity) hk
  exact ⟨by linarith [abs_nonneg (y k)], by linarith [abs_nonneg (x k)]⟩

theorem perBeing_of_shifts (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ)
    (h : ∀ γ : β → ℝ, ∀ φ, Chooser φ →
      ∑ k ∈ K, w k * φ (y k + γ (who k)) ≤ ∑ k ∈ K, w k * φ (x k + γ (who k))) :
    PerBeing K w who x y := by
  intro b φ hφ
  obtain ⟨B, hB⟩ := exists_bound K x y
  have hψ : Chooser (φ ∘ fun z => min z B) := Chooser.comp hφ (chooser_min B)
  have key := h (fun c => if c = b then 0 else 2 * B) _ hψ
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k => who k = b),
    ← Finset.sum_filter_add_sum_filter_not K (fun k => who k = b)] at key
  have e1 : ∀ z : κ → ℝ, (∀ k ∈ K, |z k| ≤ B) →
      ∑ k ∈ K.filter (fun k => who k = b),
        w k * (φ ∘ fun z => min z B) (z k + (fun c => if c = b then 0 else 2 * B) (who k)) =
      ∑ k ∈ fib K who b, w k * φ (z k) := by
    intro z hz
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_filter.1 hk
    simp only [Function.comp_apply, hk'.2, ite_true, add_zero]
    rw [min_eq_left ((le_abs_self _).trans (hz k hk'.1))]
  have e2 : ∀ z : κ → ℝ, (∀ k ∈ K, |z k| ≤ B) →
      ∑ k ∈ K.filter (fun k => ¬ who k = b),
        w k * (φ ∘ fun z => min z B) (z k + (fun c => if c = b then 0 else 2 * B) (who k)) =
      ∑ k ∈ K.filter (fun k => ¬ who k = b), w k * φ B := by
    intro z hz
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    simp only [Function.comp_apply, if_neg hk.2]
    rw [min_eq_right]
    have := neg_abs_le (z k)
    have := hz k hk.1
    linarith
  rw [e1 x (fun k hk => (hB k hk).1), e1 y (fun k hk => (hB k hk).2), e2 x (fun k hk => (hB k hk).1),
    e2 y (fun k hk => (hB k hk).2)] at key
  linarith

theorem affine_of_perBeing (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ) (h : PerBeing K w who x y)
    (a γ : β → ℝ) (ha : ∀ b, 0 < a b) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∑ k ∈ K, w k * φ (a (who k) * y k + γ (who k)) ≤ ∑ k ∈ K, w k * φ (a (who k) * x k + γ (who k)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := who) (t := K.image who) (fun k hk => Finset.mem_image_of_mem who hk),
    ← Finset.sum_fiberwise_of_maps_to (g := who) (t := K.image who) (fun k hk => Finset.mem_image_of_mem who hk)]
  refine Finset.sum_le_sum fun b _ => ?_
  have e : ∀ z : κ → ℝ, ∑ k ∈ K with who k = b, w k * φ (a (who k) * z k + γ (who k)) =
      ∑ k ∈ fib K who b, w k * (fun t => φ (a b * t + γ b)) (z k) := fun z =>
    Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  rw [e, e]
  exact h b _ (Chooser.comp_affine hφ (ha b).le (γ b))

theorem unitOnly_iff (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ) :
    (∀ (α : ℝ) (γ : β → ℝ), 0 < α → ∀ φ, Chooser φ →
      ∑ k ∈ K, w k * φ (α * y k + γ (who k)) ≤ ∑ k ∈ K, w k * φ (α * x k + γ (who k))) ↔
    PerBeing K w who x y := by
  constructor
  · intro h
    refine perBeing_of_shifts K w who x y fun γ φ hφ => ?_
    have := h 1 γ one_pos φ hφ
    simpa only [one_mul] using this
  · intro h α γ hα φ hφ
    exact affine_of_perBeing K w who x y h (fun _ => α) γ (fun _ => hα) φ hφ

theorem cnc_iff (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ) :
    (∀ a γ : β → ℝ, (∀ b, 0 < a b) → ∀ φ, Chooser φ →
      ∑ k ∈ K, w k * φ (a (who k) * y k + γ (who k)) ≤ ∑ k ∈ K, w k * φ (a (who k) * x k + γ (who k))) ↔
    PerBeing K w who x y := by
  constructor
  · intro h
    refine perBeing_of_shifts K w who x y fun γ φ hφ => ?_
    have := h (fun _ => 1) γ (fun _ => one_pos) φ hφ
    simpa only [one_mul] using this
  · intro h a γ ha φ hφ
    exact affine_of_perBeing K w who x y h a γ ha φ hφ

theorem levelOnly_iff (K : Finset κ) (w : κ → ℝ) (x y : κ → ℝ) :
    (∀ ψ : ℝ → ℝ, StrictMono ψ → ∀ φ, Chooser φ →
      ∑ k ∈ K, w k * φ (ψ (y k)) ≤ ∑ k ∈ K, w k * φ (ψ (x k))) ↔
    ∀ f : ℝ → ℝ, Monotone f → ∑ k ∈ K, w k * f (y k) ≤ ∑ k ∈ K, w k * f (x k) := by
  constructor
  · intro h f hf
    have key : ∀ ε : ℝ, 0 < ε →
        ∑ k ∈ K, w k * f (y k) - ∑ k ∈ K, w k * f (x k) ≤
          ε * (∑ k ∈ K, w k * x k - ∑ k ∈ K, w k * y k) := by
      intro ε hε
      have hψ : StrictMono fun z => f z + ε * z := fun a b hab => by
        have := hf hab.le
        have := mul_lt_mul_of_pos_left hab hε
        linarith
      have := h _ hψ id chooser_id
      simp only [id] at this
      rw [sum_add_eps, sum_add_eps] at this
      linarith
    have := le_zero_of_forall_pos key
    linarith
  · intro h ψ hψ φ hφ
    exact h (φ ∘ ψ) (hφ.1.comp hψ.monotone)

theorem upperMass_le (K : Finset κ) (w : κ → ℝ) (x y : κ → ℝ)
    (h : ∀ f : ℝ → ℝ, Monotone f → ∑ k ∈ K, w k * f (y k) ≤ ∑ k ∈ K, w k * f (x k)) (c : ℝ) :
    ∑ k ∈ K.filter (fun k => c < y k), w k ≤ ∑ k ∈ K.filter (fun k => c < x k), w k := by
  have hm : Monotone fun z : ℝ => if c < z then (1 : ℝ) else 0 := by
    intro a b hab
    by_cases ha : c < a
    · have hb : c < b := lt_of_lt_of_le ha hab
      simp [ha, hb]
    · by_cases hb : c < b <;> simp [ha, hb]
  have := h _ hm
  simpa [Finset.sum_filter, mul_ite] using this

theorem ordinalOnly_iff (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ) :
    (∀ g : β → ℝ → ℝ, (∀ b, StrictMono (g b)) → ∀ φ, Chooser φ →
      ∑ k ∈ K, w k * φ (g (who k) (y k)) ≤ ∑ k ∈ K, w k * φ (g (who k) (x k))) ↔
    ∀ b, ∀ f : ℝ → ℝ, Monotone f → ∑ k ∈ fib K who b, w k * f (y k) ≤ ∑ k ∈ fib K who b, w k * f (x k) := by
  constructor
  · intro h b f hf
    have key : ∀ ε : ℝ, 0 < ε →
        ∑ k ∈ fib K who b, w k * f (y k) - ∑ k ∈ fib K who b, w k * f (x k) ≤
          ε * (∑ k ∈ K, w k * x k - ∑ k ∈ K, w k * y k) := by
      intro ε hε
      have hg : ∀ c, StrictMono ((fun c z => if c = b then f z + ε * z else ε * z) c) := by
        intro c a a' haa
        have h1 := mul_lt_mul_of_pos_left haa hε
        by_cases hc : c = b
        · simp only [hc, if_true]
          have := hf haa.le
          linarith
        · simp only [hc, if_false]
          exact h1
      have := h _ hg id chooser_id
      simp only [id] at this
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k => who k = b),
        ← Finset.sum_filter_add_sum_filter_not K (fun k => who k = b)] at this
      have e1 : ∀ z : κ → ℝ, ∑ k ∈ K.filter (fun k => who k = b),
          w k * (if who k = b then f (z k) + ε * z k else ε * z k) =
          ∑ k ∈ fib K who b, w k * (f (z k) + ε * z k) := fun z =>
        Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_filter.1 hk).2]
      have e2 : ∀ z : κ → ℝ, ∑ k ∈ K.filter (fun k => ¬ who k = b),
          w k * (if who k = b then f (z k) + ε * z k else ε * z k) =
          ε * ∑ k ∈ K.filter (fun k => ¬ who k = b), w k * z k := fun z => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_filter.1 hk).2]; ring
      rw [e1, e1, e2, e2, sum_add_eps, sum_add_eps] at this
      have sx := Finset.sum_filter_add_sum_filter_not K (fun k => who k = b) (fun k => w k * x k)
      have sy := Finset.sum_filter_add_sum_filter_not K (fun k => who k = b) (fun k => w k * y k)
      unfold fib at this ⊢
      nlinarith
    have := le_zero_of_forall_pos key
    linarith
  · intro h g hg φ hφ
    rw [← Finset.sum_fiberwise_of_maps_to (g := who) (t := K.image who) (fun k hk => Finset.mem_image_of_mem who hk),
      ← Finset.sum_fiberwise_of_maps_to (g := who) (t := K.image who) (fun k hk => Finset.mem_image_of_mem who hk)]
    refine Finset.sum_le_sum fun b _ => ?_
    have e : ∀ z : κ → ℝ, ∑ k ∈ K with who k = b, w k * φ (g (who k) (z k)) =
        ∑ k ∈ fib K who b, w k * (φ ∘ g b) (z k) := fun z =>
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]; rfl
    rw [e, e]
    exact h b _ (hφ.1.comp (hg b).monotone)

theorem no_verdict_on_tradeoff_abs (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ) {a b : β}
    (ha : ∑ k ∈ fib K who a, w k * x k < ∑ k ∈ fib K who a, w k * y k)
    (hb : ∑ k ∈ fib K who b, w k * y k < ∑ k ∈ fib K who b, w k * x k) :
    ¬ PerBeing K w who x y ∧ ¬ PerBeing K w who y x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h a id chooser_id
    simp only [id] at this
    linarith
  · have := h b id chooser_id
    simp only [id] at this
    linarith

theorem perBeing_util_of_units (K : Finset κ) (w : κ → ℝ) (who : κ → β) (x y : κ → ℝ)
    (h : ∀ a : β → ℝ, (∀ b, 0 < a b) →
      ∑ k ∈ K, w k * (a (who k) * y k) ≤ ∑ k ∈ K, w k * (a (who k) * x k)) (b₀ : β) :
    ∑ k ∈ fib K who b₀, w k * y k ≤ ∑ k ∈ fib K who b₀, w k * x k := by
  have grp : ∀ (a : β → ℝ) (z : κ → ℝ), ∑ k ∈ K, w k * (a (who k) * z k) =
      ∑ b ∈ K.image who, a b * ∑ k ∈ fib K who b, w k * z k := by
    intro a z
    rw [← Finset.sum_fiberwise_of_maps_to (g := who) (t := K.image who)
      (fun k hk => Finset.mem_image_of_mem who hk)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]; ring
  by_cases hb : b₀ ∈ K.image who
  · set D : β → ℝ := fun b => ∑ k ∈ fib K who b, w k * x k - ∑ k ∈ fib K who b, w k * y k with hD
    have key : ∀ ε : ℝ, 0 < ε → -D b₀ ≤ ε * ∑ b ∈ (K.image who).erase b₀, D b := by
      intro ε hε
      have hs := h (fun b => if b = b₀ then 1 else ε) (fun b => by beta_reduce; split_ifs <;> linarith)
      rw [show (∑ k ∈ K, w k * ((if who k = b₀ then (1 : ℝ) else ε) * y k)) = _ from
          grp (fun b => if b = b₀ then 1 else ε) y,
        show (∑ k ∈ K, w k * ((if who k = b₀ then (1 : ℝ) else ε) * x k)) = _ from
          grp (fun b => if b = b₀ then 1 else ε) x,
        ← sub_nonneg, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hb] at hs
      beta_reduce at hs
      have e : ∑ b ∈ (K.image who).erase b₀, ((if b = b₀ then (1 : ℝ) else ε) * ∑ k ∈ fib K who b, w k * x k -
          (if b = b₀ then (1 : ℝ) else ε) * ∑ k ∈ fib K who b, w k * y k) =
          ε * ∑ b ∈ (K.image who).erase b₀, D b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b hb' => by
          rw [if_neg (Finset.ne_of_mem_erase hb')]; simp only [hD]; ring
      rw [e] at hs
      simp only [if_true, one_mul] at hs
      simp only [hD]
      linarith
    have := le_zero_of_forall_pos key
    simp only [hD] at this
    linarith
  · have : fib K who b₀ = ∅ := by
      ext k
      simp only [fib, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hk hw
      exact hb (hw ▸ Finset.mem_image_of_mem who hk)
    rw [this]
    simp

end Abstract

section Core

open ScaleRobust

variable {W : World} (C : Contract W)

theorem valueS_perBeing {g : Scale W} {a c : W.Being → ℝ} (hgf : ∀ b x, g.f b x = a b * x + c b) (T : ℕ)
    (φ : ℝ → ℝ) (k : C.Law) :
    valueS C g T φ k = ∑ b ∈ W.upto T, C.chance b * C.expect (fun w => φ (a b * w + c b)) k b := by
  unfold valueS Contract.expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [hgf]; ring

def ExAnteDominates (l' l : C.Law) : Prop :=
  (∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l' b) ∧
    ∃ φ, Chooser φ ∧ ∃ b, C.expect φ l b < C.expect φ l' b

variable {C}

theorem expect_of_prefersS_cuc {l l' : C.Law} (h : ∀ g ∈ Cls.set W .cuc, PrefersS C g l l') (φ : ℝ → ℝ)
    (hφ : Chooser φ) (b₀ : W.Being) : C.expect φ l' b₀ ≤ C.expect φ l b₀ := by
  classical
  obtain ⟨L, hLl, hLl', hL0⟩ : ∃ L : W.Being → ℝ, (∀ b s, |C.welfare l s b| ≤ L b) ∧
      (∀ b s, |C.welfare l' s b| ≤ L b) ∧ ∀ b, 0 ≤ L b := by
    refine ⟨fun b => ∑ t ∈ C.states, (|C.welfare l t b| + |C.welfare l' t b|), fun b s => ?_, fun b s => ?_,
      fun b => Finset.sum_nonneg fun _ _ => by positivity⟩
    all_goals
      have := Finset.single_le_sum (f := fun t => |C.welfare l t b| + |C.welfare l' t b|)
        (fun i _ => by positivity) (C.mem_states s)
      linarith [abs_nonneg (C.welfare l' s b), abs_nonneg (C.welfare l s b)]
  obtain ⟨γ, hγ0, hγ1⟩ : ∃ γ : W.Being → ℝ, γ b₀ = 0 ∧ ∀ b, b ≠ b₀ → γ b = L b₀ + L b :=
    ⟨fun b => if b = b₀ then 0 else L b₀ + L b, by simp, fun b hb => by simp [hb]⟩
  have hgf : ∀ b x, (Scale.affine (fun _ => 1) γ (fun _ => one_pos)).f b x = (fun _ => (1 : ℝ)) b * x + γ b :=
    fun _ _ => rfl
  have hgm : Scale.affine (fun _ => 1) γ (fun _ => one_pos) ∈ Cls.set W .cuc :=
    Cls.mem_cuc.2 ⟨1, γ, one_pos, fun b x => rfl⟩
  have hψ : Chooser (φ ∘ fun z => min z (L b₀)) := Chooser.comp hφ (chooser_min (L b₀))
  obtain ⟨T, hT, hTg⟩ := ((h _ hgm).and (eventually_ge_atTop (W.gen b₀))).exists
  have key := hT _ hψ
  rw [valueS_perBeing C hgf, valueS_perBeing C hgf] at key
  have hb₀ : b₀ ∈ W.upto T := W.mem_upto.2 hTg
  rw [← Finset.add_sum_erase _ _ hb₀, ← Finset.add_sum_erase _ _ hb₀] at key
  have hrest : ∀ k : C.Law, (∀ b s, |C.welfare k s b| ≤ L b) → ∑ b ∈ (W.upto T).erase b₀,
      C.chance b * C.expect (fun w => (φ ∘ fun z => min z (L b₀)) ((fun _ => (1 : ℝ)) b * w + γ b)) k b =
      ∑ b ∈ (W.upto T).erase b₀, C.chance b * C.expect (fun _ => φ (L b₀)) k b := by
    intro k hk
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne := Finset.ne_of_mem_erase hb
    congr 1
    unfold Contract.expect
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Function.comp_apply, hγ1 b hne, one_mul]
    rw [min_eq_right]
    have := hk b s
    have := neg_abs_le (C.welfare k s b)
    linarith
  have hconst : ∑ b ∈ (W.upto T).erase b₀, C.chance b * C.expect (fun _ => φ (L b₀)) l b =
      ∑ b ∈ (W.upto T).erase b₀, C.chance b * C.expect (fun _ => φ (L b₀)) l' b := rfl
  rw [hrest l hLl, hrest l' hLl', ← hconst] at key
  have hown : ∀ k : C.Law, (∀ b s, |C.welfare k s b| ≤ L b) →
      C.expect (fun w => (φ ∘ fun z => min z (L b₀)) ((fun _ => (1 : ℝ)) b₀ * w + γ b₀)) k b₀ =
        C.expect φ k b₀ := by
    intro k hk
    unfold Contract.expect
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Function.comp_apply, hγ0, one_mul, add_zero]
    rw [min_eq_left ((le_abs_self _).trans (hk b₀ s))]
  rw [hown l hLl, hown l' hLl'] at key
  have := C.chance_pos b₀
  have h2 : C.chance b₀ * C.expect φ l' b₀ ≤ C.chance b₀ * C.expect φ l b₀ := by linarith
  exact le_of_mul_le_mul_left h2 this

theorem prefersS_cuc_iff {l l' : C.Law} :
    (∀ g ∈ Cls.set W .cuc, PrefersS C g l l') ↔ ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b := by
  constructor
  · intro h φ hφ b
    exact expect_of_prefersS_cuc h φ hφ b
  · intro h g hg
    obtain ⟨a, c, ha, hgf⟩ := Cls.mem_cuc.1 hg
    refine Filter.Eventually.of_forall fun T φ hφ => ?_
    rw [valueS_perBeing C (a := fun _ => a) hgf, valueS_perBeing C (a := fun _ => a) hgf]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (h _ (Chooser.comp_affine hφ ha.le (c b)) b) (C.chance_pos b).le

theorem superiorS_cnc_of_dominates {l l' : C.Law} (h : ExAnteDominates C l' l) {g : Scale W}
    (hg : g ∈ Cls.set W .cnc) : SuperiorS C g l' l := by
  obtain ⟨a, c, ha, hgf⟩ := Cls.mem_cnc.1 hg
  obtain ⟨hw, φ₀, hφ₀, b₀, hb₀⟩ := h
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, ?_⟩
  · rw [valueS_perBeing C hgf, valueS_perBeing C hgf]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hw _ (Chooser.comp_affine hφ (ha b).le (c b)) b) (C.chance_pos b).le
  · refine ⟨fun z => φ₀ ((a b₀)⁻¹ * z + -((a b₀)⁻¹ * c b₀)),
      Chooser.comp_affine hφ₀ (inv_nonneg.2 (ha b₀).le) _, ?_⟩
    refine Filter.eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩
    rw [valueS_perBeing C hgf, valueS_perBeing C hgf]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (hw _ (Chooser.comp_affine (Chooser.comp_affine hφ₀ (inv_nonneg.2 (ha b₀).le) _) (ha b).le (c b)) b)
      (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    have e : ∀ k : C.Law, C.expect (fun w => (fun z => φ₀ ((a b₀)⁻¹ * z + -((a b₀)⁻¹ * c b₀)))
        (a b₀ * w + c b₀)) k b₀ = C.expect φ₀ k b₀ := by
      intro k
      unfold Contract.expect
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      beta_reduce
      congr 1
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (ha b₀).ne', one_mul]
      ring
    rw [e, e]
    exact hb₀

theorem rejected_cuc_iff {l : C.Law} :
    RejectedUnder C (Cls.set W .cuc) l ↔ ∃ l' ∈ C.feasible, ExAnteDominates C l' l := by
  constructor
  · rintro ⟨l', hl', hs⟩
    refine ⟨l', hl', fun φ hφ b => expect_of_prefersS_cuc (fun g hg => (hs g hg).1) φ hφ b, ?_⟩
    obtain ⟨-, φ, hφ, hev⟩ := hs (Scale.ident W) (Cls.ident_mem .cuc)
    obtain ⟨T, hT⟩ := hev.exists
    have hid : ∀ b x, (Scale.ident W).f b x = (fun _ => (1 : ℝ)) b * x + (fun _ => (0 : ℝ)) b := by
      intro b x; simp [Scale.ident]
    rw [valueS_perBeing C hid, valueS_perBeing C hid] at hT
    have e : (fun w => φ ((fun _ => (1 : ℝ)) (0 : ℕ) * w + 0)) = φ := by funext w; simp
    by_contra hno
    push_neg at hno
    have : ∑ b ∈ W.upto T, C.chance b * C.expect (fun w => φ ((fun _ => (1 : ℝ)) b * w + (fun _ => (0 : ℝ)) b)) l' b
        ≤ ∑ b ∈ W.upto T, C.chance b *
          C.expect (fun w => φ ((fun _ => (1 : ℝ)) b * w + (fun _ => (0 : ℝ)) b)) l b := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
      have h1 : (fun w => φ ((fun _ => (1 : ℝ)) b * w + (fun _ => (0 : ℝ)) b)) = φ := by funext w; simp
      rw [h1]
      exact hno φ hφ b
    linarith
  · rintro ⟨l', hl', hd⟩
    exact ⟨l', hl', fun g hg => superiorS_cnc_of_dominates hd (Cls.cuc_sub_cnc hg)⟩

theorem rejected_cnc_iff {l : C.Law} :
    RejectedUnder C (Cls.set W .cnc) l ↔ ∃ l' ∈ C.feasible, ExAnteDominates C l' l := by
  constructor
  · intro h
    exact rejected_cuc_iff.1 (rejectedUnder_mono Cls.cuc_sub_cnc h)
  · rintro ⟨l', hl', hd⟩
    exact ⟨l', hl', fun g hg => superiorS_cnc_of_dominates hd hg⟩

theorem no_verdict_on_tradeoff {l l' : C.Law} {a b : W.Being} (ha : C.expect id l a < C.expect id l' a)
    (hb : C.expect id l' b < C.expect id l b) :
    ¬ (∀ g ∈ Cls.set W .cuc, SuperiorS C g l l') ∧ ¬ (∀ g ∈ Cls.set W .cuc, SuperiorS C g l' l) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := expect_of_prefersS_cuc (fun g hg => (h g hg).1) id chooser_id a
    linarith
  · have := expect_of_prefersS_cuc (fun g hg => (h g hg).1) id chooser_id b
    linarith

theorem value_eq_positions (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ p ∈ C.states ×ˢ W.upto T, (C.prob p.1 * C.chance p.2) * φ (C.welfare l p.1 p.2) := by
  rw [Finset.sum_product]
  rfl

theorem olcAt_iff (T : ℕ) (l l' : C.Law) :
    (∀ ψ : ℝ → ℝ, StrictMono ψ → ∀ φ, Chooser φ → C.value T (φ ∘ ψ) l' ≤ C.value T (φ ∘ ψ) l) ↔
    ∀ f : ℝ → ℝ, Monotone f → C.value T f l' ≤ C.value T f l := by
  simp only [value_eq_positions]
  exact levelOnly_iff _ _ _ _

end Core

end ScaleKinds
end Lex
