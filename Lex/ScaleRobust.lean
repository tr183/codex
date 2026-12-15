import Lex.CostlyTransfers

open Finset Filter

namespace Lex
namespace ScaleRobust

structure Scale (W : World) where
  f : W.Being → ℝ → ℝ
  mono : ∀ b, StrictMono (f b)

variable {W : World}

theorem affine_strictMono {a : ℝ} (ha : 0 < a) (c : ℝ) : StrictMono fun x : ℝ => a * x + c :=
  fun x y h => by have := mul_lt_mul_of_pos_left h ha; linarith

namespace Scale

def ident (W : World) : Scale W := ⟨fun _ x => x, fun _ => strictMono_id⟩

def affine (a c : W.Being → ℝ) (ha : ∀ b, 0 < a b) : Scale W :=
  ⟨fun b x => a b * x + c b, fun b => affine_strictMono (ha b) (c b)⟩

end Scale

inductive Cls
  | idc | cfc | cuc | olc | cnc | onc
  deriving DecidableEq, Repr

namespace Cls

def set (W : World) : Cls → Set (Scale W)
  | idc => {g | ∀ b x, g.f b x = x}
  | cfc => {g | ∃ α γ : ℝ, 0 < α ∧ ∀ b x, g.f b x = α * x + γ}
  | cuc => {g | ∃ (α : ℝ) (γ : W.Being → ℝ), 0 < α ∧ ∀ b x, g.f b x = α * x + γ b}
  | olc => {g | ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ ∀ b x, g.f b x = ψ x}
  | cnc => {g | ∃ α γ : W.Being → ℝ, (∀ b, 0 < α b) ∧ ∀ b x, g.f b x = α b * x + γ b}
  | onc => Set.univ

def le : Cls → Cls → Prop
  | idc, _ => True
  | cfc, k => k ≠ idc
  | cuc, k => k = cuc ∨ k = cnc ∨ k = onc
  | olc, k => k = olc ∨ k = onc
  | cnc, k => k = cnc ∨ k = onc
  | onc, k => k = onc

theorem mem_idc {g : Scale W} : g ∈ set W idc ↔ ∀ b x, g.f b x = x := Iff.rfl
theorem mem_cfc {g : Scale W} : g ∈ set W cfc ↔ ∃ α γ : ℝ, 0 < α ∧ ∀ b x, g.f b x = α * x + γ := Iff.rfl
theorem mem_cuc {g : Scale W} :
    g ∈ set W cuc ↔ ∃ (α : ℝ) (γ : W.Being → ℝ), 0 < α ∧ ∀ b x, g.f b x = α * x + γ b := Iff.rfl
theorem mem_olc {g : Scale W} : g ∈ set W olc ↔ ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ ∀ b x, g.f b x = ψ x := Iff.rfl
theorem mem_cnc {g : Scale W} :
    g ∈ set W cnc ↔ ∃ α γ : W.Being → ℝ, (∀ b, 0 < α b) ∧ ∀ b x, g.f b x = α b * x + γ b := Iff.rfl

theorem idc_sub_cfc : set W idc ⊆ set W cfc := fun g hg =>
  mem_cfc.2 ⟨1, 0, one_pos, fun b x => by rw [mem_idc.1 hg b x]; ring⟩

theorem cfc_sub_cuc : set W cfc ⊆ set W cuc := fun _ hg => by
  obtain ⟨α, γ, hα, h⟩ := mem_cfc.1 hg
  exact mem_cuc.2 ⟨α, fun _ => γ, hα, h⟩

theorem cuc_sub_cnc : set W cuc ⊆ set W cnc := fun _ hg => by
  obtain ⟨α, γ, hα, h⟩ := mem_cuc.1 hg
  exact mem_cnc.2 ⟨fun _ => α, γ, fun _ => hα, h⟩

theorem cfc_sub_olc : set W cfc ⊆ set W olc := fun _ hg => by
  obtain ⟨α, γ, hα, h⟩ := mem_cfc.1 hg
  exact mem_olc.2 ⟨fun x => α * x + γ, affine_strictMono hα γ, h⟩

theorem sub_onc (k : Cls) : set W k ⊆ set W onc := fun _ _ => Set.mem_univ _

theorem set_mono {k k' : Cls} (h : le k k') : set W k ⊆ set W k' := by
  have a := idc_sub_cfc (W := W)
  have b := cfc_sub_cuc (W := W)
  have c := cuc_sub_cnc (W := W)
  have d := cfc_sub_olc (W := W)
  cases k <;> cases k' <;> simp only [le, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, or_false,
    or_self, or_true] at h <;>
    first
    | exact subset_rfl
    | exact sub_onc _
    | exact a
    | exact b
    | exact c
    | exact d
    | exact b.trans c
    | exact a.trans b
    | exact (a.trans b).trans c
    | exact a.trans d

theorem ident_mem (k : Cls) : Scale.ident W ∈ set W k := by
  have h0 : Scale.ident W ∈ set W idc := mem_idc.2 fun _ _ => rfl
  cases k
  · exact h0
  · exact idc_sub_cfc h0
  · exact cfc_sub_cuc (idc_sub_cfc h0)
  · exact cfc_sub_olc (idc_sub_cfc h0)
  · exact cuc_sub_cnc (cfc_sub_cuc (idc_sub_cfc h0))
  · exact sub_onc _ h0

end Cls

variable (C : Contract W)

noncomputable def valueS (g : Scale W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (g.f b (C.welfare l s b))

def PrefersS (g : Scale W) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueS C g T φ l' ≤ valueS C g T φ l

def SuperiorS (g : Scale W) (l l' : C.Law) : Prop :=
  PrefersS C g l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueS C g T φ l' < valueS C g T φ l

def RejectedUnder (G : Set (Scale W)) (l : C.Law) : Prop :=
  ∃ l' ∈ C.feasible, ∀ g ∈ G, SuperiorS C g l' l

def Needed (l : C.Law) : Set Cls := {k | RejectedUnder C (Cls.set W k) l}

variable {C}

theorem rejectedUnder_mono {G G' : Set (Scale W)} (h : G ⊆ G') {l : C.Law} (hr : RejectedUnder C G' l) :
    RejectedUnder C G l :=
  let ⟨l', hl', hall⟩ := hr
  ⟨l', hl', fun g hg => hall g (h hg)⟩

theorem needed_lower {k k' : Cls} (h : Cls.le k k') {l : C.Law} (hk' : k' ∈ Needed C l) : k ∈ Needed C l :=
  rejectedUnder_mono (Cls.set_mono h) hk'

theorem valueS_ident {g : Scale W} (hg : ∀ b x, g.f b x = x) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    valueS C g T φ l = C.value T φ l := by
  unfold valueS Contract.value
  simp only [hg]

theorem superiorS_ident_iff {g : Scale W} (hg : ∀ b x, g.f b x = x) {l l' : C.Law} :
    SuperiorS C g l l' ↔ C.Superior l l' := by
  simp only [SuperiorS, PrefersS, Contract.Superior, Contract.Prefers, valueS_ident hg]

theorem chooser_affine {φ : ℝ → ℝ} (hφ : Chooser φ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Chooser fun w => φ (a * w + b) :=
  Chooser.comp_affine hφ ha b

theorem valueS_common_affine {g : Scale W} {α γ : ℝ} (hg : ∀ b x, g.f b x = α * x + γ) (T : ℕ) (φ : ℝ → ℝ)
    (l : C.Law) : valueS C g T φ l = C.value T (fun w => φ (α * w + γ)) l := by
  unfold valueS Contract.value
  simp only [hg]

theorem affine_inv {α γ : ℝ} (hα : 0 < α) (ψ : ℝ → ℝ) :
    (fun w => ψ (α⁻¹ * (α * w + γ) + -(α⁻¹ * γ))) = ψ := by
  funext w
  congr 1
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  ring

theorem superiorS_cfc_iff {g : Scale W} {α γ : ℝ} (hα : 0 < α) (hg : ∀ b x, g.f b x = α * x + γ)
    {l l' : C.Law} : SuperiorS C g l l' ↔ C.Superior l l' := by
  simp only [SuperiorS, PrefersS, Contract.Superior, Contract.Prefers, valueS_common_affine hg]
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨hp.mono fun T hT ψ hψ => ?_, _, chooser_affine hφ hα.le γ, hs⟩
    have := hT _ (chooser_affine hψ (inv_nonneg.2 hα.le) (-(α⁻¹ * γ)))
    simp only [affine_inv hα ψ] at this
    exact this
  · rintro ⟨hp, ψ, hψ, hs⟩
    refine ⟨hp.mono fun T hT φ hφ => hT _ (chooser_affine hφ hα.le γ), _,
      chooser_affine hψ (inv_nonneg.2 hα.le) (-(α⁻¹ * γ)), ?_⟩
    simp only [affine_inv hα ψ]
    exact hs

theorem rejected_cfc_iff {l : C.Law} :
    RejectedUnder C (Cls.set W .cfc) l ↔ ∃ l' ∈ C.feasible, C.Superior l' l := by
  constructor
  · rintro ⟨l', hl', h⟩
    exact ⟨l', hl', (superiorS_ident_iff (fun _ _ => rfl)).1 (h _ (Cls.ident_mem .cfc))⟩
  · rintro ⟨l', hl', h⟩
    refine ⟨l', hl', fun g hg => ?_⟩
    obtain ⟨α, γ, hα, hg'⟩ := Cls.mem_cfc.1 hg
    exact (superiorS_cfc_iff hα hg').2 h

theorem rejected_idc_iff {l : C.Law} :
    RejectedUnder C (Cls.set W .idc) l ↔ ∃ l' ∈ C.feasible, C.Superior l' l := by
  constructor
  · rintro ⟨l', hl', h⟩
    exact ⟨l', hl', (superiorS_ident_iff (fun _ _ => rfl)).1 (h _ (Cls.ident_mem .idc))⟩
  · rintro ⟨l', hl', h⟩
    exact ⟨l', hl', fun g hg => (superiorS_ident_iff (Cls.mem_idc.1 hg)).2 h⟩

theorem not_justified_iff_rejected_cfc {l : C.Law} (hl : l ∈ C.feasible) :
    ¬ C.Justified l ↔ RejectedUnder C (Cls.set W .cfc) l := by
  rw [rejected_cfc_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨hl, fun l' hl' => hc l' hl'⟩
  · rintro ⟨l', hl', h⟩ hj
    exact hj.2 l' hl' h

theorem needed_cfc_of_not_justified {l : C.Law} (hl : l ∈ C.feasible) (h : ¬ C.Justified l) :
    Cls.cfc ∈ Needed C l :=
  (not_justified_iff_rejected_cfc hl).1 h

theorem valueS_cuc {g : Scale W} {α : ℝ} {γ : W.Being → ℝ} (hg : ∀ b x, g.f b x = α * x + γ b) (T : ℕ)
    (l : C.Law) :
    valueS C g T id l = α * C.value T id l + ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * γ b := by
  unfold valueS Contract.value
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hg, id]
  ring

theorem util_cuc_iff {g : Scale W} {α : ℝ} {γ : W.Being → ℝ} (hα : 0 < α) (hg : ∀ b x, g.f b x = α * x + γ b)
    {l l' : C.Law} :
    (∀ᶠ T in atTop, valueS C g T id l' < valueS C g T id l) ↔ ∀ᶠ T in atTop, C.value T id l' < C.value T id l := by
  simp only [valueS_cuc hg]
  constructor <;> refine fun h => h.mono fun T hT => ?_
  · have := (add_lt_add_iff_right _).1 hT
    exact lt_of_mul_lt_mul_left this hα.le
  · exact (add_lt_add_iff_right _).2 (mul_lt_mul_of_pos_left hT hα)

theorem util_cuc_le_iff {g : Scale W} {α : ℝ} {γ : W.Being → ℝ} (hα : 0 < α) (hg : ∀ b x, g.f b x = α * x + γ b)
    {l l' : C.Law} :
    (∀ᶠ T in atTop, valueS C g T id l' ≤ valueS C g T id l) ↔ ∀ᶠ T in atTop, C.value T id l' ≤ C.value T id l := by
  simp only [valueS_cuc hg]
  constructor <;> refine fun h => h.mono fun T hT => ?_
  · have := (add_le_add_iff_right _).1 hT
    exact le_of_mul_le_mul_left this hα
  · exact (add_le_add_iff_right _).2 (mul_le_mul_of_nonneg_left hT hα.le)

variable (C) in

def MaximinWeak (g : Scale W) (T : ℕ) (l l' : C.Law) : Prop :=
  ∀ s, ∀ b ∈ W.upto T, ∃ s', ∃ b' ∈ W.upto T, g.f b' (C.welfare l' s' b') ≤ g.f b (C.welfare l s b)

variable (C) in

def MaximinStrict (g : Scale W) (T : ℕ) (l l' : C.Law) : Prop :=
  ∃ s', ∃ b' ∈ W.upto T, ∀ s, ∀ b ∈ W.upto T, g.f b' (C.welfare l' s' b') < g.f b (C.welfare l s b)

theorem maximinWeak_olc_iff {g : Scale W} {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hg : ∀ b x, g.f b x = ψ x) (T : ℕ)
    (l l' : C.Law) : MaximinWeak C g T l l' ↔ MaximinWeak C (Scale.ident W) T l l' := by
  simp only [MaximinWeak, hg, Scale.ident, hψ.le_iff_le]

theorem maximinStrict_olc_iff {g : Scale W} {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hg : ∀ b x, g.f b x = ψ x) (T : ℕ)
    (l l' : C.Law) : MaximinStrict C g T l l' ↔ MaximinStrict C (Scale.ident W) T l l' := by
  simp only [MaximinStrict, hg, Scale.ident, hψ.lt_iff_lt]

theorem insure_prefersS_cnc [Nonempty C.State] {g : Scale W} {a c : W.Being → ℝ}
    (hg : ∀ b x, g.f b x = a b * x + c b) {l l' : C.Law}
    (hins : ∀ s b, C.welfare l' s b = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' b) / Contract.mass C) :
    PrefersS C g l' l := by
  have hM : 0 < Contract.mass C :=
    Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  unfold valueS
  rw [Finset.sum_comm (s := C.states), Finset.sum_comm (s := C.states)]
  refine Finset.sum_le_sum fun b _ => ?_
  have hJ := Contract.jensen_states (C := C) hφ.2 (fun s => a b * C.welfare l s b + c b)
  beta_reduce at hJ
  have e : ∑ s ∈ C.states, C.prob s * (a b * C.welfare l s b + c b) =
      a b * ∑ s ∈ C.states, C.prob s * C.welfare l s b + c b * Contract.mass C := by
    unfold Contract.mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have key : (∑ s ∈ C.states, C.prob s * (a b * C.welfare l s b + c b)) / Contract.mass C =
      a b * ((∑ s ∈ C.states, C.prob s * C.welfare l s b) / Contract.mass C) + c b := by
    rw [e, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hM.ne']
  rw [key] at hJ
  have lhs : ∑ s ∈ C.states, C.prob s * C.chance b * φ (g.f b (C.welfare l s b)) =
      C.chance b * ∑ s ∈ C.states, C.prob s * φ (a b * C.welfare l s b + c b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hg]; ring
  have rhs : ∑ s ∈ C.states, C.prob s * C.chance b * φ (g.f b (C.welfare l' s b)) =
      C.chance b * (Contract.mass C *
        φ (a b * ((∑ s ∈ C.states, C.prob s * C.welfare l s b) / Contract.mass C) + c b)) := by
    have hs : ∀ s, C.prob s * C.chance b * φ (g.f b (C.welfare l' s b)) =
        C.chance b * φ (a b * ((∑ s ∈ C.states, C.prob s * C.welfare l s b) / Contract.mass C) + c b) *
          C.prob s := fun s => by rw [hg, hins]; ring
    rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.mul_sum]
    have hm : ∑ s ∈ C.states, C.prob s = Contract.mass C := rfl
    rw [hm]
    ring
  rw [lhs, rhs]
  exact mul_le_mul_of_nonneg_left hJ (C.chance_pos b).le

theorem superiorS_cnc_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b)
    (hs : ∃ b, C.expect id l' b < C.expect id l b) {g : Scale W} (hg : g ∈ Cls.set W .cnc) : SuperiorS C g l l' := by
  obtain ⟨a, c, ha, hgf⟩ := Cls.mem_cnc.1 hg
  have hval : ∀ T φ k, valueS C g T φ k =
      ∑ b ∈ W.upto T, C.chance b * C.expect (fun w => φ (a b * w + c b)) k b := by
    intro T φ k
    unfold valueS Contract.expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hgf]; ring
  have hexp : ∀ k b, C.expect (fun w => id (a b * w + c b)) k b = a b * C.expect id k b + c b * Contract.mass C := by
    intro k b
    unfold Contract.expect Contract.mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [hval, hval]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (h _ (chooser_affine hφ (ha b).le (c b)) b) (C.chance_pos b).le
  · obtain ⟨b₀, hb₀⟩ := hs
    refine Filter.eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩
    rw [hval, hval]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (h _ (chooser_affine chooser_id (ha b).le (c b)) b) (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    rw [hexp, hexp]
    have := mul_lt_mul_of_pos_left hb₀ (ha b₀)
    linarith

theorem valueS_id_sub_affine {S : Finset W.Being} {l l' : C.Law}
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {a : W.Being → ℝ} (ha : ∀ b, 0 < a b) {T : ℕ}
    (hT : S ⊆ W.upto T) :
    valueS C (Scale.affine a (fun _ => 0) ha) T id l' - valueS C (Scale.affine a (fun _ => 0) ha) T id l =
      ∑ b ∈ S, C.chance b * a b *
        ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b) := by
  unfold valueS
  rw [Finset.sum_comm (s := C.states), Finset.sum_comm (s := C.states), ← Finset.sum_sub_distrib]
  have hF : ∀ b, (∑ s ∈ C.states, C.prob s * C.chance b *
        id ((Scale.affine a (fun _ => 0) ha).f b (C.welfare l' s b))) -
      (∑ s ∈ C.states, C.prob s * C.chance b * id ((Scale.affine a (fun _ => 0) ha).f b (C.welfare l s b))) =
      C.chance b * a b * ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b) := by
    intro b
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [Scale.affine, id]; ring
  simp only [hF]
  symm
  refine Finset.sum_subset hT fun b _ hb => ?_
  rw [Finset.sum_eq_zero fun s _ => by rw [hS s b hb, sub_self, mul_zero], mul_zero]

theorem cnc_robust_no_loser {S : Finset W.Being} {l l' : C.Law}
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (hP : ∀ g ∈ Cls.set W .cnc, PrefersS C g l' l) :
    ∀ b ∈ S, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b := by
  classical
  intro b₀ hb₀
  set D : W.Being → ℝ := fun b => ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b) with hD
  have hDeq : ∀ b, D b = ∑ s ∈ C.states, C.prob s * C.welfare l' s b -
      ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b => by
    simp only [hD, mul_sub, Finset.sum_sub_distrib]
  by_contra hc
  push Not at hc
  have hx : C.chance b₀ * D b₀ < 0 := mul_neg_of_pos_of_neg (C.chance_pos b₀) (by rw [hDeq]; linarith)
  set x := C.chance b₀ * D b₀ with hxdef
  set R := ∑ b ∈ S.erase b₀, C.chance b * |D b| with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (abs_nonneg _)
  set ε := -x / (2 * (R + 1)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have hεR : ε * (R + 1) = -x / 2 := by rw [hε]; field_simp
  set a : W.Being → ℝ := fun b => if b = b₀ then 1 else ε with ha
  have hapos : ∀ b, 0 < a b := fun b => by simp only [ha]; split_ifs <;> linarith
  have hmem : Scale.affine a (fun _ => 0) hapos ∈ Cls.set W .cnc := Cls.mem_cnc.2 ⟨a, fun _ => 0, hapos, fun _ _ => rfl⟩
  have hev : ∀ᶠ T in atTop, S ⊆ W.upto T :=
    Filter.eventually_atTop.2 ⟨S.sup W.gen, fun T hT b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩
  obtain ⟨T, hT, hST⟩ := ((hP _ hmem).and hev).exists
  have hle := hT id chooser_id
  have hdiff := valueS_id_sub_affine (C := C) hS hapos hST
  have hsum : ∑ b ∈ S, C.chance b * a b * D b ≤ x + ε * R := by
    rw [← Finset.add_sum_erase S _ hb₀]
    have h1 : C.chance b₀ * a b₀ * D b₀ = x := by simp [ha, hxdef]
    have h2 : ∑ b ∈ S.erase b₀, C.chance b * a b * D b ≤ ε * R := by
      rw [hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
      simp only [ha, hne, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left (le_abs_self (D b)) (mul_nonneg (C.chance_pos b).le hεpos.le)
      linarith
    rw [h1]
    linarith
  have hεR' : ε * R ≤ -x / 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : R ≤ R + 1) hεpos.le
    linarith
  have hneg : valueS C (Scale.affine a (fun _ => 0) hapos) T id l' -
      valueS C (Scale.affine a (fun _ => 0) hapos) T id l < 0 := by
    rw [hdiff]; exact lt_of_le_of_lt hsum (by linarith)
  linarith

theorem superiorS_of_paretoBetter {l l' : C.Law} (h : C.ParetoBetter l l') (g : Scale W) : SuperiorS C g l l' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 ((g.mono b).monotone (h.1 s b))) (Contract.weight_pos (C := C) s b).le
  · obtain ⟨s, b, hb⟩ := h.2
    refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
    refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left ((g.mono c).monotone (h.1 s' c)) (Contract.weight_pos (C := C) s' c).le)
      ⟨s, C.mem_states s, ?_⟩
    refine Finset.sum_lt_sum (fun c _ =>
      mul_le_mul_of_nonneg_left ((g.mono c).monotone (h.1 s c)) (Contract.weight_pos (C := C) s c).le) ?_
    exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left (g.mono b hb) (Contract.weight_pos (C := C) s b)⟩

theorem rejected_onc_of_pareto {l l' : C.Law} (hl' : l' ∈ C.feasible) (h : C.ParetoBetter l' l) :
    RejectedUnder C (Cls.set W .onc) l :=
  ⟨l', hl', fun g _ => superiorS_of_paretoBetter h g⟩

theorem needed_all_of_pareto {l l' : C.Law} (hl' : l' ∈ C.feasible) (h : C.ParetoBetter l' l) (k : Cls) :
    k ∈ Needed C l :=
  rejectedUnder_mono (Cls.sub_onc k) (rejected_onc_of_pareto hl' h)

theorem rejected_onc_of_not_efficient {l : C.Law} (h : ¬ C.Efficient l) : RejectedUnder C (Cls.set W .onc) l := by
  unfold Contract.Efficient at h
  push Not at h
  obtain ⟨l', hl', hp⟩ := h
  exact rejected_onc_of_pareto hl' hp

theorem better_rejected_onc {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    RejectedUnder C (Cls.set W .onc) l :=
  rejected_onc_of_pareto hl' ⟨hle, hlt⟩

theorem costly_rejected_onc {G : Finset W.Being} {lam : ℝ} {l l' : C.Law} (hT : Contract.CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hcover : ∀ s, lam * Contract.lossOf C G l l' s ≤ Contract.gainOf C G l l' s)
    (hgt : ∃ s, lam * Contract.lossOf C G l l' s < Contract.gainOf C G l l' s) :
    RejectedUnder C (Cls.set W .onc) l := by
  obtain ⟨l'', hl'', hp⟩ := Contract.costly_pareto hT hlam hl hl' hout hcover hgt
  exact rejected_onc_of_pareto hl'' hp

theorem pd_rejected_cfc {l l' : C.Law} {x y : W.Being} {t : C.State → ℝ} (hl' : l' ∈ C.feasible) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y)
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x - t s) (hy : ∀ s, C.welfare l' s y = C.welfare l s y + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare l s y ≤ C.welfare l s x - t s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare l s y + t s ≤ C.welfare l s x - t s) :
    RejectedUnder C (Cls.set W .cfc) l :=
  rejected_cfc_iff.2 ⟨l', hl', Contract.transfer_superior hxy hch hx hy ht hmeans hrest hpos⟩

def V2 (φ : ℝ → ℝ) (x y : ℝ) : ℝ := φ x + φ y

theorem pd_every {φ : ℝ → ℝ} (hφ : Chooser φ) : V2 φ 2 0 ≤ V2 φ 1 1 := by
  have := hφ.2.2 (Set.mem_univ (2 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  norm_num at this
  unfold V2
  linarith

theorem pd_not_cuc :
    (∀ φ, Chooser φ → V2 φ 2 0 ≤ V2 φ 1 1) ∧ V2 (fun z => min z 1) 2 0 < V2 (fun z => min z 1) 1 1 ∧
      V2 (fun z => min z 2) (1 + 0) (1 + 3) < V2 (fun z => min z 2) (2 + 0) (0 + 3) := by
  refine ⟨fun φ hφ => pd_every hφ, ?_, ?_⟩ <;> norm_num [V2]

theorem pd_not_olc : StrictMono (fun z : ℝ => z ^ 3) ∧ V2 id ((1 : ℝ) ^ 3) ((1 : ℝ) ^ 3) < V2 id ((2 : ℝ) ^ 3) ((0 : ℝ) ^ 3) :=
  ⟨Odd.strictMono_pow ⟨1, by norm_num⟩, by norm_num [V2]⟩

theorem util_not_olc :
    V2 id 2 0 < V2 id 1 (3 / 2) ∧ V2 id ((1 : ℝ) ^ 3) ((3 / 2 : ℝ) ^ 3) < V2 id ((2 : ℝ) ^ 3) ((0 : ℝ) ^ 3) := by
  constructor <;> norm_num [V2]

theorem maximin_not_cuc : min (2 : ℝ) 0 < min 1 1 ∧ min ((1 : ℝ) + 0) (1 + 5) < min ((2 : ℝ) + 0) (0 + 5) := by
  constructor <;> norm_num

theorem util_not_cnc : V2 id 2 0 < V2 id 0 3 ∧ V2 id (3 * 0) (1 * 3) < V2 id (3 * 2) (1 * 0) := by
  constructor <;> norm_num [V2]

theorem insurance_not_onc :
    (∀ φ, Chooser φ → V2 φ 2 0 ≤ V2 φ 1 1) ∧ V2 id ((1 : ℝ) ^ 3) ((1 : ℝ) ^ 3) < V2 id ((2 : ℝ) ^ 3) ((0 : ℝ) ^ 3) :=
  ⟨fun _ hφ => pd_every hφ, by norm_num [V2]⟩

end ScaleRobust
end Lex
