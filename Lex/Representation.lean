import Lex.Assemble
import Lex.Axioms

open Finset Filter

namespace Lex.Representation

open Contract (Sorted chord_bound netGain Regressive value_id_sub value_sub_le_of_regressive prefers_of_regressive
  netGain_nonpos_of_prefers value_min_lt_of_regressive superior_iff_of_regressive not_justified_of_regressive
  value_congr superior_irrefl mass not_superior_of_floor justified_of_floor copies_mul_chance chance_eq_of_human)

variable {W : World} {C : Contract W}

theorem superior_of_same {l l₁ l₂ : C.Law} (h : ∀ s b, C.welfare l₂ s b = C.welfare l₁ s b)
    (hs : C.Superior l l₂) : C.Superior l l₁ := by
  refine ⟨hs.1.mono fun T hT φ hφ => ?_, ?_⟩
  · rw [← value_congr h T φ]; exact hT φ hφ
  · obtain ⟨φ, hφ, hev⟩ := hs.2
    exact ⟨φ, hφ, hev.mono fun T hT => by rw [← value_congr h T φ]; exact hT⟩

def Voter (W : World) (vote : W.Right) (b : W.Being) : Prop :=
  W.gen b = 0 ∧ W.party b ∧ W.capable b vote

theorem animal_not_voter (vote : W.Right) {b : W.Being} (hb : W.kind b = .animal) : ¬ Voter W vote b :=
  fun h => W.animal_not_party b hb h.2.1

theorem later_not_voter (vote : W.Right) {b : W.Being} (hb : W.gen b ≠ 0) : ¬ Voter W vote b :=
  fun h => hb h.1

theorem incapable_not_voter (vote : W.Right) {b : W.Being} (hb : ¬ W.capable b vote) : ¬ Voter W vote b :=
  fun h => hb h.2.2

def MajorityFor (C : Contract W) (V : Finset W.Being) (l l' : C.Law) : Prop :=
  V.card < 2 * (V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card

open Classical in

def Grouped (C : Contract W) (P : W.Being → Prop) (l : C.Law) (fP fQ : C.State → ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if P b then fP s else fQ s

open Classical in

noncomputable def wIn (C : Contract W) (P : W.Being → Prop) (T : ℕ) : ℝ :=
  ∑ b ∈ (W.upto T).filter P, C.chance b

open Classical in

noncomputable def wOut (C : Contract W) (P : W.Being → Prop) (T : ℕ) : ℝ :=
  ∑ b ∈ (W.upto T).filter (fun b => ¬ P b), C.chance b

noncomputable def expect (C : Contract W) (f : C.State → ℝ) : ℝ := ∑ s ∈ C.states, C.prob s * f s

theorem mass_pos [Nonempty C.State] : 0 < mass C :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩

theorem expect_const (x : ℝ) : expect C (fun _ => x) = x * mass C := by
  unfold expect mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem wIn_nonneg (P : W.Being → Prop) (T : ℕ) : 0 ≤ wIn C P T :=
  Finset.sum_nonneg fun b _ => (C.chance_pos b).le

theorem wOut_nonneg (P : W.Being → Prop) (T : ℕ) : 0 ≤ wOut C P T :=
  Finset.sum_nonneg fun b _ => (C.chance_pos b).le

open Classical in

theorem netGain_grouped {P : W.Being → Prop} {l l' : C.Law} {fP fQ fP' fQ' : C.State → ℝ}
    (h : Grouped C P l fP fQ) (h' : Grouped C P l' fP' fQ') (T : ℕ) :
    netGain C l l' T = wIn C P T * expect C (fun s => fP s - fP' s) +
      wOut C P T * expect C (fun s => fQ s - fQ' s) := by
  have hs : ∀ s, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) =
      wIn C P T * (C.prob s * (fP s - fP' s)) + wOut C P T * (C.prob s * (fQ s - fQ' s)) := by
    intro s
    unfold wIn wOut
    rw [← Finset.sum_filter_add_sum_filter_not (W.upto T) P, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := (Finset.mem_filter.1 hb).2
      rw [h s b, h' s b, ite_eq_left hb', ite_eq_left hb']; ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := (Finset.mem_filter.1 hb).2
      rw [h s b, h' s b, ite_eq_right hb', ite_eq_right hb']; ring
  unfold netGain expect
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

def GroupOrdered {σ : Type*} (fP fQ fP' fQ' : σ → ℝ) (m : ℝ) : Prop :=
  ∀ s, Sorted m (fP s) (fP' s) ∧ Sorted m (fQ s) (fQ' s)

open Classical in

theorem regressive_of_grouped {P : W.Being → Prop} {l l' : C.Law} {fP fQ fP' fQ' : C.State → ℝ} {m : ℝ}
    (h : Grouped C P l fP fQ) (h' : Grouped C P l' fP' fQ') (ho : GroupOrdered fP fQ fP' fQ' m) :
    Regressive C l l' m := by
  intro s b
  rw [h s b, h' s b]
  by_cases hb : P b
  · rw [ite_eq_left hb, ite_eq_left hb]; exact (ho s).1
  · rw [ite_eq_right hb, ite_eq_right hb]; exact (ho s).2

theorem superior_iff_grouped {P : W.Being → Prop} {l l' : C.Law} {fP fQ fP' fQ' : C.State → ℝ}
    (h : Grouped C P l fP fQ) (h' : Grouped C P l' fP' fQ') {m : ℝ} (ho : GroupOrdered fP fQ fP' fQ' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop, wIn C P T * expect C (fun s => fP s - fP' s) +
      wOut C P T * expect C (fun s => fQ s - fQ' s) ≤ 0 := by
  rw [superior_iff_of_regressive (regressive_of_grouped h h' ho) hloss]
  simp only [netGain_grouped h h']

open Classical in

theorem majority_of_grouped {P : W.Being → Prop} {l l' : C.Law} {fP fQ fP' fQ' : C.State → ℝ}
    (h : Grouped C P l fP fQ) (h' : Grouped C P l' fP' fQ') (hlt : expect C fP' < expect C fP)
    {V : Finset W.Being} (hV : V.Nonempty) (hVP : ∀ b ∈ V, P b) : MajorityFor C V l l' := by
  have e : ∀ {l₀ : C.Law} {f g : C.State → ℝ}, Grouped C P l₀ f g → ∀ b ∈ V,
      C.expWelfare l₀ b = expect C f := by
    intro l₀ f g hg b hb
    unfold Contract.expWelfare expect
    exact Finset.sum_congr rfl fun s _ => by rw [hg s b, ite_eq_left (hVP b hb)]
  have hall : (V.filter fun b => C.expWelfare l' b < C.expWelfare l b) = V :=
    Finset.filter_true_of_mem fun b hb => by rw [e h b hb, e h' b hb]; exact hlt
  unfold MajorityFor
  rw [hall]
  have := Finset.card_pos.2 hV
  omega

open Classical in

structure TwoGroup (C : Contract W) (P : W.Being → Prop) (l l' : C.Law) (a c g L : ℝ) : Prop where
  le : c ≤ a
  gain : 0 ≤ g
  loss : 0 < L
  law : ∀ s b, C.welfare l s b = if P b then a + g else c - L
  alt : ∀ s b, C.welfare l' s b = if P b then a else c

theorem TwoGroup.superior_iff [Nonempty C.State] {P : W.Being → Prop} {l l' : C.Law} {a c g L : ℝ}
    (h : TwoGroup C P l l' a c g L) (hQ : ∃ b, ¬ P b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop, g * wIn C P T ≤ L * wOut C P T := by
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  have hL := h.loss
  have hg := h.gain
  have hle := h.le
  have ho : GroupOrdered (fun _ : C.State => a + g) (fun _ => c - L) (fun _ => a) (fun _ => c) c := fun _ =>
    (show Sorted c (a + g) a ∧ Sorted c (c - L) c from
      ⟨⟨fun _ => hle, fun h1 => by linarith⟩, ⟨fun h1 => by linarith, fun _ => le_rfl⟩⟩)
  have hloss : ∃ s b, C.welfare l s b < C.welfare l' s b :=
    ⟨s₀, b₀, by rw [h.law, h.alt, ite_eq_right hb₀, ite_eq_right hb₀]; linarith⟩
  rw [superior_iff_grouped h.law h.alt ho hloss]
  have e1 : expect C (fun _ => a + g - a) = g * mass C := by rw [expect_const]; ring
  have e2 : expect C (fun _ => c - L - c) = -L * mass C := by rw [expect_const]; ring
  have hm := mass_pos (C := C)
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  rw [e1, e2]
  constructor <;> intro h1 <;> nlinarith

theorem TwoGroup.majority [Nonempty C.State] {P : W.Being → Prop} {l l' : C.Law} {a c g L : ℝ}
    (h : TwoGroup C P l l' a c g L) (hg : 0 < g) {V : Finset W.Being} (hV : V.Nonempty) (hVP : ∀ b ∈ V, P b) :
    MajorityFor C V l l' := by
  refine majority_of_grouped (fP := fun _ => a + g) (fQ := fun _ => c - L) (fP' := fun _ => a)
    (fQ' := fun _ => c) h.law h.alt ?_ hV hVP
  rw [expect_const, expect_const]
  have := mass_pos (C := C)
  nlinarith

theorem majority_overridden [Nonempty C.State] {vote : W.Right} {l l' : C.Law} {a c g L : ℝ}
    (h : TwoGroup C (Voter W vote) l l' a c g L) (hg : 0 < g) (hl' : l' ∈ C.feasible)
    {V : Finset W.Being} (hV : V.Nonempty) (hVP : ∀ b ∈ V, Voter W vote b) (hQ : ∃ b, ¬ Voter W vote b)
    (hcond : ∀ᶠ T in atTop, g * wIn C (Voter W vote) T ≤ L * wOut C (Voter W vote) T) :
    MajorityFor C V l l' ∧ ¬ C.Justified l :=
  ⟨h.majority hg hV hVP, fun hj => hj.2 l' hl' ((h.superior_iff hQ).2 hcond)⟩

structure Params where
  a : ℝ
  c : ℝ
  g : ℝ
  G : ℝ
  L : ℝ
  D : ℝ
  v : ℝ
  w : ℝ
  c_le_a : c ≤ a
  g_pos : 0 < g
  G_pos : 0 < G
  L_pos : 0 < L
  D_pos : 0 < D
  v_pos : 0 < v
  w_nonneg : 0 ≤ w

structure Out where
  h : Bool
  b : Bool
  x : Bool

def Out.voter (p : Params) (o : Out) : ℝ :=
  p.a + (bif o.h then p.g else 0) + (bif o.b then p.G else 0) - (bif o.x then p.D else 0)

def Out.other (p : Params) (o : Out) : ℝ := p.c - (bif o.h then p.L else 0)

noncomputable def carried (yes no : ℝ) : Bool := decide (no < yes)

theorem carried_true {yes no : ℝ} (h : no < yes) : carried yes no = true := decide_eq_true h

theorem carried_false {yes no : ℝ} (h : yes ≤ no) : carried yes no = false := decide_eq_false (not_lt.2 h)

inductive Inst

  | majority

  | floor

  | veto

  | weighted

  | checkedVeto

noncomputable def Inst.out (p : Params) : Inst → Bool → Out
  | .majority, _ => ⟨carried p.v 0, carried p.v 0, carried 0 p.v⟩
  | .floor, _ => ⟨false, carried p.v 0, carried 0 p.v⟩
  | .veto, t => ⟨carried p.v 0 && t, carried p.v 0 && !t, carried 0 p.v⟩
  | .checkedVeto, t => ⟨carried p.v 0 && t, carried p.v 0, carried 0 p.v⟩
  | .weighted, false => ⟨carried p.v p.w, carried (p.v + p.w) 0, carried 0 (p.v + p.w)⟩
  | .weighted, true => ⟨carried (p.v + p.w) 0, carried p.v p.w, carried p.w p.v⟩

theorem out_majority (p : Params) (t : Bool) : Inst.majority.out p t = ⟨true, true, false⟩ := by
  simp only [Inst.out, carried_true p.v_pos, carried_false p.v_pos.le]

theorem out_floor (p : Params) (t : Bool) : Inst.floor.out p t = ⟨false, true, false⟩ := by
  simp only [Inst.out, carried_true p.v_pos, carried_false p.v_pos.le]

theorem out_veto (p : Params) (t : Bool) : Inst.veto.out p t = ⟨t, !t, false⟩ := by
  simp only [Inst.out, carried_true p.v_pos, carried_false p.v_pos.le, Bool.true_and]

theorem out_checked (p : Params) (t : Bool) : Inst.checkedVeto.out p t = ⟨t, true, false⟩ := by
  simp only [Inst.out, carried_true p.v_pos, carried_false p.v_pos.le, Bool.true_and]

theorem out_weighted_light (p : Params) (hw : p.w < p.v) (t : Bool) :
    Inst.weighted.out p t = ⟨true, true, false⟩ := by
  have h1 : (0 : ℝ) < p.v + p.w := by linarith [p.v_pos, p.w_nonneg]
  cases t
  · simp only [Inst.out, carried_true hw, carried_true h1, carried_false h1.le]
  · simp only [Inst.out, carried_true hw, carried_true h1, carried_false hw.le]

theorem out_weighted_tie (p : Params) (hw : p.w = p.v) (t : Bool) :
    Inst.weighted.out p t = ⟨t, !t, false⟩ := by
  have h1 : (0 : ℝ) < p.v + p.w := by linarith [p.v_pos, p.w_nonneg]
  cases t
  · simp only [Inst.out, carried_false hw.ge, carried_true h1, carried_false h1.le, Bool.not_false]
  · simp only [Inst.out, carried_false hw.ge, carried_true h1, carried_false hw.le, Bool.not_true]

theorem out_weighted_heavy (p : Params) (hw : p.v < p.w) (t : Bool) :
    Inst.weighted.out p t = ⟨t, !t, t⟩ := by
  have h1 : (0 : ℝ) < p.v + p.w := by linarith [p.v_pos, p.w_nonneg]
  cases t
  · simp only [Inst.out, carried_false hw.le, carried_true h1, carried_false h1.le, Bool.not_false]
  · simp only [Inst.out, carried_false hw.le, carried_true h1, carried_true hw, Bool.not_true]

open Classical in

def Shape (C : Contract W) (P : W.Being → Prop) (τ : W.Being) (l : C.Law) (x₁ x₀ y₁ y₀ : ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if P b then (if C.bad s τ then x₁ else x₀) else (if C.bad s τ then y₁ else y₀)

def Implements (C : Contract W) (P : W.Being → Prop) (τ : W.Being) (p : Params) (i : Inst) (l : C.Law) : Prop :=
  Shape C P τ l ((i.out p true).voter p) ((i.out p false).voter p) ((i.out p true).other p)
    ((i.out p false).other p)

section Shapes

variable {P : W.Being → Prop} {τ : W.Being} {l : C.Law}

theorem Shape.of_eq {x₁ x₀ y₁ y₀ x₁' x₀' y₁' y₀' : ℝ} (h : Shape C P τ l x₁ x₀ y₁ y₀) (e₁ : x₁ = x₁')
    (e₀ : x₀ = x₀') (f₁ : y₁ = y₁') (f₀ : y₀ = y₀') : Shape C P τ l x₁' x₀' y₁' y₀' := by
  subst e₁ e₀ f₁ f₀; exact h

open Classical in

theorem Shape.grouped {x₁ x₀ y₁ y₀ : ℝ} (h : Shape C P τ l x₁ x₀ y₁ y₀) :
    Grouped C P l (fun s => if C.bad s τ then x₁ else x₀) (fun s => if C.bad s τ then y₁ else y₀) := h

theorem Shape.in_bad {x₁ x₀ y₁ y₀ : ℝ} (h : Shape C P τ l x₁ x₀ y₁ y₀) {s : C.State} {b : W.Being} (hb : P b)
    (hs : C.bad s τ) : C.welfare l s b = x₁ := by
  classical
  rw [h s b, ite_eq_left hb, ite_eq_left hs]

theorem Shape.in_good {x₁ x₀ y₁ y₀ : ℝ} (h : Shape C P τ l x₁ x₀ y₁ y₀) {s : C.State} {b : W.Being} (hb : P b)
    (hs : ¬ C.bad s τ) : C.welfare l s b = x₀ := by
  classical
  rw [h s b, ite_eq_left hb, ite_eq_right hs]

theorem Shape.out_bad {x₁ x₀ y₁ y₀ : ℝ} (h : Shape C P τ l x₁ x₀ y₁ y₀) {s : C.State} {b : W.Being}
    (hb : ¬ P b) (hs : C.bad s τ) : C.welfare l s b = y₁ := by
  classical
  rw [h s b, ite_eq_right hb, ite_eq_left hs]

theorem Shape.out_good {x₁ x₀ y₁ y₀ : ℝ} (h : Shape C P τ l x₁ x₀ y₁ y₀) {s : C.State} {b : W.Being}
    (hb : ¬ P b) (hs : ¬ C.bad s τ) : C.welfare l s b = y₀ := by
  classical
  rw [h s b, ite_eq_right hb, ite_eq_right hs]

theorem Implements.shape_majority {p : Params} (h : Implements C P τ p .majority l) :
    Shape C P τ l (p.a + p.g + p.G) (p.a + p.g + p.G) (p.c - p.L) (p.c - p.L) :=
  Shape.of_eq h (by simp [out_majority, Out.voter]) (by simp [out_majority, Out.voter])
    (by simp [out_majority, Out.other]) (by simp [out_majority, Out.other])

theorem Implements.shape_floor {p : Params} (h : Implements C P τ p .floor l) :
    Shape C P τ l (p.a + p.G) (p.a + p.G) p.c p.c :=
  Shape.of_eq h (by simp [out_floor, Out.voter]) (by simp [out_floor, Out.voter])
    (by simp [out_floor, Out.other]) (by simp [out_floor, Out.other])

theorem Implements.shape_veto {p : Params} (h : Implements C P τ p .veto l) :
    Shape C P τ l (p.a + p.g) (p.a + p.G) (p.c - p.L) p.c :=
  Shape.of_eq h (by simp [out_veto, Out.voter]) (by simp [out_veto, Out.voter])
    (by simp [out_veto, Out.other]) (by simp [out_veto, Out.other])

theorem Implements.shape_checked {p : Params} (h : Implements C P τ p .checkedVeto l) :
    Shape C P τ l (p.a + p.g + p.G) (p.a + p.G) (p.c - p.L) p.c :=
  Shape.of_eq h (by simp [out_checked, Out.voter]) (by simp [out_checked, Out.voter])
    (by simp [out_checked, Out.other]) (by simp [out_checked, Out.other])

theorem Implements.shape_heavy {p : Params} (hw : p.v < p.w) (h : Implements C P τ p .weighted l) :
    Shape C P τ l (p.a + p.g - p.D) (p.a + p.G) (p.c - p.L) p.c :=
  Shape.of_eq h (by simp [out_weighted_heavy p hw, Out.voter]) (by simp [out_weighted_heavy p hw, Out.voter])
    (by simp [out_weighted_heavy p hw, Out.other]) (by simp [out_weighted_heavy p hw, Out.other])

theorem Implements.shape_light {p : Params} (hw : p.w < p.v) (h : Implements C P τ p .weighted l) :
    Shape C P τ l (p.a + p.g + p.G) (p.a + p.g + p.G) (p.c - p.L) (p.c - p.L) :=
  Shape.of_eq h (by simp [out_weighted_light p hw, Out.voter]) (by simp [out_weighted_light p hw, Out.voter])
    (by simp [out_weighted_light p hw, Out.other]) (by simp [out_weighted_light p hw, Out.other])

theorem Implements.shape_tie {p : Params} (hw : p.w = p.v) (h : Implements C P τ p .weighted l) :
    Shape C P τ l (p.a + p.g) (p.a + p.G) (p.c - p.L) p.c :=
  Shape.of_eq h (by simp [out_weighted_tie p hw, Out.voter]) (by simp [out_weighted_tie p hw, Out.voter])
    (by simp [out_weighted_tie p hw, Out.other]) (by simp [out_weighted_tie p hw, Out.other])

end Shapes

open Classical in

noncomputable def trusteeBad (C : Contract W) (τ : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (if C.bad s τ then 1 else 0)

open Classical in

noncomputable def trusteeGood (C : Contract W) (τ : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (if C.bad s τ then 0 else 1)

open Classical in

theorem trusteeBad_pos {τ : W.Being} (hτ : W.actor τ) : 0 < trusteeBad C τ := by
  obtain ⟨s₁, hs₁⟩ := (C.bad_possible τ hτ).1
  unfold trusteeBad
  have h1 : 0 < C.prob s₁ * (if C.bad s₁ τ then 1 else 0) := by
    rw [ite_eq_left hs₁, mul_one]; exact C.prob_pos s₁
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun s => C.prob s * (if C.bad s τ then 1 else 0))
    (fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)) (C.mem_states s₁))

open Classical in

theorem trusteeGood_pos {τ : W.Being} (hτ : W.actor τ) : 0 < trusteeGood C τ := by
  obtain ⟨s₁, hs₁⟩ := (C.bad_possible τ hτ).2
  unfold trusteeGood
  have h1 : 0 < C.prob s₁ * (if C.bad s₁ τ then 0 else 1) := by
    rw [ite_eq_right hs₁, mul_one]; exact C.prob_pos s₁
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun s => C.prob s * (if C.bad s τ then 0 else 1))
    (fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)) (C.mem_states s₁))

open Classical in

theorem expect_ite (τ : W.Being) (x₁ x₀ x₁' x₀' : ℝ) :
    expect C (fun s => (if C.bad s τ then x₁ else x₀) - (if C.bad s τ then x₁' else x₀')) =
      trusteeBad C τ * (x₁ - x₁') + trusteeGood C τ * (x₀ - x₀') := by
  unfold expect trusteeBad trusteeGood
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : C.bad s τ <;> simp only [h, ↓reduceIte] <;> ring

open Classical in

theorem expect_ite1 (τ : W.Being) (x₁ x₀ : ℝ) :
    expect C (fun s => if C.bad s τ then x₁ else x₀) = trusteeBad C τ * x₁ + trusteeGood C τ * x₀ := by
  unfold expect trusteeBad trusteeGood
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : C.bad s τ <;> simp only [h, ↓reduceIte] <;> ring

theorem superior_iff_shape {P : W.Being → Prop} {τ : W.Being} {l l' : C.Law}
    {x₁ x₀ y₁ y₀ x₁' x₀' y₁' y₀' m : ℝ}
    (h : Shape C P τ l x₁ x₀ y₁ y₀) (h' : Shape C P τ l' x₁' x₀' y₁' y₀')
    (ho : Sorted m x₁ x₁' ∧ Sorted m x₀ x₀' ∧ Sorted m y₁ y₁' ∧ Sorted m y₀ y₀')
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop,
      wIn C P T * (trusteeBad C τ * (x₁ - x₁') + trusteeGood C τ * (x₀ - x₀')) +
      wOut C P T * (trusteeBad C τ * (y₁ - y₁') + trusteeGood C τ * (y₀ - y₀')) ≤ 0 := by
  classical
  have hgo : GroupOrdered (fun s => if C.bad s τ then x₁ else x₀) (fun s => if C.bad s τ then y₁ else y₀)
      (fun s => if C.bad s τ then x₁' else x₀') (fun s => if C.bad s τ then y₁' else y₀') m := by
    intro s
    by_cases hs : C.bad s τ
    · simp only [ite_eq_left hs]; exact ⟨ho.1, ho.2.2.1⟩
    · simp only [ite_eq_right hs]; exact ⟨ho.2.1, ho.2.2.2⟩
  rw [superior_iff_grouped h.grouped h'.grouped hgo hloss, expect_ite, expect_ite]

section Comparisons

variable {P : W.Being → Prop} {τ : W.Being} {p : Params} {lM lF lV lW lK : C.Law}

theorem floor_vs_majority (hτ : W.actor τ) (hQ : ∃ b, ¬ P b)
    (hM : Implements C P τ p .majority lM) (hF : Implements C P τ p .floor lF) :
    C.Superior lF lM ↔ ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T := by
  have hm := hM.shape_majority
  have hf := hF.shape_floor
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).1
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  have ho : Sorted p.c (p.a + p.g + p.G) (p.a + p.G) ∧ Sorted p.c (p.a + p.g + p.G) (p.a + p.G) ∧
      Sorted p.c (p.c - p.L) p.c ∧ Sorted p.c (p.c - p.L) p.c :=
    ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => le_rfl⟩, ⟨fun _ => by linarith, fun _ => le_rfl⟩⟩
  have hloss : ∃ s b, C.welfare lM s b < C.welfare lF s b :=
    ⟨s₀, b₀, by rw [hm.out_bad hb₀ hs₀, hf.out_bad hb₀ hs₀]; linarith⟩
  rw [superior_iff_shape hm hf ho hloss]
  have h1 := trusteeBad_pos (C := C) hτ
  have h2 := trusteeGood_pos (C := C) hτ
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> nlinarith

theorem veto_vs_majority (hτ : W.actor τ) (hQ : ∃ b, ¬ P b)
    (hM : Implements C P τ p .majority lM) (hV : Implements C P τ p .veto lV) :
    C.Superior lV lM ↔ ∀ᶠ T in atTop,
      (trusteeGood C τ * p.g + trusteeBad C τ * p.G) * wIn C P T ≤ trusteeGood C τ * p.L * wOut C P T := by
  have hm := hM.shape_majority
  have hv := hV.shape_veto
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).2
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  have ho : Sorted p.c (p.a + p.g + p.G) (p.a + p.g) ∧ Sorted p.c (p.a + p.g + p.G) (p.a + p.G) ∧
      Sorted p.c (p.c - p.L) (p.c - p.L) ∧ Sorted p.c (p.c - p.L) p.c :=
    ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => by linarith, fun _ => le_rfl⟩⟩
  have hloss : ∃ s b, C.welfare lM s b < C.welfare lV s b :=
    ⟨s₀, b₀, by rw [hm.out_good hb₀ hs₀, hv.out_good hb₀ hs₀]; linarith⟩
  rw [superior_iff_shape hm hv ho hloss]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> linarith

theorem floor_vs_veto (hτ : W.actor τ) (hQ : ∃ b, ¬ P b)
    (hV : Implements C P τ p .veto lV) (hF : Implements C P τ p .floor lF) :
    C.Superior lF lV ↔ ∀ᶠ T in atTop, (p.g - p.G) * wIn C P T ≤ p.L * wOut C P T := by
  have hv := hV.shape_veto
  have hf := hF.shape_floor
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).1
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  obtain ⟨m, ho⟩ : ∃ m, Sorted m (p.a + p.g) (p.a + p.G) ∧ Sorted m (p.a + p.G) (p.a + p.G) ∧
      Sorted m (p.c - p.L) p.c ∧ Sorted m p.c p.c := by
    rcases le_or_gt p.G p.g with hgG | hgG
    · exact ⟨p.c, ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun _ => by linarith, fun _ => le_rfl⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · exact ⟨p.a + p.G, ⟨fun _ => by linarith, fun _ => le_rfl⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hloss : ∃ s b, C.welfare lV s b < C.welfare lF s b :=
    ⟨s₀, b₀, by rw [hv.out_bad hb₀ hs₀, hf.out_bad hb₀ hs₀]; linarith⟩
  rw [superior_iff_shape hv hf ho hloss]
  have h1 := trusteeBad_pos (C := C) hτ
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> nlinarith

theorem veto_beats_heavy (hτ : W.actor τ) (hP : ∃ b, P b) (hw : p.v < p.w)
    (hV : Implements C P τ p .veto lV) (hW : Implements C P τ p .weighted lW) : C.Superior lV lW := by
  classical
  have hv := hV.shape_veto
  have hx := hW.shape_heavy hw
  obtain ⟨b₀, hb₀⟩ := hP
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).1
  have := p.D_pos
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, s₀, b₀, ?_⟩
  · rw [hv s b, hx s b]; split_ifs <;> linarith
  · rw [hx.in_bad hb₀ hs₀, hv.in_bad hb₀ hs₀]; linarith

theorem light_is_majority (hw : p.w < p.v) (hM : Implements C P τ p .majority lM)
    (hW : Implements C P τ p .weighted lW) : ∀ s b, C.welfare lW s b = C.welfare lM s b := by
  intro s b
  rw [hW.shape_light hw s b, hM.shape_majority s b]

theorem tie_is_veto (hw : p.w = p.v) (hV : Implements C P τ p .veto lV)
    (hW : Implements C P τ p .weighted lW) : ∀ s b, C.welfare lW s b = C.welfare lV s b := by
  intro s b
  rw [hW.shape_tie hw s b, hV.shape_veto s b]

theorem checked_beats_veto (hτ : W.actor τ) (hP : ∃ b, P b)
    (hV : Implements C P τ p .veto lV) (hK : Implements C P τ p .checkedVeto lK) : C.Superior lK lV := by
  classical
  have hv := hV.shape_veto
  have hk := hK.shape_checked
  obtain ⟨b₀, hb₀⟩ := hP
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).1
  have := p.G_pos
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, s₀, b₀, ?_⟩
  · rw [hv s b, hk s b]; split_ifs <;> linarith
  · rw [hv.in_bad hb₀ hs₀, hk.in_bad hb₀ hs₀]; linarith

theorem checked_vs_majority (hτ : W.actor τ) (hQ : ∃ b, ¬ P b)
    (hM : Implements C P τ p .majority lM) (hK : Implements C P τ p .checkedVeto lK) :
    C.Superior lK lM ↔ ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T := by
  have hm := hM.shape_majority
  have hk := hK.shape_checked
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).2
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  have ho : Sorted p.c (p.a + p.g + p.G) (p.a + p.g + p.G) ∧ Sorted p.c (p.a + p.g + p.G) (p.a + p.G) ∧
      Sorted p.c (p.c - p.L) (p.c - p.L) ∧ Sorted p.c (p.c - p.L) p.c :=
    ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => by linarith, fun _ => le_rfl⟩⟩
  have hloss : ∃ s b, C.welfare lM s b < C.welfare lK s b :=
    ⟨s₀, b₀, by rw [hm.out_good hb₀ hs₀, hk.out_good hb₀ hs₀]; linarith⟩
  rw [superior_iff_shape hm hk ho hloss]
  have h2 := trusteeGood_pos (C := C) hτ
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> nlinarith

theorem floor_vs_checked (hτ : W.actor τ) (hQ : ∃ b, ¬ P b)
    (hK : Implements C P τ p .checkedVeto lK) (hF : Implements C P τ p .floor lF) :
    C.Superior lF lK ↔ ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T := by
  have hk := hK.shape_checked
  have hf := hF.shape_floor
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible τ hτ).1
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  have ho : Sorted p.c (p.a + p.g + p.G) (p.a + p.G) ∧ Sorted p.c (p.a + p.G) (p.a + p.G) ∧
      Sorted p.c (p.c - p.L) p.c ∧ Sorted p.c p.c p.c :=
    ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => le_rfl⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hloss : ∃ s b, C.welfare lK s b < C.welfare lF s b :=
    ⟨s₀, b₀, by rw [hk.out_bad hb₀ hs₀, hf.out_bad hb₀ hs₀]; linarith⟩
  rw [superior_iff_shape hk hf ho hloss]
  have h1 := trusteeBad_pos (C := C) hτ
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> nlinarith

theorem voters_prefer_majority [Nonempty C.State] (hM : Implements C P τ p .majority lM)
    (hF : Implements C P τ p .floor lF) {V : Finset W.Being} (hV : V.Nonempty) (hVP : ∀ b ∈ V, P b) :
    MajorityFor C V lM lF := by
  refine majority_of_grouped hM.shape_majority.grouped hF.shape_floor.grouped ?_ hV hVP
  rw [expect_ite1, expect_ite1]
  have hm := mass_pos (C := C)
  have hs : trusteeBad C τ + trusteeGood C τ = mass C := by
    classical
    unfold trusteeBad trusteeGood mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : C.bad s τ <;> simp only [h, ↓reduceIte] <;> ring
  have := p.g_pos
  nlinarith

theorem guardians_ranked (hτ : W.actor τ) (hP : ∃ b, P b) (hQ : ∃ b, ¬ P b) (hw : p.v < p.w)
    (hM : Implements C P τ p .majority lM) (hF : Implements C P τ p .floor lF)
    (hV : Implements C P τ p .veto lV) (hW : Implements C P τ p .weighted lW)
    (hK : Implements C P τ p .checkedVeto lK)
    (hcond : ∀ᶠ T in atTop, p.g * wIn C P T ≤ p.L * wOut C P T) :
    C.Superior lK lV ∧ C.Superior lV lW ∧ C.Superior lF lM ∧ C.Superior lK lM ∧ C.Superior lF lK ∧
      C.Superior lF lV :=
  ⟨checked_beats_veto hτ hP hV hK, veto_beats_heavy hτ hP hw hV hW,
    (floor_vs_majority hτ hQ hM hF).2 hcond, (checked_vs_majority hτ hQ hM hK).2 hcond,
    (floor_vs_checked hτ hQ hK hF).2 hcond,
    (floor_vs_veto hτ hQ hV hF).2 (hcond.mono fun T hT => by
      have := wIn_nonneg (C := C) P T; have := p.G_pos; nlinarith)⟩

end Comparisons

section Review

variable {P : W.Being → Prop} {τ : W.Being} {err : C.State → Prop} {p : Params} {lM lV lR lK : C.Law}

theorem panel_value (p P : ℝ) : p * (1 - P) - (1 - p) * P = p - P := by ring

open Classical in

def ReviewedShape (C : Contract W) (P : W.Being → Prop) (τ : W.Being) (err : C.State → Prop) (p : Params)
    (l : C.Law) : Prop :=
  Grouped C P l
    (fun s => if C.bad s τ then (if err s then p.a + p.g else p.a + p.g + p.G)
      else (if err s then p.a + p.g + p.G else p.a + p.G))
    (fun s => if C.bad s τ then p.c - p.L else (if err s then p.c - p.L else p.c))

open Classical in

theorem ReviewedShape.toShape_of_never (h : ReviewedShape C P τ err p lR) (hno : ∀ s, ¬ err s) :
    Shape C P τ lR (p.a + p.g + p.G) (p.a + p.G) (p.c - p.L) p.c := by
  intro s b
  rw [h s b]
  simp [hno s]

open Classical in

theorem ReviewedShape.of_checked (h : Implements C P τ p .checkedVeto lK) :
    ReviewedShape C P τ (fun _ => False) p lK := by
  intro s b
  rw [h.shape_checked s b]
  simp

open Classical in

noncomputable def evWeight (C : Contract W) (E : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (if E s then 1 else 0)

open Classical in

theorem evWeight_nonneg (E : C.State → Prop) : 0 ≤ evWeight C E :=
  Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)

open Classical in

theorem evWeight_pos {E : C.State → Prop} {s₁ : C.State} (hs : E s₁) : 0 < evWeight C E := by
  unfold evWeight
  have h1 : 0 < C.prob s₁ * (if E s₁ then 1 else 0) := by rw [ite_eq_left hs, mul_one]; exact C.prob_pos s₁
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun s => C.prob s * (if E s then 1 else 0))
    (fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)) (C.mem_states s₁))

open Classical in

theorem trusteeBad_split (τ : W.Being) (err : C.State → Prop) :
    trusteeBad C τ = evWeight C (fun s => C.bad s τ ∧ err s) + evWeight C (fun s => C.bad s τ ∧ ¬ err s) := by
  unfold trusteeBad evWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> simp [h1, h2]

open Classical in

theorem trusteeBad_add_trusteeGood (τ : W.Being) : trusteeBad C τ + trusteeGood C τ = mass C := by
  unfold trusteeBad trusteeGood mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by by_cases h : C.bad s τ <;> simp only [h, ↓reduceIte] <;> ring

open Classical in

theorem expect_majority_reviewed_in (τ : W.Being) (err : C.State → Prop) (p : Params) :
    expect C (fun s => (p.a + p.g + p.G) - (if C.bad s τ then (if err s then p.a + p.g else p.a + p.g + p.G)
      else (if err s then p.a + p.g + p.G else p.a + p.G))) =
      p.G * evWeight C (fun s => C.bad s τ ∧ err s) + p.g * evWeight C (fun s => ¬ C.bad s τ ∧ ¬ err s) := by
  unfold expect evWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> simp [h1, h2] <;> ring

open Classical in

theorem expect_majority_reviewed_out (τ : W.Being) (err : C.State → Prop) (p : Params) :
    expect C (fun s => (p.c - p.L) - (if C.bad s τ then p.c - p.L else (if err s then p.c - p.L else p.c))) =
      -(p.L * evWeight C (fun s => ¬ C.bad s τ ∧ ¬ err s)) := by
  unfold expect evWeight
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> simp [h1, h2, mul_comm]

theorem reviewed_vs_majority (hQ : ∃ b, ¬ P b) (hgood : ∃ s, ¬ C.bad s τ ∧ ¬ err s)
    (hM : Implements C P τ p .majority lM) (hR : ReviewedShape C P τ err p lR) :
    C.Superior lR lM ↔ ∀ᶠ T in atTop,
      (p.G * evWeight C (fun s => C.bad s τ ∧ err s) + p.g * evWeight C (fun s => ¬ C.bad s τ ∧ ¬ err s)) *
        wIn C P T ≤ p.L * evWeight C (fun s => ¬ C.bad s τ ∧ ¬ err s) * wOut C P T := by
  classical
  have hmc : Grouped C P lM (fun _ => p.a + p.g + p.G) (fun _ => p.c - p.L) := fun s b => by
    rw [hM.shape_majority s b]; simp only [ite_self]
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀b, hs₀e⟩ := hgood
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  have hgo : GroupOrdered (fun _ => p.a + p.g + p.G) (fun _ => p.c - p.L)
      (fun s => if C.bad s τ then (if err s then p.a + p.g else p.a + p.g + p.G)
        else (if err s then p.a + p.g + p.G else p.a + p.G))
      (fun s => if C.bad s τ then p.c - p.L else (if err s then p.c - p.L else p.c)) p.c := by
    intro s
    by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;>
      simp only [h1, h2, ↓reduceIte] <;>
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  have hloss : ∃ s b, C.welfare lM s b < C.welfare lR s b := ⟨s₀, b₀, by
    rw [hmc s₀ b₀, hR s₀ b₀]; simp [hb₀, hs₀b, hs₀e, p.L_pos]⟩
  rw [superior_iff_grouped hmc hR hgo hloss, expect_majority_reviewed_in, expect_majority_reviewed_out]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> nlinarith

open Classical in

theorem expect_reviewed_veto_in (τ : W.Being) (err : C.State → Prop) (p : Params) :
    expect C (fun s => (if C.bad s τ then (if err s then p.a + p.g else p.a + p.g + p.G)
      else (if err s then p.a + p.g + p.G else p.a + p.G)) - (if C.bad s τ then p.a + p.g else p.a + p.G)) =
      p.G * evWeight C (fun s => C.bad s τ ∧ ¬ err s) + p.g * evWeight C (fun s => ¬ C.bad s τ ∧ err s) := by
  unfold expect evWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> simp [h1, h2] <;> ring

open Classical in

theorem expect_reviewed_veto_out (τ : W.Being) (err : C.State → Prop) (p : Params) :
    expect C (fun s => (if C.bad s τ then p.c - p.L else (if err s then p.c - p.L else p.c)) -
      (if C.bad s τ then p.c - p.L else p.c)) = -(p.L * evWeight C (fun s => ¬ C.bad s τ ∧ err s)) := by
  unfold expect evWeight
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;> simp [h1, h2, mul_comm]

theorem netGain_reviewed_veto (hV : Implements C P τ p .veto lV) (hR : ReviewedShape C P τ err p lR) (T : ℕ) :
    netGain C lR lV T = wIn C P T * (p.G * evWeight C (fun s => C.bad s τ ∧ ¬ err s) +
      p.g * evWeight C (fun s => ¬ C.bad s τ ∧ err s)) -
        wOut C P T * (p.L * evWeight C (fun s => ¬ C.bad s τ ∧ err s)) := by
  rw [netGain_grouped hR hV.shape_veto.grouped, expect_reviewed_veto_in, expect_reviewed_veto_out]
  ring

theorem veto_vs_reviewed (hQ : ∃ b, ¬ P b) (hwrong : ∃ s, ¬ C.bad s τ ∧ err s)
    (hV : Implements C P τ p .veto lV) (hR : ReviewedShape C P τ err p lR) :
    C.Superior lV lR ↔ ∀ᶠ T in atTop, wIn C P T * (p.G * evWeight C (fun s => C.bad s τ ∧ ¬ err s) +
      p.g * evWeight C (fun s => ¬ C.bad s τ ∧ err s)) ≤
        wOut C P T * (p.L * evWeight C (fun s => ¬ C.bad s τ ∧ err s)) := by
  classical
  have hv := hV.shape_veto.grouped
  obtain ⟨b₀, hb₀⟩ := hQ
  obtain ⟨s₀, hs₀b, hs₀e⟩ := hwrong
  have := p.c_le_a; have := p.g_pos; have := p.G_pos; have := p.L_pos
  have hgo : GroupOrdered
      (fun s => if C.bad s τ then (if err s then p.a + p.g else p.a + p.g + p.G)
        else (if err s then p.a + p.g + p.G else p.a + p.G))
      (fun s => if C.bad s τ then p.c - p.L else (if err s then p.c - p.L else p.c))
      (fun s => if C.bad s τ then p.a + p.g else p.a + p.G)
      (fun s => if C.bad s τ then p.c - p.L else p.c) p.c := by
    intro s
    by_cases h1 : C.bad s τ <;> by_cases h2 : err s <;>
      simp only [h1, h2, ↓reduceIte] <;>
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  have hloss : ∃ s b, C.welfare lR s b < C.welfare lV s b := ⟨s₀, b₀, by
    rw [hR s₀ b₀, hv s₀ b₀]; simp [hb₀, hs₀b, hs₀e, p.L_pos]⟩
  rw [superior_iff_grouped hR hv hgo hloss, expect_reviewed_veto_in, expect_reviewed_veto_out]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor <;> intro h <;> linarith

theorem review_value_symmetric (hV : Implements C P τ p .veto lV) (hR : ReviewedShape C P τ err p lR) {e V : ℝ}
    (T : ℕ) (hB : evWeight C (fun s => C.bad s τ ∧ ¬ err s) = (1 - e) * trusteeBad C τ)
    (hG : evWeight C (fun s => ¬ C.bad s τ ∧ err s) = e * trusteeGood C τ)
    (hsG : p.G * wIn C P T = V) (hsL : p.L * wOut C P T - p.g * wIn C P T = V) :
    netGain C lR lV T = V * (trusteeBad C τ - e * mass C) := by
  rw [netGain_reviewed_veto hV hR T, hB, hG, ← trusteeBad_add_trusteeGood (C := C) τ]
  linear_combination ((1 - e) * trusteeBad C τ) * hsG - (e * trusteeGood C τ) * hsL

theorem review_util_iff (hV : Implements C P τ p .veto lV) (hR : ReviewedShape C P τ err p lR) {e V : ℝ}
    (T : ℕ) (hB : evWeight C (fun s => C.bad s τ ∧ ¬ err s) = (1 - e) * trusteeBad C τ)
    (hG : evWeight C (fun s => ¬ C.bad s τ ∧ err s) = e * trusteeGood C τ)
    (hsG : p.G * wIn C P T = V) (hsL : p.L * wOut C P T - p.g * wIn C P T = V) (hV0 : 0 < V) :
    C.value T id lV < C.value T id lR ↔ e * mass C < trusteeBad C τ := by
  have h := value_id_sub (C := C) lR lV T
  rw [review_value_symmetric hV hR T hB hG hsG hsL] at h
  constructor
  · intro hlt
    have : 0 < V * (trusteeBad C τ - e * mass C) := by linarith
    by_contra hc
    push Not at hc
    nlinarith
  · intro hlt
    have : 0 < V * (trusteeBad C τ - e * mass C) := mul_pos hV0 (by linarith)
    linarith

theorem veto_superior_of_error (hQ : ∃ b, ¬ P b) (hwrong : ∃ s, ¬ C.bad s τ ∧ err s)
    (hV : Implements C P τ p .veto lV) (hR : ReviewedShape C P τ err p lR) {e : ℝ} {V : ℕ → ℝ}
    (hB : evWeight C (fun s => C.bad s τ ∧ ¬ err s) = (1 - e) * trusteeBad C τ)
    (hG : evWeight C (fun s => ¬ C.bad s τ ∧ err s) = e * trusteeGood C τ)
    (hstakes : ∀ᶠ T in atTop, 0 ≤ V T ∧ p.G * wIn C P T = V T ∧ p.L * wOut C P T - p.g * wIn C P T = V T)
    (herr : trusteeBad C τ ≤ e * mass C) : C.Superior lV lR := by
  refine (veto_vs_reviewed hQ hwrong hV hR).2 (hstakes.mono fun T ⟨h0, hsG, hsL⟩ => ?_)
  have h := review_value_symmetric hV hR T hB hG hsG hsL
  rw [netGain_reviewed_veto hV hR T] at h
  have : V T * (trusteeBad C τ - e * mass C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
  linarith

end Review

def Present (W : World) (b : W.Being) : Prop := W.gen b = 0

def EveryLaterHuman (W : World) : Prop := ∀ n, 0 < n → ∃ b, W.gen b = n ∧ W.kind b = .human ∧ W.Single b

theorem wIn_present (T : ℕ) : wIn C (Present W) T = wIn C (Present W) 0 := by
  classical
  unfold wIn
  congr 1
  ext b
  simp only [Finset.mem_filter, World.mem_upto, Present]
  constructor
  · rintro ⟨-, h⟩; exact ⟨h.le, h⟩
  · rintro ⟨-, h⟩; exact ⟨by omega, h⟩

theorem wOut_unbounded (hW : EveryLaterHuman W) (x : ℝ) : ∀ᶠ T in atTop, x < wOut C (Present W) T := by
  classical
  have hW' : ∀ n : ℕ, ∃ b, W.gen b = n + 1 ∧ W.kind b = .human ∧ W.Single b :=
    fun n => hW (n + 1) (Nat.succ_pos n)
  choose f hfgen hfkind hfsing using hW'
  have hpos : 0 < C.chance (f 0) := C.chance_pos _
  have hlow : ∀ T : ℕ, (T : ℝ) * C.chance (f 0) ≤ wOut C (Present W) T := by
    intro T
    calc (T : ℝ) * C.chance (f 0) = ∑ n ∈ Finset.range T, C.chance (f n) := by
          rw [Finset.sum_congr rfl fun n _ => chance_eq_of_human (C := C) (hfkind n) (hfkind 0) (hfsing n) (hfsing 0)]
          simp
      _ = ∑ b ∈ (Finset.range T).image f, C.chance b := by
          rw [Finset.sum_image]
          intro n _ m _ hnm
          have := congrArg W.gen hnm
          rw [hfgen, hfgen] at this
          omega
      _ ≤ wOut C (Present W) T := by
          unfold wOut
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => (C.chance_pos b).le
          intro b hb
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hb
          rw [Finset.mem_range] at hn
          refine Finset.mem_filter.2 ⟨W.mem_upto.2 ?_, ?_⟩
          · rw [hfgen]; omega
          · unfold Present; rw [hfgen]; omega
  obtain ⟨N, hN⟩ := exists_nat_gt (x / C.chance (f 0))
  refine Filter.eventually_atTop.2 ⟨N, fun T hT => ?_⟩
  have h1 : x < N * C.chance (f 0) := by rwa [div_lt_iff₀ hpos] at hN
  have h2 : (N : ℝ) * C.chance (f 0) ≤ T * C.chance (f 0) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hpos.le
  linarith [hlow T]

theorem permanent_loss_rejected [Nonempty C.State] {l l' : C.Law} {a c g L : ℝ}
    (h : TwoGroup C (Present W) l l' a c g L) (hW : EveryLaterHuman W) : C.Superior l' l := by
  obtain ⟨b₁, hb₁, -⟩ := hW 1 one_pos
  rw [h.superior_iff ⟨b₁, fun h0 => by unfold Present at h0; omega⟩]
  have hL := h.loss
  filter_upwards [wOut_unbounded (C := C) hW (g * wIn C (Present W) 0 / L)] with T hT
  rw [wIn_present]
  rw [div_lt_iff₀ hL] at hT
  linarith

noncomputable def discGain (C : Contract W) (δ : ℝ) (l l' : C.Law) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * δ ^ W.gen b * (C.welfare l s b - C.welfare l' s b)

theorem discGain_one (l l' : C.Law) (T : ℕ) : discGain C 1 l l' T = netGain C l l' T := by
  simp [discGain, netGain]

open Classical in

noncomputable def laterDisc (C : Contract W) (δ : ℝ) (T : ℕ) : ℝ :=
  ∑ b ∈ (W.upto T).filter (fun b => ¬ Present W b), C.chance b * δ ^ W.gen b

open Classical in

theorem TwoGroup.discGain_eq {l l' : C.Law} {a c g L : ℝ} (h : TwoGroup C (Present W) l l' a c g L) (δ : ℝ)
    (T : ℕ) : discGain C δ l l' T = mass C * (g * wIn C (Present W) T - L * laterDisc C δ T) := by
  unfold discGain mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not (W.upto T) (Present W)]
  have hA : ∑ b ∈ (W.upto T).filter (Present W),
      C.prob s * C.chance b * δ ^ W.gen b * (C.welfare l s b - C.welfare l' s b) =
      C.prob s * g * wIn C (Present W) T := by
    unfold wIn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := (Finset.mem_filter.1 hb).2
    rw [h.law s b, h.alt s b, ite_eq_left hb', ite_eq_left hb', show W.gen b = 0 from hb', pow_zero]
    ring
  have hB : ∑ b ∈ (W.upto T).filter (fun b => ¬ Present W b),
      C.prob s * C.chance b * δ ^ W.gen b * (C.welfare l s b - C.welfare l' s b) =
      -(C.prob s * L) * laterDisc C δ T := by
    unfold laterDisc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := (Finset.mem_filter.1 hb).2
    rw [h.law s b, h.alt s b, ite_eq_right hb', ite_eq_right hb']
    ring
  rw [hA, hB]
  ring

def PerGen (C : Contract W) (κ : ℝ) : Prop :=
  ∀ n, ∑ b ∈ (W.upto n).filter (fun b => W.gen b = n), C.chance b ≤ κ

theorem geom_bound {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (N : ℕ) : ∑ n ∈ Finset.range N, δ ^ n ≤ 1 / (1 - δ) := by
  have key : (∑ n ∈ Finset.range N, δ ^ n) * (1 - δ) = 1 - δ ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith)]
  have := pow_nonneg h0 N
  linarith

open Classical in

theorem laterDisc_le {κ δ : ℝ} (hκ : PerGen C κ) (h0 : 0 ≤ δ) (h1 : δ < 1) (T : ℕ) :
    laterDisc C δ T ≤ κ / (1 - δ) := by
  have hκ0 : 0 ≤ κ := le_trans (Finset.sum_nonneg fun b _ => (C.chance_pos b).le) (hκ 0)
  unfold laterDisc
  set S := (W.upto T).filter (fun b => ¬ Present W b) with hS
  have hmaps : ∀ b ∈ S, W.gen b ∈ Finset.range (T + 1) := fun b hb => by
    rw [Finset.mem_range]
    have := W.mem_upto.1 (Finset.mem_filter.1 hb).1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ n ∈ Finset.range (T + 1),
      ∑ b ∈ S.filter (fun b => W.gen b = n), C.chance b * δ ^ W.gen b ≤ δ ^ n * κ := by
    intro n _
    calc ∑ b ∈ S.filter (fun b => W.gen b = n), C.chance b * δ ^ W.gen b
        = ∑ b ∈ S.filter (fun b => W.gen b = n), δ ^ n * C.chance b :=
          Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]; ring
      _ = δ ^ n * ∑ b ∈ S.filter (fun b => W.gen b = n), C.chance b := (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ n * κ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (hκ n)) (pow_nonneg h0 n)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => (C.chance_pos b).le
          intro b hb
          obtain ⟨hbS, hbn⟩ := Finset.mem_filter.1 hb
          exact Finset.mem_filter.2 ⟨W.mem_upto.2 hbn.le, hbn⟩
  calc ∑ n ∈ Finset.range (T + 1), ∑ b ∈ S.filter (fun b => W.gen b = n), C.chance b * δ ^ W.gen b
      ≤ ∑ n ∈ Finset.range (T + 1), δ ^ n * κ := Finset.sum_le_sum hfib
    _ = κ * ∑ n ∈ Finset.range (T + 1), δ ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => mul_comm _ _
    _ ≤ κ * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left (geom_bound h0 h1 _) hκ0
    _ = κ / (1 - δ) := by ring

theorem discounting_accepts [Nonempty C.State] {l l' : C.Law} {a c g L κ δ : ℝ}
    (h : TwoGroup C (Present W) l l' a c g L) (hκ : PerGen C κ) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hbig : L * (κ / (1 - δ)) < g * wIn C (Present W) 0) (T : ℕ) : 0 < discGain C δ l l' T := by
  rw [h.discGain_eq, wIn_present]
  have h2 := laterDisc_le hκ h0 h1 T
  have h3 : L * laterDisc C δ T ≤ L * (κ / (1 - δ)) := mul_le_mul_of_nonneg_left h2 h.loss.le
  exact mul_pos mass_pos (by linarith)

theorem discounting_underprovides [Nonempty C.State] {l l' : C.Law} {a c g L κ δ : ℝ}
    (h : TwoGroup C (Present W) l l' a c g L) (hW : EveryLaterHuman W) (hκ : PerGen C κ) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hbig : L * (κ / (1 - δ)) < g * wIn C (Present W) 0) :
    (∀ T, 0 < discGain C δ l l' T) ∧ C.Superior l' l :=
  ⟨discounting_accepts h hκ h0 h1 hbig, permanent_loss_rejected h hW⟩

theorem weight_exact {n w : ℝ} (hn : 0 ≤ n) (hw : 0 ≤ w) :
    (∀ v, 0 < v → (carried v w = true ↔ n < v)) ↔ w = n := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hv : 0 < (w + n) / 2 := by linarith
      have := (h _ hv).1 (carried_true (by linarith))
      linarith
    · have hv : 0 < (w + n) / 2 := by linarith
      have h2 := (h _ hv).2 (by linarith)
      have h3 : w < (w + n) / 2 := of_decide_eq_true h2
      linarith
  · rintro rfl v _
    exact ⟨fun h => of_decide_eq_true h, fun h => carried_true h⟩

theorem no_weight_tracks_intensity {v n : ℝ} (hv : 0 < v) (hn : 0 < n) (w : ℝ) :
    ∃ g L : ℝ, 0 < g ∧ 0 < L ∧ (carried v w = true ↔ g * v ≤ L * n) := by
  by_cases hw : w < v
  · refine ⟨1, 2 * v / n, one_pos, by positivity, ?_⟩
    rw [carried_true hw, div_mul_cancel₀ _ hn.ne']
    exact ⟨fun _ => by linarith, fun _ => rfl⟩
  · refine ⟨2 * n / v, 1, by positivity, one_pos, ?_⟩
    rw [carried_false (not_lt.1 hw), div_mul_cancel₀ _ hv.ne']
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_le.2 (by linarith))⟩

def StandingMajorityFor (C : Contract W) (V : Finset W.Being) (l l' : C.Law) : Prop :=
  ∑ b ∈ V, C.chance b < 2 * ∑ b ∈ V.filter (fun b => C.expWelfare l' b < C.expWelfare l b), C.chance b

theorem lineage_weight_one (k : ℕ) (hk : 0 < k) : ∑ _i ∈ Finset.range k, (1 / k : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem coalition_weight {ι : Type*} (k : ι → ℕ) (hk : ∀ i, 0 < k i) (S : Finset ι) :
    ∑ i ∈ S, ∑ _j ∈ Finset.range (k i), (1 / k i : ℝ) = S.card := by
  rw [Finset.sum_congr rfl fun i _ => lineage_weight_one (k i) (hk i)]
  simp

theorem no_capture_by_copying {ι : Type*} [Fintype ι] (k : ι → ℕ) (hk : ∀ i, 0 < k i) (S : Finset ι)
    (hS : 2 * S.card ≤ Fintype.card ι) :
    ¬ ∑ i, ∑ _j ∈ Finset.range (k i), (1 / k i : ℝ) < 2 * ∑ i ∈ S, ∑ _j ∈ Finset.range (k i), (1 / k i : ℝ) := by
  rw [coalition_weight k hk, coalition_weight k hk, Finset.card_univ, not_lt]
  exact_mod_cast hS

theorem capture_one_copy_one_vote {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (i₀ : ι) :
    ∃ n : ℕ, ∑ i, Function.update k i₀ n i < 2 * n := by
  refine ⟨∑ i ∈ Finset.univ.erase i₀, k i + 1, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self,
    Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
  omega

theorem no_lineage_majority [DecidableEq W.Lineage] (V : Finset W.Being) (hpers : ∀ b ∈ V, W.kind b ≠ .animal)
    (hclosed : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    (htwo : ∃ b ∈ V, ∃ b' ∈ V, W.lineage b ≠ W.lineage b') (L : W.Lineage) :
    2 * ∑ b ∈ V.filter (fun b => W.lineage b = L), C.chance b ≤ ∑ b ∈ V, C.chance b := by
  have hfib : ∀ b₀ ∈ V, ∑ b ∈ V.filter (fun b => W.lineage b = W.lineage b₀), C.chance b =
      C.standing (W.lineage b₀) := by
    intro b₀ hb₀
    rw [← C.standing_split]
    congr 1
    ext b
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hclosed b₀ hb₀ b h, h⟩⟩
  have hnn : 0 ≤ ∑ b ∈ V, C.chance b := Finset.sum_nonneg fun b _ => (C.chance_pos b).le
  by_cases hL : ∃ b₁ ∈ V, W.lineage b₁ = L
  · obtain ⟨b₁, hb₁, rfl⟩ := hL
    obtain ⟨c, hc, c', hc', hcc'⟩ := htwo
    obtain ⟨b₂, hb₂, hne⟩ : ∃ b₂ ∈ V, W.lineage b₂ ≠ W.lineage b₁ := by
      by_cases h : W.lineage c = W.lineage b₁
      · exact ⟨c', hc', fun h' => hcc' (h.trans h'.symm)⟩
      · exact ⟨c, hc, h⟩
    have h1 := hfib b₁ hb₁
    have h2 := hfib b₂ hb₂
    have heq : C.standing (W.lineage b₂) = C.standing (W.lineage b₁) :=
      C.persons_equal b₂ b₁ (hpers b₂ hb₂) (hpers b₁ hb₁)
    rw [← Finset.sum_filter_add_sum_filter_not V (fun b => W.lineage b = W.lineage b₁)]
    have hsub : ∑ b ∈ V.filter (fun b => W.lineage b = W.lineage b₂), C.chance b ≤
        ∑ b ∈ V.filter (fun b => ¬ W.lineage b = W.lineage b₁), C.chance b := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => (C.chance_pos b).le
      intro b hb
      obtain ⟨hbV, hbl⟩ := Finset.mem_filter.1 hb
      exact Finset.mem_filter.2 ⟨hbV, fun h => hne (hbl.symm.trans h)⟩
    linarith
  · push Not at hL
    have : V.filter (fun b => W.lineage b = L) = ∅ :=
      Finset.filter_false_of_mem fun b hb => hL b hb
    rw [this, Finset.sum_empty]
    linarith

namespace Models

structure Spec (W : World) where
  Law : Type
  feasible : Set Law
  welfare : Law → Fin 2 → W.Being → ℝ
  K : ℝ
  M : ℝ
  low : ∀ l s b, -K ≤ welfare l s b
  room : ∀ l s p n, ∑ b ∈ World.atGen W p n, (welfare l s b + K) ≤ M
  M_nonneg : 0 ≤ M
  side : W.Being → Fin 2
  sides : ∀ s, ∃ b, W.actor b ∧ side b = s
  chance : W.Being → ℝ
  chance_pos : ∀ b, 0 < chance b
  standing : W.Lineage → ℝ
  standing_split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, chance b = standing L
  copies_equal : ∀ b b', W.lineage b = W.lineage b' → chance b = chance b'
  persons_equal : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal →
    standing (W.lineage b) = standing (W.lineage b')
  animal_lower : ∀ b b', W.kind b = .animal → W.kind b' = .human →
    standing (W.lineage b) ≤ standing (W.lineage b')

noncomputable abbrev Spec.contract {W : World} (S : Spec W) : Contract W :=
  Assemble.assemble S.Law S.feasible
    { State := Fin 2, states := Finset.univ, bad := fun s b => W.actor b ∧ S.side b = s
      bad_actor := fun _ _ h => h.1
      some_bad := fun s => by
        obtain ⟨b, hb, hs⟩ := S.sides s
        exact ⟨b, hb, hs⟩
      some_good := fun s => by
        by_cases h0 : s = 0
        · obtain ⟨b, hb, hs⟩ := S.sides 1
          exact ⟨b, hb, fun h => absurd (hs.symm.trans (h.2.trans h0)) (by decide)⟩
        · obtain ⟨b, hb, hs⟩ := S.sides 0
          exact ⟨b, hb, fun h => h0 (h.2.symm.trans hs)⟩
      bad_possible := fun b hb => by
        refine ⟨⟨S.side b, hb, rfl⟩, ?_⟩
        by_cases h0 : S.side b = 0
        · exact ⟨1, fun h => absurd (h.2.symm.trans h0) (by decide)⟩
        · exact ⟨0, fun h => h0 h.2⟩
      chance := S.chance, chance_pos := S.chance_pos, standing := S.standing, standing_split := S.standing_split
      copies_equal := S.copies_equal, persons_equal := S.persons_equal, animal_lower := S.animal_lower }
    (.offset S.welfare S.K S.M (fun l s b => by linarith [S.low l s b]) S.M_nonneg fun l s p n g hg => by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => by linarith [S.low l s b])
        (S.room l s p n)
      intro b hb
      obtain ⟨h1, h2⟩ := hg b hb
      exact Finset.mem_filter.2 ⟨W.mem_upto.2 h2.le, h1, h2⟩)

theorem room_fin {W : World} [Fintype W.Being] (f : W.Being → ℝ) {B : ℝ} (h0 : ∀ b, 0 ≤ f b)
    (hB : ∀ b, f b ≤ B) (p : Place) (n : ℕ) : ∑ b ∈ World.atGen W p n, f b ≤ Fintype.card W.Being * B :=
  calc ∑ b ∈ World.atGen W p n, f b ≤ ∑ b, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => h0 b
    _ ≤ ∑ _b : W.Being, B := Finset.sum_le_sum fun b _ => hB b
    _ = Fintype.card W.Being * B := by simp

def kindA : Fin 5 → Kind := ![.human, .human, .human, .animal, .human]

def genA : Fin 5 → ℕ := ![0, 0, 0, 0, 1]

abbrev worldA : World where
  Being := Fin 5
  Entity := Unit
  kind := kindA
  substrate _ := .body
  place _ := .earth
  gen := genA
  sentient _ := True
  party b := b ≠ 3
  actor b := b ≠ 3
  members _ := {0}
  Right := Unit
  capable b _ := b ≠ 2
  Liberty := Unit
  Lineage := Fin 5
  lineage b := b
  lives b := by fin_cases b <;> simp [kindA, Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindA]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

noncomputable def pA (w : ℝ) (hw : 0 ≤ w) : Params where
  a := 2
  c := 1
  g := 1
  G := 1
  L := 1
  D := 1
  v := 2
  w := w
  c_le_a := by norm_num
  g_pos := one_pos
  G_pos := one_pos
  L_pos := one_pos
  D_pos := one_pos
  v_pos := by norm_num
  w_nonneg := hw

theorem voter_boundsA {w : ℝ} {hw : 0 ≤ w} (o : Out) : 0 ≤ o.voter (pA w hw) ∧ o.voter (pA w hw) ≤ 4 := by
  rcases o with ⟨h, b, x⟩
  cases h <;> cases b <;> cases x <;> norm_num [Out.voter, pA]

theorem other_boundsA {w : ℝ} {hw : 0 ≤ w} (o : Out) : 0 ≤ o.other (pA w hw) ∧ o.other (pA w hw) ≤ 1 := by
  rcases o with ⟨h, b, x⟩
  cases h <;> norm_num [Out.other, pA]

open Classical in

noncomputable def welfareA (w : ℝ) (hw : 0 ≤ w) (i : Inst) (s : Fin 2) (b : Fin 5) : ℝ :=
  if Voter worldA () b then
    (if s = 1 then (i.out (pA w hw) true).voter (pA w hw) else (i.out (pA w hw) false).voter (pA w hw))
  else (if s = 1 then (i.out (pA w hw) true).other (pA w hw) else (i.out (pA w hw) false).other (pA w hw))

theorem welfareA_bounds {w : ℝ} {hw : 0 ≤ w} (i : Inst) (s : Fin 2) (b : Fin 5) :
    0 ≤ welfareA w hw i s b ∧ welfareA w hw i s b ≤ 4 := by
  unfold welfareA
  split_ifs
  · exact voter_boundsA _
  · exact voter_boundsA _
  · exact ⟨(other_boundsA _).1, by linarith [(other_boundsA (w := w) (hw := hw) (i.out (pA w hw) true)).2]⟩
  · exact ⟨(other_boundsA _).1, by linarith [(other_boundsA (w := w) (hw := hw) (i.out (pA w hw) false)).2]⟩

noncomputable def chanceA (b : Fin 5) : ℝ := if b = 3 then 1 / 2 else 1

def sideA (b : Fin 5) : Fin 2 := if b = 1 then 1 else 0

noncomputable abbrev specA (w : ℝ) (hw : 0 ≤ w) : Spec worldA where
  Law := Inst
  feasible := Set.univ
  welfare := welfareA w hw
  K := 0
  M := 5 * 4
  low i s b := by linarith [(welfareA_bounds (w := w) (hw := hw) i s b).1]
  room i s p n := by
    have := room_fin (W := worldA) (fun b => welfareA w hw i s b + 0) (B := 4)
      (fun b => by linarith [(welfareA_bounds (w := w) (hw := hw) i s b).1])
      (fun b => by linarith [(welfareA_bounds (w := w) (hw := hw) i s b).2]) p n
    simpa using this
  M_nonneg := by norm_num
  side := sideA
  sides s := by
    fin_cases s
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  chance := chanceA
  chance_pos b := by unfold chanceA; split_ifs <;> norm_num
  standing := chanceA
  standing_split L := by simp
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by fin_cases b <;> fin_cases b' <;> simp_all [kindA, chanceA]
  animal_lower b b' hb hb' := by apply le_of_lt; fin_cases b <;> fin_cases b' <;> simp_all [kindA, chanceA] <;> norm_num

noncomputable abbrev contractA (w : ℝ) (hw : 0 ≤ w) : Contract worldA := (specA w hw).contract

theorem chanceA_eq {w : ℝ} {hw : 0 ≤ w} (b : Fin 5) : (contractA w hw).chance b = chanceA b := rfl

theorem probA_eq {w : ℝ} {hw : 0 ≤ w} (s : Fin 2) : (contractA w hw).prob s = 1 := rfl

theorem badA {w : ℝ} {hw : 0 ≤ w} (s : Fin 2) : (contractA w hw).bad s 1 ↔ s = 1 := by
  show (worldA.actor 1 ∧ sideA 1 = s) ↔ s = 1
  constructor
  · rintro ⟨-, h⟩; rw [← h]; decide
  · rintro rfl; exact ⟨by decide, by decide⟩

theorem voterA (b : Fin 5) : Voter worldA () b ↔ b = 0 ∨ b = 1 := by
  unfold Voter
  fin_cases b <;> simp [genA]

theorem implementsA {w : ℝ} {hw : 0 ≤ w} (i : Inst) :
    Implements (contractA w hw) (Voter worldA ()) 1 (pA w hw) i i := by
  intro s b
  show welfareA w hw i s b = _
  unfold welfareA
  fin_cases s <;> simp [sideA]

theorem uptoA {T : ℕ} (hT : 1 ≤ T) : worldA.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ _, fun _ => worldA.mem_upto.2 ?_⟩
  fin_cases b <;> simp [genA, hT]

theorem wInA {w : ℝ} {hw : 0 ≤ w} {T : ℕ} (hT : 1 ≤ T) : wIn (contractA w hw) (Voter worldA ()) T = 2 := by
  unfold wIn
  rw [uptoA hT, Finset.sum_filter, Fin.sum_univ_five]
  norm_num [voterA, chanceA_eq, chanceA]

theorem wOutA {w : ℝ} {hw : 0 ≤ w} {T : ℕ} (hT : 1 ≤ T) : wOut (contractA w hw) (Voter worldA ()) T = 5 / 2 := by
  unfold wOut
  rw [uptoA hT, Finset.sum_filter, Fin.sum_univ_five]
  norm_num [voterA, chanceA_eq, chanceA]

theorem trusteeA_actor : worldA.actor 1 := by decide

theorem notVoterA : ∃ b, ¬ Voter worldA () b := ⟨2, by rw [voterA]; decide⟩

theorem someVoterA : ∃ b, Voter worldA () b := ⟨0, by rw [voterA]; decide⟩

theorem trusteeA_bad {w : ℝ} {hw : 0 ≤ w} : trusteeBad (contractA w hw) 1 = 1 := by
  unfold trusteeBad
  rw [show (contractA w hw).states = Finset.univ from rfl, Fin.sum_univ_two]
  simp [sideA]

theorem trusteeA_good {w : ℝ} {hw : 0 ≤ w} : trusteeGood (contractA w hw) 1 = 1 := by
  unfold trusteeGood
  rw [show (contractA w hw).states = Finset.univ from rfl, Fin.sum_univ_two]
  simp [sideA]

theorem condA {w : ℝ} {hw : 0 ≤ w} : ∀ᶠ T in atTop,
    (pA w hw).g * wIn (contractA w hw) (Voter worldA ()) T ≤ (pA w hw).L * wOut (contractA w hw) (Voter worldA ()) T :=
  (eventually_ge_atTop 1).mono fun T hT => by rw [wInA hT, wOutA hT]; norm_num [pA]

theorem welfareA_child {w : ℝ} {hw : 0 ≤ w} (i : Inst) :
    (contractA w hw).welfare i 1 2 = (i.out (pA w hw) true).other (pA w hw) := by
  show welfareA w hw i 1 2 = _
  unfold welfareA
  rw [ite_eq_right (by rw [voterA]; decide), ite_eq_left rfl]

theorem modelA_majority :
    MajorityFor (contractA (5 / 2) (by norm_num)) ({0, 1} : Finset (Fin 5)) Inst.majority Inst.floor ∧
      ¬ (contractA (5 / 2) (by norm_num)).Justified Inst.majority ∧
      (contractA (5 / 2) (by norm_num)).Justified Inst.floor := by
  refine ⟨voters_prefer_majority (implementsA .majority) (implementsA .floor) ⟨0, by simp⟩
    (fun b hb => by rw [voterA]; simpa using hb), fun hj => hj.2 Inst.floor (Set.mem_univ _)
    ((floor_vs_majority trusteeA_actor notVoterA (implementsA .majority) (implementsA .floor)).2 condA), ?_⟩
  have hfl : ∀ s b, (1 : ℝ) ≤ (contractA (5 / 2) (by norm_num)).welfare Inst.floor s b := by
    intro s b
    show 1 ≤ welfareA _ _ Inst.floor s b
    unfold welfareA
    simp only [out_floor, Out.voter, Out.other, pA]
    split_ifs <;> norm_num
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l' with
  | floor => exact superior_irrefl _
  | majority =>
      exact not_superior_of_floor hfl ⟨1, 2, by rw [welfareA_child, out_majority]; norm_num [Out.other, pA]⟩
  | veto => exact not_superior_of_floor hfl ⟨1, 2, by rw [welfareA_child, out_veto]; norm_num [Out.other, pA]⟩
  | weighted =>
      exact not_superior_of_floor hfl ⟨1, 2, by
        rw [welfareA_child, out_weighted_heavy _ (by norm_num [pA])]; norm_num [Out.other, pA]⟩
  | checkedVeto =>
      exact not_superior_of_floor hfl ⟨1, 2, by rw [welfareA_child, out_checked]; norm_num [Out.other, pA]⟩

theorem modelA_guardians :
    (contractA (5 / 2) (by norm_num)).Superior Inst.checkedVeto Inst.veto ∧
    (contractA (5 / 2) (by norm_num)).Superior Inst.veto Inst.weighted ∧
    (contractA (5 / 2) (by norm_num)).Superior Inst.floor Inst.majority ∧
    (contractA (5 / 2) (by norm_num)).Superior Inst.checkedVeto Inst.majority ∧
    (contractA (5 / 2) (by norm_num)).Superior Inst.floor Inst.checkedVeto ∧
    (contractA (5 / 2) (by norm_num)).Superior Inst.floor Inst.veto ∧
    ¬ (contractA (5 / 2) (by norm_num)).Superior Inst.veto Inst.majority := by
  have h := guardians_ranked (C := contractA (5 / 2) (by norm_num)) trusteeA_actor someVoterA notVoterA (by norm_num [pA]) (implementsA .majority)
    (implementsA .floor) (implementsA .veto) (implementsA .weighted) (implementsA .checkedVeto) condA
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ?_⟩
  rw [veto_vs_majority trusteeA_actor notVoterA (implementsA .majority) (implementsA .veto)]
  intro hev
  obtain ⟨T, hT, hT1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  rw [trusteeA_bad, trusteeA_good, wInA hT1, wOutA hT1] at hT
  norm_num [pA] at hT

theorem modelA_light_needed :
    (∀ s b, (contractA 1 (by norm_num)).welfare Inst.weighted s b =
      (contractA 1 (by norm_num)).welfare Inst.majority s b) ∧
    ¬ (contractA 1 (by norm_num)).Superior Inst.veto Inst.weighted := by
  have hl : (pA 1 (by norm_num)).w < (pA 1 (by norm_num)).v := by norm_num [pA]
  have heq := light_is_majority hl (implementsA (w := 1) (hw := by norm_num) .majority)
    (implementsA (w := 1) (hw := by norm_num) .weighted)
  refine ⟨heq, fun hs => ?_⟩
  have hs' := superior_of_same heq hs
  rw [veto_vs_majority trusteeA_actor notVoterA (implementsA .majority) (implementsA .veto)] at hs'
  obtain ⟨T, hT, hT1⟩ := (hs'.and (eventually_ge_atTop 1)).exists
  rw [trusteeA_bad, trusteeA_good, wInA hT1, wOutA hT1] at hT
  norm_num [pA] at hT

theorem persons_needed :
    ¬ 2 * ∑ b ∈ ({0, 3} : Finset (Fin 5)).filter (fun b => worldA.lineage b = 0),
        (contractA (5 / 2) (by norm_num)).chance b ≤
      ∑ b ∈ ({0, 3} : Finset (Fin 5)), (contractA (5 / 2) (by norm_num)).chance b := by
  have hf : ({0, 3} : Finset (Fin 5)).filter (fun b => worldA.lineage b = 0) = {0} := by decide
  rw [hf, Finset.sum_singleton, Finset.sum_pair (by decide)]
  simp only [chanceA]
  norm_num

def genB : Fin 2 → ℕ := ![0, 1]

abbrev worldB : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen := genB
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

noncomputable abbrev specB (wf : Bool → Fin 2 → Fin 2 → ℝ) (h0 : ∀ l s b, 0 ≤ wf l s b)
    (h4 : ∀ l s b, wf l s b ≤ 4) : Spec worldB where
  Law := Bool
  feasible := Set.univ
  welfare := wf
  K := 0
  M := 2 * 4
  low l s b := by linarith [h0 l s b]
  room l s p n := by
    have := room_fin (W := worldB) (fun b => wf l s b + 0) (B := 4) (fun b => by linarith [h0 l s b])
      (fun b => by linarith [h4 l s b]) p n
    simpa using this
  M_nonneg := by norm_num
  side b := b
  sides s := ⟨s, trivial, rfl⟩
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by apply le_of_lt; simp at h

theorem uptoB {T : ℕ} (hT : 1 ≤ T) : worldB.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ _, fun _ => worldB.mem_upto.2 ?_⟩
  fin_cases b <;> simp [genB, hT]

theorem voterB (b : Fin 2) : Voter worldB () b ↔ b = 0 := by
  unfold Voter
  fin_cases b <;> simp [genB]

noncomputable def growthB (l : Bool) (_ : Fin 2) (b : Fin 2) : ℝ :=
  if l then (if b = 0 then 2 else 3 / 2) else (if b = 0 then 1 else 3)

theorem growthB_bounds : (∀ l s b, 0 ≤ growthB l s b) ∧ ∀ l s b, growthB l s b ≤ 4 :=
  ⟨fun l _ b => by unfold growthB; split_ifs <;> norm_num, fun l _ b => by unfold growthB; split_ifs <;> norm_num⟩

noncomputable abbrev contractGrowth : Contract worldB := (specB growthB growthB_bounds.1 growthB_bounds.2).contract

theorem valueGrowth {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) :
    contractGrowth.value T φ true = 2 * (φ 2 + φ (3 / 2)) ∧ contractGrowth.value T φ false = 2 * (φ 1 + φ 3) := by
  constructor
  · show ∑ s : Fin 2, ∑ b ∈ worldB.upto T, (1 : ℝ) * 1 * φ (growthB true s b) = _
    rw [uptoB hT]
    simp [Fin.sum_univ_two, growthB]
    ring
  · show ∑ s : Fin 2, ∑ b ∈ worldB.upto T, (1 : ℝ) * 1 * φ (growthB false s b) = _
    rw [uptoB hT]
    simp [Fin.sum_univ_two, growthB]
    ring

open Classical in

theorem growth_needed :
    (∀ s b, contractGrowth.welfare true s b = if Voter worldB () b then 1 + 1 else 3 - 3 / 2) ∧
    (∀ s b, contractGrowth.welfare false s b = if Voter worldB () b then 1 else 3) ∧
    ¬ ((3 : ℝ) ≤ 1) ∧
    (∀ T, 1 ≤ T → netGain contractGrowth true false T < 0) ∧
    MajorityFor contractGrowth {0} true false ∧ contractGrowth.Justified true := by
  have law : ∀ s b, contractGrowth.welfare true s b = if Voter worldB () b then 1 + 1 else 3 - 3 / 2 := by
    intro s b
    show growthB true s b = _
    fin_cases b <;> norm_num [growthB, voterB]
  have alt : ∀ s b, contractGrowth.welfare false s b = if Voter worldB () b then 1 else 3 := by
    intro s b
    show growthB false s b = _
    fin_cases b <;> norm_num [growthB, voterB]
  refine ⟨law, alt, by norm_num, fun T hT => ?_, ?_, ?_⟩
  · rw [← value_id_sub, (valueGrowth hT id).1, (valueGrowth hT id).2]
    norm_num
  · refine majority_of_grouped (fP := fun _ => 1 + 1) (fQ := fun _ => 3 - 3 / 2) (fP' := fun _ => 1)
      (fQ' := fun _ => 3) law alt ?_ ⟨0, by simp⟩ (fun b hb => by rw [voterB]; simpa using hb)
    rw [expect_const, expect_const]
    have := mass_pos (C := contractGrowth)
    nlinarith
  · refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
    cases l'
    · have hev := hsup.1.apply (fun x => min x 2) (chooser_min 2)
      obtain ⟨T, hT, hT1⟩ := (hev.and (eventually_ge_atTop 1)).exists
      rw [(valueGrowth hT1 _).1, (valueGrowth hT1 _).2] at hT
      norm_num [min_def] at hT
    · exact superior_irrefl _ hsup

noncomputable def finiteB (l : Bool) (_ : Fin 2) (b : Fin 2) : ℝ :=
  if l then (if b = 0 then 4 else 0) else 1

theorem finiteB_bounds : (∀ l s b, 0 ≤ finiteB l s b) ∧ ∀ l s b, finiteB l s b ≤ 4 :=
  ⟨fun l _ b => by unfold finiteB; split_ifs <;> norm_num, fun l _ b => by unfold finiteB; split_ifs <;> norm_num⟩

noncomputable abbrev contractFinite : Contract worldB := (specB finiteB finiteB_bounds.1 finiteB_bounds.2).contract

theorem wInFinite {T : ℕ} (hT : 1 ≤ T) : wIn contractFinite (Present worldB) T = 1 := by
  unfold wIn
  rw [uptoB hT, Finset.sum_filter, Fin.sum_univ_two]
  norm_num [Present, genB]

theorem wOutFinite {T : ℕ} (hT : 1 ≤ T) : wOut contractFinite (Present worldB) T = 1 := by
  unfold wOut
  rw [uptoB hT, Finset.sum_filter, Fin.sum_univ_two]
  norm_num [Present, genB]

open Classical in

theorem everyLater_needed :
    TwoGroup contractFinite (Present worldB) true false 1 1 3 1 ∧ contractFinite.Justified true := by
  have h : TwoGroup contractFinite (Present worldB) true false 1 1 3 1 := by
    refine ⟨le_rfl, by norm_num, one_pos, fun s b => ?_, fun s b => ?_⟩
    · show finiteB true s b = _
      fin_cases b <;> norm_num [finiteB, Present, genB]
    · show finiteB false s b = _
      fin_cases b <;> norm_num [finiteB, Present, genB]
  refine ⟨h, Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · rw [h.superior_iff ⟨1, by simp [Present, genB]⟩] at hsup
    obtain ⟨T, hT, hT1⟩ := (hsup.and (eventually_ge_atTop 1)).exists
    rw [wInFinite hT1, wOutFinite hT1] at hT
    norm_num at hT
  · exact superior_irrefl _ hsup

def kindC : Fin 5 → Kind := ![.human, .human, .ai, .ai, .ai]

def substrateC : Fin 5 → Substrate := ![.body, .body, .cyber, .cyber, .cyber]

def lineageC : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2]

abbrev worldC : World where
  Being := Fin 5
  Entity := Unit
  kind := kindC
  substrate := substrateC
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 3
  lineage := lineageC
  lives b := by fin_cases b <;> simp [kindC, substrateC, Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindC]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [lineageC, kindC]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [lineageC, kindC]

noncomputable def chanceC : Fin 5 → ℝ := ![1, 1, 1 / 3, 1 / 3, 1 / 3]

noncomputable def welfareC (l : Bool) (_ : Fin 2) (b : Fin 5) : ℝ :=
  if l then (if kindC b = .ai then 2 else 0) else 1

theorem welfareC_bounds : (∀ l s b, 0 ≤ welfareC l s b) ∧ ∀ l s b, welfareC l s b ≤ 2 :=
  ⟨fun l _ b => by unfold welfareC; split_ifs <;> norm_num, fun l _ b => by unfold welfareC; split_ifs <;> norm_num⟩

theorem lineageC_split (L : Fin 3) : ∑ b ∈ Finset.univ.filter (fun b => lineageC b = L), chanceC b = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases L <;> norm_num [lineageC, chanceC]

noncomputable abbrev specC : Spec worldC where
  Law := Bool
  feasible := Set.univ
  welfare := welfareC
  K := 0
  M := 5 * 2
  low l s b := by linarith [welfareC_bounds.1 l s b]
  room l s p n := by
    have := room_fin (W := worldC) (fun b => welfareC l s b + 0) (B := 2)
      (fun b => by linarith [welfareC_bounds.1 l s b]) (fun b => by linarith [welfareC_bounds.2 l s b]) p n
    simpa using this
  M_nonneg := by norm_num
  side b := if b = 0 then 0 else 1
  sides s := by
    fin_cases s
    · exact ⟨0, trivial, by decide⟩
    · exact ⟨1, trivial, by decide⟩
  chance := chanceC
  chance_pos b := by fin_cases b <;> norm_num [chanceC]
  standing _ := 1
  standing_split L := by
    rw [show (worldC.finite_lineage L).toFinset = Finset.univ.filter (fun b => lineageC b = L) by
      ext b; simp]
    exact lineageC_split L
  copies_equal b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [lineageC, chanceC]
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by apply le_of_lt; fin_cases b <;> simp_all [kindC]

noncomputable abbrev contractC : Contract worldC := specC.contract

theorem chanceC_eq (b : Fin 5) : contractC.chance b = chanceC b := rfl

theorem expWelfareC (l : Bool) (b : Fin 5) : contractC.expWelfare l b = 2 * welfareC l 0 b := by
  show ∑ s : Fin 2, (1 : ℝ) * welfareC l s b = _
  rw [Fin.sum_univ_two]
  simp only [welfareC, one_mul]
  ring

theorem prefersC (b : Fin 5) :
    contractC.expWelfare false b < contractC.expWelfare true b ↔ kindC b = .ai := by
  rw [expWelfareC, expWelfareC]
  fin_cases b <;> norm_num [welfareC, kindC]

open Classical in

theorem copies_capture_contrast :
    MajorityFor contractC Finset.univ true false ∧
    ¬ StandingMajorityFor contractC Finset.univ true false ∧
    contractC.Superior false true ∧
    2 * ∑ b ∈ (Finset.univ : Finset (Fin 5)).filter (fun b => worldC.lineage b = 2), contractC.chance b ≤
      ∑ b ∈ (Finset.univ : Finset (Fin 5)), contractC.chance b := by
  have hf : (Finset.univ.filter fun b => contractC.expWelfare false b < contractC.expWelfare true b) =
      Finset.univ.filter fun b : Fin 5 => kindC b = .ai :=
    Finset.filter_congr fun b _ => prefersC b
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MajorityFor
    rw [hf]
    decide
  · unfold StandingMajorityFor
    rw [hf, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [chanceC_eq, chanceC, kindC]
  · have h : TwoGroup contractC (fun b => worldC.kind b = .ai) true false 1 1 1 1 := by
      refine ⟨le_rfl, by norm_num, one_pos, fun s b => ?_, fun s b => ?_⟩
      · show welfareC true s b = _
        fin_cases b <;> norm_num [welfareC, kindC]
      · show welfareC false s b = _
        fin_cases b <;> norm_num [welfareC, kindC]
    rw [h.superior_iff ⟨0, by simp [kindC]⟩]
    refine Filter.Eventually.of_forall fun T => ?_
    have hu : worldC.upto T = Finset.univ := by
      ext b; exact ⟨fun _ => Finset.mem_univ _, fun _ => worldC.mem_upto.2 (Nat.zero_le _)⟩
    unfold wIn wOut
    rw [hu, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [chanceC_eq, chanceC, kindC]
  · exact no_lineage_majority (W := worldC) (C := contractC) Finset.univ (fun b _ => by fin_cases b <;> simp [kindC])
      (fun _ _ b' _ => Finset.mem_univ b') ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide⟩ 2

abbrev worldD : World where
  Being := ℕ
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := b
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_singleton 0⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (by decide)
  earth_now _ _ := rfl
  finite_upto T := Set.finite_le_nat T
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

noncomputable def welfareD (l : Bool) (_ : Fin 2) (b : ℕ) : ℝ := if l then (if b = 0 then 4 else 0) else 1

theorem welfareD_bounds (l : Bool) (s : Fin 2) (b : ℕ) : 0 ≤ welfareD l s b ∧ welfareD l s b ≤ 4 := by
  unfold welfareD; split_ifs <;> norm_num

noncomputable abbrev specD : Spec worldD where
  Law := Bool
  feasible := Set.univ
  welfare := welfareD
  K := 0
  M := 4
  low l s b := by linarith [(welfareD_bounds l s b).1]
  room l s p n := by
    calc ∑ b ∈ World.atGen worldD p n, (welfareD l s b + 0) ≤ ∑ b ∈ ({n} : Finset ℕ), (welfareD l s b + 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => ?_
          · exact Finset.mem_singleton.2 (Finset.mem_filter.1 hb).2.2
          · linarith [(welfareD_bounds l s b).1]
      _ ≤ 4 := by rw [Finset.sum_singleton]; linarith [(welfareD_bounds l s n).2]
  M_nonneg := by norm_num
  side b := ⟨b % 2, Nat.mod_lt _ (by norm_num)⟩
  sides s := ⟨s.val, trivial, Fin.ext (Nat.mod_eq_of_lt s.isLt)⟩
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by apply le_of_lt; simp at h

noncomputable abbrev contractD : Contract worldD := specD.contract

theorem everyLaterD : EveryLaterHuman worldD := fun n _ => ⟨n, rfl, rfl, fun _ h => h⟩

theorem perGenD : PerGen contractD 1 := by
  intro n
  calc ∑ b ∈ (worldD.upto n).filter (fun b => worldD.gen b = n), contractD.chance b
      ≤ ∑ b ∈ ({n} : Finset ℕ), contractD.chance b :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_singleton.2 (Finset.mem_filter.1 hb).2)
          fun b _ _ => (contractD.chance_pos b).le
    _ = 1 := by rw [Finset.sum_singleton]

open Classical in

theorem twoGroupD : TwoGroup contractD (Present worldD) true false 1 1 3 1 := by
  refine ⟨le_rfl, by norm_num, one_pos, fun s b => ?_, fun s b => ?_⟩
  · show welfareD true s b = _
    by_cases hb : b = 0
    · subst hb; norm_num [welfareD, Present]
    · have : ¬ Present worldD b := hb
      rw [ite_eq_right this]; norm_num [welfareD, hb]
  · show welfareD false s b = _
    by_cases hb : Present worldD b <;> simp [hb, welfareD]

open Classical in

theorem wInD : wIn contractD (Present worldD) 0 = 1 := by
  unfold wIn
  rw [show (worldD.upto 0).filter (Present worldD) = {0} by
    ext b
    rw [Finset.mem_filter, worldD.mem_upto, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩]
  rw [Finset.sum_singleton]

theorem modelD_discounting :
    (∀ T, 0 < discGain contractD (1 / 2) true false T) ∧ contractD.Superior false true :=
  discounting_underprovides twoGroupD everyLaterD perGenD (by norm_num) (by norm_num)
    (by rw [wInD]; norm_num)

end Models

end Lex.Representation
