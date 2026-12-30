import Lex.SureTable
import Lex.CoreAPGBridge

namespace Lex.JointIrrelevance

open Finset Filter Contract HybridRisk APCommonFactor FiniteLots
open Classical

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {K K' : Type*} {κ : W.Being → C.State → K}
  {κ' : W.Being → C.State → K'} {w v : C.State → W.Being → ℝ}

def SameMeans (C : Contract W) (cap : W.Being → Prop) (κ : W.Being → C.State → K) (κ' : W.Being → C.State → K')
    (w : C.State → W.Being → ℝ) : Prop := ∀ b, cap b → ∀ s, cmean C κ' w s b = cmean C κ w s b

theorem valueF_congr (h : SameMeans C cap κ κ' w) (T : ℕ) (φ : ℝ → ℝ) : valueF C cap κ' T φ w = valueF C cap κ T φ w := by
  refine sum_congr rfl fun b _ => ?_
  unfold posF
  split_ifs with hb
  · simp only [h b hb]
  · rfl

theorem prefersF_iff_of_joint (hw : SameMeans C cap κ κ' w) (hv : SameMeans C cap κ κ' v) :
    PrefersF C cap κ' w v ↔ PrefersF C cap κ w v := by
  unfold PrefersF; simp only [valueF_congr hw, valueF_congr hv]

theorem superiorF_iff_of_joint (hw : SameMeans C cap κ κ' w) (hv : SameMeans C cap κ κ' v) :
    SuperiorF C cap κ' w v ↔ SuperiorF C cap κ w v := by
  unfold SuperiorF; rw [prefersF_iff_of_joint hw hv]; simp only [valueF_congr hw, valueF_congr hv]

theorem prefersAPG_iff_of_joint {l l' : C.Law} (hl : SameMeans C cap κ (kG C) (C.welfare l))
    (hl' : SameMeans C cap κ (kG C) (C.welfare l')) : C.PrefersAPG cap l l' ↔ PrefersFL C cap κ l l' := by
  rw [CoreAPGBridge.prefersAPG_iff_prefersFL]; exact prefersF_iff_of_joint hl hl'

theorem superiorAPG_iff_of_joint {l l' : C.Law} (hl : SameMeans C cap κ (kG C) (C.welfare l))
    (hl' : SameMeans C cap κ (kG C) (C.welfare l')) : C.SuperiorAPG cap l l' ↔ SuperiorFL C cap κ l l' := by
  rw [CoreAPGBridge.superiorAPG_iff_superiorFL]; exact superiorF_iff_of_joint hl hl'

noncomputable def classChance (C : Contract W) (κ : W.Being → C.State → K) (w : C.State → W.Being → ℝ) (b : W.Being)
    (s : C.State) (y : ℝ) : ℝ := ∑ s' ∈ C.states.filter fun s' => κ b s' = κ b s, if w s' b = y then C.prob s' else 0

theorem sum_by_level (b : W.Being) (s : C.State) : ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' * w s' b =
    ∑ y ∈ C.states.image (fun s' => w s' b), y * classChance C κ w b s y := by
  unfold classChance
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s' hs' => ?_
  rw [sum_eq_single (w s' b)]
  · simp [mul_comm]
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (mem_image_of_mem _ (mem_filter.1 hs').1) h

theorem cmean_eq_of_indep {b : W.Being} {s : C.State}
    (h : ∀ y, classChance C κ' w b s y * clsW C κ b s = clsW C κ' b s * classChance C κ w b s y) :
    cmean C κ' w s b = cmean C κ w s b := by
  have h1 := clsW_pos (C := C) κ b s
  have h2 := clsW_pos (C := C) κ' b s
  have e1 : cmean C κ' w s b = (∑ y ∈ C.states.image (fun s' => w s' b), y * classChance C κ' w b s y) / clsW C κ' b s := by
    rw [← sum_by_level]; rfl
  have e2 : cmean C κ w s b = (∑ y ∈ C.states.image (fun s' => w s' b), y * classChance C κ w b s y) / clsW C κ b s := by
    rw [← sum_by_level]; rfl
  rw [e1, e2, div_eq_div_iff h2.ne' h1.ne', sum_mul, sum_mul]
  exact sum_congr rfl fun y _ => by linear_combination y * h y

theorem prefersAPG_iff_of_indep {l l' : C.Law}
    (h : ∀ m, m = l ∨ m = l' → ∀ b, cap b → ∀ s y, classChance C (kG C) (C.welfare m) b s y * clsW C κ b s =
      clsW C (kG C) b s * classChance C κ (C.welfare m) b s y) : C.PrefersAPG cap l l' ↔ PrefersFL C cap κ l l' :=
  prefersAPG_iff_of_joint (fun b hb s => cmean_eq_of_indep (h l (Or.inl rfl) b hb s))
    fun b hb s => cmean_eq_of_indep (h l' (Or.inr rfl) b hb s)

section Parity

open Lex.Checks.TwoOffices (world kindT badT)

noncomputable abbrev con {Law : Type} (tab : Law → Bool × Bool → Fin 5 → ℝ) : Contract world :=
  Assemble.assemble Law Set.univ
    { State := Bool × Bool, states := Finset.univ, bad := badT
      some_bad := fun s => ⟨if s.1 = true then 0 else 2, by rcases s with ⟨a, b⟩; cases a <;> simp [badT]⟩
      some_good := fun s => ⟨if s.1 = true then 2 else 0, trivial, by rcases s with ⟨a, b⟩; cases a <;> simp [badT]⟩
      bad_possible := fun b _ => by
        fin_cases b
        · exact ⟨⟨(true, true), by simp [badT]⟩, ⟨(false, false), by simp [badT]⟩⟩
        · exact ⟨⟨(true, true), by simp [badT]⟩, ⟨(false, false), by simp [badT]⟩⟩
        · exact ⟨⟨(false, false), by simp [badT]⟩, ⟨(true, true), by simp [badT]⟩⟩
        · exact ⟨⟨(false, false), by simp [badT]⟩, ⟨(true, true), by simp [badT]⟩⟩
        · exact ⟨⟨(true, false), by simp [badT]⟩, ⟨(true, true), by simp [badT]⟩⟩
      standing_split := fun L => by
        simp; exact Finset.card_eq_one.2 ⟨L, by ext x; simp⟩
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.table tab fun _ _ _ h => absurd trivial h)

noncomputable def tab (l : Bool) (s : Bool × Bool) (b : Fin 5) : ℝ :=
  if l = true ∧ b = 4 then if s.1 = s.2 then 4 else 0 else 1

theorem valueF_con {K : Type*} (κ : (con tab).State → K) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    valueF (con tab) (fun _ => True) (fun _ => κ) T φ ((con tab).welfare l) =
      ∑ b : Fin 5, ∑ s : Bool × Bool, φ (cmean (con tab) (fun _ => κ) ((con tab).welfare l) s b) := by
  unfold valueF
  rw [Checks.TwoOffices.upto_eq T]
  refine sum_congr rfl fun b _ => ?_
  unfold posF
  rw [ite_eq_left trivial]
  show (1 : ℝ) * ∑ s : Bool × Bool, (1 : ℝ) * _ = _
  rw [one_mul]
  exact sum_congr rfl fun s _ => one_mul _

theorem cmean_con {K : Type*} (κ : (con tab).State → K) (l : Bool) (s : Bool × Bool) (b : Fin 5) :
    cmean (con tab) (fun _ => κ) ((con tab).welfare l) s b =
      (∑ s' : Bool × Bool, if κ s' = κ s then tab l s' b else 0) / ∑ s' : Bool × Bool, if κ s' = κ s then (1 : ℝ) else 0 := by
  unfold cmean
  rw [sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl fun s' _ => ?_
  split_ifs
  · exact one_mul _
  · rfl

theorem superior_of_even {K : Type*} (κ : (con tab).State → K)
    (h : ∀ s, cmean (con tab) (fun _ => κ) ((con tab).welfare true) s (4 : Fin 5) = 2) :
    SuperiorFL (con tab) (fun _ => True) (fun _ => κ) true false := by
  have e1 : ∀ l s (b : Fin 5), (l = true → b ≠ 4) → cmean (con tab) (fun _ => κ) ((con tab).welfare l) s b = 1 := by
    intro l s b hb
    have ht : ∀ s', tab l s' b = 1 := fun s' => by
      unfold tab; exact ite_eq_right fun h => hb h.1 h.2
    rw [cmean_con]
    simp only [ht]
    refine div_self (ne_of_gt (sum_pos' (fun s' _ => ?_) ⟨s, mem_univ _, by simp⟩))
    split_ifs <;> norm_num
  have v0 : ∀ T φ, valueF (con tab) (fun _ => True) (fun _ => κ) T φ ((con tab).welfare false) =
      ∑ _b : Fin 5, ∑ _s : Bool × Bool, φ 1 := fun T φ => by
    rw [valueF_con]
    exact sum_congr rfl fun b _ => sum_congr rfl fun s _ => by rw [e1 false s b (by simp)]
  have v1 : ∀ T φ, valueF (con tab) (fun _ => True) (fun _ => κ) T φ ((con tab).welfare true) =
      ∑ b : Fin 5, ∑ _s : Bool × Bool, if b = 4 then φ 2 else φ 1 := fun T φ => by
    rw [valueF_con]
    refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
    by_cases hb : b = 4
    · rw [ite_eq_left hb, hb, h s]
    · rw [ite_eq_right hb, e1 true s b fun _ => hb]
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [v0, v1]
    refine sum_le_sum fun b _ => sum_le_sum fun _ _ => ?_
    split_ifs
    · exact hφ.1 (by norm_num)
    · exact le_rfl
  · rw [v0, v1]
    simp [Fin.sum_univ_five]; norm_num

theorem parity : SuperiorFL (con tab) (fun _ => True) (fun _ _ => ()) true false ∧
    SuperiorFL (con tab) (fun _ => True) (fun _ (s : Bool × Bool) => s.1) true false ∧
    SuperiorFL (con tab) (fun _ => True) (fun _ (s : Bool × Bool) => s.2) true false ∧
    ¬ (con tab).PrefersAPG (fun _ => True) true false ∧ ¬ (con tab).PrefersAPG (fun _ => True) false true := by
  have hinj : ∀ s s' : Bool × Bool, kG (con tab) (0 : Fin 5) s' = kG (con tab) (0 : Fin 5) s ↔ s' = s := by
    intro s s'
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h0 : badT s' 0 ↔ badT s 0 := decide_eq_decide.1 (congrFun h (0 : Fin 5))
    have h1 : badT s' 1 ↔ badT s 1 := decide_eq_decide.1 (congrFun h (1 : Fin 5))
    rcases s with ⟨a, b⟩; rcases s' with ⟨a', b'⟩
    simp [badT] at h0 h1
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all
  have hm : ∀ l (s : Bool × Bool) (b : Fin 5),
      cmean (con tab) (fun _ => kG (con tab) (0 : Fin 5)) ((con tab).welfare l) s b = tab l s b := fun l s b => by
    rw [cmean_con]
    simp only [hinj, sum_ite_eq', mem_univ, ite_true, div_one]
  have hv : ∀ T φ l, valueF (con tab) (fun _ => True) (kG (con tab)) T φ ((con tab).welfare l) =
      ∑ b : Fin 5, ∑ s : Bool × Bool, φ (tab l s b) := fun T φ l => by
    refine (valueF_con (kG (con tab) (0 : Fin 5)) T φ l).trans ?_
    simp only [hm]
  refine ⟨superior_of_even _ fun s => ?_, superior_of_even _ fun s => ?_, superior_of_even _ fun s => ?_, ?_, ?_⟩
  · rw [cmean_con]
    norm_num [tab, Fintype.sum_prod_type]
  · rw [cmean_con]
    rcases s with ⟨a, b⟩
    cases a <;> simp [tab, Fintype.sum_prod_type] <;> norm_num
  · rw [cmean_con]
    rcases s with ⟨a, b⟩
    cases b <;> simp [tab, Fintype.sum_prod_type] <;> norm_num
  · rw [CoreAPGBridge.prefersAPG_iff_prefersFL]
    intro h
    obtain ⟨T, hT⟩ := h.exists
    have := hT _ (chooser_min 1)
    rw [hv, hv] at this
    simp [tab, Fin.sum_univ_five, Fintype.sum_prod_type] at this
    norm_num at this
  · rw [CoreAPGBridge.prefersAPG_iff_prefersFL]
    intro h
    obtain ⟨T, hT⟩ := h.exists
    have := hT _ chooser_id
    rw [hv, hv] at this
    simp [tab, Fin.sum_univ_five, Fintype.sum_prod_type] at this
    norm_num at this

example : (con tab).PrefersAPG (fun _ => True) true false ↔
    PrefersFL (con tab) (fun _ => True) (fun _ (s : Bool × Bool) => decide (s.1 = s.2)) true false := by
  have hinj : ∀ s s' : Bool × Bool, kG (con tab) (0 : Fin 5) s' = kG (con tab) (0 : Fin 5) s ↔ s' = s := by
    intro s s'
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h0 : badT s' 0 ↔ badT s 0 := decide_eq_decide.1 (congrFun h (0 : Fin 5))
    have h1 : badT s' 1 ↔ badT s 1 := decide_eq_decide.1 (congrFun h (1 : Fin 5))
    rcases s with ⟨a, b⟩; rcases s' with ⟨a', b'⟩
    simp [badT] at h0 h1
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all
  have h : ∀ l, SameMeans (con tab) (fun _ => True) (fun _ (s : Bool × Bool) => decide (s.1 = s.2)) (kG (con tab))
      ((con tab).welfare l) := fun l b _ s => by
    refine (cmean_con (kG (con tab) (0 : Fin 5)) l s b).trans ((?_ : _ = tab l s b).trans (?_ : tab l s b = _))
    · simp only [hinj, sum_ite_eq', mem_univ, ite_true, div_one]
    · refine Eq.trans ?_ (cmean_con (fun s : Bool × Bool => decide (s.1 = s.2)) l s b).symm
      rcases s with ⟨x, y⟩
      by_cases hb : l = true ∧ b = 4
      · cases x <;> cases y <;> norm_num [tab, hb, Fintype.sum_prod_type, -Finset.sum_boole]
      · cases x <;> cases y <;> norm_num [tab, hb, Fintype.sum_prod_type, -Finset.sum_boole]
  exact prefersAPG_iff_of_joint (h true) (h false)

end Parity

section Districts

def inRecession {k : ℕ} (a : Fin k → Bool) : ℝ := ∏ i, if a i then 3 else 2
def inGood {k : ℕ} (a : Fin k → Bool) : ℝ := ∏ i, if a i then 2 else 3

theorem inRecession_pos {k : ℕ} (a : Fin k → Bool) : 0 < inRecession a := prod_pos fun i _ => by split_ifs <;> norm_num
theorem inGood_pos {k : ℕ} (a : Fin k → Bool) : 0 < inGood a := prod_pos fun i _ => by split_ifs <;> norm_num

theorem districts_iff (k : ℕ) : Weak univ (fun a : Fin k → Bool => inRecession a + inGood a)
    (fun a => 4 * inGood a / (inRecession a + inGood a)) (fun _ => 1) ↔ k ≤ 2 := by
  have hpos : ∀ a : Fin k → Bool, 0 < inRecession a + inGood a := fun a => add_pos (inRecession_pos a) (inGood_pos a)
  have hall : (∀ a : Fin k → Bool, 1 ≤ 4 * inGood a / (inRecession a + inGood a)) ↔ k ≤ 2 := by
    constructor
    · intro h
      have h1 := h fun _ => true
      rw [le_div_iff₀ (hpos _)] at h1
      simp only [inRecession, inGood, ite_true, prod_const, card_univ, Fintype.card_fin] at h1
      by_contra hk
      push Not at hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
      have h2 : (2 : ℝ) ^ n ≤ 3 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have h3 : (0 : ℝ) < 2 ^ n := by positivity
      rw [show 2 + n + 1 = n + 3 by ring, pow_add, pow_add] at h1
      norm_num at h1
      linarith
    · intro hk a
      rw [le_div_iff₀ (hpos _)]
      interval_cases k
      · simp [inRecession, inGood]; norm_num
      · simp only [inRecession, inGood, Fin.prod_univ_one]
        split_ifs <;> norm_num
      · simp only [inRecession, inGood, Fin.prod_univ_two]
        split_ifs <;> norm_num
  rw [← hall]
  constructor
  · intro h a
    by_contra ha
    push Not at ha
    refine absurd (weak_iff_caps.1 h 1) (not_le.2 (sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (hpos b).le)
      ⟨a, mem_univ _, mul_lt_mul_of_pos_left ?_ (hpos a)⟩))
    · rw [min_self]; exact min_le_right _ _
    · rw [min_self, min_eq_left ha.le]; exact ha
  · exact fun h φ hφ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hφ.1 (h a)) (hpos a).le

example : 4 * inGood (fun _ : Fin 1 => true) / (inRecession (fun _ : Fin 1 => true) + inGood fun _ : Fin 1 => true) = 8 / 5 ∧
    4 * inGood (fun _ : Fin 2 => true) / (inRecession (fun _ : Fin 2 => true) + inGood fun _ : Fin 2 => true) = 16 / 13 ∧
    4 * inGood (fun _ : Fin 3 => true) / (inRecession (fun _ : Fin 3 => true) + inGood fun _ : Fin 3 => true) = 32 / 35 := by
  norm_num [inRecession, inGood]

end Districts

end Lex.JointIrrelevance
