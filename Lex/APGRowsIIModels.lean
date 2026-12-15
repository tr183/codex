import Lex.APGRowsII
import Lex.Bottlenecks
import Lex.Catastrophe
import Lex.AIGovernance
import Lex.EqualRights
import Lex.Family
import Lex.Education
import Lex.Contracts
import Lex.CounterConst
import Lex.Torts
import Lex.WithinRules
import Lex.Existence
import Lex.MarketGaps
import Lex.CourtsChain
import Lex.General.Shared

open Finset Filter

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

section Tools

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem kG_eq_iff {b : W.Being} {s s' : C.State} : kG C b s' = kG C b s ↔ ∀ a, C.bad s' a ↔ C.bad s a := by
  constructor
  · intro h a
    have := congrFun h a
    simp only [kG] at this
    exact decide_eq_decide.1 this
  · intro h
    funext a
    simp only [kG]
    exact decide_eq_decide.2 (h a)

theorem cmean_congr_class {w w' : C.State → W.Being → ℝ} {b : W.Being} {s : C.State}
    (h : ∀ s', (∀ a, C.bad s' a ↔ C.bad s a) → w s' b = w' s' b) :
    cmean C (kG C) w s b = cmean C (kG C) w' s b := by
  unfold cmean
  congr 1
  refine Finset.sum_congr rfl fun s' hs' => ?_
  rw [h s' (kG_eq_iff.1 (Finset.mem_filter.1 hs').2)]

theorem cmean_const_class {w : C.State → W.Being → ℝ} {b : W.Being} {s : C.State}
    (h : ∀ s', (∀ a, C.bad s' a ↔ C.bad s a) → w s' b = w s b) : cmean C (kG C) w s b = w s b :=
  cmean_of_const_on fun s' hs' => h s' (kG_eq_iff.1 hs')

def ClassAgree (C : Contract W) (w w' : C.State → W.Being → ℝ) (b : W.Being) : Prop :=
  ∀ s, (∀ s', (∀ a, C.bad s' a ↔ C.bad s a) → w s' b = w' s' b) ∨
    (∀ s', (∀ a, C.bad s' a ↔ C.bad s a) → w s' b = w s b ∧ w' s' b = w' s b)

theorem ClassAgree.symm {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ClassAgree C w w' b) :
    ClassAgree C w' w b := fun s =>
  (h s).imp (fun h1 s' hs' => (h1 s' hs').symm) fun h1 s' hs' => ⟨(h1 s' hs').2, (h1 s' hs').1⟩

theorem classAgree_of_conduct {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ConductOnly C w b)
    (h' : ConductOnly C w' b) : ClassAgree C w w' b := fun s =>
  Or.inr fun s' hs' => ⟨h s' s hs', h' s' s hs'⟩

theorem cm_sub_eq_of_classAgree {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ClassAgree C w w' b)
    (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (cmean C (kG C) w s b) - ∑ s ∈ C.states, C.prob s * φ (cmean C (kG C) w' s b) =
      ∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases h s with h1 | h1
  · rw [cmean_congr_class h1, h1 s (fun _ => Iff.rfl), sub_self, sub_self]
  · rw [cmean_const_class (fun s' hs' => (h1 s' hs').1), cmean_const_class (fun s' hs' => (h1 s' hs').2)]

theorem posF_sub_eq_of_classAgree {w w' : C.State → W.Being → ℝ} {b : W.Being} (h : ClassAgree C w w' b)
    (φ : ℝ → ℝ) :
    posF C cap (kG C) φ w b - posF C cap (kG C) φ w' b =
      ∑ s ∈ C.states, C.prob s * φ (w s b) - ∑ s ∈ C.states, C.prob s * φ (w' s b) := by
  unfold posF
  split_ifs
  · exact cm_sub_eq_of_classAgree h φ
  · rfl

theorem valueF_sub_eq_of_classAgree {l l' : C.Law} (h : ∀ b, ClassAgree C (C.welfare l) (C.welfare l') b)
    (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap (kG C) T φ (C.welfare l) - valueF C cap (kG C) T φ (C.welfare l') =
      C.value T φ l - C.value T φ l' := by
  have e1 : C.value T φ l = Contract.valueP C T φ (C.welfare l) := rfl
  have e2 : C.value T φ l' = Contract.valueP C T φ (C.welfare l') := rfl
  rw [e1, e2, VeilRobust.valueP_eq_beings, VeilRobust.valueP_eq_beings]
  unfold valueF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub, posF_sub_eq_of_classAgree (h b) φ]

theorem prefersFL_iff_of_classAgree {l l' : C.Law} (h : ∀ b, ClassAgree C (C.welfare l) (C.welfare l') b) :
    PrefersFL C cap (kG C) l l' ↔ C.Prefers l l' := by
  unfold PrefersFL PrefersF Contract.Prefers
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => forall₂_congr fun φ _ => ?_)
  have := valueF_sub_eq_of_classAgree (cap := cap) h T φ
  constructor <;> intro h' <;> linarith

theorem superiorFL_iff_of_classAgree {l l' : C.Law} (h : ∀ b, ClassAgree C (C.welfare l) (C.welfare l') b) :
    SuperiorFL C cap (kG C) l l' ↔ C.Superior l l' := by
  unfold SuperiorFL SuperiorF Contract.Superior
  rw [← PrefersFL, prefersFL_iff_of_classAgree h]
  refine and_congr Iff.rfl (exists_congr fun φ => and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)))
  have := valueF_sub_eq_of_classAgree (cap := cap) h T φ
  constructor <;> intro h' <;> linarith

theorem superiorFL_of_classAgree {l l' : C.Law} (h : ∀ b, ClassAgree C (C.welfare l) (C.welfare l') b)
    (hs : C.Superior l l') : SuperiorFL C cap (kG C) l l' :=
  (superiorFL_iff_of_classAgree h).2 hs

theorem not_superiorFL_of_classAgree {l l' : C.Law} (h : ∀ b, ClassAgree C (C.welfare l) (C.welfare l') b)
    (hs : ¬ C.Superior l l') : ¬ SuperiorFL C cap (kG C) l l' :=
  fun h' => hs ((superiorFL_iff_of_classAgree h).1 h')

theorem co_of_ite {l : C.Law} {x : W.Being} {a c : ℝ}
    (hw : ∀ s b, C.welfare l s b = if C.bad s x then a else c) : CO C cap l := by
  intro b _ s s' h
  rw [hw, hw]
  by_cases hx : C.bad s x
  · rw [if_pos hx, if_pos ((h x).1 hx)]
  · rw [if_neg hx, if_neg (fun h' => hx ((h x).2 h'))]

theorem conductOnly_of_fn {J : Type*} (f : C.State → J) (hf : ∀ s s', (∀ a, C.bad s a ↔ C.bad s' a) → f s = f s')
    {w : C.State → W.Being → ℝ} {b : W.Being} (hw : ∀ s s', f s = f s' → w s b = w s' b) : ConductOnly C w b :=
  fun s s' h => hw s s' (hf s s' h)

noncomputable def postS (C : Contract W) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * φ (w s b)

noncomputable def cmS (C : Contract W) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * φ (cmean C (kG C) w s b)

theorem valueF_sub_le_of_bound {T : ℕ} {φ : ℝ → ℝ} {w w' : C.State → W.Being → ℝ} (m : W.Being → ℝ)
    (hp : ∀ b ∈ W.upto T, ¬ cap b → postS C φ w' b - postS C φ w b ≤ m b)
    (hc : ∀ b ∈ W.upto T, cap b → cmS C φ w' b - cmS C φ w b ≤ m b) :
    valueF C cap (kG C) T φ w' - valueF C cap (kG C) T φ w ≤ ∑ b ∈ W.upto T, C.chance b * m b := by
  unfold valueF
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold posF
  split_ifs with h
  · exact hc b hb h
  · exact hp b hb h

theorem valueF_lt_of_const {T : ℕ} {φ : ℝ → ℝ} {w w' : C.State → W.Being → ℝ} (c : ℝ) (hc0 : c < 0)
    (hne : (W.upto T).Nonempty)
    (hp : ∀ b ∈ W.upto T, ¬ cap b → postS C φ w' b - postS C φ w b ≤ c)
    (hc : ∀ b ∈ W.upto T, cap b → cmS C φ w' b - cmS C φ w b ≤ c) :
    valueF C cap (kG C) T φ w' < valueF C cap (kG C) T φ w := by
  have h1 := valueF_sub_le_of_bound (cap := cap) (fun _ => c) hp hc
  have h2 : ∑ b ∈ W.upto T, C.chance b * c < 0 :=
    Finset.sum_neg (fun b _ => mul_neg_of_pos_of_neg (C.chance_pos b) hc0) hne
  linarith

theorem not_prefersFL_of_lt {l l' : C.Law} {φ : ℝ → ℝ}
    (h : ∀ᶠ T in atTop, valueF C cap (kG C) T φ (C.welfare l) < valueF C cap (kG C) T φ (C.welfare l'))
    (hφ : Chooser φ) : ¬ PrefersFL C cap (kG C) l l' := by
  intro hp
  obtain ⟨T, h1, h2⟩ := (h.and hp).exists
  have := h2 φ hφ
  linarith

theorem not_superiorFL_of_lt {l l' : C.Law} {φ : ℝ → ℝ}
    (h : ∀ᶠ T in atTop, valueF C cap (kG C) T φ (C.welfare l) < valueF C cap (kG C) T φ (C.welfare l'))
    (hφ : Chooser φ) : ¬ SuperiorFL C cap (kG C) l l' :=
  fun hs => not_prefersFL_of_lt h hφ hs.1

theorem justifiedF_two_of_classAgree {l l' : C.Law} (hl : l ∈ C.feasible)
    (hall : ∀ m ∈ C.feasible, m = l ∨ m = l') (h : ∀ b, ClassAgree C (C.welfare l') (C.welfare l) b)
    (hn : ¬ C.Superior l' l) : JustifiedF C cap (kG C) l :=
  justifiedF_of_two hl hall (not_superiorFL_of_classAgree h hn)

alias sum_fst := General.Shared.sum_fst

theorem prefersFL_of_pos {l l' : C.Law}
    (hp : ∀ φ, Chooser φ → ∀ b, postS C φ (C.welfare l') b ≤ postS C φ (C.welfare l) b)
    (hc : ∀ φ, Chooser φ → ∀ b, cmS C φ (C.welfare l') b ≤ cmS C φ (C.welfare l) b) :
    PrefersFL C cap (kG C) l l' := by
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  have := valueF_sub_le_of_bound (C := C) (cap := cap) (T := T) (φ := φ) (w := C.welfare l)
    (w' := C.welfare l') (fun _ => 0) (fun b _ _ => by linarith [hp φ hφ b]) (fun b _ _ => by linarith [hc φ hφ b])
  simp only [mul_zero, Finset.sum_const_zero] at this
  linarith

theorem concave3 {φ : ℝ → ℝ} (hφ : Chooser φ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    (z - x) * φ y ≥ (z - y) * φ x + (y - x) * φ z := by
  have hzx0 : z - x ≠ 0 := by linarith
  have := hφ.2.2 (Set.mem_univ x) (Set.mem_univ z)
    (div_nonneg (by linarith : (0:ℝ) ≤ z - y) (by linarith : (0:ℝ) ≤ z - x))
    (div_nonneg (by linarith : (0:ℝ) ≤ y - x) (by linarith : (0:ℝ) ≤ z - x))
    (show (z - y) / (z - x) + (y - x) / (z - x) = 1 by field_simp; ring)
  simp only [smul_eq_mul] at this
  have e : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
  rw [e] at this
  have hzx : 0 < z - x := by linarith
  have := mul_le_mul_of_nonneg_left this hzx.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hzx.ne', mul_div_cancel₀ _ hzx.ne'] at this
  linarith

end Tools

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace Bottlenecks.Models

open Lex.Bottlenecks Lex.Bottlenecks.Models

section Gen

variable {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite} {L : Type}
  {p : ℝ} {hp : 0 < p ∧ p < 1} {w : L → Fin 2 × Fin 2 → ℕ → ℝ} {hw : ∀ l s n, w l s n ≤ 1}

theorem cls_iff (s s' : Fin 2 × Fin 2) :
    (∀ a, (contract ι g hfin L p hp w hw).bad s' a ↔ (contract ι g hfin L p hp w hw).bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact ((h (default, s.1)).2 rfl).symm
  · intro h a
    show a.2 = s'.1 ↔ a.2 = s.1
    rw [h]

theorem cmean_eq (l : L) (s : Fin 2 × Fin 2) (b : ι × Fin 2) :
    cmean (contract ι g hfin L p hp w hw) (kG _) ((contract ι g hfin L p hp w hw).welfare l) s b =
      (1 - p) * w l (s.1, 0) (g b.1) + p * w l (s.1, 1) (g b.1) := by
  have hfil : (contract ι g hfin L p hp w hw).states.filter
      (fun s' => kG (contract ι g hfin L p hp w hw) b s' = kG (contract ι g hfin L p hp w hw) b s) =
      {(s.1, 0), (s.1, 1)} := by
    ext ⟨i, e⟩
    rw [Finset.mem_filter, kG_eq_iff, cls_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      fin_cases e <;> simp [h]
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact ⟨Finset.mem_univ _, h⟩
  unfold cmean
  rw [hfil, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
  show (prob p (s.1, 0) * w l (s.1, 0) (g b.1) + prob p (s.1, 1) * w l (s.1, 1) (g b.1)) /
    (prob p (s.1, 0) + prob p (s.1, 1)) = _
  have h0 : prob p (s.1, 0) = (1 - p) / 2 := by simp [prob]
  have h1 : prob p (s.1, 1) = p / 2 := by simp [prob]
  rw [h0, h1, show (1 - p) / 2 + p / 2 = (1 / 2 : ℝ) by ring]
  field_simp

theorem post_eq (l : L) (b : ι × Fin 2) (φ : ℝ → ℝ) :
    postS (contract ι g hfin L p hp w hw) φ ((contract ι g hfin L p hp w hw).welfare l) b =
      (1 - p) / 2 * φ (w l (0, 0) (g b.1)) + p / 2 * φ (w l (0, 1) (g b.1)) +
      ((1 - p) / 2 * φ (w l (1, 0) (g b.1)) + p / 2 * φ (w l (1, 1) (g b.1))) := by
  show ∑ s : Fin 2 × Fin 2, prob p s * φ (w l s (g b.1)) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [prob]

theorem cm_eq (l : L) (b : ι × Fin 2) (φ : ℝ → ℝ) :
    cmS (contract ι g hfin L p hp w hw) φ ((contract ι g hfin L p hp w hw).welfare l) b =
      1 / 2 * φ ((1 - p) * w l (0, 0) (g b.1) + p * w l (0, 1) (g b.1)) +
      1 / 2 * φ ((1 - p) * w l (1, 0) (g b.1) + p * w l (1, 1) (g b.1)) := by
  unfold cmS
  refine (Finset.sum_congr rfl (g := fun s : Fin 2 × Fin 2 =>
    prob p s * φ ((1 - p) * w l (s.1, 0) (g b.1) + p * w l (s.1, 1) (g b.1))) fun s _ => ?_).trans ?_
  · show prob p s * φ _ = _
    rw [cmean_eq]
  · show ∑ s : Fin 2 × Fin 2, _ = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [prob]
    norm_num
    ring

end Gen

theorem upto_U (T : ℕ) : (world Unit (fun _ => 0) finU).upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (world Unit (fun _ => 0) finU).mem_upto.2 (Nat.zero_le T)

theorem upto_U_ne (T : ℕ) : ((world Unit (fun _ => 0) finU).upto T).Nonempty :=
  ⟨((), 0), (world Unit (fun _ => 0) finU).mem_upto.2 (Nat.zero_le T)⟩

theorem upto_N_ne (T : ℕ) : ((world ℕ id finN).upto T).Nonempty :=
  ⟨(0, 0), (world ℕ id finN).mem_upto.2 (Nat.zero_le T)⟩

theorem modelD_coAll (cap : (world Unit (fun _ => 0) finU).Being → Prop) : COAll CD cap := by
  intro l _
  fin_cases l
  · exact co_of_ite (wD_kind 0 0 (Or.inl ⟨rfl, rfl⟩))
  · exact co_of_ite (wD_kind 1 1 (Or.inr ⟨rfl, rfl⟩))
  · exact co_of_sure fun b _ s s' => by show wD 2 s 0 = wD 2 s' 0; simp [wD]

theorem modelD_G2 (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    SuperiorFL CD cap (kG CD) 2 0 ∧ SuperiorFL CD cap (kG CD) 2 1 ∧ ¬ JustifiedF CD cap (kG CD) 0 ∧
      ¬ JustifiedF CD cap (kG CD) 1 ∧ JustifiedF CD cap (kG CD) 2 := by
  obtain ⟨-, -, h20, h21, hn0, hn1, hj2⟩ := modelD
  have hco := modelD_coAll cap
  exact ⟨superiorG_of_co cap h20 (hco 0 (Set.mem_univ _)), superiorG_of_co cap h21 (hco 1 (Set.mem_univ _)),
    not_justifiedG_of_co cap hn0 (hco 0 (Set.mem_univ _)), not_justifiedG_of_co cap hn1 (hco 1 (Set.mem_univ _)),
    justifiedG_of_co cap hj2 hco⟩

theorem modelV_G2 (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    JustifiedF CV cap (kG CV) true ∧ JustifiedF CV cap (kG CV) false := by
  have hall : ∀ m ∈ CV.feasible, m = true ∨ m = false := fun m _ => by cases m <;> simp
  have hall' : ∀ m ∈ CV.feasible, m = false ∨ m = true := fun m _ => by cases m <;> simp
  refine ⟨justifiedF_of_two (Set.mem_univ _) hall ?_, justifiedF_of_two (Set.mem_univ _) hall' ?_⟩
  · refine not_superiorFL_of_lt (φ := fun x => min x (1 / 2)) (Filter.Eventually.of_forall fun T => ?_)
      (chooser_min _)
    refine valueF_lt_of_const (-1 / 32) (by norm_num) (upto_U_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [wV, min_def]
    · rw [cm_eq, cm_eq]; norm_num [wV, min_def]
  · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id
    refine valueF_lt_of_const (-5 / 32) (by norm_num) (upto_U_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [wV]
    · rw [cm_eq, cm_eq]; norm_num [wV]

theorem modelE_bound (cap : (world ℕ id finN).Being → Prop) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    valueF CE cap (kG CE) T φ (CE.welfare true) - valueF CE cap (kG CE) T φ (CE.welfare false) ≤
      2 * (φ (1 / 2) - φ (1 / 4)) + 2 * T * (φ 0 - φ (1 / 4)) := by
  have hc := concave3 hφ (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  let f : ℕ → ℝ := fun n => if n = 0 then φ (1 / 2) - φ (1 / 4) else φ 0 - φ (1 / 4)
  have h := valueF_sub_le_of_bound (C := CE) (cap := cap) (T := T) (φ := φ) (w := CE.welfare false)
    (w' := CE.welfare true) (fun b => f ((world ℕ id finN).gen b)) (fun b _ _ => ?_) (fun b _ _ => ?_)
  · rw [Catastrophe.sum_by_gen CE f T] at h
    simp only [genW_endless] at h
    rw [Finset.sum_range_succ'] at h
    simp only [f, Nat.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    linarith
  · obtain ⟨n, k⟩ := b
    rw [post_eq, post_eq]
    show _ ≤ f n
    cases n with
    | zero => simp only [f, if_true]; norm_num [wE, aftI]; linarith
    | succ n => simp only [f, Nat.succ_ne_zero, if_false]; norm_num [wE, aftI]; linarith
  · obtain ⟨n, k⟩ := b
    rw [cm_eq, cm_eq]
    show _ ≤ f n
    cases n with
    | zero => simp only [f, if_true]; norm_num [wE, aftI]; linarith
    | succ n => simp only [f, Nat.succ_ne_zero, if_false]; norm_num [wE, aftI]; linarith

theorem modelE_G2 (cap : (world ℕ id finN).Being → Prop) :
    SuperiorFL CE cap (kG CE) false true ∧ ¬ JustifiedF CE cap (kG CE) true ∧ JustifiedF CE cap (kG CE) false := by
  have hs : SuperiorFL CE cap (kG CE) false true := by
    refine ⟨(Filter.eventually_ge_atTop 1).mono fun T hT φ hφ => ?_, id, chooser_id,
      (Filter.eventually_ge_atTop 2).mono fun T hT => ?_⟩
    · have h := modelE_bound cap hφ T
      have h1 := concave3 hφ (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      have h2 : φ 0 ≤ φ (1 / 4) := hφ.1 (by norm_num)
      have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have : (T : ℝ) * (φ 0 - φ (1 / 4)) ≤ 1 * (φ 0 - φ (1 / 4)) :=
        mul_le_mul_of_nonpos_right hT' (by linarith)
      linarith
    · have h := modelE_bound cap chooser_id T
      have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
      have e1 : (id (1 / 2 : ℝ)) = 1 / 2 := rfl
      have e2 : (id (1 / 4 : ℝ)) = 1 / 4 := rfl
      have e3 : (id (0 : ℝ)) = 0 := rfl
      rw [e1, e2, e3] at h
      linarith
  refine ⟨hs, fun hj => hj.2 false (Set.mem_univ _) hs, justifiedF_of_superior_all (Set.mem_univ _) fun m _ hm => ?_⟩
  cases m
  · exact absurd rfl hm
  · exact hs

theorem modelER_G2 (cap : (world ℕ id finN).Being → Prop) :
    ¬ SuperiorFL CER cap (kG CER) false true ∧ JustifiedF CER cap (kG CER) true := by
  have hn : ¬ SuperiorFL CER cap (kG CER) false true := by
    refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id
    refine valueF_lt_of_const (-1 / 4) (by norm_num) (upto_N_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [wE, aftR]
    · rw [cm_eq, cm_eq]; norm_num [wE, aftR]
  exact ⟨hn, justifiedF_of_two (Set.mem_univ _) (fun m _ => by cases m <;> simp) hn⟩

theorem modelE1_G2 (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    ¬ SuperiorFL CE1 cap (kG CE1) false true ∧ JustifiedF CE1 cap (kG CE1) true := by
  have hn : ¬ SuperiorFL CE1 cap (kG CE1) false true := by
    refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id
    refine valueF_lt_of_const (-1 / 4) (by norm_num) (upto_U_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [wE, aftI]
    · rw [cm_eq, cm_eq]; norm_num [wE, aftI]
  exact ⟨hn, justifiedF_of_two (Set.mem_univ _) (fun m _ => by cases m <;> simp) hn⟩

end Bottlenecks.Models

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace Catastrophe.Models

open Lex.Catastrophe Lex.Catastrophe.Models
open Lex.Concentration.Models (prob pw gridA)

section Gen

variable {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite} {F : Set ℝ}
  {G H : ℝ → ℝ} {hG : ∀ l, G l ≤ 1} {hH : ∀ l, 0 ≤ H l} {p : ℝ} {hp : 0 < p ∧ p < 1}
  {aft : Fin 2 × Fin 2 → ℕ → Bool}

theorem cls_iff (s s' : Fin 2 × Fin 2) :
    (∀ a, (contract ι g hfin F G H hG hH p hp aft).bad s' a ↔ (contract ι g hfin F G H hG hH p hp aft).bad s a) ↔
      s'.1 = s.1 := by
  constructor
  · intro h
    exact ((h (default, s.1)).2 rfl).symm
  · intro h a
    show a.2 = s'.1 ↔ a.2 = s.1
    rw [h]

theorem cmean_eq (l : ℝ) (s : Fin 2 × Fin 2) (b : ι × Fin 2) :
    cmean (contract ι g hfin F G H hG hH p hp aft) (kG _) ((contract ι g hfin F G H hG hH p hp aft).welfare l) s b =
      (1 - p) * (contract ι g hfin F G H hG hH p hp aft).welfare l (s.1, 0) b +
        p * (contract ι g hfin F G H hG hH p hp aft).welfare l (s.1, 1) b := by
  have hfil : (contract ι g hfin F G H hG hH p hp aft).states.filter
      (fun s' => kG (contract ι g hfin F G H hG hH p hp aft) b s' =
        kG (contract ι g hfin F G H hG hH p hp aft) b s) = {(s.1, 0), (s.1, 1)} := by
    ext ⟨i, e⟩
    rw [Finset.mem_filter, kG_eq_iff, cls_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      fin_cases e <;> simp [h]
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact ⟨Finset.mem_univ _, h⟩
  unfold cmean
  rw [hfil, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
  show (prob p (s.1, 0) * _ + prob p (s.1, 1) * _) / (prob p (s.1, 0) + prob p (s.1, 1)) = _
  have h0 : prob p (s.1, 0) = (1 - p) / 2 := by simp [prob]
  have h1 : prob p (s.1, 1) = p / 2 := by simp [prob]
  rw [h0, h1, show (1 - p) / 2 + p / 2 = (1 / 2 : ℝ) by ring]
  field_simp

theorem post_eq (l : ℝ) (b : ι × Fin 2) (φ : ℝ → ℝ) :
    postS (contract ι g hfin F G H hG hH p hp aft) φ ((contract ι g hfin F G H hG hH p hp aft).welfare l) b =
      (1 - p) / 2 * φ ((contract ι g hfin F G H hG hH p hp aft).welfare l (0, 0) b) +
        p / 2 * φ ((contract ι g hfin F G H hG hH p hp aft).welfare l (0, 1) b) +
      ((1 - p) / 2 * φ ((contract ι g hfin F G H hG hH p hp aft).welfare l (1, 0) b) +
        p / 2 * φ ((contract ι g hfin F G H hG hH p hp aft).welfare l (1, 1) b)) := by
  show ∑ s : Fin 2 × Fin 2, prob p s * φ ((contract ι g hfin F G H hG hH p hp aft).welfare l s b) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [prob]
  norm_num

theorem cm_eq (l : ℝ) (b : ι × Fin 2) (φ : ℝ → ℝ) :
    cmS (contract ι g hfin F G H hG hH p hp aft) φ ((contract ι g hfin F G H hG hH p hp aft).welfare l) b =
      1 / 2 * φ ((1 - p) * (contract ι g hfin F G H hG hH p hp aft).welfare l (0, 0) b +
        p * (contract ι g hfin F G H hG hH p hp aft).welfare l (0, 1) b) +
      1 / 2 * φ ((1 - p) * (contract ι g hfin F G H hG hH p hp aft).welfare l (1, 0) b +
        p * (contract ι g hfin F G H hG hH p hp aft).welfare l (1, 1) b) := by
  unfold cmS
  refine (Finset.sum_congr rfl (g := fun s : Fin 2 × Fin 2 =>
    prob p s * φ ((1 - p) * (contract ι g hfin F G H hG hH p hp aft).welfare l (s.1, 0) b +
        p * (contract ι g hfin F G H hG hH p hp aft).welfare l (s.1, 1) b)) fun s _ => ?_).trans ?_
  · show prob p s * φ _ = _
    rw [cmean_eq]
  · show ∑ s : Fin 2 × Fin 2, _ = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [prob]
    norm_num
    ring

end Gen

theorem gridA_cases {l : ℝ} (hl : l ∈ (gridA : Set ℝ)) : l = 1 / 4 ∨ l = 1 / 2 ∨ l = 1 := by
  simpa [gridA] using hl

theorem upto_U_ne (T : ℕ) : ((world Unit (fun _ => 0) finU).upto T).Nonempty :=
  ⟨((), 0), (world Unit (fun _ => 0) finU).mem_upto.2 (Nat.zero_le T)⟩

theorem upto_N_ne (T : ℕ) : ((world ℕ id finN).upto T).Nonempty :=
  ⟨(0, 0), (world ℕ id finN).mem_upto.2 (Nat.zero_le T)⟩

theorem reversible_model_G2 (cap : (world ℕ id finN).Being → Prop) : JustifiedF CR cap (kG CR) (1 / 2 : ℝ) := by
  refine ⟨show (1 / 2 : ℝ) ∈ (gridA : Set ℝ) by simp [gridA], fun l hl hs => ?_⟩
  rcases gridA_cases hl with rfl | rfl | rfl
  · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id hs
    refine valueF_lt_of_const (-1 / 16) (by norm_num) (upto_N_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [aftR, gainM, harmM, pw_q, pw_h]
    · rw [cm_eq, cm_eq]; norm_num [aftR, gainM, harmM, pw_q, pw_h]
  · exact superiorFL_irrefl _ hs
  · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id hs
    refine valueF_lt_of_const (-1 / 4) (by norm_num) (upto_N_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [aftR, gainM, harmM, pw_1, pw_h]
    · rw [cm_eq, cm_eq]; norm_num [aftR, gainM, harmM, pw_1, pw_h]

theorem reversible_model_G2_changed :
    SuperiorFL CR (fun _ => True) (kG CR) (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      ¬ JustifiedF CR (fun _ => True) (kG CR) (1 / 4 : ℝ) := by
  have hs : SuperiorFL CR (fun _ => True) (kG CR) (1 / 2 : ℝ) (1 / 4 : ℝ) := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · have hm : φ (3 / 16) ≤ φ (1 / 4) := hφ.1 (by norm_num)
      have := valueF_sub_le_of_bound (C := CR) (cap := fun _ => True) (T := T) (φ := φ)
        (w := CR.welfare (1 / 2 : ℝ)) (w' := CR.welfare (1 / 4 : ℝ)) (fun _ => φ (3 / 16) - φ (1 / 4))
        (fun b _ h => absurd trivial h) (fun b _ _ => by
          rw [cm_eq, cm_eq]; norm_num [aftR, gainM, harmM, pw_q, pw_h]; linarith)
      have h2 : ∑ b ∈ (world ℕ id finN).upto T, CR.chance b * (φ (3 / 16) - φ (1 / 4)) ≤ 0 :=
        Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (CR.chance_pos b).le (by linarith)
      linarith
    · refine valueF_lt_of_const (-1 / 16) (by norm_num) (upto_N_ne T) (fun b _ h => absurd trivial h)
        (fun b _ _ => ?_)
      rw [cm_eq, cm_eq]; norm_num [aftR, gainM, harmM, pw_q, pw_h]
  exact ⟨hs, fun hj => hj.2 (1 / 2 : ℝ) (show (1 / 2 : ℝ) ∈ (gridA : Set ℝ) by simp [gridA]) hs⟩

theorem oneGen_model_G2 (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    JustifiedF C0 cap (kG C0) (1 / 2 : ℝ) := by
  refine ⟨show (1 / 2 : ℝ) ∈ (gridA : Set ℝ) by simp [gridA], fun l hl hs => ?_⟩
  rcases gridA_cases hl with rfl | rfl | rfl
  · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id hs
    refine valueF_lt_of_const (-1 / 16) (by norm_num) (upto_U_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [aftI, gainM, harmM, pw_q, pw_h]
    · rw [cm_eq, cm_eq]; norm_num [aftI, gainM, harmM, pw_q, pw_h]
  · exact superiorFL_irrefl _ hs
  · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id hs
    refine valueF_lt_of_const (-1 / 4) (by norm_num) (upto_U_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [post_eq, post_eq]; norm_num [aftI, gainM, harmM, pw_1, pw_h]
    · rw [cm_eq, cm_eq]; norm_num [aftI, gainM, harmM, pw_1, pw_h]

theorem oneGen_model_G2_changed :
    SuperiorFL C0 (fun _ => True) (kG C0) (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      ¬ JustifiedF C0 (fun _ => True) (kG C0) (1 / 4 : ℝ) := by
  have hs : SuperiorFL C0 (fun _ => True) (kG C0) (1 / 2 : ℝ) (1 / 4 : ℝ) := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · have hm : φ (3 / 16) ≤ φ (1 / 4) := hφ.1 (by norm_num)
      have := valueF_sub_le_of_bound (C := C0) (cap := fun _ => True) (T := T) (φ := φ)
        (w := C0.welfare (1 / 2 : ℝ)) (w' := C0.welfare (1 / 4 : ℝ)) (fun _ => φ (3 / 16) - φ (1 / 4))
        (fun b _ h => absurd trivial h) (fun b _ _ => by
          rw [cm_eq, cm_eq]; norm_num [aftI, gainM, harmM, pw_q, pw_h]; linarith)
      have h2 : ∑ b ∈ (world Unit (fun _ => 0) finU).upto T, C0.chance b * (φ (3 / 16) - φ (1 / 4)) ≤ 0 :=
        Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (C0.chance_pos b).le (by linarith)
      linarith
    · refine valueF_lt_of_const (-1 / 16) (by norm_num) (upto_U_ne T) (fun b _ h => absurd trivial h)
        (fun b _ _ => ?_)
      rw [cm_eq, cm_eq]; norm_num [aftI, gainM, harmM, pw_q, pw_h]
  exact ⟨hs, fun hj => hj.2 (1 / 2 : ℝ) (show (1 / 2 : ℝ) ∈ (gridA : Set ℝ) by simp [gridA]) hs⟩

end Catastrophe.Models

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace MK3

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {X : Type} [Fintype X] [Nonempty X] {L A : Type}
  {w : L → Fin 3 × X → Fin 3 → ℝ} {act : L → Fin 3 × X → Fin 3 → A} {fr : L → Fin 3 → Prop}

theorem cls_iff (s s' : Fin 3 × X) :
    (∀ a, (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr).bad s' a ↔
      (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr).bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact ((h s.1).2 rfl).symm
  · intro h a
    show a = s'.1 ↔ a = s.1
    rw [h]

theorem cmean_eq (l : L) (s : Fin 3 × X) (b : Fin 3) :
    cmean (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) (kG _)
      ((Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr).welfare l) s b =
      (∑ x : X, w l (s.1, x) b) / Fintype.card X := by
  have hfil : ∀ inst : DecidablePred (fun s' => kG (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) b s' =
        kG (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) b s),
      @Finset.filter _ (fun s' => kG (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) b s' =
        kG (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) b s) inst
        (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr).states =
      Finset.univ.filter (fun s' : Fin 3 × X => s'.1 = s.1) := by
    intro inst
    ext s'
    rw [Finset.mem_filter, Finset.mem_filter, kG_eq_iff, cls_iff]
  unfold cmean
  rw [hfil]
  show (∑ s' ∈ Finset.univ.filter (fun s' : Fin 3 × X => s'.1 = s.1), (1 : ℝ) * w l s' b) /
    ∑ s' ∈ Finset.univ.filter (fun s' : Fin 3 × X => s'.1 = s.1), (1 : ℝ) = _
  rw [sum_fst, sum_fst]
  simp

theorem post_eq (l : L) (b : Fin 3) (φ : ℝ → ℝ) :
    postS (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) φ
      ((Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr).welfare l) b = ∑ s : Fin 3 × X, φ (w l s b) := by
  show ∑ s : Fin 3 × X, (1 : ℝ) * φ (w l s b) = _
  simp

theorem cm_eq (l : L) (b : Fin 3) (φ : ℝ → ℝ) :
    cmS (Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr) φ
      ((Worlds.mk3 (kd := kd) (hna := hna) X L A w act fr).welfare l) b =
      ∑ s : Fin 3 × X, φ ((∑ x : X, w l (s.1, x) b) / Fintype.card X) := by
  unfold cmS
  refine Finset.sum_congr rfl fun s _ => ?_
  show (1 : ℝ) * φ _ = _
  rw [cmean_eq, one_mul]

theorem upto_ne (T : ℕ) : ((Worlds.pers 3 kd hna).upto T).Nonempty := by
  rw [Worlds.upto_pers]; exact Finset.univ_nonempty

end MK3

namespace AIGovernance.Models

open Lex.AIGovernance Lex.AIGovernance.Models

theorem info_model_G2 (cap : (Worlds.pers 3 kd3 kd3_na).Being → Prop) :
    SuperiorFL CI cap (kG CI) true false ∧ JustifiedF CI cap (kG CI) true ∧ ¬ JustifiedF CI cap (kG CI) false := by
  have hs : SuperiorFL CI cap (kG CI) true false := by
    refine ⟨prefersFL_of_pos (fun φ hφ b => ?_) (fun φ hφ b => ?_), id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [MK3.post_eq, MK3.post_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, wInfo]
      norm_num
      have h1 := concave3 hφ (show (0 : ℝ) < 7 / 8 by norm_num) (show (7 / 8 : ℝ) < 1 by norm_num)
      have h2 : φ 0 ≤ φ 1 := hφ.1 (by norm_num)
      linarith
    · rw [MK3.cm_eq, MK3.cm_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, wInfo, Fintype.card_fin]
      norm_num
      have h1 : φ (1 / 2) ≤ φ (21 / 32) := hφ.1 (by norm_num)
      have h2 : φ (1 / 2) ≤ φ (7 / 8) := hφ.1 (by norm_num)
      linarith
    · refine valueF_lt_of_const (-1 / 4) (by norm_num) (MK3.upto_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
      · rw [MK3.post_eq, MK3.post_eq]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, wInfo]
        norm_num
      · rw [MK3.cm_eq, MK3.cm_eq]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, wInfo, Fintype.card_fin]
        norm_num
  exact ⟨hs, justifiedF_of_two (Set.mem_univ _) (fun m _ => by cases m <;> simp) (superiorFL_asymm hs),
    fun hj => hj.2 true (Set.mem_univ _) hs⟩

theorem race_model_G2 (cap : (Worlds.pers 3 kd3 kd3_na).Being → Prop) :
    SuperiorFL CR cap (kG CR) true false ∧ JustifiedF CR cap (kG CR) true ∧ ¬ JustifiedF CR cap (kG CR) false := by
  have hs : SuperiorFL CR cap (kG CR) true false := by
    refine ⟨prefersFL_of_pos (fun φ hφ b => ?_) (fun φ hφ b => ?_), id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [MK3.post_eq, MK3.post_eq]
      have h1 := concave3 hφ (show (-1 : ℝ) < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 3 by norm_num)
      have h2 := concave3 hφ (show (-1 : ℝ) < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 2 by norm_num)
      have h3 : φ 0 ≤ φ (3 / 4) := hφ.1 (by norm_num)
      fin_cases b <;>
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wRace]
        norm_num
        linarith
    · rw [MK3.cm_eq, MK3.cm_eq]
      have h1 : φ (1 / 2) ≤ φ (5 / 8) := hφ.1 (by norm_num)
      fin_cases b <;>
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wRace, Fintype.card_prod,
          Fintype.card_fin]
        norm_num
        linarith
    · refine valueF_lt_of_const (-3 / 4) (by norm_num) (MK3.upto_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
      · rw [MK3.post_eq, MK3.post_eq]
        fin_cases b <;>
        · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wRace]
          norm_num
      · rw [MK3.cm_eq, MK3.cm_eq]
        fin_cases b <;>
        · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wRace, Fintype.card_prod,
            Fintype.card_fin]
          norm_num
  exact ⟨hs, justifiedF_of_two (Set.mem_univ _) (fun m _ => by cases m <;> simp) (superiorFL_asymm hs),
    fun hj => hj.2 true (Set.mem_univ _) hs⟩

theorem g_cls_iff (s s' : Fin 3 × Fin 2) : (∀ a, gcon.bad s' a ↔ gcon.bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact ((h (0, s.1)).2 rfl).symm
  · intro h a
    show a.2 = s'.1 ↔ a.2 = s.1
    rw [h]

theorem g_cmean_eq (l : Fin 3) (s : Fin 3 × Fin 2) (b : ℕ × Fin 3) :
    cmean gcon (kG gcon) (gcon.welfare l) s b = (gw l (s.1, 0) b.1 + gw l (s.1, 1) b.1) / 2 := by
  have hfil : gcon.states.filter (fun s' => kG gcon b s' = kG gcon b s) = {(s.1, 0), (s.1, 1)} := by
    ext ⟨i, e⟩
    rw [Finset.mem_filter, kG_eq_iff, g_cls_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      fin_cases e <;> simp [h]
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact ⟨Finset.mem_univ _, h⟩
  unfold cmean
  rw [hfil, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
  show ((1 / 6 : ℝ) * gw l (s.1, 0) b.1 + 1 / 6 * gw l (s.1, 1) b.1) / (1 / 6 + 1 / 6) = _
  ring

theorem g_post_eq (l : Fin 3) (b : ℕ × Fin 3) (φ : ℝ → ℝ) :
    postS gcon φ (gcon.welfare l) b = ∑ s : Fin 3 × Fin 2, 1 / 6 * φ (gw l s b.1) := rfl

theorem g_cm_eq (l : Fin 3) (b : ℕ × Fin 3) (φ : ℝ → ℝ) :
    cmS gcon φ (gcon.welfare l) b =
      ∑ s : Fin 3 × Fin 2, 1 / 6 * φ ((gw l (s.1, 0) b.1 + gw l (s.1, 1) b.1) / 2) := by
  unfold cmS
  refine Finset.sum_congr rfl fun s _ => ?_
  show (1 / 6 : ℝ) * φ _ = _
  rw [g_cmean_eq]

theorem genW_g (n : ℕ) : Catastrophe.genW gcon n = 3 := by
  unfold Catastrophe.genW
  have e : (gworld.upto n).filter (fun b => gworld.gen b = n) = {(n, 0), (n, 1), (n, 2)} := by
    ext ⟨k, i⟩
    simp only [Finset.mem_filter, World.upto, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    show (k ≤ n ∧ k = n) ↔ (k = n ∧ i = 0) ∨ (k = n ∧ i = 1) ∨ (k = n ∧ i = 2)
    fin_cases i <;> simp <;> omega
  rw [e, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
  show (1 : ℝ) + (1 + 1) = 3
  norm_num

theorem g_sum (a c : ℝ) (T : ℕ) :
    ∑ b ∈ gworld.upto T, gcon.chance b * (if b.1 = 0 then a else c) = 3 * a + 3 * T * c := by
  have := Catastrophe.sum_by_gen gcon (fun n => if n = 0 then a else c) T
  rw [show (∑ b ∈ gworld.upto T, gcon.chance b * (if b.1 = 0 then a else c)) =
    ∑ b ∈ gworld.upto T, gcon.chance b * (fun n => if n = 0 then a else c) (gworld.gen b) from rfl, this]
  simp only [genW_g]
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem g_upto_ne (T : ℕ) : (gworld.upto T).Nonempty := ⟨(0, 0), gworld.mem_upto.2 (Nat.zero_le T)⟩

theorem g_bound (cap : gworld.Being → Prop) {φ : ℝ → ℝ} {T : ℕ} {l l' : Fin 3} (a c : ℝ)
    (hp : ∀ b : ℕ × Fin 3, ¬ cap b → postS gcon φ (gcon.welfare l') b - postS gcon φ (gcon.welfare l) b ≤
      if b.1 = 0 then a else c)
    (hc : ∀ b : ℕ × Fin 3, cap b → cmS gcon φ (gcon.welfare l') b - cmS gcon φ (gcon.welfare l) b ≤
      if b.1 = 0 then a else c) :
    valueF gcon cap (kG gcon) T φ (gcon.welfare l') - valueF gcon cap (kG gcon) T φ (gcon.welfare l) ≤
      3 * a + 3 * T * c := by
  have := valueF_sub_le_of_bound (C := gcon) (cap := cap) (T := T) (φ := φ) (w := gcon.welfare l)
    (w' := gcon.welfare l') (fun b : ℕ × Fin 3 => if b.1 = 0 then a else c) (fun b _ h => hp b h)
    (fun b _ h => hc b h)
  rw [g_sum] at this
  exact this

theorem release_model_G2 (cap : gworld.Being → Prop) :
    SuperiorFL gcon cap (kG gcon) (1 : Fin 3) 0 ∧ SuperiorFL gcon cap (kG gcon) (2 : Fin 3) 0 ∧
      ¬ JustifiedF gcon cap (kG gcon) (0 : Fin 3) ∧ JustifiedF gcon cap (kG gcon) (1 : Fin 3) := by
  have h10 : SuperiorFL gcon cap (kG gcon) (1 : Fin 3) 0 := by
    refine ⟨(Filter.eventually_ge_atTop 1).mono fun T hT φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · have c1 := concave3 hφ (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      have c2 := concave3 hφ (show (0 : ℝ) < 3 / 8 by norm_num) (show (3 / 8 : ℝ) < 3 / 4 by norm_num)
      have m1 : φ (1 / 2) ≤ φ (3 / 4) := hφ.1 (by norm_num)
      have m2 : φ 0 ≤ φ (3 / 4) := hφ.1 (by norm_num)
      have h := g_bound cap (φ := φ) (l := 1) (l' := 0) (T := T) ((φ (3 / 4) - φ 0) / 6) (5 / 6 * (φ 0 - φ (3 / 4)))
        (fun b _ => ?_) (fun b _ => ?_)
      · have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
        have : (T : ℝ) * (φ 0 - φ (3 / 4)) ≤ 1 * (φ 0 - φ (3 / 4)) := mul_le_mul_of_nonpos_right hT' (by linarith)
        linarith
      · obtain ⟨n, k⟩ := b
        rw [g_post_eq, g_post_eq]
        cases n with
        | zero =>
          simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, aftD, if_true]
          norm_num
          linarith
        | succ n =>
          simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, aftD,
            Nat.succ_ne_zero, if_false]
          norm_num
          linarith
      · obtain ⟨n, k⟩ := b
        rw [g_cm_eq, g_cm_eq]
        cases n with
        | zero =>
          simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, aftD, if_true]
          norm_num
          linarith
        | succ n =>
          simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, aftD,
            Nat.succ_ne_zero, if_false]
          norm_num
          linarith
    · refine valueF_lt_of_const (-1 / 8) (by norm_num) (g_upto_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
      · obtain ⟨n, k⟩ := b
        rw [g_post_eq, g_post_eq]
        cases n <;> simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, aftD] <;>
          norm_num
      · obtain ⟨n, k⟩ := b
        rw [g_cm_eq, g_cm_eq]
        cases n <;> simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, aftD] <;>
          norm_num
  have hb20 : ∀ {φ : ℝ → ℝ}, Chooser φ → ∀ T : ℕ,
      valueF gcon cap (kG gcon) T φ (gcon.welfare 0) - valueF gcon cap (kG gcon) T φ (gcon.welfare 2) ≤
        3 * (φ (1 / 2) - φ (1 / 4)) + 3 * T * (φ 0 - φ (1 / 4)) := by
    intro φ hφ T
    have c1 := concave3 hφ (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine g_bound cap (l := 2) (l' := 0) _ _ (fun b _ => ?_) (fun b _ => ?_)
    · obtain ⟨n, k⟩ := b
      rw [g_post_eq, g_post_eq]
      cases n with
      | zero =>
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, if_true]
        norm_num
        linarith
      | succ n =>
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, Nat.succ_ne_zero,
          if_false]
        norm_num
        linarith
    · obtain ⟨n, k⟩ := b
      rw [g_cm_eq, g_cm_eq]
      cases n with
      | zero =>
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, if_true]
        norm_num
        linarith
      | succ n =>
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftR, Nat.succ_ne_zero,
          if_false]
        norm_num
        linarith
  have h20 : SuperiorFL gcon cap (kG gcon) (2 : Fin 3) 0 := by
    refine ⟨(Filter.eventually_ge_atTop 1).mono fun T hT φ hφ => ?_, id, chooser_id,
      (Filter.eventually_ge_atTop 2).mono fun T hT => ?_⟩
    · have h := hb20 hφ T
      have h1 := concave3 hφ (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      have h2 : φ 0 ≤ φ (1 / 4) := hφ.1 (by norm_num)
      have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have : (T : ℝ) * (φ 0 - φ (1 / 4)) ≤ 1 * (φ 0 - φ (1 / 4)) := mul_le_mul_of_nonpos_right hT' (by linarith)
      linarith
    · have h := hb20 chooser_id T
      have e1 : (id (1 / 2 : ℝ)) = 1 / 2 := rfl
      have e2 : (id (1 / 4 : ℝ)) = 1 / 4 := rfl
      have e3 : (id (0 : ℝ)) = 0 := rfl
      rw [e1, e2, e3] at h
      have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
  have h21 : ¬ SuperiorFL gcon cap (kG gcon) (2 : Fin 3) 1 := by
    refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall fun T => ?_) chooser_id
    refine valueF_lt_of_const (-3 / 8) (by norm_num) (g_upto_ne T) (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [g_post_eq, g_post_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftD]
      norm_num
    · rw [g_cm_eq, g_cm_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftD]
      norm_num
  refine ⟨h10, h20, fun hj => hj.2 1 (Set.mem_univ _) h10, ⟨Set.mem_univ _, fun l _ hs => ?_⟩⟩
  fin_cases l
  · exact superiorFL_asymm h10 hs
  · exact superiorFL_irrefl _ hs
  · exact h21 hs

theorem release_model_G2_changed :
    SuperiorFL gcon (fun _ => True) (kG gcon) (1 : Fin 3) 2 ∧ ¬ JustifiedF gcon (fun _ => True) (kG gcon) (2 : Fin 3) := by
  have hs : SuperiorFL gcon (fun _ => True) (kG gcon) (1 : Fin 3) 2 := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · have m1 : φ (1 / 4) ≤ φ (3 / 8) := hφ.1 (by norm_num)
      have m2 : φ (1 / 4) ≤ φ (3 / 4) := hφ.1 (by norm_num)
      have h := g_bound (fun _ => True) (l := 1) (l' := 2) (T := T) (φ := φ) 0 0
        (fun b h => absurd trivial h) (fun b _ => ?_)
      · linarith
      · rw [g_cm_eq, g_cm_eq]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftD]
        norm_num
        linarith
    · refine valueF_lt_of_const (-3 / 8) (by norm_num) (g_upto_ne T) (fun b _ h => absurd trivial h)
        (fun b _ _ => ?_)
      rw [g_cm_eq, g_cm_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gw, aftD]
      norm_num
  exact ⟨hs, fun hj => hj.2 1 (Set.mem_univ _) hs⟩

end AIGovernance.Models

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace EqualRights.Worlds

open Lex.EqualRights.Worlds

theorem sep {cap : B → Fin 2 → Prop} {L : Type} {F : Set L} {w : L → Fin 2 → B → ℝ}
    {hw0 : ∀ l s b, 0 ≤ w l s b} {hw1 : ∀ l s b, w l s b ≤ 1} {H : L → B → Fin 2 → Prop} {pw : B → ℝ}
    {hp0 : ∀ b, 0 ≤ pw b} {hp1 : ∑ b, pw b ≤ 1} : Sep (contract cap L F w hw0 hw1 H pw hp0 hp1) := by
  intro s s' h
  have h0 := h 0
  change badW s 0 ↔ badW s' 0 at h0
  fin_cases s <;> fin_cases s' <;> simp_all [badW]

theorem Compensated.independent_G2 (cp : (world Compensated.cap).Being → Prop) :
    JustifiedF Compensated.C cp (kG Compensated.C) .x :=
  justifiedG_of_sep cp sep Compensated.independent.1

theorem Copy.justified_h_G2 (cp : (world Copy.cap).Being → Prop) : JustifiedF Copy.C cp (kG Copy.C) .h :=
  justifiedG_of_sep cp sep Copy.justified_h

theorem Indivisible.justified_u_G2 (cp : (world Indivisible.cap).Being → Prop) :
    JustifiedF Indivisible.C cp (kG Indivisible.C) .u :=
  justifiedG_of_sep cp sep Indivisible.justified_u

theorem Indivisible.justified_lot_G2 (cp : (world Indivisible.cap).Being → Prop) :
    JustifiedF Indivisible.C cp (kG Indivisible.C) .lot :=
  justifiedG_of_sep cp sep Indivisible.justified_lot

theorem Power.p1_above_veil_G2 (cp : (world Power.cap).Being → Prop) :
    JustifiedWithinG Power.C cp {l | Power.C.EqualRights l} .e ∧ ¬ JustifiedF Power.C cp (kG Power.C) .e :=
  ⟨(justifiedWithinG_iff_of_sep sep).2 Power.p1_above_veil.1, not_justifiedG_of_sep cp sep Power.p1_above_veil.2⟩

theorem Power.power_not_kind_G2 (cp : (world Power.cap).Being → Prop) :
    JustifiedF Power.C cp (kG Power.C) .r0 ∧ ∀ l, JustifiedF Power.C cp (kG Power.C) l ↔ l = .r0 :=
  ⟨justifiedG_of_sep cp sep Power.power_not_kind.1,
    fun l => justifiedG_iff_of_sep cp sep (Power.power_not_kind.2.1 l)⟩

end EqualRights.Worlds

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace SmallW

open Lex.Worlds.Small

variable {L : Type} {feas : Set L} {w : L → S → B → ℝ} {fr : L → B → Unit → Prop}

theorem cls_iff (s s' : S) : (∀ a, (mk L feas w fr).bad s' a ↔ (mk L feas w fr).bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    have h3 := s.1.isLt
    have : s.1.val = s'.1.val := (h ⟨s.1.val, by omega⟩).2 rfl
    exact (Fin.ext this).symm
  · intro h a
    show a.val = s'.1.val ↔ a.val = s.1.val
    rw [h]

theorem cmean_eq (l : L) (s : S) (b : B) :
    cmean (mk L feas w fr) (kG _) ((mk L feas w fr).welfare l) s b = (w l (s.1, 0) b + w l (s.1, 1) b) / 2 := by
  have hfil : ∀ inst : DecidablePred (fun s' => kG (mk L feas w fr) b s' = kG (mk L feas w fr) b s),
      @Finset.filter _ (fun s' => kG (mk L feas w fr) b s' = kG (mk L feas w fr) b s) inst (mk L feas w fr).states =
      Finset.univ.filter (fun s' : S => s'.1 = s.1) := by
    intro inst
    ext s'
    rw [Finset.mem_filter, Finset.mem_filter, kG_eq_iff, cls_iff]
  unfold cmean
  rw [hfil]
  show (∑ s' ∈ Finset.univ.filter (fun s' : S => s'.1 = s.1), (1 : ℝ) * w l s' b) /
    ∑ s' ∈ Finset.univ.filter (fun s' : S => s'.1 = s.1), (1 : ℝ) = _
  rw [sum_fst, sum_fst]
  all_goals (simp [Fin.sum_univ_two]; try ring)

theorem post_eq (l : L) (b : B) (φ : ℝ → ℝ) :
    postS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b = ∑ s : S, φ (w l s b) := by
  show ∑ s : S, (1 : ℝ) * φ (w l s b) = _
  simp

theorem cm_eq (l : L) (b : B) (φ : ℝ → ℝ) :
    cmS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b = ∑ s : S, φ ((w l (s.1, 0) b + w l (s.1, 1) b) / 2) := by
  unfold cmS
  refine Finset.sum_congr rfl fun s _ => ?_
  show (1 : ℝ) * φ _ = _
  rw [cmean_eq, one_mul]

theorem co_of_fst {cap : world.Being → Prop} {l : L} (hw : ∀ j x x' b, w l (j, x) b = w l (j, x') b) :
    CO (mk L feas w fr) cap l := by
  intro b _ s s' h
  have e : s.1 = s'.1 := (cls_iff s' s).1 h
  obtain ⟨j, x⟩ := s
  obtain ⟨j', x'⟩ := s'
  simp only at e
  subst e
  exact hw j x x' b

theorem classAgree_fst {l l' : L} {b : B}
    (h : ∀ j, (∀ x, w l (j, x) b = w l' (j, x) b) ∨
      (∀ x x', w l (j, x) b = w l (j, x') b ∧ w l' (j, x) b = w l' (j, x') b)) :
    ClassAgree (mk L feas w fr) ((mk L feas w fr).welfare l) ((mk L feas w fr).welfare l') b := by
  intro s
  obtain ⟨j, x⟩ := s
  rcases h j with h1 | h1
  · left
    rintro ⟨j', x'⟩ hs'
    have e : j' = j := (cls_iff (j, x) (j', x')).1 hs'
    subst e
    exact h1 x'
  · right
    rintro ⟨j', x'⟩ hs'
    have e : j' = j := (cls_iff (j, x) (j', x')).1 hs'
    subst e
    exact h1 x' x

theorem lt_of_bound {cap : world.Being → Prop} {φ : ℝ → ℝ} {l l' : L} (m : B → ℝ)
    (hsum : ∑ b : B, ch b * m b < 0)
    (hp : ∀ b, postS (mk L feas w fr) φ ((mk L feas w fr).welfare l') b -
      postS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b ≤ m b)
    (hc : ∀ b, cmS (mk L feas w fr) φ ((mk L feas w fr).welfare l') b -
      cmS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b ≤ m b) (T : ℕ) :
    valueF (mk L feas w fr) cap (kG _) T φ ((mk L feas w fr).welfare l') <
      valueF (mk L feas w fr) cap (kG _) T φ ((mk L feas w fr).welfare l) := by
  have := valueF_sub_le_of_bound (C := mk L feas w fr) (cap := cap) (T := T) (φ := φ)
    (w := (mk L feas w fr).welfare l) (w' := (mk L feas w fr).welfare l') m (fun b _ _ => hp b) (fun b _ _ => hc b)
  rw [upto_all] at this
  have e : ∑ b ∈ (Finset.univ : Finset B), (mk L feas w fr).chance b * m b = ∑ b : B, ch b * m b := rfl
  linarith

end SmallW

namespace Family.Small

open Lex.Worlds.Small Lex.Family SmallW
open Lex.Family.Small hiding B S kindF subF world bad ch mk badMinority_mk upto_all V value_mk not_superior_mk

theorem incapable_world_G2 (cap : world.Being → Prop) :
    ¬ JustifiedF (icM 0) cap (kG (icM 0)) true ∧ JustifiedF (icM 10) cap (kG (icM 10)) true ∧
      JustifiedF (icM 10) cap (kG (icM 10)) false := by
  obtain ⟨-, h1, h2, h3, -⟩ := incapable_world
  have hco : ∀ g : ℝ, COAll (icM g) cap := fun g l _ => co_of_fst fun j x x' b => rfl
  exact ⟨not_justifiedG_of_co cap h1 (hco 0 true (Set.mem_univ _)), justifiedG_of_co cap h2 (hco 10),
    justifiedG_of_co cap h3 (hco 10)⟩

theorem divorce_world_G2 (cap : world.Being → Prop) :
    JustifiedF dvM cap (kG dvM) false ∧ JustifiedF dvM cap (kG dvM) true := by
  refine ⟨justifiedF_of_two (l' := true) (Set.mem_univ _) (fun m _ => by cases m <;> simp) ?_,
    justifiedF_of_two (l' := false) (Set.mem_univ _) (fun m _ => by cases m <;> simp) ?_⟩
  · refine not_superiorFL_of_lt (φ := fun x => min x (7 / 2)) (Filter.Eventually.of_forall
      (lt_of_bound (fun b => if b = 0 then 3 / 2 else if b = 1 then -2 else 0) ?_ (fun b => ?_) (fun b => ?_)))
      (chooser_min _)
    · simp [Fin.sum_univ_five, ch]; norm_num
    · rw [post_eq, post_eq]
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW] <;> norm_num [min_def]
    · rw [cm_eq, cm_eq]
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW] <;> norm_num [min_def]
  · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall
      (lt_of_bound (fun b => if b = 0 then -6 else if b = 1 then 3 else 0) ?_ (fun b => ?_) (fun b => ?_)))
      chooser_id
    · simp [Fin.sum_univ_five, ch]; norm_num
    · rw [post_eq, post_eq]
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW] <;> norm_num
    · rw [cm_eq, cm_eq]
      fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW] <;> norm_num

theorem guardian_world_G2 (cap : world.Being → Prop) :
    ¬ JustifiedF gM cap (kG gM) .none ∧ ¬ JustifiedF gM cap (kG gM) .blanket ∧ JustifiedF gM cap (kG gM) .evidence ∧
      ¬ SuperiorFL gM cap (kG gM) .blanket .none := by
  obtain ⟨-, h1, h2, h3, h4⟩ := guardian_world
  have hco : COAll gM cap := fun l _ => co_of_fst fun j x x' b => by cases l <;> rfl
  exact ⟨not_justifiedG_of_co cap h1 (hco _ (Set.mem_univ _)), not_justifiedG_of_co cap h2 (hco _ (Set.mem_univ _)),
    justifiedG_of_co cap h3 hco, not_superiorG_of_co cap h4 (hco _ (Set.mem_univ _))⟩

theorem capacity_world_G2 (cap : world.Being → Prop) :
    ¬ JustifiedF cM cap (kG cM) .void ∧ ¬ JustifiedF cM cap (kG cM) .enforce ∧ JustifiedF cM cap (kG cM) .voidable := by
  obtain ⟨hD, -, -, hJ⟩ := capacity_world
  have hloss : ∀ s, cM.bad s 0 → cM.welfare .enforce s 0 + cM.welfare .enforce s 3 <
      cM.welfare .voidable s 0 + cM.welfare .voidable s 3 := by
    rintro ⟨i, j⟩ hs
    fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
  have hch : cM.chance 0 = cM.chance 3 := by simp [ch]
  have hx : world.actor 0 := by decide
  have hs : cM.Superior .voidable .enforce := hD.superior (by decide) hch hx hloss
  have hca : ∀ b, ClassAgree cM (cM.welfare .voidable) (cM.welfare .enforce) b := by
    intro b
    refine classAgree_fst fun j => ?_
    fin_cases j
    · right
      intro x x'
      fin_cases b <;> fin_cases x <;> fin_cases x' <;> simp [cW]
    · left
      intro x
      fin_cases b <;> fin_cases x <;> simp [cW]
    · left
      intro x
      fin_cases b <;> fin_cases x <;> simp [cW]
  have hle : ∀ s b, cM.welfare .void s b ≤ cM.welfare .voidable s b := by
    rintro ⟨i, j⟩ b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [cW]
  refine ⟨not_justifiedG_of_le_lt cap hle ⟨((1 : Fin 3), (1 : Fin 2)), 0, by norm_num [cW]⟩ (Set.mem_univ _),
    fun hj => hj.2 .voidable (Set.mem_univ _) (superiorFL_of_classAgree hca hs),
    ⟨Set.mem_univ _, fun l _ hsl => ?_⟩⟩
  cases l
  · exact not_superiorFL_of_classAgree (fun b => (hca b).symm) (hJ.2 .enforce (Set.mem_univ _)) hsl
  · exact superiorFL_irrefl _ hsl
  · exact not_superiorG_of_le cap hle hsl

theorem divorce_transfers_world_G2 (cap : world.Being → Prop) : ¬ JustifiedF dvTM cap (kG dvTM) (false, 0) := by
  refine not_justifiedG_of_le_lt cap (l' := (true, fun s => dvW false s 0 - 5)) (fun s b => ?_)
    ⟨((1 : Fin 3), (1 : Fin 2)), 1, ?_⟩ (Set.mem_univ _)
  · obtain ⟨i, j⟩ := s
    show dvTW (false, 0) (i, j) b ≤ dvTW (true, fun s => dvW false s 0 - 5) (i, j) b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [dvTW, dvW]
  · show dvTW (false, 0) _ 1 < dvTW (true, fun s => dvW false s 0 - 5) _ 1
    norm_num [dvTW, dvW]

theorem barred_world_G2 (cap : world.Being → Prop) : ¬ JustifiedF bM cap (kG bM) false :=
  not_justifiedG_of_co cap barred_world.2.1 (co_of_fst fun j x x' b => rfl)

end Family.Small

namespace Education.SchoolModels

open Lex.Worlds.Small Lex.Education.SchoolModels SmallW

theorem s1_results_G2 (cap : world.Being → Prop) :
    JustifiedF cS1 cap (kG cS1) .exam ∧ ¬ JustifiedF cS1 cap (kG cS1) .free ∧ ¬ JustifiedF cS1 cap (kG cS1) .school := by
  have hfree : ∀ s b, cS1.welfare .free s b ≤ cS1.welfare .exam s b := fun s b => by
    show wS1 .free s b ≤ wS1 .exam s b
    simp only [wS1, childS1]
    split_ifs <;> norm_num
  have hschool : ∀ s b, cS1.welfare .school s b ≤ cS1.welfare .exam s b := fun s b => by
    show wS1 .school s b ≤ wS1 .exam s b
    simp only [wS1, childS1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l _ hs => ?_⟩,
    not_justifiedG_of_le_lt cap hfree ⟨((0 : Fin 3), (0 : Fin 2)), 3, by
      show wS1 .free _ 3 < wS1 .exam _ 3; norm_num [wS1, childS1]⟩ (Set.mem_univ _),
    not_justifiedG_of_le_lt cap hschool ⟨((1 : Fin 3), (1 : Fin 2)), 3, by
      show wS1 .school _ 3 < wS1 .exam _ 3; norm_num [wS1, childS1]⟩ (Set.mem_univ _)⟩
  cases l
  · exact not_superiorG_of_le cap hfree hs
  · exact superiorFL_irrefl _ hs
  · exact not_superiorG_of_le cap hschool hs

theorem s2_gen (fr : LS → B → Unit → Prop) (cap : world.Being → Prop) :
    JustifiedF (mk LS Set.univ wS2 fr) cap (kG _) .exam ∧ JustifiedF (mk LS Set.univ wS2 fr) cap (kG _) .school ∧
      ¬ JustifiedF (mk LS Set.univ wS2 fr) cap (kG _) .free := by
  have hfree : ∀ s b, (mk LS Set.univ wS2 fr).welfare .free s b ≤ (mk LS Set.univ wS2 fr).welfare .exam s b := fun s b => by
    show wS2 .free s b ≤ wS2 .exam s b
    simp only [wS2, childS2]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l _ hs => ?_⟩, ⟨Set.mem_univ _, fun l _ hs => ?_⟩,
    not_justifiedG_of_le_lt cap hfree ⟨((0 : Fin 3), (1 : Fin 2)), 3, by
      show wS2 .free _ 3 < wS2 .exam _ 3; norm_num [wS2, childS2]⟩ (Set.mem_univ _)⟩
  · cases l
    · exact not_superiorG_of_le cap hfree hs
    · exact superiorFL_irrefl _ hs
    · refine not_superiorFL_of_lt (φ := id) (Filter.Eventually.of_forall
        (lt_of_bound (fun b => if b = 3 then -2 else 0) ?_ (fun b => ?_) (fun b => ?_))) chooser_id hs
      · simp [Fin.sum_univ_five, ch]
      · rw [post_eq, post_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] <;> norm_num
      · rw [cm_eq, cm_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] <;> norm_num
  · cases l
    · refine not_superiorFL_of_lt (φ := fun x => min x 7) (Filter.Eventually.of_forall
        (lt_of_bound (fun b => if b = 3 then -12 else 0) ?_ (fun b => ?_) (fun b => ?_))) (chooser_min _) hs
      · simp [Fin.sum_univ_five, ch]
      · rw [post_eq, post_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] <;>
          norm_num [min_def]
      · rw [cm_eq, cm_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] <;>
          norm_num [min_def]
    · refine not_superiorFL_of_lt (φ := fun x => min x 7) (Filter.Eventually.of_forall
        (lt_of_bound (fun b => if b = 3 then -6 else 0) ?_ (fun b => ?_) (fun b => ?_))) (chooser_min _) hs
      · simp [Fin.sum_univ_five, ch]
      · rw [post_eq, post_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] <;>
          norm_num [min_def]
      · rw [cm_eq, cm_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2] <;>
          norm_num [min_def]
    · exact superiorFL_irrefl _ hs

theorem s2_results_G2 (cap : world.Being → Prop) :
    JustifiedF cS2 cap (kG cS2) .exam ∧ JustifiedF cS2 cap (kG cS2) .school ∧ ¬ JustifiedF cS2 cap (kG cS2) .free :=
  s2_gen _ cap

end Education.SchoolModels

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace SmallF

open Lex.Freedom.Small

variable {L : Type} {feas : Set L} {w : L → S4 → B3 → ℝ} {fr : L → B3 → Unit → Prop}

theorem cls_iff (s s' : S4) : (∀ a, (mk L feas w fr).bad s' a ↔ (mk L feas w fr).bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    have h0 : bad3 s' 0 ↔ bad3 s 0 := h 0
    have h1 : bad3 s' 1 ↔ bad3 s 1 := h 1
    obtain ⟨j, x⟩ := s
    obtain ⟨j', x'⟩ := s'
    fin_cases j <;> fin_cases j' <;> simp_all [bad3]
  · intro h a
    show bad3 s' a ↔ bad3 s a
    unfold bad3
    rw [h]

theorem cmean_eq (l : L) (s : S4) (b : B3) :
    cmean (mk L feas w fr) (kG _) ((mk L feas w fr).welfare l) s b = (w l (s.1, 0) b + w l (s.1, 1) b) / 2 := by
  have hfil : ∀ inst : DecidablePred (fun s' => kG (mk L feas w fr) b s' = kG (mk L feas w fr) b s),
      @Finset.filter _ (fun s' => kG (mk L feas w fr) b s' = kG (mk L feas w fr) b s) inst (mk L feas w fr).states =
      Finset.univ.filter (fun s' : S4 => s'.1 = s.1) := by
    intro inst
    ext s'
    rw [Finset.mem_filter, Finset.mem_filter, kG_eq_iff, cls_iff]
  unfold cmean
  rw [hfil]
  show (∑ s' ∈ Finset.univ.filter (fun s' : S4 => s'.1 = s.1), (1 : ℝ) * w l s' b) /
    ∑ s' ∈ Finset.univ.filter (fun s' : S4 => s'.1 = s.1), (1 : ℝ) = _
  rw [sum_fst, sum_fst]
  all_goals (simp [Fin.sum_univ_two]; try ring)

theorem post_eq (l : L) (b : B3) (φ : ℝ → ℝ) :
    postS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b = ∑ s : S4, φ (w l s b) := by
  show ∑ s : S4, (1 : ℝ) * φ (w l s b) = _
  simp

theorem cm_eq (l : L) (b : B3) (φ : ℝ → ℝ) :
    cmS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b = ∑ s : S4, φ ((w l (s.1, 0) b + w l (s.1, 1) b) / 2) := by
  unfold cmS
  refine Finset.sum_congr rfl fun s _ => ?_
  show (1 : ℝ) * φ _ = _
  rw [cmean_eq, one_mul]

theorem co_of_fst {cap : world3.Being → Prop} {l : L} (hw : ∀ j x x' b, w l (j, x) b = w l (j, x') b) :
    CO (mk L feas w fr) cap l := by
  intro b _ s s' h
  have e : s.1 = s'.1 := (cls_iff s' s).1 h
  obtain ⟨j, x⟩ := s
  obtain ⟨j', x'⟩ := s'
  simp only at e
  subst e
  exact hw j x x' b

theorem bound {cap : world3.Being → Prop} {φ : ℝ → ℝ} {l l' : L} (m : B3 → ℝ)
    (hp : ∀ b, postS (mk L feas w fr) φ ((mk L feas w fr).welfare l') b -
      postS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b ≤ m b)
    (hc : ∀ b, cmS (mk L feas w fr) φ ((mk L feas w fr).welfare l') b -
      cmS (mk L feas w fr) φ ((mk L feas w fr).welfare l) b ≤ m b) (T : ℕ) :
    valueF (mk L feas w fr) cap (kG _) T φ ((mk L feas w fr).welfare l') -
      valueF (mk L feas w fr) cap (kG _) T φ ((mk L feas w fr).welfare l) ≤ ∑ b : B3, chance3 b * m b := by
  have := valueF_sub_le_of_bound (C := mk L feas w fr) (cap := cap) (T := T) (φ := φ)
    (w := (mk L feas w fr).welfare l) (w' := (mk L feas w fr).welfare l') m (fun b _ _ => hp b) (fun b _ _ => hc b)
  rw [upto3] at this
  exact this

end SmallF

namespace CounterConst

open Lex.Freedom.Small Lex.CounterConst SmallF

theorem art12_curtailment_justified_G2 (cap : world3.Being → Prop) :
    JustifiedF libM cap (kG libM) false ∧ JustifiedF libM cap (kG libM) true := by
  obtain ⟨-, h1, h2, -⟩ := art12_curtailment_justified
  have hco : COAll libM cap := fun l _ => co_of_fst fun j x x' b => rfl
  exact ⟨justifiedG_of_co cap h1 hco, justifiedG_of_co cap h2 hco⟩

theorem art23_necessity_superior_G2 (cap : world3.Being → Prop) :
    SuperiorFL necM cap (kG necM) true false ∧ ¬ JustifiedF necM cap (kG necM) false := by
  have hs : SuperiorFL necM cap (kG necM) true false := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · have c1 := concave3 hφ (show (0 : ℝ) < 5 / 2 by norm_num) (show (5 / 2 : ℝ) < 5 by norm_num)
      have m1 : φ (5 / 2) ≤ φ 4 := hφ.1 (by norm_num)
      have m2 : φ 4 ≤ φ (9 / 2) := hφ.1 (by norm_num)
      have m3 : φ 4 ≤ φ 5 := hφ.1 (by norm_num)
      have h := bound (w := necW) (feas := Set.univ) (fr := freeR 1) (cap := cap) (T := T) (l := true) (l' := false) (φ := φ)
        (fun b => if b = 0 then 4 * (φ (5 / 2) - φ 5) else if b = 1 then 4 * (φ 5 - φ 4) else 0)
        (fun b => ?_) (fun b => ?_)
      · simp [Fin.sum_univ_three, chance3] at h
        linarith
      · rw [post_eq, post_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, necW] <;> norm_num <;> linarith
      · rw [cm_eq, cm_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, necW] <;> norm_num <;> linarith
    · have h := bound (w := necW) (feas := Set.univ) (fr := freeR 1) (cap := cap) (T := T) (l := true) (l' := false) (φ := id)
        (fun b => if b = 0 then -10 else if b = 1 then 3 else 0) (fun b => ?_) (fun b => ?_)
      · simp [Fin.sum_univ_three, chance3] at h
        linarith
      · rw [post_eq, post_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, necW] <;> norm_num
      · rw [cm_eq, cm_eq]
        fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, necW] <;> norm_num
  exact ⟨hs, fun hj => hj.2 true (Set.mem_univ _) hs⟩

end CounterConst

namespace Contracts.Small

open Lex.Freedom.Small Lex.Contracts.Small SmallF

theorem terms_weaker_needed_G2 (cap : world3.Being → Prop) : JustifiedF termsM' cap (kG termsM') false :=
  justifiedG_of_co cap terms_weaker_needed.2.2.2 fun l _ => co_of_sure fun b _ s s' => by cases l <;> rfl

end Contracts.Small

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

theorem cmean_ge {W : World} {C : Contract W} {w : C.State → W.Being → ℝ} {b : W.Being} {a : ℝ}
    (h : ∀ s, a ≤ w s b) (s : C.State) : a ≤ cmean C (kG C) w s b :=
  calc a = cmean C (kG C) (fun _ _ => a) s b :=
      (cmean_const_class (C := C) (w := fun _ _ => a) (b := b) (s := s) (fun _ _ => rfl)).symm
    _ ≤ _ := cmean_mono h s

namespace Torts.Models

open Lex.Torts Lex.Torts.Models

theorem modelB_order_needed_G2 (cap : world.Being → Prop) : JustifiedF modelB cap (kG modelB) false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superiorFL_irrefl _
  · refine not_superiorFL_of_lt (φ := fun x => min x 0) (Filter.Eventually.of_forall fun T => ?_) (chooser_min 0)
    have hcm : ∀ (l : Bool) (s : Fin 4) (b : B3), b ≠ 1 →
        min (cmean modelB (kG modelB) (modelB.welfare l) s b) 0 = 0 := by
      intro l s b hb
      have h2 : (2 : ℝ) ≤ cmean modelB (kG modelB) (modelB.welfare l) s b := by
        refine cmean_ge (C := modelB) (w := modelB.welfare l) (b := b) (fun s' => ?_) s
        show (2 : ℝ) ≤ wB l s' b
        unfold wB
        split_ifs <;> first | norm_num | simp_all
      exact min_eq_right (by linarith)
    have hc1 : ∀ (l : Bool) (s : Fin 4), cmean modelB (kG modelB) (modelB.welfare l) s 1 = if l then -1 else 0 :=
      fun l s => by
        rw [cmean_const_class (C := modelB) (fun s' _ => by show wB l s' 1 = wB l s 1; simp [wB])]
        show wB l s 1 = _
        simp [wB]
    have h := valueF_sub_le_of_bound (C := modelB) (cap := cap) (T := T) (φ := fun x => min x 0)
      (w := modelB.welfare false) (w' := modelB.welfare true) (fun b => if b = 1 then -4 else 0)
      (fun b _ _ => ?_) (fun b _ _ => ?_)
    · rw [upto_univ] at h
      simp only [Fin.sum_univ_three] at h
      norm_num at h
      linarith [modelB.chance_pos 1]
    · show ∑ s : Fin 4, (1 : ℝ) * min (wB true s b) 0 - ∑ s : Fin 4, (1 : ℝ) * min (wB false s b) 0 ≤ _
      fin_cases b <;> simp [Fin.sum_univ_four, wB] <;> norm_num
    · show ∑ s : Fin 4, (1 : ℝ) * min (cmean modelB (kG modelB) (modelB.welfare true) s b) 0 -
        ∑ s : Fin 4, (1 : ℝ) * min (cmean modelB (kG modelB) (modelB.welfare false) s b) 0 ≤ _
      by_cases hb : b = 1
      · subst hb
        simp only [hc1, Fin.sum_univ_four]
        norm_num
      · simp only [hcm _ _ _ hb, hb, if_false]
        simp

end Torts.Models

namespace WithinRules.Counter

open Lex.WithinRules Lex.WithinRules.Counter

theorem principles_fail_within_G2 (cap : Environment.animalWorld.Being → Prop) :
    ¬ JustifiedF Joint.V3.contractV cap (kG Joint.V3.contractV) lW :=
  not_justifiedG_of_paretoBetter cap star_paretoBetter_W (Set.mem_univ _)

end WithinRules.Counter

namespace Existence

open Lex.Existence

theorem P5_no_choice_G2 (cap : world.Being → Prop) :
    (∃ l, JustifiedF σP5u.contract cap (kG σP5u.contract) l) ∧
      ¬ ∃ l, JustifiedWithinG σP5u.contract cap {l | σP5u.contract.Protects l} l := by
  refine ⟨?_, fun ⟨l, _, hl, _⟩ => P5_unsatisfiable l hl⟩
  obtain ⟨m, hm, -, hmax⟩ := exists_maximal_above (SuperiorFL σP5u.contract cap (kG σP5u.contract))
    superiorFL_irrefl (fun _ _ _ => superiorFL_trans) (Set.toFinite σP5u.contract.feasible)
    (show true ∈ σP5u.contract.feasible from Set.mem_univ _)
  exact ⟨m, hm, hmax⟩

end Existence

namespace MarketGaps.Models

open Lex.MarketGaps Lex.MarketGaps.Models Lex.Worlds.Small Lex.Education.SchoolModels

theorem home_instruction_kept_G2 (cap : world.Being → Prop) :
    JustifiedF cE cap (kG cE) .exam ∧ JustifiedF cE cap (kG cE) .school ∧ ¬ JustifiedF cE cap (kG cE) .free :=
  Education.SchoolModels.s2_gen frE cap

end MarketGaps.Models

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

namespace CourtsChain

open Lex.CourtsChain Lex.Courts

theorem cc_cls_iff (s s' : Fin 2 × Fin 5) : (∀ a, CM.bad s' a ↔ CM.bad s a) ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact (h s.1).2 rfl
  · intro h a
    show s'.1 = a ↔ s.1 = a
    rw [h]

theorem luck_sum : ∑ z : Fin 5, luck5 z = 1 := by
  simp [Fin.sum_univ_five, luck5]
  norm_num

theorem cc_cmean (π : Pol) (s : Fin 2 × Fin 5) (b : Fin 2) :
    cmean CM (kG CM) (CM.welfare π) s b = ∑ z : Fin 5, luck5 z * (-σM π (s.1, z) b) := by
  have hfil : ∀ inst : DecidablePred (fun s' => kG CM b s' = kG CM b s),
      @Finset.filter _ (fun s' => kG CM b s' = kG CM b s) inst CM.states =
      Finset.univ.filter (fun s' : Fin 2 × Fin 5 => s'.1 = s.1) := by
    intro inst
    ext s'
    rw [Finset.mem_filter, Finset.mem_filter, kG_eq_iff, cc_cls_iff]
  unfold cmean
  rw [hfil]
  show (∑ s' ∈ Finset.univ.filter (fun s' : Fin 2 × Fin 5 => s'.1 = s.1), luck5 s'.2 / 2 * (-σM π s' b)) /
    ∑ s' ∈ Finset.univ.filter (fun s' : Fin 2 × Fin 5 => s'.1 = s.1), luck5 s'.2 / 2 = _
  rw [sum_fst (fun s' : Fin 2 × Fin 5 => luck5 s'.2 / 2 * (-σM π s' b)),
    sum_fst (fun s' : Fin 2 × Fin 5 => luck5 s'.2 / 2)]
  have h2 : ∑ z : Fin 5, luck5 z / 2 = 1 / 2 := by rw [← Finset.sum_div, luck_sum]
  rw [h2, div_eq_iff (by norm_num), Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem cc_cmean' (π : Pol) (s : Fin 2 × Fin 5) (b : Fin 2) :
    cmean CM (kG CM) (fun s b => -σM π s b) s b = ∑ z : Fin 5, luck5 z * (-σM π (s.1, z) b) :=
  cc_cmean π s b

theorem cc_post (π : Pol) (b : Fin 2) (φ : ℝ → ℝ) :
    postS CM φ (CM.welfare π) b = ∑ z : Fin 5, luck5 z * φ (-σM π (0, z) b) := by
  have e : ∀ z, σM π (1, z) b = σM π (0, z) b := fun z => rfl
  show ∑ s : Fin 2 × Fin 5, luck5 s.2 / 2 * φ (-σM π s b) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [e]
  ring

theorem cc_cm (π : Pol) (b : Fin 2) (φ : ℝ → ℝ) :
    cmS CM φ (CM.welfare π) b = φ (∑ z : Fin 5, luck5 z * (-σM π (0, z) b)) := by
  have e : ∀ z, σM π (1, z) b = σM π (0, z) b := fun z => rfl
  have key : ∀ c : ℝ, ∑ z : Fin 5, luck5 z / 2 * c = c / 2 := fun c => by
    rw [← Finset.sum_mul, ← Finset.sum_div, luck_sum]
    ring
  have hx : ∀ x : Fin 2 × Fin 5, CM.prob x * φ (cmean CM (kG CM) (CM.welfare π) x b) =
      luck5 x.2 / 2 * φ (∑ z : Fin 5, luck5 z * (-σM π (x.1, z) b)) := fun x => by
    rw [cc_cmean]
  unfold cmS
  refine (Finset.sum_congr rfl fun x _ => hx x).trans ?_
  show ∑ s : Fin 2 × Fin 5, luck5 s.2 / 2 * φ (∑ z : Fin 5, luck5 z * (-σM π (s.1, z) b)) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, key]
  ring

theorem chain_model_FS_superior_G2 (cap : two.Being → Prop) :
    SuperiorFL CM cap (kG CM) Pol.FS Pol.SS ∧ SuperiorFL CM cap (kG CM) Pol.FS Pol.FF ∧
      SuperiorFL CM cap (kG CM) Pol.FS Pol.SF := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := chain_numbers
  have hle : ∀ π, π = Pol.FF ∨ π = Pol.SF → ∀ s b, CM.welfare π s b ≤ CM.welfare Pol.FS s b := by
    rintro π hπ ⟨k, z⟩ b
    show -σM π (k, z) b ≤ -σM Pol.FS (k, z) b
    rcases hπ with rfl | rfl <;> fin_cases b <;> fin_cases z <;>
      simp [σM, wrongM, Pol.rank, h5, h6, h7] <;> norm_num
  have hlt : ∀ π, π = Pol.FF ∨ π = Pol.SF → ∃ s b, CM.welfare π s b < CM.welfare Pol.FS s b := by
    rintro π hπ
    refine ⟨(0, 1), 0, ?_⟩
    show -σM π (0, 1) 0 < -σM Pol.FS (0, 1) 0
    rcases hπ with rfl | rfl <;> simp [σM, wrongM, Pol.rank] <;> norm_num
  refine ⟨?_, superiorG_of_le_lt cap (hle _ (Or.inl rfl)) (hlt _ (Or.inl rfl)),
    superiorG_of_le_lt cap (hle _ (Or.inr rfl)) (hlt _ (Or.inr rfl))⟩
  have hb : ∀ φ : ℝ → ℝ, ∀ T : ℕ, ∀ m : Fin 2 → ℝ,
      (∀ b, postS CM φ (CM.welfare Pol.SS) b - postS CM φ (CM.welfare Pol.FS) b ≤ m b) →
      (∀ b, cmS CM φ (CM.welfare Pol.SS) b - cmS CM φ (CM.welfare Pol.FS) b ≤ m b) →
      valueF CM cap (kG CM) T φ (CM.welfare Pol.SS) - valueF CM cap (kG CM) T φ (CM.welfare Pol.FS) ≤
        m 0 + m 1 := by
    intro φ T m hp hc
    have h := valueF_sub_le_of_bound (C := CM) (cap := cap) (T := T) (φ := φ) (w := CM.welfare Pol.FS)
      (w' := CM.welfare Pol.SS) m (fun b _ _ => hp b) (fun b _ _ => hc b)
    rw [upto_two, Fin.sum_univ_two] at h
    have e : ∀ b, CM.chance b = 1 := fun _ => rfl
    simp only [e, one_mul] at h
    exact h
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · have m1 : φ (-(157 / 2000)) ≤ φ (-(573 / 8000)) := hφ.1 (by norm_num)
    have a1 := concave3 hφ (show (-2 : ℝ) < -1 by norm_num) (show (-1 : ℝ) < -(157 / 2000) by norm_num)
    have a2 := concave3 hφ (show (-1 : ℝ) < -(157 / 2000) by norm_num)
      (show -(157 / 2000 : ℝ) < -(573 / 8000) by norm_num)
    have b1 := concave3 hφ (show (-(2503 / 2000) : ℝ) < -(577 / 500) by norm_num)
      (show -(577 / 500 : ℝ) < -(157 / 2000) by norm_num)
    have b2 := concave3 hφ (show (-(577 / 500) : ℝ) < -(157 / 2000) by norm_num)
      (show -(157 / 2000 : ℝ) < -(573 / 8000) by norm_num)
    norm_num at m1 a1 a2 b1 b2
    have h : valueF CM cap (kG CM) T φ (CM.welfare Pol.SS) - valueF CM cap (kG CM) T φ (CM.welfare Pol.FS) ≤
        (φ (-(157 / 2000)) - φ (-(573 / 8000))) + (φ (-(573 / 8000)) - φ (-(157 / 2000))) :=
      hb φ T ![φ (-(157 / 2000)) - φ (-(573 / 8000)), φ (-(573 / 8000)) - φ (-(157 / 2000))]
        (fun b => ?_) (fun b => ?_)
    · linarith
    · rw [cc_post, cc_post]
      fin_cases b <;> simp [Fin.sum_univ_five, σM, wrongM, Pol.rank, luck5, h5, h8] <;> norm_num <;>
        linarith
    · rw [cc_cm, cc_cm]
      fin_cases b <;> simp [Fin.sum_univ_five, σM, wrongM, Pol.rank, luck5, h5, h8] <;> norm_num <;>
        linarith
  · have h : valueF CM cap (kG CM) T id (CM.welfare Pol.SS) - valueF CM cap (kG CM) T id (CM.welfare Pol.FS) ≤
        -(39 / 400) + 11 / 1600 := hb id T ![-(39 / 400), 11 / 1600] (fun b => ?_) (fun b => ?_)
    · linarith
    · rw [cc_post, cc_post]
      fin_cases b <;> simp [Fin.sum_univ_five, σM, wrongM, Pol.rank, luck5, h5, h8] <;> norm_num
    · rw [cc_cm, cc_cm]
      fin_cases b <;> simp [Fin.sum_univ_five, σM, wrongM, Pol.rank, luck5, h5, h8] <;> norm_num

end CourtsChain

end APGRowsIIModels
end Lex

namespace Lex
namespace APGRowsIIModels

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

section Jensen

variable {W : World} {D : Contract W}

theorem prob_sum_pos (D : Contract W) [Nonempty D.State] : 0 < ∑ s ∈ D.states, D.prob s :=
  Finset.sum_pos (fun s _ => D.prob_pos s) ⟨_, D.mem_states (Classical.arbitrary _)⟩

theorem jensen_sum [Nonempty D.State] {φ : ℝ → ℝ} (hφ : Chooser φ) (x : D.State → ℝ) :
    ∑ s ∈ D.states, D.prob s * φ (x s) ≤
      (∑ s ∈ D.states, D.prob s) * φ ((∑ s ∈ D.states, D.prob s * x s) / ∑ s ∈ D.states, D.prob s) := by
  have hP := prob_sum_pos D
  set P := ∑ s ∈ D.states, D.prob s with hPdef
  have h := hφ.2.le_map_sum (t := D.states) (w := fun s => D.prob s / P) (p := x)
    (fun s _ => div_nonneg (D.prob_pos s).le hP.le) (by rw [← Finset.sum_div, div_self hP.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ s ∈ D.states, D.prob s * φ (x s) = P * ∑ s ∈ D.states, D.prob s / P * φ (x s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  have e2 : ∑ s ∈ D.states, D.prob s / P * x s = (∑ s ∈ D.states, D.prob s * x s) / P := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1]
  rw [e2] at h
  exact mul_le_mul_of_nonneg_left h hP.le

theorem tower_kG (w : D.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ D.states, D.prob s * cmean D (kG D) w s b = ∑ s ∈ D.states, D.prob s * w s b :=
  tower (kG D) b (fun x => w x b)

theorem cm_jensen [Nonempty D.State] {φ : ℝ → ℝ} (hφ : Chooser φ) (w : D.State → W.Being → ℝ) (b : W.Being) :
    cmS D φ w b ≤ (∑ s ∈ D.states, D.prob s) *
      φ ((∑ s ∈ D.states, D.prob s * w s b) / ∑ s ∈ D.states, D.prob s) := by
  have h := jensen_sum hφ (fun s => cmean D (kG D) w s b)
  rw [tower_kG] at h
  exact h

theorem cm_id (w : D.State → W.Being → ℝ) (b : W.Being) : cmS D id w b = ∑ s ∈ D.states, D.prob s * w s b :=
  tower_kG w b

theorem cmean_le_of {w : D.State → W.Being → ℝ} {b : W.Being} {a : ℝ} (h : ∀ s, w s b ≤ a) (s : D.State) :
    cmean D (kG D) w s b ≤ a :=
  calc cmean D (kG D) w s b ≤ cmean D (kG D) (fun _ _ => a) s b := cmean_mono h s
    _ = a := cmean_const_class (C := D) (w := fun _ _ => a) (b := b) (s := s) (fun _ _ => rfl)

theorem cm_ge {φ : ℝ → ℝ} (hm : Monotone φ) {w : D.State → W.Being → ℝ} {b : W.Being} {a : ℝ}
    (h : ∀ s, a ≤ w s b) : (∑ s ∈ D.states, D.prob s) * φ a ≤ cmS D φ w b := by
  unfold cmS
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hm (cmean_ge h s)) (D.prob_pos s).le

theorem cm_le {φ : ℝ → ℝ} (hm : Monotone φ) {w : D.State → W.Being → ℝ} {b : W.Being} {a : ℝ}
    (h : ∀ s, w s b ≤ a) : cmS D φ w b ≤ (∑ s ∈ D.states, D.prob s) * φ a := by
  unfold cmS
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hm (cmean_le_of h s)) (D.prob_pos s).le

theorem cm_min_le (w : D.State → W.Being → ℝ) (b : W.Being) : cmS D (fun x => min x 0) w b ≤ cmS D id w b := by
  unfold cmS
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (D.prob_pos s).le

theorem cm_min_nonpos (w : D.State → W.Being → ℝ) (b : W.Being) : cmS D (fun x => min x 0) w b ≤ 0 := by
  unfold cmS
  exact Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (D.prob_pos s).le (min_le_right _ _)

theorem post_min_nonpos (w : D.State → W.Being → ℝ) (b : W.Being) : postS D (fun x => min x 0) w b ≤ 0 := by
  unfold postS
  exact Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (D.prob_pos s).le (min_le_right _ _)

theorem post_ge {φ : ℝ → ℝ} (hm : Monotone φ) {w : D.State → W.Being → ℝ} {b : W.Being} {a : ℝ}
    (h : ∀ s, a ≤ w s b) : (∑ s ∈ D.states, D.prob s) * φ a ≤ postS D φ w b := by
  unfold postS
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hm (h s)) (D.prob_pos s).le

end Jensen

section Lift

open ThreeActorsII

variable {W : World} {C : Contract W} {hhalf : ∀ b, W.actor b → 2 * C.pBad b = ∑ s ∈ C.states, C.prob s}
  {p₀ : W.Being} {hp₀ : W.kind p₀ = .human} {s₀ : C.State}

theorem lsum (f : C.State → ℝ) :
    ∑ x ∈ (g3 C hhalf p₀ hp₀ s₀).states, (g3 C hhalf p₀ hp₀ s₀).prob x * f x.1 =
      3 * ∑ s ∈ C.states, C.prob s * f s := by
  show ∑ x ∈ C.states ×ˢ Finset.univ, C.prob x.1 * f x.1 = _
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_three]
  ring

theorem lsumP : ∑ x ∈ (g3 C hhalf p₀ hp₀ s₀).states, (g3 C hhalf p₀ hp₀ s₀).prob x =
    3 * ∑ s ∈ C.states, C.prob s := by
  have h := lsum (hhalf := hhalf) (p₀ := p₀) (hp₀ := hp₀) (s₀ := s₀) (fun _ : C.State => (1 : ℝ))
  simp only [mul_one] at h
  exact h

theorem post_lift (l : C.Law) (b : W.Being) (φ : ℝ → ℝ) :
    postS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l) (Sum.inl b) = 3 * postS C φ (C.welfare l) b :=
  lsum (fun s => φ (C.welfare l s b))

theorem wsum_lift (l : C.Law) (b : W.Being) :
    ∑ x ∈ (g3 C hhalf p₀ hp₀ s₀).states, (g3 C hhalf p₀ hp₀ s₀).prob x *
      (g3 C hhalf p₀ hp₀ s₀).welfare l x (Sum.inl b) = 3 * ∑ s ∈ C.states, C.prob s * C.welfare l s b :=
  lsum (fun s => C.welfare l s b)

theorem post_inr (l l' : C.Law) (n : ℕ) (φ : ℝ → ℝ) :
    postS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l') (Sum.inr n) -
      postS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l) (Sum.inr n) = 0 :=
  sub_eq_zero.2 rfl

theorem cm_inr (l l' : C.Law) (n : ℕ) (φ : ℝ → ℝ) :
    cmS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l') (Sum.inr n) -
      cmS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l) (Sum.inr n) = 0 :=
  sub_eq_zero.2 rfl

theorem lift_bound (cap : (ext W).Being → Prop) {φ : ℝ → ℝ} {T : ℕ} {l l' : C.Law} (m : W.Being → ℝ)
    (hp : ∀ b, postS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l') (Sum.inl b) -
      postS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l) (Sum.inl b) ≤ m b)
    (hc : ∀ b, cmS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l') (Sum.inl b) -
      cmS (g3 C hhalf p₀ hp₀ s₀) φ ((g3 C hhalf p₀ hp₀ s₀).welfare l) (Sum.inl b) ≤ m b) :
    valueF (g3 C hhalf p₀ hp₀ s₀) cap (kG _) T φ ((g3 C hhalf p₀ hp₀ s₀).welfare l') -
      valueF (g3 C hhalf p₀ hp₀ s₀) cap (kG _) T φ ((g3 C hhalf p₀ hp₀ s₀).welfare l) ≤
        ∑ b ∈ W.upto T, C.chance b * m b := by
  have h := valueF_sub_le_of_bound (C := g3 C hhalf p₀ hp₀ s₀) (cap := cap) (T := T) (φ := φ)
    (w := (g3 C hhalf p₀ hp₀ s₀).welfare l) (w' := (g3 C hhalf p₀ hp₀ s₀).welfare l')
    (Sum.elim m fun _ => 0) (fun b _ _ => ?_) (fun b _ _ => ?_)
  · rw [upto_ext, Finset.sum_disjSum] at h
    simpa using h
  · rcases b with b | n
    · exact hp b
    · exact (post_inr l l' n φ).le
  · rcases b with b | n
    · exact hc b
    · exact (cm_inr l l' n φ).le

end Lift

namespace CounterConst

open Lex.Freedom.Small Lex.CounterConst SmallF ThreeActorsII

theorem sumS (f : S4 → ℝ) : ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * f s = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem g3_forms_G2 (cap : (ext world3).Being → Prop) :
    JustifiedF libG cap (kG libG) false ∧ ¬ JustifiedF necG cap (kG necG) false ∧
      ¬ JustifiedF taxG cap (kG taxG) false := by
  have P12 : ∑ x ∈ necG.states, necG.prob x = 12 := by
    rw [lsumP]
    show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) = 12
    simp
    norm_num
  refine ⟨justifiedF_of_two (l' := true) (Set.mem_univ _) (fun m _ => by cases m <;> simp) ?_, ?_, ?_⟩
  · refine not_superiorFL_of_lt (φ := fun x => min x 0) (Filter.Eventually.of_forall fun T => ?_) (chooser_min 0)
    have h : valueF libG cap (kG libG) T (fun x => min x 0) (libG.welfare true) -
        valueF libG cap (kG libG) T (fun x => min x 0) (libG.welfare false) ≤
          ∑ b ∈ world3.upto T, chance3 b * ![(0 : ℝ), -6, 0] b :=
      lift_bound (C := libM) (hhalf := ThreeActorsII.Freedom.half_mk) (p₀ := 0) (hp₀ := by decide)
        (s₀ := (0, 0)) cap (φ := fun x => min x 0) (T := T) (l := false) (l' := true) ![(0 : ℝ), -6, 0]
        (fun b => ?_) (fun b => ?_)
    · rw [upto3, Fin.sum_univ_three] at h
      norm_num [chance3] at h
      linarith
    · rw [post_lift, post_lift]
      show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * min (libW true s b) 0 -
        3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * min (libW false s b) 0 ≤ _
      rw [sumS, sumS]
      fin_cases b <;> norm_num [libW]
    · show cmS libG (fun x => min x 0) (libG.welfare true) (Sum.inl b) -
        cmS libG (fun x => min x 0) (libG.welfare false) (Sum.inl b) ≤ ![(0 : ℝ), -6, 0] b
      have hf : ∀ b, 0 ≤ cmS libG (fun x => min x 0) (libG.welfare false) (Sum.inl b) := fun b => by
        have := cm_ge (D := libG) (φ := fun x => min x 0) (chooser_min 0).1 (w := libG.welfare false)
          (b := Sum.inl b) (a := 0) (fun s => by
            show (0 : ℝ) ≤ libW false s.1 b
            unfold libW
            split_ifs <;> (try simp_all) <;> norm_num)
        simpa using this
      by_cases hb : b = 1
      · subst hb
        have h1 := cm_min_le (D := libG) (libG.welfare true) (Sum.inl 1)
        rw [cm_id, wsum_lift] at h1
        have h2 : 3 * ∑ s ∈ libM.states, libM.prob s * libM.welfare true s 1 = -6 := by
          show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * libW true s 1 = -6
          rw [sumS]
          norm_num [libW]
        have := hf 1
        show _ ≤ (-6 : ℝ)
        linarith
      · have := cm_min_nonpos (D := libG) (libG.welfare true) (Sum.inl b)
        have := hf b
        have e : ![(0 : ℝ), -6, 0] b = 0 := by fin_cases b <;> simp_all
        rw [e]
        linarith
  · have hs : SuperiorFL necG cap (kG necG) true false := by
      refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
        Filter.Eventually.of_forall fun T => ?_⟩
      · have c1 := concave3 hφ (show (0 : ℝ) < 5 / 2 by norm_num) (show (5 / 2 : ℝ) < 5 by norm_num)
        have m1 : φ (5 / 2) ≤ φ 4 := hφ.1 (by norm_num)
        have m2 : φ 4 ≤ φ 5 := hφ.1 (by norm_num)
        have h : valueF necG cap (kG necG) T φ (necG.welfare false) -
            valueF necG cap (kG necG) T φ (necG.welfare true) ≤
              ∑ b ∈ world3.upto T, chance3 b * ![12 * (φ (5 / 2) - φ 5), 12 * (φ 5 - φ 4), 0] b :=
          lift_bound (C := necM) (hhalf := ThreeActorsII.Freedom.half_mk) (p₀ := 0) (hp₀ := by decide)
            (s₀ := (0, 0)) cap (φ := φ) (T := T) (l := true) (l' := false)
            ![12 * (φ (5 / 2) - φ 5), 12 * (φ 5 - φ 4), 0] (fun b => ?_) (fun b => ?_)
        · rw [upto3, Fin.sum_univ_three] at h
          norm_num [chance3] at h
          linarith
        · rw [post_lift, post_lift]
          show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * φ (necW false s b) -
            3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * φ (necW true s b) ≤ _
          rw [sumS, sumS]
          fin_cases b <;> norm_num [necW] <;> linarith
        · show cmS necG φ (necG.welfare false) (Sum.inl b) - cmS necG φ (necG.welfare true) (Sum.inl b) ≤
            ![12 * (φ (5 / 2) - φ 5), 12 * (φ 5 - φ 4), 0] b
          fin_cases b
          · have j := cm_jensen (D := necG) hφ (necG.welfare false) (Sum.inl 0)
            rw [wsum_lift, P12] at j
            have g := cm_ge (D := necG) hφ.1 (w := necG.welfare true) (b := Sum.inl 0) (a := 5) (fun s => by
              show (5 : ℝ) ≤ necW true s.1 0
              unfold necW
              split_ifs <;> (try simp_all) <;> norm_num)
            rw [P12] at g
            have e : 3 * ∑ s ∈ necM.states, necM.prob s * necM.welfare false s 0 = 30 := by
              show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * necW false s 0 = 30
              rw [sumS]
              norm_num [necW]
            rw [e] at j
            norm_num at j ⊢
            linarith
          · have j := cm_le (D := necG) hφ.1 (w := necG.welfare false) (b := Sum.inl 1) (a := 5) (fun s => by
              show necW false s.1 1 ≤ 5
              unfold necW
              split_ifs <;> (try simp_all) <;> norm_num)
            have g := cm_ge (D := necG) hφ.1 (w := necG.welfare true) (b := Sum.inl 1) (a := 4) (fun s => by
              show (4 : ℝ) ≤ necW true s.1 1
              unfold necW
              split_ifs <;> (try simp_all) <;> norm_num)
            rw [P12] at j g
            norm_num
            linarith
          · have j := cm_le (D := necG) hφ.1 (w := necG.welfare false) (b := Sum.inl 2) (a := 5) (fun s => by
              show necW false s.1 2 ≤ 5
              unfold necW
              split_ifs <;> (try simp_all) <;> norm_num)
            have g := cm_ge (D := necG) hφ.1 (w := necG.welfare true) (b := Sum.inl 2) (a := 5) (fun s => by
              show (5 : ℝ) ≤ necW true s.1 2
              unfold necW
              split_ifs <;> (try simp_all) <;> norm_num)
            norm_num
            linarith
      · have h : valueF necG cap (kG necG) T id (necG.welfare false) -
            valueF necG cap (kG necG) T id (necG.welfare true) ≤
              ∑ b ∈ world3.upto T, chance3 b * ![(-30 : ℝ), 9, 0] b :=
          lift_bound (C := necM) (hhalf := ThreeActorsII.Freedom.half_mk) (p₀ := 0) (hp₀ := by decide)
            (s₀ := (0, 0)) cap (φ := id) (T := T) (l := true) (l' := false) ![(-30 : ℝ), 9, 0]
            (fun b => ?_) (fun b => ?_)
        · rw [upto3, Fin.sum_univ_three] at h
          norm_num [chance3] at h
          linarith
        · rw [post_lift, post_lift]
          show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * id (necW false s b) -
            3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * id (necW true s b) ≤ _
          rw [sumS, sumS]
          fin_cases b <;> norm_num [necW]
        · rw [cm_id, cm_id, wsum_lift, wsum_lift]
          show 3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * necW false s b -
            3 * ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * necW true s b ≤ _
          rw [sumS, sumS]
          fin_cases b <;> norm_num [necW]
    exact fun hj => hj.2 true (Set.mem_univ _) hs
  · refine not_justifiedG_of_co cap g3_forms.2.2.2.2.2 (co_of_sure fun b _ s s' => ?_)
    rcases b with b | n
    · rfl
    · rfl

end CounterConst

end APGRowsIIModels
end Lex
