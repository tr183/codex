import Lex.APCommonFactor
import Lex.Worlds
import Lex.General.Shared

open Finset Filter

namespace Lex.NYDConstPair

open Classical HybridRisk APCommonFactor Contract

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

section Tools

def Same (C : Contract W) (s s' : C.State) : Prop := ∀ a, C.bad s' a ↔ C.bad s a

noncomputable def cls (C : Contract W) (s : C.State) : Finset C.State := C.states.filter fun s' => Same C s s'

noncomputable def avg (C : Contract W) (s : C.State) (f : C.State → ℝ) : ℝ :=
  (∑ s' ∈ cls C s, C.prob s' * f s') / ∑ s' ∈ cls C s, C.prob s'

theorem mem_cls (s : C.State) : s ∈ cls C s := Finset.mem_filter.2 ⟨C.mem_states s, fun _ => Iff.rfl⟩

theorem cls_pos (s : C.State) : 0 < ∑ s' ∈ cls C s, C.prob s' :=
  Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, mem_cls s⟩

theorem kG_eq_iff' {b : W.Being} {s s' : C.State} : kG C b s' = kG C b s ↔ Same C s s' := by
  constructor
  · intro h a
    have := congrFun h a
    simp only [kG] at this
    exact decide_eq_decide.1 this
  · intro h
    funext a
    simp only [kG]
    exact decide_eq_decide.2 (h a)

theorem cmean_eq_avg (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    cmean C (kG C) w s b = avg C s (fun s' => w s' b) := by
  unfold cmean avg cls
  have hf : C.states.filter (fun s' => kG C b s' = kG C b s) = C.states.filter (fun s' => Same C s s') :=
    Finset.filter_congr fun s' _ => kG_eq_iff'
  rw [hf]

theorem avg_mono_on {s : C.State} {f g : C.State → ℝ} (h : ∀ s', Same C s s' → f s' ≤ g s') :
    avg C s f ≤ avg C s g := by
  unfold avg
  refine div_le_div_of_nonneg_right ?_ (cls_pos s).le
  exact Finset.sum_le_sum fun s' hs' =>
    mul_le_mul_of_nonneg_left (h s' (Finset.mem_filter.1 hs').2) (C.prob_pos s').le

theorem avg_add (s : C.State) (f g : C.State → ℝ) : avg C s (fun s' => f s' + g s') = avg C s f + avg C s g := by
  unfold avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s' _ => by ring

theorem avg_const_on {s : C.State} {f : C.State → ℝ} {c : ℝ} (h : ∀ s', Same C s s' → f s' = c) :
    avg C s f = c := by
  unfold avg
  have : ∑ s' ∈ cls C s, C.prob s' * f s' = c * ∑ s' ∈ cls C s, C.prob s' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' hs' => by rw [h s' (Finset.mem_filter.1 hs').2]; ring
  rw [this, mul_div_assoc, div_self (cls_pos s).ne', mul_one]

theorem same_symm {s s' : C.State} (h : Same C s s') : Same C s' s := fun a => (h a).symm

theorem same_trans {s s' s'' : C.State} (h : Same C s s') (h' : Same C s' s'') : Same C s s'' :=
  fun a => (h' a).trans (h a)

noncomputable def flat (C : Contract W) (cap : W.Being → Prop) (w : C.State → W.Being → ℝ) (s : C.State)
    (b : W.Being) : ℝ :=
  if cap b then avg C s (fun s' => w s' b) else w s b

theorem posF_eq_flat (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) (b : W.Being) :
    posF C cap (kG C) φ w b = ∑ s ∈ C.states, C.prob s * φ (flat C cap w s b) := by
  unfold posF flat
  split_ifs with hb
  · exact Finset.sum_congr rfl fun s _ => by rw [cmean_eq_avg]
  · rfl

theorem valueF_eq_flat (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueF C cap (kG C) T φ w =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * φ (flat C cap w s b) := by
  unfold valueF
  simp only [posF_eq_flat, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring

end Tools

section Carry

variable {l l' : C.Law} {x y : C.State → W.Being}

theorem pairShift_superiorG (h : PairShift C l l' x y)
    (hx : ∀ s s', Same C s s' → x s' = x s) (hy : ∀ s s', Same C s s' → y s' = y s)
    (hcap : ∀ s, cap (x s) ↔ cap (y s)) (K : C.State → Prop) (hK : ∀ s s', Same C s s' → (K s' ↔ K s))
    (h1 : ∀ s, K s → C.welfare l s (x s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s))
    (h2 : ∀ s, ¬ K s → C.welfare l s (y s) ≤ C.welfare l' s (x s) ∧
      C.welfare l s (y s) ≤ C.welfare l' s (y s) ∧
      C.welfare l s (x s) + C.welfare l s (y s) ≤ C.welfare l' s (x s) + C.welfare l' s (y s)) :
    SuperiorFL C cap (kG C) l' l := by

  have hpair : ∀ φ, Chooser φ → ∀ s,
      φ (flat C cap (C.welfare l) s (x s)) + φ (flat C cap (C.welfare l) s (y s)) ≤
        φ (flat C cap (C.welfare l') s (x s)) + φ (flat C cap (C.welfare l') s (y s)) := by
    intro φ hφ s
    by_cases hc : cap (x s)
    · have hc' : cap (y s) := (hcap s).1 hc
      simp only [flat, hc, hc', ite_true]
      by_cases hk : K s
      · have ha : avg C s (fun s' => C.welfare l s' (x s)) ≤ avg C s (fun s' => C.welfare l' s' (x s)) :=
          avg_mono_on fun s' hs' => by
            have := (h1 s' ((hK s s' hs').2 hk)).1; rwa [hx s s' hs'] at this
        have hb : avg C s (fun s' => C.welfare l s' (y s)) ≤ avg C s (fun s' => C.welfare l' s' (y s)) :=
          avg_mono_on fun s' hs' => by
            have := (h1 s' ((hK s s' hs').2 hk)).2; rwa [hy s s' hs'] at this
        linarith [hφ.1 ha, hφ.1 hb]
      · have hk' : ∀ s', Same C s s' → ¬ K s' := fun s' hs' hk' => hk ((hK s s' hs').1 hk')
        have e1 : avg C s (fun s' => C.welfare l s' (y s)) ≤ avg C s (fun s' => C.welfare l' s' (x s)) :=
          avg_mono_on fun s' hs' => by
            have := (h2 s' (hk' s' hs')).1; rwa [hx s s' hs', hy s s' hs'] at this
        have e2 : avg C s (fun s' => C.welfare l s' (y s)) ≤ avg C s (fun s' => C.welfare l' s' (y s)) :=
          avg_mono_on fun s' hs' => by
            have := (h2 s' (hk' s' hs')).2.1; rwa [hy s s' hs'] at this
        have e3 : avg C s (fun s' => C.welfare l s' (x s) + C.welfare l s' (y s)) ≤
            avg C s (fun s' => C.welfare l' s' (x s) + C.welfare l' s' (y s)) :=
          avg_mono_on fun s' hs' => by
            have := (h2 s' (hk' s' hs')).2.2; rwa [hx s s' hs', hy s s' hs'] at this
        have ea := avg_add (C := C) s (fun s' => C.welfare l s' (x s)) (fun s' => C.welfare l s' (y s))
        have eb := avg_add (C := C) s (fun s' => C.welfare l' s' (x s)) (fun s' => C.welfare l' s' (y s))
        beta_reduce at ea eb
        rw [ea, eb] at e3
        have := spread_le hφ (b' := avg C s fun s' => C.welfare l s' (x s)) e1 e2 (by linarith)
        linarith
    · have hc' : ¬ cap (y s) := fun h' => hc ((hcap s).2 h')
      simp only [flat, hc, hc', ite_false]
      exact (h.pair s).phi hφ

  have hrest : ∀ φ, Chooser φ → ∀ s b, b ≠ x s → b ≠ y s →
      φ (flat C cap (C.welfare l) s b) ≤ φ (flat C cap (C.welfare l') s b) := by
    intro φ hφ s b hbx hby
    refine hφ.1 ?_
    unfold flat
    split_ifs
    · exact avg_mono_on fun s' hs' => h.others s' b (by rw [hx s s' hs']; exact hbx) (by rw [hy s s' hs']; exact hby)
    · exact h.others s b hbx hby
  refine ⟨(eventually_mem_pairs x y).mono fun T hT φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [valueF_eq_flat, valueF_eq_flat]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    exact Contract.sum_pair_le (hT s).1 (hT s).2 (h.ne s) (fun b => C.chance b)
      (fun b => φ (flat C cap (C.welfare l) s b)) (fun b => φ (flat C cap (C.welfare l') s b))
      (fun b => (C.chance_pos b).le) (h.alike s) (hpair φ hφ s) (fun b _ hbx hby => hrest φ hφ s b hbx hby)
  · refine (value_id_lt_of_pairs h.ne h.alike (fun s => (h.pair s).total) h.others h.gain).mono fun T hT => ?_
    rw [valueF_id, valueF_id]
    exact hT

theorem pairShift_not_justifiedG (h : PairShift C l l' x y)
    (hx : ∀ s s', Same C s s' → x s' = x s) (hy : ∀ s s', Same C s s' → y s' = y s)
    (hcap : ∀ s, cap (x s) ↔ cap (y s)) (K : C.State → Prop) (hK : ∀ s s', Same C s s' → (K s' ↔ K s))
    (h1 : ∀ s, K s → C.welfare l s (x s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s))
    (h2 : ∀ s, ¬ K s → C.welfare l s (y s) ≤ C.welfare l' s (x s) ∧
      C.welfare l s (y s) ≤ C.welfare l' s (y s) ∧
      C.welfare l s (x s) + C.welfare l s (y s) ≤ C.welfare l' s (x s) + C.welfare l' s (y s))
    (hl' : l' ∈ C.feasible) : ¬ JustifiedF C cap (kG C) l :=
  fun hj => hj.2 l' hl' (pairShift_superiorG h hx hy hcap K hK h1 h2)

theorem pairShift_superiorG_of_beaten_conduct (h : PairShift C l l' x y)
    (hc : ∀ b, cap b → ConductOnly C (C.welfare l) b) : SuperiorFL C cap (kG C) l' l :=
  superiorF_of_superiorP_onFactor (fun b hb => onFactorG_of_conduct (hc b hb)) h.superior

theorem pairShift_not_justifiedG_of_beaten_conduct (h : PairShift C l l' x y)
    (hc : ∀ b, cap b → ConductOnly C (C.welfare l) b) (hl' : l' ∈ C.feasible) : ¬ JustifiedF C cap (kG C) l :=
  fun hj => hj.2 l' hl' (pairShift_superiorG_of_beaten_conduct h hc)

end Carry

namespace Models

def kdH : Fin 3 → Kind := fun _ => .human

theorem kdH_na : ∀ b, kdH b ≠ .animal := by decide

noncomputable abbrev M (w : Bool → Fin 3 × Bool → Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH kdH_na) :=
  Worlds.mk3 (kd := kdH) (hna := kdH_na) Bool Bool Unit w (fun _ _ _ => ()) (fun _ _ => True)

alias sum_fst := General.Shared.sum_fst

theorem same_iff (w : Bool → Fin 3 × Bool → Fin 3 → ℝ) (s s' : Fin 3 × Bool) : Same (M w) s s' ↔ s'.1 = s.1 := by
  constructor
  · intro h
    exact ((h s.1).2 rfl).symm
  · intro h a
    show a = s'.1 ↔ a = s.1
    rw [h]

theorem avg_eq (w : Bool → Fin 3 × Bool → Fin 3 → ℝ) (s : Fin 3 × Bool) (f : Fin 3 × Bool → ℝ) :
    avg (M w) s f = (f (s.1, true) + f (s.1, false)) / 2 := by
  have hfil : cls (M w) s = Finset.univ.filter (fun s' : Fin 3 × Bool => s'.1 = s.1) := by
    ext s'
    rw [cls, Finset.mem_filter, Finset.mem_filter, same_iff]
  unfold avg
  rw [hfil]
  show (∑ s' ∈ Finset.univ.filter (fun s' : Fin 3 × Bool => s'.1 = s.1), (1 : ℝ) * f s') /
    ∑ s' ∈ Finset.univ.filter (fun s' : Fin 3 × Bool => s'.1 = s.1), (1 : ℝ) = _
  rw [sum_fst, sum_fst]
  simp only [Fintype.sum_bool, one_mul]
  norm_num

theorem valueF_eq (w : Bool → Fin 3 × Bool → Fin 3 → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    valueF (M w) (fun _ => True) (kG (M w)) T φ ((M w).welfare l) =
      ∑ s : Fin 3 × Bool, ∑ b : Fin 3, φ ((w l (s.1, true) b + w l (s.1, false) b) / 2) := by
  rw [valueF_eq_flat]
  show ∑ s : Fin 3 × Bool, (1 : ℝ) * ∑ b ∈ (Worlds.pers 3 kdH kdH_na).upto T, (1 : ℝ) * _ = _
  rw [Worlds.upto_pers]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [one_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [one_mul]
  simp only [flat, ite_true]
  rw [avg_eq]

noncomputable def wR (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if l = true then (if b = 0 then 4 else 0)
  else if s.2 = true then (if b = 0 then 4 else 0) else (if b = 1 then 3 else 0)

theorem roles_by_nature :
    PairShift (M wR) false true (fun s => if s.2 = true then 0 else 1) (fun s => if s.2 = true then 1 else 0) ∧
      (M wR).Superior true false ∧ ¬ SuperiorFL (M wR) (fun _ => True) (kG (M wR)) true false := by
  have hP : PairShift (M wR) false true (fun s => if s.2 = true then 0 else 1)
      (fun s => if s.2 = true then 1 else 0) := by
    refine ⟨fun s => ?_, fun s => rfl, fun s => ?_, fun s b h1 h2 => ?_, ⟨((0 : Fin 3), false), Or.inl ?_⟩⟩
    · rcases s with ⟨j, c⟩; cases c <;> simp
    · rcases s with ⟨j, c⟩
      cases c
      · right
        show wR false (j, false) 0 ≤ wR true (j, false) 1 ∧ wR false (j, false) 0 ≤ wR true (j, false) 0 ∧
          wR false (j, false) 1 + wR false (j, false) 0 ≤ wR true (j, false) 1 + wR true (j, false) 0
        norm_num [wR]
      · left
        show wR false (j, true) 0 ≤ wR true (j, true) 0 ∧ wR false (j, true) 1 ≤ wR true (j, true) 1
        norm_num [wR]
    · rcases s with ⟨j, c⟩
      show wR false (j, c) b ≤ wR true (j, c) b
      cases c <;> fin_cases b <;> simp_all [wR]
    · show wR false (0, false) 1 + wR false (0, false) 0 < wR true (0, false) 1 + wR true (0, false) 0
      norm_num [wR]
  refine ⟨hP, hP.superior, fun hs => ?_⟩
  obtain ⟨T, hT⟩ := hs.1.exists
  have := hT (fun z => min z 2) (chooser_min 2)
  rw [valueF_eq, valueF_eq] at this
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, wR] at this
  norm_num at this

noncomputable def wC (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if s.2 = true then (if b = 1 then 2 else 0)
  else if l = true then (if b = 1 then 21 else 0) else (if b = 0 then 20 else 0)

theorem case_by_nature :
    PairShift (M wC) false true (fun _ => 0) (fun _ => 1) ∧ (M wC).Superior true false ∧
      ¬ SuperiorFL (M wC) (fun _ => True) (kG (M wC)) true false := by
  have hP : PairShift (M wC) false true (fun _ => 0) (fun _ => 1) := by
    refine ⟨fun s => by decide, fun s => rfl, fun s => ?_, fun s b h1 h2 => ?_, ⟨((0 : Fin 3), false), Or.inl ?_⟩⟩
    · rcases s with ⟨j, c⟩
      cases c
      · right
        show wC false (j, false) 1 ≤ wC true (j, false) 0 ∧ wC false (j, false) 1 ≤ wC true (j, false) 1 ∧
          wC false (j, false) 0 + wC false (j, false) 1 ≤ wC true (j, false) 0 + wC true (j, false) 1
        norm_num [wC]
      · left
        show wC false (j, true) 0 ≤ wC true (j, true) 0 ∧ wC false (j, true) 1 ≤ wC true (j, true) 1
        norm_num [wC]
    · rcases s with ⟨j, c⟩
      show wC false (j, c) b ≤ wC true (j, c) b
      cases c <;> fin_cases b <;> simp_all [wC]
    · show wC false (0, false) 0 + wC false (0, false) 1 < wC true (0, false) 0 + wC true (0, false) 1
      norm_num [wC]
  refine ⟨hP, hP.superior, fun hs => ?_⟩
  obtain ⟨T, hT⟩ := hs.1.exists
  have := hT (fun z => min z 6) (chooser_min 6)
  rw [valueF_eq, valueF_eq] at this
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, wC] at this
  norm_num at this

end Models

end Lex.NYDConstPair
