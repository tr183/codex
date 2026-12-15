import Lex.AppealsOscillating

open Finset

namespace Lex.CourtsChain

open Lex.Courts

variable {W : World} {C : Contract W}

section Harm

variable {e r e' : ℝ}

theorem errAfter_eq_geom (n : ℕ) :
    errAfter e r e' n = e - (e * r - (1 - e) * e') * ∑ i ∈ range n, (1 - r - e') ^ i := by
  induction n with
  | zero => simp [errAfter]
  | succ n ih =>
    have h := drop_errAfter (e := e) (r := r) (e' := e') n
    unfold drop at h
    rw [sum_range_succ]
    linear_combination ih - h

theorem geom_nonneg {ρ : ℝ} (hρ : -1 ≤ ρ) (n : ℕ) : 0 ≤ ∑ i ∈ range n, ρ ^ i := by
  rcases le_or_gt 0 ρ with h0 | h0
  · exact sum_nonneg fun i _ => pow_nonneg h0 i
  · have h := mul_neg_geom_sum ρ n
    have h1 := (AppealsOscillating.pow_bounds hρ h0.le n).1
    by_contra hneg
    have := mul_neg_of_pos_of_neg (show 0 < 1 - ρ by linarith) (not_le.1 hneg)
    linarith

theorem geom_pos {ρ : ℝ} (hρ : -1 < ρ) {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i ∈ range n, ρ ^ i := by
  rcases le_or_gt 0 ρ with h0 | h0
  · have := single_le_sum (f := fun i => ρ ^ i) (fun i _ => pow_nonneg h0 i) (mem_range.2 (show 0 < n by omega))
    simp only [pow_zero] at this
    linarith
  · have h := mul_neg_geom_sum ρ n
    have ha : |ρ| < 1 := by rw [abs_of_neg h0]; linarith
    have h1 : ρ ^ n < 1 :=
      lt_of_le_of_lt (le_abs_self _) (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) ha (by omega))
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - ρ by linarith) (not_lt.1 hneg)
    linarith

theorem errAfter_never_below_iff :
    (∀ n, errAfter e r e' 0 ≤ errAfter e r e' n) ↔
      e * r - (1 - e) * e' ≤ 0 ∧ (e * r - (1 - e) * e' = 0 ∨ -1 ≤ 1 - r - e') := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    rw [errAfter_eq_geom 1] at h1
    rw [errAfter_eq_geom 2] at h2
    simp only [errAfter, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at h1 h2
    have hD : e * r - (1 - e) * e' ≤ 0 := by linarith
    refine ⟨hD, ?_⟩
    rcases hD.lt_or_eq with hlt | heq
    · right
      by_contra hρ
      have := mul_pos_of_neg_of_neg hlt (show 1 + (1 - r - e') < 0 by linarith)
      linarith
    · exact Or.inl heq
  · rintro ⟨hD, h | hρ⟩ n
    · rw [errAfter_eq_geom n, h, zero_mul, sub_zero]; rfl
    · rw [errAfter_eq_geom n]
      have := mul_nonpos_of_nonpos_of_nonneg hD (geom_nonneg hρ n)
      show e ≤ _
      linarith

theorem errAfter_harm_lt (hD : e * r - (1 - e) * e' < 0) (hρ : -1 < 1 - r - e') {n : ℕ} (hn : 1 ≤ n) :
    errAfter e r e' 0 < errAfter e r e' n := by
  rw [errAfter_eq_geom n]
  have := mul_neg_of_neg_of_pos hD (geom_pos hρ hn)
  show e < _
  linarith

theorem errAfter_strictMono_of_harm (hD : e * r - (1 - e) * e' < 0) (hρ : 0 < 1 - r - e') :
    StrictMono (errAfter e r e') := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := drop_errAfter (e := e) (r := r) (e' := e') n
  unfold drop at h
  have := mul_neg_of_neg_of_pos hD (pow_pos hρ n)
  linarith

theorem appeal_none_of_harm (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e')
    (hD : e * r - (1 - e) * e' ≤ 0) (hρ : -1 ≤ 1 - r - e') (hV : 0 ≤ Lad.stake) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 :=
  AppealsOscillating.Ladder.justified_iff_none_best hV hB
    (fun m _ => by rw [hE]; exact errAfter_never_below_iff.2 ⟨hD, Or.inr hρ⟩ m) hn

theorem appeal_none_of_harm_rates (Lad : Courts.Ladder C) (hE : Lad.E = errAfter e r e')
    (hD : e * r - (1 - e) * e' ≤ 0) (hr : r ≤ 1) (he' : e' ≤ 1) (hV : 0 ≤ Lad.stake) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 :=
  appeal_none_of_harm Lad hE hD (by linarith) hV hB hn

end Harm

structure Stage where
  r : ℝ
  e' : ℝ
  c₀ : ℝ
  c₁ : ℝ

namespace Stage

variable (S : Stage) {x y : ℝ}

def apply (x : ℝ) : ℝ := x * (1 - S.r) + (1 - x) * S.e'

def slope : ℝ := 1 - S.r - S.e'

def cost (x : ℝ) : ℝ := S.c₀ + S.c₁ * x

theorem apply_eq (x : ℝ) : S.apply x = S.e' + S.slope * x := by unfold apply slope; ring

theorem sub_apply (x : ℝ) : x - S.apply x = x * S.r - (1 - x) * S.e' := by unfold apply; ring

theorem apply_lt_iff (h : 0 < S.r + S.e') : S.apply x < x ↔ S.e' / (S.r + S.e') < x := by
  unfold Lex.CourtsChain.Stage.apply
  rw [add_comm S.r S.e', ← Chooser.two_error_lt_iff (by linarith)]
  constructor <;> intro h <;> linarith

theorem lt_apply_iff (h : 0 < S.r + S.e') : x < S.apply x ↔ x < S.e' / (S.r + S.e') := by
  unfold Lex.CourtsChain.Stage.apply
  rw [add_comm S.r S.e', ← Chooser.lt_ratio_iff (by linarith)]
  constructor <;> intro h <;> linarith

def full (r e' c : ℝ) : Stage := ⟨r, e', c, 0⟩

def selected (r e' aw ar c : ℝ) : Stage := ⟨aw * r, ar * e', c * ar, c * (aw - ar)⟩

theorem selected_apply (r e' aw ar c x : ℝ) :
    (selected r e' aw ar c).apply x = x * ((1 - aw) + aw * (1 - r)) + (1 - x) * (ar * e') ∧
      (selected r e' aw ar c).cost x = c * (x * aw + (1 - x) * ar) := by
  constructor <;> simp only [selected, apply, cost] <;> ring

theorem selected_lowers_iff (r e' aw ar c x : ℝ) :
    (selected r e' aw ar c).apply x < x ↔ (1 - x) * (ar * e') < x * (aw * r) := by
  simp only [selected, Stage.apply]
  constructor <;> intro h <;> linarith

def remand (rs es e₀ cs ct : ℝ) : Stage := ⟨rs * (1 - e₀), es * e₀, cs + ct * es, ct * (rs - es)⟩

theorem remand_apply (rs es e₀ cs ct x : ℝ) :
    (remand rs es e₀ cs ct).apply x = x * (1 - rs) + (x * rs + (1 - x) * es) * e₀ ∧
      (remand rs es e₀ cs ct).cost x = cs + ct * (x * rs + (1 - x) * es) := by
  constructor <;> simp only [remand, apply, cost] <;> ring

theorem remand_lowers_iff (rs es e₀ cs ct x : ℝ) :
    (remand rs es e₀ cs ct).apply x < x ↔ (1 - x) * (es * e₀) < x * (rs * (1 - e₀)) := by
  simp only [remand, Stage.apply]
  constructor <;> intro h <;> linarith

def remit0 (rs es e₀ : ℝ) : ℝ := e₀ * rs + (1 - e₀) * es

noncomputable def loopErr (rs es e₀ : ℝ) : ℝ := e₀ * (1 - rs) / (1 - remit0 rs es e₀)

noncomputable def loopCost (rs es e₀ cs ct : ℝ) : ℝ := (ct + cs) / (1 - remit0 rs es e₀)

theorem loopErr_step {rs es e₀ : ℝ} (h : remit0 rs es e₀ ≠ 1) :
    loopErr rs es e₀ = e₀ * (1 - rs) + remit0 rs es e₀ * loopErr rs es e₀ := by
  have h1 : 1 - remit0 rs es e₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold loopErr
  field_simp
  ring

theorem loopErr_unique {rs es e₀ q : ℝ} (h : remit0 rs es e₀ ≠ 1)
    (hq : q = e₀ * (1 - rs) + remit0 rs es e₀ * q) : q = loopErr rs es e₀ := by
  have h1 : 1 - remit0 rs es e₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold loopErr
  rw [eq_div_iff h1]
  linarith

theorem loopCost_step {rs es e₀ cs ct : ℝ} (h : remit0 rs es e₀ ≠ 1) :
    loopCost rs es e₀ cs ct = ct + cs + remit0 rs es e₀ * loopCost rs es e₀ cs ct := by
  have h1 : 1 - remit0 rs es e₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold loopCost
  field_simp
  ring

noncomputable def remandLoop (rs es e₀ cs ct : ℝ) : Stage :=
  remand rs es (loopErr rs es e₀) cs (loopCost rs es e₀ cs ct)

theorem remandLoop_apply (rs es e₀ cs ct x : ℝ) :
    (remandLoop rs es e₀ cs ct).apply x = x * (1 - rs) + (x * rs + (1 - x) * es) * loopErr rs es e₀ ∧
      (remandLoop rs es e₀ cs ct).cost x = cs + loopCost rs es e₀ cs ct * (x * rs + (1 - x) * es) :=
  remand_apply _ _ _ _ _ _

end Stage

def chainErr : ℝ → List Stage → ℝ
  | x, [] => x
  | x, S :: l => chainErr (S.apply x) l

def chainCost : ℝ → List Stage → ℝ
  | _, [] => 0
  | x, S :: l => S.cost x + chainCost (S.apply x) l

def slopeProd : List Stage → ℝ
  | [] => 1
  | S :: l => S.slope * slopeProd l

def costSlope : List Stage → ℝ
  | [] => 0
  | S :: l => S.c₁ + S.slope * costSlope l

theorem chainErr_sub (l : List Stage) (x y : ℝ) : chainErr x l - chainErr y l = slopeProd l * (x - y) := by
  induction l generalizing x y with
  | nil => simp [chainErr, slopeProd]
  | cons S l ih =>
    simp only [chainErr, slopeProd]
    rw [ih, S.apply_eq, S.apply_eq]
    ring

theorem chainCost_sub (l : List Stage) (x y : ℝ) : chainCost x l - chainCost y l = costSlope l * (x - y) := by
  induction l generalizing x y with
  | nil => simp [chainCost, costSlope]
  | cons S l ih =>
    have h := ih (S.apply x) (S.apply y)
    have h2 : S.apply x - S.apply y = S.slope * (x - y) := by rw [S.apply_eq, S.apply_eq]; ring
    simp only [chainCost, costSlope, Stage.cost]
    linear_combination h + costSlope l * h2

theorem chainErr_append (l₁ l₂ : List Stage) (x : ℝ) : chainErr x (l₁ ++ l₂) = chainErr (chainErr x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons S l ih => exact ih _

theorem chainCost_append (l₁ l₂ : List Stage) (x : ℝ) :
    chainCost x (l₁ ++ l₂) = chainCost x l₁ + chainCost (chainErr x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [chainCost, chainErr]
  | cons S l ih =>
    simp only [List.cons_append, chainCost, chainErr]
    rw [ih]
    ring

theorem errAfter_eq_chain (e r e' c : ℝ) (n : ℕ) :
    errAfter e r e' n = chainErr e (List.replicate n (Stage.full r e' c)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', chainErr_append, ← ih]
    simp only [errAfter, chainErr, Stage.apply, Stage.full]

theorem insert_err (pre post : List Stage) (S : Stage) (x : ℝ) :
    chainErr x (pre ++ S :: post) - chainErr x (pre ++ post) =
      slopeProd post * (S.apply (chainErr x pre) - chainErr x pre) := by
  rw [chainErr_append, chainErr_append]
  exact chainErr_sub post _ _

theorem insert_cost (pre post : List Stage) (S : Stage) (x : ℝ) :
    chainCost x (pre ++ S :: post) - chainCost x (pre ++ post) =
      S.cost (chainErr x pre) + costSlope post * (S.apply (chainErr x pre) - chainErr x pre) := by
  rw [chainCost_append, chainCost_append]
  simp only [chainCost]
  have := chainCost_sub post (S.apply (chainErr x pre)) (chainErr x pre)
  linarith

theorem replace_err (pre post : List Stage) (S S' : Stage) (x : ℝ) :
    chainErr x (pre ++ S' :: post) - chainErr x (pre ++ S :: post) =
      slopeProd post * (S'.apply (chainErr x pre) - S.apply (chainErr x pre)) := by
  rw [chainErr_append, chainErr_append]
  exact chainErr_sub post _ _

theorem insert_lowers_iff_of_pos {pre post : List Stage} {S : Stage} {x : ℝ} (h : 0 < slopeProd post) :
    chainErr x (pre ++ S :: post) < chainErr x (pre ++ post) ↔ S.apply (chainErr x pre) < chainErr x pre := by
  have := insert_err pre post S x
  constructor
  · intro hl
    by_contra hc
    have := mul_nonneg h.le (sub_nonneg.2 (not_lt.1 hc))
    linarith
  · intro hl
    have := mul_neg_of_pos_of_neg h (sub_neg.2 hl)
    linarith

theorem insert_lowers_iff_of_neg {pre post : List Stage} {S : Stage} {x : ℝ} (h : slopeProd post < 0) :
    chainErr x (pre ++ S :: post) < chainErr x (pre ++ post) ↔ chainErr x pre < S.apply (chainErr x pre) := by
  have := insert_err pre post S x
  constructor
  · intro hl
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.2 (not_lt.1 hc))
    linarith
  · intro hl
    have := mul_neg_of_neg_of_pos h (sub_pos.2 hl)
    linarith

section PolicyDef

open Classical

structure PolicyLadder (C : Contract W) (P : Type*) where
  lay : P → C.Law
  feasible_lay : ∀ π, lay π ∈ C.feasible
  only_lay : ∀ l ∈ C.feasible, ∃ π, l = lay π
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  w : W.Being → ℝ
  L : W.Being → ℝ
  w_le : ∀ b ∈ parties, w b ≤ t
  L_nonneg : ∀ b ∈ parties, 0 ≤ L b
  case : W.Being → ℝ
  case_nonneg : ∀ b ∈ parties, 0 ≤ case b
  E : P → ℝ
  wrong : P → C.State → W.Being → Prop
  wrong_mass : ∀ π, ∀ b ∈ parties, mass C (wrong π) b = E π * case b
  party : ∀ π s, ∀ b ∈ parties, C.welfare (lay π) s b = w b - if wrong π s b then L b else 0
  cost : P → ℝ
  base : C.State → W.Being → ℝ
  tax : C.State → W.Being → ℝ
  tax_nonneg : ∀ s b, 0 ≤ tax s b
  payer : ∀ π s, ∀ j ∈ payers, C.welfare (lay π) s j = base s j - cost π * tax s j
  other : ∀ π π' s b, b ∉ parties → b ∉ payers → C.welfare (lay π) s b = C.welfare (lay π') s b

end PolicyDef

namespace PolicyLadder

variable {P : Type*} (Pl : PolicyLadder C P)

noncomputable def stake : ℝ := ∑ b ∈ Pl.parties, C.chance b * Pl.L b * Pl.case b

noncomputable def perUnit : ℝ := ∑ j ∈ Pl.payers, C.chance j * ∑ s ∈ C.states, C.prob s * Pl.tax s j

def Progressive : Prop := ∀ π s, ∀ j ∈ Pl.payers, Pl.t ≤ C.welfare (Pl.lay π) s j

noncomputable def reform (π π' : P) (h : Pl.cost π ≤ Pl.cost π') : Reform C (Pl.lay π) (Pl.lay π') where
  parties := Pl.parties
  payers := Pl.payers
  disjoint := Pl.disjoint
  t := Pl.t
  w := Pl.w
  L := Pl.L
  w_le := Pl.w_le
  L_nonneg := Pl.L_nonneg
  wrong := Pl.wrong π
  wrong' := Pl.wrong π'
  party_l := Pl.party π
  party_l' := Pl.party π'
  cost s j := (Pl.cost π' - Pl.cost π) * Pl.tax s j
  cost_nonneg s j := mul_nonneg (sub_nonneg.2 h) (Pl.tax_nonneg s j)
  payer_l' s j hj := by rw [Pl.payer π' s j hj, Pl.payer π s j hj]; ring
  other s b hb hj := Pl.other π' π s b hb hj

variable {Pl}

theorem reform_progressive (hp : Pl.Progressive) {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    (Pl.reform π π' h).Progressive :=
  fun s j hj => hp π' s j hj

theorem reform_rates {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    ∀ b ∈ (Pl.reform π π' h).parties, mass C (Pl.reform π π' h).wrong b = Pl.E π * Pl.case b ∧
      mass C (Pl.reform π π' h).wrong' b = Pl.E π' * Pl.case b :=
  fun b hb => ⟨Pl.wrong_mass π b hb, Pl.wrong_mass π' b hb⟩

theorem reform_gain {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    (Pl.reform π π' h).gain = (Pl.E π - Pl.E π') * Pl.stake := by
  rw [Reform.gain_rates _ (reform_rates h)]
  rfl

theorem reform_burden {π π' : P} (h : Pl.cost π ≤ Pl.cost π') :
    (Pl.reform π π' h).burden = (Pl.cost π' - Pl.cost π) * Pl.perUnit := by
  unfold Reform.burden perUnit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show C.chance j * ∑ s ∈ C.states, C.prob s * ((Pl.cost π' - Pl.cost π) * Pl.tax s j) = _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem expect_party_le {φ : ℝ → ℝ} (hφ : Chooser φ) {π π' : P} (hE : Pl.E π' ≤ Pl.E π) {b : W.Being}
    (hb : b ∈ Pl.parties) : C.expect φ (Pl.lay π) b ≤ C.expect φ (Pl.lay π') b := by
  rw [AppealsOscillating.expect_ite_phi φ (fun s => Pl.party π s b hb),
    AppealsOscillating.expect_ite_phi φ (fun s => Pl.party π' s b hb), Pl.wrong_mass π b hb, Pl.wrong_mass π' b hb]
  have h1 : 0 ≤ φ (Pl.w b) - φ (Pl.w b - Pl.L b) := sub_nonneg.2 (hφ.1 (by linarith [Pl.L_nonneg b hb]))
  have h2 : Pl.E π' * Pl.case b ≤ Pl.E π * Pl.case b := mul_le_mul_of_nonneg_right hE (Pl.case_nonneg b hb)
  have := mul_le_mul_of_nonneg_left h2 h1
  linarith

theorem prefers_of_le {π π' : P} (hc : Pl.cost π' ≤ Pl.cost π) (hE : Pl.E π' ≤ Pl.E π) :
    C.Prefers (Pl.lay π') (Pl.lay π) := by
  refine Contract.prefers_of_expect fun φ hφ b => ?_
  by_cases hb : b ∈ Pl.parties
  · exact expect_party_le hφ hE hb
  by_cases hj : b ∈ Pl.payers
  · refine Contract.expect_mono (fun s => ?_) hφ
    rw [Pl.payer π s b hj, Pl.payer π' s b hj]
    have := mul_le_mul_of_nonneg_right hc (Pl.tax_nonneg s b)
    linarith
  · refine le_of_eq ?_
    unfold Contract.expect
    exact Finset.sum_congr rfl fun s _ => by rw [Pl.other π π' s b hb hj]

theorem superior_iff (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) (π π' : P) :
    C.Superior (Pl.lay π') (Pl.lay π) ↔
      (Pl.cost π' < Pl.cost π ∧ Pl.E π' ≤ Pl.E π) ∨
      (Pl.cost π ≤ Pl.cost π' ∧ Pl.E π' < Pl.E π ∧
        (Pl.cost π' - Pl.cost π) * Pl.perUnit ≤ (Pl.E π - Pl.E π') * Pl.stake) := by
  constructor
  · intro hs
    rcases lt_or_ge (Pl.cost π') (Pl.cost π) with hc | hc
    · left
      refine ⟨hc, ?_⟩
      by_contra hE
      exact (Pl.reform π' π hc.le).not_superior_back (reform_progressive hp hc.le)
        (by rw [reform_gain]; exact mul_pos (sub_pos.2 (not_le.1 hE)) hV) hs
    · right
      have hE : Pl.E π' < Pl.E π := by
        by_contra hE
        exact Contract.superior_irrefl _
          (Contract.superior_of_superior_of_prefers hs (prefers_of_le hc (not_lt.1 hE)))
      refine ⟨hc, hE, ?_⟩
      obtain ⟨hpr, -⟩ := hs
      obtain ⟨T, h1, h2⟩ := ((hpr.apply id chooser_id).and (Pl.reform π π' hc).eventually_value_id_sub).exists
      rw [reform_gain, reform_burden] at h2
      linarith
  · rintro (⟨hc, hE⟩ | ⟨hc, hE, hle⟩)
    · refine ⟨prefers_of_le hc.le hE, id, chooser_id, ?_⟩
      refine (Pl.reform π' π hc.le).eventually_value_id_sub.mono fun T hT => ?_
      rw [reform_gain, reform_burden] at hT
      have h1 := mul_le_mul_of_nonneg_right (sub_nonpos.2 hE) hV.le
      rw [zero_mul] at h1
      have h3 := mul_pos (sub_pos.2 hc) hB
      linarith
    · exact (Pl.reform π π' hc).superior_of_le (reform_progressive hp hc)
        (Reform.lowers_of_rates _ (reform_rates hc) hE.le Pl.case_nonneg)
        (by rw [reform_gain, reform_burden]; exact hle)
        (by rw [reform_gain]; exact mul_pos (sub_pos.2 hE) hV)

theorem justified_iff (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) (π : P) :
    C.Justified (Pl.lay π) ↔
      (∀ π', Pl.cost π' < Pl.cost π → Pl.E π < Pl.E π') ∧
      (∀ π', Pl.cost π ≤ Pl.cost π' → Pl.E π' < Pl.E π →
        (Pl.E π - Pl.E π') * Pl.stake < (Pl.cost π' - Pl.cost π) * Pl.perUnit) := by
  constructor
  · rintro ⟨-, hj⟩
    refine ⟨fun π' hc => ?_, fun π' hc hE => ?_⟩
    · by_contra h
      exact hj _ (Pl.feasible_lay π') ((superior_iff hp hV hB π π').2 (Or.inl ⟨hc, not_lt.1 h⟩))
    · by_contra h
      exact hj _ (Pl.feasible_lay π') ((superior_iff hp hV hB π π').2 (Or.inr ⟨hc, hE, not_lt.1 h⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨Pl.feasible_lay π, fun l' hl' hs => ?_⟩
    obtain ⟨π', rfl⟩ := Pl.only_lay l' hl'
    rcases (superior_iff hp hV hB π π').1 hs with ⟨hc, hE⟩ | ⟨hc, hE, hle⟩
    · exact absurd hE (not_le.2 (h1 π' hc))
    · exact absurd hle (not_le.2 (h2 π' hc hE))

theorem exists_justified [Finite P] [Nonempty P] : ∃ π, C.Justified (Pl.lay π) := by
  have hfin : C.feasible.Finite :=
    (Set.finite_range Pl.lay).subset fun l hl => by
      obtain ⟨π, rfl⟩ := Pl.only_lay l hl
      exact ⟨π, rfl⟩
  obtain ⟨l, hl⟩ := Contract.exists_justified hfin ⟨_, Pl.feasible_lay (Classical.arbitrary P)⟩
  obtain ⟨π, rfl⟩ := Pl.only_lay l hl.1
  exact ⟨π, hl⟩

theorem justified_of_util_best (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {π : P}
    (hbest : ∀ π', Pl.stake * Pl.E π + Pl.perUnit * Pl.cost π ≤ Pl.stake * Pl.E π' + Pl.perUnit * Pl.cost π')
    (hlow : ∀ π', Pl.stake * Pl.E π' + Pl.perUnit * Pl.cost π' = Pl.stake * Pl.E π + Pl.perUnit * Pl.cost π →
      Pl.E π ≤ Pl.E π') :
    C.Justified (Pl.lay π) := by
  refine (justified_iff hp hV hB π).2 ⟨fun π' hc => ?_, fun π' hc hE => ?_⟩
  · by_contra hE
    have h1 := mul_le_mul_of_nonneg_left (not_lt.1 hE) hV.le
    have h2 := mul_lt_mul_of_pos_left hc hB
    have := hbest π'
    linarith
  · by_contra hle
    have h := hbest π'
    have heq : Pl.stake * Pl.E π' + Pl.perUnit * Pl.cost π' = Pl.stake * Pl.E π + Pl.perUnit * Pl.cost π := by
      linarith [not_lt.1 hle]
    exact absurd (hlow π' heq) (not_le.2 hE)

theorem two_justified (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {π π' : P}
    (hP : ∀ x : P, x = π ∨ x = π') (hc : Pl.cost π < Pl.cost π') :
    (C.Justified (Pl.lay π') ↔ Pl.E π' < Pl.E π) ∧
      (C.Justified (Pl.lay π) ↔ (Pl.E π - Pl.E π') * Pl.stake < (Pl.cost π' - Pl.cost π) * Pl.perUnit) := by
  have hcd : 0 < (Pl.cost π' - Pl.cost π) * Pl.perUnit := mul_pos (sub_pos.2 hc) hB
  constructor
  · rw [justified_iff hp hV hB]
    constructor
    · rintro ⟨h1, -⟩
      exact h1 π hc
    · intro hE
      refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
      · rcases hP x with rfl | rfl
        · exact hE
        · exact absurd hx (lt_irrefl _)
      · rcases hP x with rfl | rfl
        · exact absurd hx (not_le.2 hc)
        · exact absurd hx' (lt_irrefl _)
  · rw [justified_iff hp hV hB]
    constructor
    · rintro ⟨-, h2⟩
      rcases lt_or_ge (Pl.E π') (Pl.E π) with hE | hE
      · exact h2 π' hc.le hE
      · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hE) hV.le
        linarith
    · intro h
      refine ⟨fun x hx => ?_, fun x hx hx' => ?_⟩
      · rcases hP x with rfl | rfl
        · exact absurd hx (lt_irrefl _)
        · exact absurd hx (not_lt.2 hc.le)
      · rcases hP x with rfl | rfl
        · exact absurd hx' (lt_irrefl _)
        · exact h

theorem add_stage_justified (hp : Pl.Progressive) (hV : 0 < Pl.stake) (hB : 0 < Pl.perUnit) {π π' : P}
    (hP : ∀ x : P, x = π ∨ x = π') (hc : Pl.cost π < Pl.cost π') {pre post : List Stage} {S : Stage} {x : ℝ}
    (hEπ : Pl.E π = chainErr x (pre ++ post)) (hEπ' : Pl.E π' = chainErr x (pre ++ S :: post))
    (hpos : 0 < slopeProd post) :
    (C.Justified (Pl.lay π') ↔ S.apply (chainErr x pre) < chainErr x pre) ∧
      (C.Justified (Pl.lay π) ↔ slopeProd post * (chainErr x pre - S.apply (chainErr x pre)) * Pl.stake <
        (Pl.cost π' - Pl.cost π) * Pl.perUnit) := by
  obtain ⟨h1, h2⟩ := two_justified hp hV hB hP hc
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [hEπ, hEπ']
    exact insert_lowers_iff_of_pos hpos
  · have := insert_err pre post S x
    rw [hEπ, hEπ', show chainErr x (pre ++ post) - chainErr x (pre ++ S :: post) =
      slopeProd post * (chainErr x pre - S.apply (chainErr x pre)) by linarith]

end PolicyLadder

namespace LadderPolicy

variable (Lad : Courts.Ladder C)

noncomputable def toPolicy : PolicyLadder C {n : ℕ // n ≤ Lad.K} where
  lay π := Lad.lay π.1
  feasible_lay π := Lad.feasible_lay π.1 π.2
  only_lay l hl := by
    obtain ⟨n, hn, h⟩ := Lad.only_lay l hl
    exact ⟨⟨n, hn⟩, h⟩
  parties := Lad.parties
  payers := Lad.payers
  disjoint := Lad.disjoint
  t := Lad.t
  w := Lad.w
  L := Lad.L
  w_le := Lad.w_le
  L_nonneg := Lad.L_nonneg
  case := Lad.case
  case_nonneg := Lad.case_nonneg
  E π := Lad.E π.1
  wrong π := Lad.wrong π.1
  wrong_mass π := Lad.wrong_mass π.1 π.2
  party π := Lad.party π.1 π.2
  cost π := (π.1 : ℝ)
  base s j := C.welfare (Lad.lay 0) s j
  tax := Lad.tax
  tax_nonneg := Lad.tax_nonneg
  payer π := Lad.payer π.1 π.2
  other π π' s b hb hj := (Lad.other π.1 π.2 s b hb hj).trans (Lad.other π'.1 π'.2 s b hb hj).symm

variable {Lad}

theorem toPolicy_progressive (hp : Lad.Progressive) : (toPolicy Lad).Progressive := by
  intro π s j hj
  have h1 := hp s j hj
  show Lad.t ≤ C.welfare (Lad.lay π.1) s j
  rw [Lad.payer π.1 π.2 s j hj]
  rw [Lad.payer Lad.K le_rfl s j hj] at h1
  have : (π.1 : ℝ) * Lad.tax s j ≤ Lad.K * Lad.tax s j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 π.2) (Lad.tax_nonneg s j)
  linarith

theorem justified_iff_rates (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) {n : ℕ}
    (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔
      (∀ m < n, Lad.E n < Lad.E m) ∧
      (∀ m ≤ Lad.K, n < m → Lad.E m < Lad.E n → (Lad.E n - Lad.E m) * Lad.stake < ((m : ℝ) - n) * Lad.perRung) := by
  have h := PolicyLadder.justified_iff (Pl := toPolicy Lad) (toPolicy_progressive hp) hV hB ⟨n, hn⟩
  refine h.trans ⟨fun ⟨h1, h2⟩ => ⟨fun m hm => ?_, fun m hm hnm hE => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun π' hc => ?_,
    fun π' hc hE => ?_⟩⟩
  · exact h1 ⟨m, hm.le.trans hn⟩ (show (m : ℝ) < n by exact_mod_cast hm)
  · exact h2 ⟨m, hm⟩ (show (n : ℝ) ≤ m by exact_mod_cast hnm.le) hE
  · exact h1 π'.1 (by exact_mod_cast (show (π'.1 : ℝ) < n from hc))
  · have hc' : n ≤ π'.1 := by exact_mod_cast (show (n : ℝ) ≤ π'.1 from hc)
    rcases hc'.lt_or_eq with hlt | heq
    · exact h2 π'.1 π'.2 hlt hE
    · exact absurd hE (by show ¬ Lad.E π'.1 < Lad.E n; rw [← heq]; exact lt_irrefl _)

end LadderPolicy

section ChainModel

noncomputable def fullM : Stage := Stage.full (9 / 10) (1 / 5) (1 / 20)

noncomputable def sumM : Stage := Stage.remand (1 / 2) (1 / 8) (2 / 5) (1 / 100) (1 / 10)

inductive Pol where
  | FF
  | FS
  | SF
  | SS
  deriving DecidableEq

theorem Pol.forall_iff {p : Pol → Prop} : (∀ π, p π) ↔ p .FF ∧ p .FS ∧ p .SF ∧ p .SS :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨a, b, c, d⟩ π => by cases π <;> assumption⟩

noncomputable def Pol.stages : Pol → List Stage
  | .FF => [fullM, fullM]
  | .FS => [fullM, sumM]
  | .SF => [sumM, fullM]
  | .SS => [sumM, sumM]

noncomputable def Pol.err (π : Pol) : ℝ := chainErr (2 / 5) π.stages

noncomputable def Pol.cost (π : Pol) : ℝ := chainCost (2 / 5) π.stages

theorem chain_numbers :
    Pol.FS.err = 77 / 500 ∧ Pol.SF.err = 169 / 1000 ∧ Pol.FF.err = 23 / 125 ∧ Pol.SS.err = 503 / 2000 ∧
      Pol.FS.cost = 157 / 2000 ∧ Pol.SF.cost = 7 / 80 ∧ Pol.FF.cost = 1 / 10 ∧ Pol.SS.cost = 573 / 8000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Pol.err, Pol.cost, Pol.stages, chainErr, chainCost, fullM, sumM, Stage.full, Stage.remand,
      Stage.apply, Stage.cost]

theorem summary_can_raise : (1 / 10 : ℝ) < sumM.apply (1 / 10) ∧ sumM.e' / (sumM.r + sumM.e') = 1 / 7 := by
  constructor <;> norm_num [sumM, Stage.remand, Stage.apply]

theorem insert_raises_example :
    sumM.apply (2 / 5) < 2 / 5 ∧ slopeProd [fullM] < 0 ∧
      chainErr (2 / 5) [fullM] < chainErr (2 / 5) [sumM, fullM] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [sumM, fullM, Stage.remand, Stage.full, Stage.apply, Stage.slope, slopeProd, chainErr]

def Pol.rank : Pol → ℕ
  | .FS => 0
  | .SF => 1
  | .FF => 2
  | .SS => 3

noncomputable def luck5 : Fin 5 → ℝ := ![77 / 500, 3 / 200, 3 / 200, 27 / 400, 1497 / 2000]

theorem luck5_pos (z : Fin 5) : 0 < luck5 z := by fin_cases z <;> norm_num [luck5]

abbrev wrongM (π : Pol) (z : Fin 5) : Prop := (z : ℕ) ≤ π.rank

theorem Pol.cost_nonneg (π : Pol) : 0 ≤ π.cost ∧ π.cost ≤ 1 := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := chain_numbers
  cases π
  · rw [h7]; norm_num
  · rw [h5]; norm_num
  · rw [h6]; norm_num
  · rw [h8]; norm_num

noncomputable def σM (π : Pol) (s : Fin 2 × Fin 5) (b : Fin 2) : ℝ :=
  if b = 0 then 1 + (if wrongM π s.2 then 1 else 0) else π.cost

theorem σM_nonneg (π : Pol) (s : Fin 2 × Fin 5) (b : Fin 2) : 0 ≤ σM π s b := by
  unfold σM
  split_ifs
  · norm_num
  · norm_num
  · exact (Pol.cost_nonneg π).1

noncomputable abbrev CM : Contract two :=
  court 4 luck5 luck5_pos Pol Set.univ σM σM_nonneg

theorem mass_CM (π : Pol) (b : Fin 2) : mass CM (fun s _ => wrongM π s.2) b = π.err := by
  obtain ⟨h1, h2, h3, h4, -⟩ := chain_numbers
  cases π
  · rw [h3]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_five, luck5, wrongM, Pol.rank]
    norm_num
  · rw [h1]
    simp [mass, Fintype.sum_prod_type, luck5, wrongM, Pol.rank]
    norm_num
  · rw [h2]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_five, luck5, wrongM, Pol.rank]
    norm_num
  · rw [h4]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_five, luck5, wrongM, Pol.rank]
    norm_num

noncomputable def PM : PolicyLadder CM Pol where
  lay π := π
  feasible_lay _ := Set.mem_univ _
  only_lay l _ := ⟨l, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := Pol.err
  wrong π s _ := wrongM π s.2
  wrong_mass π b _ := (mass_CM π b).trans (mul_one _).symm
  party π s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σM π s 0 = _
    simp only [σM]
    split_ifs <;> norm_num at *
  cost := Pol.cost
  base _ _ := 0
  tax _ _ := 1
  tax_nonneg _ _ := zero_le_one
  payer π s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σM π s 1 = 0 - π.cost * 1
    simp [σM]
  other _ _ _ _ hb hj := (not_mem01 hb hj).elim

theorem PM_E : PM.E = Pol.err := rfl

theorem PM_cost : PM.cost = Pol.cost := rfl

theorem PM_progressive : PM.Progressive := by
  intro π s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σM π s 1
  simp only [σM]
  norm_num
  exact (Pol.cost_nonneg π).2

theorem PM_stake : PM.stake = 1 := by
  simp [PolicyLadder.stake, PM]

theorem PM_perUnit : PM.perUnit = 1 := by
  unfold PolicyLadder.perUnit
  rw [show PM.payers = {1} from rfl, Finset.sum_singleton]
  show (1 : ℝ) * ∑ s ∈ CM.states, CM.prob s * 1 = 1
  simp [Fintype.sum_prod_type, Fin.sum_univ_five, luck5]
  norm_num

theorem chain_model_justified (π : Pol) : CM.Justified π ↔ π = .FS := by
  have h := PolicyLadder.justified_iff (Pl := PM) PM_progressive (by rw [PM_stake]; norm_num)
    (by rw [PM_perUnit]; norm_num) π
  refine h.trans ?_
  rw [PM_stake, PM_perUnit]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := chain_numbers
  show (∀ π', Pol.cost π' < Pol.cost π → Pol.err π < Pol.err π') ∧
      (∀ π', Pol.cost π ≤ Pol.cost π' → Pol.err π' < Pol.err π →
        (Pol.err π - Pol.err π') * 1 < (Pol.cost π' - Pol.cost π) * 1) ↔ π = .FS
  cases π <;> simp only [Pol.forall_iff, h1, h2, h3, h4, h5, h6, h7, h8] <;> norm_num

theorem chain_model_FS_superior :
    CM.Superior Pol.FS Pol.SS ∧ CM.Superior Pol.FS Pol.FF ∧ CM.Superior Pol.FS Pol.SF := by
  have hV : 0 < PM.stake := by rw [PM_stake]; norm_num
  have hB : 0 < PM.perUnit := by rw [PM_perUnit]; norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := chain_numbers
  refine ⟨(PolicyLadder.superior_iff PM_progressive hV hB Pol.SS Pol.FS).2 ?_,
    (PolicyLadder.superior_iff PM_progressive hV hB Pol.FF Pol.FS).2 ?_,
    (PolicyLadder.superior_iff PM_progressive hV hB Pol.SF Pol.FS).2 ?_⟩ <;>
  · rw [PM_stake, PM_perUnit, PM_E, PM_cost]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8]
    norm_num

end ChainModel

end Lex.CourtsChain
