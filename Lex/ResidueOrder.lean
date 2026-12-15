import Lex.Step1Veiled
import Lex.FoundationAxioms2

namespace Lex
namespace ResidueOrder

open Contract hiding VPrefers VSuperior VeiledProtects exists_veiledProtects negS not_vSuperior_of_eq vSuperior_asymm vSuperior_irrefl
  vSuperior_trans veiled_pair
open Finset Step1Veiled

section Regime

variable {W : World} {C : Contract W} {R : Type} [Fintype R]

theorem expWelfare_role [DecidableEq R] {role : C.State → W.Being → R} {π : R → ℝ} {u : C.Law → R → ℝ} {b : W.Being}
    (hπ : ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = π r)
    (hw : ∀ l s, C.welfare l s b = u l (role s b)) (l : C.Law) :
    C.expWelfare l b = ∑ r, π r * u l r := by
  unfold Contract.expWelfare
  simp_rw [hw]
  rw [← Finset.sum_fiberwise C.states (fun s => role s b) (fun s => C.prob s * u l (role s b))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hπ r, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.1 hs).2]

theorem margin_role [DecidableEq R] {V : Finset W.Being} {role : C.State → W.Being → R} {π : R → ℝ} {u : C.Law → R → ℝ}
    (hπ : ∀ b ∈ V, ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = π r)
    (hw : ∀ b ∈ V, ∀ l s, C.welfare l s b = u l (role s b)) {l l' : C.Law}
    (h : ∑ r, π r * u l' r < ∑ r, π r * u l r) :
    margin C V l l' = ∑ b ∈ V, C.chance b := by
  classical
  have he : ∀ b ∈ V, ∀ k, C.expWelfare k b = ∑ r, π r * u k r :=
    fun b hb k => expWelfare_role (hπ b hb) (hw b hb) k
  unfold margin
  rw [Finset.filter_true_of_mem fun b hb => by rw [he b hb, he b hb]; exact h,
    Finset.filter_false_of_mem fun b hb => by rw [he b hb, he b hb]; exact not_lt.2 h.le]
  simp

theorem margin_role_eq [DecidableEq R] {V : Finset W.Being} {role : C.State → W.Being → R} {π : R → ℝ} {u : C.Law → R → ℝ}
    (hπ : ∀ b ∈ V, ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = π r)
    (hw : ∀ b ∈ V, ∀ l s, C.welfare l s b = u l (role s b)) {l l' : C.Law}
    (h : ∑ r, π r * u l' r = ∑ r, π r * u l r) :
    margin C V l l' = 0 := by
  classical
  have he : ∀ b ∈ V, ∀ k, C.expWelfare k b = ∑ r, π r * u k r :=
    fun b hb k => expWelfare_role (hπ b hb) (hw b hb) k
  unfold margin
  rw [Finset.filter_false_of_mem fun b hb => by rw [he b hb, he b hb, h]; exact lt_irrefl _,
    Finset.filter_false_of_mem fun b hb => by rw [he b hb, he b hb, h]; exact lt_irrefl _]
  simp

theorem step6_role [DecidableEq R] {V : Finset W.Being} (hV : V.Nonempty) {role : C.State → W.Being → R} {π : R → ℝ}
    {u : C.Law → R → ℝ}
    (hπ : ∀ b ∈ V, ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = π r)
    (hw : ∀ b ∈ V, ∀ l s, C.welfare l s b = u l (role s b)) {l l' : C.Law} (huniv : ∀ k, k = l ∨ k = l')
    (h : ∑ r, π r * u l' r < ∑ r, π r * u l r) :
    step6 C V Set.univ = {l} :=
  step6_pair huniv (by rw [margin_role hπ hw h]; exact Finset.sum_pos (fun b _ => C.chance_pos b) hV)

theorem pos_of_near {π πb d : R → ℝ} {M ε : ℝ} (hM : 0 ≤ M) (hd : ∀ r, |d r| ≤ M)
    (hclose : ∑ r, |πb r - π r| ≤ ε) (hgap : ε * M < ∑ r, π r * d r) : 0 < ∑ r, πb r * d r := by
  have e : ∑ r, πb r * d r = ∑ r, π r * d r + ∑ r, (πb r - π r) * d r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
  have h1 : |∑ r, (πb r - π r) * d r| ≤ ε * M := by
    calc |∑ r, (πb r - π r) * d r| ≤ ∑ r, |(πb r - π r) * d r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, |πb r - π r| * M := Finset.sum_le_sum fun r _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd r) (abs_nonneg _)
      _ = (∑ r, |πb r - π r|) * M := by rw [Finset.sum_mul]
      _ ≤ ε * M := mul_le_mul_of_nonneg_right hclose hM
  have h2 := neg_abs_le (∑ r, (πb r - π r) * d r)
  linarith

theorem margin_role_near [DecidableEq R] {V : Finset W.Being} {role : C.State → W.Being → R} {π : R → ℝ} {πb : W.Being → R → ℝ}
    {u : C.Law → R → ℝ} {M ε : ℝ}
    (hπ : ∀ b ∈ V, ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = πb b r)
    (hw : ∀ b ∈ V, ∀ l s, C.welfare l s b = u l (role s b)) {l l' : C.Law}
    (hM : 0 ≤ M) (hd : ∀ r, |u l r - u l' r| ≤ M) (hclose : ∀ b ∈ V, ∑ r, |πb b r - π r| ≤ ε)
    (hgap : ε * M < ∑ r, π r * (u l r - u l' r)) :
    margin C V l l' = ∑ b ∈ V, C.chance b := by
  classical
  have he : ∀ b ∈ V, ∀ k, C.expWelfare k b = ∑ r, πb b r * u k r :=
    fun b hb k => expWelfare_role (hπ b hb) (hw b hb) k
  have hpos : ∀ b ∈ V, C.expWelfare l' b < C.expWelfare l b := by
    intro b hb
    have := pos_of_near (πb := πb b) (d := fun r => u l r - u l' r) hM hd (hclose b hb) hgap
    rw [he b hb, he b hb]
    have e : ∑ r, πb b r * (u l r - u l' r) = ∑ r, πb b r * u l r - ∑ r, πb b r * u l' r := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    linarith
  unfold margin
  rw [Finset.filter_true_of_mem fun b hb => hpos b hb,
    Finset.filter_false_of_mem fun b hb => not_lt.2 (hpos b hb).le]
  simp

theorem aval_positions {A : Finset W.Being} {role : C.State → W.Being → R} {κ : R → ℝ} {c : ℝ}
    (hc : ∀ b ∈ A, C.chance b = c)
    (hκ : ∀ f : R → ℝ, ∑ s ∈ C.states, C.prob s * ∑ b ∈ A, f (role s b) = ∑ r, κ r * f r)
    (φ : ℝ → ℝ) {w : C.State → W.Being → ℝ} {v : R → ℝ} (hwv : ∀ s, ∀ b ∈ A, w s b = v (role s b)) :
    aval C A φ w = c * ∑ r, κ r * φ (v r) := by
  unfold aval
  rw [← hκ (fun r => φ (v r)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hc b hb, hwv s b hb]
  ring

theorem vSuperior_positions {A : Finset W.Being} {role : C.State → W.Being → R} {κ : R → ℝ} {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ b ∈ A, C.chance b = c)
    (hκ : ∀ f : R → ℝ, ∑ s ∈ C.states, C.prob s * ∑ b ∈ A, f (role s b) = ∑ r, κ r * f r)
    {l l' : C.Law} {σ : C.Law → R → ℝ}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b)
    (hs : ∀ k s, ∀ b ∈ A, C.suffering k s b = σ k (role s b)) :
    VSuperior C l l' ↔ (∀ φ, Chooser φ → ∑ r, κ r * φ (-σ l' r) ≤ ∑ r, κ r * φ (-σ l r)) ∧
      ∃ φ, Chooser φ ∧ ∑ r, κ r * φ (-σ l' r) < ∑ r, κ r * φ (-σ l r) := by
  have hv : ∀ k φ, aval C A φ (negS C k) = c * ∑ r, κ r * φ (-σ k r) := fun k φ =>
    aval_positions hc hκ φ (fun s b hb => by simp only [negS]; rw [hs k s b hb])
  rw [vSuperior_iff_aval hA]
  simp only [hv]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => le_of_mul_le_mul_left (h1 ψ hψ) hc0, φ, hφ, lt_of_mul_lt_mul_left h2 hc0.le⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨fun ψ hψ => mul_le_mul_of_nonneg_left (h1 ψ hψ) hc0.le, φ, hφ, mul_lt_mul_of_pos_left h2 hc0⟩

theorem kappa_eq [DecidableEq R] {A : Finset W.Being} {role : C.State → W.Being → R} {κ π : R → ℝ}
    (hκ : ∀ f : R → ℝ, ∑ s ∈ C.states, C.prob s * ∑ b ∈ A, f (role s b) = ∑ r, κ r * f r)
    (hπ : ∀ b ∈ A, ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = π r) (r : R) :
    κ r = A.card * π r := by
  have h := hκ (fun r' => if r' = r then 1 else 0)
  have hR : ∑ r', κ r' * (if r' = r then (1 : ℝ) else 0) = κ r := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hR] at h
  rw [← h]
  have e1 : ∀ s ∈ C.states, C.prob s * ∑ b ∈ A, (if role s b = r then (1 : ℝ) else 0) =
      ∑ b ∈ A, (if role s b = r then C.prob s else 0) := by
    intro s _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ b ∈ A, ∑ s ∈ C.states, (if role s b = r then C.prob s else 0) = π r := by
    intro b hb
    rw [← Finset.sum_filter]
    exact hπ b hb r
  rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]

theorem step6_regime_utilitarian [DecidableEq R] {A : Finset W.Being} (hA : A.Nonempty) {role : C.State → W.Being → R}
    {κ π : R → ℝ} {u : C.Law → R → ℝ}
    (hκ : ∀ f : R → ℝ, ∑ s ∈ C.states, C.prob s * ∑ b ∈ A, f (role s b) = ∑ r, κ r * f r)
    (hπ : ∀ b ∈ A, ∀ r, ∑ s ∈ C.states.filter (fun s => role s b = r), C.prob s = π r) (l l' : C.Law) :
    ∑ r, π r * u l' r < ∑ r, π r * u l r ↔ ∑ r, κ r * u l' r < ∑ r, κ r * u l r := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have e : ∀ k, ∑ r, κ r * u k r = A.card * ∑ r, π r * u k r := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [kappa_eq hκ hπ r]; ring
  rw [e, e]
  exact ⟨fun h => mul_lt_mul_of_pos_left h hc, fun h => lt_of_mul_lt_mul_left h hc.le⟩

end Regime

section Thr

def thrS (D H : ℝ) (l : Bool) (r : Fin 3) : ℝ :=
  if l = true then (if r = 0 then D else 0) else (if r = 1 then H else 0)

noncomputable def thrκ : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]

noncomputable def thrπ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

theorem thr_regime_split {D H : ℝ} (h1 : H < 2 * D) (h2 : D < H) :
    ∑ r, thrκ r * id (-thrS D H true r) < ∑ r, thrκ r * id (-thrS D H false r) ∧
      ∑ r, thrκ r * min (-thrS D H false r) (-D) < ∑ r, thrκ r * min (-thrS D H true r) (-D) := by
  simp only [Fin.sum_univ_three, thrκ, thrS, id]
  norm_num
  refine ⟨by linarith, ?_⟩
  have e1 : min (-H) (-D) = -H := min_eq_left (by linarith)
  have e2 : min (0 : ℝ) (-D) = -D := min_eq_right (by linarith)
  rw [e1, e2]
  linarith

theorem thr_regime_step6 {D H : ℝ} (h1 : H < 2 * D) :
    ∑ r, thrπ r * (-thrS D H true r) < ∑ r, thrπ r * (-thrS D H false r) := by
  simp only [Fin.sum_univ_three, thrπ, thrS]
  norm_num
  linarith

theorem thr_kappa_pi (r : Fin 3) : thrκ r = 2 * thrπ r := by
  fin_cases r <;> simp [thrκ, thrπ] <;> norm_num

noncomputable def postπ (q : ℝ) : Fin 3 → ℝ := ![1 / 2, q / 2, (1 - q) / 2]

theorem post_regime_step6 (q D H : ℝ) :
    ∑ r, postπ q r * (-thrS D H true r) < ∑ r, postπ q r * (-thrS D H false r) ↔ q * H < D := by
  simp only [Fin.sum_univ_three, postπ, thrS]
  norm_num
  constructor <;> intro h <;> linarith

end Thr

section Uneven

def unevenS (l : Bool) (r : Fin 7) : ℝ :=
  if l = true then (if r = 0 then 100 else if r.val ≤ 3 then 1 else 0) else (if 4 ≤ r.val then 37 else 0)

theorem uneven_regime_step6 :
    ∑ r : Fin 7, (1 / 7 : ℝ) * (-unevenS false r) < ∑ r : Fin 7, (1 / 7 : ℝ) * (-unevenS true r) := by
  simp only [Fin.sum_univ_seven, unevenS]
  norm_num

end Uneven

section Draw

theorem neutral_anonymous_tie {V : Type*} (μ : Majority.Profile V → ℝ)
    (hA : ∀ (σ : Equiv.Perm V) (x : Majority.Profile V), μ (x ∘ σ) = μ x) (hN : ∀ x, μ (-x) = 1 - μ x)
    {x : Majority.Profile V} {σ : Equiv.Perm V} (hx : -x = x ∘ σ) : μ x = 1 / 2 := by
  have h := hN x
  rw [hx, hA] at h
  linarith

theorem one_one_reversal {V : Type*} [DecidableEq V] {a b : V} (huniv : ∀ v, v = a ∨ v = b)
    {x : Majority.Profile V} (ha : x a = 1) (hb : x b = -1) : -x = x ∘ Equiv.swap a b := by
  funext v
  rcases huniv v with rfl | rfl
  · simp [Equiv.swap_apply_left, ha, hb]
  · simp [Equiv.swap_apply_right, ha, hb]

end Draw

section Intensity

theorem extreme_report_dominates {ι : Type*} [Fintype ι] [DecidableEq ι] (w x : ι → ℝ) (i : ι) (hw : 0 ≤ w i)
    (hx : x i ≤ 1) (h : 0 < ∑ j, w j * x j) : 0 < ∑ j, w j * Function.update x i 1 j := by
  have e : ∀ j, w j * Function.update x i 1 j = w j * x j + (if j = i then w i * (1 - x i) else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have : 0 ≤ w i * (1 - x i) := mul_nonneg hw (by linarith)
  linarith

theorem dominant_reports_margin {W : World} (C : Contract W) (V : Finset W.Being) (l l' : C.Law) :
    Majority.wmargin (fun i : V => C.chance i.1) (FoundationAxioms.ballots C V l l') = margin C V l l' :=
  (FoundationAxioms2.margin_eq_wmargin C V l l').symm

end Intensity

section Weights

open Suffering hiding chooser_shift superior_iff_val sval svalue_eq vSuperior_iff_superior vSuperior_iff_sval veiledProtects_of_justified

variable {W : World}

theorem animal_chance_lt (C : Contract W) {a h : W.Being} (ha : W.kind a = .animal) (hh : W.kind h = .human)
    (hca : copies a = 1) (hch : copies h = 1) : C.chance a < C.chance h := by
  rw [FoundationAxioms2.chance_eq_div C a, FoundationAxioms2.chance_eq_div C h, hca, hch]
  simpa using C.animal_lower a h ha hh

noncomputable def wval (M : Step1DefaultsB.AWData) (β : ℝ) (φ : ℝ → ℝ) (l : Bool) : ℝ :=
  if l = true then φ (-M.h) + β * φ 0 else φ 0 + β * φ (-M.e)

def WSup (M : Step1DefaultsB.AWData) (β : ℝ) (l l' : Bool) : Prop :=
  (∀ φ, Chooser φ → wval M β φ l' ≤ wval M β φ l) ∧ ∃ φ, Chooser φ ∧ wval M β φ l' < wval M β φ l

theorem weights_forced {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (h : ∀ M : Step1DefaultsB.AWData, M.α = α → (WSup M β true false ↔ (contract M.spec).Superior true false)) :
    β = α := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
    set hh := (β + α) / 2 with hhdef
    let M : Step1DefaultsB.AWData := ⟨0, hh, 1, α, le_rfl, by rw [hhdef]; linarith, one_pos, hα0, hα1⟩
    have hsup : (contract M.spec).Superior true false := by
      rw [superior_iff_val]
      refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
      · rw [Step1DefaultsB.AWData.val_true, Step1DefaultsB.AWData.val_false]
        have := two_point_le hφ (c := 0) (x := 1) (y := hh) (α := α) (β := 1) (by rw [hhdef]; linarith)
          (by rw [hhdef]; linarith) one_pos zero_le_one (by rw [hhdef]; linarith)
        show 2 * (φ 0 + α * φ (0 - 1)) ≤ 2 * (φ (0 - hh) + α * φ 0)
        linarith
      · rw [Step1DefaultsB.AWData.val_true, Step1DefaultsB.AWData.val_false]
        show 2 * (id (0 : ℝ) + α * id (0 - 1)) < 2 * (id (0 - hh) + α * id 0)
        simp only [id]
        rw [hhdef]; linarith
    obtain ⟨h1, -⟩ := (h M rfl).2 hsup
    have := h1 id chooser_id
    simp only [wval, id, ite_true, ite_false, Bool.false_eq_true] at this
    show False
    have : -hh ≥ 0 + β * -1 := by linarith
    rw [hhdef] at this; linarith
  ·
    set b1 := min β 1 with hb1
    have hb1β : b1 ≤ β := min_le_left _ _
    have hb11 : b1 ≤ 1 := min_le_right _ _
    have hαb1 : α < b1 := lt_min hgt hα1
    set hh := (α + b1) / 2 with hhdef
    let M : Step1DefaultsB.AWData := ⟨0, hh, 1, α, le_rfl, by rw [hhdef]; linarith, one_pos, hα0, hα1⟩
    have hw : WSup M β true false := by
      refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
      · have := two_point_le hφ (c := 0) (x := 1) (y := hh) (α := β) (β := 1) (by rw [hhdef]; linarith)
          (by rw [hhdef]; linarith) one_pos zero_le_one (by rw [hhdef]; linarith)
        simp only [wval, ite_true, ite_false, Bool.false_eq_true]
        show φ 0 + β * φ (-1) ≤ φ (-hh) + β * φ 0
        simp only [zero_sub] at this
        linarith
      · simp only [wval, id, ite_true, ite_false, Bool.false_eq_true]
        show (0 : ℝ) + β * -1 < -hh + β * 0
        rw [hhdef]; linarith
    obtain ⟨h1, -⟩ := (superior_iff_val M.spec).1 ((h M rfl).1 hw)
    have := h1 id chooser_id
    rw [Step1DefaultsB.AWData.val_true, Step1DefaultsB.AWData.val_false] at this
    simp only [id] at this
    change 2 * ((0 : ℝ) + α * (0 - 1)) ≤ 2 * ((0 - hh) + α * 0) at this
    rw [hhdef] at this
    linarith

theorem unit_weights_band (M : Step1DefaultsB.AWData) (h1 : M.α * M.e < M.h) (h2 : M.h < M.e) :
    WSup M 1 true false ∧ ¬ (contract M.spec).Superior true false := by
  have hh := M.h_pos
  refine ⟨⟨fun φ hφ => ?_, id, chooser_id, ?_⟩, fun hs => ?_⟩
  · have := two_point_le hφ (c := 0) (x := M.e) (y := M.h) (α := 1) (β := 1) hh.le h2.le M.e_pos zero_le_one
      (by linarith)
    simp only [wval, ite_true, ite_false, Bool.false_eq_true, zero_sub] at this ⊢
    linarith
  · simp only [wval, id, ite_true, ite_false, Bool.false_eq_true]
    linarith
  · obtain ⟨h0, -⟩ := (superior_iff_val M.spec).1 hs
    have := h0 id chooser_id
    rw [Step1DefaultsB.AWData.val_true, Step1DefaultsB.AWData.val_false] at this
    simp only [id] at this
    nlinarith

end Weights

section Pointwise

variable {W : World} {C : Contract W}

theorem veiledProtects_of_least {l : C.Law} (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering l' s b) :
    VeiledProtects C l := by
  rintro l' hl' ⟨-, φ, hφ, hstrict⟩
  obtain ⟨T, hT⟩ := hstrict.exists
  have hle : valueP C T φ (negS C l') ≤ valueP C T φ (negS C l) := by
    unfold valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    refine mul_le_mul_of_nonneg_left (hφ.1 ?_) (mul_nonneg (C.prob_pos s).le (C.chance_pos b).le)
    simp only [negS]
    linarith [h l' hl' s b]
  linarith

end Pointwise

end ResidueOrder
end Lex
