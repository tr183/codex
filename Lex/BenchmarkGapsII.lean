import Lex.IPII
import Lex.Immigration
import Lex.PublicDebt
import Lex.Tax
import Lex.Worlds
import Lex.SharesGain

open Finset

namespace Lex.BenchmarkGapsII

section Terms

variable {J : Type*} [Fintype J]

def worldTerm (m x : J → ℝ) : ℝ := ∑ j, m j * x j

noncomputable def polW (a p : ℝ) (m e θ x : J → ℝ) (j : J) : ℝ :=
  m j * IPII.benefit a (worldTerm m x) - m j * e j * x j ^ 2 / 2 - p * (m j * x j) + θ j * p * worldTerm m x

noncomputable def wW (a : ℝ) (m e x : J → ℝ) : ℝ :=
  IPII.benefit a (worldTerm m x) - (∑ j, m j * e j * x j ^ 2) / 2

theorem polW_sum {a p : ℝ} {m e θ : J → ℝ} (hm : ∑ j, m j = 1) (hθ : ∑ j, θ j = 1) (x : J → ℝ) :
    ∑ j, polW a p m e θ x j = wW a m e x := by
  unfold polW wW
  set X := worldTerm m x with hX
  have e1 : ∑ j, m j * IPII.benefit a X = IPII.benefit a X := by rw [← Finset.sum_mul, hm, one_mul]
  have e2 : ∑ j, p * (m j * x j) = p * X := by rw [← Finset.mul_sum]; rfl
  have e3 : ∑ j, θ j * p * X = p * X := by rw [← Finset.sum_mul, ← Finset.sum_mul, hθ]; ring
  have e4 : ∑ j, m j * e j * x j ^ 2 / 2 = (∑ j, m j * e j * x j ^ 2) / 2 := by rw [Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, e4]
  ring

def Opt (a : ℝ) (m e xs : J → ℝ) : Prop := ∀ j, e j * xs j = a - worldTerm m xs

theorem wW_gap {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (x : J → ℝ) :
    wW a m e xs - wW a m e x =
      (worldTerm m x - worldTerm m xs) ^ 2 / 2 + (∑ j, m j * e j * (x j - xs j) ^ 2) / 2 := by
  have h1 : ∑ j, m j * e j * x j * xs j = (a - worldTerm m xs) * ∑ j, m j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc m j * e j * x j * xs j = m j * x j * (e j * xs j) := by ring
      _ = (a - worldTerm m xs) * (m j * x j) := by rw [h j]; ring
  have h2 : ∑ j, m j * e j * xs j ^ 2 = (a - worldTerm m xs) * ∑ j, m j * xs j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc m j * e j * xs j ^ 2 = m j * xs j * (e j * xs j) := by ring
      _ = (a - worldTerm m xs) * (m j * xs j) := by rw [h j]; ring
  have h1' : ∑ j, m j * e j * x j * xs j = (a - worldTerm m xs) * worldTerm m x := h1
  have h2' : ∑ j, m j * e j * xs j ^ 2 = (a - worldTerm m xs) * worldTerm m xs := h2
  have h3 : ∑ j, m j * e j * (x j - xs j) ^ 2 =
      ∑ j, m j * e j * x j ^ 2 - 2 * ∑ j, m j * e j * x j * xs j + ∑ j, m j * e j * xs j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold wW IPII.benefit
  rw [h3]
  linear_combination h1' - h2'

theorem wW_le {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hme : ∀ j, 0 ≤ m j * e j) (x : J → ℝ) :
    wW a m e x ≤ wW a m e xs := by
  have := wW_gap h x
  have h0 : 0 ≤ ∑ j, m j * e j * (x j - xs j) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hme j) (sq_nonneg _)
  nlinarith [sq_nonneg (worldTerm m x - worldTerm m xs)]

theorem wW_lt {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) {x : J → ℝ} (hne : x ≠ xs) :
    wW a m e x < wW a m e xs := by
  have := wW_gap h x
  obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ xs j := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have h0 : 0 < ∑ j, m j * e j * (x j - xs j) ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hme j).le (sq_nonneg _))
      ⟨j0, Finset.mem_univ _, mul_pos (hme j0)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hj0))))⟩
  nlinarith [sq_nonneg (worldTerm m x - worldTerm m xs)]

noncomputable def optT (a : ℝ) (m e : J → ℝ) (j : J) : ℝ := a / (e j * (1 + ∑ i, m i / e i))

theorem optT_opt {a : ℝ} {m e : J → ℝ} (he : ∀ j, 0 < e j) (hm : ∀ j, 0 ≤ m j) :
    Opt a m e (optT a m e) ∧ a - worldTerm m (optT a m e) = a / (1 + ∑ i, m i / e i) := by
  set S := ∑ i, m i / e i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (hm i) (he i).le
  have h1 : (1 + S) ≠ 0 := by linarith
  have hw : worldTerm m (optT a m e) = a / (1 + S) * S := by
    rw [worldTerm, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (he j).ne'
    unfold optT
    rw [← hS]
    field_simp
  have hgap : a - worldTerm m (optT a m e) = a / (1 + S) := by
    rw [hw]; field_simp; ring
  refine ⟨fun j => ?_, hgap⟩
  rw [hgap]
  have := (he j).ne'
  unfold optT
  rw [← hS]
  field_simp

theorem equal_costs_uniform {a e0 : ℝ} {m e : J → ℝ} (hm : ∑ j, m j = 1) (he : ∀ j, e j = e0) (h1 : 1 + e0 ≠ 0) :
    Opt a m e (fun _ => a / (1 + e0)) := by
  intro j
  have hw : worldTerm m (fun _ => a / (1 + e0)) = a / (1 + e0) := by
    rw [worldTerm, ← Finset.sum_mul, hm, one_mul]
  rw [hw, he j]
  field_simp
  ring

theorem uniform_not_opt {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hgap : a - worldTerm m xs ≠ 0) {i j : J}
    (hij : e i ≠ e j) (u : ℝ) : (fun _ => u) ≠ xs := by
  intro hu
  subst hu
  have hi := h i
  have hj := h j
  simp only at hi hj
  have h0 : (e i - e j) * u = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact hij (sub_eq_zero.1 h0)
  · exact hgap (by rw [← hi, h0, mul_zero])

theorem uniform_lt {a : ℝ} {m e xs : J → ℝ} (h : Opt a m e xs) (hme : ∀ j, 0 < m j * e j)
    (hgap : a - worldTerm m xs ≠ 0) {i j : J} (hij : e i ≠ e j) (u : ℝ) :
    wW a m e (fun _ => u) < wW a m e xs :=
  wW_lt h hme (uniform_not_opt h hgap hij u)

noncomputable def wWL (a c : ℝ) (m x : J → ℝ) : ℝ := IPII.worldWelfare a c (worldTerm m x)

theorem linear_tie {a c : ℝ} {m x y : J → ℝ} (h : worldTerm m x = worldTerm m y) : wWL a c m x = wWL a c m y := by
  rw [wWL, wWL, h]

theorem linear_efficient_iff {a c : ℝ} {m : J → ℝ} (hm : ∑ j, m j = 1) (x : J → ℝ) :
    (∀ y, wWL a c m y ≤ wWL a c m x) ↔ worldTerm m x = a - c := by
  have hu : worldTerm m (fun _ => a - c) = a - c := by rw [worldTerm, ← Finset.sum_mul, hm, one_mul]
  constructor
  · intro h
    have h1 := h fun _ => a - c
    rw [wWL, wWL, hu] at h1
    have h2 := IPII.world_term_unique a c (worldTerm m x)
    exact h2.2.1 (le_antisymm h2.1 h1)
  · intro h y
    rw [wWL, wWL, h]
    exact (IPII.world_term_unique a c _).1

theorem linear_nonuniform [DecidableEq J] {a c : ℝ} {m : J → ℝ} (hm : ∑ j, m j = 1) {i j : J} (hij : i ≠ j)
    (hi : 0 < m i) (hj : 0 < m j) {t : ℝ} (ht : 0 < t) :
    let x : J → ℝ := fun k => a - c + (if k = i then t / m i else 0) - (if k = j then t / m j else 0)
    (∀ y, wWL a c m y ≤ wWL a c m x) ∧ x i ≠ x j := by
  intro x
  have hx : worldTerm m x = a - c := by
    have e : ∀ k, m k * x k = m k * (a - c) + (if k = i then t else 0) - (if k = j then t else 0) := by
      intro k
      simp only [x]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · subst hki; simp [hkj]; field_simp
      · subst hkj; simp [hki]; field_simp
      · simp [hki, hkj]
    rw [worldTerm, Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hm]
    simp
  refine ⟨(linear_efficient_iff hm x).2 hx, ?_⟩
  have h1 : 0 < t / m i := div_pos ht hi
  have h2 : 0 < t / m j := div_pos ht hj
  have hxi : x i = a - c + t / m i := by simp [x]; exact fun h => absurd h hij
  have hxj : x j = a - c - t / m j := by simp [x]; exact fun h => absurd h.symm hij
  rw [hxi, hxj]
  intro h
  linarith

noncomputable def polWj (a p mj ej θj X xj : ℝ) : ℝ :=
  mj * IPII.benefit a X - mj * ej * xj ^ 2 / 2 - p * (mj * xj) + θj * p * X

theorem polW_eq (a p : ℝ) (m e θ x : J → ℝ) (j : J) :
    polW a p m e θ x j = polWj a p (m j) (e j) (θ j) (worldTerm m x) (x j) := rfl

theorem dev_gain (a p mj ej θj X xj x' : ℝ) :
    polWj a p mj ej θj (X + mj * (x' - xj)) x' - polWj a p mj ej θj X xj =
      mj * (x' - xj) * (mj * (a - X) - ej * xj - p * (1 - θj)) - (mj ^ 3 + mj * ej) * (x' - xj) ^ 2 / 2 := by
  unfold polWj IPII.benefit
  ring

theorem nash_best {a p mj ej θj X xj : ℝ} (hm : 0 ≤ mj) (he : 0 ≤ ej)
    (hfoc : ej * xj = mj * (a - X) - p * (1 - θj)) (x' : ℝ) :
    polWj a p mj ej θj (X + mj * (x' - xj)) x' ≤ polWj a p mj ej θj X xj := by
  have := dev_gain a p mj ej θj X xj x'
  have hb : mj * (a - X) - ej * xj - p * (1 - θj) = 0 := by linarith
  rw [hb, mul_zero, zero_sub] at this
  have : 0 ≤ (mj ^ 3 + mj * ej) * (x' - xj) ^ 2 / 2 := by positivity
  linarith

theorem nash_capacity {a p mj ej θi θj X xi xj : ℝ} (hp : 0 < p) (he : 0 < ej)
    (hi : ej * xi = mj * (a - X) - p * (1 - θi)) (hj : ej * xj = mj * (a - X) - p * (1 - θj)) (hθ : θi < θj) :
    xi < xj := by
  have : ej * xi < ej * xj := by rw [hi, hj]; nlinarith
  exact lt_of_mul_lt_mul_left this he.le

theorem nash_not_opt {a p : ℝ} {m e θ x : J → ℝ} {j : J} (hm1 : m j < 1) (hp : 0 ≤ p * (1 - θ j))
    (hgap : 0 < a - worldTerm m x) (hN : e j * x j = m j * (a - worldTerm m x) - p * (1 - θ j)) :
    ¬ Opt a m e x := by
  intro h
  have := h j
  nlinarith [mul_pos (sub_pos.2 hm1) hgap]

variable {W : World} {C : Contract W}

theorem profile_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {κ : C.State → ℝ} {a : ℝ} {m e x xs : J → ℝ} (hS : Contract.SharesGain C G lx lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hne : x ≠ xs) : ¬ C.Justified lx :=
  hS.not_justified_of_total hout hx ho (wW_lt hopt hme hne)

theorem profile_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a : ℝ} {m e x xs : J → ℝ} (hT : Contract.Transfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hne : x ≠ xs) : ¬ C.Justified lx :=
  profile_not_justified_of_sharesGain
    (hT.sharesGain hlo fun s => by rw [hx s, ho s]; linarith [wW_lt hopt hme hne]) hout hx ho hopt hme hne

theorem uniform_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lu lo : C.Law}
    {κ : C.State → ℝ} {a u : ℝ} {m e xs : J → ℝ} (hS : Contract.SharesGain C G lu lo)
    (hout : ∀ s b, b ∉ G → C.welfare lu s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lu s = κ s + wW a m e (fun _ => u))
    (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hgap : a - worldTerm m xs ≠ 0) {i j : J} (hij : e i ≠ e j) :
    ¬ C.Justified lu :=
  profile_not_justified_of_sharesGain hS hout hx ho hopt hme (uniform_not_opt hopt hgap hij u)

theorem uniform_not_justified [Nonempty C.State] {G : Finset W.Being} {lu lo : C.Law} {κ : C.State → ℝ}
    {a u : ℝ} {m e xs : J → ℝ} (hT : Contract.Transfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lu s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lu s = κ s + wW a m e (fun _ => u))
    (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hgap : a - worldTerm m xs ≠ 0) {i j : J} (hij : e i ≠ e j) :
    ¬ C.Justified lu :=
  uniform_not_justified_of_sharesGain (hT.sharesGain hlo fun s => by
      rw [hx s, ho s]; linarith [wW_lt hopt hme (uniform_not_opt hopt hgap hij u)])
    hout hx ho hopt hme hgap hij

theorem nash_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {κ : C.State → ℝ} {a p : ℝ} {m e θ x xs : J → ℝ} {j : J} (hS : Contract.SharesGain C G lx lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hm1 : m j < 1) (hp : 0 ≤ p * (1 - θ j))
    (hgap : 0 < a - worldTerm m x) (hN : e j * x j = m j * (a - worldTerm m x) - p * (1 - θ j)) :
    ¬ C.Justified lx :=
  profile_not_justified_of_sharesGain hS hout hx ho hopt hme fun h => nash_not_opt hm1 hp hgap hN (h ▸ hopt)

theorem nash_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {κ : C.State → ℝ}
    {a p : ℝ} {m e θ x xs : J → ℝ} {j : J} (hT : Contract.Transfers C G) (hlo : lo ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + wW a m e x) (ho : ∀ s, Contract.total C G lo s = κ s + wW a m e xs)
    (hopt : Opt a m e xs) (hme : ∀ j, 0 < m j * e j) (hm1 : m j < 1) (hp : 0 ≤ p * (1 - θ j))
    (hgap : 0 < a - worldTerm m x) (hN : e j * x j = m j * (a - worldTerm m x) - p * (1 - θ j)) :
    ¬ C.Justified lx := by
  have hne : x ≠ xs := fun h => nash_not_opt hm1 hp hgap hN (h ▸ hopt)
  exact nash_not_justified_of_sharesGain (hT.sharesGain hlo fun s => by rw [hx s, ho s]; linarith [wW_lt hopt hme hne])
    hout hx ho hopt hme hm1 hp hgap hN

end Terms

section Tools

open Worlds.Tab3

theorem verdict3 {w : Bool → Fin 3 → Fin 3 → ℝ} {hw : ∀ l s b, w l s b ≤ 0} {l : Bool}
    (h : ∀ φ : ℝ → ℝ, Chooser φ →
      ∑ s : Fin 3, ∑ b : Fin 3, φ (w (!l) s b) ≤ ∑ s : Fin 3, ∑ b : Fin 3, φ (w l s b))
    (hid : ∑ s : Fin 3, ∑ b : Fin 3, w (!l) s b < ∑ s : Fin 3, ∑ b : Fin 3, w l s b) :
    (mk3 Bool w hw).Superior l (!l) ∧ (mk3 Bool w hw).Justified l ∧ ¬ (mk3 Bool w hw).Justified (!l) := by
  have hs : (mk3 Bool w hw).Superior l (!l) :=
    ⟨Filter.Eventually.of_forall fun T φ hφ => by rw [value_mk3, value_mk3]; exact h φ hφ,
      id, chooser_id, Filter.Eventually.of_forall fun T => by rw [value_mk3, value_mk3]; exact hid⟩
  exact ⟨hs, justified_bool chooser_id hid, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

end Tools

namespace TermModels

open Worlds.Trans3

noncomputable def baseU (l : Bool) : Fin 3 → ℝ := if l then ![1, 3, 4] else ![2, 2, 3]

theorem coordinated_model :
    Contract.Transfers (mkT baseU) Finset.univ ∧ BadMinority (mkT baseU) ∧ ¬ (mkT baseU).Justified (false, 0) := by
  have : Nonempty (mkT baseU).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseU, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((true, 0) : TLaw)) (κ := fun _ => 0)
    (x := 7) (y := 8) (mkT_transfers baseU) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb)
    (fun s => ?_) (fun s => ?_) (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseU (false, 0) s b = 0 + 7
    simp [tw, baseU, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseU (true, 0) s b = 0 + 8
    simp [tw, baseU, Fin.sum_univ_three]
    norm_num

noncomputable def wU (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseU l

noncomputable abbrev mkM {L : Type} (w : L → Fin 3 × Unit → Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit L Unit w (fun _ _ _ => ()) (fun _ _ => True)

theorem needs_transfers :
    (mkM wU).Justified false ∧ ∀ T, (mkM wU).value T id false < (mkM wU).value T id true := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wU, baseU, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wU, baseU]

end TermModels

section Asylum

noncomputable def thrInd (H k εR εN : ℝ) : ℝ := k * (1 + εN) / ((H - k) * (1 + εR) + k * (1 + εN))

def margE (H k εR εN qR qN : ℝ) : ℝ := qR * (H - k) * (1 + εR) - qN * k * (1 + εN)

theorem welfare_deriv {r n : ℝ → ℝ} {r' n' GR GN fR fN H k : ℝ} (hr : HasDerivAt r r' GR)
    (hn : HasDerivAt n n' GN) :
    HasDerivAt (fun δ : ℝ => (H - k) * (r (GR + δ * fR) * (GR + δ * fR)) - k * (n (GN + δ * fN) * (GN + δ * fN)))
      (fR * (H - k) * (r GR + r' * GR) - fN * k * (n GN + n' * GN)) 0 := by
  have gR : HasDerivAt (fun δ : ℝ => GR + δ * fR) fR 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const fR).const_add GR
  have gN : HasDerivAt (fun δ : ℝ => GN + δ * fN) fN 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const fN).const_add GN
  have hr0 : HasDerivAt r r' (GR + 0 * fR) := by simpa using hr
  have hn0 : HasDerivAt n n' (GN + 0 * fN) := by simpa using hn
  have cR := (hr0.comp (0 : ℝ) gR).mul gR
  have cN := (hn0.comp (0 : ℝ) gN).mul gN
  have := (cR.const_mul (H - k)).sub (cN.const_mul k)
  convert this using 1
  · funext δ
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply, zero_mul, add_zero]
    ring

theorem marg_eq {r n r' n' GR GN fR fN H k εR εN : ℝ} (hR : r' * GR = εR * r) (hN : n' * GN = εN * n) :
    fR * (H - k) * (r + r' * GR) - fN * k * (n + n' * GN) = margE H k εR εN (r * fR) (n * fN) := by
  rw [hR, hN, margE]
  ring

theorem marg_pos_iff {H k εR εN qR qN : ℝ} (hq : 0 < qR + qN) (hD : 0 < (H - k) * (1 + εR) + k * (1 + εN)) :
    0 < margE H k εR εN qR qN ↔ thrInd H k εR εN < qR / (qR + qN) := by
  unfold Lex.BenchmarkGapsII.margE Lex.BenchmarkGapsII.thrInd
  rw [show (H - k) * (1 + εR) + k * (1 + εN) = k * (1 + εN) + (H - k) * (1 + εR) by ring,
    ← Chooser.posterior_lt_iff (by linarith) hq]
  constructor <;> intro h <;> linarith

theorem thr_fixed {H k ε : ℝ} (h1 : 1 + ε ≠ 0) : thrInd H k ε ε = k / H := by
  rw [thrInd]
  have : (H - k) * (1 + ε) + k * (1 + ε) = H * (1 + ε) := by ring
  rw [this, mul_div_mul_right k H h1]

theorem thr_lt_half_iff {H k εR εN : ℝ} (hD : 0 < (H - k) * (1 + εR) + k * (1 + εN)) :
    thrInd H k εR εN < 1 / 2 ↔ k * (1 + εN) < (H - k) * (1 + εR) := by
  rw [thrInd, div_lt_iff₀ hD]
  constructor <;> intro h <;> linarith

theorem thr_lt_half {H k εR εN : ℝ} (hk : 0 ≤ k) (hH : 2 * k < H) (hR : 0 < 1 + εR) (hN : 0 ≤ 1 + εN)
    (hEP : εN ≤ εR) : thrInd H k εR εN < 1 / 2 := by
  have h1 : k * (1 + εN) ≤ k * (1 + εR) := mul_le_mul_of_nonneg_left (by linarith) hk
  have h2 : k * (1 + εR) < (H - k) * (1 + εR) := mul_lt_mul_of_pos_right (by linarith) hR
  have hD : 0 < (H - k) * (1 + εR) + k * (1 + εN) := by nlinarith [mul_nonneg hk hN]
  exact (thr_lt_half_iff hD).2 (by linarith)

theorem thr_mono {H k εR εR' εN εN' : ℝ} (hk : 0 ≤ k) (hHk : k < H) (hR' : 0 < 1 + εR') (hN : 0 ≤ 1 + εN)
    (hRR : εR' ≤ εR) (hNN : εN ≤ εN') : thrInd H k εR εN ≤ thrInd H k εR' εN' := by
  have hHk' : 0 < H - k := by linarith
  have hD : 0 < (H - k) * (1 + εR) + k * (1 + εN) := by
    nlinarith [mul_pos hHk' (lt_of_lt_of_le hR' (by linarith : 1 + εR' ≤ 1 + εR)), mul_nonneg hk hN]
  have hD' : 0 < (H - k) * (1 + εR') + k * (1 + εN') := by
    nlinarith [mul_pos hHk' hR', mul_nonneg hk (by linarith : (0 : ℝ) ≤ 1 + εN')]
  rw [thrInd, thrInd, div_le_div_iff₀ hD hD']
  have a1 : k * (1 + εN) ≤ k * (1 + εN') := mul_le_mul_of_nonneg_left (by linarith) hk
  have a2 : (H - k) * (1 + εR') ≤ (H - k) * (1 + εR) := mul_le_mul_of_nonneg_left (by linarith) hHk'.le
  nlinarith [mul_nonneg hk hN, mul_le_mul_of_nonneg_left a2 (mul_nonneg hk hN),
    mul_le_mul_of_nonneg_left a1 (mul_nonneg hHk'.le hR'.le)]

theorem thr_example : 2 * (1 : ℝ) < 3 ∧ thrInd 3 1 0 2 = 3 / 5 ∧ (1 : ℝ) / 2 < thrInd 3 1 0 2 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [thrInd]

variable {W : World} {C : Contract W}

theorem induced_verdict {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) :
    (C.Prefers l' l ↔ R.burden ≤ R.gain) ∧ (R.gain < R.burden → ¬ C.Superior l' l) :=
  ⟨R.prefers_iff hp hl, R.not_superior⟩

end Asylum

namespace AsylumModels

open Worlds.Tab3

noncomputable def wC (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-1, -2, 0] b else ![-3, -1, 0] b

theorem wC_nonpos (l : Bool) (s b : Fin 3) : wC l s b ≤ 0 := by
  unfold wC; cases l <;> fin_cases b <;> norm_num

theorem induced_consistent :
    (mk3 Bool wC wC_nonpos).Superior true false ∧ (mk3 Bool wC wC_nonpos).Justified true ∧
      ¬ (mk3 Bool wC wC_nonpos).Justified false ∧ BadMinority (mk3 Bool wC wC_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wC) (hw := wC_nonpos) (l := true) (fun φ hφ => ?_) ?_)
  · simp [wC, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-3 : ℝ) ≤ -2)]
  · simp [wC, Fin.sum_univ_three]
    norm_num

noncomputable def wN (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-1, -4, 0] b else ![-2, -1, 0] b

theorem wN_nonpos (l : Bool) (s b : Fin 3) : wN l s b ≤ 0 := by
  unfold wN; cases l <;> fin_cases b <;> norm_num

theorem induced_needed :
    (mk3 Bool wN wN_nonpos).Superior false true ∧ (mk3 Bool wN wN_nonpos).Justified false ∧
      ¬ (mk3 Bool wN wN_nonpos).Justified true ∧ BadMinority (mk3 Bool wN wN_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wN) (hw := wN_nonpos) (l := false) (fun φ hφ => ?_) ?_)
  · simp [wN, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-4 : ℝ) ≤ -2)]
  · simp [wN, Fin.sum_univ_three]
    norm_num

end AsylumModels

section Sanctions

theorem repays_iff {D P : ℝ} : (-P ≤ -D) ↔ D ≤ P := neg_le_neg_iff

theorem targeted_lends_ge_iff {α S M : ℝ} : (∀ D, D ≤ α * S → D ≤ M) ↔ α * S ≤ M :=
  ⟨fun h => h _ le_rfl, fun h _ hD => hD.trans h⟩

theorem targeted_less_harm {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) : D < D / α := by
  rw [lt_div_iff₀ hα0]
  nlinarith

variable {W : World} {C : Contract W}

open Classical in

theorem targeted_superior_of_reach {R : Finset W.Being} {lC lT : C.Law} {base : C.State → W.Being → ℝ}
    {v : W.Being → ℝ → ℝ} {dflt : C.State → Prop} {bC : W.Being → ℝ} (hb : ∀ b, 0 ≤ bC b)
    (hC : ∀ s b, C.welfare lC s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s then bC b else 0)
    (hT : ∀ s b, C.welfare lT s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s ∧ b ∈ R then bC b else 0)
    (hinn : ∃ s b, dflt s ∧ b ∉ R ∧ 0 < bC b) (hlT : lT ∈ C.feasible) :
    C.Superior lT lC ∧ ¬ C.Justified lC := by
  have hle : ∀ s b, C.welfare lC s b ≤ C.welfare lT s b := by
    intro s b
    rw [hC, hT]
    by_cases hd : dflt s <;> by_cases hbR : b ∈ R <;> simp [hd, hbR, hb b]
  obtain ⟨s0, b0, hd, hbR, hpos⟩ := hinn
  have hsup := Contract.superior_of_paretoBetter (C := C) ⟨hle, s0, b0, by rw [hC, hT]; simp [hd, hbR, hpos]⟩
  exact ⟨hsup, Contract.not_justified_of_superior hlT hsup⟩

open Classical in

theorem collective_superior_of_lending [Nonempty C.State] {lC lT : C.Law} {base : C.State → W.Being → ℝ}
    {v : W.Being → ℝ → ℝ} {dflt : C.State → Prop} {bC bT : W.Being → ℝ} {DC DT : ℝ} (hbC : ∀ b, 0 ≤ bC b)
    (hbT : ∀ b, 0 ≤ bT b)
    (hC : ∀ s b, C.welfare lC s b = base s b + v b DC - if dflt s then bC b else 0)
    (hT : ∀ s b, C.welfare lT s b = base s b + v b DT - if dflt s then bT b else 0)
    (hgain : ∀ b, v b DT + bC b ≤ v b DC) (hstrict : ∃ b, v b DT + bC b < v b DC) (hlC : lC ∈ C.feasible) :
    C.Superior lC lT ∧ ¬ C.Justified lT := by
  have hle : ∀ s b, C.welfare lT s b ≤ C.welfare lC s b := by
    intro s b
    rw [hC, hT]
    have := hgain b
    have := hbC b
    have := hbT b
    by_cases hd : dflt s <;> simp only [hd, ite_true, ite_false] <;> linarith
  obtain ⟨b0, hb0⟩ := hstrict
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : C.welfare lT s0 b0 < C.welfare lC s0 b0 := by
    rw [hC, hT]
    have := hbC b0
    have := hbT b0
    by_cases hd : dflt s0 <;> simp only [hd, ite_true, ite_false] <;> linarith
  have hsup := Contract.superior_of_paretoBetter (C := C) ⟨hle, s0, b0, hlt⟩
  exact ⟨hsup, Contract.not_justified_of_superior hlC hsup⟩

end Sanctions

namespace SanctionModels

open Worlds.Tab3

noncomputable def wR (l : Bool) (s b : Fin 3) : ℝ :=
  if l then ![![-2, -1, -1], ![-1, -1, -1], ![-1, -1, -1]] s b
  else ![![-2, -2, -2], ![-1, -1, -1], ![-1, -1, -1]] s b

theorem wR_nonpos (l : Bool) (s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; cases l <;> fin_cases s <;> fin_cases b <;> norm_num

theorem reach_model :
    (mk3 Bool wR wR_nonpos).Superior true false ∧ (mk3 Bool wR wR_nonpos).Justified true ∧
      ¬ (mk3 Bool wR wR_nonpos).Justified false ∧ BadMinority (mk3 Bool wR wR_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wR) (hw := wR_nonpos) (l := true) (fun φ hφ => ?_) ?_)
  · simp [wR, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-2 : ℝ) ≤ -1)]
  · simp [wR, Fin.sum_univ_three]
    norm_num

noncomputable def wL (l : Bool) (s b : Fin 3) : ℝ :=
  if l then ![![-4, -3, -3], ![-3, -3, -3], ![-3, -3, -3]] s b
  else ![![-2, -2, -2], ![-1, -1, -1], ![-1, -1, -1]] s b

theorem wL_nonpos (l : Bool) (s b : Fin 3) : wL l s b ≤ 0 := by
  unfold wL; cases l <;> fin_cases s <;> fin_cases b <;> norm_num

theorem lending_needed :
    (mk3 Bool wL wL_nonpos).Superior false true ∧ (mk3 Bool wL wL_nonpos).Justified false ∧
      ¬ (mk3 Bool wL wL_nonpos).Justified true ∧ BadMinority (mk3 Bool wL wL_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wL) (hw := wL_nonpos) (l := false) (fun φ hφ => ?_) ?_)
  · simp [wL, Fin.sum_univ_three]
    linarith [hφ.1 (by norm_num : (-4 : ℝ) ≤ -2), hφ.1 (by norm_num : (-3 : ℝ) ≤ -2),
      hφ.1 (by norm_num : (-3 : ℝ) ≤ -1)]
  · simp [wL, Fin.sum_univ_three]
    norm_num

noncomputable def wS (l : Bool) (s b : Fin 3) : ℝ :=
  if l then ![![-3, -2, -2], ![-2, -2, -2], ![-2, -2, -2]] s b
  else ![![-4, -4, -4], ![-1, -1, -1], ![-1, -1, -1]] s b

theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; cases l <;> fin_cases s <;> fin_cases b <;> norm_num

theorem split_justified :
    (mk3 Bool wS wS_nonpos).Justified true ∧ (mk3 Bool wS wS_nonpos).Justified false ∧
      BadMinority (mk3 Bool wS wS_nonpos) := by
  refine ⟨justified_bool (chooser_min (-2)) ?_, justified_bool chooser_id ?_, badMinority_mk3⟩
  · simp [wS, Fin.sum_univ_three]
    norm_num
  · simp [wS, Fin.sum_univ_three]
    norm_num

end SanctionModels

section Bequests

def bq (β k τ : ℝ) : ℝ := β * (1 - τ) * k

theorem altruist_best {β k τ : ℝ} (hk : 0 < k) (b : ℝ) :
    β * (1 - τ) * b - b ^ 2 / (2 * k) ≤ β * (1 - τ) * bq β k τ - bq β k τ ^ 2 / (2 * k) := by
  rw [← sub_nonneg]
  have e : β * (1 - τ) * bq β k τ - bq β k τ ^ 2 / (2 * k) - (β * (1 - τ) * b - b ^ 2 / (2 * k)) =
      (b - bq β k τ) ^ 2 / (2 * k) := by
    unfold bq; field_simp; ring
  rw [e]
  positivity

noncomputable def famTot (η ω β k τ : ℝ) : ℝ := (η + ω * β) * bq β k τ - bq β k τ ^ 2 / (2 * k)

noncomputable def tauStar (η ω β : ℝ) : ℝ := 1 - (η + ω * β) / β

theorem bq_tauStar {η ω β k : ℝ} (hβ : β ≠ 0) : bq β k (tauStar η ω β) = (η + ω * β) * k := by
  unfold bq tauStar
  field_simp
  ring

theorem fam_gap {η ω β k : ℝ} (hk : 0 < k) (hβ : β ≠ 0) (τ : ℝ) :
    famTot η ω β k (tauStar η ω β) - famTot η ω β k τ = (bq β k τ - bq β k (tauStar η ω β)) ^ 2 / (2 * k) := by
  unfold famTot
  rw [bq_tauStar hβ]
  field_simp
  ring

theorem fam_lt {η ω β k τ : ℝ} (hk : 0 < k) (hβ : β ≠ 0) (hτ : τ ≠ tauStar η ω β) :
    famTot η ω β k τ < famTot η ω β k (tauStar η ω β) := by
  have e := fam_gap (η := η) (ω := ω) hk hβ τ
  have hne : bq β k τ - bq β k (tauStar η ω β) ≠ 0 := by
    intro h0
    apply hτ
    have : β * k * (tauStar η ω β - τ) = 0 := by unfold bq at h0; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (mul_ne_zero hβ hk.ne')
    · linarith
  have : 0 < (bq β k τ - bq β k (tauStar η ω β)) ^ 2 / (2 * k) := by positivity
  linarith

theorem tauStar_neg_iff {η ω β : ℝ} (hβ : 0 < β) : tauStar η ω β < 0 ↔ β < η + ω * β := by
  rw [tauStar, sub_neg, one_lt_div hβ]

theorem tauStar_veil {β : ℝ} (hβ : 0 < β) : tauStar 1 1 β = -1 / β ∧ tauStar 1 1 β < 0 := by
  refine ⟨?_, (tauStar_neg_iff hβ).2 (by linarith)⟩
  unfold tauStar
  field_simp
  ring

theorem tauStar_parents_only {β : ℝ} (hβ : β ≠ 0) : tauStar 0 1 β = 0 := by
  unfold tauStar
  field_simp
  ring

theorem tauStar_no_altruism {β : ℝ} (hβ : 0 < β) : tauStar 1 0 β = 1 - 1 / β ∧ (tauStar 1 0 β < 0 ↔ β < 1) := by
  refine ⟨by simp [tauStar], ?_⟩
  rw [tauStar_neg_iff hβ]
  simp

variable {W : World} {C : Contract W}

theorem rate_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ}
    (hk : ∀ i, 0 < k i) {η ω β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    {τ : ℝ} (hS : Contract.SharesGain C G (inhL τ) (inhL (tauStar η ω β)))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot η ω β (k i) τ)
    (hτ : τ ≠ tauStar η ω β) : ¬ C.Justified (inhL τ) :=
  hS.not_justified_of_total (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot (tauStar η ω β))
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => fam_lt (hk i) hβ.ne' hτ)

theorem rate_not_justified [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i)
    {η ω β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hT : Contract.Transfers C G) (hf : inhL (tauStar η ω β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot η ω β (k i) τ) {τ : ℝ}
    (hτ : τ ≠ tauStar η ω β) : ¬ C.Justified (inhL τ) := by
  have hlt : ∑ i, famTot η ω β (k i) τ < ∑ i, famTot η ω β (k i) (tauStar η ω β) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => fam_lt (hk i) hβ.ne' hτ
  exact rate_not_justified_of_sharesGain hk hβ (hT.sharesGain hf fun s => by rw [htot, htot]; linarith) hout htot hτ

theorem zero_rate_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law}
    {κ : C.State → ℝ} (hS : Contract.SharesGain C G (inhL 0) (inhL (tauStar 1 1 β)))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot 1 1 β (k i) τ) :
    ¬ C.Justified (inhL 0) :=
  rate_not_justified_of_sharesGain hk hβ hS hout htot fun h => by linarith [(tauStar_veil hβ).2]

theorem zero_rate_not_justified [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ}
    (hk : ∀ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    (hT : Contract.Transfers C G) (hf : inhL (tauStar 1 1 β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot 1 1 β (k i) τ) :
    ¬ C.Justified (inhL 0) := by
  have hτ : (0 : ℝ) ≠ tauStar 1 1 β := fun h => by linarith [(tauStar_veil hβ).2]
  have hlt : ∑ i, famTot 1 1 β (k i) 0 < ∑ i, famTot 1 1 β (k i) (tauStar 1 1 β) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => fam_lt (hk i) hβ.ne' hτ
  exact zero_rate_not_justified_of_sharesGain hk hβ (hT.sharesGain hf fun s => by rw [htot, htot]; linarith) hout htot

noncomputable def giverAct (β k τ : ℝ) : ℝ := β * bq β k τ - bq β k τ ^ 2 / (2 * k)

theorem giverAct_eq {β k τ : ℝ} (hk : 0 < k) : giverAct β k τ = β ^ 2 * k * (1 - τ ^ 2) / 2 := by
  unfold giverAct bq
  field_simp
  ring

theorem positive_rate_pareto {β k τ : ℝ} (hβ : 0 < β) (hk : 0 < k) (hτ : 0 < τ) :
    giverAct β k τ < giverAct β k 0 ∧ bq β k τ < bq β k 0 := by
  rw [giverAct_eq hk, giverAct_eq hk]
  constructor
  · have : 0 < β ^ 2 * k := by positivity
    nlinarith [mul_pos this (pow_pos hτ 2)]
  · unfold bq
    nlinarith [mul_pos (mul_pos hβ hτ) hk]

theorem warmGlow_lower_pareto {A k τ τ' : ℝ} (hk : 0 < k) (hττ : τ' < τ) (hτ1 : τ < 1) :
    Tax.giverW k τ < Tax.giverW k τ' ∧ Tax.heirE A k A k τ < Tax.heirE A k A k τ' := by
  have e : ∀ t, Tax.heirE A k A k t = A + (1 - t) * k := fun t => by unfold Tax.heirE; ring
  constructor
  · unfold Tax.giverW
    have h1 : (1 - τ) ^ 2 < (1 - τ') ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_right h1 hk
    linarith
  · rw [e, e]
    nlinarith

theorem warmGlow_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law} {heir : W.Being → Bool}
    {base : W.Being → ℝ} {A k : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if heir b then Tax.heirE A k A k τ else Tax.giverW k τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hk : 0 < k) (hG : G.Nonempty) {τ τ' : ℝ} (hττ : τ' < τ) (hτ1 : τ < 1) (hf : inhL τ' ∈ C.feasible) :
    ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have key := warmGlow_lower_pareto (A := A) hk hττ hτ1
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL τ') s b := by
    intro s b hb
    rw [hin τ s b hb, hin τ' s b hb]
    split_ifs
    · linarith [key.2]
    · linarith [key.1]
  refine h.efficient ⟨inhL τ', hf, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

end Bequests

namespace BequestModels

open Worlds.Trans3

noncomputable def baseB (l : Bool) : Fin 3 → ℝ := if l then ![1, 2, 4] else ![2, 2, 2]

theorem subsidy_model :
    Contract.Transfers (mkT baseB) Finset.univ ∧ BadMinority (mkT baseB) ∧ ¬ (mkT baseB).Justified (false, 0) := by
  have : Nonempty (mkT baseB).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseB, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((true, 0) : TLaw)) (κ := fun _ => 0)
    (x := 6) (y := 7) (mkT_transfers baseB) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb)
    (fun s => ?_) (fun s => ?_) (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseB (false, 0) s b = 0 + 6
    simp [tw, baseB, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseB (true, 0) s b = 0 + 7
    simp [tw, baseB, Fin.sum_univ_three]
    norm_num

noncomputable def wB (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseB l

theorem needs_transfers :
    (TermModels.mkM wB).Justified false ∧ ∀ T, (TermModels.mkM wB).value T id false < (TermModels.mkM wB).value T id true := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wB, baseB, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wB, baseB]

open Worlds.Tab3 in

noncomputable def wP (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-3 / 2, -2, 0] b else ![-1, -3, 0] b

theorem wP_nonpos (l : Bool) (s b : Fin 3) : wP l s b ≤ 0 := by
  unfold wP; cases l <;> fin_cases b <;> norm_num

open Worlds.Tab3 in

theorem poorer_heirs :
    (mk3 Bool wP wP_nonpos).Superior true false ∧ (mk3 Bool wP wP_nonpos).Justified true ∧
      ¬ (mk3 Bool wP wP_nonpos).Justified false ∧ BadMinority (mk3 Bool wP wP_nonpos) := by
  refine (fun h => ⟨h.1, h.2.1, h.2.2, badMinority_mk3⟩)
    (verdict3 (w := wP) (hw := wP_nonpos) (l := true) (fun φ hφ => ?_) ?_)
  · have hg := Contract.gain_loss hφ (x := -3) (g := 1) (y := -1) (d := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hm := hφ.1 (by norm_num : (-3 / 2 : ℝ) ≤ -1)
    norm_num at hg
    simp [wP, Fin.sum_univ_three]
    nlinarith
  · simp [wP, Fin.sum_univ_three]
    norm_num

end BequestModels

end Lex.BenchmarkGapsII
