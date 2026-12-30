import Lex.VeilAsPrinted
import Lex.NIProjection

namespace Lex.OwnRiskByRisk

open Finset Filter Contract MinCascade CoreOD
open HybridRisk APCommonFactor OrderInForce VeilAsPrinted

structure Risks {W : World} (C : Contract W) where
  R : Type
  O : Type
  out : R → C.State → O
  told : ∀ s s', C.conduct s = C.conduct s' → (∀ r, out r s = out r s') → s = s'

def Risks.one {W : World} (C : Contract W) : Risks C := ⟨Unit, C.State, fun _ s => s, fun _ _ _ h => h ()⟩

section Nature

open Classical

variable {W : World} {C : Contract W}

noncomputable def Risks.chanceOf (N : Risks C) (r : N.R) (o : N.O) (s : C.State) : ℝ :=
  (∑ x ∈ C.states with C.conduct x = C.conduct s ∧ N.out r x = o, C.prob x) / ∑ x ∈ C.states with C.conduct x = C.conduct s, C.prob x

def Risks.FromNature (N : Risks C) (r : N.R) : Prop := ∀ o s s', N.chanceOf r o s = N.chanceOf r o s'

def Proper (N : Risks C) (m : W.Being → N.R → Prop) : Prop := ∀ b r, m b r → N.FromNature r

end Nature

section Profiles

open Classical

variable {W : World} {C : Contract W} (N : Risks C)

noncomputable def key (m : W.Being → N.R → Prop) (b : W.Being) (s : C.State) : (W.Being → Bool) × (N.R → Option N.O) :=
  (C.conduct s, fun r => if m b r then none else some (N.out r s))

noncomputable def byRisk (m : W.Being → N.R → Prop) (w : C.State → W.Being → ℝ) : C.State → W.Being → ℝ := cmean C (key N m) w

variable {N} {m m' : W.Being → N.R → Prop} {w v : C.State → W.Being → ℝ} {b : W.Being} {s s' : C.State} {cap : W.Being → Prop}

theorem cell_iff : key N m b s = key N m b s' ↔ C.conduct s = C.conduct s' ∧ ∀ r, ¬ m b r → N.out r s = N.out r s' := by
  unfold key
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨fun h r hr => ?_, fun h => funext fun r => ?_⟩
  · have := congrFun h r
    simpa [hr] using this
  · by_cases hr : m b r
    · simp [hr]
    · simp [hr, h r hr]

theorem byRisk_of_all (h : ∀ r, m b r) (s : C.State) : byRisk N m w s b = C.conductPart w s b := by
  have e : ∀ s', key N m b s' = key N m b s ↔ C.conduct s' = C.conduct s := fun s' => cell_iff.trans (and_iff_left fun r hr => absurd (h r) hr)
  unfold byRisk cmean conductPart
  exact congrArg₂ (· / ·) (sum_congr (by ext; simp only [mem_filter, e]) fun _ _ => rfl) (sum_congr (by ext; simp only [mem_filter, e]) fun _ _ => rfl)

theorem byRisk_of_not (h : ∀ r, ¬ m b r) (s : C.State) : byRisk N m w s b = w s b :=
  APBridgeII.cmean_of_const_on fun s' hs' => by
    have := cell_iff.1 hs'
    rw [N.told s' s this.1 fun r => this.2 r (h r)]

theorem byRisk_of_fixed (h : ∀ b r, m b r ↔ cap b) : byRisk N m w = C.apgProfile cap w := by
  funext s b
  unfold apgProfile
  by_cases hb : cap b
  · rw [byRisk_of_all fun r => (h b r).2 hb]; simp [hb]
  · rw [byRisk_of_not fun r hr => hb ((h b r).1 hr)]; simp [hb]

theorem byRisk_of_none (h : ∀ b r, ¬ m b r) : byRisk N m w = w := funext fun s => funext fun b => byRisk_of_not (h b) s

theorem byRisk_one : byRisk (Risks.one C) (fun b _ => cap b) w = C.apgProfile cap w := byRisk_of_fixed fun _ _ => Iff.rfl

theorem conduct_kept (h : ∀ s s', C.conduct s = C.conduct s' → w s b = w s' b) (s : C.State) : byRisk N m w s b = w s b :=
  APBridgeII.cmean_of_const_on fun s' hs' => h s' s (cell_iff.1 hs').1

theorem unmarked_kept (h : ∀ s s', C.conduct s = C.conduct s' → (∀ r, ¬ m b r → N.out r s = N.out r s') → w s b = w s' b) (s : C.State) :
    byRisk N m w s b = w s b :=
  APBridgeII.cmean_of_const_on fun s' hs' => h s' s (cell_iff.1 hs').1 (cell_iff.1 hs').2

theorem byRisk_add : byRisk N m (fun s b => w s b + v s b) = fun s b => byRisk N m w s b + byRisk N m v s b := by
  funext s b
  unfold byRisk
  rw [cmean_eq_cls, cmean_eq_cls, cmean_eq_cls, ← add_div]
  congr 1
  exact NIProjection.clsS_add _ _ _ _ _

theorem conduct_part_kept (h : ∀ s s', C.conduct s = C.conduct s' → w s b = w s' b) (s : C.State) :
    byRisk N m (fun s b => w s b + v s b) s b = w s b + byRisk N m v s b := by
  rw [byRisk_add]
  show _ + _ = _
  rw [conduct_kept h]

theorem sum_kept (m : W.Being → N.R → Prop) (w : C.State → W.Being → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * byRisk N m w s b = ∑ s ∈ C.states, C.prob s * w s b :=
  NIProjection.sum_cmean (key N m) w b

theorem valueP_byRisk (m : W.Being → N.R → Prop) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    valueP C T φ (byRisk N m w) = valueF C (fun _ => True) (key N m) T φ w := by
  unfold valueP valueF posF byRisk
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [ite_true]
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem total_kept (m : W.Being → N.R → Prop) (T : ℕ) (w : C.State → W.Being → ℝ) : valueP C T id (byRisk N m w) = valueP C T id w := by
  rw [valueP_byRisk, valueF_id]

theorem byRisk_byRisk (h : ∀ b r, m b r → m' b r) : byRisk N m' (byRisk N m w) = byRisk N m' w := by
  funext s b
  have hc : ∀ {x y}, key N m b x = key N m b y → key N m' b x = key N m' b y := fun hxy =>
    cell_iff.2 ⟨(cell_iff.1 hxy).1, fun r hr => (cell_iff.1 hxy).2 r fun hm => hr (h b r hm)⟩
  unfold byRisk
  rw [cmean_eq_cls, cmean_eq_cls]
  congr 1
  have t := tower (C := C) (key N m) b fun x => if key N m' b x = key N m' b s then w x b else 0
  have e : ∀ x, clsS C (key N m) b (fun x => if key N m' b x = key N m' b s then w x b else 0) x / clsW C (key N m) b x =
      if key N m' b x = key N m' b s then cmean C (key N m) w x b else 0 := fun x => by
    by_cases hx : key N m' b x = key N m' b s
    · simp only [hx, ite_true]
      rw [cmean_eq_cls]
      congr 1
      refine sum_congr rfl fun y hy => ?_
      simp only [mem_filter] at hy
      have : key N m' b y = key N m' b s := (hc hy.2).trans hx
      simp only [this, ite_true]
    · simp only [hx, ite_false]
      refine div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun y hy => ?_))
      simp only [mem_filter] at hy
      have : key N m' b y ≠ key N m' b s := fun hy' => hx ((hc hy.2).symm.trans hy')
      simp only [this, ite_false, mul_zero]
  simp only [e, mul_ite, mul_zero] at t
  rw [← sum_filter, ← sum_filter] at t
  unfold clsS
  convert t using 2 <;> (ext x; simp only [mem_filter])

theorem more_marks (h : ∀ b r, m b r → m' b r) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (w : C.State → W.Being → ℝ) :
    valueP C T φ (byRisk N m w) ≤ valueP C T φ (byRisk N m' w) := by
  rw [← byRisk_byRisk h, valueP_byRisk m']
  exact post_le_valueF hφ T _

theorem prefers_more_marks (h : ∀ b r, m b r → m' b r) : PrefersP C (byRisk N m' w) (byRisk N m w) := PrefersP.of_forall fun T _ hφ => more_marks h hφ T w

theorem between {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (w : C.State → W.Being → ℝ) :
    valueP C T φ w ≤ valueP C T φ (byRisk N m w) ∧ valueP C T φ (byRisk N m w) ≤ valueP C T φ (C.apgProfile (fun _ => True) w) := by
  have h1 := more_marks (N := N) (m := fun _ _ => False) (m' := m) (fun _ _ h => h.elim) hφ T w
  have h2 := more_marks (N := N) (m := m) (m' := fun _ _ => True) (fun _ _ _ => trivial) hφ T w
  rw [byRisk_of_none fun _ _ h => h] at h1
  rw [byRisk_of_fixed (cap := fun _ => True) fun _ _ => Iff.rfl] at h2
  exact ⟨h1, h2⟩

theorem same_as_for_life_iff : (∀ s, byRisk N m w s b = C.conductPart w s b) ↔ ∀ s s', C.conduct s = C.conduct s' → byRisk N m w s b = byRisk N m w s' b := by
  constructor
  · intro h s s' hs
    rw [h, h, conductPart_congr hs]
  · intro h s
    have e1 : byRisk N (fun _ _ => True) (byRisk N m w) s b = byRisk N m w s b := conduct_kept h s
    rw [byRisk_byRisk fun _ _ _ => trivial, byRisk_of_all fun _ => trivial] at e1
    exact e1.symm

theorem same_as_unaveraged_iff : (∀ s, byRisk N m w s b = w s b) ↔
    ∀ s s', C.conduct s = C.conduct s' → (∀ r, ¬ m b r → N.out r s = N.out r s') → w s b = w s' b := by
  constructor
  · intro h s s' h1 h2
    rw [← h s, ← h s']
    exact cmean_congr (cell_iff.2 ⟨h1, h2⟩)
  · exact fun h s => unmarked_kept h s

theorem byRisk_mono (h : ∀ s b, v s b ≤ w s b) (s : C.State) (b : W.Being) : byRisk N m v s b ≤ byRisk N m w s b := by
  unfold byRisk
  rw [cmean_eq_cls, cmean_eq_cls]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x b) (C.prob_pos x).le) (clsW_pos _ b s).le

theorem prefers_of_le (h : ∀ s b, v s b ≤ w s b) : PrefersP C (byRisk N m w) (byRisk N m v) :=
  PrefersP.of_forall fun _ _ hφ => sum_le_sum fun s _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 (byRisk_mono h s b)) (C.weight_pos s b).le

end Profiles

section Order

variable {W : World} {C : Contract W} (N : Risks C) (m : C.Law → W.Being → N.R → Prop)

noncomputable def welfareBy (l : C.Law) : C.State → W.Being → ℝ := byRisk N (m l) (C.welfare l)

noncomputable def sufferingBy (l : C.Law) : C.State → W.Being → ℝ := byRisk N (m l) (negS C l)

def leftBy : Set C.Law := {l | l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorP C (welfareBy N m l') (welfareBy N m l)}

def testsBy (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ) : Fin 4 → C.Law → Prop :=
  ![fun l => ∀ l' ∈ S, SuperiorP C (sufferingBy N m l') (sufferingBy N m l) → AsGood C (welfareBy N m l) (welfareBy N m l'),
    StruckLift.FreedomTestS C compt,
    fun l => EqualRightsAmong C (AlikeReading.AlikeAtO (fun k s c => (AlikeReading.obsE C k s c, AlikeReading.obsJ C (byRisk N (m k)) k s c)) l) l,
    Floor C t]

def orderBy (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law := undom (List.ofFn (testsBy N m (leftBy N m) compt t)) (leftBy N m)

variable {N m} {cap : W.Being → Prop}

theorem leftBy_of_fixed (h : ∀ l b r, m l b r ↔ cap b) : leftBy N m = JG C cap := by
  have e : ∀ l, welfareBy N m l = C.apgProfile cap (C.welfare l) := fun l => byRisk_of_fixed (h l)
  unfold leftBy
  simp only [e]
  rfl

theorem orderBy_of_fixed (h : ∀ l b r, m l b r ↔ cap b) (hfin : ∀ l ∈ JG C cap, ∀ l' ∈ JG C cap, ∃ S : Finset W.Being, ∀ s, ∀ b ∉ S, C.welfare l s b = C.welfare l' s b)
    (compt : C.State → W.Being → Prop) (t : ℝ) : orderBy N m compt t = orderGS C cap compt t := by
  have e : ∀ l, byRisk N (m l) = C.apgProfile cap := fun l => funext fun _ => byRisk_of_fixed (h l)
  unfold orderBy
  rw [leftBy_of_fixed h]
  refine undom_congr fun i l hl => ?_
  unfold testsBy welfareBy sufferingBy
  simp only [e]
  fin_cases i
  · exact sufferingAt_iff hfin hl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

end Order

section Page

variable {W : World} {L Θ : Type*} (M : Family W L Θ) (A : Set Θ) (N : ∀ θ, Risks (M.C θ)) (m : ∀ θ, (M.C θ).Law → W.Being → (N θ).R → Prop)

def pageLeft : Set L := {l | l ∈ M.F ∧ ∀ l' ∈ M.F, ¬ Family.Beats (M := M) A (fun θ k => welfareBy (N θ) (m θ) (M.law θ k)) l' l}

def pageTests (compt : ∀ θ, (M.C θ).State → W.Being → Prop) (t : ℝ) (θ : Θ) : Fin 4 → L → Prop :=
  ![fun l => testsBy (N θ) (m θ) (M.law θ '' pageLeft M A N m) (compt θ) t 0 (M.law θ l), fun l => testsBy (N θ) (m θ) (M.law θ '' pageLeft M A N m) (compt θ) t 1 (M.law θ l),
    fun l => testsBy (N θ) (m θ) (M.law θ '' pageLeft M A N m) (compt θ) t 2 (M.law θ l), M.FloorAll A t]

def pageOrder (compt : ∀ θ, (M.C θ).State → W.Being → Prop) (t : ℝ) : Set L :=
  keptOnEach (fun θ => List.ofFn (pageTests M A N m compt t θ)) A (pageLeft M A N m)

variable {M A N m}

theorem pageOrder_nonempty {compt : ∀ θ, (M.C θ).State → W.Being → Prop} {t : ℝ} (hF : M.F.Finite) (hne : M.F.Nonempty) (hA : A.Nonempty) :
    (pageOrder M A N m compt t).Nonempty :=
  keptOnEach_nonempty (hF.subset fun _ h => h.1) (Family.exists_unbeaten hF hne) hA

theorem pageOrder_of_fixed {cap : W.Being → Prop} (h : ∀ θ l b r, m θ l b r ↔ cap b) (compt : ∀ θ, (M.C θ).State → W.Being → Prop) (t : ℝ) :
    pageOrder M A N m compt t = printedOrder M A cap compt t := by
  have e : ∀ θ l, byRisk (N θ) (m θ l) = (M.C θ).apgProfile cap := fun θ l => funext fun _ => byRisk_of_fixed (h θ l)
  have e2 : pageLeft M A N m = M.J A cap := by
    unfold pageLeft welfareBy
    simp only [e]
    rfl
  unfold pageOrder printedOrder pageTests testsAt
  rw [e2]
  unfold testsBy welfareBy sufferingBy
  simp only [e]
  rfl

end Page

namespace Example

open Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

abbrev St : Type := Fin 3 × Bool × Bool

def w (l : Fin 6) (s : St) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = 4 then (if s.2.2 then 3 else 1) else if l = 5 then (if s.2.1 = s.2.2 then 1 else 3) else if l = 1 then 3 else if l = 2 then 1 else (if l = 3 then 1 else 0) + (if s.2.1 then 4 else 0) + if s.2.2 then 4 else 0) else 0

theorem somebody : ∀ i : Fin 3, badE i (if i = 0 then 0 else 1) ∧ ¬ badE i (if i = 0 then 1 else 0) := by decide

noncomputable abbrev c : Contract world :=
  Assemble.assemble (Fin 6) Set.univ
    { State := St, states := Finset.univ, bad := fun s => badE s.1
      some_bad := fun s => ⟨if s.1 = 0 then 0 else 1, (somebody s.1).1⟩
      some_good := fun s => ⟨if s.1 = 0 then 1 else 0, trivial, (somebody s.1).2⟩
      bad_possible := fun b _ => by
        have h : (∃ i, badE i b) ∧ ∃ i, ¬ badE i b := by fin_cases b <;> decide
        exact ⟨h.1.imp' (fun i => (i, true, true)) fun _ h => h, h.2.imp' (fun i => (i, true, true)) fun _ h => h⟩
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.table w fun _ _ _ h => absurd trivial h)

theorem conduct_iff {s s' : St} : c.conduct s = c.conduct s' ↔ s.1 = s'.1 := by
  constructor
  · intro h
    have h' : ∀ a : Fin 5, badE s.1 a ↔ badE s'.1 a := fun a => bad_iff_of_conduct (C := c) h a
    revert h'
    generalize s.1 = i
    generalize s'.1 = j
    revert i j
    decide
  · exact fun h => conduct_eq_of_bad (C := c) fun a => by
      show badE s.1 a ↔ badE s'.1 a
      rw [h]

def coins : Risks c where
  R := Bool
  O := Bool
  out r s := if r then s.2.2 else s.2.1
  told s s' h1 h2 := by
    have := h2 true
    have h3 := h2 false
    simp only [ite_true, Bool.false_eq_true, ite_false] at this h3
    exact Prod.ext (conduct_iff.1 h1) (Prod.ext h3 this)

def first (_ : world.Being) (r : coins.R) : Prop := r = false

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (v : St → Fin 5 → ℝ) : valueP c T φ v = ∑ s : St, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem sure {l : Fin 6} (h : l = 1 ∨ l = 2) (m : world.Being → coins.R → Prop) : byRisk coins m (w l) = w l := by
  funext s b
  refine conduct_kept (C := c) (fun s s' _ => ?_) s
  rcases h with rfl | rfl <;> simp [w]

theorem mixed_eq (s : St) (b : Fin 5) : byRisk coins first (w 0) s b = if b = 0 then (if s.2.2 then 6 else 2) else 0 := by
  have e : ∀ s', key coins first b s' = key coins first b s ↔ s'.1 = s.1 ∧ s'.2.2 = s.2.2 := fun s' => by
    rw [cell_iff, conduct_iff]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h r hr => ?_⟩
    · simpa [coins] using h true (by simp [first])
    · have : r = true := by
        rcases r with _ | _
        · exact absurd rfl hr
        · rfl
      subst this
      simpa [coins] using h
  unfold byRisk cmean
  simp only [e, one_mul, sum_filter]
  obtain ⟨i, x, y⟩ := s
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, w]
  fin_cases i <;> cases x <;> cases y <;> by_cases hb : b = 0 <;> simp [hb] <;> norm_num

theorem all_eq (s : St) (b : Fin 5) : c.apgProfile (fun _ => True) (w 0) s b = if b = 0 then 4 else 0 := by
  have e : ∀ s' : c.State, c.conduct s' = c.conduct s ↔ s'.1 = s.1 := fun s' => conduct_iff
  unfold apgProfile conductPart
  simp only [e, one_mul, sum_filter, ite_true]
  obtain ⟨i, x, y⟩ := s
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, w]
  fin_cases i <;> by_cases hb : b = 0 <;> simp [hb] <;> norm_num

theorem superior_of_lt {u v : St → Fin 5 → ℝ} (h1 : ∀ s b, v s b ≤ u s b) (h2 : ∀ s, v s 0 < u s 0) : SuperiorP c u v := by
  refine ⟨PrefersP.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [value_eq, value_eq]
    exact sum_le_sum fun s _ => sum_le_sum fun b _ => hφ.1 (h1 s b)
  · rw [value_eq, value_eq]
    exact sum_lt_sum (fun s _ => sum_le_sum fun b _ => h1 s b) ⟨(0, true, true), mem_univ _, sum_lt_sum (fun b _ => h1 _ b) ⟨0, mem_univ _, h2 _⟩⟩

theorem mixed_is_neither :
    (SuperiorP c (c.apgProfile (fun _ => True) (w 0)) (c.apgProfile (fun _ => True) (w 1)) ∧ ¬ PrefersP c (byRisk coins first (w 0)) (byRisk coins first (w 1))) ∧
      (¬ PrefersP c (w 0) (w 2) ∧ SuperiorP c (byRisk coins first (w 0)) (byRisk coins first (w 2))) := by
  have e1 : c.apgProfile (fun _ => True) (w 1) = w 1 := (byRisk_of_fixed (N := coins) (m := fun _ _ => True) fun _ _ => Iff.rfl).symm.trans (sure (Or.inl rfl) _)
  refine ⟨⟨?_, fun h => ?_⟩, fun h => ?_, ?_⟩
  · rw [e1]
    refine superior_of_lt (fun s b => ?_) fun s => ?_
    · rw [all_eq]; by_cases hb : b = 0 <;> simp [w, hb]; norm_num
    · rw [all_eq]; simp [w]; norm_num
  · rw [sure (Or.inl rfl)] at h
    obtain ⟨T, hT⟩ := h.exists
    have := hT _ (chooser_min 3)
    rw [value_eq, value_eq] at this
    simp only [mixed_eq, w, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five, Fintype.sum_bool] at this
    norm_num at this
  · obtain ⟨T, hT⟩ := h.exists
    have := hT _ (chooser_min 1)
    rw [value_eq, value_eq] at this
    simp only [w, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five, Fintype.sum_bool] at this
    norm_num at this
  · rw [sure (Or.inr rfl)]
    refine superior_of_lt (fun s b => ?_) fun s => ?_
    · rw [mixed_eq]; by_cases hb : b = 0 <;> simp [w, hb]; split_ifs <;> norm_num
    · rw [mixed_eq]; simp [w]; split_ifs <;> norm_num

theorem coin_half (r o : Bool) (s : St) : coins.chanceOf r o s = 1 / 2 := by
  classical
  have e : ∀ s' : c.State, c.conduct s' = c.conduct s ↔ s'.1 = s.1 := fun s' => conduct_iff
  have h1 : (∑ z : c.State with c.conduct z = c.conduct s ∧ coins.out r z = o, c.prob z) =
      ∑ z : St, if z.1 = s.1 ∧ (if r = true then z.2.2 else z.2.1) = o then (1 : ℝ) else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun a _ => if_congr (and_congr (e a) Iff.rfl) rfl rfl
  have h2 : (∑ z : c.State with c.conduct z = c.conduct s, c.prob z) = ∑ z : St, if z.1 = s.1 then (1 : ℝ) else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun a _ => if_congr (e a) rfl rfl
  unfold Risks.chanceOf
  refine (congrArg₂ (· / ·) (Eq.trans (by congr!) h1) (Eq.trans (by congr!) h2)).trans ?_
  obtain ⟨i, x, y⟩ := s
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  cases r <;> cases o <;> fin_cases i <;> simp <;> norm_num

theorem coins_from_nature (r : coins.R) : coins.FromNature r := fun o s s' => (coin_half r o s).trans (coin_half r o s').symm

theorem coins_proper (m : world.Being → coins.R → Prop) : Proper coins m := fun _ r _ => coins_from_nature r

theorem four_kept : byRisk coins first (w 4) = w 4 := by
  funext s b
  refine unmarked_kept (C := c) (fun s s' _ h => ?_) s
  have h2 : s.2.2 = s'.2.2 := by simpa [coins] using h true (by simp [first])
  simp [w, h2]

theorem five_mixed (s : St) (b : Fin 5) : byRisk coins first (w 5) s b = if b = 0 then 2 else 0 := by
  have e : ∀ s', key coins first b s' = key coins first b s ↔ s'.1 = s.1 ∧ s'.2.2 = s.2.2 := fun s' => by
    rw [cell_iff, conduct_iff]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h r hr => ?_⟩
    · simpa [coins] using h true (by simp [first])
    · have : r = true := by
        rcases r with _ | _
        · exact absurd rfl hr
        · rfl
      subst this
      simpa [coins] using h
  unfold byRisk cmean
  simp only [e, one_mul, sum_filter]
  obtain ⟨i, x, y⟩ := s
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, w]
  fin_cases i <;> cases x <;> cases y <;> by_cases hb : b = 0 <;> simp [hb] <;> norm_num

theorem both_two {l : Fin 6} (hl : l = 4 ∨ l = 5) (s : St) (b : Fin 5) : c.conductPart (w l) s b = if b = 0 then 2 else 0 := by
  have e : ∀ s' : c.State, c.conduct s' = c.conduct s ↔ s'.1 = s.1 := fun s' => conduct_iff
  unfold conductPart
  simp only [e, one_mul, sum_filter]
  obtain ⟨i, x, y⟩ := s
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, w]
  rcases hl with rfl | rfl <;> fin_cases i <;> by_cases hb : b = 0 <;> simp [hb] <;> norm_num

theorem every_cap_not_mixed : (∀ cap : world.Being → Prop, AsGood c (c.apgProfile cap (w 4)) (c.apgProfile cap (w 5))) ∧
    SuperiorP c (byRisk coins first (w 5)) (byRisk coins first (w 4)) := by
  constructor
  · intro cap
    have h : ∀ T φ, valueP c T φ (c.apgProfile cap (w 4)) = valueP c T φ (c.apgProfile cap (w 5)) := fun T φ => by
      by_cases h0 : cap 0
      · congr 1
        funext s b
        unfold apgProfile
        rw [both_two (Or.inl rfl), both_two (Or.inr rfl)]
        by_cases hb : b = 0
        · subst hb; simp [h0]
        · simp [w, hb]
      · have k : ∀ l : Fin 6, l = 4 ∨ l = 5 → c.apgProfile cap (w l) = w l := fun l hl => by
          funext s b
          unfold apgProfile
          rw [both_two hl]
          by_cases hb : b = 0
          · subst hb; simp [h0]
          · simp [w, hb]
        rw [k 4 (Or.inl rfl), k 5 (Or.inr rfl), value_eq, value_eq]
        simp [w, Fintype.sum_prod_type, Fin.sum_univ_five]
        ring
    exact ⟨PrefersP.of_forall fun T φ _ => (h T φ).ge, PrefersP.of_forall fun T φ _ => (h T φ).le⟩
  · have h2 : ∀ φ : ℝ → ℝ, Chooser φ → φ 1 + φ 3 ≤ 2 * φ 2 := fun φ hφ => by
      have := hφ.2.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (3 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      norm_num at this
      linarith
    refine ⟨PrefersP.of_forall fun T φ hφ => ?_, _, chooser_min 2, Eventually.of_forall fun T => ?_⟩
    · rw [four_kept, value_eq, value_eq]
      simp only [five_mixed, w, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five, Fintype.sum_bool]
      simp
      linarith [h2 φ hφ]
    · rw [four_kept, value_eq, value_eq]
      simp only [five_mixed, w, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five, Fintype.sum_bool]
      norm_num

theorem more_everywhere_not_preferred :
    (∀ s b, c.welfare 0 s b ≤ c.welfare 3 s b) ∧ (∀ s, c.welfare 0 s 0 < c.welfare 3 s 0) ∧
      ¬ PrefersP c (welfareBy coins (fun l _ _ => l = 0) 3) (welfareBy coins (fun l _ _ => l = 0) 0) := by
  refine ⟨fun s b => ?_, fun s => ?_, fun h => ?_⟩
  · show w 0 s b ≤ w 3 s b
    unfold w; split_ifs <;> simp_all
  · show w 0 s 0 < w 3 s 0
    simp [w]
  · have e3 : welfareBy coins (fun l _ _ => l = 0) 3 = w 3 := byRisk_of_none fun _ _ h => absurd (show (3 : Fin 6) = 0 from h) (by decide)
    have e0 : welfareBy coins (fun l _ _ => l = 0) 0 = c.apgProfile (fun _ => True) (w 0) := byRisk_of_fixed fun _ _ => by simp
    rw [e3, e0] at h
    obtain ⟨T, hT⟩ := h.exists
    have := hT _ (chooser_min 4)
    rw [value_eq, value_eq] at this
    simp only [all_eq, w, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_five, Fintype.sum_bool] at this
    norm_num at this

end Example

end Lex.OwnRiskByRisk
