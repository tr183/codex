import Lex.FiniteLots

namespace Lex.AbuseDepth

open Finset FiniteLots

variable {ι κ : Type*} {P : Finset ι} {Q : Finset κ} {w x y : ι → ℝ} {v x' y' : κ → ℝ} {q : ℝ}

def spare (P : Finset ι) (w x y : ι → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ i ∈ P, w i * φ (y i) - ∑ i ∈ P, w i * φ (x i)

def harm (Q : Finset κ) (v x' y' : κ → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ j ∈ Q, v j * φ (x' j) - ∑ j ∈ Q, v j * φ (y' j)

def weights (q : ℝ) (w : ι → ℝ) (v : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun i => (1 - q) * w i) fun j => q * v j

theorem sum_weights (φ : ℝ → ℝ) : ∑ i ∈ P.disjSum Q, weights q w v i * φ (Sum.elim x x' i) =
    (1 - q) * ∑ i ∈ P, w i * φ (x i) + q * ∑ j ∈ Q, v j * φ (x' j) := by
  rw [sum_disjSum, mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun i _ => by simp only [weights, Sum.elim_inl, Sum.elim_inr]; ring

def Without (P : Finset ι) (Q : Finset κ) (q : ℝ) (w x y : ι → ℝ) (v x' y' : κ → ℝ) : Prop :=
  Weak (P.disjSum Q) (weights q w v) (Sum.elim x x') (Sum.elim y y')

def WithoutSup (P : Finset ι) (Q : Finset κ) (q : ℝ) (w x y : ι → ℝ) (v x' y' : κ → ℝ) : Prop :=
  Sup (P.disjSum Q) (weights q w v) (Sum.elim x x') (Sum.elim y y')
def WithSup (P : Finset ι) (Q : Finset κ) (q : ℝ) (w x y : ι → ℝ) (v x' y' : κ → ℝ) : Prop :=
  Sup (P.disjSum Q) (weights q w v) (Sum.elim y y') (Sum.elim x x')

theorem le_iff (φ : ℝ → ℝ) : ∑ i ∈ P.disjSum Q, weights q w v i * φ (Sum.elim y y' i) ≤ ∑ i ∈ P.disjSum Q, weights q w v i * φ (Sum.elim x x' i) ↔
    (1 - q) * spare P w x y φ ≤ q * harm Q v x' y' φ := by
  rw [sum_weights, sum_weights, spare, harm]
  constructor <;> intro h <;> linarith

theorem lt_iff (φ : ℝ → ℝ) : ∑ i ∈ P.disjSum Q, weights q w v i * φ (Sum.elim y y' i) < ∑ i ∈ P.disjSum Q, weights q w v i * φ (Sum.elim x x' i) ↔
    (1 - q) * spare P w x y φ < q * harm Q v x' y' φ := by
  rw [sum_weights, sum_weights, spare, harm]
  constructor <;> intro h <;> linarith

theorem without_caps : Without P Q q w x y v x' y' ↔ ∀ c, (1 - q) * spare P w x y (min · c) ≤ q * harm Q v x' y' (min · c) := by
  unfold Without
  rw [weak_iff_caps]
  exact forall_congr' fun c => le_iff (min · c)

theorem without_iff (h1 : q ≤ 1) (hA : ∀ c, 0 ≤ harm Q v x' y' (min · c)) (h0 : 0 ≤ q) :
    Without P Q q w x y v x' y' ↔
      ∀ c, 0 < spare P w x y (min · c) → spare P w x y (min · c) / (spare P w x y (min · c) + harm Q v x' y' (min · c)) ≤ q := by
  rw [without_caps]
  refine forall_congr' fun c => ?_
  constructor
  · intro h hs
    rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hs (hA c))]
    linarith
  · intro h
    rcases lt_or_ge 0 (spare P w x y (min · c)) with hs | hs
    · have := h hs
      rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hs (hA c))] at this
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hs).trans (mul_nonneg h0 (hA c))

theorem without_superior_iff : WithoutSup P Q q w x y v x' y' ↔ Without P Q q w x y v x' y' ∧
    ∃ c, (1 - q) * spare P w x y (min · c) < q * harm Q v x' y' (min · c) := by
  unfold WithoutSup
  rw [sup_iff_caps, ← weak_iff_caps]
  exact and_congr_right fun _ => exists_congr fun c => lt_iff (min · c)

theorem full_is_least (h : Without P Q q w x y v x' y') (hs : 0 < spare P w x y id) (hA : 0 ≤ harm Q v x' y' id) :
    spare P w x y id / (spare P w x y id + harm Q v x' y' id) ≤ q := by
  have := (le_iff id).1 (h id chooser_id)
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hs hA)]
  linarith

theorem tie_iff : (Without P Q q w x y v x' y' ∧ ¬ WithoutSup P Q q w x y v x' y') ↔
    ∀ c, (1 - q) * spare P w x y (min · c) = q * harm Q v x' y' (min · c) := by
  rw [without_superior_iff, without_caps]
  constructor
  · rintro ⟨h, hn⟩ c
    refine le_antisymm (h c) (not_lt.1 fun hl => hn ⟨h, c, hl⟩)
  · exact fun h => ⟨fun c => (h c).le, fun ⟨_, c, hl⟩ => hl.ne (h c)⟩

theorem tie_neither (h : ∀ c, (1 - q) * spare P w x y (min · c) = q * harm Q v x' y' (min · c)) :
    ¬ WithoutSup P Q q w x y v x' y' ∧ ¬ WithSup P Q q w x y v x' y' := by
  refine ⟨(tie_iff.2 h).2, ?_⟩
  unfold WithSup
  rw [sup_iff_caps]
  rintro ⟨-, c, hl⟩
  exact absurd hl (not_lt.2 ((le_iff (min · c)).2 (h c).le))

variable {a D H : ℝ} {vic : ι → Prop} {hit : κ → Prop} [DecidablePred vic] [DecidablePred hit] {l : ι → ℝ}

theorem harm_eq (φ : ℝ → ℝ) : harm Q v (fun _ => a) (fun j => a - if hit j then H else 0) φ =
    (φ a - φ (a - H)) * ∑ j ∈ Q, if hit j then v j else 0 := by
  rw [harm, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs; exacts [by ring, by simp]

theorem spare_le (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, 0 ≤ l i) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    spare P w (fun i => a - if vic i then D else 0) (fun i => a - l i) φ ≤ (φ a - φ (a - D)) * ∑ i ∈ P, if vic i then w i else 0 := by
  rw [spare, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h1 : w i * φ (a - l i) ≤ w i * φ a := mul_le_mul_of_nonneg_left (hφ (by linarith [hl i hi])) (hw i hi)
  split_ifs
  · linarith
  · simp only [sub_zero, mul_zero]; linarith

theorem smaller_loss (hD : 0 ≤ D) (hDH : D ≤ H) {φ : ℝ → ℝ} (hφ : Chooser φ) : H * (φ a - φ (a - D)) ≤ D * (φ a - φ (a - H)) := by
  rcases hD.eq_or_lt with h | h
  · rw [← h]; simp
  · have hH : 0 < H := h.trans_le hDH
    have hc := hφ.2.2 (Set.mem_univ (a - H)) (Set.mem_univ a) (div_nonneg hD hH.le) (sub_nonneg.2 ((div_le_one hH).2 hDH)) (by ring)
    simp only [smul_eq_mul] at hc
    have e : D / H * (a - H) + (1 - D / H) * a = a - D := by field_simp; ring
    rw [e] at hc
    have h2 := mul_le_mul_of_nonneg_left hc hH.le
    have e2 : H * (D / H * φ (a - H) + (1 - D / H) * φ a) = D * φ (a - H) + (H - D) * φ a := by field_simp
    rw [e2] at h2
    linarith

theorem deep_enough (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, 0 ≤ l i) (hD : 0 < D) (hDH : D ≤ H) (h1 : q ≤ 1)
    (b : (1 - q) * (D * ∑ i ∈ P, if vic i then w i else 0) ≤ q * (H * ∑ j ∈ Q, if hit j then v j else 0)) :
    Without P Q q w (fun i => a - if vic i then D else 0) (fun i => a - l i) v (fun _ => a) (fun j => a - if hit j then H else 0) := by
  intro φ hφ
  rw [le_iff, harm_eq]
  have hH : 0 < H := hD.trans_le hDH
  set V := ∑ i ∈ P, if vic i then w i else 0
  set U := ∑ j ∈ Q, if hit j then v j else 0
  have hV : 0 ≤ V := sum_nonneg fun i hi => by split_ifs; exacts [hw i hi, le_rfl]
  have hd : 0 ≤ φ a - φ (a - H) := sub_nonneg.2 (hφ.1 (by linarith))
  refine (mul_le_mul_of_nonneg_left (spare_le hw hl hφ.1) (by linarith)).trans ?_
  refine le_of_mul_le_mul_left ?_ hH
  calc H * ((1 - q) * ((φ a - φ (a - D)) * V)) = (1 - q) * V * (H * (φ a - φ (a - D))) := by ring
    _ ≤ (1 - q) * V * (D * (φ a - φ (a - H))) := mul_le_mul_of_nonneg_left (smaller_loss hD.le hDH hφ) (mul_nonneg (by linarith) hV)
    _ = (1 - q) * (D * V) * (φ a - φ (a - H)) := by ring
    _ ≤ q * (H * U) * (φ a - φ (a - H)) := mul_le_mul_of_nonneg_right b hd
    _ = H * (q * ((φ a - φ (a - H)) * U)) := by ring

theorem deep_iff (hw : ∀ i ∈ P, 0 ≤ w i) (hD : 0 < D) (hDH : D ≤ H) (h1 : q ≤ 1) :
    Without P Q q w (fun i => a - if vic i then D else 0) (fun _ => a - 0) v (fun _ => a) (fun j => a - if hit j then H else 0) ↔
      (1 - q) * (D * ∑ i ∈ P, if vic i then w i else 0) ≤ q * (H * ∑ j ∈ Q, if hit j then v j else 0) := by
  refine ⟨fun h => ?_, fun h => deep_enough (l := fun _ => 0) hw (fun _ _ => le_rfl) hD hDH h1 h⟩
  have h2 := (le_iff id).1 (h id chooser_id)
  rw [harm_eq] at h2
  have e : spare P w (fun i => a - if vic i then D else 0) (fun _ => a - 0) id = D * ∑ i ∈ P, if vic i then w i else 0 := by
    rw [spare, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by simp only [id]; split_ifs <;> ring
  rw [e] at h2
  have e2 : id a - id (a - H) = H := by simp
  rwa [e2] at h2

theorem shallow_never (hw : ∀ i ∈ P, 0 ≤ w i) (hl : ∀ i ∈ P, l i ≤ H) (hH : 0 ≤ H) (hHD : H < D) (h1 : q < 1) (some : ∃ i ∈ P, vic i ∧ 0 < w i) :
    ¬ Without P Q q w (fun i => a - if vic i then D else 0) (fun i => a - l i) v (fun _ => a) (fun j => a - if hit j then H else 0) := by
  intro h
  have h2 := (le_iff (min · (a - H))).1 (h _ (chooser_min _))
  rw [harm_eq] at h2
  have e : min a (a - H) - min (a - H) (a - H) = 0 := by rw [min_eq_right (by linarith), min_self, sub_self]
  rw [e, zero_mul, mul_zero] at h2
  have hs : 0 < spare P w (fun i => a - if vic i then D else 0) (fun i => a - l i) (min · (a - H)) := by
    rw [spare, ← sum_sub_distrib]
    obtain ⟨i₀, hi₀, hv, hwi⟩ := some
    have t : ∀ i ∈ P, w i * min (a - l i) (a - H) = w i * (a - H) := fun i hi => by rw [min_eq_right (by linarith [hl i hi])]
    refine sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · rw [t i hi]; exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi))
    · rw [t i₀ hi₀, ite_eq_left hv, min_eq_left (by linarith), ← mul_sub]
      exact mul_pos hwi (by linarith)
  exact absurd h2 (not_le.2 (mul_pos (by linarith) hs))

theorem in_contract {W : World} {C : Contract W} {lw lp : C.Law}
    (h : OnLots C (C.welfare lw) (C.welfare lp) (P.disjSum Q) (weights q w v) (Sum.elim x x') (Sum.elim y y')) :
    C.Superior lw lp ↔ WithoutSup P Q q w x y v x' y' := superior_iff h

theorem one_seventh (h1 : q ≤ 1) : Without univ univ q ![1 / 3, 2 / 3] (fun i : Fin 2 => 0 - if i = 0 then 3 else 0) (fun _ => 0 - 0) (fun _ : Unit => 1) (fun _ => 0)
    (fun j => 0 - if j = () then 6 else 0) ↔ 1 / 7 ≤ q := by
  rw [deep_iff (fun i _ => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) h1]
  simp
  constructor <;> intro h <;> linarith

theorem small_cost (h0 : 0 ≤ q) (h1 : q ≤ 1) : (Without univ univ q ![1, 1, 1] ![-1, 0, 0] ![0, -1 / 4, -1 / 4] (fun _ : Unit => 1) (fun _ => 0) (fun _ => -6 / 5) ↔ 15 / 34 ≤ q) ∧
    spare univ ![1, 1, 1] ![-1, 0, 0] ![0, -1 / 4, -1 / 4] id / (spare univ ![1, 1, 1] ![-1, 0, 0] ![0, -1 / 4, -1 / 4] id + harm univ (fun _ : Unit => 1) (fun _ => 0) (fun _ => -6 / 5) id) = 5 / 17 := by
  constructor
  · rw [without_caps]
    simp only [spare, harm, Fin.sum_univ_three, univ_unique, sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    constructor
    · intro h
      have := h (-1 / 4)
      norm_num at this
      linarith
    · intro h c
      rcases le_total c 0 with a1 | a1 <;> rcases le_total c (-1 / 4) with a2 | a2 <;> rcases le_total c (-1) with a3 | a3 <;> rcases le_total c (-6 / 5) with a4 | a4 <;>
        first
        | (exfalso; linarith)
        | (simp only [min_eq_left a1, min_eq_left a2, min_eq_left a3, min_eq_left a4, min_eq_right a1, min_eq_right a2, min_eq_right a3, min_eq_right a4]; nlinarith)
  · norm_num [spare, harm, Fin.sum_univ_three]

theorem both_left : ¬ WithoutSup univ univ (1 / 3) ![1, 1, 1] ![-1, 0, 0] ![0, -1 / 4, -1 / 4] (fun _ : Unit => 1) (fun _ => 0) (fun _ => -6 / 5) ∧
    ¬ WithSup univ univ (1 / 3) ![1, 1, 1] ![-1, 0, 0] ![0, -1 / 4, -1 / 4] (fun _ : Unit => 1) (fun _ => 0) (fun _ => -6 / 5) := by
  constructor
  · intro h
    have := (small_cost (q := 1 / 3) (by norm_num) (by norm_num)).1.1 h.1
    norm_num at this
  · intro h
    have h1 := h.1 id chooser_id
    rw [sum_weights, sum_weights] at h1
    norm_num [Fin.sum_univ_three] at h1

example : ¬ WithoutSup univ univ (1 / 2) (fun _ : Unit => (1 : ℝ)) (fun _ => -1) (fun _ => 0) (fun _ : Unit => 1) (fun _ => 0) (fun _ => -1) ∧
    ¬ WithSup univ univ (1 / 2) (fun _ : Unit => (1 : ℝ)) (fun _ => -1) (fun _ => 0) (fun _ : Unit => 1) (fun _ => 0) (fun _ => -1) :=
  tie_neither fun c => by simp only [spare, harm, univ_unique, sum_singleton]; ring

end Lex.AbuseDepth
