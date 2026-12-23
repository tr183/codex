import Lex.FiniteLots
import Lex.SmallTable

namespace Lex.ThirdHarmed

open Finset Contract FiniteLots

variable {W : World} {C : Contract W} {p x y z g l e : ℝ} {m n : C.Law}

theorem capped_moves (hx1 : y - l ≤ x) (hx2 : z - e ≤ x) (hl : 0 ≤ l) (he : 0 ≤ e) (hg : g ≤ l + e) (c : ℝ) :
    min (x + g) c + min (y - l) c + min (z - e) c ≤ min x c + min y c + min z c := by
  rcases le_total c x with hc | hc
  · rw [min_eq_right hc]
    linarith [min_le_right (x + g) c, min_le_min_right c (by linarith : y - l ≤ y), min_le_min_right c (by linarith : z - e ≤ z)]
  · rw [min_eq_left hc, min_eq_left (hx1.trans hc), min_eq_left (hx2.trans hc)]
    have a1 := min_le_left (x + g) c; have a2 := min_le_right (x + g) c
    rcases min_cases y c with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases min_cases z c with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith

theorem ban_superior (hp : 0 < p) (hx1 : y - l ≤ x) (hx2 : z - e ≤ x) (hl : 0 ≤ l) (he : 0 ≤ e) (hg : g < l + e)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, p, p] ![x, y, z] ![x + g, y - l, z - e]) : C.Superior m n := by
  refine (superior_iff H).2 (sup_iff_caps.2 ⟨fun c => ?_, max (x + g) (max x (max y z)), ?_⟩) <;>
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.head_cons]
  · nlinarith [mul_le_mul_of_nonneg_left (capped_moves hx1 hx2 hl he hg.le c) hp.le]
  · have b0 : x + g ≤ max (x + g) (max x (max y z)) := le_max_left _ _
    have b1 : x ≤ max (x + g) (max x (max y z)) := (le_max_left _ _).trans (le_max_right _ _)
    have b2 : y ≤ max (x + g) (max x (max y z)) := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have b3 : z ≤ max (x + g) (max x (max y z)) := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [min_eq_left b0, min_eq_left b1, min_eq_left b2, min_eq_left b3, min_eq_left (by linarith), min_eq_left (by linarith)]
    nlinarith

theorem ban_superior_no_gain (hp : 0 < p) (hx1 : y - l ≤ x) (hl : 0 ≤ l) (he : 0 < e) (hg : g ≤ l)
    (H : OnLots C (C.welfare m) (C.welfare n) univ ![p, p, p] ![x, y, z] ![x + g, y - l, z - e]) : C.Superior m n := by
  have key : ∀ c, min (x + g) c + min (y - l) c ≤ min x c + min y c := by
    intro c
    have := capped_moves (z := x) (e := 0) hx1 (by linarith) hl le_rfl (by linarith) c
    rw [sub_zero] at this; linarith
  refine (superior_iff H).2 (sup_iff_caps.2 ⟨fun c => ?_, z, ?_⟩) <;>
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.head_cons]
  · nlinarith [mul_le_mul_of_nonneg_left (key c) hp.le,
      mul_le_mul_of_nonneg_left (min_le_min_right c (by linarith : z - e ≤ z)) hp.le]
  · rw [min_self, min_eq_left (by linarith : z - e ≤ z)]
    nlinarith [mul_le_mul_of_nonneg_left (key z) hp.le]

theorem return_superior {ι : Type*} [Fintype ι] [DecidableEq ι] {c u v d : ι → ℝ} (hc : ∀ s, 0 < c s) (hd : ∀ s, 0 ≤ d s)
    (hle : ∀ s, v s ≤ u s - d s) (hlt : ∃ s, 0 < d s ∧ v s < u s - d s)
    (H : OnLots C (C.welfare m) (C.welfare n) (univ : Finset (ι × Bool)) (fun i => c i.1)
      (fun i => if i.2 then v i.1 + d i.1 else u i.1 - d i.1) (fun i => if i.2 then v i.1 else u i.1)) :
    C.Superior m n := by
  have es : ∀ (k : ℝ) (f g : ι → ℝ), ∑ i : ι × Bool, c i.1 * min (if i.2 then f i.1 else g i.1) k =
      ∑ s, c s * (min (f s) k + min (g s) k) := by
    intro k f g; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => by rw [Fintype.sum_bool]; simp; ring
  have key : ∀ k s, min (v s) k + min (u s) k ≤ min (v s + d s) k + min (u s - d s) k := by
    intro k s
    have := capped_moves (x := u s - d s) (g := d s) (y := v s + d s) (l := d s) (z := v s) (e := 0)
      (by linarith [hle s]) (by linarith [hle s]) (hd s) le_rfl (by linarith) k
    rw [sub_add_cancel, add_sub_cancel_right, sub_zero] at this
    linarith
  obtain ⟨s₀, h1, h2⟩ := hlt
  refine (superior_iff H).2 (sup_iff_caps.2 ⟨fun k => ?_, min (v s₀ + d s₀) (u s₀ - d s₀), ?_⟩)
  · rw [es k (fun s => v s + d s) (fun s => u s - d s), es k v u]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (key k s) (hc s).le
  · rw [es _ (fun s => v s + d s) (fun s => u s - d s), es _ v u]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (key _ s) (hc s).le)
      ⟨s₀, mem_univ _, mul_lt_mul_of_pos_left ?_ (hc s₀)⟩
    have h3 : v s₀ < min (v s₀ + d s₀) (u s₀ - d s₀) := lt_min (by linarith) h2
    rw [min_eq_right (min_le_left (v s₀ + d s₀) (u s₀ - d s₀)), min_eq_right (min_le_right (v s₀ + d s₀) (u s₀ - d s₀)),
      min_eq_left h3.le]
    linarith [min_le_right (u s₀) (min (v s₀ + d s₀) (u s₀ - d s₀))]

namespace Example

open Checks.TwoOffices (world)

noncomputable def tab (f : Bool → Fin 3 → ℝ) (r : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then f r 0 else if b = 1 then f r 1 else if b = 2 then f r 2 else 1

theorem lots (f : Bool → Fin 3 → ℝ) (r r' : Bool) : OnLots (SmallTable.mk (tab f)) ((SmallTable.mk (tab f)).welfare r)
    ((SmallTable.mk (tab f)).welfare r') univ (fun _ => 1) (f r) (f r') := by
  have key : ∀ r, ∀ n φ, valueP (SmallTable.mk (tab f)) n φ ((SmallTable.mk (tab f)).welfare r) =
      3 * ∑ i, 1 * φ (f r i) + 6 * φ 1 := by
    intro r n φ
    have h : valueP (SmallTable.mk (tab f)) n φ (tab f r) = _ := SmallTable.valueP_eq n φ (tab f r)
    refine h.trans ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    simp [tab]; ring
  exact ⟨fun _ => 3, fun _ φ => 6 * φ 1, Filter.Eventually.of_forall fun n => ⟨by norm_num, fun φ => ⟨key r n φ, key r' n φ⟩⟩⟩

theorem both {f : Bool → Fin 3 → ℝ} (h1 : ¬ Sup univ (fun _ => 1) (f true) (f false))
    (h2 : ¬ Sup univ (fun _ => 1) (f false) (f true)) (r : Bool) : (SmallTable.mk (tab f)).Justified r := by
  refine ⟨Set.mem_univ _, fun r' _ h => ?_⟩
  have h' := (superior_iff (lots f r' r)).1 h
  cases r <;> cases r'
  · exact not_sup_self h'
  · exact h1 h'
  · exact h2 h'
  · exact not_sup_self h'

noncomputable def sale (r : Bool) : Fin 3 → ℝ := if r then ![2, 7, 35 / 4] else ![0, 9, 9]

theorem seller_lower (r : Bool) : (SmallTable.mk (tab sale)).Justified r := by
  refine both (fun h => ?_) (fun h => ?_) r
  · have := h.1.mean; norm_num [sale, Fin.sum_univ_three] at this
  · have := weak_iff_caps.1 h.1 2; norm_num [sale, Fin.sum_univ_three, min_def] at this

noncomputable def reg (r : Bool) : Fin 3 → ℝ := if r then ![3 / 2, 2, 3] else ![0, 4, 3]

theorem unequal_effects : reg true 0 + reg true 1 < reg false 0 + reg false 1 ∧
    ∀ r, (SmallTable.mk (tab reg)).Justified r := by
  refine ⟨by norm_num [reg], both (fun h => ?_) (fun h => ?_)⟩
  · have := h.1.mean; norm_num [reg, Fin.sum_univ_three] at this
  · have := weak_iff_caps.1 h.1 (3 / 2); norm_num [reg, Fin.sum_univ_three, min_def] at this

end Example

end Lex.ThirdHarmed
