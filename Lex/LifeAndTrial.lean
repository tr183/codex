import Lex.OneHarm

namespace Lex.LifeAndTrial

open Finset Contract FiniteLots OneHarm

variable {a f D H q : ℝ}

theorem groups_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hD : 0 < D) (hH : 0 ≤ H) :
    Weak univ ![α, β] (fun i : Fin 2 => a - if i = 0 then D else 0) (fun i => a - if i = 1 then H else 0) ↔ D ≤ H ∧ α * D ≤ β * H := by
  refine (two_weak_iff (hitD := fun i : Fin 2 => i = 0) (hit := fun i : Fin 2 => i = 1) (w := ![α, β])
    (fun i _ => by fin_cases i; exacts [hα.le, hβ]) hH hD ⟨0, mem_univ _, hα, rfl⟩).trans ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Fin.isValue, one_ne_zero, zero_ne_one, ite_false, add_zero, zero_add]
  rw [mul_comm D, mul_comm H]

theorem groups_iff' {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hD : 0 ≤ D) (hH : 0 < H) :
    Weak univ ![α, β] (fun i : Fin 2 => a - if i = 1 then H else 0) (fun i => a - if i = 0 then D else 0) ↔ H ≤ D ∧ β * H ≤ α * D := by
  refine (two_weak_iff (hitD := fun i : Fin 2 => i = 1) (hit := fun i : Fin 2 => i = 0) (w := ![α, β])
    (fun i _ => by fin_cases i; exacts [hα, hβ.le]) hD hH ⟨1, mem_univ _, hβ, rfl⟩).trans ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Fin.isValue, one_ne_zero, zero_ne_one, ite_false, add_zero, zero_add]
  rw [mul_comm D, mul_comm H]

section Force

variable {na nh nd : ℝ}

def weights (q na nh nd : ℝ) : Fin 3 → ℝ := ![q * na, (1 - q) * nh, q * nd]

def forced (a f D : ℝ) (i : Fin 3) : ℝ := a - ![f, D, 0] i

def omitted (a H : ℝ) (i : Fin 3) : ℝ := a - if i = 2 then H else 0

variable (hq : 0 < q) (hq1 : q < 1) (hna : 0 < na) (hnh : 0 < nh) (hnd : 0 < nd) (hf : 0 ≤ f) (hD : 0 ≤ D)

include hq hq1 hna hnh hnd in
theorem weights_pos (i : Fin 3) : 0 < weights q na nh nd i := by
  fin_cases i
  · exact mul_pos hq hna
  · exact mul_pos (sub_pos.2 hq1) hnh
  · exact mul_pos hq hnd

include hq hq1 hna hnh hnd hf hD

theorem force_weak_iff (hH : 0 ≤ H) : Weak univ (weights q na nh nd) (forced a f D) (omitted a H) ↔
    (f ≤ H ∧ D ≤ H) ∧ q * na * f + (1 - q) * nh * D ≤ q * nd * H := by
  have hw := weights_pos hq hq1 hna hnh hnd
  have hl : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ (![f, D, 0] : Fin 3 → ℝ) i := fun i _ => by fin_cases i; exacts [hf, hD, le_rfl]
  refine (harms_weak_iff (hit := fun i : Fin 3 => i = 2) (fun i _ => (hw i).le) hH hl).trans ?_
  refine and_congr ⟨fun h => ⟨h 0 (mem_univ _) (hw 0), h 1 (mem_univ _) (hw 1)⟩, fun h i _ _ => ?_⟩ ?_
  · fin_cases i; exacts [h.1, h.2, hH]
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [weights]
    constructor <;> intro h <;> linarith

theorem force_sup_iff (hH : 0 ≤ H) (hf0 : 0 < f) (hD0 : 0 < D) : Sup univ (weights q na nh nd) (forced a f D) (omitted a H) ↔
    ((f ≤ H ∧ D ≤ H) ∧ q * na * f + (1 - q) * nh * D ≤ q * nd * H) ∧
      (q * na * f + (1 - q) * nh * D < q * nd * H ∨ f < H ∨ D < H) := by
  have hw := weights_pos hq hq1 hna hnh hnd
  have hl : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ (![f, D, 0] : Fin 3 → ℝ) i := fun i _ => by fin_cases i; exacts [hf, hD, le_rfl]
  have h0 := force_weak_iff (a := a) hq hq1 hna hnh hnd hf hD hH
  refine (harms_sup_iff (hit := fun i : Fin 3 => i = 2) (fun i _ => (hw i).le) hH hl).trans ?_
  rw [← h0]
  refine and_congr (harms_weak_iff (hit := fun i : Fin 3 => i = 2) (fun i _ => (hw i).le) hH hl).symm (or_congr ?_ ?_)
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [weights]
    constructor <;> intro h <;> linarith
  · constructor
    · rintro ⟨i, -, -, h1, h2⟩
      fin_cases i
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd h1 (lt_irrefl _)
    · rintro (h | h)
      · exact ⟨0, mem_univ _, hw 0, hf0, h⟩
      · exact ⟨1, mem_univ _, hw 1, hD0, h⟩

theorem omission_weak_iff : Weak univ (weights q na nh nd) (omitted a H) (forced a f D) ↔
    ∀ k ∈ ({0, f, D} : Set ℝ), q * nd * max (H - k) 0 ≤ q * na * max (f - k) 0 + (1 - q) * nh * max (D - k) 0 := by
  have hw := weights_pos hq hq1 hna hnh hnd
  rw [weak_iff_levels fun i _ => hw i]
  have key : ∀ k, 0 ≤ k → (∑ i, weights q na nh nd i * min (forced a f D i) (a - k) ≤ ∑ i, weights q na nh nd i * min (omitted a H i) (a - k) ↔
      q * nd * max (H - k) 0 ≤ q * na * max (f - k) 0 + (1 - q) * nh * max (D - k) 0) := fun k hk => by
    have e : ∀ x, min (a - x) (a - k) = a - k - max (x - k) 0 := fun x => by
      rcases le_total x k with h | h
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    unfold forced omitted
    simp only [e]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have z : max (0 - k) 0 = 0 := max_eq_right (by linarith)
    simp [weights, z, -zero_sub]
    constructor <;> intro h <;> linarith
  have hlev : ∀ i, forced a f D i = a - ![f, D, 0] i := fun _ => rfl
  constructor
  · rintro h k (rfl | rfl | rfl)
    · exact (key 0 le_rfl).1 (h 2 (mem_univ _))
    · exact (key _ hf).1 (h 0 (mem_univ _))
    · exact (key _ hD).1 (h 1 (mem_univ _))
  · intro h i _
    fin_cases i
    · exact (key _ hf).2 (h f (by simp))
    · exact (key _ hD).2 (h D (by simp))
    · exact (key 0 le_rfl).2 (h 0 (by simp))

end Force

theorem class_force_weak {κ : Type*} [Fintype κ] {c lev : κ → ℝ} {na nh nd : ℝ} (hc : ∀ k, 0 ≤ c k) (hq : 0 < q) (hq1 : q < 1) (hna : 0 < na) (hnh : 0 < nh) (hnd : 0 < nd)
    (hf : 0 ≤ f) (hD : 0 ≤ D) (hH : 0 ≤ H) (hfH : f ≤ H) (hDH : D ≤ H) (total : q * na * f + (1 - q) * nh * D ≤ q * nd * H) :
    Weak (univ : Finset (κ × Fin 3)) (fun i => c i.1 * weights q na nh nd i.2) (fun i => forced (lev i.1) f D i.2) fun i => omitted (lev i.1) H i.2 := by
  intro φ hφ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_le_sum fun k _ => ?_
  simp only [mul_assoc]
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left ((force_weak_iff hq hq1 hna hnh hnd hf hD hH).2 ⟨⟨hfH, hDH⟩, total⟩ φ hφ) (hc k)

example : Weak (univ : Finset (Bool × Fin 3)) (fun i => 1 / 2 * weights (3 / 4) 1 1 1 i.2) (fun i => forced (if i.1 then 5 else 9) 1 1 i.2)
    fun i => omitted (if i.1 then 5 else 9) 2 i.2 :=
  class_force_weak (c := fun _ => 1 / 2) (lev := fun k : Bool => if k then 5 else 9) (fun _ => by norm_num) (by norm_num) (by norm_num) one_pos one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem false_claims_weak_iff {δ b : ℝ} (hδ : δ < 1) (hb : 0 < b) (hf : 0 ≤ f) (hH : 0 ≤ H) :
    Weak univ ![1 - δ, b, 1] (fun i : Fin 3 => a - ![f, H, 0] i) (fun i => a - if i = 2 then H else 0) ↔ f ≤ H ∧ (1 - δ) * f + b * H ≤ H := by
  have h := force_weak_iff (a := a) (q := 1 / 2) (na := 2 * (1 - δ)) (nh := 2 * b) (nd := 2) (f := f) (D := H) (H := H) (by norm_num) (by norm_num)
    (by linarith) (by linarith) two_pos hf hH hH
  have e : weights (1 / 2) (2 * (1 - δ)) (2 * b) 2 = ![1 - δ, b, 1] := by
    funext i; fin_cases i <;> simp [weights]; ring
  rw [e] at h
  refine h.trans ⟨fun ⟨h1, h2⟩ => ⟨h1.1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, le_rfl⟩, by linarith⟩⟩

example : Weak univ ![1 - 1 / 2, 1 / 4, 1] (fun i : Fin 3 => a - ![3, 4, 0] i) (fun i => a - if i = 2 then 4 else 0) :=
  (false_claims_weak_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ Weak univ (weights (4 / 5) 1 1 1) (forced a 1 1) (omitted a 1) ∧
    Weak univ (weights (4 / 5) 1 1 1) (forced a 0 1) (omitted a 1) := by
  constructor
  · rw [force_weak_iff] <;> norm_num
  · rw [force_weak_iff] <;> norm_num

example : Weak univ (weights (3 / 5) 1 1 1) (omitted a 1) (forced a 1 1) ∧ ¬ Weak univ (weights (3 / 5) 1 1 1) (forced a 1 1) (omitted a 1) := by
  constructor
  · rw [omission_weak_iff (by norm_num) (by norm_num) one_pos one_pos one_pos (by norm_num) (by norm_num)]
    rintro k (rfl | rfl | rfl) <;> norm_num
  · rw [force_weak_iff] <;> norm_num

example : Sup univ (weights (3 / 4) 1 1 2) (forced a 1 1) (omitted a 3) := by rw [force_sup_iff] <;> norm_num

example : Weak univ (weights (1 / 2) 1 1 1) (omitted a 5) (forced a 5 6) := by
  rw [omission_weak_iff (by norm_num) (by norm_num) one_pos one_pos one_pos (by norm_num) (by norm_num)]
  rintro k (rfl | rfl | rfl) <;> norm_num

theorem loss_le {φ : ℝ → ℝ} (hφ : Chooser φ) {b d f H : ℝ} (hf : 0 ≤ f) (hfH : f ≤ H) (up : d - H ≤ b - f) :
    φ b - φ (b - f) ≤ φ d - φ (d - H) := by
  have h := ExchangeMoves.exchange_weak (P := (univ : Finset (Fin 2))) (w := fun _ => 1) (x := ![b - f, d - H + f]) (y := ![b, d - H])
    (fun _ _ => zero_le_one) (fun i _ j _ hg hl => by
      fin_cases i <;> fin_cases j <;> simp at hg hl ⊢ <;> first | exact ⟨by linarith, by linarith⟩ | (exfalso; linarith))
    (by simp [Fin.sum_univ_two]) φ hφ
  simp [Fin.sum_univ_two] at h
  have h2 : φ (d - H + f) ≤ φ d := hφ.1 (by linarith)
  linarith

theorem class_weak {κ : Type*} [Fintype κ] {w b d f H : κ → ℝ} (e : Equiv.Perm κ) (hw : ∀ k, 0 ≤ w k) (hwe : ∀ k, w (e k) = w k)
    (hf : ∀ k, 0 ≤ f k) (hfH : ∀ k, f (e k) ≤ H k) (up : ∀ k, d k - H k ≤ b (e k) - f (e k)) :
    Weak (univ : Finset (κ ⊕ κ)) (Sum.elim w w) (Sum.elim (fun k => b k - f k) d) (Sum.elim b fun k => d k - H k) := by
  intro φ hφ
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Equiv.sum_comp e fun k => w k * φ (b k), ← Equiv.sum_comp e fun k => w k * φ (b k - f k), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [hwe]
  have := mul_le_mul_of_nonneg_left (loss_le hφ (hf (e k)) (hfH k) (up k)) (hw k)
  linarith

example : Weak (univ : Finset (Bool ⊕ Bool)) (Sum.elim (fun _ => 1) fun _ => 1)
    (Sum.elim (fun k => (if k then 1 else 5) - 2) fun k => if k then 5 else 1)
    (Sum.elim (fun k => if k then 1 else 5) fun k => (if k then 5 else 1) - 3) :=
  class_weak (f := fun _ => 2) (H := fun _ => 3) (Equiv.swap true false) (fun _ => zero_le_one) (fun _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
    fun k => by cases k <;> simp <;> norm_num

section Retreat

variable {σ : Type*} {St : Finset σ} {p : σ → ℝ} {W F : σ → Prop} [DecidablePred W] [DecidablePred F] {c : ℝ}

noncomputable def withdrawn (a c : ℝ) (W : σ → Prop) [DecidablePred W] (i : σ × Bool) : ℝ := a - if i.2 = true ∧ W i.1 then c else 0

noncomputable def fought (a f : ℝ) (F : σ → Prop) [DecidablePred F] (i : σ × Bool) : ℝ := a - if i.2 = false ∧ F i.1 then f else 0

theorem mass_true (E : σ → Prop) [DecidablePred E] (b : Bool) :
    (∑ i ∈ St ×ˢ (univ : Finset Bool), if i.2 = b ∧ E i.1 then p i.1 else 0) = ∑ s ∈ St, if E s then p s else 0 := by
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  cases b <;> simp

variable (hp : ∀ s ∈ St, 0 < p s) (hF : ∀ s ∈ St, F s → W s)
include hp hF

theorem retreat_weak_iff (hc : 0 < c) (hf : 0 ≤ f) (some : ∃ s ∈ St, W s) :
    Weak (St ×ˢ univ) (fun i => p i.1) (withdrawn a c W) (fought a f F) ↔
      c * (∑ s ∈ St, if W s then p s else 0) ≤ f * ∑ s ∈ St, if F s then p s else 0 := by
  obtain ⟨s₀, hs, hW⟩ := some
  refine (two_weak_iff (hitD := fun i : σ × Bool => i.2 = true ∧ W i.1) (hit := fun i : σ × Bool => i.2 = false ∧ F i.1)
    (fun i hi => (hp _ (mem_product.1 hi).1).le) hf hc ⟨(s₀, true), mem_product.2 ⟨hs, mem_univ _⟩, hp _ hs, rfl, hW⟩).trans ?_
  rw [mass_true, mass_true]
  refine and_iff_right_of_imp fun h => ?_
  have hle : ∑ s ∈ St, (if F s then p s else 0) ≤ ∑ s ∈ St, if W s then p s else 0 := sum_le_sum fun s hs => by
    by_cases h1 : F s
    · rw [ite_eq_left h1, ite_eq_left (hF s hs h1)]
    · rw [ite_eq_right h1]; split_ifs; exacts [(hp s hs).le, le_rfl]
  have hpos : 0 < ∑ s ∈ St, if W s then p s else 0 :=
    sum_pos' (fun s hs => by split_ifs; exacts [(hp s hs).le, le_rfl]) ⟨s₀, hs, by rw [ite_eq_left hW]; exact hp _ hs⟩
  by_contra hn
  have h1 := mul_lt_mul_of_pos_right (not_le.1 hn) hpos
  have h2 := mul_le_mul_of_nonneg_left hle hf
  linarith

theorem stand_weak_iff (hc : 0 ≤ c) (hf : 0 < f) (some : ∃ s ∈ St, F s) :
    Weak (St ×ˢ univ) (fun i => p i.1) (fought a f F) (withdrawn a c W) ↔ f ≤ c := by
  obtain ⟨s₀, hs, h0⟩ := some
  refine (two_weak_iff (hitD := fun i : σ × Bool => i.2 = false ∧ F i.1) (hit := fun i : σ × Bool => i.2 = true ∧ W i.1)
    (fun i hi => (hp _ (mem_product.1 hi).1).le) hc hf ⟨(s₀, false), mem_product.2 ⟨hs, mem_univ _⟩, hp _ hs, rfl, h0⟩).trans ?_
  rw [mass_true, mass_true]
  refine and_iff_left_of_imp fun h => ?_
  have hle : ∑ s ∈ St, (if F s then p s else 0) ≤ ∑ s ∈ St, if W s then p s else 0 := sum_le_sum fun s hs => by
    by_cases h1 : F s
    · rw [ite_eq_left h1, ite_eq_left (hF s hs h1)]
    · rw [ite_eq_right h1]; split_ifs; exacts [(hp s hs).le, le_rfl]
  exact mul_le_mul h hle (sum_nonneg fun s hs => by split_ifs; exacts [(hp s hs).le, le_rfl]) hc

omit hF in

theorem stand_sup_of_none (hc : 0 < c) (none : ∀ s ∈ St, ¬ F s) (some : ∃ s ∈ St, W s) :
    Sup (St ×ˢ univ) (fun i => p i.1) (fought a f F) (withdrawn a c W) := by
  obtain ⟨s₀, hs, h0⟩ := some
  refine sup_of_le (fun i hi => (hp _ (mem_product.1 hi).1).le) (fun i hi => ?_) (j := (s₀, true)) (mem_product.2 ⟨hs, mem_univ _⟩) (hp _ hs) ?_
  · have e : ¬ (i.2 = false ∧ F i.1) := fun h => none _ (mem_product.1 hi).1 h.2
    unfold fought withdrawn
    rw [ite_eq_right e]
    split_ifs <;> linarith
  · have e : ¬ ((s₀, true).2 = false ∧ F (s₀, true).1) := fun h => none _ hs h.2
    have e2 : (s₀, true).2 = true ∧ W (s₀, true).1 := ⟨rfl, h0⟩
    unfold fought withdrawn
    rw [ite_eq_right e, ite_eq_left e2]
    linarith

end Retreat

example : Weak ((univ : Finset (Fin 3)) ×ˢ univ) (fun _ => 1 / 3) (withdrawn a 1 fun s : Fin 3 => s ≠ 2) (fought a 4 fun s : Fin 3 => s = 0) := by
  refine (retreat_weak_iff (p := fun _ => 1 / 3) (fun _ _ => by norm_num) (fun s _ h => by subst h; decide) one_pos (by norm_num) ⟨0, mem_univ _, by decide⟩).2 ?_
  simp [Fin.sum_univ_three]; norm_num

example : Weak ((univ : Finset (Fin 3)) ×ˢ univ) (fun _ => 1 / 3) (fought a 1 fun s : Fin 3 => s = 0) (withdrawn a 4 fun s : Fin 3 => s ≠ 2) ∧
    Sup ((univ : Finset (Fin 3)) ×ˢ univ) (fun _ => 1 / 3) (fought a 1 fun _ : Fin 3 => False) (withdrawn a 4 fun s : Fin 3 => s ≠ 2) :=
  ⟨(stand_weak_iff (p := fun _ => 1 / 3) (fun _ _ => by norm_num) (fun s _ h => by subst h; decide) (by norm_num) one_pos ⟨0, mem_univ _, rfl⟩).2 (by norm_num),
    stand_sup_of_none (p := fun _ => 1 / 3) (fun _ _ => by norm_num) (by norm_num) (fun _ _ => id) ⟨0, mem_univ _, by decide⟩⟩

theorem copy_right_weak_iff {r δ : ℝ} (hr : 0 < r) (hδ : δ < 1) (hH : 0 < H) :
    Weak univ ![1 - δ, r] (fun i : Fin 2 => a - if i = 0 then H else 0) (fun i => a - if i = 1 then H else 0) ↔ 1 - r ≤ δ := by
  rw [groups_iff (sub_pos.2 hδ) hr.le hH hH.le, and_iff_right le_rfl, mul_le_mul_iff_left₀ hH]
  constructor <;> intro h <;> linarith

theorem copy_absence_weak_iff {r δ : ℝ} (hr : 0 < r) (hδ : δ < 1) (hH : 0 < H) :
    Weak univ ![1 - δ, r] (fun i : Fin 2 => a - if i = 1 then H else 0) (fun i => a - if i = 0 then H else 0) ↔ δ ≤ 1 - r := by
  rw [groups_iff' (sub_pos.2 hδ).le hr hH.le hH, and_iff_right le_rfl, mul_le_mul_iff_left₀ hH]
  constructor <;> intro h <;> linarith

example : Weak univ ![1 - 3 / 4, 1 / 4] (fun i : Fin 2 => a - if i = 0 then 5 else 0) (fun i => a - if i = 1 then 5 else 0) ∧
    Weak univ ![1 - 1 / 2, 1 / 4] (fun i : Fin 2 => a - if i = 1 then 5 else 0) (fun i => a - if i = 0 then 5 else 0) :=
  ⟨(copy_right_weak_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), (copy_absence_weak_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

theorem sting_weak_iff {r S : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hS : 0 < S) (hH : 0 ≤ H) :
    Weak univ ![1, r] (fun i : Fin 2 => a - if i = 0 then S else 0) (fun i => a - if i = 1 then H else 0) ↔ S ≤ r * H := by
  rw [groups_iff one_pos hr hS hH]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨h.trans (mul_le_of_le_one_left hH hr1), by linarith⟩

example : Weak univ ![1, 1 / 3] (fun i : Fin 2 => a - if i = 0 then 2 else 0) (fun i => a - if i = 1 then 6 else 0) :=
  (sting_weak_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : Weak univ ![10, 4] (fun i : Fin 2 => a - if i = 0 then 2 else 0) (fun i => a - if i = 1 then 6 else 0) ∧
    ¬ Weak univ ![10, 1] (fun i : Fin 2 => a - if i = 0 then 2 else 0) (fun i => a - if i = 1 then 6 else 0) ∧
    ¬ Weak univ ![10, 1] (fun i : Fin 2 => a - if i = 1 then 6 else 0) (fun i => a - if i = 0 then 2 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [groups_iff] <;> norm_num
  · rw [groups_iff] <;> norm_num
  · rw [groups_iff'] <;> norm_num

example : Weak univ ![1, 2] (fun i : Fin 2 => a - if i = 0 then 4 else 0) (fun i => a - if i = 1 then 4 else 0) := by rw [groups_iff] <;> norm_num

section More

variable {ι : Type*} {P : Finset ι} {w x x' y : ι → ℝ}

theorem still_rejected (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, x' i ≤ x i) (hn : ¬ Sup P w x y) : ¬ Sup P w x' y := fun hs => hn
  ⟨fun φ hφ => (hs.1 φ hφ).trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (h i hi)) (hw i hi)), by
    obtain ⟨φ, hφ, hlt⟩ := hs.2
    exact ⟨φ, hφ, hlt.trans_le (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (h i hi)) (hw i hi))⟩⟩

theorem still_superior (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, x' i ≤ x i) (hs : Sup P w y x) : Sup P w y x' :=
  ⟨fun φ hφ => (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (h i hi)) (hw i hi)).trans (hs.1 φ hφ), by
    obtain ⟨φ, hφ, hlt⟩ := hs.2
    exact ⟨φ, hφ, (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (h i hi)) (hw i hi)).trans_lt hlt⟩⟩

theorem waiting_sup {st now later : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, later i ≤ now i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j)
    (spared : later j < now j) : Sup P w (fun i => st i - later i) fun i => st i - now i :=
  sup_of_le hw (fun i hi => by linarith [h i hi]) hj hwj (by linarith)

theorem not_weak_of_total (h : ∑ i ∈ P, w i * x i < ∑ i ∈ P, w i * y i) : ¬ Weak P w x y := fun hW => absurd hW.mean (not_le.2 h)

theorem kept_of_total {W : World} {C : Contract W} {lx ly : C.Law} (hon : OnLots C (C.welfare lx) (C.welfare ly) P w x y)
    (menu : C.feasible = {lx, ly}) (h : ∑ i ∈ P, w i * x i < ∑ i ∈ P, w i * y i) : C.Justified ly := by
  refine ⟨by rw [menu]; simp, fun l hl hs => ?_⟩
  rw [menu] at hl
  rcases hl with e | e
  · rw [e, superior_iff hon] at hs; exact not_weak_of_total h hs.1
  · rw [Set.mem_singleton_iff.1 e] at hs
    obtain ⟨-, φ, -, hlt⟩ := hs
    obtain ⟨T, hT⟩ := hlt.exists
    exact lt_irrefl _ hT

end More

def removalTab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![9, 9, 5, 5, 5] else ![12, 7, 5, 5, 5]) b

example : (SmallTable.mk removalTab).Justified false := by
  refine kept_of_total (C := SmallTable.mk removalTab) (lx := true) (ExchangeMoves.table_onLots removalTab true false) (by ext l; cases l <;> simp) ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_three]
  norm_num [removalTab]

example : Sup univ (fun _ : Fin 2 => 1) (fun i => ![10, 4] i - ![3, 0] i) fun i => ![10, 4] i - ![3, 6] i :=
  waiting_sup (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> simp) (mem_univ 1) one_pos (by simp)

example : Sup univ (fun _ : Fin 2 => 1) ![8, 5] ![10, 3] := by
  rw [sup_iff_levels fun _ _ => one_pos]
  refine ⟨fun j _ => ?_, 1, mem_univ _, ?_⟩
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num

example : Sup univ (fun _ : Fin 3 => 1) ![10, 9, 50] ![9, 9, 49] :=
  still_superior (x := ![9, 9, 50]) (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> simp; norm_num)
    (sup_of_le (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> simp; norm_num) (mem_univ 0) one_pos (by simp; norm_num))

example : ¬ Sup univ (fun _ : Fin 3 => 1) ![9, 9, 49] ![10, 9, 50] :=
  still_rejected (x := ![9, 9, 50]) (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> simp; norm_num) fun h => by
    have := h.1.mean
    simp [Fin.sum_univ_three] at this
    norm_num at this

theorem conviction_sup {ι : Type*} {P : Finset ι} {w l lev : ι → ℝ} {v : ℝ} {victim : ι → Prop} [DecidablePred victim] (hw : ∀ i ∈ P, 0 ≤ w i)
    (hH : 0 ≤ H) (hl : ∀ i ∈ P, 0 ≤ l i) (at_ : ∀ i ∈ P, victim i → lev i = v) (start : ∀ i ∈ P, 0 < l i → v ≤ lev i)
    (ends : ∀ i ∈ P, 0 < l i → v - H ≤ lev i - l i) (less : ∑ i ∈ P, w i * l i < H * ∑ i ∈ P, if victim i then w i else 0) :
    Sup P w (fun i => lev i - l i) fun i => lev i - if victim i then H else 0 :=
  from_levels_sup hw hH hl at_ (fun i hi h => ⟨start i hi h, ends i hi h⟩) less

example : Sup univ ![1, 6, 1] (fun i : Fin 3 => ![12, 11, 10] i - ![2, 1 / 2, 0] i) fun i => ![12, 11, 10] i - if i = 2 then 6 else 0 := by
  refine conviction_sup (v := 10) (fun i _ => by fin_cases i <;> norm_num) (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun i _ h => by rw [h]; rfl)
    (fun i _ _ => by fin_cases i <;> norm_num) (fun i _ _ => by fin_cases i <;> norm_num) ?_
  simp [Fin.sum_univ_three]; norm_num

theorem term_weak_iff {σ : Type*} {St : Finset σ} {N : ℕ} (hN : 0 < N) {p : σ → ℝ} (hp : ∀ s ∈ St, 0 ≤ p s) (hp1 : ∑ s ∈ St, p s = 1) {F K d r : ℝ}
    {hit : σ × Fin N → Prop} [DecidablePred hit] (hr : (∑ i ∈ St ×ˢ univ, if hit i then p i.1 else 0) = r) :
    Weak (St ×ˢ (univ : Finset (Fin N))) (fun i => p i.1) (fun _ => a - K / N) (fun i => a + F / N - d - if hit i then H else 0) ↔
      F + K ≤ N * d + r * H := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hm : ∑ i ∈ St ×ˢ (univ : Finset (Fin N)), p i.1 = N := by
    rw [sum_product]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [← mul_sum, hp1, mul_one]
  rw [level_weak_iff fun i hi => hp _ (mem_product.1 hi).1, hm]
  have e : ∑ i ∈ St ×ˢ (univ : Finset (Fin N)), p i.1 * (a + F / N - d - if hit i then H else 0) = (a + F / N - d) * N - H * r := by
    rw [← hr, ← hm, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [e]
  have e1 : (a + F / N - d) * N - H * r = a * N + F - N * d - r * H := by field_simp
  have e2 : (a - K / N) * N = a * N - K := by field_simp
  rw [e1, e2]
  constructor <;> intro h <;> linarith

example : Weak ((univ : Finset Bool) ×ˢ (univ : Finset (Fin 2))) (fun _ => 1 / 2) (fun _ => a - 3 / ((2 : ℕ) : ℝ))
    (fun i => a + 5 / ((2 : ℕ) : ℝ) - 1 - if i = (true, 0) then 12 else 0) := by
  refine (term_weak_iff (p := fun _ => 1 / 2) (r := 1 / 2) (by norm_num) (fun _ _ => by norm_num) (by simp) ?_).2 (by norm_num)
  rw [sum_product]
  simp [Fin.sum_univ_two]

theorem leveling_fine_sup {n : ℕ} (hn : 0 < n) {u z R F F₀ m : ℝ} (h1 : u - F₀ = m) (h2 : z - (R - F₀) / n = m) (hF : F ≠ F₀) :
    Sup (univ : Finset (Option (Fin n))) (fun _ => 1) (fun i => i.elim (u - F₀) fun _ => z - (R - F₀) / n) fun i => i.elim (u - F) fun _ => z - (R - F) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : (fun i : Option (Fin n) => i.elim (u - F₀) fun _ => z - (R - F₀) / n) = fun _ => m := by
    funext i; cases i; exacts [h1, h2]
  rw [e, level_sup_iff fun _ _ => one_pos]
  refine ⟨le_of_eq ?_, none, mem_univ _, fun h => hF ?_⟩
  · rw [Fintype.sum_option]
    simp only [Option.elim, sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, one_mul, mul_one]
    have e2 : (n : ℝ) * (z - (R - F) / n) = n * z - (R - F) := by field_simp
    have e3 : (n : ℝ) * m = n * z - (R - F₀) := by rw [← h2]; field_simp
    rw [e2]; push_cast; linarith
  · simp only [Option.elim] at h; linarith

example : Sup (univ : Finset (Option (Fin 1))) (fun _ => 1) (fun i => i.elim (100 - 20) fun _ => 100 - (40 - 20) / ((1 : ℕ) : ℝ))
    fun i => i.elim (100 - 30) fun _ => 100 - (40 - 30) / ((1 : ℕ) : ℝ) :=
  leveling_fine_sup (m := 80) one_pos (by norm_num) (by norm_num) (by norm_num)

theorem deters_iff {G K T π c : ℝ} (hπ : 0 < π) (hc : 0 < c) : G - π * (K + c * T) ≤ 0 ↔ (G / π - K) / c ≤ T := by
  have e : (G / π - K) / c ≤ T ↔ G ≤ (T * c + K) * π := by rw [div_le_iff₀ hc, sub_le_iff_le_add, div_le_iff₀ hπ]
  rw [e]
  constructor <;> intro h <;> linarith

example : (1200 : ℝ) - 3 / 5 * (1200 + 1 * 800) ≤ 0 ∧ ¬ (1200 : ℝ) - 3 / 5 * (1200 + 1 * 799) ≤ 0 :=
  ⟨(deters_iff (by norm_num) one_pos).2 (by norm_num), fun h => absurd ((deters_iff (by norm_num) one_pos).1 h) (by norm_num)⟩

theorem least_fine_rises {G G' π c : ℝ} (hπ : 0 < π) (hπ1 : π < 1) (hc : 0 < c) (h : G < G') : (G / π - G) / c < (G' / π - G') / c := by
  refine div_lt_div_of_pos_right ?_ hc
  have e : ∀ x, x / π - x = x * (1 / π - 1) := fun x => by ring
  have h1 := mul_lt_mul_of_pos_right h (sub_pos.2 ((one_lt_div hπ).2 hπ1))
  linarith [e G, e G']

example : ((1200 : ℝ) / (3 / 5) - 1200) / 1 < (1500 / (3 / 5) - 1500) / 1 := least_fine_rises (by norm_num) (by norm_num) one_pos (by norm_num)

example : ((1200 : ℝ) / (3 / 5) - 1200) / 1 = 800 := by norm_num

theorem one_fine_weak {σ : Type*} {St : Finset σ} {p : σ → ℝ} (hp : ∀ s ∈ St, 0 ≤ p s) {n : σ → ℕ} {F g : ℝ}
    (mean : F * (∑ s ∈ St, if n s = 0 then 0 else p s) ≤ g * ∑ s ∈ St, p s * n s) :
    Weak St p (fun s => a - if n s = 0 then 0 else F) fun s => a - g * n s := by
  intro φ hφ
  obtain ⟨k, hk, hkk⟩ := chooser_supergradient hφ (a - F)
  have h1 : ∑ s ∈ St, p s * φ (a - g * n s) ≤ ∑ s ∈ St, (p s * φ (a - if n s = 0 then 0 else F) +
      k * (F * (if n s = 0 then 0 else p s) - g * (p s * n s))) := sum_le_sum fun s hs => by
    split_ifs with h
    · rw [h]; simp
    · have := mul_le_mul_of_nonneg_left (hkk (a - g * n s)) (hp s hs)
      linarith
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have := mul_nonneg hk (sub_nonneg.2 mean)
  linarith

example : Weak (univ : Finset (Fin 3)) (fun _ => 1 / 3) (fun s => a - if (s : ℕ) = 0 then 0 else 3) fun s => a - 2 * ((s : ℕ) : ℝ) := by
  refine one_fine_weak (n := fun s : Fin 3 => (s : ℕ)) (fun _ _ => by norm_num) ?_
  simp [Fin.sum_univ_three]; norm_num

theorem order_safe_iff {σ : Type*} {St : Finset σ} {p : σ → ℝ} (hp : ∀ s ∈ St, 0 ≤ p s) (hp1 : ∑ s ∈ St, p s = 1) {E : σ → Prop} [DecidablePred E]
    {Q S z c e : ℝ} (he : (∑ s ∈ St, if E s then p s else 0) = e) :
    Weak St p (fun _ => a - (Q + z)) (fun s => a - c - if E s then S + z else 0) ↔ Q + z ≤ e * (S + z) + c := by
  rw [level_weak_iff hp, sum_harm (fun x => x) St p (a - c) (S + z) E, he, ← sum_mul, hp1]
  constructor <;> intro h <;> linarith

example : Weak (univ : Finset (Fin 10)) (fun _ => 1 / 10) (fun _ => a - (2 + 0)) (fun s => a - 2 - if s = 0 then 10 + 0 else 0) :=
  (order_safe_iff (e := 1 / 10) (fun _ _ => by norm_num) (by simp) (by simp)).2 (by norm_num)

theorem pending_weak_iff {n m : ℕ} (hn : 0 < n) (hD : 0 < D) (hH : 0 ≤ H) :
    Weak univ ![(n : ℝ), m] (fun i : Fin 2 => a - if i = 0 then D else 0) (fun i => a - if i = 1 then H else 0) ↔ D ≤ H ∧ n * D ≤ m * H := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  exact groups_iff hn' (Nat.cast_nonneg m) hD hH

example : Weak univ ![((6 : ℕ) : ℝ), ((2 : ℕ) : ℝ)] (fun i : Fin 2 => a - if i = 0 then 1 else 0) (fun i => a - if i = 1 then 3 else 0) :=
  (pending_weak_iff (by norm_num) one_pos (by norm_num)).2 (by norm_num)

theorem dismissal_not_weak {n m : ℕ} (hm : 0 < m) (hD : 0 ≤ D) (hDH : D < H) :
    ¬ Weak univ ![(n : ℝ), m] (fun i : Fin 2 => a - if i = 1 then H else 0) (fun i => a - if i = 0 then D else 0) := by
  rw [groups_iff' (Nat.cast_nonneg n) (Nat.cast_pos.2 hm) hD (hD.trans_lt hDH)]
  exact fun h => absurd h.1 (not_le.2 hDH)

theorem pending_sup {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hD : 0 < D) (hDH : D < H) (h : n * D ≤ m * H) :
    Sup univ ![(n : ℝ), m] (fun i : Fin 2 => a - if i = 0 then D else 0) (fun i => a - if i = 1 then H else 0) := by
  refine ⟨(pending_weak_iff hn hD (hD.le.trans hDH.le)).2 ⟨hDH.le, h⟩, ?_⟩
  by_contra hno
  push Not at hno
  exact dismissal_not_weak hm hD.le hDH hno

example : Sup univ ![((6 : ℕ) : ℝ), ((2 : ℕ) : ℝ)] (fun i : Fin 2 => a - if i = 0 then 1 else 0) (fun i => a - if i = 1 then 3 else 0) :=
  pending_sup (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)

section Refuge

variable {p r k u z : ℝ}

theorem grant_gain_iff (hr : r < H) (hk : 0 ≤ k) (hu : 0 < u) (hz : 0 ≤ z) :
    0 < p * ((H - r) * u) - (1 - p) * (k * z) ↔ k * z / ((H - r) * u + k * z) < p := by
  have h1 := mul_pos (sub_pos.2 hr) hu
  rw [div_lt_iff₀ (by linarith [mul_nonneg hk hz])]
  constructor <;> intro h <;> linarith

theorem threshold_rises {r' : ℝ} (hrr : r < r') (hr : r' < H) (hk : 0 < k) (hu : 0 < u) (hz : 0 < z) :
    k * z / ((H - r) * u + k * z) < k * z / ((H - r') * u + k * z) := by
  have h1 := mul_pos (sub_pos.2 hr) hu
  have h2 := mul_pos hk hz
  refine div_lt_div_of_pos_left h2 (by linarith) ?_
  have := mul_lt_mul_of_pos_right (sub_lt_sub_left hrr H) hu
  linarith

theorem threshold_lt_half_iff (hr : r < H) (hk : 0 ≤ k) (hu : 0 < u) (hz : 0 ≤ z) :
    k * z / ((H - r) * u + k * z) < 1 / 2 ↔ k * z < (H - r) * u := by
  have h1 := mul_pos (sub_pos.2 hr) hu
  rw [div_lt_iff₀ (by linarith [mul_nonneg hk hz])]
  constructor <;> intro h <;> linarith

example : (1 : ℝ) * 1 / ((7 - 1) * 1 + 1 * 1) < 1 * 1 / ((7 - 3) * 1 + 1 * 1) ∧ (1 : ℝ) * 1 / ((7 - 1) * 1 + 1 * 1) < 1 / 2 ∧
    0 < (1 / 2 : ℝ) * ((7 - 1) * 1) - (1 - 1 / 2) * (1 * 1) :=
  ⟨threshold_rises (by norm_num) (by norm_num) one_pos one_pos one_pos, (threshold_lt_half_iff (by norm_num) zero_le_one one_pos zero_le_one).2 (by norm_num),
    (grant_gain_iff (by norm_num) zero_le_one one_pos zero_le_one).2 (by norm_num)⟩

example : (1 : ℝ) * 1 / ((7 - 1) * 1 + 1 * 1) = 1 / 7 := by norm_num

end Refuge

theorem coalition_weak_iff (hH : 0 < H) (hD : 0 < D) :
    (∀ φ, Chooser φ → 9 / 27 * φ (a - D) + 18 / 27 * φ a + (9 / 27 * φ (a - H) + 18 / 27 * φ a) ≤
      1 / 27 * φ (a - D) + 26 / 27 * φ a + (19 / 27 * φ (a - H) + 8 / 27 * φ a)) ↔ 5 / 4 * H ≤ D := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    obtain ⟨s, hs, h1, h2⟩ := chord hφ hD.le a
    have h3 := h2 H hH.le (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h hs
    linarith

example : ((1 : ℝ) / 3) ^ 3 = 1 / 27 ∧ 1 - (1 - (1 : ℝ) / 3) ^ 3 = 19 / 27 := by norm_num

theorem government_weak_iff (hH : 0 < H) (hD : 0 < D) :
    (∀ φ, Chooser φ → 1 / 27 * φ (a - D) + 26 / 27 * φ a + (19 / 27 * φ (a - H) + 8 / 27 * φ a) ≤
      9 / 27 * φ (a - D) + 18 / 27 * φ a + (9 / 27 * φ (a - H) + 18 / 27 * φ a)) ↔ D ≤ H := by
  constructor
  · intro h
    by_contra hn
    have := h _ (chooser_min (a - H))
    rw [min_self, min_eq_right (by linarith : a - H ≤ a), min_eq_left (by linarith [not_le.1 hn])] at this
    linarith [not_le.1 hn]
  · intro h φ hφ
    have h1 : φ (a - H) ≤ φ (a - D) := hφ.1 (by linarith)
    have h2 : φ (a - D) ≤ φ a := hφ.1 (by linarith)
    linarith

example : (∀ φ, Chooser φ → 9 / 27 * φ (0 - 5) + 18 / 27 * φ 0 + (9 / 27 * φ (0 - 4) + 18 / 27 * φ 0) ≤
    1 / 27 * φ (0 - 5) + 26 / 27 * φ 0 + (19 / 27 * φ (0 - 4) + 8 / 27 * φ 0)) := (coalition_weak_iff (by norm_num) (by norm_num)).2 (by norm_num)

theorem bar_weak_iff {α β g L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hg : 0 < g) (hgL : g ≤ L) :
    Weak univ ![α, β] (fun i : Fin 2 => a - if i = 0 then g else 0) (fun i => a - if i = 1 then L else 0) ↔ α * g ≤ β * L := by
  rw [groups_iff hα hβ hg (hg.le.trans hgL), and_iff_right hgL]

example : Weak univ ![90, 1] (fun i : Fin 2 => a - if i = 0 then 1 else 0) (fun i => a - if i = 1 then 100 else 0) :=
  (bar_weak_iff (by norm_num) zero_le_one one_pos (by norm_num)).2 (by norm_num)

end Lex.LifeAndTrial
