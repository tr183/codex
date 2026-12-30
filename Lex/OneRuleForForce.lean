import Lex.WithheldPower
import Lex.FiniteLots
import Lex.ThreeClassesOfCases
import Lex.GoodsAndPain

namespace Lex.OneRuleForForce

open Finset Contract Filter

structure Cases (ι κ : Type*) where
  w : ι → ℝ
  m : ι → κ → ℝ
  on : ι → κ → ℝ
  off : ι → κ → ℝ

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace Cases

variable (D : Cases ι κ)

def net (i : ι) (φ : ℝ → ℝ) : ℝ := ∑ k, D.m i k * φ (D.on i k) - ∑ k, D.m i k * φ (D.off i k)

def val (t : ι → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ i, D.w i * (t i * ∑ k, D.m i k * φ (D.on i k) + (1 - t i) * ∑ k, D.m i k * φ (D.off i k))

variable {D} {t s : ι → ℝ} {φ : ℝ → ℝ} {c c' : ι}

theorem val_sub (t s : ι → ℝ) (φ : ℝ → ℝ) : D.val t φ - D.val s φ = ∑ i, D.w i * (t i - s i) * D.net i φ := by
  unfold val net
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem val_update (t : ι → ℝ) (i : ι) (x : ℝ) (φ : ℝ → ℝ) : D.val (Function.update t i x) φ - D.val t φ = D.w i * (x - t i) * D.net i φ := by
  rw [val_sub, sum_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj; rw [Function.update_of_ne hj, sub_self, mul_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

noncomputable def move (D : Cases ι κ) (t : ι → ℝ) (c c' : ι) (δ : ℝ) : ι → ℝ :=
  Function.update (Function.update t c' (t c' - δ / D.w c')) c (t c + δ / D.w c)

theorem move_val (hcc : c ≠ c') (hc : 0 < D.w c) (hc' : 0 < D.w c') (δ : ℝ) (φ : ℝ → ℝ) :
    D.val (D.move t c c' δ) φ - D.val t φ = δ * (D.net c φ - D.net c' φ) := by
  unfold move
  have h1 := D.val_update (Function.update t c' (t c' - δ / D.w c')) c (t c + δ / D.w c) φ
  have h2 := D.val_update t c' (t c' - δ / D.w c') φ
  rw [Function.update_of_ne hcc] at h1
  have e1 : D.w c * (t c + δ / D.w c - t c) = δ := by field_simp; ring
  have e2 : D.w c' * (t c' - δ / D.w c' - t c') = -δ := by field_simp; ring
  rw [e1] at h1; rw [e2] at h2
  linarith

def MoreNear {ε : Type*} [Fintype ε] (D : Cases ι κ) (c c' : ι) (r a d : ε → ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, D.net c' φ = D.net c φ - ∑ e, r e * (φ (a e) - φ (a e - d e))) ∧ (∀ e, 0 ≤ r e) ∧ (∀ e, 0 ≤ d e) ∧ ∃ e, 0 < r e ∧ 0 < d e

variable {ε : Type*} [Fintype ε] {r a d : ε → ℝ}

theorem MoreNear.le (h : D.MoreNear c c' r a d) (hφ : Chooser φ) : D.net c' φ ≤ D.net c φ := by
  rw [h.1 φ]
  linarith [sum_nonneg fun e (_ : e ∈ univ) => mul_nonneg (h.2.1 e) (sub_nonneg.2 (hφ.1 (show a e - d e ≤ a e by linarith [h.2.2.1 e])))]

theorem MoreNear.lt (h : D.MoreNear c c' r a d) : D.net c' id < D.net c id := by
  rw [h.1 id]
  obtain ⟨e, he, hd⟩ := h.2.2.2
  have := sum_pos' (s := univ) (f := fun e => r e * (id (a e) - id (a e - d e)))
    (fun e _ => mul_nonneg (h.2.1 e) (by simp only [id]; linarith [h.2.2.1 e])) ⟨e, mem_univ _, mul_pos he (by simp only [id]; linarith)⟩
  linarith

theorem near_rejected (h : D.MoreNear c c' r a d) (hcc : c ≠ c') (hc : 0 < D.w c) (hc' : 0 < D.w c') (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (h1 : t c < 1) (h2 : 0 < t c') :
    ∃ s : ι → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ (∀ φ, Chooser φ → D.val t φ ≤ D.val s φ) ∧ D.val t id < D.val s id := by
  set δ := min (D.w c * (1 - t c)) (D.w c' * t c') with hδ
  have p : 0 < δ := lt_min (mul_pos hc (sub_pos.2 h1)) (mul_pos hc' h2)
  refine ⟨D.move t c c' δ, fun i => ?_, fun φ hφ => ?_, ?_⟩
  · unfold move
    by_cases e : i = c
    · subst e
      rw [Function.update_self]
      have : δ / D.w i ≤ 1 - t i := (div_le_iff₀ hc).2 ((min_le_left _ _).trans (mul_comm _ _).le)
      exact ⟨add_nonneg (ht i).1 (div_nonneg p.le hc.le), by linarith⟩
    · rw [Function.update_of_ne e]
      by_cases e' : i = c'
      · subst e'
        rw [Function.update_self]
        have : δ / D.w i ≤ t i := (div_le_iff₀ hc').2 ((min_le_right _ _).trans (mul_comm _ _).le)
        exact ⟨by linarith, by linarith [(ht i).2, div_nonneg p.le hc'.le]⟩
      · rw [Function.update_of_ne e']; exact ht i
  · have := D.move_val (t := t) hcc hc hc' δ φ
    linarith [mul_nonneg p.le (sub_nonneg.2 (h.le hφ))]
  · have := D.move_val (t := t) hcc hc hc' δ id
    linarith [mul_pos p (sub_pos.2 h.lt)]

theorem near_rejected_whole (h : D.MoreNear c c' r a d) (hcc : c ≠ c') (hc : 0 < D.w c) (hw : D.w c = D.w c') (h1 : t c = 0) (h2 : t c' = 1) :
    (∀ φ, Chooser φ → D.val t φ ≤ D.val (Function.update (Function.update t c' 0) c 1) φ) ∧
      D.val t id < D.val (Function.update (Function.update t c' 0) c 1) id := by
  have e : D.move t c c' (D.w c) = Function.update (Function.update t c' 0) c 1 := by
    unfold move
    rw [h1, h2, ← hw, div_self hc.ne', sub_self, zero_add]
  rw [← e]
  refine ⟨fun φ hφ => ?_, ?_⟩
  · have := D.move_val (t := t) hcc hc (hw ▸ hc) (D.w c) φ
    linarith [mul_nonneg hc.le (sub_nonneg.2 (h.le hφ))]
  · have := D.move_val (t := t) hcc hc (hw ▸ hc) (D.w c) id
    linarith [mul_pos hc (sub_pos.2 h.lt)]

def Deaths (D : Cases ι κ) (y d : ℝ) (N : ι → ℝ) : Prop := 0 < d ∧ ∀ i φ, D.net i φ = N i * (φ y - φ (y - d))

theorem deaths_of_places [DecidableEq κ] {y d : ℝ} (hd : 0 < d) (S U : ι → Finset κ) (h1 : ∀ i k, D.on i k = if k ∈ S i then y - d else y)
    (h2 : ∀ i k, D.off i k = if k ∈ U i then y - d else y) : D.Deaths y d fun i => ∑ k ∈ U i, D.m i k - ∑ k ∈ S i, D.m i k := by
  refine ⟨hd, fun i φ => ?_⟩
  have key : ∀ (V : Finset κ) (f : κ → ℝ), (∀ k, f k = if k ∈ V then y - d else y) →
      ∑ k, D.m i k * φ (f k) = (∑ k, D.m i k) * φ y - (∑ k ∈ V, D.m i k) * (φ y - φ (y - d)) := fun V f hf => by
    have : ∀ k, D.m i k * φ (f k) = D.m i k * φ y - (if k ∈ V then D.m i k else 0) * (φ y - φ (y - d)) := fun k => by
      rw [hf]; split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_ite_mem, univ_inter]
  unfold net
  rw [key _ _ (h1 i), key _ _ (h2 i)]
  ring

variable {y f : ℝ} {N : ι → ℝ}

def spared (D : Cases ι κ) (N : ι → ℝ) (t : ι → ℝ) : ℝ := ∑ i, D.w i * t i * N i

theorem Deaths.sub (h : D.Deaths y f N) (φ : ℝ → ℝ) : D.val t φ - D.val s φ = (D.spared N t - D.spared N s) * (φ y - φ (y - f)) := by
  unfold spared
  rw [val_sub, ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun i _ => by rw [h.2]; ring

theorem deaths_iff (h : D.Deaths y f N) : (∀ φ, Chooser φ → D.val s φ ≤ D.val t φ) ↔ D.spared N s ≤ D.spared N t := by
  refine ⟨fun H => ?_, fun H φ hφ => ?_⟩
  · have h1 := H id chooser_id
    have h2 := h.sub (t := t) (s := s) id
    simp only [id, sub_sub_cancel] at h1 h2
    by_contra hc
    linarith [mul_neg_of_neg_of_pos (sub_neg.2 (not_le.1 hc)) h.1]
  · have := h.sub (t := t) (s := s) φ
    linarith [mul_nonneg (sub_nonneg.2 H) (sub_nonneg.2 (hφ.1 (show y - f ≤ y by linarith [h.1])))]

theorem deaths_lt_iff (h : D.Deaths y f N) (hφ : φ (y - f) < φ y) : D.val s φ < D.val t φ ↔ D.spared N s < D.spared N t := by
  have := h.sub (t := t) (s := s) φ
  rw [← sub_pos, this, mul_pos_iff_of_pos_right (sub_pos.2 hφ), sub_pos]

theorem deaths_sup_iff (h : D.Deaths y f N) : ((∀ φ, Chooser φ → D.val s φ ≤ D.val t φ) ∧ ∃ φ, Chooser φ ∧ D.val s φ < D.val t φ) ↔
    D.spared N s < D.spared N t := by
  constructor
  · rintro ⟨h1, φ, hφ, hlt⟩
    refine lt_of_le_of_ne ((deaths_iff h).1 h1) fun e => ?_
    have := h.sub (t := t) (s := s) φ
    rw [e, sub_self, zero_mul] at this
    linarith
  · exact fun H => ⟨(deaths_iff h).2 H.le, id, chooser_id, (deaths_lt_iff h (by simp only [id]; linarith [h.1])).2 H⟩

def Rule (n : ι → ℝ) (t : ι → ℝ) : Prop := ∀ i, (0 < n i → t i = 1) ∧ (n i < 0 → t i = 0)

omit [Fintype ι] [DecidableEq ι] in
theorem Rule.term {n : ι → ℝ} (h : Rule n t) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (i : ι) : 0 ≤ (t i - s i) * n i ∧ (n i ≠ 0 → s i ≠ t i → 0 < (t i - s i) * n i) := by
  rcases lt_trichotomy (n i) 0 with hn | hn | hn
  · rw [(h i).2 hn]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith [(hs i).1]) hn.le, fun _ hne => mul_pos_of_neg_of_neg ?_ hn⟩
    linarith [lt_of_le_of_ne (hs i).1 hne.symm]
  · rw [hn, mul_zero]; exact ⟨le_rfl, fun h0 => absurd rfl h0⟩
  · rw [(h i).1 hn]
    exact ⟨mul_nonneg (by linarith [(hs i).2]) hn.le, fun _ hne => mul_pos (by linarith [lt_of_le_of_ne (hs i).2 hne]) hn⟩

theorem Rule.total (h : Rule (fun i => D.net i id) t) (hw : ∀ i, 0 < D.w i) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    D.val s id ≤ D.val t id ∧ ((∀ i, D.net i id ≠ 0) → s ≠ t → D.val s id < D.val t id) := by
  have e := D.val_sub t s id
  refine ⟨?_, fun hn hne => ?_⟩
  · have : 0 ≤ ∑ i, D.w i * (t i - s i) * D.net i id := sum_nonneg fun i _ => by
      rw [mul_assoc]; exact mul_nonneg (hw i).le (h.term hs i).1
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have : 0 < ∑ i, D.w i * (t i - s i) * D.net i id := sum_pos' (fun i _ => by rw [mul_assoc]; exact mul_nonneg (hw i).le (h.term hs i).1)
      ⟨i, mem_univ _, by rw [mul_assoc]; exact mul_pos (hw i) ((h.term hs i).2 (hn i) hi)⟩
    linarith

theorem deaths_best (h : D.Deaths y f N) (hr : Rule N t) (hw : ∀ i, 0 < D.w i) (hN : ∀ i, N i ≠ 0) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hne : s ≠ t) :
    (∀ φ, Chooser φ → D.val s φ ≤ D.val t φ) ∧ D.val s id < D.val t id := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have key : D.spared N s < D.spared N t := by
    rw [← sub_pos]
    unfold spared
    rw [← sum_sub_distrib]
    have e : ∀ i, D.w i * t i * N i - D.w i * s i * N i = D.w i * ((t i - s i) * N i) := fun i => by ring
    simp only [e]
    exact sum_pos' (fun i _ => mul_nonneg (hw i).le (hr.term hs i).1) ⟨i, mem_univ _, mul_pos (hw i) ((hr.term hs i).2 (hN i) hi)⟩
  exact ⟨(deaths_iff h).2 key.le, (deaths_lt_iff h (by simp only [id]; linarith [h.1])).2 key⟩

theorem near_rejected_deaths (h : D.Deaths y f N) (hc : 0 < D.w c) (hc' : 0 < D.w c') (hN : N c' < N c) (h1 : t c = 0) (h2 : t c' = 1) :
    ∃ s, (s = Function.update t c 1 ∨ s = Function.update t c' 0) ∧ (∀ φ, Chooser φ → D.val t φ ≤ D.val s φ) ∧ D.val t id < D.val s id := by
  have hid : (0 : ℝ) < id y - id (y - f) := by simp only [id]; linarith [h.1]
  have hφ' : ∀ φ, Chooser φ → 0 ≤ φ y - φ (y - f) := fun φ hφ => sub_nonneg.2 (hφ.1 (by linarith [h.1]))
  rcases lt_or_ge 0 (N c) with h0 | h0
  · have e := fun φ => D.val_update t c 1 φ
    simp only [h1, h.2, sub_zero, mul_one] at e
    exact ⟨_, Or.inl rfl, fun φ hφ => by linarith [e φ, mul_nonneg hc.le (mul_nonneg h0.le (hφ' φ hφ))],
      by linarith [e id, mul_pos hc (mul_pos h0 hid)]⟩
  · have e := fun φ => D.val_update t c' 0 φ
    simp only [h2, h.2, zero_sub] at e
    have h3 : 0 < -N c' := by linarith
    exact ⟨_, Or.inr rfl, fun φ hφ => by linarith [e φ, mul_nonneg hc'.le (mul_nonneg h3.le (hφ' φ hφ))],
      by linarith [e id, mul_pos hc' (mul_pos h3 hid)]⟩

theorem near_can_stand (h : D.Deaths y f N) (hw : ∀ i, 0 < D.w i) (h1 : N c < 0) (h2 : 0 < N c') (hall : ∀ i, i = c ∨ i = c')
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hne : s ≠ fun i => if i = c then 0 else 1) :
    (∀ φ, Chooser φ → D.val s φ ≤ D.val (fun i => if i = c then 0 else 1) φ) ∧ D.val s id < D.val (fun i => if i = c then 0 else 1) id := by
  refine deaths_best h (fun i => ?_) hw (fun i => ?_) hs hne
  · by_cases e : i = c
    · subst e; exact ⟨fun h => absurd h h1.le.not_gt, fun _ => ite_eq_left rfl⟩
    · obtain rfl := (hall i).resolve_left e
      exact ⟨fun _ => ite_eq_right e, fun h => absurd h h2.le.not_gt⟩
  · rcases hall i with rfl | rfl
    exacts [h1.ne, h2.ne']

end Cases

section InContract

open Cases

variable {W : World} {C : Contract W} {τ : Type*}

def Tells (C : Contract W) (M : Set τ) (u : τ → C.State → W.Being → ℝ) (V : τ → (ℝ → ℝ) → ℝ) : Prop :=
  ∃ k : ℕ → ℝ, ∃ r : ℕ → (ℝ → ℝ) → ℝ, ∀ᶠ T in atTop, 0 < k T ∧ ∀ t ∈ M, ∀ φ, valueP C T φ (u t) = k T * V t φ + r T φ

variable {M : Set τ} {u : τ → C.State → W.Being → ℝ} {V : τ → (ℝ → ℝ) → ℝ} {a b : τ}

theorem Tells.superior (h : Tells C M u V) (ha : a ∈ M) (hb : b ∈ M) (h1 : ∀ φ, Chooser φ → V b φ ≤ V a φ) (h2 : V b id < V a id) :
    SuperiorP C (u a) (u b) := by
  obtain ⟨k, r, h⟩ := h
  refine ⟨h.mono fun T hT φ hφ => ?_, id, chooser_id, h.mono fun T hT => ?_⟩
  · rw [hT.2 a ha, hT.2 b hb]; linarith [mul_le_mul_of_nonneg_left (h1 φ hφ) hT.1.le]
  · rw [hT.2 a ha, hT.2 b hb]; linarith [mul_lt_mul_of_pos_left h2 hT.1]

theorem Tells.total_le (h : Tells C M u V) (ha : a ∈ M) (hb : b ∈ M) (h1 : V b id ≤ V a id) : ∀ᶠ T in atTop, valueP C T id (u b) ≤ valueP C T id (u a) := by
  obtain ⟨k, r, h⟩ := h
  exact h.mono fun T hT => by rw [hT.2 a ha, hT.2 b hb]; linarith [mul_le_mul_of_nonneg_left h1 hT.1.le]

theorem Tells.total_lt (h : Tells C M u V) (ha : a ∈ M) (hb : b ∈ M) (h1 : V b id < V a id) : ∀ᶠ T in atTop, valueP C T id (u b) < valueP C T id (u a) := by
  obtain ⟨k, r, h⟩ := h
  exact h.mono fun T hT => by rw [hT.2 a ha, hT.2 b hb]; linarith [mul_lt_mul_of_pos_left h1 hT.1]

theorem Tells.not_superior (h : Tells C M u V) (ha : a ∈ M) (hb : b ∈ M) (h1 : V b id < V a id) : ¬ SuperiorP C (u b) (u a) := fun hs => by
  obtain ⟨T, h2, h3⟩ := ((h.total_lt ha hb h1).and hs.1).exists
  exact absurd (h3 id chooser_id) (not_le.2 h2)

variable {law : (ι → ℝ) → C.Law} {Mn : Set (ι → ℝ)} {D : Cases ι κ} {t s : ι → ℝ} {c c' : ι}

theorem near_not_justified {ε : Type*} [Fintype ε] {r a d : ε → ℝ} {δ : ℝ} (h : Tells C Mn (fun t => C.welfare (law t)) D.val) (feas : ∀ t ∈ Mn, law t ∈ C.feasible)
    (hn : D.MoreNear c c' r a d) (hcc : c ≠ c') (hc : 0 < D.w c) (hc' : 0 < D.w c') (hδ : 0 < δ) (ht : t ∈ Mn) (hm : D.move t c c' δ ∈ Mn) :
    ¬ C.Justified (law t) := fun hj =>
  hj.2 _ (feas _ hm) (h.superior hm ht
    (fun φ hφ => by have := D.move_val (t := t) hcc hc hc' δ φ; linarith [mul_nonneg hδ.le (sub_nonneg.2 (hn.le hφ))])
    (by have := D.move_val (t := t) hcc hc hc' δ id; linarith [mul_pos hδ (sub_pos.2 hn.lt)]))

theorem near_not_justified_whole {ε : Type*} [Fintype ε] {r a d : ε → ℝ} (h : Tells C Mn (fun t => C.welfare (law t)) D.val) (feas : ∀ t ∈ Mn, law t ∈ C.feasible)
    (hn : D.MoreNear c c' r a d) (hcc : c ≠ c') (hc : 0 < D.w c) (hw : D.w c = D.w c') (h1 : t c = 0) (h2 : t c' = 1) (ht : t ∈ Mn)
    (hm : Function.update (Function.update t c' 0) c 1 ∈ Mn) : ¬ C.Justified (law t) := fun hj => by
  obtain ⟨h3, h4⟩ := near_rejected_whole hn hcc hc hw h1 h2
  exact hj.2 _ (feas _ hm) (h.superior hm ht h3 h4)

theorem near_not_justified_deaths {y f : ℝ} {N : ι → ℝ} (h : Tells C Mn (fun t => C.welfare (law t)) D.val) (feas : ∀ t ∈ Mn, law t ∈ C.feasible)
    (hd : D.Deaths y f N) (hc : 0 < D.w c) (hc' : 0 < D.w c') (hN : N c' < N c) (h1 : t c = 0) (h2 : t c' = 1) (ht : t ∈ Mn)
    (both : Function.update t c 1 ∈ Mn) (neither : Function.update t c' 0 ∈ Mn) : ¬ C.Justified (law t) := fun hj => by
  obtain ⟨s, hs, h3, h4⟩ := near_rejected_deaths hd hc hc' hN h1 h2
  have hsM : s ∈ Mn := by rcases hs with rfl | rfl <;> assumption
  exact hj.2 _ (feas s hsM) (h.superior hsM ht h3 h4)

structure Setting (C : Contract W) (law : (ι → ℝ) → C.Law) (Mn : Set (ι → ℝ)) (D S : Cases ι κ) (t : ι → ℝ) (q : ℝ) (who : ι → W.Being)
    (lib : ι → W.Liberty) : Prop where

  feas : C.feasible = law '' Mn
  chances : ∀ s ∈ Mn, ∀ i, 0 ≤ s i ∧ s i ≤ 1

  wel : Tells C Mn (fun s => C.welfare (law s)) D.val
  suf : Tells C Mn (fun s => negS C (law s)) S.val
  often : ∀ i, 0 < D.w i

  rate : 0 < q
  depth : ∀ i, S.w i * S.net i id = q * (D.w i * D.net i id)

  tie : ∀ i, D.net i id ≠ 0
  mem : t ∈ Mn
  rule : Rule (fun i => D.net i id) t

  curtails : ∀ s ∈ Mn, ∀ b z, ¬ C.free (law s) b z → ∃ i, s i ≠ 1 ∧ b = who i ∧ z = lib i
  bars : ∀ s ∈ Mn, ∀ i, s i ≠ 1 → ¬ C.free (law s) (who i) (lib i)
  lift_mem : ∀ s ∈ Mn, ∀ i, Function.update s i 1 ∈ Mn
  lift : ∀ s ∈ Mn, ∀ i, s i ≠ 1 → ExactLift C (law s) (who i) (lib i) (law (Function.update s i 1))
  only_lift : ∀ i, t i ≠ 1 → ∀ s ∈ Mn, ExactLift C (law t) (who i) (lib i) (law s) → s = Function.update t i 1

  own : ∀ i, t i ≠ 1 → ∀ z, C.welfare (law t) z (who i) ≤ C.welfare (law (Function.update t i 1)) z (who i)
  rights : ∀ s ∈ Mn, AlikeReading.RightsTestR C id (law s) → AlikeReading.RightsTestR C id (law t)

  low : ∃ z₀ x₀, ∀ s ∈ Mn, ∀ z x, C.welfare (law s) z₀ x₀ ≤ C.welfare (law t) z x

namespace Setting

variable {S : Cases ι κ} {q : ℝ} {who : ι → W.Being} {lib : ι → W.Liberty} (h : Setting C law Mn D S t q who lib) {compt : C.State → W.Being → Prop} {x : ℝ}

include h

theorem total (hs : s ∈ Mn) (hne : s ≠ t) : D.val s id < D.val t id := (h.rule.total h.often (h.chances s hs)).2 h.tie hne

theorem total_suffering (hs : s ∈ Mn) (hne : s ≠ t) : S.val s id < S.val t id := by
  have e1 := S.val_sub t s id
  have e2 := D.val_sub t s id
  have e : ∑ i, S.w i * (t i - s i) * S.net i id = q * ∑ i, D.w i * (t i - s i) * D.net i id := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by linear_combination (t i - s i) * h.depth i
  rw [e, ← e2] at e1
  linarith [mul_pos h.rate (sub_pos.2 (h.total hs hne))]

theorem justified : C.Justified (law t) := by
  refine ⟨by rw [h.feas]; exact ⟨t, h.mem, rfl⟩, fun l hl hs => ?_⟩
  rw [h.feas] at hl
  obtain ⟨s, hsM, rfl⟩ := hl
  by_cases e : s = t
  · subst e; exact C.superior_irrefl _ hs
  · exact h.wel.not_superior h.mem hsM (h.total hsM e) hs

theorem suffering : SufferingTest C id {l | C.Justified l} (law t) := by
  intro l hl hs
  have hf := hl.1
  rw [h.feas] at hf
  obtain ⟨s, hsM, rfl⟩ := hf
  by_cases e : s = t
  · subst e; exact absurd hs (OrdinalSuffering.not_superiorP_self _)
  · exact absurd hs (h.suf.not_superior h.mem hsM (h.total_suffering hsM e))

theorem freedom : FreedomTest C compt (law t) := by
  intro b z hz l hl hel
  obtain ⟨i, hi, rfl, rfl⟩ := h.curtails t h.mem b z hz
  rw [h.feas] at hl
  obtain ⟨s, hsM, rfl⟩ := hl
  obtain rfl := h.only_lift i hi s hsM hel
  have e : judged C compt (law t) (law (Function.update t i 1)) (who i) = C.welfare (law (Function.update t i 1)) := by
    funext z' x'
    unfold judged
    split_ifs with h'
    · rw [h'.1]; exact max_eq_left (h.own i hi z')
    · rfl
  rw [e]
  refine h.wel.total_lt h.mem hsM (h.total hsM fun h' => hi ?_)
  have := congrFun h' i
  rw [Function.update_self] at this
  exact this.symm

theorem fails {i : ι} (hs : s ∈ Mn) (hi : s i < 1) (hn : 0 < D.net i id) : ¬ FreedomTest C compt (law s) := by
  refine PairModels.freedom_fail (h.bars s hs i hi.ne) (h.lift s hs i hi.ne) (by rw [h.feas]; exact ⟨_, h.lift_mem s hs i, rfl⟩) ?_
  refine h.wel.total_le (h.lift_mem s hs i) hs ?_
  have := D.val_update s i 1 id
  linarith [mul_pos (mul_pos (h.often i) (sub_pos.2 hi)) hn]

theorem floor (hs : s ∈ Mn) (hf : Floor C x (law s)) : Floor C x (law t) := fun z y => by
  obtain ⟨z₀, x₀, h0⟩ := h.low
  exact (hf z₀ x₀).trans (h0 s hs z y)

theorem kept : law t ∈ OrderOfDecision C id {l | C.Justified l} compt x := by
  refine ⟨h.justified, fun l hl hd => ?_⟩
  obtain ⟨-, P, hP, h2, h3⟩ := hd
  have hf := hl.1
  rw [h.feas] at hf
  obtain ⟨s, hsM, rfl⟩ := hf
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact h3 h.suffering
  · exact h3 h.freedom
  · exact h3 (h.rights s hsM h2)
  · exact h3 (h.floor hsM h2)

theorem barred {i : ι} (hs : s ∈ Mn) (hi : s i < 1) (hn : 0 < D.net i id) : law s ∉ OrderOfDecision C id {l | C.Justified l} compt x := fun hk => by
  refine hk.2 (law t) h.justified ⟨fun P hP hp => ?_, FreedomTest C compt, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), h.freedom, h.fails hs hi hn⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact h.suffering
  · exact h.freedom
  · exact h.rights s hs hp
  · exact h.floor hs hp

end Setting

end InContract

namespace Example

open ThreeClassesOfCases ForceOnTheEvidence Account
open Lex.Checks.TwoOffices (world)
open ForceFormula (shot)

noncomputable abbrev u₀ : ℝ := 1 / 1000

theorem p0 : 0 < u₀ := by norm_num
theorem p1 : u₀ < 1 := by norm_num

noncomputable def DW : Cases (Fin 3) (Fin 4) where
  w := fun _ => 1
  m := fun i k => (ThreeClassesOfCases.D u₀).wt (i, k)
  on := fun i k => (ThreeClassesOfCases.D u₀).lv 1 univ (i, k)
  off := fun i k => (ThreeClassesOfCases.D u₀).lv 1 ∅ (i, k)

noncomputable def DS : Cases (Fin 3) (Fin 4) where
  w := fun _ => 1
  m := fun i k => (ThreeClassesOfCases.D u₀).wt (i, k)
  on := fun i k => ((ThreeClassesOfCases.D u₀).scale (1 / 2)).lv 0 univ (i, k)
  off := fun i k => ((ThreeClassesOfCases.D u₀).scale (1 / 2)).lv 0 ∅ (i, k)

def Menu : Set (Fin 3 → ℝ) := {t | ∀ i, t i = 0 ∨ t i = 1}

open Classical in

noncomputable def lw (t : Fin 3 → ℝ) : (con p0 p1).Law := (univ.filter fun i => t i = 1 : Finset (Fin 3))

noncomputable def best : Fin 3 → ℝ := ![1, 1, 0]

theorem mem_lw {t : Fin 3 → ℝ} {i : Fin 3} : i ∈ (show Finset (Fin 3) from lw t) ↔ t i = 1 := by
  unfold lw; simp

theorem net_DW (i : Fin 3) : DW.net i id = (ThreeClassesOfCases.D u₀).net i := by
  unfold Cases.net DW
  simp only [Fin.sum_univ_four, id]
  unfold Account.wt Account.lv Account.net worth
  simp [ThreeClassesOfCases.D]
  ring

theorem net_DS (i : Fin 3) : DS.net i id = 1 / 2 * (ThreeClassesOfCases.D u₀).net i := by
  unfold Cases.net DS
  simp only [Fin.sum_univ_four, id]
  unfold Account.wt Account.lv Account.net worth Account.scale
  simp [ThreeClassesOfCases.D]
  ring

theorem tells_welfare : Tells (con p0 p1) Menu (fun t => (con p0 p1).welfare (lw t)) DW.val := by
  refine ⟨fun _ => 1, fun _ φ => (9 - 265 / 100 * u₀) * φ 1 + 3 * φ 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun t ht φ => ?_⟩⟩
  unfold Cases.val DW
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [GoodsAndPain.valueP_eq, sum_nine]
  simp only [Fin.sum_univ_five]
  have m0 := mem_lw (t := t) (i := 0)
  have m1 := mem_lw (t := t) (i := 1)
  have m2 := mem_lw (t := t) (i := 2)
  dsimp only at m0 m1 m2
  rcases ht 0 with a | a <;> rcases ht 1 with b | b <;> rcases ht 2 with d | d <;> rw [a] at m0 <;> rw [b] at m1 <;> rw [d] at m2 <;>
    simp [loss, cl, kind, ThreeClassesOfCases.who, pr, ThreeClassesOfCases.D, Account.wt, Account.lv, a, b, d, m0, m1, m2] <;> ring_nf

theorem tells_suffering : Tells (con p0 p1) Menu (fun t => negS (con p0 p1) (lw t)) DS.val := by
  refine ⟨fun _ => 1, fun _ φ => (9 - 265 / 100 * u₀) * φ 0 + 3 * φ (-(1 / 2)), Filter.Eventually.of_forall fun T => ⟨one_pos, fun t ht φ => ?_⟩⟩
  unfold Cases.val DS
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [GoodsAndPain.valueP_eq, sum_nine]
  simp only [Fin.sum_univ_five, pain]
  have m0 := mem_lw (t := t) (i := 0)
  have m1 := mem_lw (t := t) (i := 1)
  have m2 := mem_lw (t := t) (i := 2)
  dsimp only at m0 m1 m2
  rcases ht 0 with a | a <;> rcases ht 1 with b | b <;> rcases ht 2 with d | d <;> rw [a] at m0 <;> rw [b] at m1 <;> rw [d] at m2 <;>
    simp [loss, cl, kind, ThreeClassesOfCases.who, pr, ThreeClassesOfCases.D, Account.wt, Account.lv, Account.scale, a, b, d, m0, m1, m2] <;> ring_nf

theorem lw_update (s : Fin 3 → ℝ) (i : Fin 3) : (lw (Function.update s i 1) : Finset (Fin 3)) = insert i (lw s : Finset (Fin 3)) := by
  ext j
  rw [mem_insert]
  refine (mem_lw (t := Function.update s i 1)).trans ?_
  by_cases e : j = i
  · subst e; simp
  · rw [Function.update_of_ne e]; exact ⟨fun h => Or.inr (mem_lw.2 h), fun h => mem_lw.1 (h.resolve_left e)⟩

theorem update_mem {s : Fin 3 → ℝ} (hs : s ∈ Menu) (i : Fin 3) : Function.update s i 1 ∈ Menu := fun j => by
  by_cases e : j = i
  · subst e; right; rw [Function.update_self]
  · rw [Function.update_of_ne e]; exact hs j

theorem free_iff {s : Fin 3 → ℝ} {b : Fin 5} {z : Unit} : (con p0 p1).free (lw s) b z ↔ ∀ i, b = ThreeClassesOfCases.who i → s i = 1 :=
  forall₂_congr fun _ _ => mem_lw

theorem best_mem : best ∈ Menu := fun i => by fin_cases i <;> simp [best]

theorem best_ne {i : Fin 3} (h : best i ≠ 1) : i = 2 := by
  fin_cases i
  · exact absurd rfl h
  · exact absurd rfl h
  · rfl

theorem setting : Setting (con p0 p1) lw Menu DW DS best (1 / 2) ThreeClassesOfCases.who fun _ => () where
  feas := by
    refine (Set.eq_univ_of_forall fun S => ?_ : lw '' Menu = Set.univ).symm
    refine ⟨fun i => if i ∈ (show Finset (Fin 3) from S) then 1 else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
    · refine Finset.ext fun i => mem_lw.trans ?_
      by_cases h : i ∈ (show Finset (Fin 3) from S)
      · simp [h]
      · simp [h]
  chances := fun s hs i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  wel := tells_welfare
  suf := tells_suffering
  often := fun _ => one_pos
  rate := by norm_num
  depth := fun i => by rw [net_DS, net_DW]; show 1 * _ = _ * (1 * _); ring
  tie := fun i => by
    rw [net_DW]
    fin_cases i
    · exact (first_enough (by norm_num)).ne'
    · exact second_enough.ne'
    · exact (third_short p0).ne
  mem := best_mem
  rule := fun i => by
    dsimp only
    rw [net_DW]
    fin_cases i
    · exact ⟨fun _ => rfl, fun h => absurd h (first_enough (by norm_num)).le.not_gt⟩
    · exact ⟨fun _ => rfl, fun h => absurd h second_enough.le.not_gt⟩
    · exact ⟨fun h => absurd h (third_short p0).le.not_gt, fun _ => rfl⟩
  curtails := fun s _ b z hz => by
    rw [free_iff] at hz
    push Not at hz
    obtain ⟨i, h1, h2⟩ := hz
    exact ⟨i, h2, h1, rfl⟩
  bars := fun s _ i hi hf => hi (free_iff.1 hf i rfl)
  lift_mem := fun _ hs i => update_mem hs i
  lift := fun s _ i _ => by
    have := lift_insert p0 p1 (lw s) i
    rw [← lw_update] at this
    exact this
  only_lift := fun i hi s hs hl => by
    funext j
    by_cases e : j = i
    · subst e; rw [Function.update_self]; exact free_iff.1 hl.frees j rfl
    · rw [Function.update_of_ne e]
      have h1 := hl.free_else (ThreeClassesOfCases.who j) () fun h => e (who_inj _ _ h.1)
      have h2 : ∀ v : Fin 3 → ℝ, (con p0 p1).free (lw v) (ThreeClassesOfCases.who j) () ↔ v j = 1 := fun v =>
        free_iff.trans ⟨fun h => h j rfl, fun h k hk => by rw [← who_inj _ _ hk]; exact h⟩
      rw [h2, h2] at h1
      rcases hs j with a | a <;> rcases best_mem j with b | b <;> rw [a, b] at h1 ⊢ <;> norm_num at h1
  own := fun i hi z => by
    obtain rfl := best_ne hi
    rw [level, level]
    have e : loss (lw (Function.update best 2 1)) z (ThreeClassesOfCases.who 2) = 0 := by
      unfold loss
      rw [ite_eq_right (who_not_last 2).1]
      split_ifs with a b b
      · exact absurd b.1 (who_not_last 2).2
      · rfl
      · refine absurd ?_ a
        rw [← who_inj _ _ b.1]
        exact mem_lw.2 (Function.update_self _ _ _)
      · rfl
    linarith [(loss_mem (lw best) z (ThreeClassesOfCases.who 2)).1]
  rights := fun _ _ _ => GoodsAndPain.rights _ _
  low := ⟨(0 : Fin 9), (4 : Fin 5), fun s _ z x => by
    rw [level, level, show loss (lw s) (0 : Fin 9) (4 : Fin 5) = 1 from ite_eq_left rfl]
    linarith [(loss_mem (lw best) z x).2]⟩

theorem kept_and_barred {compt : (con p0 p1).State → world.Being → Prop} {x : ℝ} :
    lw best ∈ OrderOfDecision (con p0 p1) id {l | (con p0 p1).Justified l} compt x ∧
      ∀ s ∈ Menu, s 0 = 0 ∨ s 1 = 0 → lw s ∉ OrderOfDecision (con p0 p1) id {l | (con p0 p1).Justified l} compt x := by
  refine ⟨setting.kept, fun s hs h => ?_⟩
  rcases h with h | h
  · exact setting.barred hs (i := 0) (by rw [h]; exact one_pos) (by rw [net_DW]; exact first_enough (by norm_num))
  · exact setting.barred hs (i := 1) (by rw [h]; exact one_pos) (by rw [net_DW]; exact second_enough)

end Example

namespace NearExample

open Lex.Checks.TwoOffices (world)
open GoodsAndPain

noncomputable def loss (l : Bool) (s : Fin 2) (b : Fin 5) : ℝ :=
  if (l = true ↔ s = 1) then (if b = 1 ∧ s = 1 then 1 / 2 else 0) else if b = 0 then 1 else 0

theorem loss_mem (l : Bool) (s : Fin 2) (b : Fin 5) : 0 ≤ loss l s b ∧ loss l s b ≤ 1 := by
  unfold loss; split_ifs <;> norm_num

noncomputable abbrev table : Table Bool 0 where
  pr := fun _ => 1 / 2
  pr_pos := fun _ => by norm_num
  g := fun l s b => 1 - 1 / 2 * loss l s b
  g_nonneg := fun l s b => by linarith [(loss_mem l s b).2]
  p := fun l s b => 1 / 2 * loss l s b
  p_nonneg := fun l s b => by linarith [(loss_mem l s b).1]

noncomputable abbrev con : Contract world := mk table

noncomputable def D : Cases (Fin 2) (Fin 2) where
  w := fun _ => 1
  m := fun _ _ => 1
  on := ![![1, 1], ![1, 1 / 2]]
  off := ![![0, 1], ![0, 1]]

def Menu : Set (Fin 2 → ℝ) := {![0, 1], ![1, 0]}

open Classical in
noncomputable def lw (t : Fin 2 → ℝ) : con.Law := (decide (t 1 = 1) : Bool)

theorem level (l : Bool) (s : Fin 2) (b : Fin 5) : con.welfare l s b = 1 - loss l s b := by
  show _ - _ = _
  ring

theorem tells : Tells con Menu (fun t => con.welfare (lw t)) D.val := by
  refine ⟨fun _ => 1 / 2, fun _ φ => 3 * φ 1, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun t ht φ => ?_⟩⟩
  unfold Cases.val D
  rw [GoodsAndPain.valueP_eq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_five]
  rcases ht with rfl | rfl
  · have e : lw ![0, 1] = true := by simp [lw]
    rw [e]; simp [loss]; ring_nf
  · have e : lw ![1, 0] = false := by simp [lw]
    rw [e]; simp [loss]; ring_nf

theorem more_near : D.MoreNear 0 1 (fun _ : Unit => 1) (fun _ => 1) (fun _ => 1 / 2) := by
  refine ⟨fun φ => ?_, fun _ => zero_le_one, fun _ => by norm_num, (), one_pos, by norm_num⟩
  unfold Cases.net D
  simp [Fin.sum_univ_two]
  ring_nf

theorem rejected : ¬ con.Justified (lw ![0, 1]) := by
  refine near_not_justified_whole tells (fun _ _ => Set.mem_univ _) more_near (by decide) one_pos rfl (by simp) (by simp) (Or.inl rfl) (Or.inr ?_)
  show _ = _
  funext i
  fin_cases i <;> simp

end NearExample

end Lex.OneRuleForForce
