import Lex.BareShare

open Finset

set_option linter.unusedSectionVars false

namespace Lex.BareQuota

open BareShare

section Lists

variable {ι : Type*} {I G : Finset ι} {w a b : ι → ℝ} {m : ℝ}

open Classical in

noncomputable def lossUpTo (I : Finset ι) (w a b : ι → ℝ) (c : ℝ) : ℝ := ∑ j ∈ I with b j < a j, w j * min (a j - b j) c

open Classical in

noncomputable def toll (I : Finset ι) (w a b : ι → ℝ) : ℝ := ∑ j ∈ I with b j < a j, w j * (a j - b j)

theorem exists_level (hstart : ∀ i ∈ G, ∀ j ∈ I, b j < a j → a i ≤ b j) :
    ∃ L, (∀ i ∈ G, a i ≤ L) ∧ ∀ j ∈ I, b j < a j → L ≤ b j := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ a hG
    exact ⟨a i, hmax, fun j hj hj' => hstart i hi j hj hj'⟩
  · by_cases hB : (I.filter fun i => b i < a i).Nonempty
    · obtain ⟨j, -, hmin⟩ := Finset.exists_min_image _ b hB
      exact ⟨b j, fun i hi => absurd ⟨i, hi⟩ hG, fun i hi hi' => hmin i (Finset.mem_filter.2 ⟨hi, hi'⟩)⟩
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hG, fun i hi hi' => absurd ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩ hB⟩

theorem le_of_pointwise {f g l : ι → ℝ} (hGI : G ⊆ I) (hG : ∀ i ∈ G, a i ≤ b i) (hg : ∀ i ∈ G, g i ≤ f i)
    (hl : ∀ j ∈ I, b j < a j → -l j ≤ f j) (h0 : ∀ i ∈ I, a i ≤ b i → 0 ≤ f i) [DecidablePred fun j => b j < a j] :
    ∑ i ∈ G, g i - ∑ j ∈ I with b j < a j, l j ≤ ∑ i ∈ I, f i := by
  classical
  have hpt : ∀ i ∈ I, (if i ∈ G then g i else 0) - (if b i < a i then l i else 0) ≤ f i := by
    intro i hi
    by_cases h1 : i ∈ G
    · rw [ite_eq_left h1, ite_eq_right (not_lt.2 (hG i h1)), sub_zero]; exact hg i h1
    · rw [ite_eq_right h1, zero_sub]
      by_cases h2 : b i < a i
      · rw [ite_eq_left h2]; exact hl i hi h2
      · rw [ite_eq_right h2, neg_zero]; exact h0 i hi (not_lt.1 h2)
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hGI, ← Finset.sum_filter] at hs
  exact hs

theorem le_of_counted (hw : ∀ i ∈ I, 0 ≤ w i) (hGI : G ⊆ I) (hG : ∀ i ∈ G, a i ≤ b i)
    (hstart : ∀ i ∈ G, ∀ j ∈ I, b j < a j → a i ≤ b j)
    (h : ∀ c, 0 ≤ c → lossUpTo I w a b c ≤ ∑ i ∈ G, w i * min (b i - a i) c) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i) := by
  classical
  obtain ⟨L, h1, h2⟩ := exists_level hstart
  have hB : ∀ j ∈ I.filter (fun j => b j < a j), |b j - a j| = a j - b j := fun j hj => by
    rw [abs_of_neg (sub_neg.2 (Finset.mem_filter.1 hj).2)]; ring
  have hA : ∀ i ∈ G, |b i - a i| = b i - a i := fun i hi => abs_of_nonneg (sub_nonneg.2 (hG i hi))
  have key := (caps_iff (A := G) (B := I.filter fun j => b j < a j) (w := w) (s := fun i => |b i - a i|) (L := L)
    (fun _ => abs_nonneg _)).2 (fun c hc => by
      have e1 : ∑ i ∈ I.filter (fun j => b j < a j), w i * min |b i - a i| c = lossUpTo I w a b c :=
        Finset.sum_congr rfl fun j hj => by rw [hB j hj]
      have e2 : ∑ i ∈ G, w i * min |b i - a i| c = ∑ i ∈ G, w i * min (b i - a i) c :=
        Finset.sum_congr rfl fun i hi => by rw [hA i hi]
      rw [e1, e2]; exact h c hc) φ hφ
  have hp := le_of_pointwise (I := I) (a := a) (b := b) (f := fun i => w i * φ (b i) - w i * φ (a i))
    (g := fun i => w i * φ (L + |b i - a i|) - w i * φ L) (l := fun i => w i * φ (L + |b i - a i|) - w i * φ L) hGI hG
    (fun i hi => by
      rw [← mul_sub, ← mul_sub, hA i hi]
      refine mul_le_mul_of_nonneg_left ?_ (hw i (hGI hi))
      have := step_le hφ (h1 i hi) (sub_nonneg.2 (hG i hi))
      rwa [show a i + (b i - a i) = b i by ring] at this)
    (fun j hj hj' => by
      rw [← mul_sub, ← mul_sub, ← mul_neg, hB j (Finset.mem_filter.2 ⟨hj, hj'⟩)]
      refine mul_le_mul_of_nonneg_left ?_ (hw j hj)
      have := step_le hφ (h2 j hj hj') (sub_nonneg.2 hj'.le)
      rw [show b j + (a j - b j) = a j by ring] at this
      linarith)
    (fun i hi hi' => by
      rw [← mul_sub]; exact mul_nonneg (hw i hi) (sub_nonneg.2 (hφ.1 hi')))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hp
  linarith

theorem sup_of_counted (hw : ∀ i ∈ I, 0 ≤ w i) (hGI : G ⊆ I) (hG : ∀ i ∈ G, a i ≤ b i)
    (hstart : ∀ i ∈ G, ∀ j ∈ I, b j < a j → a i ≤ b j)
    (h : ∀ c, 0 ≤ c → lossUpTo I w a b c ≤ ∑ i ∈ G, w i * min (b i - a i) c)
    {c : ℝ} (hc : 0 ≤ c) (hlt : lossUpTo I w a b c < ∑ i ∈ G, w i * min (b i - a i) c) :
    (∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (a i) ≤ ∑ i ∈ I, w i * φ (b i)) ∧
      ∃ φ, Chooser φ ∧ ∑ i ∈ I, w i * φ (a i) < ∑ i ∈ I, w i * φ (b i) := by
  classical
  refine ⟨fun φ hφ => le_of_counted hw hGI hG hstart h hφ, ?_⟩
  obtain ⟨L, h1, h2⟩ := exists_level hstart
  refine ⟨_, chooser_min (L + c), ?_⟩
  have hp := le_of_pointwise (I := I) (a := a) (b := b) (f := fun i => w i * min (b i) (L + c) - w i * min (a i) (L + c))
    (g := fun i => w i * min (b i - a i) c) (l := fun i => w i * min (a i - b i) c) hGI hG
    (fun i hi => by
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hw i (hGI hi))
      have e := h1 i hi
      have e' := hG i hi
      rw [min_eq_left (show a i ≤ L + c by linarith)]
      rcases le_total (b i) (L + c) with h3 | h3
      · rw [min_eq_left h3]; exact min_le_left _ _
      · rw [min_eq_right h3]; linarith [min_le_right (b i - a i) c])
    (fun j hj hj' => by
      rw [← mul_sub, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (hw j hj)
      have e := h2 j hj hj'
      rcases le_total (b j) (L + c) with h3 | h3
      · rw [min_eq_left h3]
        rcases le_total (a j) (L + c) with h4 | h4
        · rw [min_eq_left h4, min_eq_left (show a j - b j ≤ c by linarith)]; linarith
        · rw [min_eq_right h4]
          have : L + c - b j ≤ min (a j - b j) c := le_min (by linarith) (by linarith)
          linarith
      · rw [min_eq_right h3, min_eq_right (show L + c ≤ a j by linarith), sub_self]
        have : 0 ≤ min (a j - b j) c := le_min (by linarith) hc
        linarith)
    (fun i hi hi' => by
      rw [← mul_sub]; exact mul_nonneg (hw i hi) (sub_nonneg.2 (min_le_min_right _ hi')))
  rw [Finset.sum_sub_distrib] at hp
  have : lossUpTo I w a b c = ∑ j ∈ I with b j < a j, w j * min (a j - b j) c := rfl
  linarith

theorem of_count (hw : ∀ i ∈ I, 0 ≤ w i) (hGI : G ⊆ I) (hm : 0 < m) (hG : ∀ i ∈ G, m ≤ b i - a i)
    (h1 : up I w b a ≤ ∑ i ∈ G, w i) (h2 : toll I w a b ≤ m * ∑ i ∈ G, w i) :
    (∀ c, 0 ≤ c → lossUpTo I w a b c ≤ ∑ i ∈ G, w i * min (b i - a i) c) ∧
      (up I w b a < ∑ i ∈ G, w i ∨ toll I w a b < m * ∑ i ∈ G, w i →
        lossUpTo I w a b m < ∑ i ∈ G, w i * min (b i - a i) m) := by
  classical
  have hl1 : ∀ c, lossUpTo I w a b c ≤ c * up I w b a := fun c => by
    unfold lossUpTo up
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw j (Finset.mem_filter.1 hj).1)
  have hl2 : ∀ c, lossUpTo I w a b c ≤ toll I w a b := fun c =>
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw j (Finset.mem_filter.1 hj).1)
  have hg : ∀ c, min m c * ∑ i ∈ G, w i ≤ ∑ i ∈ G, w i * min (b i - a i) c := fun c => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (min_le_min_right _ (hG i hi)) (hw i (hGI hi))
  constructor
  · intro c hc
    refine le_trans ?_ (hg c)
    rcases le_total m c with hmc | hmc
    · rw [min_eq_left hmc]; exact (hl2 c).trans h2
    · rw [min_eq_right hmc]; exact (hl1 c).trans (mul_le_mul_of_nonneg_left h1 hc)
  · intro h
    refine lt_of_lt_of_le ?_ (hg m)
    rw [min_self]
    rcases h with h | h
    · exact (hl1 m).trans_lt (mul_lt_mul_of_pos_left h hm)
    · exact (hl2 m).trans_lt h

variable {A B : Finset ι} {s : ι → ℝ} {L : ℝ}

theorem count_iff (hwB : ∀ i ∈ B, 0 ≤ w i) (hwA : ∀ i ∈ A, 0 ≤ w i) (hm : 0 < m) (hs : ∀ i ∈ B, 0 < s i) :
    (∀ φ, Chooser φ → ∑ i ∈ A, w i * φ L + ∑ i ∈ B, w i * φ (L + s i) ≤
        ∑ i ∈ A, w i * φ (L + m) + ∑ i ∈ B, w i * φ L) ↔
      ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i ∧ ∑ i ∈ B, w i * s i ≤ m * ∑ i ∈ A, w i := by
  classical
  constructor
  · intro h
    constructor
    · obtain ⟨e, he, heB⟩ : ∃ e, 0 < e ∧ e ≤ m ∧ ∀ i ∈ B, e ≤ s i := by
        by_cases hB : B.Nonempty
        · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image B s hB
          exact ⟨min m (s j), lt_min hm (hs j hj), min_le_left _ _, fun i hi => (min_le_right _ _).trans (hmin i hi)⟩
        · exact ⟨m, hm, le_rfl, fun i hi => absurd ⟨i, hi⟩ hB⟩
      have := h _ (chooser_min (L + e))
      have e1 : ∑ i ∈ B, w i * min (L + s i) (L + e) = ∑ i ∈ B, w i * (L + e) :=
        Finset.sum_congr rfl fun i hi => by rw [min_eq_right (by linarith [heB.2 i hi])]
      rw [e1, min_eq_left (show L ≤ L + e by linarith), min_eq_right (show L + e ≤ L + m by linarith [heB.1]),
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at this
      nlinarith
    · have := h id chooser_id
      simp only [id, mul_add, Finset.sum_add_distrib] at this
      rw [← Finset.sum_mul A w m] at this
      linarith
  · rintro ⟨h1, h2⟩ φ hφ

    let I : Finset (ι ⊕ ι) := A.disjSum B
    let W : ι ⊕ ι → ℝ := Sum.elim w w
    let a : ι ⊕ ι → ℝ := Sum.elim (fun _ => L) fun i => L + s i
    let b : ι ⊕ ι → ℝ := Sum.elim (fun _ => L + m) fun _ => L
    have hW : ∀ i ∈ I, 0 ≤ W i := by
      intro i hi
      rcases Finset.mem_disjSum.1 hi with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact hwA x hx
      · exact hwB x hx
    have hfl : I.filter (fun j => b j < a j) = B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext j
      rcases j with x | x
      · simp [I, a, b, hm.le]
      · simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, I, a, b, Finset.inr_mem_disjSum, Sum.elim_inr]
        constructor
        · rintro ⟨hx, -⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          obtain rfl := Sum.inr_injective hyx
          exact ⟨hy, by linarith [hs y hy]⟩
    have hG : A.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ I := fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hj
      exact Finset.inl_mem_disjSum.2 hx
    have hg : ∀ i ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩, m ≤ b i - a i := fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hj
      simp [a, b]
    have eG : ∑ i ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩, W i = ∑ i ∈ A, w i := by simp [W]
    have hc := of_count (w := W) (a := a) (b := b) hW hG hm hg
      (by rw [eG]; unfold up; rw [Finset.filter_congr_decidable, hfl]; simpa [W] using h1)
      (by rw [eG]; unfold toll; rw [Finset.filter_congr_decidable, hfl]; simpa [W, a, b] using h2)
    have := le_of_counted hW hG (fun i hi => by linarith [hg i hi]) (fun i hi j hj hj' => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hi
      rcases j with y | y
      · simp only [a, b, Sum.elim_inl] at hj'; linarith
      · simp [a, b]) hc.1 hφ
    simpa [I, W, a, b, Finset.sum_disjSum] using this

end Lists

section Vote

open ProcedureContract BareLastStep

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {m M : ℝ}

def at_ (V : Type*) [Fintype V] (ballot : Ω → Pf) (p : Pf) : Finset (Ω × V) :=
  univ.filter (fun ω => ballot ω = p) ×ˢ univ

open Classical in

noncomputable def counted (μ : Ω → ℝ) (w : V → ℝ) (ballot : Ω → Pf) (p : Pf) (G : Ω → V → Prop) : ℝ :=
  ∑ i ∈ at_ V ballot p with G i.1 i.2, μ i.1 * w i.2

noncomputable def cost (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (p : Pf) (x y : Λ) : ℝ :=
  toll (at_ V ballot p) (fun i => μ i.1 * w i.2) (fun i => u i.1 i.2 y) fun i => u i.1 i.2 x

theorem mem_at {p : Pf} {i : Ω × V} : i ∈ at_ V ballot p ↔ ballot i.1 = p := by simp [at_]

theorem worth_eq (φ : ℝ → ℝ) (p : Pf) (z : Λ) :
    worth μ w u ballot φ p z = ∑ i ∈ at_ V ballot p, μ i.1 * w i.2 * φ (u i.1 i.2 z) := by
  unfold worth at_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem beatsOn_of_counted (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hm : 0 < m) {G : Ω → V → Prop}
    (hG : ∀ ω v, ballot ω = p → G ω v → u ω v y + m ≤ u ω v x)
    (hstart : ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G ω v → u ω' v' x < u ω' v' y → u ω v y ≤ u ω' v' x)
    (h1 : behind μ w u ballot p y x ≤ counted μ w ballot p G) (h2 : cost μ w u ballot p x y ≤ m * counted μ w ballot p G)
    (h3 : behind μ w u ballot p y x < counted μ w ballot p G ∨ cost μ w u ballot p x y < m * counted μ w ballot p G) :
    BeatsOn μ w u ballot p x y := by
  classical
  have hW : ∀ i ∈ at_ V ballot p, 0 ≤ μ i.1 * w i.2 := fun i _ => mul_nonneg (hμ _) (hw _)
  have hG' : ∀ i ∈ (at_ V ballot p).filter (fun i => G i.1 i.2), ballot i.1 = p ∧ G i.1 i.2 := fun i hi =>
    ⟨mem_at.1 (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
  have hc := of_count (I := at_ V ballot p) (G := (at_ V ballot p).filter fun i => G i.1 i.2)
    (w := fun i => μ i.1 * w i.2) (a := fun i => u i.1 i.2 y) (b := fun i => u i.1 i.2 x) hW (Finset.filter_subset _ _) hm
    (fun i hi => by linarith [hG i.1 i.2 (hG' i hi).1 (hG' i hi).2]) h1 h2
  have hs := sup_of_counted hW (Finset.filter_subset _ _)
    (fun i hi => by linarith [hG i.1 i.2 (hG' i hi).1 (hG' i hi).2])
    (fun i hi j hj hj' => hstart i.1 i.2 j.1 j.2 (hG' i hi).1 (mem_at.1 hj) (hG' i hi).2 hj') hc.1 hm.le (hc.2 h3)
  exact ⟨fun φ hφ => by rw [worth_eq, worth_eq]; exact hs.1 φ hφ,
    hs.2.imp fun φ h => ⟨h.1, by rw [worth_eq, worth_eq]; exact h.2⟩⟩

theorem must_adopt_of_counted (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x : Λ} {m : Λ → ℝ}
    {G : Λ → Ω → V → Prop} (hm : ∀ y, y ≠ x → 0 < m y)
    (hG : ∀ y, y ≠ x → ∀ ω v, ballot ω = p → G y ω v → u ω v y + m y ≤ u ω v x)
    (hstart : ∀ y, y ≠ x → ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G y ω v → u ω' v' x < u ω' v' y →
      u ω v y ≤ u ω' v' x)
    (h1 : ∀ y, y ≠ x → behind μ w u ballot p y x ≤ counted μ w ballot p (G y))
    (h2 : ∀ y, y ≠ x → cost μ w u ballot p x y ≤ m y * counted μ w ballot p (G y))
    (h3 : ∀ y, y ≠ x → behind μ w u ballot p y x < counted μ w ballot p (G y) ∨
      cost μ w u ballot p x y < m y * counted μ w ballot p (G y)) {P : Pf → Λ}
    (hP : ∀ Q, ¬ PSup μ w u ballot Q P) : P p = x := by
  by_contra hne
  exact not_beaten hP p x (beatsOn_of_counted hμ hw (hm _ hne) (hG _ hne) (hstart _ hne) (h1 _ hne) (h2 _ hne) (h3 _ hne))

theorem beatsOn_of_share (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hm : 0 < m) (hmM : m ≤ M)
    {G : Ω → V → Prop} (hG : ∀ ω v, ballot ω = p → G ω v → u ω v y + m ≤ u ω v x)
    (hstart : ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G ω v → u ω' v' x < u ω' v' y → u ω v y ≤ u ω' v' x)
    (hM : cost μ w u ballot p x y ≤ M * behind μ w u ballot p y x)
    (h : M * behind μ w u ballot p y x < m * counted μ w ballot p G) : BeatsOn μ w u ballot p x y := by
  classical
  have h0 : 0 ≤ counted μ w ballot p G := Finset.sum_nonneg fun i _ => mul_nonneg (hμ _) (hw _)
  refine beatsOn_of_counted hμ hw hm hG hstart ?_ (hM.trans h.le) (Or.inr (hM.trans_lt h))
  exact le_of_mul_le_mul_left (h.le.trans (mul_le_mul_of_nonneg_right hmM h0)) (hm.trans_le hmM)

theorem must_adopt_of_share (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x : Λ} (hm : 0 < m) (hmM : m ≤ M)
    {G : Λ → Ω → V → Prop} (hG : ∀ y, y ≠ x → ∀ ω v, ballot ω = p → G y ω v → u ω v y + m ≤ u ω v x)
    (hstart : ∀ y, y ≠ x → ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G y ω v → u ω' v' x < u ω' v' y →
      u ω v y ≤ u ω' v' x)
    (hM : ∀ y, y ≠ x → cost μ w u ballot p x y ≤ M * behind μ w u ballot p y x)
    (h : ∀ y, y ≠ x → M * behind μ w u ballot p y x < m * counted μ w ballot p (G y)) {P : Pf → Λ}
    (hP : ∀ Q, ¬ PSup μ w u ballot Q P) : P p = x := by
  by_contra hne
  exact not_beaten hP p x (beatsOn_of_share hμ hw hm hmM (hG _ hne) (hstart _ hne) (hM _ hne) (h _ hne))

theorem beatsOn_of_votes (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hm : 0 < m) (hmM : m ≤ M)
    {Y : V → Prop} {G : Ω → V → Prop} (hG : ∀ ω v, ballot ω = p → G ω v → u ω v y + m ≤ u ω v x)
    (hstart : ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G ω v → u ω' v' x < u ω' v' y → u ω v y ≤ u ω' v' x)
    (hM : cost μ w u ballot p x y ≤ M * behind μ w u ballot p y x) {e : ℝ}
    (he : counted μ w ballot p (fun ω v => Y v ∧ ¬ G ω v) ≤ e)
    (h : M * (counted μ w ballot p (fun _ v => ¬ Y v) + e) < m * (counted μ w ballot p (fun _ v => Y v) - e)) :
    BeatsOn μ w u ballot p x y := by
  classical
  have hW : ∀ i : Ω × V, 0 ≤ μ i.1 * w i.2 := fun i => mul_nonneg (hμ _) (hw _)
  have hc : ∀ G : Ω → V → Prop, counted μ w ballot p G = ∑ i ∈ at_ V ballot p, if G i.1 i.2 then μ i.1 * w i.2 else 0 :=
    fun G => by unfold counted; rw [Finset.sum_filter]
  have hb : behind μ w u ballot p y x =
      ∑ i ∈ at_ V ballot p, if u i.1 i.2 x < u i.1 i.2 y then μ i.1 * w i.2 else 0 := by
    unfold behind up at_; rw [Finset.sum_filter]
  have h1 : counted μ w ballot p (fun _ v => Y v) - e ≤ counted μ w ballot p G := by
    have : counted μ w ballot p (fun _ v => Y v) ≤ counted μ w ballot p G + counted μ w ballot p (fun ω v => Y v ∧ ¬ G ω v) := by
      rw [hc, hc, hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h1 : Y i.2 <;> by_cases h2 : G i.1 i.2 <;> simp [h1, h2, hW i]
    linarith
  have h2 : behind μ w u ballot p y x ≤ counted μ w ballot p (fun _ v => ¬ Y v) + e := by
    have : behind μ w u ballot p y x ≤
        counted μ w ballot p (fun _ v => ¬ Y v) + counted μ w ballot p (fun ω v => Y v ∧ ¬ G ω v) := by
      rw [hb, hc, hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h3 : u i.1 i.2 x < u i.1 i.2 y
      · have h4 : ¬ G i.1 i.2 := fun h4 => by linarith [hG i.1 i.2 (mem_at.1 hi) h4]
        by_cases h1 : Y i.2 <;> simp [h1, h3, h4]
      · by_cases h1 : Y i.2 <;> by_cases h4 : G i.1 i.2 <;> simp [h1, h3, h4, hW i]
    linarith
  refine beatsOn_of_share hμ hw hm hmM hG hstart hM ?_
  calc M * behind μ w u ballot p y x ≤ M * (counted μ w ballot p (fun _ v => ¬ Y v) + e) :=
        mul_le_mul_of_nonneg_left h2 (hm.le.trans hmM)
    _ < m * (counted μ w ballot p (fun _ v => Y v) - e) := h
    _ ≤ m * counted μ w ballot p G := mul_le_mul_of_nonneg_left h1 hm.le

theorem must_adopt_of_votes (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y)
    (hm : 0 < m) (hmM : m ≤ M) {Y : V → Prop} {G : Ω → V → Prop}
    (hG : ∀ ω v, ballot ω = p → G ω v → u ω v y + m ≤ u ω v x)
    (hstart : ∀ ω v ω' v', ballot ω = p → ballot ω' = p → G ω v → u ω' v' x < u ω' v' y → u ω v y ≤ u ω' v' x)
    (hM : cost μ w u ballot p x y ≤ M * behind μ w u ballot p y x) {e : ℝ}
    (he : counted μ w ballot p (fun ω v => Y v ∧ ¬ G ω v) ≤ e)
    (h : M * (counted μ w ballot p (fun _ v => ¬ Y v) + e) < m * (counted μ w ballot p (fun _ v => Y v) - e))
    {P : Pf → Λ} (hP : ∀ Q, ¬ PSup μ w u ballot Q P) : P p = x := by
  rcases hΛ (P p) with h1 | h1
  · exact h1
  · exact absurd (beatsOn_of_votes hμ hw hm hmM hG hstart hM he h) (h1 ▸ not_beaten hP p x)

theorem must_adopt_iff {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y) (hxy : x ≠ y) (p : Pf) :
    (∀ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) → P p = x) ↔ BeatsOn μ w u ballot p x y := by
  have h := either_iff (μ := μ) (w := w) (u := u) (ballot := ballot) (fun z => (hΛ z).symm) p
  constructor
  · intro ha
    by_contra hb
    obtain ⟨P, hP, hy⟩ := h.2 hb
    exact hxy ((ha P hP).symm.trans hy)
  · intro hb P hP
    exact (hΛ (P p)).resolve_right fun hy => h.1 ⟨P, hP, hy⟩ hb

theorem never_required (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} {k : ℝ} {ω : Ω} {v : V}
    (hω : ballot ω = p) (hμω : 0 < μ ω) (hwv : 0 < w v) (hl : u ω v x < u ω v y) (hk : u ω v x < k)
    (hgain : ∀ ω' v', ballot ω' = p → u ω' v' y < u ω' v' x → k ≤ u ω' v' y) : ¬ BeatsOn μ w u ballot p x y := by
  intro h
  have h1 := h.1 _ (chooser_min k)
  rw [worth_eq, worth_eq] at h1
  refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun i hi => ?_) ⟨(ω, v), mem_at.2 hω, ?_⟩))
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ _) (hw _))
    rcases le_or_gt (u i.1 i.2 x) (u i.1 i.2 y) with h2 | h2
    · exact min_le_min_right _ h2
    · rw [min_eq_right (hgain i.1 i.2 (mem_at.1 hi) h2)]; exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ (mul_pos hμω hwv)
    show min (u ω v x) k < min (u ω v y) k
    rw [min_eq_left hk.le]; exact lt_min hl hk

theorem open_of_level (hμ : ∀ ω, 0 ≤ μ ω) (hw : ∀ v, 0 ≤ w v) {p : Pf} {x y : Λ} (hΛ : ∀ z, z = x ∨ z = y) {k : ℝ}
    {ω : Ω} {v : V} (hω : ballot ω = p) (hμω : 0 < μ ω) (hwv : 0 < w v) (hl : u ω v x < u ω v y) (hk : u ω v x < k)
    (hgain : ∀ ω' v', ballot ω' = p → u ω' v' y < u ω' v' x → k ≤ u ω' v' y)
    (hsum : worth μ w u ballot id p y < worth μ w u ballot id p x) :
    (∃ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) ∧ P p = x) ∧
      ∃ P : Pf → Λ, (∀ Q, ¬ PSup μ w u ballot Q P) ∧ P p = y :=
  both_permitted hΛ (fun h => absurd (h.1 id chooser_id) (not_le.2 hsum)) (never_required hμ hw hω hμω hwv hl hk hgain)

theorem worth_zero {p : Pf} (h : ∀ ω, ballot ω = p → μ ω = 0) (φ : ℝ → ℝ) (z : Λ) : worth μ w u ballot φ p z = 0 := by
  rw [worth_eq]
  exact Finset.sum_eq_zero fun i hi => by rw [h i.1 (mem_at.1 hi), zero_mul, zero_mul]

theorem decided_iff (hμ : ∀ ω, 0 ≤ μ ω) {d : Pf → Λ}
    (h : ∀ p, (∃ ω, ballot ω = p ∧ 0 < μ ω) → ∀ z, z ≠ d p → BeatsOn μ w u ballot p (d p) z) (P : Pf → Λ) :
    (∀ Q, ¬ PSup μ w u ballot Q P) ↔ ∀ p, (∃ ω, ballot ω = p ∧ 0 < μ ω) → P p = d p := by
  constructor
  · intro hP p hp
    by_contra hne
    exact not_beaten hP p (d p) (h p hp _ hne)
  · intro hP Q hQ
    rw [psup_iff] at hQ
    obtain ⟨-, φ, hlt⟩ := hQ
    refine absurd hlt (not_lt.2 (Finset.sum_le_sum fun p _ => ?_))
    show worth μ w u ballot φ.1 p (Q p) ≤ worth μ w u ballot φ.1 p (P p)
    by_cases hp : ∃ ω, ballot ω = p ∧ 0 < μ ω
    · rw [hP p hp]
      rcases eq_or_ne (Q p) (d p) with h1 | h1
      · rw [h1]
      · exact (h p hp _ h1).1 φ.1 φ.2
    · have h0 : ∀ ω, ballot ω = p → μ ω = 0 := fun ω hω => le_antisymm (not_lt.1 fun h1 => hp ⟨ω, hω, h1⟩) (hμ ω)
      rw [worth_zero h0, worth_zero h0]

theorem psup_iff_levels (Q P : Pf → Λ) : PSup μ w u ballot Q P ↔
    (∀ i : Ω × V, ∀ R ∈ ({P, Q} : Set (Pf → Λ)), pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) P ≤
        pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) Q) ∧
      ∃ i : Ω × V, ∃ R ∈ ({P, Q} : Set (Pf → Λ)), pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) P <
        pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) Q := by
  classical
  unfold PSup
  simp_rw [pval_eq_prod]
  have hmem : ∀ {q : ℝ → Prop}, (∀ t ∈ (univ : Finset (Ω × V)).image (fun i => u i.1 i.2 (Q (ballot i.1))) ∪
      (univ : Finset (Ω × V)).image (fun i => u i.1 i.2 (P (ballot i.1))), q t) ↔
      ∀ i : Ω × V, ∀ R ∈ ({P, Q} : Set (Pf → Λ)), q (u i.1 i.2 (R (ballot i.1))) := by
    intro q
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro h i R (rfl | rfl)
      · exact h _ (Or.inr ⟨i, rfl⟩)
      · exact h _ (Or.inl ⟨i, rfl⟩)
    · rintro h t (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact h i Q (Or.inr rfl)
      · exact h i P (Or.inl rfl)
  refine and_congr ?_ ?_
  · rw [StopLoss.chooser_le_iff_stopLoss_of_breakpoints]
    exact hmem (q := fun t => ∑ i : Ω × V, μ i.1 * w i.2 * min (u i.1 i.2 (P (ballot i.1))) t ≤
      ∑ i : Ω × V, μ i.1 * w i.2 * min (u i.1 i.2 (Q (ballot i.1))) t)
  · rw [StopLoss.exists_chooser_lt_iff]
    have := not_congr (hmem (q := fun t => ¬ ∑ i : Ω × V, μ i.1 * w i.2 * min (u i.1 i.2 (P (ballot i.1))) t <
      ∑ i : Ω × V, μ i.1 * w i.2 * min (u i.1 i.2 (Q (ballot i.1))) t))
    push Not at this
    simpa only [exists_prop] using this

theorem unrejected_iff_levels (P : Pf → Λ) : (∀ Q, ¬ PSup μ w u ballot Q P) ↔
    ∀ Q, ¬ ((∀ i : Ω × V, ∀ R ∈ ({P, Q} : Set (Pf → Λ)), pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) P ≤
        pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) Q) ∧
      ∃ i : Ω × V, ∃ R ∈ ({P, Q} : Set (Pf → Λ)), pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) P <
        pval μ w u ballot (fun z => min z (u i.1 i.2 (R (ballot i.1)))) Q) :=
  forall_congr' fun Q => not_congr (psup_iff_levels Q P)

end Vote

end Lex.BareQuota

#print axioms Lex.BareQuota.le_of_counted
#print axioms Lex.BareQuota.sup_of_counted
#print axioms Lex.BareQuota.count_iff
#print axioms Lex.BareQuota.must_adopt_of_counted
#print axioms Lex.BareQuota.must_adopt_of_share
#print axioms Lex.BareQuota.must_adopt_of_votes
#print axioms Lex.BareQuota.must_adopt_iff
#print axioms Lex.BareQuota.never_required
#print axioms Lex.BareQuota.open_of_level
#print axioms Lex.BareQuota.decided_iff
#print axioms Lex.BareQuota.unrejected_iff_levels
