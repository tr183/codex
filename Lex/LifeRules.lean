import Lex.FiniteLots
import Lex.MenuModels
import Lex.Unverifiable
import Lex.VeilChoices

namespace Lex.LifeRules

open Finset Filter Contract FiniteLots

def lossBelow (k a L : ℝ) : ℝ := max (k - (a - L)) 0 - max (k - a) 0

theorem min_eq_sub (x k : ℝ) : min x k = k - max (k - x) 0 := by
  rcases le_total x k with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

section Trade

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v a L : ι → ℝ} {w b H : κ → ℝ}

theorem trade_cap (k : ℝ) : (∑ i ∈ I, v i * min (a i - L i) k + ∑ j ∈ J, w j * min (b j) k) -
      (∑ i ∈ I, v i * min (a i) k + ∑ j ∈ J, w j * min (b j - H j) k) =
    ∑ j ∈ J, w j * lossBelow k (b j) (H j) - ∑ i ∈ I, v i * lossBelow k (a i) (L i) := by
  have e1 : ∑ i ∈ I, v i * min (a i - L i) k - ∑ i ∈ I, v i * min (a i) k =
      - ∑ i ∈ I, v i * lossBelow k (a i) (L i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [min_eq_sub, min_eq_sub, lossBelow]; ring
  have e2 : ∑ j ∈ J, w j * min (b j) k - ∑ j ∈ J, w j * min (b j - H j) k =
      ∑ j ∈ J, w j * lossBelow k (b j) (H j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [min_eq_sub, min_eq_sub, lossBelow]; ring
  linarith

theorem trade_iff :
    (∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (a i) + ∑ j ∈ J, w j * φ (b j - H j) ≤
      ∑ i ∈ I, v i * φ (a i - L i) + ∑ j ∈ J, w j * φ (b j)) ↔
      ∀ k, ∑ i ∈ I, v i * lossBelow k (a i) (L i) ≤ ∑ j ∈ J, w j * lossBelow k (b j) (H j) := by
  have h := weak_iff_caps (P := I.disjSum J) (w := Sum.elim v w) (x := Sum.elim (fun i => a i - L i) b)
    (y := Sum.elim a fun j => b j - H j)
  simp only [Weak, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h
  rw [h]
  refine forall_congr' fun k => ?_
  have := trade_cap (I := I) (J := J) (v := v) (a := a) (L := L) (w := w) (b := b) (H := H) k
  constructor <;> intro h' <;> linarith

theorem trade_sup_iff :
    ((∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (a i) + ∑ j ∈ J, w j * φ (b j - H j) ≤
        ∑ i ∈ I, v i * φ (a i - L i) + ∑ j ∈ J, w j * φ (b j)) ∧
      ∃ φ, Chooser φ ∧ ∑ i ∈ I, v i * φ (a i) + ∑ j ∈ J, w j * φ (b j - H j) <
        ∑ i ∈ I, v i * φ (a i - L i) + ∑ j ∈ J, w j * φ (b j)) ↔
      (∀ k, ∑ i ∈ I, v i * lossBelow k (a i) (L i) ≤ ∑ j ∈ J, w j * lossBelow k (b j) (H j)) ∧
        ∃ k, ∑ i ∈ I, v i * lossBelow k (a i) (L i) < ∑ j ∈ J, w j * lossBelow k (b j) (H j) := by
  have h := sup_iff_caps (P := I.disjSum J) (w := Sum.elim v w) (x := Sum.elim (fun i => a i - L i) b)
    (y := Sum.elim a fun j => b j - H j)
  simp only [Sup, Weak, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h
  rw [h]
  refine and_congr (forall_congr' fun k => ?_) (exists_congr fun k => ?_)
  all_goals
    have := trade_cap (I := I) (J := J) (v := v) (a := a) (L := L) (w := w) (b := b) (H := H) k
    constructor <;> intro h' <;> linarith

theorem lossBelow_level {z L k : ℝ} (hL : 0 ≤ L) : lossBelow k z L = max (L - max (z - k) 0) 0 := by
  unfold lossBelow
  rcases le_total z k with h | h
  · rw [max_eq_left (by linarith : 0 ≤ k - (z - L)), max_eq_left (by linarith : 0 ≤ k - z),
      max_eq_right (by linarith : z - k ≤ 0), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith : k - z ≤ 0), max_eq_left (by linarith : 0 ≤ z - k), sub_zero]
    congr 1; ring

theorem one_level_iff {z : ℝ} (hL : ∀ i ∈ I, 0 ≤ L i) (hH : ∀ j ∈ J, 0 ≤ H j) :
    (∀ φ, Chooser φ → ∑ i ∈ I, v i * φ z + ∑ j ∈ J, w j * φ (z - H j) ≤
      ∑ i ∈ I, v i * φ (z - L i) + ∑ j ∈ J, w j * φ z) ↔
      ∀ d, 0 ≤ d → ∑ i ∈ I, v i * max (L i - d) 0 ≤ ∑ j ∈ J, w j * max (H j - d) 0 := by
  rw [trade_iff (a := fun _ => z) (b := fun _ => z)]
  have e : ∀ k, (∑ i ∈ I, v i * lossBelow k z (L i) = ∑ i ∈ I, v i * max (L i - max (z - k) 0) 0) ∧
      ∑ j ∈ J, w j * lossBelow k z (H j) = ∑ j ∈ J, w j * max (H j - max (z - k) 0) 0 := fun k =>
    ⟨Finset.sum_congr rfl fun i hi => by rw [lossBelow_level (hL i hi)],
      Finset.sum_congr rfl fun j hj => by rw [lossBelow_level (hH j hj)]⟩
  constructor
  · intro h d hd
    have := h (z - d)
    rwa [(e _).1, (e _).2, show z - (z - d) = d by ring, max_eq_left hd] at this
  · intro h k
    rw [(e k).1, (e k).2]
    exact h _ (le_max_right _ _)

end Trade

theorem killing_saves_iff {ι : Type*} {S K : Finset ι} {w x : ι → ℝ} {z : ℝ} (hS : ∀ i ∈ S, 0 ≤ x i)
    (hK : ∀ i ∈ K, 0 ≤ x i) :
    ((∀ φ, Chooser φ → ∑ i ∈ S, w i * φ z + ∑ i ∈ K, w i * φ (z + x i) ≤
        ∑ i ∈ S, w i * φ (z + x i) + ∑ i ∈ K, w i * φ z) ↔
      ∀ t, 0 ≤ t → ∑ i ∈ K, w i * min (x i) t ≤ ∑ i ∈ S, w i * min (x i) t) ∧
    (((∀ φ, Chooser φ → ∑ i ∈ S, w i * φ z + ∑ i ∈ K, w i * φ (z + x i) ≤
        ∑ i ∈ S, w i * φ (z + x i) + ∑ i ∈ K, w i * φ z) ∧
      ∃ φ, Chooser φ ∧ ∑ i ∈ S, w i * φ z + ∑ i ∈ K, w i * φ (z + x i) <
        ∑ i ∈ S, w i * φ (z + x i) + ∑ i ∈ K, w i * φ z) ↔
      (∀ t, 0 ≤ t → ∑ i ∈ K, w i * min (x i) t ≤ ∑ i ∈ S, w i * min (x i) t) ∧
        ∃ t, 0 ≤ t ∧ ∑ i ∈ K, w i * min (x i) t < ∑ i ∈ S, w i * min (x i) t) := by
  have low : ∀ k i, 0 ≤ x i → lossBelow k (z + x i) (x i) = min (x i) (max (k - z) 0) := fun k i h0 => by
    unfold lossBelow
    rw [add_sub_cancel_right]
    rcases le_total k z with h | h
    · rw [max_eq_right (by linarith : k - z ≤ 0), max_eq_right (by linarith : k - (z + x i) ≤ 0), min_eq_right h0,
        sub_zero]
    · rw [max_eq_left (by linarith : 0 ≤ k - z)]
      rcases le_total (x i) (k - z) with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith : 0 ≤ k - (z + x i))]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith : k - (z + x i) ≤ 0), sub_zero]
  have eK : ∀ k, ∑ i ∈ K, w i * lossBelow k (z + x i) (x i) = ∑ i ∈ K, w i * min (x i) (max (k - z) 0) := fun k =>
    Finset.sum_congr rfl fun i hi => by rw [low k i (hK i hi)]
  have eS : ∀ k, ∑ i ∈ S, w i * lossBelow k (z + x i) (x i) = ∑ i ∈ S, w i * min (x i) (max (k - z) 0) := fun k =>
    Finset.sum_congr rfl fun i hi => by rw [low k i (hS i hi)]
  have hall : (∀ k, ∑ i ∈ K, w i * min (x i) (max (k - z) 0) ≤ ∑ i ∈ S, w i * min (x i) (max (k - z) 0)) ↔
      ∀ t, 0 ≤ t → ∑ i ∈ K, w i * min (x i) t ≤ ∑ i ∈ S, w i * min (x i) t :=
    ⟨fun h t ht => by simpa only [add_sub_cancel_left, max_eq_left ht] using h (z + t), fun h k => h _ (le_max_right _ _)⟩
  have hex : (∃ k, ∑ i ∈ K, w i * min (x i) (max (k - z) 0) < ∑ i ∈ S, w i * min (x i) (max (k - z) 0)) ↔
      ∃ t, 0 ≤ t ∧ ∑ i ∈ K, w i * min (x i) t < ∑ i ∈ S, w i * min (x i) t :=
    ⟨fun ⟨k, hk⟩ => ⟨_, le_max_right _ _, hk⟩,
      fun ⟨t, ht, h⟩ => ⟨z + t, by simpa only [add_sub_cancel_left, max_eq_left ht] using h⟩⟩
  have t1 := trade_iff (I := K) (J := S) (v := w) (a := fun i => z + x i) (L := x) (w := w) (b := fun i => z + x i) (H := x)
  have t2 := trade_sup_iff (I := K) (J := S) (v := w) (a := fun i => z + x i) (L := x) (w := w) (b := fun i => z + x i)
    (H := x)
  simp only [add_sub_cancel_right, eK, eS] at t1 t2
  rw [hall] at t1 t2
  rw [hex] at t2
  have c : ∀ φ : ℝ → ℝ, (∑ i ∈ S, w i * φ z + ∑ i ∈ K, w i * φ (z + x i) =
      ∑ i ∈ K, w i * φ (z + x i) + ∑ i ∈ S, w i * φ z) ∧ ∑ i ∈ S, w i * φ (z + x i) + ∑ i ∈ K, w i * φ z =
      ∑ i ∈ K, w i * φ z + ∑ i ∈ S, w i * φ (z + x i) := fun φ => ⟨add_comm _ _, add_comm _ _⟩
  simp only [fun φ : ℝ → ℝ => (c φ).1, fun φ : ℝ → ℝ => (c φ).2]
  exact ⟨t1, t2⟩

section Status

variable {ι : Type*} {I : Finset ι} {π b H : ι → ℝ} {a L : ℝ}

theorem status_attack_iff :
    (∀ φ, Chooser φ → φ a + ∑ i ∈ I, π i * φ (b i - H i) ≤ φ (a - L) + ∑ i ∈ I, π i * φ (b i)) ↔
      ∀ k, lossBelow k a L ≤ ∑ i ∈ I, π i * lossBelow k (b i) (H i) := by
  have h := trade_iff (I := (univ : Finset Unit)) (J := I) (v := fun _ => 1) (a := fun _ => a) (L := fun _ => L)
    (w := π) (b := b) (H := H)
  simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul] using h

theorem status_attack_low_iff (hπ : ∀ i ∈ I, 0 ≤ π i) (hL : 0 ≤ L) (hH : ∀ i ∈ I, 0 ≤ H i)
    (hlow : ∀ i ∈ I, b i - H i ≤ a - L) :
    (∀ φ, Chooser φ → φ a + ∑ i ∈ I, π i * φ (b i - H i) ≤ φ (a - L) + ∑ i ∈ I, π i * φ (b i)) ↔
      L ≤ ∑ i ∈ I, π i * min (H i) (a - b i + H i) := by
  rw [status_attack_iff]
  have hr : ∀ k, a - L ≤ k → ∀ i ∈ I, lossBelow k (b i) (H i) = min (H i) (k - b i + H i) := fun k hk i hi => by
    have h1 := hlow i hi
    have h2 := hH i hi
    unfold lossBelow
    rw [max_eq_left (by linarith : 0 ≤ k - (b i - H i))]
    rcases le_total (b i) k with h | h
    · rw [max_eq_left (by linarith : 0 ≤ k - b i), min_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith : k - b i ≤ 0), min_eq_right (by linarith)]; ring
  have la : lossBelow a a L = L := by
    unfold lossBelow
    rw [sub_self, max_self, max_eq_left (by linarith)]; ring
  constructor
  · intro h
    have := h a
    rwa [la, Finset.sum_congr rfl fun i hi => by rw [hr a (by linarith) i hi]] at this
  · intro h k
    have nn : ∀ i ∈ I, 0 ≤ lossBelow k (b i) (H i) := fun i hi =>
      sub_nonneg.2 (max_le_max_right 0 (by linarith [hH i hi]))
    rcases le_total k (a - L) with hk | hk
    · have : lossBelow k a L = 0 := by
        unfold lossBelow
        rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
      rw [this]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hπ i hi) (nn i hi)
    · rw [Finset.sum_congr rfl fun i hi => by rw [hr k hk i hi]]
      rcases le_total a k with hk1 | hk1
      · have : lossBelow k a L = L := by
          unfold lossBelow
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        rw [this]
        exact h.trans (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (min_le_min_left _ (by linarith)) (hπ i hi))
      · have e : lossBelow k a L = k - (a - L) := by
          unfold lossBelow
          rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
        rw [e]
        rcases hL.eq_or_lt with h0 | h0
        · have : k - (a - L) = 0 := by linarith
          rw [this]
          exact Finset.sum_nonneg fun i hi => mul_nonneg (hπ i hi) (le_min (hH i hi) (by linarith [hlow i hi]))
        · refine le_of_mul_le_mul_left ?_ h0
          rw [Finset.mul_sum]
          have s1 : (k - (a - L)) * L ≤ (k - (a - L)) * ∑ i ∈ I, π i * min (H i) (a - b i + H i) :=
            mul_le_mul_of_nonneg_left h (by linarith)
          rw [mul_comm L, Finset.mul_sum] at *
          refine s1.trans (Finset.sum_le_sum fun i hi => ?_)
          have key : (k - (a - L)) * min (H i) (a - b i + H i) ≤ L * min (H i) (k - b i + H i) := by
            have h1 := hlow i hi
            have h2 := hH i hi
            rcases le_total (H i) (k - b i + H i) with h3 | h3
            · rw [min_eq_left h3]
              nlinarith [min_le_left (H i) (a - b i + H i)]
            · rw [min_eq_right h3]
              rcases le_total (H i) (a - b i + H i) with h4 | h4
              · rw [min_eq_left h4]; nlinarith
              · rw [min_eq_right h4]; nlinarith
          have := mul_le_mul_of_nonneg_left key (hπ i hi)
          linarith

theorem status_attack_narrow (hπ : ∀ i ∈ I, 0 ≤ π i) (hH : ∀ i ∈ I, 0 ≤ H i)
    (h1 : ∀ i ∈ I, a ≤ b i) (h2 : ∀ i ∈ I, a - L ≤ b i - H i) (hlt : ∑ i ∈ I, π i * H i < L) :
    (∀ φ, Chooser φ → φ (a - L) + ∑ i ∈ I, π i * φ (b i) ≤ φ a + ∑ i ∈ I, π i * φ (b i - H i)) ∧
      id (a - L) + ∑ i ∈ I, π i * id (b i) < id a + ∑ i ∈ I, π i * id (b i - H i) := by
  have hL0 : 0 < L := (Finset.sum_nonneg fun i hi => mul_nonneg (hπ i hi) (hH i hi)).trans_lt hlt
  constructor
  · intro φ hφ
    set s := (φ a - φ (a - L)) / L with hs
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) hL0.le
    have hg : ∀ i ∈ I, φ (b i) - φ (b i - H i) ≤ s * H i := fun i hi => by
      rcases (hH i hi).eq_or_lt with h0 | h0
      · rw [← h0, sub_zero, sub_self, mul_zero]
      · have := Chooser.secant_le hφ (x₁ := a - L) (y₁ := a) (x₂ := b i - H i) (y₂ := b i) (by linarith) (by linarith)
          (h2 i hi) (h1 i hi)
        rw [hs, div_mul_eq_mul_div, le_div_iff₀ hL0]
        have e1 : a - (a - L) = L := by ring
        have e2 : b i - (b i - H i) = H i := by ring
        rw [e1, e2] at this
        linarith
    have h3 : ∑ i ∈ I, π i * φ (b i) - ∑ i ∈ I, π i * φ (b i - H i) ≤ s * ∑ i ∈ I, π i * H i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        have := mul_le_mul_of_nonneg_left (hg i hi) (hπ i hi)
        linarith
    have h4 : s * ∑ i ∈ I, π i * H i ≤ s * L := mul_le_mul_of_nonneg_left hlt.le hs0
    have h5 : s * L = φ a - φ (a - L) := div_mul_cancel₀ _ hL0.ne'
    linarith
  · simp only [id, mul_sub, Finset.sum_sub_distrib]
    linarith

end Status

section Ward

variable {W : World} {C : Contract W} {bar free : C.Law} {m n : W.Being} {a t : ℝ}

theorem ward_bar (hm : ∀ s, C.welfare free s m ≤ C.welfare bar s m) (ha : ∀ s, a ≤ C.welfare bar s n)
    (ho : ∀ s b, b ≠ m → b ≠ n → C.welfare free s b = C.welfare bar s b)
    (hlow : ∃ s, C.welfare free s m < C.welfare bar s m ∧ C.welfare free s m < a) : ¬ C.Superior free bar := by
  intro h
  obtain ⟨s₀, h1, h2⟩ := hlow
  refine not_prefers_of_cap a (fun s b => ?_) ⟨s₀, m, ?_⟩ h.1
  · by_cases hb : b = m
    · subst hb; exact min_le_min_right a (hm s)
    · by_cases hb' : b = n
      · subst hb'; rw [min_eq_right (ha s)]; exact min_le_right _ _
      · rw [ho s b hb hb']
  · rw [min_eq_left h2.le]; exact lt_min h1 h2

theorem ward_bar_alone {compt : C.State → W.Being → Prop} (hm : ∀ s, C.welfare free s m ≤ C.welfare bar s m)
    (ha : ∀ s, a ≤ C.welfare bar s n) (ho : ∀ s b, b ≠ m → b ≠ n → C.welfare free s b = C.welfare bar s b)
    (hlow : ∃ s, C.welfare free s m < C.welfare bar s m ∧ C.welfare free s m < a)
    (hσ : ∀ s b, C.suffering bar s b ≤ C.suffering free s b) (hf : FreedomTest C compt bar) (hR : RightsTest C bar)
    (hc : (∃ s b, C.suffering bar s b < C.suffering free s b) ∨ Floor C t bar ∧ ¬ Floor C t free) :
    OrderOfDecision C id {bar, free} compt t = {bar} := by
  have hp : PrefersP C (negS C bar) (negS C free) := PrefersP.of_forall fun T φ hφ =>
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg (hσ s b))) (C.weight_pos s b).le
  have sb : SufferingTest C id {bar, free} bar := OrdinalSuffering.suff_pass_pref hp
  have hx : ¬ PrefersP C (C.welfare free) (C.welfare bar) := by
    obtain ⟨s₀, h1, h2⟩ := hlow
    refine not_prefers_of_cap (l := bar) (l' := free) a (fun s b => ?_) ⟨s₀, m, ?_⟩
    · by_cases hb : b = m
      · subst hb; exact min_le_min_right a (hm s)
      · by_cases hb' : b = n
        · subst hb'; rw [min_eq_right (ha s)]; exact min_le_right _ _
        · rw [ho s b hb hb']
    · rw [min_eq_left h2.le]; exact lt_min h1 h2
  have hfl : Floor C t free → Floor C t bar := fun h s b => by
    obtain ⟨s₀, -, h2⟩ := hlow
    by_cases hb : b = m
    · subst hb; exact (h s b).trans (hm s)
    · by_cases hb' : b = n
      · subst hb'; exact ((h s₀ m).trans h2.le).trans (ha s)
      · rw [← ho s b hb hb']; exact h s b
  refine PairModels.od_left ⟨fun P hP hPf => ?_, ?_⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sb
    · exact hf
    · exact hR
    · exact hfl hPf
  · rcases hc with ⟨s₁, b₁, h⟩ | ⟨h1, h2⟩
    · refine ⟨_, (PairModels.mem_odTests C).2 (Or.inl rfl), sb, OrdinalSuffering.suff_fail_sup ⟨hp, id, chooser_id, ?_⟩ hx⟩
      filter_upwards [eventually_ge_atTop (W.gen b₁)] with T hT
      refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (neg_le_neg (hσ s b)) (C.weight_pos s b).le) ⟨s₁, C.mem_states s₁, Finset.sum_lt_sum
          (fun b _ => mul_le_mul_of_nonneg_left (neg_le_neg (hσ s₁ b)) (C.weight_pos s₁ b).le) ⟨b₁, W.mem_upto.2 hT, ?_⟩⟩
      exact mul_lt_mul_of_pos_left (neg_lt_neg h) (C.weight_pos s₁ b₁)
    · exact ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩

end Ward

open KillingRegime Unverifiable in

theorem nongrave_permission {n V U P h D : ℝ} (h0 : 0 ≤ h) (hhD : h ≤ D) (hD : 0 < D) (hV : 0 ≤ V)
    (hy : V * h + U * D ≤ P * D) : ∀ φ, Chooser φ → bv n P D φ ≤ glv n V U h D 0 φ := by
  intro φ hφ
  simp only [glv, bv, add_zero, neg_zero]
  have k := Chooser.drop_ratio hφ 0 h0 hhD
  rw [zero_sub, zero_sub] at k
  have hd : 0 ≤ φ 0 - φ (-D) := sub_nonneg.2 (hφ.1 (by linarith))
  have k1 := mul_le_mul_of_nonneg_left k hV
  have k2 := mul_le_mul_of_nonneg_right hy hd
  have k3 : D * (V * (φ 0 - φ (-h)) + U * (φ 0 - φ (-D))) ≤ D * (P * (φ 0 - φ (-D))) := by linarith
  have k4 := le_of_mul_le_mul_left k3 hD
  linarith

section Torture

variable {W : World} {C : Contract W} {ban per : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}

theorem not_superior_of_gravest {s₀ : C.State} {b₀ : W.Being}
    (h : ∀ s b, C.suffering ban s b < C.suffering per s₀ b₀) : ¬ SuperiorP C (negS C per) (negS C ban) := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := (hp.and (eventually_ge_atTop (W.gen b₀))).exists
  have hb₀ : b₀ ∈ W.upto T := W.mem_upto.2 h2
  obtain ⟨q, hq, hmax⟩ := (C.states ×ˢ W.upto T).exists_max_image (fun q => C.suffering ban q.1 q.2)
    ⟨(s₀, b₀), Finset.mem_product.2 ⟨C.mem_states s₀, hb₀⟩⟩
  have hb : ∀ s, ∀ b ∈ W.upto T, min (- C.suffering ban s b) (- C.suffering ban q.1 q.2) = - C.suffering ban q.1 q.2 :=
    fun s b hb => min_eq_right (neg_le_neg (hmax (s, b) (Finset.mem_product.2 ⟨C.mem_states s, hb⟩)))
  refine absurd (h1 _ (chooser_min (- C.suffering ban q.1 q.2))) (not_le.2 (Finset.sum_lt_sum (fun s _ =>
    Finset.sum_le_sum fun b hb' => mul_le_mul_of_nonneg_left ?_ (C.weight_pos s b).le) ⟨s₀, C.mem_states s₀,
    Finset.sum_lt_sum (fun b hb' => mul_le_mul_of_nonneg_left ?_ (C.weight_pos s₀ b).le) ⟨b₀, hb₀,
    mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)⟩⟩))
  · change min (- C.suffering per s b) _ ≤ min (- C.suffering ban s b) _
    rw [hb s b hb']; exact min_le_right _ _
  · change min (- C.suffering per s₀ b) _ ≤ min (- C.suffering ban s₀ b) _
    rw [hb s₀ b hb']; exact min_le_right _ _
  · change min (- C.suffering per s₀ b₀) _ < min (- C.suffering ban s₀ b₀) _
    rw [hb s₀ b₀ hb₀]; exact min_lt_of_left_lt (neg_lt_neg (h q.1 q.2))

theorem torture_ban_kept_iff {s₀ : C.State} {b₀ : W.Being} (h : ∀ s b, C.suffering ban s b < C.suffering per s₀ b₀)
    (hb : FreedomTest C compt ban) (hp : FreedomTest C compt per) (hR : RightsTest C ban ↔ RightsTest C per) :
    ban ∈ OrderOfDecision C id {ban, per} compt t ↔
      ¬ (SufferingTest C id {ban, per} per ∧ Floor C t per ∧ ¬ Floor C t ban) := by
  have sb : SufferingTest C id {ban, per} ban := OrdinalSuffering.suff_pass_not (not_superior_of_gravest h)
  constructor
  · rintro ⟨-, hd⟩ ⟨h1, h2, h3⟩
    refine hd per (Or.inr rfl) ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h2, h3⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h1
    · exact hp
    · exact hR.1 hPb
    · exact h2
  · intro hn
    refine ⟨Or.inl rfl, fun l hl hd => ?_⟩
    rcases hl with rfl | hl
    · obtain ⟨-, P, -, h1, h2⟩ := hd
      exact h2 h1
    · rw [Set.mem_singleton_iff.1 hl] at hd
      obtain ⟨hall, P, hP, h1, h2⟩ := hd
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact h2 sb
      · exact h2 hb
      · exact h2 (hR.2 h1)
      · exact hn ⟨hall _ ((PairModels.mem_odTests C).2 (Or.inl rfl)) sb, h1, h2⟩

theorem torture_ban_kept {s₀ s₁ : C.State} {b₀ b₁ : W.Being}
    (h : ∀ s b, C.suffering ban s b < C.suffering per s₀ b₀) (hw : ∀ s b, C.welfare per s₁ b₁ ≤ C.welfare ban s b)
    (hb : FreedomTest C compt ban) (hp : FreedomTest C compt per) (hR : RightsTest C ban ↔ RightsTest C per) :
    ban ∈ OrderOfDecision C id {ban, per} compt t :=
  (torture_ban_kept_iff h hb hp hR).2 fun hc => hc.2.2 fun s b => (hc.2.1 s₁ b₁).trans (hw s b)

end Torture

section Entrenching

open VeilChoices Catastrophe

variable {κ : Type*} {K : Finset κ} {v β : κ → ℝ} {c q : ℕ → ℝ} {p t h H : ℝ}

theorem entrenching_levels (hv : ∀ k ∈ K, 0 ≤ v k) (hK : ∃ k ∈ K, 0 < v k) (hc : ∀ n, 0 ≤ c n)
    (hW : Tendsto (mass c) atTop atTop) (hp : 0 < p) (hp1 : p ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) (hq1 : ∀ n, q n ≤ 1)
    (hq : ∀ n, 1 - q n ≤ (1 - t * p) ^ (n + 1)) (hh : 0 ≤ h) (hH : t * h < H) :
    (∀ φ, Chooser φ → ∀ᶠ T in atTop,
      ∑ k ∈ K, v k * desValue φ c q (β k) (t * h) H T ≤ ∑ k ∈ K, v k * annValue φ c (β k) T) ∧
      ∀ᶠ T in atTop, ∑ k ∈ K, v k * desValue id c q (β k) (t * h) H T < ∑ k ∈ K, v k * annValue id c (β k) T := by
  have key : ∀ k, _ := fun k => entrenching_abuse_announced (β := β k) hc hW (mul_pos ht hp)
    (by nlinarith) hq1 hq ((mul_nonneg ht.le hh).trans hH.le) hH
  constructor
  · intro φ hφ
    filter_upwards [(Filter.eventually_all_finset K).2 fun k _ => (key k).1 φ hφ] with T hT
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hT k hk) (hv k hk)
  · filter_upwards [(Filter.eventually_all_finset K).2 fun k _ => (key k).2.2] with T hT
    obtain ⟨k₀, hk₀, h0⟩ := hK
    exact Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hT k hk).le (hv k hk))
      ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hT k₀ hk₀) h0⟩

def lotValue (φ : ℝ → ℝ) (c q : ℕ → ℝ) (β t h H : ℝ) (T : ℕ) : ℝ :=
  ∑ n ∈ range (T + 1), c n * ((1 - q n) * (t * φ (β + h) + (1 - t) * φ β) +
    q n * (t * φ (β + h - H) + (1 - t) * φ (β - H)))

theorem entrenching_lot (hv : ∀ k ∈ K, 0 ≤ v k) (hK : ∃ k ∈ K, 0 < v k) (hc : ∀ n, 0 ≤ c n)
    (hW : Tendsto (mass c) atTop atTop) (hp : 0 < p) (hp1 : p ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) (hq0 : ∀ n, 0 ≤ q n)
    (hq1 : ∀ n, q n ≤ 1) (hq : ∀ n, 1 - q n ≤ (1 - t * p) ^ (n + 1)) (hh : 0 ≤ h) (hH : t * h < H) :
    (∀ φ, Chooser φ → ∀ᶠ T in atTop,
      ∑ k ∈ K, v k * lotValue φ c q (β k) t h H T ≤ ∑ k ∈ K, v k * annValue φ c (β k) T) ∧
      ∀ᶠ T in atTop, ∑ k ∈ K, v k * lotValue id c q (β k) t h H T < ∑ k ∈ K, v k * annValue id c (β k) T := by
  have le : ∀ φ, Chooser φ → ∀ T, ∑ k ∈ K, v k * lotValue φ c q (β k) t h H T ≤
      ∑ k ∈ K, v k * desValue φ c q (β k) (t * h) H T := fun φ hφ T => by
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left ?_ (hc n)) (hv k hk)
    have h1 := Chooser.jensen2 hφ (a := β k + h) (b := β k) ht.le ht1
    have h2 := Chooser.jensen2 hφ (a := β k + h - H) (b := β k - H) ht.le ht1
    rw [show t * (β k + h) + (1 - t) * β k = β k + t * h by ring] at h1
    rw [show t * (β k + h - H) + (1 - t) * (β k - H) = β k + t * h - H by ring] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hq1 n))
    have h4 := mul_le_mul_of_nonneg_left h2 (hq0 n)
    unfold lv
    linarith
  obtain ⟨h1, h2⟩ := entrenching_levels (β := β) hv hK hc hW hp hp1 ht ht1 hq1 hq hh hH
  exact ⟨fun φ hφ => (h1 φ hφ).mono fun T hT => (le φ hφ T).trans hT, h2.mono fun T hT => (le id chooser_id T).trans_lt hT⟩

theorem entrenching_needs_recurrence (T : ℕ) :
    ∑ n ∈ range (T + 1), min (if n = 0 then (0 : ℝ) else 100) 50 <
      ∑ n ∈ range (T + 1), lv (fun x => min x 50) (1 - (9 / 10) ^ (n + 1)) ((if n = 0 then (0 : ℝ) else 100) + 1)
        ((if n = 0 then (0 : ℝ) else 100) + 1 - 3) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  refine add_lt_add_of_le_of_lt (Finset.sum_le_sum fun n _ => ?_) ?_
  · unfold lv
    simp only [Nat.succ_ne_zero, ite_false]
    rw [min_eq_right (by norm_num), min_eq_right (by norm_num), min_eq_right (by norm_num)]
    linarith
  · unfold lv
    norm_num

end Entrenching

section Totals

variable {W : World} {C : Contract W} {S : Set C.Law} {l₁ : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem kept_of_totals (hl : l₁ ∈ S)
    (hv : ∀ l ∈ S, l ≠ l₁ → ∀ᶠ T in atTop, valueP C T id (A (C.welfare l)) < valueP C T id (A (C.welfare l₁)))
    (hs : ∀ l ∈ S, l ≠ l₁ → (∀ᶠ T in atTop, valueP C T id (A (negS C l)) < valueP C T id (A (negS C l₁))) ∨
      A (negS C l) = A (negS C l₁))
    (hf : FreedomTest C compt l₁) (hR : ∀ l ∈ S, AlikeReading.RightsTestR C A l → AlikeReading.RightsTestR C A l₁)
    (hfl : ∀ l ∈ S, Floor C t l → Floor C t l₁) :
    (∀ l ∈ S, ¬ SuperiorP C (A (C.welfare l)) (A (C.welfare l₁))) ∧ l₁ ∈ OrderOfDecision C A S compt t := by
  have no : ∀ {u w : C.State → W.Being → ℝ}, (∀ᶠ T in atTop, valueP C T id u < valueP C T id w) → ¬ SuperiorP C u w :=
    fun h hS => by
      obtain ⟨T, h1, h2⟩ := (h.and (hS.1.apply id chooser_id)).exists
      exact absurd h2 (not_le.2 h1)
  have hS : ∀ l ∈ S, ¬ SuperiorP C (A (negS C l)) (A (negS C l₁)) := fun l hl' => by
    by_cases e : l = l₁
    · rw [e]; exact OrdinalSuffering.not_superiorP_self _
    · rcases hs l hl' e with h | h
      · exact no h
      · rw [h]; exact OrdinalSuffering.not_superiorP_self _
  refine ⟨fun l hl' => ?_, hl, fun l hl' hd => ?_⟩
  · by_cases e : l = l₁
    · rw [e]; exact OrdinalSuffering.not_superiorP_self _
    · exact no (hv l hl' e)
  · obtain ⟨-, P, hP, h1, h2⟩ := hd
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h2 fun l' hl'' h => absurd h (hS l' hl'')
    · exact h2 hf
    · exact h2 (hR l hl' h1)
    · exact h2 (hfl l hl' h1)

end Totals

end Lex.LifeRules
