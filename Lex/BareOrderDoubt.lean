import Lex.AdmittedPriors
import Lex.PairModels
import Lex.SmallTable

namespace Lex.BareOrderDoubt

open Finset Filter Contract MinCascade

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ}

noncomputable def val (C : Contract W) (q : C.State → ℝ) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, q s * C.chance b * φ (w s b)

def WeakX (C : Contract W) (A : Finset Θ) (p : Θ → C.State → ℝ) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ θ ∈ A, ∀ φ, Chooser φ → val C (p θ) T φ w' ≤ val C (p θ) T φ w

def SupX (C : Contract W) (A : Finset Θ) (p : Θ → C.State → ℝ) (w w' : C.State → W.Being → ℝ) : Prop :=
  WeakX C A p w w' ∧ ∃ θ ∈ A, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, val C (p θ) T φ w' < val C (p θ) T φ w

theorem supX_welfare {l l' : C.Law} : SupX C A p (C.welfare l) (C.welfare l') ↔ AdmittedPriors.Beats C A p l l' := Iff.rfl

def SufferX (C : Contract W) (A : Finset Θ) (p : Θ → C.State → ℝ) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ S, SupX C A p (negS C l') (negS C l) → WeakX C A p (C.welfare l) (C.welfare l')

def FloorX (C : Contract W) (A : Finset Θ) (p : Θ → C.State → ℝ) (t : ℝ) (l : C.Law) : Prop :=
  ∀ θ ∈ A, ∀ s, 0 < p θ s → ∀ b, t ≤ C.welfare l s b

def orderX (C : Contract W) (A : Finset Θ) (p : Θ → C.State → ℝ) (F R : C.Law → Prop) (t : ℝ) (S : Set C.Law) : Set C.Law :=
  undom [SufferX C A p S, F, R, FloorX C A p t] S

theorem sufferX_core {S : Set C.Law} {l : C.Law} :
    SufferX C ({()} : Finset Unit) (fun _ => C.prob) S l ↔ SufferingTest C id S l := by
  have h1 : ∀ w w', WeakX C ({()} : Finset Unit) (fun _ => C.prob) w w' ↔ PrefersP C w w' := fun w w' =>
    eventually_congr (Eventually.of_forall fun T => by simp [val, Contract.valueP])
  have h2 : ∀ w w', SupX C ({()} : Finset Unit) (fun _ => C.prob) w w' ↔ SuperiorP C w w' := fun w w' =>
    and_congr (h1 w w') (by simp [val, Contract.valueP])
  exact forall₂_congr fun l' _ => by rw [h1, h2]; rfl

theorem val_le {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) {w w' : C.State → W.Being → ℝ} {φ : ℝ → ℝ}
    (h : ∀ s, 0 < q s → ∀ b, φ (w' s b) ≤ φ (w s b)) (T : ℕ) : val C q T φ w' ≤ val C q T φ w :=
  sum_le_sum fun s _ => sum_le_sum fun b _ => by
    rcases (hq s).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h s h0 b) (mul_nonneg h0.le (C.chance_pos b).le)

theorem val_lt {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) {w w' : C.State → W.Being → ℝ} {φ : ℝ → ℝ}
    (h : ∀ s, 0 < q s → ∀ b, φ (w' s b) ≤ φ (w s b)) {s₀ : C.State} {b₀ : W.Being} (h0 : 0 < q s₀)
    (hlt : φ (w' s₀ b₀) < φ (w s₀ b₀)) {T : ℕ} (hT : W.gen b₀ ≤ T) : val C q T φ w' < val C q T φ w := by
  have hb : ∀ s, 0 < q s → ∀ b, q s * C.chance b * φ (w' s b) ≤ q s * C.chance b * φ (w s b) := fun s hs b =>
    mul_le_mul_of_nonneg_left (h s hs b) (mul_nonneg hs.le (C.chance_pos b).le)
  refine sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · rcases (hq s).eq_or_lt with h1 | h1
    · simp [← h1]
    · exact sum_le_sum fun b _ => hb s h1 b
  · exact sum_lt_sum (fun b _ => hb s₀ h0 b)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt (mul_pos h0 (C.chance_pos b₀))⟩

theorem supX_of_le (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w' s b ≤ w s b)
    (hlt : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, w' s b < w s b) : SupX C A p w w' := by
  refine ⟨Eventually.of_forall fun T θ hθ φ hφ => val_le (hp θ hθ) (fun s _ b => hφ.1 (h s b)) T, ?_⟩
  obtain ⟨θ, hθ, s, hs, b, hb⟩ := hlt
  exact ⟨θ, hθ, id, chooser_id, (eventually_ge_atTop (W.gen b)).mono fun T hT =>
    val_lt (hp θ hθ) (fun s _ b => h s b) hs hb hT⟩

theorem not_weakX (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) {w w' : C.State → W.Being → ℝ} (k : ℝ) {θ : Θ} (hθ : θ ∈ A)
    (h : ∀ s, 0 < p θ s → ∀ b, min (w s b) k ≤ min (w' s b) k) {s₀ : C.State} {b₀ : W.Being} (h0 : 0 < p θ s₀)
    (hlt : min (w s₀ b₀) k < min (w' s₀ b₀) k) : ¬ WeakX C A p w w' := fun hW => by
  obtain ⟨T, h1, h2⟩ := (hW.and (eventually_ge_atTop (W.gen b₀))).exists
  exact absurd (h1 θ hθ _ (chooser_min k)) (not_le.2 (val_lt (φ := fun z => min z k) (hp θ hθ) h h0 hlt h2))

theorem not_supX_self (w : C.State → W.Being → ℝ) : ¬ SupX C A p w w := fun h => by
  obtain ⟨θ, -, φ, -, h1⟩ := h.2
  obtain ⟨T, hT⟩ := h1.exists
  exact lt_irrefl _ hT

theorem supX_asymm {w w' : C.State → W.Being → ℝ} (h : SupX C A p w w') : ¬ SupX C A p w' w := fun h' => by
  obtain ⟨θ, hθ, φ, hφ, h1⟩ := h.2
  obtain ⟨T, h2, h3⟩ := (h1.and h'.1).exists
  exact absurd (h3 θ hθ φ hφ) (not_le.2 h2)

section Pair

variable {F R : C.Law → Prop} {t : ℝ} {prot bare : C.Law}

theorem kept_of_test {P : C.Law → Prop} (hP : P ∈ [SufferX C A p {prot, bare}, F, R, FloorX C A p t]) (h1 : P prot)
    (h2 : ¬ P bare) : prot ∈ orderX C A p F R t {prot, bare} := by
  refine ⟨Or.inl rfl, fun m hm hd => ?_⟩
  rcases hm with rfl | hm
  · obtain ⟨-, P, -, h3, h4⟩ := hd; exact h4 h3
  · rw [Set.mem_singleton_iff.1 hm] at hd; exact h2 (hd.1 P hP h1)

theorem kept_of_less_suffering (hs : SupX C A p (negS C prot) (negS C bare))
    (hw : ∃ θ ∈ A, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, val C (p θ) T φ (C.welfare bare) < val C (p θ) T φ (C.welfare prot)) :
    prot ∈ orderX C A p F R t {prot, bare} := by
  have hn : ¬ WeakX C A p (C.welfare bare) (C.welfare prot) := fun h => by
    obtain ⟨θ, hθ, φ, hφ, h1⟩ := hw
    obtain ⟨T, h2, h3⟩ := (h1.and h).exists
    exact absurd (h3 θ hθ φ hφ) (not_le.2 h2)
  refine kept_of_test (List.mem_cons_self ..) (fun m hm h => ?_) fun h => hn (h prot (Or.inl rfl) hs)
  rcases hm with rfl | hm
  · exact absurd h (not_supX_self _)
  · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (supX_asymm hs)

theorem kept_of_floor (h1 : FloorX C A p t prot) (h2 : ¬ FloorX C A p t bare) : prot ∈ orderX C A p F R t {prot, bare} :=
  kept_of_test (by simp) h1 h2

theorem ban_falls (hF : F bare) (hF' : ¬ F prot) (hs : SufferX C A p {prot, bare} bare) (hR : R bare)
    (hf : FloorX C A p t bare) : prot ∉ orderX C A p F R t {prot, bare} := fun h => by
  refine h.2 bare (Or.inr rfl) ⟨fun P hP _ => ?_, F, by simp, hF, hF'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [hs, hF, hR, hf]

theorem ban_ends (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hs : ∀ s b, C.suffering bare s b ≤ C.suffering prot s b) (hF : F bare)
    (hF' : ¬ F prot) (hR : R bare) (hf : FloorX C A p t bare) : orderX C A p F R t {prot, bare} = {bare} := by
  have h1 : SufferX C A p {prot, bare} bare := fun m hm h => by
    rcases hm with rfl | hm
    · obtain ⟨θ, hθ, φ, hφ, h2⟩ := h.2
      obtain ⟨T, hT⟩ := h2.exists
      exact absurd (val_le (w := negS C bare) (w' := negS C m) (hp θ hθ) (fun s _ b => hφ.1 (neg_le_neg (hs s b))) T)
        (not_le.2 hT)
    · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (not_supX_self _)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨Or.inr rfl, fun m _ hd => ?_⟩, fun m hm => ?_⟩
  · obtain ⟨-, P, hP, -, h3⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    exacts [h3 h1, h3 hF, h3 hR, h3 hf]
  · rcases hm.1 with h | h
    · rw [h] at hm; exact absurd hm (ban_falls hF hF' h1 hR hf)
    · exact h

section Goods

variable (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hle : ∀ s b, C.suffering prot s b ≤ C.suffering bare s b)
  (hlt : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, C.suffering prot s b < C.suffering bare s b) {k : ℝ}
  (hk : ∀ s b, C.welfare prot s b < C.welfare bare s b → k ≤ C.welfare prot s b)
  (hlow : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, C.welfare bare s b < k ∧ C.welfare bare s b < C.welfare prot s b)
include hp hk hlow

theorem never_rejected : ¬ AdmittedPriors.Beats C A p bare prot := fun hB => by
  obtain ⟨θ, hθ, s, hs, b, h1, h2⟩ := hlow
  refine not_weakX hp k hθ (fun s _ b => ?_) hs ?_ hB.1 (b₀ := b)
  · rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h | h
    · rw [min_eq_right (hk s b h), min_eq_right ((hk s b h).trans h.le)]
    · exact min_le_min_right k h
  · rw [min_eq_left h1.le]; exact lt_min h2 h1

include hle hlt

theorem goods_kept : prot ∈ orderX C A p F R t {prot, bare} := by
  refine kept_of_less_suffering (supX_of_le hp (fun s b => neg_le_neg (hle s b)) ?_) ?_
  · obtain ⟨θ, hθ, s, hs, b, hb⟩ := hlt
    exact ⟨θ, hθ, s, hs, b, neg_lt_neg hb⟩
  · obtain ⟨θ, hθ, s, hs, b, h1, h2⟩ := hlow
    refine ⟨θ, hθ, fun z => min z k, chooser_min k, (eventually_ge_atTop (W.gen b)).mono fun T hT =>
      val_lt (hp θ hθ) (fun s _ b => ?_) hs (b₀ := b) ?_ hT⟩
    · rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h | h
      · exact (min_le_right _ _).trans (le_min (hk s b h) le_rfl)
      · exact min_le_min_right k h
    · rw [min_eq_left h1.le]; exact lt_min h2 h1

theorem goods_alone (hF : F prot) (hR : R bare → R prot) : orderX C A p F R t {prot, bare} = {prot} := by
  have hs : SupX C A p (negS C prot) (negS C bare) := supX_of_le hp (fun s b => neg_le_neg (hle s b)) (by
    obtain ⟨θ, hθ, s, hs, b, hb⟩ := hlt
    exact ⟨θ, hθ, s, hs, b, neg_lt_neg hb⟩)
  have hn : ¬ WeakX C A p (C.welfare bare) (C.welfare prot) := fun h => by
    obtain ⟨θ, hθ, s, hs, b, h1, h2⟩ := hlow
    refine not_weakX hp k hθ (fun s _ b => ?_) hs ?_ h (b₀ := b)
    · rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h | h
      · rw [min_eq_right (hk s b h), min_eq_right ((hk s b h).trans h.le)]
      · exact min_le_min_right k h
    · rw [min_eq_left h1.le]; exact lt_min h2 h1
  refine Set.eq_singleton_iff_unique_mem.2 ⟨goods_kept hp hle hlt hk hlow, fun m hm => ?_⟩
  rcases hm.1 with h | h
  · exact h
  · rw [Set.mem_singleton_iff.1 h] at hm
    refine absurd ?_ (hm.2 prot (Or.inl rfl))
    refine ⟨fun P hP h1 => ?_, _, List.mem_cons_self .., fun m hm h => ?_, fun h => hn (h prot (Or.inl rfl) hs)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact absurd (h1 prot (Or.inl rfl) hs) hn
      · exact hF
      · exact hR h1
      · intro θ hθ s h0 b
        rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h | h
        · obtain ⟨θ', hθ', s', hs', b', h2, -⟩ := hlow
          exact (h1 θ' hθ' s' hs' b').trans (h2.le.trans (hk s b h))
        · exact (h1 θ hθ s h0 b).trans h
    · rcases hm with rfl | hm
      · exact absurd h (not_supX_self _)
      · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (supX_asymm hs)

theorem menu {S : Set C.Law} (hS : prot ∈ S) (hF : F bare → F prot) (hR : R bare → R prot) :
    (bare ∈ orderX C A p F R t S → prot ∈ orderX C A p F R t S) ∧
      (SufferX C A p S prot → bare ∉ orderX C A p F R t S) := by
  have hs : SupX C A p (negS C prot) (negS C bare) := supX_of_le hp (fun s b => neg_le_neg (hle s b)) (by
    obtain ⟨θ, hθ, s, hs, b, hb⟩ := hlt
    exact ⟨θ, hθ, s, hs, b, neg_lt_neg hb⟩)
  have hn : ¬ WeakX C A p (C.welfare bare) (C.welfare prot) := fun h => by
    obtain ⟨θ, hθ, s, hs, b, h1, h2⟩ := hlow
    refine not_weakX hp k hθ (fun s _ b => ?_) hs ?_ h (b₀ := b)
    · rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h | h
      · rw [min_eq_right (hk s b h), min_eq_right ((hk s b h).trans h.le)]
      · exact min_le_min_right k h
    · rw [min_eq_left h1.le]; exact lt_min h2 h1
  have hb : ¬ SufferX C A p S bare := fun h => hn (h prot hS hs)

  have hP : ∀ P ∈ [SufferX C A p S, F, R, FloorX C A p t], P bare → P prot := fun P hP h1 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact absurd h1 hb
    · exact hF h1
    · exact hR h1
    · intro θ hθ s h0 b
      rcases lt_or_ge (C.welfare prot s b) (C.welfare bare s b) with h | h
      · obtain ⟨θ', hθ', s', hs', b', h2, -⟩ := hlow
        exact (h1 θ' hθ' s' hs' b').trans (h2.le.trans (hk s b h))
      · exact (h1 θ hθ s h0 b).trans h
  refine ⟨fun h => ⟨hS, fun m hm hd => ?_⟩, fun h1 h => h.2 prot hS ⟨hP, _, List.mem_cons_self .., h1, hb⟩⟩
  obtain ⟨h1, P, h2, h3, h4⟩ := hd
  exact h.2 m hm ⟨fun Q hQ h5 => h1 Q hQ (hP Q hQ h5), P, h2, h3, fun h5 => h4 (hP P h2 h5)⟩

end Goods

theorem deeper_not_out {mild deep : C.Law} (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) {k : ℝ}
    (h1 : ∀ s b, C.suffering mild s b ≤ max k (C.suffering deep s b))
    (h2 : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, k < C.suffering deep s b ∧ C.suffering mild s b < C.suffering deep s b) :
    ¬ SupX C A p (negS C deep) (negS C mild) := fun h => by
  obtain ⟨θ, hθ, s, hs, b, hb, hb'⟩ := h2
  refine not_weakX hp (-k) hθ (fun s _ b => ?_) hs ?_ h.1 (b₀ := b)
  · show min (-C.suffering deep s b) (-k) ≤ min (-C.suffering mild s b) (-k)
    refine le_min ?_ (min_le_right _ _)
    rcases le_total k (C.suffering deep s b) with h3 | h3
    · exact (min_le_left _ _).trans (neg_le_neg ((h1 s b).trans (max_eq_right h3).le))
    · exact (min_le_right _ _).trans (neg_le_neg ((h1 s b).trans (max_eq_left h3).le))
  · show min (-C.suffering deep s b) (-k) < min (-C.suffering mild s b) (-k)
    rw [min_eq_left (neg_le_neg hb.le)]
    exact lt_min (neg_lt_neg hb') (neg_lt_neg hb)

theorem deeper_kept {mild deep : C.Law} (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) {k : ℝ}
    (h1 : ∀ s b, C.suffering mild s b ≤ max k (C.suffering deep s b))
    (h2 : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, k < C.suffering deep s b ∧ C.suffering mild s b < C.suffering deep s b)
    (hF : F deep → F mild) (hR : R deep → R mild)
    (hf : FloorX C A p t deep → FloorX C A p t mild) : mild ∈ orderX C A p F R t {mild, deep} := by
  have hs : SufferX C A p {mild, deep} mild := fun m hm h => by
    rcases hm with rfl | hm
    · exact absurd h (not_supX_self _)
    · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (deeper_not_out hp h1 h2)
  refine ⟨Or.inl rfl, fun m hm hd => ?_⟩
  rcases hm with rfl | hm
  · obtain ⟨-, P, -, h3, h4⟩ := hd; exact h4 h3
  · rw [Set.mem_singleton_iff.1 hm] at hd
    obtain ⟨-, P, hP, h3, h4⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    exacts [h4 hs, h4 (hF h3), h4 (hR h3), h4 (hf h3)]

theorem deeper_alone {mild deep : C.Law} (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) {k : ℝ}
    (h1 : ∀ s b, C.suffering mild s b ≤ max k (C.suffering deep s b))
    (h2 : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b, k < C.suffering deep s b ∧ C.suffering mild s b < C.suffering deep s b)
    (hF : F mild) (hR : R mild)
    (hf : FloorX C A p t mild) (hf' : ¬ FloorX C A p t deep) : orderX C A p F R t {mild, deep} = {mild} := by
  have hk := deeper_kept (F := F) (R := R) (t := t) hp h1 h2 (fun _ => hF) (fun _ => hR) fun _ => hf
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hk, fun m hm => ?_⟩
  rcases hm.1 with h | h
  · exact h
  · rw [Set.mem_singleton_iff.1 h] at hm
    refine absurd ?_ (hm.2 mild (Or.inl rfl))
    refine ⟨fun P hP _ => ?_, _, by simp, hf, hf'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · intro m hm h
      rcases hm with rfl | hm
      · exact absurd h (not_supX_self _)
      · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (deeper_not_out hp h1 h2)
    exacts [hF, hR, hf]

end Pair

namespace Model

open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

noncomputable abbrev tab (g d : Bool → Fin 3 → Fin 5 → ℝ) (hg : ∀ l s b, 0 ≤ g l s b) (hd : ∀ l s b, 0 ≤ d l s b) :
    Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => g l s b - d l s b
      suffering := d
      share := g
      good := fun _ x _ => x
      env := fun l s _ _ => ∑ c : Fin 5, g l s c
      use := fun l s _ _ => ∑ c : Fin 5, g l s c
      regen := fun _ x => 2 * x
      suffering_nonneg := hd
      suffering_sentient := fun _ _ _ h => absurd trivial h
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      good_mono_env := fun _ _ _ _ _ => le_rfl
      use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _
      env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := hg
      budget := fun _ _ _ _ s _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => hg _ _ _ }

theorem val_tab {g d : Bool → Fin 3 → Fin 5 → ℝ} {hg : ∀ l s b, 0 ≤ g l s b} {hd : ∀ l s b, 0 ≤ d l s b} (q : Fin 3 → ℝ)
    (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) : val (tab g d hg hd) q T φ v =
      q 0 * (φ (v 0 0) + φ (v 0 1) + φ (v 0 2) + φ (v 0 3) + φ (v 0 4)) +
        q 1 * (φ (v 1 0) + φ (v 1 1) + φ (v 1 2) + φ (v 1 3) + φ (v 1 4)) +
          q 2 * (φ (v 2 0) + φ (v 2 1) + φ (v 2 2) + φ (v 2 3) + φ (v 2 4)) := by
  unfold val
  rw [Checks.TwoOffices.upto_eq T]
  have h : ∀ (s : Fin 3) (b : Fin 5), q s * (tab g d hg hd).chance b * φ (v s b) = q s * φ (v s b) := fun s b => by
    show q s * (1 : ℝ) * φ _ = _
    rw [mul_one]
  refine (sum_congr rfl fun s _ => sum_congr rfl fun b _ => h s b).trans ?_
  show ∑ s : Fin 3, ∑ b : Fin 5, q s * φ (v s b) = _
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]
  ring

def gE : Bool → Fin 3 → Fin 5 → ℝ
  | true => ![![4, 5, 3, 6, 6], ![0, 5, 2, 6, 6], ![6, 6, 6, 6, 6]]
  | false => ![![1, 1, 6, 6, 6], ![2, 1, 6, 6, 6], ![6, 6, 6, 6, 6]]

def dE : Bool → Fin 3 → Fin 5 → ℝ
  | true => ![![0, 0, 2, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | false => ![![0, 1, 1, 0, 0], ![2, 0, 1, 0, 0], ![0, 0, 0, 0, 0]]

noncomputable abbrev cE : Contract world :=
  tab gE dE (fun l s b => by cases l <;> fin_cases s <;> fin_cases b <;> simp [gE])
    fun l s b => by cases l <;> fin_cases s <;> fin_cases b <;> simp [dE]

def pE (θ : Bool) (s : Fin 3) : ℝ := if s = (if θ then 0 else 1) then 1 else 0

theorem pE_nonneg (θ s) : 0 ≤ pE θ s := by unfold pE; split_ifs <;> norm_num

theorem val_w (θ l : Bool) (T : ℕ) (φ : ℝ → ℝ) : val cE (pE θ) T φ (cE.welfare l) =
    if θ then (if l then φ 4 + φ 5 + φ 1 + φ 6 + φ 6 else φ 1 + φ 0 + φ 5 + φ 6 + φ 6)
      else (if l then φ 0 + φ 3 + φ 2 + φ 6 + φ 6 else φ 0 + φ 1 + φ 5 + φ 6 + φ 6) := by
  refine (val_tab (pE θ) T φ _).trans ?_
  cases θ <;> cases l <;> simp [pE, gE, dE] <;> norm_num

theorem val_s (θ l : Bool) (T : ℕ) (φ : ℝ → ℝ) : val cE (pE θ) T φ (negS cE l) =
    if θ then (if l then φ 0 + φ 0 + φ (-2) + φ 0 + φ 0 else φ 0 + φ (-1) + φ (-1) + φ 0 + φ 0)
      else (if l then φ 0 + φ (-2) + φ 0 + φ 0 + φ 0 else φ (-2) + φ 0 + φ (-1) + φ 0 + φ 0) := by
  refine (val_tab (pE θ) T φ _).trans ?_
  cases θ <;> cases l <;> simp [pE, dE, negS]

theorem not_modelwise (F R : Bool → Prop) (hF : ∀ l, F l) (hR : ∀ l, R l) :
    orderX cE {true} pE F R 1 {true, false} = {true} ∧ orderX cE {false} pE F R 0 {true, false} = {true} ∧
      orderX cE {true, false} pE F R 0 {true, false} = {true, false} := by
  have alone : ∀ (A : Finset Bool) (t : ℝ), SufferX cE A pE {true, false} true → FloorX cE A pE t true →
      ¬ (SufferX cE A pE {true, false} false ∧ FloorX cE A pE t false) → orderX cE A pE F R t {true, false} = {true} := by
    intro A t h1 h2 h3
    have ha : ∀ P ∈ [SufferX cE A pE {true, false}, F, R, FloorX cE A pE t], P true := fun P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      exacts [h1, hF _, hR _, h2]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨Or.inl rfl, fun m _ hd => ?_⟩, fun m hm => ?_⟩
    · obtain ⟨-, P, hP, -, h4⟩ := hd; exact h4 (ha P hP)
    · rcases hm.1 with h | h
      · exact h
      · rw [Set.mem_singleton_iff.1 h] at hm
        refine absurd ⟨fun P hP _ => ha P hP, ?_⟩ (hm.2 true (Or.inl rfl))
        by_cases h4 : SufferX cE A pE {true, false} false
        · exact ⟨_, by simp, h2, fun h5 => h3 ⟨h4, h5⟩⟩
        · exact ⟨_, List.mem_cons_self .., h1, h4⟩

  have hN : ∀ A : Finset Bool, false ∈ A → ¬ WeakX cE A pE (negS cE false) (negS cE true) := fun A hA h => by
    obtain ⟨T, hT⟩ := h.exists
    have := hT false hA id chooser_id
    rw [val_s, val_s] at this
    norm_num at this
  have hH : ∀ A : Finset Bool, true ∈ A → ¬ WeakX cE A pE (negS cE true) (negS cE false) := fun A hA h => by
    obtain ⟨T, hT⟩ := h.exists
    have := hT true hA _ (chooser_min (-1))
    rw [val_s, val_s] at this
    norm_num at this
  have fl : ∀ (A : Finset Bool) (l : Bool), FloorX cE A pE 0 l := fun A l θ _ s _ b => by
    show 0 ≤ gE l s b - dE l s b
    cases l <;> fin_cases s <;> fin_cases b <;> norm_num [gE, dE]
  refine ⟨alone _ _ (fun m hm _ => ?_) (fun θ hθ s hs b => ?_) (fun h => ?_), alone _ _ (fun m hm h => ?_) (fl _ _)
    (fun h => ?_), ?_⟩
  ·
    rcases hm with rfl | hm
    · exact Eventually.of_forall fun _ _ _ _ _ => le_rfl
    · rw [Set.mem_singleton_iff.1 hm]
      refine Eventually.of_forall fun T θ hθ φ hφ => ?_
      rw [mem_singleton.1 hθ, val_w, val_w]
      have := hφ.1 (show (0 : ℝ) ≤ 4 by norm_num)
      simp only [ite_true, Bool.false_eq_true, ite_false]
      linarith
  · rw [mem_singleton.1 hθ] at hs
    have h0 : s = 0 := by by_contra hne; simp [pE, hne] at hs
    subst h0
    show 1 ≤ gE true 0 b - dE true 0 b
    fin_cases b <;> norm_num [gE, dE]
  · have := h.2 true (mem_singleton_self _) (0 : Fin 3) (by simp [pE]) (1 : Fin 5)
    change (1 : ℝ) ≤ gE false 0 1 - dE false 0 1 at this
    norm_num [gE, dE] at this
  · rcases hm with rfl | hm
    · exact Eventually.of_forall fun _ _ _ _ _ => le_rfl
    · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h.1 (hN _ (mem_singleton_self _))
  ·
    have h1 : SupX cE {false} pE (negS cE true) (negS cE false) := by
      refine ⟨Eventually.of_forall fun T θ hθ φ hφ => ?_, false, mem_singleton_self _, id, chooser_id,
        Eventually.of_forall fun T => ?_⟩
      · rw [mem_singleton.1 hθ, val_s, val_s]
        have := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)
        simp only [Bool.false_eq_true, ite_false, ite_true]
        linarith
      · rw [val_s, val_s]; norm_num
    obtain ⟨T, hT⟩ := (h.1 true (Or.inl rfl) h1).exists
    have := hT false (mem_singleton_self _) _ (chooser_min 2)
    rw [val_w, val_w] at this
    norm_num at this
  · have hs : ∀ l, SufferX cE {true, false} pE {true, false} l := fun l m hm h => by
      cases l
      · rcases hm with rfl | hm
        · exact absurd h.1 (hH _ (by simp))
        · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (not_supX_self _)
      · rcases hm with rfl | hm
        · exact absurd h (not_supX_self _)
        · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h.1 (hN _ (by simp))
    refine Set.Subset.antisymm (fun m hm => hm.1) fun m hm => ⟨hm, fun n _ hd => ?_⟩
    obtain ⟨-, P, hP, -, h4⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    exacts [h4 (hs _), h4 (hF _), h4 (hR _), h4 (fl _ _)]

noncomputable def gB (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = false ∧ s = 0 then 2 else 6) else if b = 1 then 3 else if b = 2 then 0 else 9

noncomputable def dB (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 1 ∧ l = true then 1 / 5 else 0

noncomputable abbrev cB : Contract world :=
  tab gB dB (fun l s b => by unfold gB; split_ifs <;> norm_num) fun l s b => by unfold dB; split_ifs <;> norm_num

noncomputable def pB (_ : Unit) (s : Fin 3) : ℝ := if s = 0 then 1 / 10 else if s = 1 then 9 / 10 else 0

theorem ban_can_fall (F R : Bool → Prop) (hF : F false) (hF' : ¬ F true) (hR : R false) :
    (1 / 5 : ℝ) < 1 / 10 * (6 - 2) ∧ (2 : ℝ) < 3 - 1 / 5 ∧
      true ∉ orderX cB {()} pB F R 0 {true, false} := by
  refine ⟨by norm_num, by norm_num, ban_falls hF hF' (fun m hm h => ?_) hR fun θ _ s _ b => ?_⟩
  · rcases hm with rfl | hm
    · obtain ⟨T, hT⟩ := h.1.exists
      have := hT () (mem_singleton_self _) id chooser_id
      rw [val_tab, val_tab] at this
      simp [negS, dB, pB] at this
      norm_num at this
    · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (not_supX_self _)
  · show 0 ≤ gB false s b - dB false s b
    have h1 : dB false s b = 0 := by simp [dB]
    rw [h1, sub_zero]
    unfold gB
    split_ifs <;> norm_num

noncomputable def gS (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 5 else if b = 1 then (if s = 1 then 1 else 6) - (if l then 1 else 0) else 9

noncomputable def dS (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∧ s = 0 ∧ l = false then 2 else 0

noncomputable abbrev cS : Contract world :=
  tab gS dS (fun l s b => by unfold gS; split_ifs <;> norm_num) fun l s b => by unfold dS; split_ifs <;> norm_num

theorem every_state_needed (F R : Bool → Prop) {A : Finset Θ} {p : Θ → Fin 3 → ℝ} {θ : Θ} (hθ : θ ∈ A) (h1 : 0 < p θ 1) :
    false ∈ orderX cS A p F R 1 {true, false} := by
  rw [Set.pair_comm]
  refine kept_of_floor (fun θ _ s _ b => ?_) fun h => ?_
  · show 1 ≤ gS false s b - dS false s b
    unfold gS dS
    fin_cases s <;> fin_cases b <;> norm_num
  · have := h θ hθ (1 : Fin 3) h1 (1 : Fin 5)
    change (1 : ℝ) ≤ gS true 1 1 - dS true 1 1 at this
    norm_num [gS, dS] at this

noncomputable def gG (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then 5 else if b = 1 ∧ l = true then 8 else 9

noncomputable def dG (r : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 ∧ s = 0 ∧ l = false then 4 else if b = 1 ∧ l = true then r else 0

noncomputable abbrev cG {r : ℝ} (hr : 0 ≤ r) : Contract world :=
  tab gG (dG r) (fun l s b => by unfold gG; split_ifs <;> norm_num) fun l s b => by unfold dG; split_ifs <;> linarith

noncomputable def dH (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 2 then 6 else dG 2 l s b

noncomputable abbrev cH : Contract world :=
  tab gG dH (fun l s b => by unfold gG; split_ifs <;> norm_num) fun l s b => by unfold dH dG; split_ifs <;> norm_num

theorem at_work (F R : Bool → Prop) (hF : ∀ l, F l) (hR : ∀ l, R l) :
    (∀ t, orderX (cG le_rfl) {true, false} pE F R t {true, false} = {true}) ∧
      true ∈ orderX cH {true, false} pE F R 1 {true, false} := by
  have h0 : ∃ θ ∈ ({true, false} : Finset Bool), 0 < pE θ 0 := ⟨true, by simp, by simp [pE]⟩
  obtain ⟨θ, hθ, h1⟩ := h0
  constructor
  · intro t
    refine goods_alone (C := cG le_rfl) (k := 8) (fun θ _ s => pE_nonneg θ s) (fun s b => ?_) ⟨θ, hθ, (0 : Fin 3), h1, (0 : Fin 5), ?_⟩
      (fun s b h => ?_) ⟨θ, hθ, (0 : Fin 3), h1, (0 : Fin 5), ?_, ?_⟩ (hF _) fun _ => hR _
    · show dG 0 true s b ≤ dG 0 false s b
      have e : dG 0 true s b = 0 := by simp [dG]
      rw [e]; unfold dG; split_ifs <;> norm_num
    · show dG 0 true 0 0 < dG 0 false 0 0
      norm_num [dG]
    · change gG true s b - dG 0 true s b < gG false s b - dG 0 false s b at h
      show 8 ≤ gG true s b - dG 0 true s b
      by_cases h2 : b = 0
      · subst h2; by_cases h3 : s = 0 <;> norm_num [gG, dG, h3] at h
      · by_cases h3 : b = 1 <;> norm_num [gG, dG, h2, h3]
    · show gG false 0 0 - dG 0 false 0 0 < 8
      norm_num [gG, dG]
    · show gG false 0 0 - dG 0 false 0 0 < gG true 0 0 - dG 0 true 0 0
      norm_num [gG, dG]
  · refine deeper_kept (C := cH) (k := 2) (fun θ _ s => pE_nonneg θ s) (fun s b => ?_)
      ⟨θ, hθ, (0 : Fin 3), h1, (0 : Fin 5), ?_, ?_⟩ (fun _ => hF _) (fun _ => hR _) fun _ _ _ s _ b => ?_
    · show dH true s b ≤ max 2 (dH false s b)
      by_cases h2 : b = 2
      · subst h2; exact le_max_of_le_right (by simp [dH])
      · refine le_max_of_le_left ?_
        have e : dH true s b = if b = 1 then 2 else 0 := by simp [dH, dG, h2]
        rw [e]; split_ifs <;> norm_num
    · show 2 < dH false 0 0
      norm_num [dH, dG]
    · show dH true 0 0 < dH false 0 0
      norm_num [dH, dG]
    · show 1 ≤ gG true s b - dH true s b
      fin_cases b <;> norm_num [gG, dH, dG]

end Model

end Lex.BareOrderDoubt
