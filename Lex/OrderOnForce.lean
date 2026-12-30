import Lex.OrdinalSuffering
import Lex.ForceFormula

namespace Lex.OrderOnForce

open Finset Contract FiniteLots ForceFormula AttackersLoss

section Weights

variable {p q y f A c : ℝ}

def Lighter (q f p A : ℝ) : Prop := f ≤ A ∧ q * f ≤ p * A ∧ (f < A ∨ q * f < p * A)

theorem swap {a b a' b' : ℝ} : Weak univ ![p, q] ![a, b] ![a', b'] ↔ Weak univ ![q, p] ![b, a] ![b', a'] := by
  refine forall₂_congr fun φ _ => ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

theorem level_weak (hp : 0 < p) (hq : 0 < q) (hf : 0 ≤ f) (hA : 0 ≤ A) :
    Weak univ ![p, q] ![y, y - f] ![y - A, y] ↔ f ≤ A ∧ q * f ≤ p * A := by
  rcases hf.eq_or_lt with rfl | hf
  · refine iff_of_true (fun φ hφ => ?_) ⟨hA, by rw [mul_zero]; exact mul_nonneg hp.le hA⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (hφ.1 (show y - A ≤ y by linarith)) hp.le]
  rcases hA.eq_or_lt with rfl | hA
  · refine iff_of_false (fun h => ?_) fun h => absurd h.1 (not_le.2 hf)
    have h1 := h.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1
    linarith [mul_pos hq hf]
  rw [trade_weak hp hq (by linarith) (by linarith), min_self, sub_sub_cancel, sub_sub_cancel, sub_le_sub_iff_left]

theorem level_weak' (hp : 0 < p) (hq : 0 < q) (hf : 0 ≤ f) (hA : 0 ≤ A) :
    Weak univ ![p, q] ![y - A, y] ![y, y - f] ↔ A ≤ f ∧ p * A ≤ q * f := swap.trans (level_weak hq hp hA hf)

theorem lighter_iff : Lighter q f p A ↔ (f ≤ A ∧ q * f ≤ p * A) ∧ ¬ (A ≤ f ∧ p * A ≤ q * f) := by
  unfold Lighter
  rw [not_and_or, not_le, not_le, and_assoc]

theorem level_sup (hp : 0 < p) (hq : 0 < q) (hf : 0 ≤ f) (hA : 0 ≤ A) :
    Sup univ ![p, q] ![y, y - f] ![y - A, y] ↔ Lighter q f p A := by
  rw [sup_iff_not_weak, level_weak hp hq hf hA, level_weak' hp hq hf hA, lighter_iff]

theorem level_sup' (hp : 0 < p) (hq : 0 < q) (hf : 0 ≤ f) (hA : 0 ≤ A) :
    Sup univ ![p, q] ![y - A, y] ![y, y - f] ↔ Lighter p A q f := by
  rw [sup_iff_not_weak, level_weak hp hq hf hA, level_weak' hp hq hf hA, lighter_iff]

theorem Lighter.not_symm (h : Lighter q f p A) : ¬ Lighter p A q f := fun h' => (lighter_iff.1 h).2 ⟨h'.1, h'.2.1⟩

theorem Lighter.of_part (hc : 0 ≤ c) (h : Lighter q (c * f) p (c * A)) : Lighter q f p A := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hc.eq_or_lt with rfl | hc
  · simp at h3
  have e : ∀ a b : ℝ, a * (c * b) = c * (a * b) := fun a b => by ring
  rw [e, e] at h2 h3
  exact ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left h2 hc, h3.imp (fun h => lt_of_mul_lt_mul_left h hc.le) fun h => lt_of_mul_lt_mul_left h hc.le⟩

theorem Lighter.part (hc : 0 < c) (h : Lighter q f p A) : Lighter q (c * f) p (c * A) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : ∀ a b : ℝ, a * (c * b) = c * (a * b) := fun a b => by ring
  unfold Lighter
  rw [e, e]
  exact ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le, h3.imp (mul_lt_mul_of_pos_left · hc) (mul_lt_mul_of_pos_left · hc)⟩

end Weights

variable {W : World} {C : Contract W}

theorem cells {u u' : C.State → W.Being → ℝ} {e v m f A x y z : ℝ} (h : OnLots C u u' univ (who e v m) (allowed x y z f) (barred x y z A)) :
    OnLots C u u' univ ![1 - e + m, e + v] ![x, y - f] ![x - A, y] := by
  obtain ⟨k, r, h⟩ := h
  refine ⟨k, fun T φ => r T φ + k T * ((1 - e - v) * φ z), h.mono fun T hT => ⟨hT.1, fun φ => ?_⟩⟩
  rw [(hT.2 φ).1, (hT.2 φ).2]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, who, barred, allowed, Matrix.cons_val]
  constructor <;> ring

theorem cells_full {u u' : C.State → W.Being → ℝ} {e v m f A y : ℝ} (h : OnLots C u u' univ (who e v m) (full y y y f) (barred y y y A)) :
    OnLots C u u' univ ![1 - e + m, 1] ![y, y - f] ![y - A, y] := by
  obtain ⟨k, r, h⟩ := h
  refine ⟨k, r, h.mono fun T hT => ⟨hT.1, fun φ => ?_⟩⟩
  rw [(hT.2 φ).1, (hT.2 φ).2]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, who, barred, full, Matrix.cons_val]
  constructor <;> ring

def Alone {L : Type} (S : Set L) (a b : L) (φ : Prop) : Prop := (φ → S = {a, b}) ∧ (¬ φ → S = {a})

theorem Alone.mem {L : Type} {S : Set L} {a b : L} {φ : Prop} (h : Alone S a b φ) : a ∈ S := by
  by_cases hφ : φ
  · rw [h.1 hφ]; exact Or.inl rfl
  · rw [h.2 hφ]; rfl

theorem Alone.iff {L : Type} {S : Set L} {a b : L} {φ : Prop} (h : Alone S a b φ) (hab : a ≠ b) : (S = {a} ↔ ¬ φ) ∧ (S = {a, b} ↔ φ) := by
  have ne : ({a, b} : Set L) ≠ {a} := fun e => hab (by
    have hb : b ∈ ({a, b} : Set L) := Or.inr rfl
    rw [e] at hb
    exact (Set.mem_singleton_iff.1 hb).symm)
  refine ⟨⟨fun hs hφ => ne ((h.1 hφ).symm.trans hs), h.2⟩, ⟨fun hs => ?_, h.1⟩⟩
  by_contra hφ
  exact ne (hs.symm.trans (h.2 hφ))

variable {compt : C.State → W.Being → Prop} {t : ℝ} {a b P B : C.Law}

theorem ahead (sa : SufferingTest C id {a, b} a) (fa : FreedomTest C compt a) (hR : RightsTest C b → RightsTest C a) (h : ¬ SufferingTest C id {a, b} b ∨ ¬ FreedomTest C compt b) :
    Alone (OrderOfDecision C id {a, b} compt t) a b (Floor C t b ∧ ¬ Floor C t a) := by
  have hQ : ∃ Q ∈ odTests C id ({a, b} : Set C.Law) compt t, Q a ∧ ¬ Q b := by
    rcases h with h | h
    · exact ⟨_, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, h⟩
    · exact ⟨_, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fa, h⟩
  obtain ⟨Q, hQ, hQa, hQb⟩ := hQ
  refine ⟨fun hf => PairModels.od_conflict hQ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) hQa hQb hf.1 hf.2, fun hf => PairModels.od_left ⟨fun R hR' hRb => ?_, Q, hQ, hQa, hQb⟩⟩
  rcases (PairModels.mem_odTests C).1 hR' with rfl | rfl | rfl | rfl
  · exact sa
  · exact fa
  · exact hR hRb
  · by_contra hn; exact hf ⟨hRb, hn⟩

theorem floor_decides (sa : SufferingTest C id {a, b} a) (sb : SufferingTest C id {a, b} b) (fa : FreedomTest C compt a) (fb : FreedomTest C compt b) (hR : RightsTest C a ↔ RightsTest C b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) ∧ (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {b}) := by
  have one : ∀ {a b : C.Law}, SufferingTest C id {a, b} a → FreedomTest C compt a → (RightsTest C b → RightsTest C a) → Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a} :=
    fun sa fa hR h1 h2 => PairModels.od_left ⟨fun R hR' hRb => by
      rcases (PairModels.mem_odTests C).1 hR' with rfl | rfl | rfl | rfl
      · exact sa
      · exact fa
      · exact hR hRb
      · exact h1, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩
  refine ⟨fun hf => PairModels.od_tie fun R hR' => ?_, one sa fa hR.2, fun h1 h2 => ?_⟩
  · rcases (PairModels.mem_odTests C).1 hR' with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hf
  · rw [Set.pair_comm] at sb ⊢
    exact one sb fb hR.1 h1 h2

theorem ban_dropped {S : Set C.Law} (hP : P ∈ S) (sP : SufferingTest C id S P) (fP : FreedomTest C compt P) (hR : RightsTest C B → RightsTest C P) (hF : Floor C t B → Floor C t P) (fB : ¬ FreedomTest C compt B) :
    B ∉ OrderOfDecision C id S compt t := fun h => by
  refine h.2 P hP ⟨fun R hR' hRb => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fP, fB⟩
  rcases (PairModels.mem_odTests C).1 hR' with rfl | rfl | rfl | rfl
  · exact sP
  · exact fP
  · exact hR hRb
  · exact hF hRb

theorem permission_stays {S : Set C.Law} (hP : P ∈ S) (sP : SufferingTest C id S P) (fP : FreedomTest C compt P) (hR : RightsTest C P) (hF : Floor C t P) :
    P ∈ OrderOfDecision C id S compt t := ⟨hP, fun l _ h => by
  obtain ⟨-, R, hR', -, hn⟩ := h
  rcases (PairModels.mem_odTests C).1 hR' with rfl | rfl | rfl | rfl
  exacts [hn sP, hn fP, hn hR, hn hF]⟩

structure Case (C : Contract W) (compt : C.State → W.Being → Prop) (P B : C.Law) (p q x y f A fs As : ℝ) : Prop where
  hP : P ∈ C.feasible
  hB : B ∈ C.feasible
  p_pos : 0 < p
  q_pos : 0 < q
  fs_nonneg : 0 ≤ fs
  As_nonneg : 0 ≤ As
  wel : OnLots C (C.welfare P) (C.welfare B) univ ![p, q] ![x, y - f] ![x - A, y]
  suf : OnLots C (negS C P) (negS C B) univ ![p, q] ![0, 0 - fs] ![0 - As, 0]
  free : FreedomTest C compt P
  rights : RightsTest C P ↔ RightsTest C B

def kept (C : Contract W) (compt : C.State → W.Being → Prop) (t : ℝ) (P B : C.Law) : Set C.Law :=
  OrderOfDecision C id {l | C.JustifiedWithin {P, B} l} compt t

theorem kept_comm : kept C compt t P B = kept C compt t B P := by unfold kept; rw [Set.pair_comm]

theorem kept_of_superior (ha : a ∈ C.feasible) (hb : b ∈ C.feasible) (h : C.Superior a b) : kept C compt t a b = {a} := by
  have h' : ¬ C.Superior b a := fun h' => CoreOD.superiorP_irrefl _ (CoreOD.superiorP_trans h h')
  have e : {l | C.JustifiedWithin {a, b} l} = {a} := by
    ext l
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · rcases hl.2.1 with rfl | hl'
      · rfl
      · rw [Set.mem_singleton_iff.1 hl'] at hl
        exact absurd h (hl.2.2 a ha (Or.inl rfl))
    · rw [Set.mem_singleton_iff.1 hl]; exact (within_pair ha hb).2 h'
  unfold kept
  rw [e, od_singleton]

theorem kept_of_divided (ha : a ∈ C.feasible) (hb : b ∈ C.feasible) (h : ¬ C.Superior a b) (h' : ¬ C.Superior b a) : kept C compt t a b = OrderOfDecision C id {a, b} compt t := by
  have e : {l | C.JustifiedWithin {a, b} l} = {a, b} := by
    ext l
    refine ⟨fun hl => hl.2.1, fun hl => ?_⟩
    rcases hl with rfl | hl
    · exact (within_pair ha hb).2 h'
    · rw [Set.mem_singleton_iff.1 hl, Set.pair_comm]; exact (within_pair hb ha).2 h
  unfold kept
  rw [e]

namespace Case

variable {p q x y f A fs As : ℝ}

theorem suffering_for (c : Case C compt P B p q x y f A fs As) : SuperiorP C (negS C P) (negS C B) ↔ Lighter q fs p As :=
  (superiorP_iff c.suf).trans (level_sup c.p_pos c.q_pos c.fs_nonneg c.As_nonneg)

theorem suffering_against (c : Case C compt P B p q x y f A fs As) : SuperiorP C (negS C B) (negS C P) ↔ Lighter p As q fs :=
  (superiorP_iff c.suf.symm).trans (level_sup' c.p_pos c.q_pos c.fs_nonneg c.As_nonneg)

theorem ban_fails_freedom (c : Case C compt P B p q x y f A fs As) (h : ¬ C.Prefers P B) (h' : ¬ C.Prefers B P) (hF : ¬ FreedomTest C compt B) :
    (¬ Lighter p As q fs → Alone (kept C compt t P B) P B (Floor C t B ∧ ¬ Floor C t P)) ∧ (Lighter p As q fs → kept C compt t P B = {P, B}) := by
  rw [kept_of_divided c.hP c.hB (fun hs => h hs.1) fun hs => h' hs.1]
  refine ⟨fun hl => ahead (OrdinalSuffering.suff_pass_not fun hs => hl (c.suffering_against.1 hs)) c.free c.rights.2 (Or.inr hF), fun hl => ?_⟩
  have hs := c.suffering_against.2 hl
  rw [Set.pair_comm]
  exact PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl)) ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) (OrdinalSuffering.suff_pass_pref hs.1) (OrdinalSuffering.suff_fail_sup hs h) c.free hF

theorem ban_passes_freedom (c : Case C compt P B p q x y f A fs As) (h : ¬ C.Prefers P B) (h' : ¬ C.Prefers B P) (hF : FreedomTest C compt B) :
    (Lighter q fs p As → Alone (kept C compt t P B) P B (Floor C t B ∧ ¬ Floor C t P)) ∧
      (Lighter p As q fs → Alone (kept C compt t P B) B P (Floor C t P ∧ ¬ Floor C t B)) ∧
      (¬ Lighter q fs p As → ¬ Lighter p As q fs → ((Floor C t P ↔ Floor C t B) → kept C compt t P B = {P, B}) ∧
        (Floor C t P → ¬ Floor C t B → kept C compt t P B = {P}) ∧ (Floor C t B → ¬ Floor C t P → kept C compt t P B = {B})) := by
  rw [kept_of_divided c.hP c.hB (fun hs => h hs.1) fun hs => h' hs.1]
  refine ⟨fun hl => ?_, fun hl => ?_, fun hl hl' => ?_⟩
  · have hs := c.suffering_for.2 hl
    exact ahead (OrdinalSuffering.suff_pass_pref hs.1) c.free c.rights.2 (Or.inl (OrdinalSuffering.suff_fail_sup hs h'))
  · have hs := c.suffering_against.2 hl
    rw [Set.pair_comm]
    exact ahead (OrdinalSuffering.suff_pass_pref hs.1) hF c.rights.1 (Or.inl (OrdinalSuffering.suff_fail_sup hs h))
  · obtain ⟨sP, sB⟩ := OrdinalSuffering.suff_both_of_neither (fun hs => hl (c.suffering_for.1 hs)) fun hs => hl' (c.suffering_against.1 hs)
    exact floor_decides sP sB c.free hF c.rights

theorem tests_on_full_count (c : Case C compt P B p q x y f A fs As) (h : ¬ C.Prefers P B) (hF : FreedomTest C compt B) (hl : Lighter p As q fs) :
    Alone (OrderOfDecision C id {P, B} compt t) B P (Floor C t P ∧ ¬ Floor C t B) := by
  have hs := c.suffering_against.2 hl
  rw [Set.pair_comm]
  exact ahead (OrdinalSuffering.suff_pass_pref hs.1) hF c.rights.1 (Or.inl (OrdinalSuffering.suff_fail_sup hs h))

theorem prefers_for (c : Case C compt P B p q y y f A fs As) (hf : 0 ≤ f) (hA : 0 ≤ A) : C.Prefers P B ↔ f ≤ A ∧ q * f ≤ p * A :=
  (prefersP_iff c.wel).trans (level_weak c.p_pos c.q_pos hf hA)

theorem prefers_against (c : Case C compt P B p q y y f A fs As) (hf : 0 ≤ f) (hA : 0 ≤ A) : C.Prefers B P ↔ A ≤ f ∧ p * A ≤ q * f :=
  (prefersP_iff c.wel.symm).trans (level_weak' c.p_pos c.q_pos hf hA)

theorem level_for (c : Case C compt P B p q y y f A fs As) (hf : 0 ≤ f) (hA : 0 ≤ A) (h : Lighter q f p A) : kept C compt t P B = {P} :=
  kept_of_superior c.hP c.hB ((superior_iff c.wel).2 ((level_sup c.p_pos c.q_pos hf hA).2 h))

theorem level_against (c : Case C compt P B p q y y f A fs As) (hf : 0 ≤ f) (hA : 0 ≤ A) (h : Lighter p A q f) : kept C compt t P B = {B} := by
  rw [kept_comm]
  exact kept_of_superior c.hB c.hP ((superior_iff c.wel.symm).2 ((level_sup' c.p_pos c.q_pos hf hA).2 h))

theorem level_split {c : ℝ} (k : Case C compt P B p q y y f A (c * f) (c * A)) (hf : 0 ≤ f) (hA : 0 ≤ A) (hc : 0 ≤ c) (h : (A < f ∧ q * f < p * A) ∨ (f < A ∧ p * A < q * f)) :
    (¬ FreedomTest C compt B → Alone (kept C compt t P B) P B (Floor C t B ∧ ¬ Floor C t P)) ∧
      (FreedomTest C compt B → ((Floor C t P ↔ Floor C t B) → kept C compt t P B = {P, B}) ∧
        (Floor C t P → ¬ Floor C t B → kept C compt t P B = {P}) ∧ (Floor C t B → ¬ Floor C t P → kept C compt t P B = {B})) := by
  have h1 : ¬ (f ≤ A ∧ q * f ≤ p * A) := fun h' => h.elim (fun h => absurd h'.1 (not_le.2 h.1)) fun h => absurd h'.2 (not_le.2 h.2)
  have h2 : ¬ (A ≤ f ∧ p * A ≤ q * f) := fun h' => h.elim (fun h => absurd h'.2 (not_le.2 h.2)) fun h => absurd h'.1 (not_le.2 h.1)
  have l1 : ¬ Lighter q (c * f) p (c * A) := fun h => h1 ⟨(h.of_part hc).1, (h.of_part hc).2.1⟩
  have l2 : ¬ Lighter p (c * A) q (c * f) := fun h => h2 ⟨(h.of_part hc).1, (h.of_part hc).2.1⟩
  have p1 := mt (k.prefers_for hf hA).1 h1
  have p2 := mt (k.prefers_against hf hA).1 h2
  exact ⟨fun hF => (k.ban_fails_freedom p1 p2 hF).1 l2, fun hF => (k.ban_passes_freedom p1 p2 hF).2.2 l1 l2⟩

end Case

section Freedom

variable {p q x y f A : ℝ} {L l l' : C.Law} {b₀ c₀ : W.Being} {z z' : W.Liberty}

theorem total_le (h : OnLots C (C.welfare L) (C.welfare B) univ ![p, q] ![x, y - f] ![x - A, y]) :
    ∃ k : ℕ → ℝ, ∀ᶠ T in Filter.atTop, 0 < k T ∧ C.value T id L - C.value T id B = k T * (p * A - q * f) := by
  obtain ⟨k, r, h⟩ := h
  refine ⟨k, h.mono fun T hT => ⟨hT.1, ?_⟩⟩
  rw [PairModels.value_eq_valueP, PairModels.value_eq_valueP, (hT.2 id).1, (hT.2 id).2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id]
  ring

theorem freedom_fails (hz : ¬ C.free B b₀ z) (hl : ExactLift C B b₀ z L) (hL : L ∈ C.feasible) (lots : OnLots C (C.welfare L) (C.welfare B) univ ![p, q] ![x, y - f] ![x - A, y]) (h : q * f ≤ p * A) :
    ¬ FreedomTest C compt B := by
  obtain ⟨k, hk⟩ := total_le lots
  refine PairModels.freedom_fail hz hl hL (hk.mono fun T hT => ?_)
  have := mul_nonneg hT.1.le (sub_nonneg.2 h)
  linarith [hT.2]

theorem freedom_passes (h : ∀ b₀ z, ¬ C.free B b₀ z → ∀ L ∈ C.feasible, ExactLift C B b₀ z L →
      (∀ s, C.welfare B s b₀ ≤ C.welfare L s b₀) ∧ ∃ p q x y f A : ℝ, OnLots C (C.welfare L) (C.welfare B) univ ![p, q] ![x, y - f] ![x - A, y] ∧ p * A < q * f) :
    FreedomTest C compt B := by
  intro b₀ z hz L hL hl
  obtain ⟨hh, p, q, x, y, f, A, lots, hlt⟩ := h b₀ z hz L hL hl
  have e : judged C compt B L b₀ = C.welfare L := by
    funext s c
    unfold judged
    split_ifs with h
    · rw [h.1]; exact max_eq_left (hh s)
    · rfl
  rw [e]
  obtain ⟨k, hk⟩ := total_le lots
  refine hk.mono fun T hT => ?_
  have := mul_pos hT.1 (sub_pos.2 hlt)
  have h2 := hT.2
  rw [PairModels.value_eq_valueP T id L] at h2
  linarith

theorem freedom_silent (h : ∀ b₀ z, ¬ C.free B b₀ z → ∀ L ∈ C.feasible, ¬ ExactLift C B b₀ z L) : FreedomTest C compt B :=
  fun b₀ z hz L hL hl => absurd hl (h b₀ z hz L hL)

theorem lift_only (hl : ExactLift C l b₀ z l') (h : ¬ (c₀ = b₀ ∧ z' = z)) : C.free l' c₀ z' ↔ C.free l c₀ z' := hl.free_else c₀ z' h

theorem permission_no_lift (hc : c₀ ≠ b₀) (h : ¬ C.free B c₀ z') (h' : C.free P c₀ z') : ¬ ExactLift C B b₀ z P :=
  fun hl => h ((lift_only hl fun e => hc e.1).1 h')

theorem ban_no_lift (hc : c₀ ≠ b₀) (h : ¬ C.free B c₀ z') (h' : C.free P c₀ z') : ¬ ExactLift C P b₀ z B :=
  fun hl => h ((lift_only hl fun e => hc e.1).2 h')

theorem hit_liberty_passes (h : ∀ b₀ z, ¬ C.free P b₀ z → ∀ L ∈ C.feasible, ExactLift C P b₀ z L →
      (∀ s, C.welfare P s b₀ ≤ C.welfare L s b₀) ∧ OnLots C (C.welfare L) (C.welfare P) univ ![q, p] ![y, x - A] ![y - f, x]) (hlt : q * f < p * A) :
    FreedomTest C compt P :=
  freedom_passes fun b₀ z hz L hL hl => ⟨(h b₀ z hz L hL hl).1, _, _, _, _, _, _, (h b₀ z hz L hL hl).2, hlt⟩

theorem hit_liberty_fails (hz : ¬ C.free P b₀ z) (hl : ExactLift C P b₀ z L) (hL : L ∈ C.feasible) (lots : OnLots C (C.welfare L) (C.welfare P) univ ![q, p] ![y, x - A] ![y - f, x]) (h : p * A ≤ q * f) :
    ¬ FreedomTest C compt P := freedom_fails hz hl hL lots h

theorem both_liberties {c : ℝ} (k : Case C compt B P q p y y A f (c * A) (c * f)) (hf : 0 ≤ f) (hA : 0 ≤ A) (hc : 0 ≤ c) (h : f < A ∧ p * A < q * f) (hF : ¬ FreedomTest C compt P) :
    Alone (kept C compt t P B) B P (Floor C t P ∧ ¬ Floor C t B) := by
  rw [kept_comm]
  exact (k.level_split hA hf hc (Or.inl h)).1 hF

end Freedom

theorem floor_outsider {o : ℝ} (h : ∀ s c, C.welfare P s c < C.welfare B s c → o ≤ C.welfare P s c) (ho : ∃ s c, C.welfare B s c ≤ o) : Floor C t B → Floor C t P := by
  intro hB s c
  obtain ⟨s₀, c₀, h₀⟩ := ho
  by_cases hlt : C.welfare P s c < C.welfare B s c
  · exact ((hB s₀ c₀).trans h₀).trans (h s c hlt)
  · exact (hB s c).trans (not_lt.1 hlt)

end Lex.OrderOnForce
